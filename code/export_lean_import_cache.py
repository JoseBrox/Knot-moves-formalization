#!/usr/bin/env python3
"""Export only the actual external .olean import closure of a compiled project.
Run from Geometry/ using the pinned Lean and LEAN_PATH (e.g. lake env python3).
This is a direct-lean cache, not a Lake package checkout. The project checkpoint
and the exact Lean toolchain are separate. No native libraries are needed by
the tested plain Lean imports; additional imports can require a cache refresh.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile


def run(*args, **kw):
    return sp.check_output(args, text=True, **kw).strip()


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output', type=Path)
    ap.add_argument('--manifest-only', action='store_true')
    ap.add_argument('--restored-checkpoint', action='store_true', help='allow missing package Git metadata in a checksum-verified restored archive')
    args = ap.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    manifest = Path('lake-manifest.json').resolve()
    package_data = json.loads(manifest.read_text())
    packages = Path(package_data['packagesDir']).resolve()
    missing_git = []
    for p in package_data['packages']:
        if args.restored_checkpoint and not (packages / p['name'] / '.git').exists():
            missing_git.append(p['name'])
            continue
        assert run('git', '-c', f"safe.directory={packages / p['name']}", '-C', str(packages / p['name']), 'rev-parse', 'HEAD') == p['rev'], p['name']
    project = Path('.lake/build/lib/lean').resolve()
    core = Path(run('lean', '--print-libdir')).resolve()
    roots = list(dict.fromkeys([Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p] + [core]))
    assert project in roots, 'missing project object search path'
    helper = Path(__file__).with_name('lean_cache_imports.lean').resolve()
    pending = set(project.rglob('*.olean'))
    assert pending, 'compile the project first'
    project_modules = sorted(str(p.relative_to(project).with_suffix('')).replace('/', '.') for p in pending)
    seen = set()
    external = {}
    def locate(name):
        rel = Path(*name.split('.')).with_suffix('.olean')
        for root in roots:
            p = root / rel
            if p.is_file():
                return root, rel, p
        raise FileNotFoundError(name)
    while pending:
        batch = sorted(pending)[:64]
        pending.difference_update(batch)
        seen.update(batch)
        lines = run('lean', '--run', str(helper), *map(str, batch)).splitlines()
        assert len(lines) == len(batch), 'incomplete module metadata'
        for expected, line in zip(batch, lines):
            path, *imports = line.split('\t')
            assert Path(path) == expected, path
            for name in imports:
                root, rel, p = locate(name)
                if root == core:
                    continue  # bundled with the exact Lean toolchain
                if root != project:
                    assert rel not in external or external[rel] == p, rel
                    external[rel] = p
                if p not in seen:
                    pending.add(p)
    size = sum(p.stat().st_size for p in external.values())
    metadata = {'lean': run('lean', '--version'), 'manifest_sha256': digest(manifest),
                'package_heads_unavailable': missing_git, 'project_modules': project_modules, 'external_objects': len(external),
                'uncompressed_object_bytes': size,
                'modules': {str(rel): digest(p) for rel, p in sorted(external.items())}}
    (out / 'import-cache.json').write_text(json.dumps(metadata, indent=2) + '\n')
    (out / 'lake-manifest.json').write_bytes(manifest.read_bytes())
    print(f'{len(project_modules)} project objects, {len(external)} external objects, {size:,} bytes', flush=True)
    if args.manifest_only:
        return
    with tempfile.TemporaryDirectory(dir=out) as d:
        stage = Path(d)
        for rel, p in external.items():
            dest = stage / 'lib' / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(p, dest)
        # Test representative project imports from the reduced path.
        # This checks that the closure really is loadable without full dependencies.
        smoke = stage / 'Smoke.lean'
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [project, stage / 'lib'])))
        # Individual imports avoid combining unrelated modules into an enormous env.
        for name in ('KnotGeometry.AnnularAmbientExtension', 'KnotGeometry.IndependentPanelBraids'):
            assert name in project_modules, name
            smoke.write_text('import ' + name + '\nexample : True := True.intro\n')
            sp.run(['lean', '-j', '1', str(smoke)], env=env, check=True)
        archive = out / 'import-cache.tar.zst'
        with sp.Popen(['zstd', '-T1', '-3', '-q', '-o', str(archive)], stdin=sp.PIPE) as compressor:
            sp.run(['tar', '-C', d, '-cf', '-', 'lib'], stdout=compressor.stdin, check=True)
            compressor.stdin.close()
            assert compressor.wait() == 0
    sp.run(['split', '-b', '60M', '-d', '-a', '3', str(archive), str(out / 'import-cache-')], check=True)
    files = [archive, out / 'import-cache.json', out / 'lake-manifest.json', *sorted(out.glob('import-cache-[0-9][0-9][0-9]'))]
    (out / 'SHA256SUMS').write_text(''.join(f'{digest(p)}  {p.name}\n' for p in files))
    print(f'archive {archive.stat().st_size:,} bytes, {len(files)-3} parts', flush=True)


if __name__ == '__main__':
    main()
