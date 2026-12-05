#!/usr/bin/env python3
"""Compare exported Lean closed families against independent slot insertions.

The proof of uniformity is in Lean. These finite exact checks detect a
wrong slot, orientation, crossing sign, cycle start or framing in the
assembled family. They do not prove the all-integer result.
"""
import json
import sys
from pathlib import Path
from check_panels import read_list, rotations, matrix
from check_certificate import load
from check_tangles import read_braid, normalize
from check_disk_twist import read, BLOW


def rebase(word, x):
    j = word.index(x)
    return word[j:] + word[:j]


def braid(m):
    # Evaluate the entire word, not independent per-block namespaces.
    gens = read_braid("fullMinus" if m > 0 else "fullPlus") * abs(m)
    order, words, positive = [0, 1, 2], [[], [], []], set()
    for n, gen in enumerate(gens, 100):
        j = abs(gen)-1
        a, b = order[j:j+2]
        o, u = (a,b) if gen > 0 else (b,a)
        words[o].append(n)
        words[u].append(-n)
        if ((a == 2) != (b == 2)) == (gen > 0):
            positive.add(n)
        order[j:j+2] = b,a
    assert order == [0,1,2]
    return words,positive


def insert(word, slots):
    assert set(slots) <= set(word)
    return [v for x in word for v in [x, *slots.get(x,[])]]


def expected(m):
    (top,middle,bottom), q = braid(m)
    r = read_list
    rb,pb = r("redB"),set(r("positiveB"))
    rc,pc = r("redC"),set(r("positiveC"))
    upper = r("upperPre")+r("upperPost")+[-50,51]
    lower = r("lowerPre")+r("lowerMid")+r("lowerPost")+[52,-53]
    pa = pb|{50,51}
    u = insert(upper,{-8:top})
    l = insert(lower,{10:bottom[::-1],8:middle})
    b = insert(r("blackB"),{-8:top,10:bottom[::-1],8:middle})
    c = insert(rebase(r("blackC"),-7),{-13:top[::-1],-15:middle[::-1],-5:bottom})
    z = insert(rebase(read(BLOW,"blownWord"),-7),{-13:top[::-1],-15:middle[::-1],-5:bottom})
    pz = set(read(BLOW,"blownPositive"))
    dw,pd,_ = load()
    d0 = insert(rebase(dw,-7),{-13:top[::-1],-15:middle[::-1],-5:bottom})
    d1 = insert(dw,{-11:top[::-1],12:middle[::-1],18:bottom})
    return {
        "A":([u,l,r("blue"),rb],pa|q,[0,0,0,1]),
        "B":([b,rb],pb|q,[0,1]),
        "C":([c,rc],pc|q,[0,1]),
        "CRev":([rebase(c[::-1],-13),rc[::-1]],pc|q,[0,1]),
        "diskInput":([rebase(c,24),rc],pc|q,[0,1]),
        "diskOutput":([rebase(z,30)],pz|q,[-1]),
        "blown":([z],pz|q,[-1]),
        "Dold":([d0],set(pd)|q,[-1]),
        "DlayersL":([rebase(d0,14)],set(pd)|q,[-1]),
        "DlayersR":([rebase(d1,14)],set(pd)|q,[-1]),
        "Dprinted":([d1],set(pd)|q,[-1]),
    }


def main():
    data = {}
    for line in Path(sys.argv[1]).read_text().splitlines():
        if line.startswith("UNIFORM "):
            _,m,label,payload = line.split(" ",3)
            assert (int(m),label) not in data
            data[int(m),label] = json.loads(payload)
    assert len(data) == 7*11
    for m in range(-3,4):
        for label,(ws,p,fs) in expected(m).items():
            gotw,gotp,gotf = data[m,label]
            assert gotf == fs,(m,label,"framing")
            assert normalize(gotw,set(gotp)) == normalize(ws,p),(m,label,"word/sign mismatch")
            n,f = rotations(gotw,set(gotp))
            assert f == n+2
            if label == "A":
                assert matrix(gotw,gotf,set(gotp)) == [[0,0,1,0],[0,0,-1,1],[1,-1,0,0],[0,1,0,1]]
            if label in ("B","C","CRev","diskInput"):
                assert matrix(gotw,gotf,set(gotp)) == [[0,1],[1,1]]
        print(f"m={m}: eleven exported closed words and signed rotation systems agree.")
    print("77 closed-family controls passed (finite diagnostic checks, not the uniform proof).")


if __name__ == "__main__":
    main()
