"""Exact algebraic cross-check of the candidate BlueSeamAffine chart.
Run: python code/check_blue_seam_affine.py (SymPy 1.14.0).
Not a proof of geometric avoidance or an independent Lean kernel audit.
"""
import sympy as s

q, rho, v, w, L, R = s.symbols('q rho v w L R', real=True)
# rho denotes rad rho here; the geometric specialization has 0 < rho <= 1.
beta = 1 / (10 * (4 - rho / 120))
t0 = (2 - rho / 120) / (4 - rho / 120)
t = t0 + beta * (v - s.Rational(1, 2))
a = 20 * beta * L
b = 1 - L
c = L * (4 - q / 120) * beta + (1 - L) / 10
d = L * R
X0 = L * (20 + 20 * t0) + (1 - L) * 30
H0 = L * ((4 - q / 120) * t0 - 2 + q / 120)
M = s.Matrix([[a, -b], [c, d]])
D = a * d + b * c
assert s.simplify(M.det() - D) == 0
assert s.simplify(s.Matrix([[d, b], [-c, a]]) * M - D * s.eye(2)) == s.zeros(2)
X = X0 + a * (v - s.Rational(1, 2)) - b * w
H = H0 + c * (v - s.Rational(1, 2)) + d * w
assert s.simplify(X.subs(L, 1) - (20 + 20 * t)) == 0
assert s.simplify(H.subs({L: 1, R: q}) - ((4 - q / 120) * t - 2 + q / 120 + q * w)) == 0
assert s.simplify(X.subs(L, 0) - (30 - w)) == 0
assert s.simplify(H.subs(L, 0) - (v - s.Rational(1, 2)) / 10) == 0
assert s.simplify(((4 - q / 120) * t - 2 + q / 120).subs(q, rho) - (v - s.Rational(1, 2)) / 10) == 0
assert s.simplify((4 - q / 120) * t - 2 + q / 120 - ((v - s.Rational(1, 2)) / 10 + (q - rho) * (1 - t) / 120)) == 0
print("Exact interpolation determinant, adjugate inverse, both endpoint charts, upper seam and height deviation identities verified.")

# Central radialized band and seam-normal geometry (prompt 22).
h = (v - s.Rational(1, 2)) / 10
assert s.simplify(X.subs(w, 0) - (L * (20 + 20 * t) + (1 - L) * 30)) == 0
assert s.simplify(H.subs(w, 0) - (h + L * (q - rho) * (1 - t) / 120)) == 0
assert s.Rational(1, 20) + s.Rational(2, 120) == s.Rational(1, 15) < s.Rational(1, 10)
z = (-q + s.I * q * w) / (2 * rho)
assert s.simplify(s.expand_complex(z * s.conjugate(z)) - q*q*(1+w*w)/(4*rho*rho)) == 0
print(s.__version__, "radialized central band and normal-sector identities verified exactly")
