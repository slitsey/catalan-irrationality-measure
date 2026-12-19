# Lemma 6.1: the six low-order identities, checked exactly in Z[b,c].
# H_e is the Hankel determinant det(g_{i+j+1})_{i,j<e}; D(n,z) has n-1 Hankel
# rows and a last row of evaluation at z; Gamma = b(c-1)^2-(b+1)^2.
# Polynomials in (b,c) use the class P of check.py (r stands for b).
# D(4,z) has degree at most 3 in z, so the identity in Z[b,c,z] follows from
# its exact verification in Z[b,c] at the seven values z = -3,...,3.
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    from check import P, pol, r, c, det, moments
def hankel(n):
    a = moments(r, c, 2 * n)
    return det([a[i:i + n] for i in range(n)])
def bord(n, z):
    a = moments(r, c, 2 * n)
    return det([a[i:i + n] for i in range(n - 1)] + [[z ** j for j in range(n)]])
b = r
Gamma = b * (c - 1) ** 2 - (b + 1) ** 2
H2, H3, H4, H5 = hankel(2), hankel(3), hankel(4), hankel(5)
D3 = bord(3, c)
assert H2 == -b - 1;                 print('H_2 = -b-1: ok')
assert H3 == -(c - 1) ** 2;          print('H_3 = -(c-1)^2: ok')
assert H4 == H2 * Gamma;             print('H_4 = H_2 Gamma: ok')
assert D3 == 1 - b * c * c - (b * (b + 1) + 2) * c; print('D_3 = 1-bc^2-(b(b+1)+2)c: ok')
assert H5 == D3 * D3;                print('H_5 = D_3^2: ok')
for zz in range(-3, 4):
    z = pol(zz)
    Tz = z * z + b * z + c
    assert bord(4, z) == Gamma * (Tz - 1) - (c - 1) * (z + b) * ((c - 1) * Tz - b - c)
print('D(4,z) = Gamma(T(z)-1)-(c-1)(z+b)((c-1)T(z)-b-c) for z=-3..3: ok')
print('PASS')
