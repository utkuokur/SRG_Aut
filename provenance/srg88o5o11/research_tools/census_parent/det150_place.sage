# Determinant 150: every maximal even overlattice M of determinant 150 glues with
# K = A4 + A2 + <10> into an even unimodular lattice U of rank 16 (E8+E8 or D16+), so M is the orthogonal
# complement of K.  This writes the complements C = (A4 + A2)^perp (rank 10) for the placements of A4 + A2:
#   E8E8a: both in one E8;  E8E8b: A4 in one E8, A2 in the other;  D16: A4 on e1..e5, A2 on e6..e8.
#   sage det150_place.sage OUTDIR
import sys
out = sys.argv[1]
def complement(G, R):
    K = matrix(ZZ, (G * R).transpose()).right_kernel_matrix()
    GC = K * G * K.transpose()
    return matrix(ZZ, GC).LLL_gram().transpose() * GC * matrix(ZZ, GC).LLL_gram()
E8 = matrix(ZZ, CartanMatrix(['E', 8]))
Z8 = zero_matrix(ZZ, 8)
EE = block_matrix([[E8, Z8], [Z8, E8]])
def e(i, n=16):
    v = vector(ZZ, n); v[i] = 1; return v
# simple roots of E8 (Bourbaki): A4 = alpha1, alpha3, alpha4, alpha5
A4 = [e(0), e(2), e(3), e(4)]
# roots of E8 orthogonal to A4, for the A2 in the same E8
Q = QuadraticForm(ZZ, E8)   # Q(x) = |x|^2 / 2
roots = [vector(ZZ, list(r)) for r in Q.short_vector_list_up_to_length(2)[1]]
perp = [r for r in roots if all(r * E8 * a[:8] == 0 for a in A4)]
r0 = perp[0]; r1 = next(r for r in perp if r * E8 * r0 == -1)
A2a = [vector(ZZ, list(r0) + [0] * 8), vector(ZZ, list(r1) + [0] * 8)]
A2b = [e(8), e(10)]   # alpha1, alpha3 of the second E8
for name, R in [("E8E8a", A4 + A2a), ("E8E8b", A4 + A2b)]:
    Rm = matrix(ZZ, R).transpose()
    assert Rm.transpose() * EE * Rm == block_diagonal_matrix([matrix(ZZ, CartanMatrix(['A', 4])), matrix(ZZ, CartanMatrix(['A', 2]))])
    GC = complement(EE, Rm)
    print(name, GC.nrows(), GC.det())
    open(f"{out}/C_{name}.txt", "w").write("\n".join(" ".join(map(str, r)) for r in GC.rows()) + "\n")
# D16+ in doubled coordinates
gens = [2 * (e(i) - e(i + 1)) for i in range(15)] + [2 * (e(14) + e(15)), vector(ZZ, [1] * 16)]
B = matrix(ZZ, gens).echelon_form(); B = B.matrix_from_rows([i for i in range(B.nrows()) if B.row(i) != 0])
GD = B * B.transpose() / 4; assert GD.det() == 1 and all(GD[i, i] % 2 == 0 for i in range(16))
GD = matrix(ZZ, GD)
R = [2 * (e(i) - e(i + 1)) for i in range(4)] + [2 * (e(5) - e(6)), 2 * (e(6) - e(7))]
Rc = matrix(QQ, [B.solve_left(r) for r in R]).transpose(); Rc = matrix(ZZ, Rc)
assert Rc.transpose() * GD * Rc == block_diagonal_matrix([matrix(ZZ, CartanMatrix(['A', 4])), matrix(ZZ, CartanMatrix(['A', 2]))])
GC = complement(GD, Rc)
print("D16", GC.nrows(), GC.det())
open(f"{out}/C_D16.txt", "w").write("\n".join(" ".join(map(str, r)) for r in GC.rows()) + "\n")
