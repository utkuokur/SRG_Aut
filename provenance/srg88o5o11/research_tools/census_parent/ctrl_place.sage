# Positive control for det150_search.py: C = E6^perp in E8 + E8 = A2 + E8; v a root of C gives M = <6> + E8 or A2 + E7.
import sys
E8 = matrix(ZZ, CartanMatrix(['E', 8])); Z8 = zero_matrix(ZZ, 8); EE = block_matrix([[E8, Z8], [Z8, E8]])
R = matrix(ZZ, [[1 if j == i else 0 for j in range(16)] for i in range(0, 6)]).transpose()   # alpha1..alpha6 (Bourbaki): E6
print(R.transpose() * EE * R)
K = matrix(ZZ, (EE * R).transpose()).right_kernel_matrix(); GC = K * EE * K.transpose()
U = GC.LLL_gram(); GC = U.transpose() * GC * U
print(GC.nrows(), GC.det())
open(sys.argv[1], "w").write("\n".join(" ".join(map(str, r)) for r in GC.rows()) + "\n")
