using Oscar
# Check of the mass formula in OSCAR against the literature: G. Nebe, A fourth extremal even unimodular lattice of
# dimension 48 (arXiv:1312.3780), Proposition 3.1: the genus of unimodular Hermitian Z[zeta_5]-lattices of rank 8 has
# 207 classes and mass 46956347226527 / 108864000000000.
E, b = cyclotomic_field_as_cm_extension(5)
for n in (7, 8)
    println("rank ", n, ": mass = ", mass(hermitian_lattice(E; gram = identity_matrix(E, n)))); flush(stdout)
end
println("Nebe, rank 8:   ", 46956347226527 // 108864000000000)
