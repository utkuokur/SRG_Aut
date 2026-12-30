using Oscar
# Unimodular Hermitian lattices of rank 6 over Z[zeta_5]: mass of the genus of the standard lattice, and the
# trace lattice (Z-rank 24) of the standard lattice with the form Tr(h(x, y) / (2 - zeta - zeta^-1)).
E, b = cyclotomic_field_as_cm_extension(5)
println("field: degree ", absolute_degree(E), " over a real subfield of degree ", degree(base_field(E)))
for n in 1:6
    L = hermitian_lattice(E; gram = identity_matrix(E, n))
    m = mass(L)
    a = automorphism_group_order(L)
    println("rank ", n, ": mass = ", m, " = ", Float64(m), ", |Aut(I_n)| = ", a, ", mass * |Aut| = ", Float64(m * a))
end
