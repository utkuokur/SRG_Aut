using Oscar
# The rank-9 lattice behind the orbit matrices (trivial character): its genus, a maximal even overlattice, and the
# classes of both genera.
readgram(f) = (rows = [parse.(Int, split(l)) for l in readlines(f)]; matrix(ZZ, length(rows), length(rows), reduce(vcat, rows)))
L = integer_lattice(gram = readgram(joinpath(@__DIR__, "data", "phi_0.txt"))); L1 = integer_lattice(gram = readgram(joinpath(@__DIR__, "data", "phi_1.txt")))
println("Phi: rank ", rank(L), ", det ", factor(ZZ(det(L))), ", genus ", genus(L), "; same genus for both: ", genus(L) == genus(L1)); flush(stdout)
M = maximal_even_lattice(L)
println("maximal even overlattice: det ", factor(ZZ(det(M))), ", genus ", genus(M)); flush(stdout)
t0 = time(); reps = genus_representatives(M)
println("classes in the genus of the overlattice: ", length(reps), " (", round(time() - t0), " s), mass ", mass(genus(M))); flush(stdout)
for R in reps
    rt = try root_lattice_recognition(R)[1] catch e; "?" end
    println("  |Aut| = ", automorphism_group_order(R), ", minimum ", minimum(R), ", roots ", rt); flush(stdout)
end
println("mass of the genus of Phi: ", mass(genus(L)), " = ", Float64(mass(genus(L)))); flush(stdout)
t0 = time(); reps2 = genus_representatives(L)
println("classes in the genus of Phi: ", length(reps2), " (", round(time() - t0), " s)"); flush(stdout)
