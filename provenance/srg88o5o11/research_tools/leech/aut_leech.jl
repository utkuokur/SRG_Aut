using Oscar
# Probe for the Leech case: can OSCAR produce generators of the automorphism group of the Leech lattice
# in reasonable time?  Writes the Gram matrix and the generators.
L = leech_lattice()
println("rank ", rank(L), ", det ", det(L), ", minimum ", minimum(L)); flush(stdout)
t0 = time(); gens = automorphism_group_generators(L; ambient_representation = false)
println("generators: ", length(gens), " (", round(time() - t0), " s)"); flush(stdout)
t0 = time(); o = automorphism_group_order(L)
println("order: ", o, " (", round(time() - t0), " s); expected 8315553613086720000: ", o == ZZ(8315553613086720000)); flush(stdout)
open("leech_gens.txt", "w") do io
    G = gram_matrix(L)
    println(io, "gram"); for i in 1:24; println(io, join([string(G[i, j]) for j in 1:24], " ")); end
    for g in gens
        println(io, "gen"); for i in 1:24; println(io, join([string(g[i, j]) for j in 1:24], " ")); end
    end
end
