using Oscar
# All classes of the genus of the census lattice Phi (rank 9, det 2^3 * 3 * 5^6), with a mass check.
# Writes the LLL-reduced Gram matrix of every class to OUTDIR/gen_K.txt.
#   julia genus_phi.jl OUTDIR
readgram(f) = (rows = [parse.(Int, split(l)) for l in readlines(f)]; matrix(ZZ, length(rows), length(rows), reduce(vcat, rows)))
outdir = ARGS[1]; mkpath(outdir)
L = integer_lattice(gram = readgram(joinpath(@__DIR__, "data", "phi_0.txt")))
m = mass(genus(L)); println("genus ", genus(L), ", mass ", m); flush(stdout)
t0 = time(); reps = genus_representatives(L)
println("classes: ", length(reps), " (", round(time() - t0), " s)"); flush(stdout)
tot = 0 // 1
for (k, R) in enumerate(reps)
    G = gram_matrix(lll(R)); o = automorphism_group_order(R); global tot += 1 // o
    open(joinpath(outdir, "gen_$k.txt"), "w") do io
        for i in 1:nrows(G); println(io, join([string(ZZ(G[i, j])) for j in 1:ncols(G)], " ")); end
    end
    println(k, ": |Aut| = ", o, ", minimum ", minimum(R)); flush(stdout)
end
println("sum of 1/|Aut| = ", tot, "  equals the mass: ", tot == m)
