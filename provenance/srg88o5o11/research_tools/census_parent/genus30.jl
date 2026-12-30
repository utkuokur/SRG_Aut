using Oscar
# The two even genera of rank 9 and determinant 30 (3^-1 5^-1 and 3^1 5^1): candidates for a maximal even overlattice
# of the census lattice if one does not use the structure at the prime 5.
# Writes the Gram matrices of all classes to OUTDIR/g30_I_K.txt.
#   julia genus30.jl OUTDIR
outdir = ARGS[1]; mkpath(outdir)
gs = integer_genera((9, 0), 30, even = true)
println("determinant 30: ", length(gs), " even genera")
for (i, g) in enumerate(gs)
    println("   ", string(g)); flush(stdout)
    t0 = time(); reps = representatives(g); m = mass(g)
    tot = sum(1 // automorphism_group_order(R) for R in reps)
    println("   classes: ", length(reps), " (", round(time() - t0), " s), mass ", m, ", sum of 1/|Aut| equals the mass: ", tot == m); flush(stdout)
    for (k, R) in enumerate(reps)
        Gm = gram_matrix(lll(R))
        open(joinpath(outdir, "g30_$(i)_$k.txt"), "w") do io
            for r in 1:nrows(Gm); println(io, join([string(ZZ(Gm[r, j])) for j in 1:ncols(Gm)], " ")); end
        end
        rt = try root_lattice_recognition(R)[1] catch e; "?" end
        println("     ", k, ": |Aut| = ", automorphism_group_order(R), ", minimum ", minimum(R), ", roots ", rt); flush(stdout)
    end
end
