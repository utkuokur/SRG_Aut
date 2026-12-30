using Oscar
# The second possible genus of a maximal even overlattice of the census lattice: even, rank 9,
# determinant 150, 2-part as for determinant 6, 3-part 3^1, 5-part an anisotropic plane.  Writes the Gram matrices of
# all classes to OUTDIR/g150_K.txt; also lists the genus of determinant 6 for comparison.
#   julia genus150.jl OUTDIR
outdir = ARGS[1]; mkpath(outdir)
for det in (6, 150)
    gs = integer_genera((9, 0), det, even = true)
    println("determinant ", det, ": ", length(gs), " even genera")
    for g in gs
        s = string(g); println("   ", s); flush(stdout)
        if det == 150 && occursin("3^1", s) && occursin("5^-2", s)
            t0 = time(); reps = representatives(g); m = mass(g)
            tot = sum(1 // automorphism_group_order(R) for R in reps)
            println("   classes: ", length(reps), " (", round(time() - t0), " s), mass ", m, ", sum of 1/|Aut| equals the mass: ", tot == m); flush(stdout)
            for (k, R) in enumerate(reps)
                Gm = gram_matrix(lll(R))
                open(joinpath(outdir, "g150_$k.txt"), "w") do io
                    for i in 1:nrows(Gm); println(io, join([string(ZZ(Gm[i, j])) for j in 1:ncols(Gm)], " ")); end
                end
                rt = try root_lattice_recognition(R)[1] catch e; "?" end
                println("     ", k, ": |Aut| = ", automorphism_group_order(R), ", minimum ", minimum(R), ", roots ", rt); flush(stdout)
            end
        end
    end
end
