using Oscar
# For every class of the genus of the standard unimodular Hermitian lattice of rank 6 over Z[zeta_5], written in an
# LLL-reduced Z-basis w_1..w_24:
#   G    Gram matrix of the trace form  b(x, y) = Tr_{K/Q}( h(x, y) / (2 - zeta - zeta^-1) )   (even, det 5^6)
#   Z    multiplication by zeta:  zeta w_i = sum_j Z[i, j] w_j   (coordinate rows:  x -> x Z)
#   gens generators of the automorphism group of the Hermitian lattice, same convention (x -> x g)
#   vectors x (one of each pair +-x) whose self-pattern (b(x, x), b(x, zeta x), b(x, zeta^2 x)) is that of a moving
#   orbit: type 0 (6, 0, -3): h(x, x) = 3;  type 1 (6, -1, -2): 3 - zeta - zeta^-1;  type 2 (8, 1, -5): 3 - zeta^2 -
#   zeta^-2;  type 3 (8, 0, -4): h(x, x) = 4.
# h is linear in the first argument (checked below), so b(x, zeta^d y) = Tr(zeta^-d h(x, y) / (2 - zeta - zeta^-1)).
#   julia export_classes.jl OUTDIR [std]
include(joinpath(@__DIR__, "export_common.jl"))
outdir = ARGS[1]; mkpath(outdir)
only_std = length(ARGS) > 1 && ARGS[2] == "std"
L = hermitian_lattice(E; gram = identity_matrix(E, 6))
t0 = time()
reps = only_std ? [L] : genus_representatives(L)
println("classes: ", length(reps), "  (", round(time() - t0), " s)"); flush(stdout)
tot = 0 // 1
for (k, R) in enumerate(reps)
    t1 = time()
    o, ng, mn, nall, cnt = export_class(R, k, outdir); global tot += 1 // o
    println("class ", k, ": |Aut| = ", o, ", generators ", ng, ", minimum ", mn, ", vectors of norm 6, 8 (up to sign): ",
            nall[6], ", ", nall[8], ", by type ", cnt, "  (", round(time() - t1), " s)"); flush(stdout)
end
only_std || println("sum of 1/|Aut| = ", tot, "  equals the mass: ", tot == mass(L))
