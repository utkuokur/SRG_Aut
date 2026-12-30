# Shared by export_classes.jl and the positive control (provenance/srg88o5o11/research_tools/lattice5/control_lattice.jl): write a Hermitian lattice over Z[zeta_5] through its trace form.
E, b = cyclotomic_field_as_cm_extension(5)
a = inv(2 - (b + inv(b)))
coords(v) = reduce(vcat, [absolute_coordinates(x) for x in v])
PAT = Dict((6, 0, -3) => 0, (6, -1, -2) => 1, (8, 1, -5) => 2, (8, 0, -4) => 3)
rows(M) = [[Int(M[i, j]) for j in 1:ncols(M)] for i in 1:nrows(M)]
jl(M) = "[" * join(["[" * join(r, ",") * "]" for r in rows(M)], ",") * "]"
function export_class(R, k, outdir)
    V = ambient_space(R)
    B0 = absolute_basis(R); n = length(B0)
    G0 = matrix(ZZ, n, n, [ZZ(absolute_tr(a * inner_product(V, B0[i], B0[j]))) for i in 1:n for j in 1:n])
    G, T = lll_gram_with_transform(G0)
    B = [[sum(T[i, j] * B0[j][c] for j in 1:n) for c in 1:6] for i in 1:n]
    @assert G == matrix(ZZ, n, n, [ZZ(absolute_tr(a * inner_product(V, B[i], B[j]))) for i in 1:n for j in 1:n])
    @assert inner_product(V, [b * x for x in B[1]], B[2]) == b * inner_product(V, B[1], B[2])
    W = matrix(QQ, n, n, reduce(vcat, [coords(w) for w in B])); Wi = inv(W)
    tomat(vs) = change_base_ring(ZZ, matrix(QQ, n, n, reduce(vcat, [coords(w) for w in vs])) * Wi)
    Zm = tomat([[b * x for x in w] for w in B])
    gens = automorphism_group_generators(R)
    act(w, g) = (m = matrix(E, 1, 6, w) * g; [m[1, j] for j in 1:6])
    gz = [tomat([act(w, g) for w in B]) for g in gens]
    @assert Zm^5 == 1 && Zm * G * transpose(Zm) == G && iszero(sum(Zm^d for d in 0:4))
    for g in gz
        @assert g * G * transpose(g) == G && g * Zm == Zm * g
    end
    o = automorphism_group_order(R)
    Gi = [Int(G[i, j]) for i in 1:n, j in 1:n]; Z1 = [Int(Zm[i, j]) for i in 1:n, j in 1:n]
    A1 = Gi * Z1'; A2 = Gi * (Z1 * Z1)'
    Lz = integer_lattice(gram = G)
    cnt = zeros(Int, 4); all = Dict(6 => 0, 8 => 0)
    open(joinpath(outdir, "class_$k.vec"), "w") do io
        for (x0, nn) in short_vectors_iterator(Lz, 6, 8)
            x = Int.(x0); nv = Int(nn); all[nv] += 1
            ty = get(PAT, (nv, x' * A1 * x, x' * A2 * x), -1)
            ty < 0 && continue
            cnt[ty + 1] += 1
            write(io, Int8(ty)); write(io, Int8.(x))
        end
    end
    open(joinpath(outdir, "class_$k.json"), "w") do io
        print(io, "{\"class\":$k,\"aut_order\":$o,\"minimum\":$(minimum(Lz)),\"G\":$(jl(G)),\"Z\":$(jl(Zm)),\"gens\":[",
              join([jl(g) for g in gz], ","), "],\"half_counts\":[", join(cnt, ","), "],\"half_norm6\":$(all[6]),\"half_norm8\":$(all[8])}")
    end
    return o, length(gz), minimum(Lz), all, cnt
end
