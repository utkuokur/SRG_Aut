import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Isomorphisms of trees from bijective homomorphisms

An injective homomorphism from a connected graph to a graph without cycles reflects adjacency
(`hom_reflects_adjacency`), so a bijective one is an isomorphism (`isoOfBijectiveHom`).  A path
which visits every vertex of a graph without cycles identifies it with a path graph
(`spanningPathIso`).
-/

namespace IntegralLattices.TreeDiagramIsomorphism

open SimpleGraph

theorem hom_reflects_adjacency {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hc : G.Preconnected) (ha : H.IsAcyclic) (f : G →g H) (hf : Function.Injective f)
    {u v : V} (huv : H.Adj (f u) (f v)) : G.Adj u v := by
  obtain ⟨p, hp⟩ := (hc u v).exists_isPath
  have he := congrArg Subtype.val ((ha.subsingleton_path _ _).elim
    ⟨p.map f, SimpleGraph.Walk.IsPath.map hf hp⟩ (Path.singleton huv))
  have hl := congrArg Walk.length he
  have : p.length = 1 := by simpa using hl
  exact Walk.adj_of_length_eq_one this

noncomputable def isoOfBijectiveHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hc : G.Preconnected) (ha : H.IsAcyclic) (f : G →g H) (hf : Function.Bijective f) :
    G ≃g H where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' := ⟨hom_reflects_adjacency hc ha f hf.1, f.map_rel'⟩

def pathHom {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    pathGraph (p.length+1) →g G where
  toFun i := p.getVert i.val
  map_rel' {i j} h := by
    rcases pathGraph_adj.mp h with hij | hji
    · have h := p.adj_getVert_succ (i := i.val) (by omega)
      simpa only [hij] using h
    · have h := (p.adj_getVert_succ (i := j.val) (by omega)).symm
      simpa only [hji] using h

theorem pathHom_injective {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) : Function.Injective (pathHom p) := by
  intro i j he
  exact Fin.ext (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) he)

theorem pathHom_surjective {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hs : ∀ x, x ∈ p.support) : Function.Surjective (pathHom p) := by
  intro x
  obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp (hs x)
  exact ⟨⟨k, by omega⟩, hk⟩

noncomputable def spanningPathIso {V : Type*} {G : SimpleGraph V} (ha : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hs : ∀ x, x ∈ p.support) :
    pathGraph (p.length+1) ≃g G :=
  isoOfBijectiveHom (preconnected_pathGraph _) ha (pathHom p)
    ⟨pathHom_injective p hp, pathHom_surjective p hs⟩

end IntegralLattices.TreeDiagramIsomorphism
