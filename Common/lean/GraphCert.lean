import GraphCert.Automorphism
import GraphCert.LinearAlgebra
import GraphCert.PB.OpbParse
import GraphCert.PB.OpbSpec
import GraphCert.PB.Semantics
import GraphCert.PB.Syntax
import GraphCert.SAT.CNF
import GraphCert.SAT.Dimacs
import GraphCert.SAT.DimacsParse
import GraphCert.SAT.StdCNF
import GraphCert.Strata
import GraphCert.StronglyRegular
import GraphCert.Text

/-!
# GraphCert: graphs and certificates

What does not depend on the parameters of a strongly regular graph: transport of strong regularity, automorphisms of
prime order, and the formulas (in conjunctive normal form, and of pseudo-Boolean constraints) with their texts.  What
belongs to one graph is in the project of that graph.
-/
