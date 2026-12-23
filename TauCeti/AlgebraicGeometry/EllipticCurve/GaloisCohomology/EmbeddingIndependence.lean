/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
public import TauCeti.FieldTheory.GaloisCohomology.EmbeddingIndependence

set_option doc.verso true

/-!
# Independence of the embeddings of separable closures

For a field extension $`L/K`, restriction on the first Galois cohomology of a Weierstrass curve is
independent of the embedding $`K^s \to L^s`. Two embeddings differ by an automorphism of $`K^s`; the
resulting conjugation of the group map and action on coefficients induce the same cohomology map.
Both {name (full := WeierstrassCurve.pointRes)}`pointRes` and
{name (full := WeierstrassCurve.torsionRes)}`torsionRes` are therefore independent of this choice.
Consequently, the Shafarevich–Tate and Selmer subgroups defined from any family of extensions are
equal for any two families of embeddings.

The coordinate maps themselves do depend on the embedding: the equations
{name (full := WeierstrassCurve.pointCoeffBaseChange_comp)}`pointCoeffBaseChange_comp` and
{name (full := WeierstrassCurve.torsionCoeffBaseChange_comp)}`torsionCoeffBaseChange_comp` describe
their transformation.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter I, §5.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  (W : WeierstrassCurve K) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- Restriction on $`H^1(G_K, E(K^s))` is independent of the embedding of separable closures. -/
theorem pointRes_eq_pointRes (τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    W.pointRes τ = W.pointRes τ' := by
  rw [pointRes_eq_explicitMap1, pointRes_eq_explicitMap1]
  exact explicitMap1_absoluteGaloisGroupMap_eq W.pointCoeffBaseChange
    W.pointCoeffBaseChange_smul W.pointCoeffBaseChange_comp τ τ'

/-- Restriction on $`H^1(G_K, E(K^s)[m])` is independent of the embedding of separable closures,
for every natural number {lean}`m`. -/
theorem torsionRes_eq_torsionRes (τ' : SeparableClosure K →ₐ[K] SeparableClosure L) (m : ℕ) :
    W.torsionRes τ m = W.torsionRes τ' m := by
  rw [torsionRes_eq_explicitMap1, torsionRes_eq_explicitMap1]
  exact explicitMap1_absoluteGaloisGroupMap_eq (fun τ => W.torsionCoeffBaseChange τ m)
    (fun τ => W.torsionCoeffBaseChange_smul τ m)
    (fun τ σ => W.torsionCoeffBaseChange_comp τ σ m) τ τ'

section Families

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
  (τ τ' : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (F i))

/-- The Shafarevich–Tate subgroup relative to a family of field extensions is independent
of all choices of embeddings of separable closures. -/
theorem shafarevichTateGroup_eq_shafarevichTateGroup :
    W.shafarevichTateGroup τ = W.shafarevichTateGroup τ' := by
  ext c
  simp only [mem_shafarevichTateGroup_iff, W.pointRes_eq_pointRes (τ _) (τ' _)]

/-- The Selmer subgroup relative to a family of field extensions is independent of all
choices of embeddings of separable closures, for every natural number {lean}`m`. -/
theorem selmerGroup_eq_selmerGroup (m : ℕ) : W.selmerGroup τ m = W.selmerGroup τ' m := by
  ext c
  simp only [mem_selmerGroup_iff, W.shafarevichTateGroup_eq_shafarevichTateGroup τ τ']

end Families

end WeierstrassCurve
