/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Nullstellensatz
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue fields of algebras topologically of finite type over a field

Let $`k` be a complete nonarchimedean field and $`B` a topological $`k`-algebra topologically of
finite type, that is $`\operatorname{IsTopologicallyFiniteType}(\operatorname{algebraMap}(k, B))`.
This file proves Wedhorn's Proposition 5.61: for every maximal ideal $`m` of $`B` the residue field
$`B / m` is a finite extension of $`k`.

A presentation of $`B` is a surjection from the completed Tate algebra
$`k\langle X_1, \ldots, X_n\rangle`, which is the Gauss-normed algebra of restricted power series
({name}`TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussAlgEquiv`). So the statement is the
Nullstellensatz for quotients of Tate algebras,
{name}`TauCeti.MvPowerSeries.finite_quotient_of_surjective`.

Over a finite extension of $`k` the norm of $`k` extends uniquely, so this is what attaches to a
maximal ideal of $`B` a point of the adic spectrum $`\operatorname{Spa}(B, B^\circ)` (Wedhorn,
Example 7.58).

## Main results

* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.exists_surjective_algHom`: a $`k`-algebra
  topologically of finite type is a quotient of a Tate algebra $`k\langle X_1, \ldots, X_n\rangle`.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.finite_quotient_of_isMaximal`: the residue field
  of a maximal ideal of a $`k`-algebra topologically of finite type is finite over $`k`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 5.61 and
  Example 7.58.
* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §6.1.2,
  Corollary 3.
-/

public section

namespace TauCeti.Huber

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {B : Type*} [CommRing B] [TopologicalSpace B] [Algebra K B]

/-- *A {lean}`K`-algebra topologically of finite type is a quotient of a Tate algebra*: there is a
surjective {lean}`K`-algebra map onto it from the Gauss-normed algebra
$`K\langle X_1, \ldots, X_n\rangle` of restricted power series, for some $`n`. -/
theorem IsTopologicallyFiniteType.exists_surjective_algHom
    (h : IsTopologicallyFiniteType (algebraMap K B)) :
    ∃ (n : ℕ) (φ : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1) →ₐ[K] B),
      Function.Surjective φ := by
  obtain ⟨n, π', hπ⟩ := h.isStrictlyTopologicallyFiniteType.exists_surjective_algHom
  exact ⟨n, π'.comp restrictedMvPowerSeriesCompletionGaussAlgEquiv.symm.toAlgHom,
    by
      rw [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
      exact hπ.comp restrictedMvPowerSeriesCompletionGaussAlgEquiv.symm.surjective⟩

/-- *Wedhorn, Proposition 5.61.* Over a complete nonarchimedean field {lean}`K`, the residue field
$`B / m` of every maximal ideal of a {lean}`K`-algebra {lean}`B` topologically of finite type is a
finite extension of {lean}`K`. -/
theorem IsTopologicallyFiniteType.finite_quotient_of_isMaximal
    (h : IsTopologicallyFiniteType (algebraMap K B)) (m : Ideal B) [m.IsMaximal] :
    Module.Finite K (B ⧸ m) := by
  obtain ⟨n, φ, hφ⟩ := h.exists_surjective_algHom
  exact MvPowerSeries.finite_quotient_of_surjective hφ m

end TauCeti.Huber
