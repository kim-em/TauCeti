/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Commuting
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a Koszul complex by commuting automorphisms

Let $`D \colon \iota \to \operatorname{End}_R(M)` be a family of endomorphisms of a module $`M`, and
let $`u \colon \iota \to \operatorname{End}_R(M)` be a pairwise commuting family such that $`u(i)`
commutes with $`D(j)` whenever $`i \ne j`. Multiplying the coefficient of each index set $`J` of a
Koszul cochain by $`\prod_{i \in J} u i` ({forward}`TauCeti.koszulCochainTwist`) intertwines the
Koszul differentials of $`D` and of the twisted family $`i \mapsto u(i) \cdot D(i)`
({forward}`TauCeti.koszulCochainTwist_koszulCochainDifferential`).

If the $`u(i)` are automorphisms, the twist is a linear equivalence
({forward}`TauCeti.koszulCochainTwistEquiv`). It maps the cochains of each degree onto themselves
and the cocycles and coboundaries of $`D` onto those of the twisted family, so it induces an
isomorphism of Koszul cohomology ({forward}`TauCeti.koszulCohomologyTwistEquiv`). If the $`D(i)`
commute pairwise, so do the $`u(i) \cdot D(i)`
({name (scope := "TauCeti.Algebra.Group.Commute.Pairwise")}`Pairwise.pairwise_commute_mul` in
{module -checked}`TauCeti.Algebra.Group.Commute.Pairwise`).

No commutation of $`u(i)` with $`D(i)` is assumed. In the comparison of framed q-de Rham and de Rham
complexes after rationalisation, $`D(i)` is the partial derivative $`\partial_i` and $`u(i)` is a
power series in $`\partial_i \circ T_i`, which does not commute with $`\partial_i`.

## Main definitions

* {forward}`TauCeti.koszulCochainTwist`, applied to $`u` and a commutation hypothesis $`hu`: the
  twist of the Koszul cochains by a pairwise commuting family of endomorphisms $`u`, multiplying the
  coefficient of $`J` by $`\prod_{i \in J} u i`.
* {forward}`TauCeti.koszulCochainTwistEquiv`, applied to $`u` and $`hu`: the twist by a pairwise
  commuting family of automorphisms, as a linear equivalence.
* {forward}`TauCeti.koszulCohomologyTwistEquiv`: the isomorphism of Koszul cohomology induced by the
  twist.

## Main results

* {forward}`TauCeti.koszulCochainTwist_koszulCochainDifferential`,
  {forward}`TauCeti.koszulCochainTwistEquiv_koszulCochainDifferential`: the twist intertwines the
  Koszul differentials of $`D` and of $`i \mapsto u(i) \cdot D(i)`.
* {forward}`TauCeti.map_koszulCochainTwistEquiv_koszulCocycles`,
  {forward}`TauCeti.map_koszulCochainTwistEquiv_koszulCoboundaries`: the twist by automorphisms maps
  the cocycles and the coboundaries of $`D` onto those of the twisted family.

## References

* F. Wagner, _q-Hodge complexes over the Habiro ring_, arXiv:2510.04782v2, Appendix A,
  Paragraph A.8.
-/

public section

open Finset Function

namespace TauCeti

section AddCommMonoid

variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The *twist of the Koszul cochains* by a pairwise commuting family of endomorphisms {lean}`u`:
the coefficient of the index set $`J` is multiplied by $`\prod_{i \in J} u i`. -/
noncomputable def koszulCochainTwist (u : ι → Module.End R M) (hu : Pairwise (Commute on u)) :
    Module.End R (Finset ι → M) :=
  LinearMap.pi fun J ↦ J.noncommProd u (hu.set_pairwise _) ∘ₗ LinearMap.proj J

/-- The twist multiplies the coefficient of {lean}`J` by $`\prod_{i \in J} u i`. -/
@[simp]
theorem koszulCochainTwist_apply (u : ι → Module.End R M) (hu : Pairwise (Commute on u))
    (ω : Finset ι → M) (J : Finset ι) :
    koszulCochainTwist u hu ω J = J.noncommProd u (hu.set_pairwise _) (ω J) := by
  simp [koszulCochainTwist]

/-- The *twist of the Koszul cochains* by a pairwise commuting family of automorphisms {lean}`u`, as
a linear equivalence: the coefficient of $`J` is multiplied by the automorphism
$`\prod_{i \in J} u i`. -/
noncomputable def koszulCochainTwistEquiv (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) : (Finset ι → M) ≃ₗ[R] (Finset ι → M) :=
  LinearEquiv.piCongrRight fun J ↦
    LinearMap.GeneralLinearGroup.toLinearEquiv (J.noncommProd u (hu.set_pairwise _))

/-- The twist by a family of automorphisms is the twist by the underlying endomorphisms. -/
@[simp]
theorem coe_koszulCochainTwistEquiv (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) :
    ⇑(koszulCochainTwistEquiv u hu) =
      koszulCochainTwist (fun i ↦ (u i : Module.End R M)) (hu.mono fun _ _ h ↦ h.units_val) := by
  ext ω J
  have h := map_noncommProd J u (hu.set_pairwise _) (Units.coeHom (Module.End R M))
  simp only [Units.coeHom_apply] at h
  simp [koszulCochainTwistEquiv, h]

/-- The inverse of the twist multiplies the coefficient of {lean}`J` by
$`(\prod_{i \in J} u i)^{-1}`. -/
@[simp]
theorem koszulCochainTwistEquiv_symm_apply (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (ω : Finset ι → M) (J : Finset ι) :
    (koszulCochainTwistEquiv u hu).symm ω J =
      (((J.noncommProd u (hu.set_pairwise _))⁻¹ : (Module.End R M)ˣ) : Module.End R M) (ω J) := by
  simp [koszulCochainTwistEquiv, LinearEquiv.symm_apply_eq, ← mul_apply_eq_comp]

end AddCommMonoid

section AddCommGroup

variable {R ι M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- The twist preserves the degree of a Koszul cochain. -/
theorem koszulCochainTwist_mem_koszulCochains (u : ι → Module.End R M)
    (hu : Pairwise (Commute on u)) {q : ℕ} {ω : Finset ι → M} (hω : ω ∈ koszulCochains R ι M q) :
    koszulCochainTwist u hu ω ∈ koszulCochains R ι M q := by
  simp_all [mem_koszulCochains]

/-- The twist by a family of automorphisms maps the cochains of degree {lean}`q` onto themselves. -/
theorem map_koszulCochainTwistEquiv_koszulCochains (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (q : ℕ) :
    (koszulCochains R ι M q).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCochains R ι M q := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun ω hω ↦ ?_) fun ω hω ↦ ?_
  · simpa using koszulCochainTwist_mem_koszulCochains _ (hu.mono fun _ _ h ↦ h.units_val) hω
  · rw [Submodule.mem_map_equiv]
    simp_all [mem_koszulCochains]

variable [LinearOrder ι]

/-- *The twist intertwines the Koszul differentials.* Let {lean}`u` be a pairwise commuting family
of endomorphisms such that $`u(i)` commutes with $`D(j)` whenever $`i \ne j`. Multiplying the
coefficient of $`J` by $`\prod_{i \in J} u i` intertwines the Koszul differential of {lean}`D` with
that of the twisted family {lean}`fun i ↦ u i * D i`. -/
theorem koszulCochainTwist_koszulCochainDifferential (u : ι → Module.End R M)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i) (D j)) (ω : Finset ι → M) :
    koszulCochainTwist u hu (koszulCochainDifferential D ω) =
      koszulCochainDifferential (fun i ↦ u i * D i) (koszulCochainTwist u hu ω) := by
  classical
  funext J
  simp only [koszulCochainTwist_apply, koszulCochainDifferential_apply, map_sum, map_zsmul_unit]
  refine sum_congr rfl fun j hj ↦ congrArg _ ?_
  -- `∏_{i ∈ J} u i = u j * ∏_{i ∈ J.erase j} u i`, and `D j` commutes with the second factor.
  have hc : Commute ((J.erase j).noncommProd u (hu.set_pairwise _)) (D j) :=
    (noncommProd_commute _ _ _ _ fun i hi ↦ (huD (ne_of_mem_erase hi)).symm).symm
  have key : J.noncommProd u (hu.set_pairwise _) * D j =
      u j * D j * (J.erase j).noncommProd u (hu.set_pairwise _) := by
    rw [← mul_noncommProd_erase J hj u (hu.set_pairwise _)]
    exact hc.right_comm (u j)
  simpa only [mul_apply_eq_comp] using LinearMap.congr_fun key (ω (J.erase j))

/-- The twist by a family of automorphisms {lean}`u`, where $`u(i)` commutes with $`D(j)` whenever
$`i \ne j`, intertwines the Koszul differential of {lean}`D` with that of the twisted family
{lean}`fun i ↦ u i * D i`. -/
theorem koszulCochainTwistEquiv_koszulCochainDifferential (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) (ω : Finset ι → M) :
    koszulCochainTwistEquiv u hu (koszulCochainDifferential D ω) =
      koszulCochainDifferential (fun i ↦ (u i : Module.End R M) * D i)
        (koszulCochainTwistEquiv u hu ω) := by
  simpa using koszulCochainTwist_koszulCochainDifferential _ (hu.mono fun _ _ h ↦ h.units_val) D
    huD ω

/-- {name}`TauCeti.koszulCochainTwistEquiv_koszulCochainDifferential` as an equality of linear maps.
-/
theorem koszulCochainTwistEquiv_comp_koszulCochainDifferential (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) :
    (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) ∘ₗ
        koszulCochainDifferential D =
      koszulCochainDifferential (fun i ↦ (u i : Module.End R M) * D i) ∘ₗ
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) :=
  LinearMap.ext fun ω ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      koszulCochainTwistEquiv_koszulCochainDifferential u hu D huD ω

/-- The twist by a family of automorphisms {lean}`u`, where $`u(i)` commutes with $`D(j)` whenever
$`i \ne j`, maps the Koszul cocycles of {lean}`D` onto those of the twisted family
{lean}`fun i ↦ u i * D i`. -/
theorem map_koszulCochainTwistEquiv_koszulCocycles (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) (q : ℕ) :
    (koszulCocycles D q).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCocycles (fun i ↦ (u i : Module.End R M) * D i) q := by
  ext ω
  rw [Submodule.mem_map_equiv, mem_koszulCocycles, mem_koszulCocycles]
  refine and_congr ?_ ?_
  · rw [← Submodule.mem_map_equiv, map_koszulCochainTwistEquiv_koszulCochains]
  · rw [← (koszulCochainTwistEquiv u hu).map_eq_zero_iff,
      koszulCochainTwistEquiv_koszulCochainDifferential u hu D huD, LinearEquiv.apply_symm_apply]

/-- The twist by a family of automorphisms {lean}`u`, where $`u(i)` commutes with $`D(j)` whenever
$`i \ne j`, maps the Koszul coboundaries of {lean}`D` onto those of the twisted family
{lean}`fun i ↦ u i * D i`. -/
theorem map_koszulCochainTwistEquiv_koszulCoboundaries (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) (q : ℕ) :
    (koszulCoboundaries D q).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCoboundaries (fun i ↦ (u i : Module.End R M) * D i) q := by
  cases q with
  | zero => simp
  | succ q =>
    rw [koszulCoboundaries_succ, koszulCoboundaries_succ, ← Submodule.map_comp,
      koszulCochainTwistEquiv_comp_koszulCochainDifferential u hu D huD, Submodule.map_comp,
      map_koszulCochainTwistEquiv_koszulCochains]

end AddCommGroup

section Ring

variable {R ι M : Type*} [Ring R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  (u : ι → (Module.End R M)ˣ) (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
  (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j))

/-- *Twisting by commuting automorphisms does not change Koszul cohomology.* If {lean}`u` is a
pairwise commuting family of automorphisms such that $`u(i)` commutes with $`D(j)` whenever
$`i \ne j`, the twist of the Koszul cochains induces an isomorphism from the Koszul cohomology of
{lean}`D` in degree {lean}`q` to that of the twisted family {lean}`fun i ↦ u i * D i`. -/
noncomputable def koszulCohomologyTwistEquiv (q : ℕ) :
    (koszulCocycles D q ⧸ (koszulCoboundaries D q).comap (koszulCocycles D q).subtype) ≃ₗ[R]
      (koszulCocycles (fun i ↦ (u i : Module.End R M) * D i) q ⧸
        (koszulCoboundaries (fun i ↦ (u i : Module.End R M) * D i) q).comap
          (koszulCocycles (fun i ↦ (u i : Module.End R M) * D i) q).subtype) :=
  Submodule.Quotient.equiv _ _
    (((koszulCochainTwistEquiv u hu).submoduleMap (koszulCocycles D q)).trans
      (LinearEquiv.ofEq _ _ (map_koszulCochainTwistEquiv_koszulCocycles u hu D huD q))) (by
    ext ω
    simp [Submodule.mem_map_equiv, ← map_koszulCochainTwistEquiv_koszulCoboundaries u hu D huD])

/-- The isomorphism {name}`TauCeti.koszulCohomologyTwistEquiv` sends the class of a cocycle
{lean}`ω` to the class of its twist. -/
@[simp]
theorem koszulCohomologyTwistEquiv_mk (q : ℕ) (ω : koszulCocycles D q) :
    koszulCohomologyTwistEquiv u hu D huD q (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨koszulCochainTwistEquiv u hu ω, by
        rw [← map_koszulCochainTwistEquiv_koszulCocycles u hu D huD q]
        exact Submodule.mem_map_of_mem ω.prop⟩ := by
  simp only [koszulCohomologyTwistEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  exact congrArg _ (Subtype.ext (by
    simp only [LinearEquiv.coe_ofEq_apply, LinearEquiv.submoduleMap_apply]))

end Ring

end TauCeti
