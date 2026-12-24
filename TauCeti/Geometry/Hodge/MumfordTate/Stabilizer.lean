/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Stabilizer
public import TauCeti.Geometry.Hodge.MumfordTate.HodgeComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The subspaces stable under the Mumford–Tate group of a Hodge structure

Let $`V` be a rational Hodge structure, pure of weight $`n`, with a basis $`b` of $`V_{\mathbb{Q}}`,
so that $`\operatorname{GL}_V \cong \operatorname{GL}_d`. Its Mumford–Tate group
$`\operatorname{MT}(V) \subseteq \operatorname{GL}_d` is the smallest closed $`\mathbb{Q}`-subgroup
through whose real extension $`h_V : S \to \operatorname{GL}_{d,\mathbb{R}}` factors
({name}`TauCeti.Hodge.HodgeStructureOn.mumfordTateHopfIdeal`). This file proves that the rational
subspaces of $`V_{\mathbb{Q}}` stable under $`\operatorname{MT}(V)` are exactly the rational
sub-Hodge structures, which is
{forward}`TauCeti.Hodge.HodgeStructureOn.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_eq_iSup_inf_piece`.

This specializes the statement for an arbitrary homomorphism from the Deligne torus
({name}`TauCeti.DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_eq_iSup_inf_hodgeComponent`)
to $`h_V`. The identification $`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^d \simeq \mathbb{R}^d` is
a morphism of representations of $`S` ({forward}`TauCeti.Hodge.HodgeStructureOn.realComoduleHom`),
and the Hodge components of $`\mathbb{R}^d` are those of $`V`
({name}`TauCeti.Hodge.HodgeStructureOn.hodgeComponent_corestrictStandardComodule`).

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, p. 31 (the aside after Definition 2.16).
* P. Deligne, _Hodge cycles on abelian varieties_ (notes by J. S. Milne), §3, pp. 24–25.
-/

public section

open TauCeti.DeligneTorus TauCeti.GeneralLinear
open scoped TensorProduct

namespace TauCeti.Hodge.HodgeStructureOn

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
  (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {d : ℕ}
  (b : Module.Basis (Fin d) ℚ Vℚ) (hs : HodgeStructureOn Vℂ (latticeConjugation hℂ) n)

/-- The identification $`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^d \simeq \mathbb{R}^d`
intertwines the coaction of {name}`S` on the real extension of the standard representation through
$`h_V` with the coaction of {name}`S` on $`\mathbb{R}^d` through {name}`realCoordinateBialgHom`:
both send $`1 \otimes e_j` to $`\sum_i e_i \otimes h(X_{ij})`. -/
private theorem map_coact_realComodule :
    letI := standardComodule ℚ d
    TensorProduct.map (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).toLinearMap
        (LinearMap.id : S →ₗ[ℝ] S) ∘ₗ (realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)).coact =
      (corestrictStandardComodule ℝ d
        (hs.realCoordinateBialgHom (latticeConjugation_toEquiv_rationalBasis hℚ b))).coact ∘ₗ
        (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).toLinearMap := by
  let _ := standardComodule ℚ d
  let _ := standardComodule ℝ d
  let _ := Comodule.baseChange (R := ℚ) (H := coordinateHopfAlgebra ℚ d) (M := Fin d → ℚ) ℝ
  have hsingle (i : Fin d) :
      TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d) (1 ⊗ₜ Pi.single i 1) = Pi.single i 1 := by
    ext k
    simp [Pi.single_apply]
  refine TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext_ring <|
    (Pi.basisFun ℚ (Fin d)).ext fun j ↦ ?_
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [realComodule_def, Comodule.corestrict_coact_apply, Comodule.baseChange_coact,
    Comodule.baseChangeCoact_tmul, corestrictStandardComodule, Comodule.corestrict_coact_apply]
  simp only [Pi.basisFun_apply, standardComodule_coact, standardCoact_apply_basisFun,
    map_sum, TensorProduct.tmul_sum, hsingle,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, hsingle]
  congr 1
  exact hs.deligneHom_one_tmul_X hℚ b i j

/-- *The real representation of {name}`S` of a rational Hodge structure in coordinates.* For a basis
{lean}`b` of $`V_{\mathbb{Q}}`, the identification
$`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^d \simeq \mathbb{R}^d` is a morphism of representations
of {name}`S`, from the real extension of the standard representation of $`\operatorname{GL}_d`
restricted along $`h_V` ({name}`TauCeti.DeligneTorus.realComodule`) to $`\mathbb{R}^d` with
{name}`S` acting through {name}`TauCeti.Hodge.HodgeStructureOn.realCoordinateBialgHom` in the
induced basis of $`V_{\mathbb{C}}`. -/
noncomputable def realComoduleHom :
    letI := standardComodule ℚ d
    letI := realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)
    letI := corestrictStandardComodule ℝ d
      (hs.realCoordinateBialgHom (latticeConjugation_toEquiv_rationalBasis hℚ b))
    Comodule.Hom ℝ S (ℝ ⊗[ℚ] (Fin d → ℚ)) (Fin d → ℝ) :=
  letI := standardComodule ℚ d
  letI := realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)
  letI := corestrictStandardComodule ℝ d
    (hs.realCoordinateBialgHom (latticeConjugation_toEquiv_rationalBasis hℚ b))
  { toLinearMap := (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).toLinearMap
    map_coact := hs.map_coact_realComodule hℚ b }

/-- The underlying linear map of {name}`realComoduleHom` is
$`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^d \simeq \mathbb{R}^d`. -/
@[simp]
theorem realComoduleHom_toLinearMap :
    letI := standardComodule ℚ d
    letI := realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)
    letI := corestrictStandardComodule ℝ d
      (hs.realCoordinateBialgHom (latticeConjugation_toEquiv_rationalBasis hℚ b))
    (hs.realComoduleHom hℚ b).toLinearMap =
      (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).toLinearMap :=
  (rfl)

/-- {name}`realComoduleHom` acts as
$`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^d \simeq \mathbb{R}^d`. -/
@[simp]
theorem realComoduleHom_apply (x : ℝ ⊗[ℚ] (Fin d → ℚ)) :
    letI := standardComodule ℚ d
    letI := realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)
    letI := corestrictStandardComodule ℝ d
      (hs.realCoordinateBialgHom (latticeConjugation_toEquiv_rationalBasis hℚ b))
    hs.realComoduleHom hℚ b x = TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d) x :=
  (rfl)

/-- The complexification of $`\mathbb{R} \otimes W \subseteq \mathbb{R}^d`, carried to
$`V_{\mathbb{C}}` by the basis induced by {lean}`b`, is the complexification of the image of
{lean}`W` in $`V_{\mathbb{Q}}`. -/
private theorem map_tensorPiEquiv_baseChange_map_piScalarRight (W : Submodule ℚ (Fin d → ℚ)) :
    (((W.baseChange ℝ).map (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).toLinearMap).baseChange
        ℂ).map ((rationalBasis hℚ hℂ b).tensorPiEquiv ℝ).toLinearMap =
      rationalToComplexSubmodule hℚ hℂ (W.map b.equivFun.symm.toLinearMap) := by
  rw [rationalToComplexSubmodule_eq_span, ← W.span_eq, Submodule.baseChange_span,
    Submodule.map_span, Submodule.baseChange_span, Submodule.map_span, Submodule.span_eq,
    Submodule.map_coe, Set.image_image, Set.image_image, Set.image_image, Set.image_image]
  congr 2
  funext w
  simp only [TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply,
    TensorProduct.tmul_sum, map_sum]
  rw [TensorProduct.piScalarRight_one_tmul, Module.Basis.tensorPiEquiv_tmul, one_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rationalBasis_apply, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    TensorProduct.tmul_smul, ← algebraMap_smul ℂ (w i), map_smul, Function.comp_apply,
    ← IsScalarTower.algebraMap_apply ℚ ℝ ℂ]

/-- Reindexing the Hodge components of weight {lean}`n` by the pairs $`(p, q)` with $`p + q = n`. -/
private theorem iSup_inf_ite_piece (A : Submodule ℂ Vℂ) :
    (⨆ pq : ℤ × ℤ, A ⊓ if pq.1 + pq.2 = n then hs.piece pq.1 else ⊥) = ⨆ p, A ⊓ hs.piece p := by
  refine le_antisymm (iSup_le fun pq ↦ ?_) (iSup_le fun p ↦ ?_)
  · split_ifs
    · exact le_iSup (fun p ↦ A ⊓ hs.piece p) pq.1
    · simp
  · refine le_iSup_of_le (p, n - p) ?_
    simp

/-- *The sub-Hodge structures are the subspaces stable under the Mumford–Tate group.* In the
coordinates given by a basis {lean}`b` of $`V_{\mathbb{Q}}`, a subspace $`W \le \mathbb{Q}^d` is
stable under $`\operatorname{MT}(V)` (its stabilizer Hopf ideal lies below the Mumford–Tate ideal)
exactly when its image in $`V_{\mathbb{Q}}` is a rational sub-Hodge structure: the complexification
is the sum of its intersections with the $`H^{p,n-p}`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_eq_iSup_inf_piece
    (W : Submodule ℚ (Fin d → ℚ)) :
    letI := standardComodule ℚ d
    W.stabilizerHopfIdeal (coordinateHopfAlgebra ℚ d) ≤ hs.mumfordTateHopfIdeal hℚ b ↔
      rationalToComplexSubmodule hℚ hℂ (W.map b.equivFun.symm.toLinearMap) =
        ⨆ p, rationalToComplexSubmodule hℚ hℂ (W.map b.equivFun.symm.toLinearMap) ⊓
          hs.piece p := by
  let _ := standardComodule ℚ d
  let he := latticeConjugation_toEquiv_rationalBasis hℚ (hℂ := hℂ) b
  let _ := realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)
  let _ := corestrictStandardComodule ℝ d (hs.realCoordinateBialgHom he)
  set E := (rationalBasis hℚ hℂ b).tensorPiEquiv ℝ with hEdef
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom,
    DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff,
    ← Submodule.stabilizerHopfIdeal_map_of_injective (hs.realComoduleHom hℚ b)
      (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).injective,
    Submodule.stabilizerHopfIdeal_eq_bot_iff_eq_iSup_inf_hodgeComponent,
    ← (Submodule.map_injective_of_injective E.injective).eq_iff]
  have hE := map_tensorPiEquiv_baseChange_map_piScalarRight hℚ (hℂ := hℂ) b W
  rw [realComoduleHom_toLinearMap, Submodule.map_iSup]
  simp_rw [Submodule.map_inf (E : ℂ ⊗[ℝ] (Fin d → ℝ) →ₗ[ℂ] Vℂ) E.injective]
  rw [hE]
  simp_rw [hs.hodgeComponent_corestrictStandardComodule he, ← hEdef]
  have hmap (pq : ℤ × ℤ) :
      (if pq.1 + pq.2 = n then (hs.piece pq.1).map E.symm.toLinearMap else ⊥).map
          E.toLinearMap =
        if pq.1 + pq.2 = n then hs.piece pq.1 else ⊥ := by
    split_ifs
    · exact (Submodule.map_symm_eq_iff E).mp rfl
    · exact Submodule.map_bot _
  simp_rw [hmap]
  rw [iSup_inf_ite_piece]

end TauCeti.Hodge.HodgeStructureOn
