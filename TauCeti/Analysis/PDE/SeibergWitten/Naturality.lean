/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.QuadraticTwoForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
-- Private: the intertwining of the whole Clifford algebra is used only inside proofs.
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the Clifford map and of the quadratic two-form

Let $`W` and $`W'` be Hermitian Clifford modules over oriented real inner product spaces $`V` and
$`V'` of dimension four, for quadratic forms $`Q` and $`Q'` (in the Seiberg–Witten setting
$`Q(v) = -\|v\|^2` and $`Q'(v) = -\|v\|^2`). Let $`f : V \simeq V'` be a linear isometry carrying
the orientation $`o` to $`o'`, and $`U : W \simeq W'` an equivalence intertwining Clifford
multiplication along $`f`:

  $`U c(v) = c'(f(v)) U` for all $`v \in V`.

No normalization of $`Q` and $`Q'` is assumed: unless $`W = 0`, the intertwining forces
$`Q'(f(v)) = Q(v)` ({name}`CliffordAlgebra.map_app_of_forall_ι`), so $`f` is an isometry of the
quadratic forms, and if $`W = 0` every statement below is trivial.

Such pairs $`(f, U)` are the transition data of a $`\operatorname{Spin}^c` structure. For an element
$`[s, z]` of $`\operatorname{Spin}^c(4)` acting on one spinor module, $`f` is the rotation of $`s`
and $`U = z \rho(s)`; for a change of frame, $`f` and $`U` compare two fibres. The equivariance of
the pointwise algebra of the Seiberg–Witten equations under these pairs is what lets it be assembled
into bundle maps.

By {name}`CliffordAlgebra.comp_chirality_eq_chirality_comp`, $`U` intertwines the chirality
elements, so it restricts to $`U^+ : W^+ \simeq W'^+`
({name}`CliffordAlgebra.positiveHalfSpinorsEquiv`). This file proves the naturality under $`(f, U)`
of the Clifford map $`C : \alpha \mapsto C(i\alpha)`
({name}`TauCeti.SeibergWitten.cliffordRestriction`), of its adjoint $`\tau = C^*`
({name}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint`) and, for unitary $`U`, of the quadratic
two-form $`q(\psi) = \tau(Q_0(\psi)) / 4` ({name}`TauCeti.SeibergWitten.quadraticTwoForm`) and its
polarization, which is the real derivative of $`q`. Two-forms are transported by $`\Lambda^2 f`,
which preserves the self-dual forms since $`f` commutes with the Hodge stars
({name}`Orientation.hodgeStar_map`).

## Main results

* {forward}`TauCeti.SeibergWitten.cliffordRestriction_map`:
  $`C'(i \Lambda^2 f\, \alpha) = U^+ C(i\alpha) (U^+)^{-1}`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint_conjContinuousAlgEquiv`:
  $`\tau'(U^+ T (U^+)^{-1}) = \Lambda^2 f\, \tau(T)` for every endomorphism $`T` of $`W^+`.
* {forward}`TauCeti.SeibergWitten.quadraticTwoForm_positiveHalfSpinorsEquiv`:
  $`q'(U^+ \psi) = \Lambda^2 f\, q(\psi)` for unitary $`U`; this is the $`\operatorname{Spin}^c`
  equivariance of $`q`.
* {forward}`TauCeti.SeibergWitten.quadraticTwoFormPolar_positiveHalfSpinorsEquiv`: the same for the
  polarization of $`q`, $`q'(U^+ \psi, U^+ \varphi) = \Lambda^2 f\, q(\psi, \varphi)`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Fact (finrank ℝ V' = 4)]
  {Q' : QuadraticForm ℝ V'} {o' : Orientation ℝ V' (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q' →ₐ[ℝ] Module.End ℂ W'}
  {f : V ≃ₗᵢ[ℝ] V'} (ho : o.map (Fin 4) f.toLinearEquiv = o')

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V' := .of_fact_finrank_eq_succ 3

/-! ### The Clifford map and its adjoint -/

section Linear

variable {U : W ≃ₗ[ℂ] W'}
  (hU : ∀ v, U.toLinearMap ∘ₗ ρ (ι Q v) = ρ' (ι Q' (f v)) ∘ₗ U.toLinearMap)

include ho hU in
/-- *Naturality of the Clifford map*: for an equivalence {lean}`U` intertwining Clifford
multiplication along an orientation-preserving isometry {lean}`f`,
$`C'(i \Lambda^2 f\, \alpha) = U^+ C(i\alpha) (U^+)^{-1}` on the positive half-spinors. No
normalization of the quadratic forms is needed. -/
theorem cliffordRestriction_map (x : ⋀[ℝ]^2 V) :
    cliffordRestriction o' ρ' (exteriorPower.map 2 f.toLinearMap x) =
      ContinuousLinearEquiv.conjContinuousAlgEquiv
        (positiveHalfSpinorsEquiv o ρ o' ρ' U
          (comp_chirality_eq_chirality_comp ho hU)).toContinuousLinearEquiv
        (cliffordRestriction o ρ x) := by
  ext ψ'
  -- If `W = 0`, then `W' = 0` and there is nothing to prove.
  rcases subsingleton_or_nontrivial W with hW | hW
  · have : Subsingleton W' := U.symm.toEquiv.subsingleton
    exact Subsingleton.elim _ _
  -- Otherwise `U` is nonzero, so it forces `Q' (f v) = Q v`: `f` is an isometry of the forms.
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let e : Q.IsometryEquiv Q' :=
    { f.toLinearEquiv with map_app' := map_app_of_forall_ι hU (U.map_ne_zero_iff.2 hw) }
  have h := LinearMap.congr_fun (comp_eq_map_comp_of_forall_ι
    (f := e.toIsometry) hU (bivectorExterior Q x))
  -- The isometry of quadratic forms has the same underlying linear map as `f`.
  have hf : e.toIsometry.toLinearMap = f.toLinearMap := rfl
  rw [map_bivectorExterior, hf] at h
  have hψ := h (U.symm ψ')
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hψ
  simp [hψ]

include ho hU in
/-- *Naturality of the adjoint $`\tau = C^*` of the Clifford map*: for an equivalence {lean}`U`
intertwining Clifford multiplication along an orientation-preserving isometry {lean}`f`,
$`\tau'(U^+ T (U^+)^{-1}) = \Lambda^2 f\, \tau(T)` for every endomorphism {lean}`T` of the positive
half-spinors. -/
theorem cliffordRestrictionAdjoint_conjContinuousAlgEquiv (hkl : 2 + 2 = finrank ℝ V)
    (hkl' : 2 + 2 = finrank ℝ V')
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    (cliffordRestrictionAdjoint o' ρ' hkl'
        (ContinuousLinearEquiv.conjContinuousAlgEquiv
          (positiveHalfSpinorsEquiv o ρ o' ρ' U
            (comp_chirality_eq_chirality_comp ho hU)).toContinuousLinearEquiv T) :
        ⋀[ℝ]^2 V') =
      exteriorPower.map 2 f.toLinearMap (cliffordRestrictionAdjoint o ρ hkl T) := by
  set e := positiveHalfSpinorsEquiv o ρ o' ρ' U (comp_chirality_eq_chirality_comp ho hU)
  have hinj : Function.Injective (exteriorPower.map 2 f.toLinearMap) :=
    exteriorPower.map_injective_field f.injective
  -- `⋀²f` commutes with the Hodge stars, so it maps the self-dual forms of `V` onto those of `V'`.
  have hmem (y : ⋀[ℝ]^2 V) :
      exteriorPower.map 2 f.toLinearMap y ∈
          Module.End.eigenspace (o'.hodgeStar hkl' : Module.End ℝ (⋀[ℝ]^2 V')) 1 ↔
        y ∈ Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 := by
    subst ho
    simp only [Module.End.mem_eigenspace_iff, one_smul, LinearEquiv.coe_toLinearMap,
      o.hodgeStar_map f hkl hkl', hinj.eq_iff]
  set τT := cliffordRestrictionAdjoint o ρ hkl T
  suffices h : cliffordRestrictionAdjoint o' ρ' hkl'
      (e.toContinuousLinearEquiv.conjContinuousAlgEquiv T) = ⟨_, (hmem τT).2 τT.property⟩ from
    congrArg Subtype.val h
  -- Test against a self-dual form `β' = ⋀²f β` of `V'`.
  refine ext_inner_right ℝ fun β' ↦ ?_
  obtain ⟨β, hβ⟩ := exteriorPower.map_surjective (n := 2) f.surjective (β' : ⋀[ℝ]^2 V')
  have hβmem := (hmem β).1 (hβ ▸ β'.property)
  have hβ' : β' = ⟨_, (hmem β).2 hβmem⟩ := Subtype.ext hβ.symm
  rw [inner_cliffordRestrictionAdjoint_left, Submodule.coe_inner, hβ',
    cliffordRestriction_map ho hU β, ContinuousLinearEquiv.trace_conjContinuousAlgEquiv_mul]
  -- `⋀²f` preserves the inner product; `f.toLinearIsometry` has underlying linear map `f`.
  exact ((exteriorPower.inner_map_map f.toLinearIsometry _ _).trans
    (inner_cliffordRestrictionAdjoint_left o ρ hkl T ⟨β, hβmem⟩)).symm

end Linear

/-! ### The quadratic two-form -/

section Isometry

variable {U : W ≃ₗᵢ[ℂ] W'}
  (hU : ∀ v, U.toLinearEquiv.toLinearMap ∘ₗ ρ (ι Q v) =
    ρ' (ι Q' (f v)) ∘ₗ U.toLinearEquiv.toLinearMap)

omit [FiniteDimensional ℂ W'] in
include ho hU in
/-- The restriction of a unitary Clifford intertwiner conjugates $`Q_0`:
$`Q_0(U^+ \psi) = U^+ Q_0(\psi) U^{+-1}`. -/
private theorem quadraticEnd_positiveHalfSpinorsEquiv (ψ : positiveHalfSpinors o ρ) :
    quadraticEnd (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
        (comp_chirality_eq_chirality_comp ho hU) ψ) =
      ContinuousLinearEquiv.conjContinuousAlgEquiv
        (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
          (comp_chirality_eq_chirality_comp ho hU)).toContinuousLinearEquiv
        (quadraticEnd ψ) := by
  ext φ'
  simp [Submodule.coe_inner, LinearIsometryEquiv.inner_map_eq_flip]

omit [FiniteDimensional ℂ W'] in
include ho hU in
/-- The restriction of a unitary Clifford intertwiner conjugates the polarization $`B` of $`Q_0`:
$`B(U^+ \psi, U^+ \varphi) = U^+ B(\psi, \varphi) U^{+-1}`. -/
private theorem quadraticEndPolar_positiveHalfSpinorsEquiv (ψ φ : positiveHalfSpinors o ρ) :
    quadraticEndPolar
        (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
          (comp_chirality_eq_chirality_comp ho hU) ψ)
        (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
          (comp_chirality_eq_chirality_comp ho hU) φ) =
      ContinuousLinearEquiv.conjContinuousAlgEquiv
        (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
          (comp_chirality_eq_chirality_comp ho hU)).toContinuousLinearEquiv
        (quadraticEndPolar ψ φ) := by
  ext χ'
  simp only [quadraticEndPolar_apply_apply, Submodule.coe_inner,
    coe_positiveHalfSpinorsEquiv_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_apply_apply, Complex.coe_smul,
    AddSubgroupClass.coe_sub, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul_of_tower,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    LinearEquiv.coe_toContinuousLinearEquiv_symm', coe_positiveHalfSpinorsEquiv_symm_apply,
    LinearIsometryEquiv.coe_symm_toLinearEquiv, LinearEquiv.coe_toContinuousLinearEquiv', map_sub,
    map_add, map_smul, sub_right_inj]
  -- `U` is complex-linear, so it commutes with the real scalar `Re⟪ψ, φ⟫`.
  conv_rhs =>
    rw [← Complex.coe_smul, map_smul, LinearIsometryEquiv.apply_symm_apply, Complex.coe_smul]

include ho hU in
/-- *$`\operatorname{Spin}^c` equivariance of the quadratic two-form*: for a unitary equivalence
{lean}`U` intertwining Clifford multiplication along an orientation-preserving isometry {lean}`f`,
$`q'(U^+ \psi) = \Lambda^2 f\, q(\psi)`. -/
theorem quadraticTwoForm_positiveHalfSpinorsEquiv (hkl : 2 + 2 = finrank ℝ V)
    (hkl' : 2 + 2 = finrank ℝ V') (ψ : positiveHalfSpinors o ρ) :
    (quadraticTwoForm o' ρ' hkl' (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
        (comp_chirality_eq_chirality_comp ho hU) ψ) : ⋀[ℝ]^2 V') =
      exteriorPower.map 2 f.toLinearMap (quadraticTwoForm o ρ hkl ψ) := by
  rw [quadraticTwoForm_def, quadraticTwoForm_def,
    quadraticEnd_positiveHalfSpinorsEquiv ho hU, Submodule.coe_smul,
    cliffordRestrictionAdjoint_conjContinuousAlgEquiv ho hU hkl hkl', Submodule.coe_smul,
    map_smul]

include ho hU in
/-- *Equivariance of the polarization of $`q`*, which is its real derivative: for a unitary
equivalence {lean}`U` intertwining Clifford multiplication along an orientation-preserving isometry
{lean}`f`, $`q'(U^+ \psi, U^+ \varphi) = \Lambda^2 f\, q(\psi, \varphi)`. -/
theorem quadraticTwoFormPolar_positiveHalfSpinorsEquiv (hkl : 2 + 2 = finrank ℝ V)
    (hkl' : 2 + 2 = finrank ℝ V') (ψ φ : positiveHalfSpinors o ρ) :
    (quadraticTwoFormPolar o' ρ' hkl'
        (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
          (comp_chirality_eq_chirality_comp ho hU) ψ)
        (positiveHalfSpinorsEquiv o ρ o' ρ' U.toLinearEquiv
          (comp_chirality_eq_chirality_comp ho hU) φ) : ⋀[ℝ]^2 V') =
      exteriorPower.map 2 f.toLinearMap (quadraticTwoFormPolar o ρ hkl ψ φ) := by
  rw [quadraticTwoFormPolar_apply, quadraticTwoFormPolar_apply,
    quadraticEndPolar_positiveHalfSpinorsEquiv ho hU, Submodule.coe_smul,
    cliffordRestrictionAdjoint_conjContinuousAlgEquiv ho hU hkl hkl', Submodule.coe_smul,
    map_smul]

end Isometry

end TauCeti.SeibergWitten
