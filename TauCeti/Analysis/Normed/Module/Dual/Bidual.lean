/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Analysis.Normed.Module.Dual.Bilinear
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Biduals of submodules and kernels of bidual adjoints

For a submodule $`S` of a seminormed space $`E` over a field satisfying {name}`IsRCLikeNormedField`,
Hahn–Banach identifies $`S^*` isometrically with $`E^* / S^{\perp}`
({name}`Submodule.quotientAnnihilatorEquivDual`), and quotient duality identifies
$`(E^* / S^{\perp})^*` isometrically with the double annihilator $`S^{\perp\perp}` of $`S` in
$`E\cdot\cdot` ({name}`Submodule.quotientDualEquivAnnihilator`). Composing the two identifies
$`S\cdot\cdot` isometrically with $`S^{\perp\perp}`, with underlying map the bidual adjoint
$`\operatorname{subtypeL}(S)^{**}` of the inclusion. Neither completeness of $`E` nor closedness of
$`S` is needed.

When $`T`, a continuous $`\Bbbk`-linear map from $`E` to $`F`, is a bounded operator between Banach
spaces with closed range, the closed-range theorem gives
$`\operatorname{range} T^* = (\ker T)^{\perp}`, so
$`\ker T^{**} = (\operatorname{range} T^*)^{\perp} = (\ker T)^{\perp\perp}`. Combined with the
submodule identification, $`\operatorname{subtypeL}(\ker T)^{**}` identifies $`(\ker T)\cdot\cdot`
isometrically with $`\ker T\cdot\cdot`. This pulls bidual-valued maps landing in $`\ker T\cdot\cdot`
(such as derivations into $`\ker \Delta\cdot\cdot` in the characterization of amenable Banach
algebras) back to $`(\ker T)\cdot\cdot` without requiring $`\ker T` to be complemented. Over a real
or complex normed field, the bidual map of an open continuous linear map is surjective.

## Main definitions

* {forward}`Submodule.bidualEquivDoubleAnnihilator`: the isometric equivalence of $`S^{**}` with
  $`S^{\perp\perp}`, linear over $`\Bbbk`,.
* {forward}`ContinuousLinearMap.bidualKerEquivKerPrecompPrecomp`: the isometric equivalence of
  $`(\ker T)^{**}` with $`\ker T^{**}`, linear over $`\Bbbk`, for a closed-range operator $`T`
  between Banach spaces.

## Main results

* {forward}`ContinuousLinearMap.surjective_precomp_precomp_of_isOpenMap`: surjectivity of the bidual
  map induced by an open continuous linear map.

* {forward}`Submodule.coe_bidualEquivDoubleAnnihilator`,
  {forward}`Submodule.norm_comp_precomp_subtypeL`,
  {forward}`Submodule.range_precomp_precomp_subtypeL`: $`\operatorname{subtypeL}(S)^{**}` is an
  isometry onto $`S^{\perp\perp}`.
* {forward}`ContinuousLinearMap.ker_precomp_precomp_eq_orthogonalBilin_orthogonalBilin_ker`:
  $`\ker T^{**} = (\ker T)^{\perp\perp}` when $`T` has closed range.

## References

* R. E. Megginson, _An Introduction to Banach Space Theory_, §2.6.
* W. Rudin, _Functional Analysis_, 2nd ed., Chapter 4.
-/

public section

-- Shorten instance search for submodules and operators on iterated duals.
attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The bidual of a submodule {lean}`S` is isometrically the double annihilator $`S^{\perp\perp}` in
$`E\cdot\cdot` (the annihilator in $`E\cdot\cdot` of the annihilator of {lean}`S` in $`E^*`). Its
underlying map into $`E\cdot\cdot` is the bidual adjoint of {lean}`S.subtypeL`. -/
noncomputable def bidualEquivDoubleAnnihilator (S : Submodule 𝕜 E) :
    StrongDual 𝕜 (StrongDual 𝕜 S) ≃ₗᵢ[𝕜]
      (S.orthogonalBilin (topDualPairing 𝕜 E).flip).orthogonalBilin
        (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip :=
  (S.quotientAnnihilatorEquivDual.precomp 𝕜).trans
    (S.orthogonalBilin (topDualPairing 𝕜 E).flip).quotientDualEquivAnnihilator

/-- {lean}`S.bidualEquivDoubleAnnihilator` evaluates on an ambient functional {lean}`f` by
restricting {lean}`f` to {lean}`S`. -/
@[simp]
theorem bidualEquivDoubleAnnihilator_apply (S : Submodule 𝕜 E) (Φ : StrongDual 𝕜 (StrongDual 𝕜 S))
    (f : StrongDual 𝕜 E) :
    (S.bidualEquivDoubleAnnihilator Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) f =
      Φ (f.comp S.subtypeL) := by
  simp [bidualEquivDoubleAnnihilator]

/-- Forgetting the double-annihilator subtype recovers the bidual adjoint of {lean}`S.subtypeL`. -/
theorem coe_bidualEquivDoubleAnnihilator (S : Submodule 𝕜 E) (Φ : StrongDual 𝕜 (StrongDual 𝕜 S)) :
    (S.bidualEquivDoubleAnnihilator Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) =
      ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 S.subtypeL) Φ := by
  ext f
  simp

/-- Evaluating {lean}`S.bidualEquivDoubleAnnihilator.symm` on the restriction of an ambient
functional {lean}`f` applies the ambient bidual element to {lean}`f`. -/
@[simp]
theorem bidualEquivDoubleAnnihilator_symm_apply_comp_subtypeL (S : Submodule 𝕜 E)
    (Ψ : (S.orthogonalBilin (topDualPairing 𝕜 E).flip).orthogonalBilin
      (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip)
    (f : StrongDual 𝕜 E) :
    S.bidualEquivDoubleAnnihilator.symm Ψ (f.comp S.subtypeL) =
      (Ψ : StrongDual 𝕜 (StrongDual 𝕜 E)) f := by
  simp [bidualEquivDoubleAnnihilator]

-- `ContinuousLinearMap.precomp_apply` simplifies `precomp 𝕜 (precomp 𝕜 S.subtypeL) Φ` to this LHS.
/-- Precomposing a bidual element of {lean}`S` with restriction $`E^* \to S^*` preserves norms. -/
@[simp]
theorem norm_comp_precomp_subtypeL (S : Submodule 𝕜 E) (Φ : StrongDual 𝕜 (StrongDual 𝕜 S)) :
    ‖Φ.comp (ContinuousLinearMap.precomp 𝕜 S.subtypeL)‖ = ‖Φ‖ := by
  rw [← ContinuousLinearMap.precomp_apply, ← coe_bidualEquivDoubleAnnihilator,
    Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- The range of the bidual adjoint of {lean}`S.subtypeL` is the double annihilator
$`S^{\perp\perp}` in $`E\cdot\cdot`. -/
theorem range_precomp_precomp_subtypeL (S : Submodule 𝕜 E) :
    (ContinuousLinearMap.precomp 𝕜
      (ContinuousLinearMap.precomp 𝕜 S.subtypeL : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 S)).range =
      (S.orthogonalBilin (topDualPairing 𝕜 E).flip).orthogonalBilin
        (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip := by
  ext Ψ
  constructor
  · rintro ⟨Φ, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, ← coe_bidualEquivDoubleAnnihilator]
    exact (S.bidualEquivDoubleAnnihilator Φ).property
  · intro hΨ
    refine ⟨S.bidualEquivDoubleAnnihilator.symm ⟨Ψ, hΨ⟩, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ← coe_bidualEquivDoubleAnnihilator,
      LinearIsometryEquiv.apply_symm_apply]

end Submodule

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} in
/-- The bidual is surjective if the map into the separated target is open. -/
theorem surjective_precomp_precomp_of_isOpenMap_separationQuotient
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : IsOpenMap ((SeparationQuotient.mkCLM 𝕜 F).comp T)) :
    Function.Surjective (precomp 𝕜 (T.precomp 𝕜) :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)) := by
  obtain ⟨C, _, hbound⟩ := T.exists_norm_le_mul_norm_precomp_of_isOpenMap_separationQuotient hT
  let A : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := T.precomp 𝕜
  exact ContinuousLinearMap.surjective_precomp_of_norm_le_mul_norm A (K := C) hbound

variable {𝕜 E F : Type*} in
/-- The bidual map of an open continuous linear map is surjective. -/
theorem surjective_precomp_precomp_of_isOpenMap
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : IsOpenMap T) :
    Function.Surjective (precomp 𝕜 (T.precomp 𝕜) :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)) :=
  T.surjective_precomp_precomp_of_isOpenMap_separationQuotient
    (SeparationQuotient.isOpenMap_mk.comp hT)

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- If a bounded operator between Banach spaces has closed range, the kernel of its bidual adjoint
is the double annihilator $`(\ker T)^{\perp\perp}` in $`E\cdot\cdot`. -/
theorem ker_precomp_precomp_eq_orthogonalBilin_orthogonalBilin_ker (T : E →L[𝕜] F)
    (hT : IsClosed (T.range : Set F)) :
    (precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
        StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)).ker =
      (T.ker.orthogonalBilin (topDualPairing 𝕜 E).flip).orthogonalBilin
        (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip := by
  rw [ker_precomp_eq_orthogonalBilin_range, T.range_precomp_eq_orthogonalBilin_ker hT]

/-- For a bounded operator {lean}`T` between Banach spaces with closed range, the bidual adjoint of
the inclusion of $`\ker T` identifies $`(\ker T)\cdot\cdot` isometrically with $`\ker T\cdot\cdot`.
-/
noncomputable def bidualKerEquivKerPrecompPrecomp (T : E →L[𝕜] F)
    (hT : IsClosed (T.range : Set F)) :
    StrongDual 𝕜 (StrongDual 𝕜 T.ker) ≃ₗᵢ[𝕜]
      (precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
        StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)).ker :=
  T.ker.bidualEquivDoubleAnnihilator.trans
    (LinearIsometryEquiv.ofEq (R' := 𝕜) _ _
      (T.ker_precomp_precomp_eq_orthogonalBilin_orthogonalBilin_ker hT).symm)

/-- {lean}`T.bidualKerEquivKerPrecompPrecomp` evaluates on an ambient functional {lean}`f` by
restricting {lean}`f` to $`\ker T`. -/
@[simp]
theorem bidualKerEquivKerPrecompPrecomp_apply (T : E →L[𝕜] F) (hT : IsClosed (T.range : Set F))
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 T.ker)) (f : StrongDual 𝕜 E) :
    (T.bidualKerEquivKerPrecompPrecomp hT Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) f =
      Φ (f.comp T.ker.subtypeL) := by
  simp [bidualKerEquivKerPrecompPrecomp]

/-- Forgetting the kernel subtype recovers the bidual adjoint of {lean}`T.ker.subtypeL`. -/
theorem coe_bidualKerEquivKerPrecompPrecomp (T : E →L[𝕜] F) (hT : IsClosed (T.range : Set F))
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 T.ker)) :
    (T.bidualKerEquivKerPrecompPrecomp hT Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) =
      precomp 𝕜 (precomp 𝕜 T.ker.subtypeL) Φ := by
  ext f
  simp

/-- Evaluating {lean}`(T.bidualKerEquivKerPrecompPrecomp hT).symm` on the restriction of an ambient
functional {lean}`f` applies the ambient bidual element to {lean}`f`. -/
@[simp]
theorem bidualKerEquivKerPrecompPrecomp_symm_apply_comp_subtypeL (T : E →L[𝕜] F)
    (hT : IsClosed (T.range : Set F))
    (Ψ : (precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)).ker)
    (f : StrongDual 𝕜 E) :
    (T.bidualKerEquivKerPrecompPrecomp hT).symm Ψ (f.comp T.ker.subtypeL) =
      (Ψ : StrongDual 𝕜 (StrongDual 𝕜 E)) f := by
  simp [bidualKerEquivKerPrecompPrecomp]

end ContinuousLinearMap
