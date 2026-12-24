/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import TauCeti.Topology.Algebra.Module.Complement
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact sequence of a cylinder operator glued into the end of a band-chart domain

At the boundary of a one-dimensional moduli space of Floer solutions on a punctured Riemann surface,
a solution breaks off a Floer cylinder at one of its ends. The orientations of the moduli spaces
near the broken configuration are glued from those of the pieces through the exact sequence of
linear gluing, which relates the kernel and the cokernel of the glued operator to the stabilized
kernels of the pieces. This file sets up that sequence for a first-order operator on a domain $`U`
of the plane with a conformal band chart $`\varphi` of an end, into which end the operator of a
cylinder is glued, and the behaviour of the gluing map under a change of right inverse or of
stabilizers. The pair of pants and the PSS plane instantiate it with their end charts.

The setting is that of {module}`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel`. The
operator $`D` on $`U` and the operator $`D_N` of the cylinder, with coefficient fields $`M` and
$`N`, are stabilized by bounded linear maps $`\iota_1 : S_1 \to L^2(U)` and
$`\iota_2 : S_2 \to L^2`, with stabilized kernels $`E_1` and $`E_2`, and an operator $`D'` on $`U`
with coefficient field $`M'` is stabilized by the glued stabilizer $`j_R`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer` of $`\iota_1`, $`\iota_2` and $`R`), giving
$`A' (\xi, \sigma_1, \sigma_2) = D' \xi + j_R (\sigma_1, \sigma_2)` with kernel $`E'`. For a far-end
transfer $`\operatorname{Tr}` and a right inverse $`Q` of $`A'`, the gluing map
{name}`TauCeti.ConformalBandChart.endGluingKerMap` $`: E_1 \times E_2 \to E'` corrects the
pregluing along the range of $`Q`. None of the constructions here needs long necks, matching ends
or completeness.

* *Change of right inverse.* The gluing map is affine in the right inverse
  ({forward}`TauCeti.ConformalBandChart.endGluingKerMap_smul_add_smul`).
* *Change of stabilizers.* If the stabilizers factor as $`\iota_i = \iota_i' \circ \kappa_i`, a
  right inverse $`Q` of $`A'` gives the right inverse
  $`(id \times (\kappa_1 \times \kappa_2)) \circ Q` of the operator stabilized by the glued
  stabilizer of $`\iota_1'` and $`\iota_2'`
  ({forward}`TauCeti.ConformalBandChart.rightInverse_prodMap_comp_coprod_endGluedStabilizer`, an
  instance of {name}`ContinuousLinearMap.rightInverse_prodMap_comp_coprod`), whose gluing map
  extends that of $`Q` ({forward}`TauCeti.ConformalBandChart.endGluingKerMap_kerCoprodMap`) and
  moves stabilizer components only along the images of the $`\kappa_i`
  ({forward}`TauCeti.ConformalBandChart.endGluingKerMap_snd_sub_mem_range`).
* *The exact sequence.* Reading off the stabilizer components of the gluing map gives the
  obstruction map $`b_R : E_1 \times E_2 \to S_1 \times S_2`
  ({forward}`TauCeti.ConformalBandChart.endGluingObstruction`). Through a bijective gluing map, as
  it is for long necks
  ({name (scope := "TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index")}`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_bijective`),
  the exact sequence of the stabilization $`A'` becomes the exact sequence of linear gluing

  $`0 \to \ker D' \to E_1 \times E_2 \to S_1 \times S_2 \to \operatorname{coker}(D') \to 0`,

  with first map {forward}`TauCeti.ConformalBandChart.endGluingKerInclusion` and middle map $`b_R`
  ({forward}`TauCeti.ConformalBandChart.endGluingKerInclusion_injective`,
  {forward}`TauCeti.ConformalBandChart.exact_endGluingKerInclusion_endGluingObstruction`,
  {forward}`TauCeti.ConformalBandChart.exact_endGluingObstruction_parameterToCoker`); the last map
  is onto since $`A'` has the right inverse $`Q`
  ({name}`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`). The kernel and
  the cokernel of $`D'` split as $`E_1 \times E_2` and $`S_1 \times S_2` exactly when $`b_R`
  vanishes ({forward}`TauCeti.ConformalBandChart.endGluingKerInclusion_surjective_iff`,
  {forward}`TauCeti.ConformalBandChart.parameterToCoker_injective_iff_endGluingObstruction_eq_zero`).
  Nothing here uses the geometry of the end beyond the bijectivity of the gluing map: these are
  instances of the exact sequence of a stabilization read through an isomorphism of its kernel
  ({name}`ContinuousLinearMap.exact_symm_comp_kerCoprodHom_parameterProj_comp`,
  {name}`ContinuousLinearMap.exact_parameterProj_comp_parameterToCoker`).

These are the analogues, for a cylinder glued into the end of a band-chart domain, of the gluing map
and exact sequence of two operators glued over the strip
({name (scope := "TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap")}`TauCeti.StripSobolev.gluingKerMap_smul_add_smul`,
{name (scope := "TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap")}`TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`),
and the proofs follow theirs.

## Main definitions

* {forward}`TauCeti.ConformalBandChart.endGluingObstruction`: the obstruction map
  $`b_R : E_1 \times E_2 \to S_1 \times S_2`.
* {forward}`TauCeti.ConformalBandChart.endGluingKerInclusion`: the map
  $`\ker D' \to E_1 \times E_2`.

## Main results

* {forward}`TauCeti.ConformalBandChart.endGluingKerMap_smul_add_smul`: the gluing map is affine in
  the right inverse.
* {forward}`TauCeti.ConformalBandChart.endGluingKerMap_kerCoprodMap`,
  {forward}`TauCeti.ConformalBandChart.endGluingKerMap_snd_sub_mem_range`: the gluing map under
  enlarging the stabilizers.
* {forward}`TauCeti.ConformalBandChart.exact_endGluingKerInclusion_endGluingObstruction`,
  {forward}`TauCeti.ConformalBandChart.exact_endGluingObstruction_parameterToCoker`: the exact
  sequence of linear gluing.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

open StripSobolev

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {ρ : ℝ × ℝ → ℝ}

/-! ### The gluing map under a change of right inverse -/

/-- *The gluing map at an end is affine in the right inverse.* For right inverses {lean}`Q` and
{lean}`Q'` of the stabilized glued operator $`A'` and $`a + b = 1`, the combination
{lean}`a • Q + b • Q'` is again a right inverse
({name}`ContinuousLinearMap.rightInverse_smul_add_smul`), and its gluing map is {lean}`a` times the
gluing map of {lean}`Q` plus {lean}`b` times that of {lean}`Q'`. -/
theorem endGluingKerMap_smul_add_smul {R : ℝ}
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    (M N : ℝ × ℝ → V × V × V →L[ℝ] W)
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    {Q Q' : Lp W 2 (volume.restrict U) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R)))
    {a b : ℝ} (hab : a + b = 1)
    (k : (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          ι₁).ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker) :
    Φ.endGluingKerMap Tr M N
        (ContinuousLinearMap.rightInverse_smul_add_smul hQ hQ' hab) k =
      a • Φ.endGluingKerMap Tr M N hQ k +
        b • Φ.endGluingKerMap Tr M N hQ' k := by
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  refine Subtype.ext ?_
  simp only [coe_endGluingKerMap_apply, add_apply, FunLike.coe_smul,
    Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul]
  module

/-! ### The gluing map under a change of stabilizers -/

section Enlargement

variable {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
  [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] {R : ℝ}
  {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ}
  {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W}
  {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
  {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
  {ι₁' : S₁' →L[ℝ] Lp W 2 (volume.restrict U)}
  {ι₂' : S₂' →L[ℝ] Lp W 2 stripMeasure} {κ₁ : S₁ →L[ℝ] S₁'} {κ₂ : S₂ →L[ℝ] S₂'}

/-- *The pregluing at an end commutes with maps of the stabilizing spaces.* Applying {lean}`κ₁` and
{lean}`κ₂` to the stabilizer components of the two pieces applies $`\kappa_1 \times \kappa_2` to the
stabilizer component of their pregluing, and leaves its section component unchanged. -/
theorem endPreglue_prodMap_prodMap (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    (R : ℝ) (κ₁ : S₁ →L[ℝ] S₁') (κ₂ : S₂ →L[ℝ] S₂') (ξ₁ : ConformalSobolev.H1 V U ρ)
    (σ₁ : S₁) (ξ₂ : CylinderSobolev.H1 V) (σ₂ : S₂) :
    endPreglue Tr R ((ξ₁, κ₁ σ₁), (ξ₂, κ₂ σ₂)) =
      (ContinuousLinearMap.id ℝ _).prodMap (κ₁.prodMap κ₂)
        (endPreglue Tr R ((ξ₁, σ₁), (ξ₂, σ₂))) := by
  obtain ⟨B, hβB, hβ'B⟩ : ∃ B, (∀ s, |slowCutoff R s| ≤ B) ∧ ∀ s, |deriv (slowCutoff R) s| ≤ B :=
    ⟨_, fun s ↦ by rw [slowCutoff_apply]; exact abs_neckCutoff_le_add _ _,
      fun s ↦ by rw [deriv_slowCutoff]; exact abs_deriv_neckCutoff_le_add _ _⟩
  rw [endPreglue_apply Tr (contDiff_slowCutoff R) hβB hβ'B,
    endPreglue_apply Tr (contDiff_slowCutoff R) hβB hβ'B]
  simp

/-- *Enlarging the glued stabilizer.* If the stabilizers factor as
$`\iota_i = \iota_i' \circ \kappa_i`, the glued stabilizer of {lean}`ι₁'` and {lean}`ι₂'` factors as
the glued stabilizer of {lean}`ι₁` and {lean}`ι₂` followed by $`\kappa_1 \times \kappa_2`. -/
theorem endGluedStabilizer_prodMap_apply (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) (σ : S₁ × S₂) :
    Φ.endGluedStabilizer ι₁' ι₂' R (κ₁.prodMap κ₂ σ) =
      Φ.endGluedStabilizer ι₁ ι₂ R σ := by
  simp [hκ₁, hκ₂]

/-- *Enlarging the stabilizers of a right inverse.* If the stabilizers factor as
$`\iota_i = \iota_i' \circ \kappa_i`, a right inverse {lean}`Q` of the stabilized glued operator
$`A'` gives the right inverse $`(id \times (\kappa_1 \times \kappa_2)) \circ Q` of the operator
stabilized by the glued stabilizer of {lean}`ι₁'` and {lean}`ι₂'`
({name}`ContinuousLinearMap.rightInverse_prodMap_comp_coprod`). -/
theorem rightInverse_prodMap_comp_coprod_endGluedStabilizer (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    {Q : Lp W 2 (volume.restrict U) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R))) :
    Function.RightInverse (((ContinuousLinearMap.id ℝ _).prodMap (κ₁.prodMap κ₂)).comp Q)
      (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          (Φ.endGluedStabilizer ι₁' ι₂' R)) :=
  ContinuousLinearMap.rightInverse_prodMap_comp_coprod (Φ.endGluedStabilizer_prodMap_apply hκ₁ hκ₂)
    hQ

/-- *The gluing map at an end commutes with enlarging the stabilizers.* If the stabilizers factor as
$`\iota_i = \iota_i' \circ \kappa_i`, the gluing map along the enlarged right inverse
$`(id \times (\kappa_1 \times \kappa_2)) \circ Q`
({name}`TauCeti.ConformalBandChart.rightInverse_prodMap_comp_coprod_endGluedStabilizer`) restricts,
on the stabilized kernels of the smaller stabilizers embedded by
$`(\xi, \sigma) \mapsto (\xi, \kappa \sigma)` ({name}`ContinuousLinearMap.kerCoprodMap`), to the
gluing map along {lean}`Q`. -/
theorem endGluingKerMap_kerCoprodMap (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    {Q : Lp W 2 (volume.restrict U) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R)))
    (k₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker)
    (k₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker) :
    Φ.endGluingKerMap Tr M N
        (Φ.rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ)
        (ContinuousLinearMap.kerCoprodMap _ (ι := (κ₁ : S₁ →ₗ[ℝ] S₁')) hκ₁ k₁,
          ContinuousLinearMap.kerCoprodMap _ (ι := (κ₂ : S₂ →ₗ[ℝ] S₂')) hκ₂ k₂) =
      ContinuousLinearMap.kerCoprodMap _
        (ι := ((κ₁ : S₁ →ₗ[ℝ] S₁').prodMap (κ₂ : S₂ →ₗ[ℝ] S₂')))
        (fun σ ↦ by simp [hκ₁, hκ₂])
        (Φ.endGluingKerMap Tr M N hQ (k₁, k₂)) := by
  refine Subtype.ext ?_
  simp only [coe_endGluingKerMap_apply, ContinuousLinearMap.coe_kerCoprodMap,
    ContinuousLinearMap.coe_coe]
  simp only [endPreglue_prodMap_prodMap,
    ContinuousLinearMap.coprod_apply_prodMap (Φ.endGluedStabilizer_prodMap_apply hκ₁ hκ₂),
    ContinuousLinearMap.comp_apply, ← map_sub]
  simp only [ContinuousLinearMap.coe_prodMap', LinearMap.prodMap_apply, Prod.map_apply',
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, Prod.mk.eta]

/-- Along the enlarged right inverse $`(id \times (\kappa_1 \times \kappa_2)) \circ Q`, the gluing
map at an end changes the stabilizer components of its argument only by elements of the images of
{lean}`κ₁` and {lean}`κ₂`. -/
theorem endGluingKerMap_snd_sub_mem_range (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    {Q : Lp W 2 (volume.restrict U) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R)))
    (k : (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          ι₁').ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂').ker) :
    (Φ.endGluingKerMap Tr M N
        (Φ.rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ) k :
          ConformalSobolev.H1 V U ρ × (S₁' × S₂')).2.1 -
        (k.1 : ConformalSobolev.H1 V U ρ × S₁').2 ∈
          LinearMap.range (κ₁ : S₁ →ₗ[ℝ] S₁') ∧
      (Φ.endGluingKerMap Tr M N
        (Φ.rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ) k :
          ConformalSobolev.H1 V U ρ × (S₁' × S₂')).2.2 -
        (k.2 : CylinderSobolev.H1 V × S₂').2 ∈ LinearMap.range (κ₂ : S₂ →ₗ[ℝ] S₂') := by
  simp only [coe_endGluingKerMap_apply, Prod.snd_sub, Prod.fst_sub,
    endPreglue_apply_snd,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_snd,
    Prod.map_fst, sub_sub_cancel_left]
  exact ⟨⟨_, map_neg κ₁ _⟩, ⟨_, map_neg κ₂ _⟩⟩

end Enlargement

/-! ### The obstruction map and the exact sequence of linear gluing -/

section ExactSequence

open ContinuousLinearMap

variable {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {R : ℝ}
  {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W}
  {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
  {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
  {Q : Lp W 2 (volume.restrict U) →L[ℝ]
    ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
  (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
    M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
      (Φ.endGluedStabilizer ι₁ ι₂ R)))

variable (Tr M N) in
/-- *The obstruction map of linear gluing at an end.* The map
$`b_R : E_1 \times E_2 \to S_1 \times S_2` reading off the stabilizer components of the gluing map
({name}`TauCeti.ConformalBandChart.endGluingKerMap`): the pregluing keeps the stabilizer components
$`(\sigma_1, \sigma_2)` of the two pieces, and $`b_R` records them after the correction along the
range of {lean}`Q` ({forward}`TauCeti.ConformalBandChart.endGluingObstruction_apply`). When the
gluing map is bijective, $`b_R` is the middle map of the exact sequence
$`0 \to \ker D' \to E_1 \times E_2 \to S_1 \times S_2 \to \operatorname{coker}(D') \to 0`
({forward}`TauCeti.ConformalBandChart.exact_endGluingKerInclusion_endGluingObstruction`,
{forward}`TauCeti.ConformalBandChart.exact_endGluingObstruction_parameterToCoker`). -/
def endGluingObstruction :
    (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          ι₁).ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker →L[ℝ]
    S₁ × S₂ :=
  (parameterProj ((jetOperator 2 (volume.restrict U) M').comp
    (ConformalSobolev.H1 V U ρ).subtypeL)
      (Φ.endGluedStabilizer ι₁ ι₂ R)).comp
        (Φ.endGluingKerMap Tr M N hQ)

/-- The obstruction map at an end is the stabilizer component $`(\sigma_1, \sigma_2) - (Q(A'(p)))_2`
of the gluing map, for the pregluing $`p` of $`((\xi_1, \sigma_1), (\xi_2, \sigma_2))`. -/
theorem endGluingObstruction_apply
    (k : (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          ι₁).ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker) :
    Φ.endGluingObstruction Tr M N hQ k =
      ((k.1 : ConformalSobolev.H1 V U ρ × S₁).2,
        (k.2 : CylinderSobolev.H1 V × S₂).2) -
      (Q ((((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          (Φ.endGluedStabilizer ι₁ ι₂ R))
            (endPreglue Tr R
              ((k.1 : _ × S₁), (k.2 : CylinderSobolev.H1 V × S₂))))).2 := by
  simp [endGluingObstruction]

/-- *The kernel of the glued operator in the kernels of the pieces.* When the gluing map
$`E_1 \times E_2 \to E'` at an end is bijective, the map $`\ker D' \to E_1 \times E_2` sending
$`\xi` to the preimage of $`(\xi, 0) \in E'` under the gluing map
({forward}`TauCeti.ConformalBandChart.endGluingKerMap_endGluingKerInclusion`). It is the first map
of the exact sequence of linear gluing. -/
noncomputable def endGluingKerInclusion
    (h : Function.Bijective (Φ.endGluingKerMap Tr M N hQ)) :
    ((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).ker →ₗ[ℝ]
      (((jetOperator 2 (volume.restrict U) M).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod
            ι₁).ker ×
        (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker :=
  (LinearEquiv.ofBijective
    (Φ.endGluingKerMap Tr M N hQ).toLinearMap
      h).symm.toLinearMap ∘ₗ
    (kerCoprodHom ((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL)
        (Φ.endGluedStabilizer ι₁ ι₂ R)).toLinearMap

/-- The gluing map at an end sends the image of $`\xi \in \ker D'` in $`E_1 \times E_2` to
$`(\xi, 0) \in E'`. -/
theorem endGluingKerMap_endGluingKerInclusion
    (h : Function.Bijective (Φ.endGluingKerMap Tr M N hQ))
    (ξ : ((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).ker) :
    Φ.endGluingKerMap Tr M N hQ
        (Φ.endGluingKerInclusion hQ h ξ) =
      kerCoprodHom ((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL)
          (Φ.endGluedStabilizer ι₁ ι₂ R) ξ :=
  (LinearEquiv.ofBijective
    (Φ.endGluingKerMap Tr M N hQ).toLinearMap
      h).apply_symm_apply _

/-- *Exactness at $`\ker D'`.* The map $`\ker D' \to E_1 \times E_2` is injective. -/
theorem endGluingKerInclusion_injective
    (h : Function.Bijective (Φ.endGluingKerMap Tr M N hQ)) :
    Function.Injective (Φ.endGluingKerInclusion hQ h) :=
  injective_symm_comp_kerCoprodHom _ _ _

/-- *Exactness at $`E_1 \times E_2`.* When the gluing map at an end is bijective, the elements of
$`E_1 \times E_2` with vanishing obstruction are exactly the images of $`\ker D'`. -/
theorem exact_endGluingKerInclusion_endGluingObstruction
    (h : Function.Bijective (Φ.endGluingKerMap Tr M N hQ)) :
    Function.Exact (Φ.endGluingKerInclusion hQ h) (Φ.endGluingObstruction Tr M N hQ) :=
  exact_symm_comp_kerCoprodHom_parameterProj_comp _ _
    (LinearEquiv.ofBijective
      (Φ.endGluingKerMap Tr M N hQ).toLinearMap h)

/-- *Exactness at $`S_1 \times S_2`.* When the gluing map at an end is onto, the obstructions are
exactly the stabilizer directions whose images vanish in the cokernel
$`L^2 / \operatorname{range}(D')`. Together with the surjectivity of
$`S_1 \times S_2 \to \operatorname{coker}(D')`
({name}`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`, as $`A'` has the
right inverse {lean}`Q`), this completes the exact sequence
$`0 \to \ker D' \to E_1 \times E_2 \to S_1 \times S_2 \to \operatorname{coker}(D') \to 0`. -/
theorem exact_endGluingObstruction_parameterToCoker
    (h : Function.Surjective (Φ.endGluingKerMap Tr M N hQ)) :
    Function.Exact (Φ.endGluingObstruction Tr M N hQ)
      (parameterToCoker ((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL)
          (Φ.endGluedStabilizer ι₁ ι₂ R)) :=
  exact_parameterProj_comp_parameterToCoker _ _
    (g := (Φ.endGluingKerMap Tr M N hQ).toLinearMap) h

/-- *Splitting of the kernel.* When the gluing map at an end is bijective,
$`\ker D' \to E_1 \times E_2` is onto, so that $`\ker D' \simeq E_1 \times E_2`, exactly when the
obstruction map vanishes. -/
theorem endGluingKerInclusion_surjective_iff
    (h : Function.Bijective (Φ.endGluingKerMap Tr M N hQ)) :
    Function.Surjective (Φ.endGluingKerInclusion hQ h) ↔ Φ.endGluingObstruction Tr M N hQ = 0 :=
  (surjective_symm_comp_kerCoprodHom_iff _ _
    (LinearEquiv.ofBijective
      (Φ.endGluingKerMap Tr M N hQ).toLinearMap
        h)).trans <| by
      rw [← toLinearMap_zero]
      exact coe_inj (f := Φ.endGluingObstruction Tr M N hQ)

/-- *Splitting of the cokernel.* When the gluing map at an end is onto,
$`S_1 \times S_2 \to \operatorname{coker}(D')` is injective, so that
$`S_1 \times S_2 \simeq \operatorname{coker}(D')`, exactly when the obstruction map vanishes. -/
theorem parameterToCoker_injective_iff_endGluingObstruction_eq_zero
    (h : Function.Surjective (Φ.endGluingKerMap Tr M N hQ)) :
    Function.Injective
      (parameterToCoker ((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL)
          (Φ.endGluedStabilizer ι₁ ι₂ R)) ↔
      Φ.endGluingObstruction Tr M N hQ = 0 :=
  (parameterToCoker_injective_iff _ _
    (g := (Φ.endGluingKerMap Tr M N hQ).toLinearMap)
    h).trans <| by
    rw [← toLinearMap_zero]
    exact coe_inj (f := Φ.endGluingObstruction Tr M N hQ)

end ExactSequence

end ConformalBandChart

end TauCeti
