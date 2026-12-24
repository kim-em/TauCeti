/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Normal
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Mass of smooth multiples and interior products of currents

Let $`T` be a current on a Riemannian manifold $`M` and $`\rho` a smooth real function. The product
$`\rho T` ({name}`TauCeti.BundleTest.smulLeftDualCLM`) evaluates a test form $`s` as $`T(\rho s)`,
and for a $`(k + 1)`-current the interior product $`T \llcorner d\rho`
({name}`TauCeti.Current.extDerivWedgeDualCLM`) evaluates a test $`k`-form $`s` as
$`T(d\rho \wedge s)`. They satisfy $`\partial(\rho T) = \rho \partial T - T \llcorner d\rho`
({name}`TauCeti.Current.boundaryCLM_smulLeftDualCLM`).

Pointwise the comass of $`\rho s` is at most $`|\rho| \|s\|`, and the comass of $`d\rho \wedge s` is
at most $`\|d\rho\| \|s\|`
({name (scope := "TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge")}`ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm`,
with no binomial factor since $`d\rho` is a one-form). Hence the local mass of $`\rho T` on a set
$`U` is at most $`\sup_U |\rho|` times that of $`T`, and the local mass of $`T \llcorner d\rho` on
$`U` is at most $`\sup_U \|d\rho\|` times that of $`T`.

For a continuous metric, $`|\rho|` and the comass of $`d\rho` are bounded on compact sets, so both
operations preserve local finiteness of mass, and by the boundary formula $`\rho T` is locally
normal whenever $`T` is ({forward}`TauCeti.Current.IsLocallyNormal.smulLeftDualCLM`). When $`\rho`
and $`d\rho` are bounded, $`\rho T` is normal whenever $`T` is
({forward}`TauCeti.Current.IsNormal.smulLeftDualCLM`); when $`\rho` has compact support, $`\rho T`
is normal whenever $`T` is locally normal
({forward}`TauCeti.Current.IsLocallyNormal.isNormal_smulLeftDualCLM`), and so lies in the compactly
supported normal currents
({forward}`TauCeti.Current.IsLocallyNormal.smulLeftDualCLM_mem_compactlySupportedNormalCurrentSubmodule`).

## Main declarations

* {forward}`TauCeti.Current.localMass_smulLeftDualCLM_le`,
  {forward}`TauCeti.Current.mass_smulLeftDualCLM_le`: mass bounds for $`\rho T`.
* {forward}`TauCeti.Current.localMass_extDerivWedgeDualCLM_le`,
  {forward}`TauCeti.Current.mass_extDerivWedgeDualCLM_le`: mass bounds for $`T \llcorner d\rho`.
* {forward}`TauCeti.Current.IsLocallyNormal.smulLeftDualCLM`,
  {forward}`TauCeti.Current.IsNormal.smulLeftDualCLM`,
  {forward}`TauCeti.Current.IsLocallyNormal.isNormal_smulLeftDualCLM`: (local) normality of
  $`\rho T`.
* {forward}`TauCeti.Current.IsLocallyNormal.smulLeftDualCLM_mem_compactlySupportedNormalCurrentSubmodule`:
  $`\rho T` is a compactly supported normal current when $`\rho` has compact support.

## References

* H. Federer, _Geometric Measure Theory_, §4.1.7 (normal currents and the product $`T \land \xi`).
-/

public section

open Bundle Set
open scoped ContDiff ENNReal NNReal Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

/-! ### Pointwise comass bounds -/

/-- The comass of $`d\rho` is bounded on every compact set when the Riemannian metric is
continuous. -/
theorem exists_bound_norm_mextDeriv_ofFunction
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (ρ : C^∞⟮I, M; ℝ⟯)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ C := by
  have h := ((mextDerivₗ I 0 (SmoothForm.ofFunction ρ)).isSmoothForm.of_le
    bot_le).exists_bound_norm_of_isCompact hK
  simpa only [mextDerivₗ_apply, SmoothForm.coe_ofFunction] using h

namespace TestForm

/-- The comass of $`\rho s` is at most $`|\rho|` times the comass of {lean}`s`. -/
theorem norm_formEquiv_smulLeftCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) (x : M) :
    ‖formEquiv (BundleTest.smulLeftCLM ρ s) x‖ ≤ |ρ x| * ‖formEquiv s x‖ := by
  rw [formEquiv_smulLeftCLM, BundleTest.smulLeftCLM_apply]
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  exact (formEquiv s x).le_opNorm v

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- The comass of $`d\rho \wedge s` is at most the comass of $`d\rho` times that of {lean}`s`. -/
theorem norm_formEquiv_extDerivWedgeCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) (x : M) :
    ‖formEquiv (extDerivWedgeCLM ρ s) x‖ ≤
      ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ * ‖formEquiv s x‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [formEquiv_extDerivWedgeCLM_apply]
  calc _ ≤ ‖(mextDeriv (RoughForm.ofFunction I ρ)).wedge (⇑(formEquiv s)) x‖ *
        ∏ i, ‖v (Fin.cast (show 0 + 1 + k = k + 1 by omega) i)‖ :=
        ContinuousAlternatingMap.le_opNorm _ _
    _ = ‖(mextDeriv (RoughForm.ofFunction I ρ)).wedge (⇑(formEquiv s)) x‖ * ∏ i, ‖v i‖ := by
        rw [Fin.prod_congr' (fun i ↦ ‖v i‖)]
    _ ≤ _ := by gcongr; exact RoughForm.norm_wedge_apply_le _ _ x

end TestForm

namespace Current

/-! ### Mass bounds -/

section SmulLeft

variable {T : Current I M k} {U : Set M} {c : ℝ≥0}

/-- The local mass of $`\rho T` on {lean}`U` is at most {lean}`c` times that of {lean}`T` when
$`|\rho| \le c` on {lean}`U`. -/
theorem localMass_smulLeftDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (hc : ∀ x ∈ U, |ρ x| ≤ c) :
    localMass (BundleTest.smulLeftDualCLM ρ T) U ≤ localMass T U * c :=
  localMass_le_mul_of_apply_eq (BundleTest.smulLeftDualCLM_apply ρ T)
    (fun s ↦ (BundleTest.tsupport_smulLeftCLM_subset ρ s).trans inter_subset_right)
    (TestForm.norm_formEquiv_smulLeftCLM_le ρ) hc

/-- The mass of $`\rho T` is at most {lean}`c` times that of {lean}`T` when $`|\rho| \le c`. -/
theorem mass_smulLeftDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (hc : ∀ x, |ρ x| ≤ c) :
    mass (BundleTest.smulLeftDualCLM ρ T) ≤ mass T * c := by
  simpa only [localMass_univ] using localMass_smulLeftDualCLM_le (T := T) (U := univ) ρ
    fun x _ ↦ hc x

/-- The product of a current of locally finite mass with a smooth function has locally finite
mass. -/
theorem HasLocallyFiniteMass.smulLeftDualCLM (hT : HasLocallyFiniteMass T) (ρ : C^∞⟮I, M; ℝ⟯) :
    HasLocallyFiniteMass (BundleTest.smulLeftDualCLM ρ T) := by
  refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
    (continuous_abs.comp ρ.contMDiff.continuous).continuousOn).isBounded.bddAbove
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (hasLocallyFiniteMass_iff_localMass_ne_top.1 hT
    K hK) ENNReal.coe_ne_top) (localMass_smulLeftDualCLM_le (c := C.toNNReal) ρ fun x hx ↦ ?_)
  exact (hC (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)

end SmulLeft

section Interior

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]
  {T : Current I M (k + 1)} {U : Set M} {c : ℝ≥0}

/-- The local mass of $`T \llcorner d\rho` on {lean}`U` is at most {lean}`c` times that of {lean}`T`
when the comass of $`d\rho` is at most {lean}`c` on {lean}`U`. -/
theorem localMass_extDerivWedgeDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯)
    (hc : ∀ x ∈ U, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ c) :
    localMass (extDerivWedgeDualCLM ρ T) U ≤ localMass T U * c :=
  localMass_le_mul_of_apply_eq (extDerivWedgeDualCLM_apply ρ T)
    (TestForm.tsupport_extDerivWedgeCLM_subset ρ)
    (TestForm.norm_formEquiv_extDerivWedgeCLM_le ρ) hc

/-- The mass of $`T \llcorner d\rho` is at most {lean}`c` times that of {lean}`T` when the comass of
$`d\rho` is at most {lean}`c`. -/
theorem mass_extDerivWedgeDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯)
    (hc : ∀ x, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ c) :
    mass (extDerivWedgeDualCLM ρ T) ≤ mass T * c := by
  simpa only [localMass_univ] using localMass_extDerivWedgeDualCLM_le (T := T) (U := univ) ρ
    fun x _ ↦ hc x

/-- For a continuous metric, the interior product of a current of locally finite mass with the
differential of a smooth function has locally finite mass. -/
theorem HasLocallyFiniteMass.extDerivWedgeDualCLM
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : HasLocallyFiniteMass T) (ρ : C^∞⟮I, M; ℝ⟯) :
    HasLocallyFiniteMass (extDerivWedgeDualCLM ρ T) := by
  refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  obtain ⟨C, hC⟩ := exists_bound_norm_mextDeriv_ofFunction ρ hK
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hasLocallyFiniteMass_iff_localMass_ne_top.1 hT
    K hK) ENNReal.coe_ne_top) (localMass_extDerivWedgeDualCLM_le ρ hC)

end Interior

/-! ### Normality of smooth multiples -/

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] {T : Current I M k}

/-- For a continuous metric, the product of a locally normal current with a smooth function is
locally normal. -/
theorem IsLocallyNormal.smulLeftDualCLM
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : IsLocallyNormal T) (ρ : C^∞⟮I, M; ℝ⟯) :
    IsLocallyNormal (BundleTest.smulLeftDualCLM ρ T) := by
  cases k with
  | zero =>
    exact isLocallyNormal_finZero_iff.2 ((isLocallyNormal_finZero_iff.1 hT).smulLeftDualCLM ρ)
  | succ k =>
    obtain ⟨h₁, h₂⟩ := isLocallyNormal_succ_iff.1 hT
    refine isLocallyNormal_succ_iff.2 ⟨h₁.smulLeftDualCLM ρ, ?_⟩
    rw [boundaryCLM_smulLeftDualCLM]
    exact (h₂.smulLeftDualCLM ρ).sub (h₁.extDerivWedgeDualCLM ρ)

/-- The product of a normal current with a bounded smooth function whose differential has bounded
comass is normal. -/
theorem IsNormal.smulLeftDualCLM (hT : IsNormal T) {ρ : C^∞⟮I, M; ℝ⟯} {a b : ℝ≥0}
    (ha : ∀ x, |ρ x| ≤ a) (hb : ∀ x, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ b) :
    IsNormal (BundleTest.smulLeftDualCLM ρ T) := by
  have hρ {j : ℕ} (S : Current I M j) (hS : mass S ≠ ⊤) :
      mass (BundleTest.smulLeftDualCLM ρ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hS ENNReal.coe_ne_top) (mass_smulLeftDualCLM_le ρ ha)
  cases k with
  | zero => exact isNormal_finZero_iff.2 (hρ T (isNormal_finZero_iff.1 hT))
  | succ k =>
    obtain ⟨h₁, h₂⟩ := isNormal_succ_iff.1 hT
    refine isNormal_succ_iff.2 ⟨hρ T h₁, ?_⟩
    rw [boundaryCLM_smulLeftDualCLM]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hρ _ h₂, ?_⟩) mass_sub_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h₁ ENNReal.coe_ne_top)
      (mass_extDerivWedgeDualCLM_le (T := T) ρ hb)

/-- For a continuous metric, the product of a locally normal current with a compactly supported
smooth function is normal. -/
theorem IsLocallyNormal.isNormal_smulLeftDualCLM
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : IsLocallyNormal T) {ρ : C^∞⟮I, M; ℝ⟯} (hρ : HasCompactSupport ρ) :
    IsNormal (BundleTest.smulLeftDualCLM ρ T) :=
  (hT.smulLeftDualCLM ρ).isNormal (BundleTest.isCompact_dsupport_smulLeftDualCLM ρ T hρ)

/-- For a continuous metric, the product of a locally normal current with a compactly supported
smooth function is a compactly supported normal current. -/
theorem IsLocallyNormal.smulLeftDualCLM_mem_compactlySupportedNormalCurrentSubmodule
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : IsLocallyNormal T) {ρ : C^∞⟮I, M; ℝ⟯} (hρ : HasCompactSupport ρ) :
    BundleTest.smulLeftDualCLM ρ T ∈ compactlySupportedNormalCurrentSubmodule I M k :=
  mem_compactlySupportedNormalCurrentSubmodule.2
    ⟨hT.isNormal_smulLeftDualCLM hρ, BundleTest.isCompact_dsupport_smulLeftDualCLM ρ T hρ⟩

end Current

end TauCeti
