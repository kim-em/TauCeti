/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.CharacterAnnihilator
public import TauCeti.NumberTheory.LocalField.AddChar.DualLattice
public import TauCeti.NumberTheory.LocalField.Lattice
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.AddChar
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform of Schwartz–Bruhat functions over a nonarchimedean local field

Let $`K` be a nonarchimedean local field with valuation ring $`O = \mathcal{O}[K]`, $`V` a
finite-dimensional $`K`-vector space with its module topology, $`B` a bilinear form on $`V`, $`\psi`
a continuous additive character of $`K` with values in the unit circle, and $`\mu` a translation
invariant measure on $`V`. Write $`\mathcal{F} f(w) = \int \psi(-B(v, w)) \cdot f(v) \, d\mu` for
{name}`VectorFourier.fourierIntegral` applied to ψ, μ, B and f. The local Schwartz–Bruhat space
$`S(V)` is the space $`C_c^{\infty}(V, E)`, that is {name}`LocallyConstant.compactlySupported` over
$`\mathbb{C}` from $`V` to $`E` of locally constant compactly supported functions on $`V`. This file
proves that $`\mathcal{F}` maps $`S(V)` to itself, for every nontrivial $`\psi`, every nondegenerate
$`B` and every such $`\mu`, and computes the transform $`\mathcal{F}'` for the transposed form
{name}`LinearMap.flip` of $`B` and a second measure $`\nu` after $`\mathcal{F}`:
$`\mathcal{F}'(\mathcal{F} f)(x) = (\mu(M)\, \nu(M^\vee)) \cdot f(-x)` for any lattice $`M` of
periods of $`f`, where $`M^\vee` is the annihilator of $`M` for $`\psi(B(x, y))`. No normalization
of $`\mu`, $`\nu` or $`\psi` is assumed. When $`\mu(L)\, \nu(L^\vee) = 1` for every lattice $`L`, as
for the self-dual Haar measure $`\mu = \nu` of $`\psi` and $`B`, this is Fourier inversion
$`\mathcal{F}'(\mathcal{F} f)(x) = f(-x)`, and $`\mathcal{F}` is then a linear bijection of $`S(V)`.
For a symmetric form {name}`LinearMap.flip` of $`B` equals $`B`, so that
$`\mathcal{F}' = \mathcal{F}` when $`\nu = \mu`.

The proofs rest on the lattices of $`V` (finitely generated $`O`-submodules spanning $`V`), which
are compact open subgroups. Every compact set lies in a lattice and every neighbourhood of $`0`
contains one ({module}`TauCeti.NumberTheory.LocalField.Lattice`), so a locally constant compactly
supported function is supported in a lattice and is invariant under translation by another. The
Fourier identities for character annihilators in
{module}`TauCeti.Analysis.Fourier.CharacterAnnihilator` then give local constancy (from the support
lattice) and compact support (from the lattice of periods, whose annihilator is a lattice by
{name}`Submodule.isFullLattice_characterAnnihilator`). For inversion, a function with a lattice $`M`
of periods and compact support is a finite combination of indicators of cosets of $`M`, and on each
of these the two transforms are computed by the subgroup indicator formula and the double duality
{name}`Submodule.characterAnnihilator_characterAnnihilator_flip`.

## Main definitions

* {forward}`LocallyConstant.compactlySupportedFourier`: the Fourier transform as a
  $`\mathbb{C}`-linear endomorphism of $`C_c^{\infty}(V, E)`.

## Main results

* {forward}`AddChar.fourierIntegral_comp_smul_of_isNonarchimedeanLocalField`: for a scalar unit
  $`a`, the transform of $`v \mapsto f (a \cdot v)` at $`w` is
  $`(|a|_K^{\dim_K V})^{-1} \cdot \mathcal{F} f(a^{-1} \cdot w)`.

* {forward}`VectorFourier.isLocallyConstant_fourierIntegral_of_hasCompactSupport`: the Fourier
  transform of a compactly supported function is locally constant.
* {forward}`VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant`: for $`\psi`
  nontrivial and $`B` nondegenerate, the Fourier transform of a locally constant compactly supported
  function has compact support.
* {forward}`VectorFourier.fourierIntegral_fourierIntegral_eq_smul_of_periodic`: the double transform
  of a compactly supported function with a lattice $`M` of periods is
  $`x \mapsto (\mu(M)\, \nu(M^\vee)) \cdot f(-x)`, for any pair of measures;
  {name}`VectorFourier.fourierIntegral_fourierIntegral_of_periodic` is the inversion formula for an
  arbitrary subgroup of periods when the volume factor is $`1`.
* {forward}`VectorFourier.fourierIntegral_fourierIntegral_of_isLocallyConstant`,
  {forward}`VectorFourier.fourierIntegral_flip_fourierIntegral_of_isLocallyConstant`: Fourier
  inversion on $`S(V)`, in both orders, for measures with $`\mu(L)\, \nu(L^\vee) = 1` for every
  lattice $`L`.
* {forward}`LocallyConstant.compactlySupportedFourier_bijective`: for such a measure $`\mu = \nu`,
  the transform is a bijection of $`C_c^{\infty}(V, E)`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, Thesis (1950), in
  Cassels–Fröhlich, _Algebraic Number Theory_, §2.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

open Filter Topology ValuativeRel MeasureTheory Function Set
open scoped Pointwise

namespace AddChar

open TauCeti VectorFourier
open scoped NNReal

/-- Over a nonarchimedean local field, dilating a function by a scalar unit {lean}`a` multiplies its
Fourier transform by $`(|a|_K^{\dim_K V})^{-1}` and dilates the frequency by $`a^{-1}`. The measure
is any additive Haar measure on {lean}`V` with its module topology; no integrability is required.
For the multiplication pairing in dimension one, see Tate’s thesis, §2.2. -/
theorem fourierIntegral_comp_smul_of_isNonarchimedeanLocalField
    {K V W E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [TopologicalSpace V] [IsModuleTopology K V]
    [MeasurableSpace V] [BorelSpace V] [AddCommGroup W] [Module K W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (ψ : AddChar K Circle) (μ : Measure V)
    [μ.IsAddHaarMeasure] (B : V →ₗ[K] W →ₗ[K] K) (f : V → E) (a : Kˣ) (w : W) :
    fourierIntegral ψ μ B (fun v ↦ f (a • v)) w =
      ((normalizedAbsoluteValue K (a : K) : ℝ) ^ Module.finrank K V)⁻¹ •
        fourierIntegral ψ μ B f (a⁻¹ • w) := by
  let d : V ≃ᵐ V := (Homeomorph.smul a : V ≃ₜ V).toMeasurableEquiv
  have hd (v : V) : d v = a • v := rfl
  have hB (v : V) : B (d v) (a⁻¹ • w) = B v w := by
    simp [hd, Units.smul_def]
  have hcast : ((normalizedAbsoluteValue K (a : K) : ℝ≥0) : ℝ) =
      (normalizedAbsoluteValue K (a : K) : ℝ) := rfl
  simpa only [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_pow, hcast, Function.comp_def,
    hd] using
    fourierIntegral_comp_of_map_eq_smul ψ μ B f d.measurableEmbedding
      (μ.map_smul_module_addHaar_of_isNonarchimedeanLocalField a.ne_zero) hB

end AddChar

variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [AddCommGroup V] [Module K V] [Module 𝒪[K] V] [IsScalarTower 𝒪[K] K V]
  [FiniteDimensional K V] [TopologicalSpace V] [IsModuleTopology K V]

namespace VectorFourier

variable [MeasurableSpace V] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {ψ : AddChar K Circle} {B : LinearMap.BilinForm K V}

/-- *Local constancy of the transform.* For a continuous {lean}`ψ`, the Fourier transform of a
compactly supported function on {lean}`V` is locally constant, for every measure {lean}`μ` and every
bilinear form {lean}`B`. -/
theorem isLocallyConstant_fourierIntegral_of_hasCompactSupport (hψ : Continuous ψ)
    (μ : Measure V) (B : LinearMap.BilinForm K V) {f : V → E} (hf : HasCompactSupport f) :
    IsLocallyConstant (fourierIntegral ψ μ B f) := by
  -- The support lies in a compact lattice, whose annihilator is open.
  obtain ⟨L, hL, hfL⟩ := Submodule.exists_isFullLattice_superset_of_isCompact (E := K)
    hf.isCompact
  exact isLocallyConstant_fourierIntegral ψ μ B (U := L.toAddSubgroup)
    (Submodule.IsFullLattice.isCompact L)
    (hψ.comp (IsModuleTopology.continuous_bilinear_of_finite_left B))
    ((subset_tsupport f).trans hfL)

variable [BorelSpace V]

/-- *Compact support of the transform.* For a continuous nontrivial {lean}`ψ`, a nondegenerate
{lean}`B` and a translation invariant measure {lean}`μ`, the Fourier transform of a locally constant
compactly supported function on {lean}`V` has compact support. -/
theorem hasCompactSupport_fourierIntegral_of_isLocallyConstant (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] {f : V → E}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    HasCompactSupport (fourierIntegral ψ μ B f) := by
  have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis K V)
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  -- `𝓕 f` is supported in the annihilator of a lattice of periods, which is again a lattice.
  obtain ⟨M, hM, hper⟩ := Submodule.exists_isFullLattice_forall_periodic (E := K) hf hfc
  have hA := Submodule.isFullLattice_characterAnnihilator
    (AddChar.setOf_eq_one_mem_nhds_zero hψ) h1 hB M
  refine hasCompactSupport_fourierIntegral ψ μ B (U := M.toAddSubgroup) hper ?_
  rw [← Submodule.toAddSubgroup_characterAnnihilator]
  exact Submodule.IsFullLattice.isCompact _

section Inversion

variable [CompleteSpace E]

omit [FiniteDimensional K V] in
/-- *Inversion for a coset indicator.* Transforming $`1_{a + M} \cdot c` for $`(\mu, B)` and then
for {lean}`(ν, B.flip)` gives $`x \mapsto 1_{a + M}(-x) \cdot (\mu(M)\, \nu(M^\vee)) \cdot c`. -/
private theorem fourierIntegral_fourierIntegral_indicator_sub (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ ν : Measure V) [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    (M : Submodule 𝒪[K] V) [M.IsFullLattice K] (c : E) (a : V) :
    fourierIntegral ψ ν B.flip
        (fourierIntegral ψ μ B fun v ↦ (M : Set V).indicator (fun _ ↦ c) (v - a)) =
      fun x ↦ (M : Set V).indicator
        (fun _ ↦ (μ.real M * ν.real (M.characterAnnihilator ψ B)) • c) (-x - a) := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  have h0 := AddChar.setOf_eq_one_mem_nhds_zero hψ
  have hA := Submodule.isFullLattice_characterAnnihilator h0 h1 hB M
  have h₁ := fourierIntegral_indicator_addSubgroup_comp_sub_right ψ μ B (U := M.toAddSubgroup)
    (Submodule.IsFullLattice.isOpen M).measurableSet c a
  -- The phase `ψ (-B a w)` is the modulation by `ψ (B.flip w (-a))`.
  have hphase (w : V) : ψ (-B a w) = ψ (B.flip w (-a)) := by simp
  simp only [← Submodule.toAddSubgroup_characterAnnihilator, Submodule.coe_toAddSubgroup,
    hphase] at h₁
  rw [h₁, fourierIntegral_char_smul]
  ext x
  have h := congrFun (fourierIntegral_indicator_addSubgroup ψ ν B.flip
    (U := (M.characterAnnihilator ψ B).toAddSubgroup)
    (Submodule.IsFullLattice.isOpen _).measurableSet (μ.real (M : Set V) • c)) (x - -a)
  rw [← Submodule.toAddSubgroup_characterAnnihilator,
    Submodule.characterAnnihilator_characterAnnihilator_flip h0 h1 hB M] at h
  simp only [Submodule.coe_toAddSubgroup] at h
  rw [h, smul_smul, mul_comm, sub_neg_eq_add]
  -- `x + a ∈ M` exactly when `-x - a = -(x + a) ∈ M`.
  classical
  rw [show -x - a = -(x + a) by abel]
  simp only [Set.indicator_apply, SetLike.mem_coe, neg_mem_iff]

/-- *Double Fourier transform.* Let {lean}`μ` and {lean}`ν` be translation invariant measures on
{lean}`V`, finite on compact sets, and let {lean}`f` be a compactly supported function invariant
under translation by a lattice {lean}`M`. Transforming {lean}`f` for $`(\mu, B)` and then for
{lean}`(ν, B.flip)` gives $`x \mapsto (\mu(M)\, \nu(M^\vee)) \cdot f(-x)`, where $`M^\vee` =
{lean}`M.characterAnnihilator ψ B`. The factor is $`1` for the self-dual measure, giving Fourier
inversion. -/
theorem fourierIntegral_fourierIntegral_eq_smul_of_periodic (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ ν : Measure V) [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] (M : Submodule 𝒪[K] V)
    [M.IsFullLattice K] {f : V → E} (hper : ∀ u ∈ M, Periodic f u) (hfc : HasCompactSupport f) :
    fourierIntegral ψ ν B.flip (fourierIntegral ψ μ B f) =
      fun x ↦ (μ.real M * ν.real (M.characterAnnihilator ψ B)) • f (-x) := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  obtain ⟨s, hs⟩ := Submodule.exists_eq_sum_indicator_sub M hper hfc
  set g : V → V → E := fun a v ↦ (M : Set V).indicator (fun _ ↦ f a) (v - a)
  have hfg : f = ∑ a ∈ s, g a := funext fun x ↦ by simp [g, hs x]
  -- Each coset indicator is locally constant with compact support, so it and its first
  -- transform are integrable.
  have hg (a : V) : IsLocallyConstant (g a) ∧ HasCompactSupport (g a) :=
    ⟨(LocallyConstant.indicator (LocallyConstant.const V (f a))
        ⟨Submodule.IsFullLattice.isClosed M, Submodule.IsFullLattice.isOpen M⟩).isLocallyConstant
        |>.comp_continuous (continuous_sub_right a),
      (HasCompactSupport.intro (f := (M : Set V).indicator fun _ ↦ f a)
        (Submodule.IsFullLattice.isCompact M) fun _ hx ↦
        indicator_of_notMem hx _).comp_homeomorph (Homeomorph.subRight a)⟩
  have hint (a : V) : Integrable (fourierIntegral ψ μ B (g a)) ν :=
    (isLocallyConstant_fourierIntegral_of_hasCompactSupport hψ μ B (hg a).2).continuous
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_fourierIntegral_of_isLocallyConstant hψ h1 hB μ (hg a).1 (hg a).2)
  rw [hfg, fourierIntegral_finsetSum hψ (IsModuleTopology.continuous_bilinear_of_finite_left B) s
      fun a _ ↦ (hg a).1.continuous.integrable_of_hasCompactSupport (hg a).2,
    fourierIntegral_finsetSum hψ (IsModuleTopology.continuous_bilinear_of_finite_left B.flip) s
      fun a _ ↦ hint a]
  ext x
  rw [Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [g]
  rw [fourierIntegral_fourierIntegral_indicator_sub hψ h1 hB μ ν M]
  exact Set.indicator_const_smul_apply _ _ _ _

/-- *Fourier inversion on $`S(V)`.* If $`\mu(L)\, \nu(L^\vee) = 1` for every lattice $`L` of
{lean}`V`, as for the self-dual Haar measure $`\mu = \nu` of {lean}`ψ` and {lean}`B`, then for every
locally constant compactly supported {lean}`f` the transform for {lean}`(ν, B.flip)` of the
transform of {lean}`f` for $`(\mu, B)` is $`x \mapsto f (-x)`. -/
theorem fourierIntegral_fourierIntegral_of_isLocallyConstant (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ ν : Measure V) [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hvol : ∀ L : Submodule 𝒪[K] V, L.IsFullLattice K →
      μ.real L * ν.real (L.characterAnnihilator ψ B) = 1)
    {f : V → E} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    fourierIntegral ψ ν B.flip (fourierIntegral ψ μ B f) = fun x ↦ f (-x) := by
  obtain ⟨M, hM, hper⟩ := Submodule.exists_isFullLattice_forall_periodic (E := K) hf hfc
  rw [fourierIntegral_fourierIntegral_eq_smul_of_periodic hψ h1 hB μ ν M hper hfc, hvol M hM]
  simp

/-- *Fourier inversion in the other order.* Under the same volume condition
$`\mu(L)\, \nu(L^\vee) = 1` for every lattice $`L`, transforming a locally constant compactly
supported {lean}`g` first for {lean}`(ν, B.flip)` and then for $`(\mu, B)` also gives
$`x \mapsto g (-x)`. -/
theorem fourierIntegral_flip_fourierIntegral_of_isLocallyConstant (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hB : B.Nondegenerate) (μ ν : Measure V) [μ.IsAddRightInvariant]
    [ν.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hvol : ∀ L : Submodule 𝒪[K] V, L.IsFullLattice K →
      μ.real L * ν.real (L.characterAnnihilator ψ B) = 1)
    {g : V → E} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    fourierIntegral ψ μ B (fourierIntegral ψ ν B.flip g) = fun x ↦ g (-x) := by
  -- Every lattice is the annihilator of its annihilator for `B.flip`, so the volume condition
  -- for `(μ, ν, B)` is the condition for `(ν, μ, B.flip)`.
  have h0 := AddChar.setOf_eq_one_mem_nhds_zero hψ
  have hflip : B.flip.flip = B := LinearMap.flip_flip B
  have h := fourierIntegral_fourierIntegral_of_isLocallyConstant hψ h1 hB.flip ν μ
    (fun L hL ↦ ?_) hg hgc
  · rwa [hflip] at h
  -- `L` is the annihilator of `L' = L.characterAnnihilator ψ B.flip`.
  have hL' := Submodule.isFullLattice_characterAnnihilator h0 h1 hB.flip L
  have hdd := Submodule.characterAnnihilator_characterAnnihilator_flip h0 h1 hB.flip L
  rw [hflip] at hdd
  rw [mul_comm, ← hvol _ hL', hdd]

end Inversion

end VectorFourier

namespace LocallyConstant

open VectorFourier

variable [MeasurableSpace V] [BorelSpace V] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {ψ : AddChar K Circle} {B : LinearMap.BilinForm K V}

/-- *The Fourier transform on $`S(V)`.* For a continuous nontrivial {lean}`ψ`, a nondegenerate
{lean}`B` and a translation invariant measure {lean}`μ` finite on compact sets, the Fourier
transform $`f \mapsto (w \mapsto \int \psi(-B(v, w)) \cdot f(v) \, d\mu)` as a $`\mathbb{C}`-linear
endomorphism of the space $`C_c^{\infty}(V, E)`, that is {name}`LocallyConstant.compactlySupported`
over $`\mathbb{C}` from $`V` to $`E` of locally constant compactly supported functions. -/
noncomputable def compactlySupportedFourier (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] :
    compactlySupported ℂ V E →ₗ[ℂ] compactlySupported ℂ V E where
  toFun f := ⟨⟨fourierIntegral ψ μ B f,
      isLocallyConstant_fourierIntegral_of_hasCompactSupport hψ μ B
        (mem_compactlySupported.1 f.property)⟩,
    mem_compactlySupported.2 <| hasCompactSupport_fourierIntegral_of_isLocallyConstant hψ h1 hB μ
      (LocallyConstant.isLocallyConstant _) (mem_compactlySupported.1 f.property)⟩
  map_add' f g := by
    refine compactlySupported.coeFn_injective ?_
    have hint (h : compactlySupported ℂ V E) : Integrable (h : V → E) μ :=
      (h : LocallyConstant V E).continuous.integrable_of_hasCompactSupport
        (mem_compactlySupported.1 h.property)
    exact fourierIntegral_add hψ (IsModuleTopology.continuous_bilinear_of_finite_left B)
      (hint f) (hint g)
  map_smul' c f := compactlySupported.coeFn_injective (fourierIntegral_const_smul _ _ _ _ c)

@[simp]
theorem coe_compactlySupportedFourier_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (f : compactlySupported ℂ V E) :
    ((compactlySupportedFourier hψ h1 hB μ f : LocallyConstant V E) : V → E) =
      fourierIntegral ψ μ B f :=
  (rfl)

/-- *The Fourier transform is a bijection of $`S(V)`* for a measure {lean}`μ` with
$`\mu(L)\, \mu(L^\vee) = 1` for every lattice $`L`, that is, for the self-dual measure of {lean}`ψ`
and {lean}`B`. Its inverse is the transform for {lean}`B.flip` followed by $`x \mapsto -x`. -/
theorem compactlySupportedFourier_bijective [CompleteSpace E] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (hvol : ∀ L : Submodule 𝒪[K] V, L.IsFullLattice K →
      μ.real L * μ.real (L.characterAnnihilator ψ B) = 1) :
    Bijective (compactlySupportedFourier (E := E) hψ h1 hB μ) := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  -- The transform for `B.flip` undoes `compactlySupportedFourier` up to `x ↦ -x`.
  have hinv (f : compactlySupported ℂ V E) (x : V) :
      fourierIntegral ψ μ B.flip (fourierIntegral ψ μ B ((f : LocallyConstant V E) : V → E)) (-x) =
        (f : LocallyConstant V E) x := by
    simpa using congrFun (fourierIntegral_fourierIntegral_of_isLocallyConstant
      (f := ((f : LocallyConstant V E) : V → E)) hψ h1 hB μ μ hvol
      (LocallyConstant.isLocallyConstant _) (mem_compactlySupported.1 f.property)) (-x)
  refine ⟨fun f g hfg ↦ compactlySupported.coeFn_injective (funext fun x ↦ ?_), fun g ↦ ?_⟩
  · have h := congrArg (fun h : compactlySupported ℂ V E ↦
      fourierIntegral ψ μ B.flip ((h : LocallyConstant V E) : V → E) (-x)) hfg
    simp only [coe_compactlySupportedFourier_apply] at h
    exact (hinv f x).symm.trans (h.trans (hinv g x))
  · -- The preimage of `g` is the transform for `B.flip` of `x ↦ g (-x)`.
    let g₀ : V → E := fun x ↦ (g : LocallyConstant V E) (-x)
    have hg₀ : IsLocallyConstant g₀ :=
      (LocallyConstant.isLocallyConstant _).comp_continuous continuous_neg
    have hg₀c : HasCompactSupport g₀ :=
      (mem_compactlySupported.1 g.property).comp_homeomorph (Homeomorph.neg V)
    refine ⟨⟨⟨fourierIntegral ψ μ B.flip g₀,
      isLocallyConstant_fourierIntegral_of_hasCompactSupport hψ μ B.flip hg₀c⟩,
      mem_compactlySupported.2 (hasCompactSupport_fourierIntegral_of_isLocallyConstant hψ h1
        hB.flip μ hg₀ hg₀c)⟩, compactlySupported.coeFn_injective ?_⟩
    simpa [g₀] using fourierIntegral_flip_fourierIntegral_of_isLocallyConstant hψ h1 hB μ μ hvol
      hg₀ hg₀c

end LocallyConstant
