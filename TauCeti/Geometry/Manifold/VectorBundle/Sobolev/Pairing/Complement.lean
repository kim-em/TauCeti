/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Compatibility
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2`-orthogonal complement of a finite-dimensional space of sections in $`W^{k,p}(V)`

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space
$`E`, $`V \to M` a real vector bundle with finite-dimensional model fibre and a continuous fibre
metric, $`A` a finite bundle atlas of $`V` (so $`M` is compact), and $`\nu` a positive continuous
density measure on $`M` ({name}`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume.
Every element $`w` of the Sobolev space $`W^{k,p}(V)` ({name}`TauCeti.SobolevSection` of the atlas
A, the measure μ, the exponent p and the order k), for $`1 \le p \le \infty`, is represented by a
section $`s` of $`V`, and pairs with every continuous section $`\sigma` through the $`L^2` pairing

$`\langle \sigma, w \rangle = \int \langle\!\langle \sigma(x), s(x) \rangle\!\rangle \, d\nu`,

a continuous linear functional of $`w` ({forward}`TauCeti.SobolevSection.integralInnerL`, the
functional {name}`TauCeti.SobolevSection.integralL` of the covector field
$`\langle\!\langle \sigma, \cdot \rangle\!\rangle`), linear in $`\sigma`.

Let $`K` be a finite-dimensional space of $`C^n` sections of $`V`, with $`k \le n`, for instance the
smooth kernel of an elliptic operator. This file shows that its image in $`W^{k,p}(V)` and the
elements of $`W^{k,p}(V)` that are $`L^2`-orthogonal to it,

$`K^\perp = \{ w \in W^{k,p}(V) \mid \langle \sigma, w \rangle = 0 \text{ for every } \sigma \in K \}`,

are *topological complements*
({forward}`TauCeti.SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE`). Indeed
$`\langle \sigma, \sigma \rangle = \int \lVert \sigma(x) \rVert^2 \, d\nu` vanishes only for
$`\sigma = 0`, since $`\nu` charges every nonempty open set
({forward}`TauCeti.SobolevSection.integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff`), so for
a basis $`\sigma_j` of $`K` the functionals $`\langle\sigma_j, \cdot\rangle` restrict to an
isomorphism from the image of $`K` onto $`\mathbb{R}^d` ({name}`TauCeti.isTopCompl_map_iInf_ker`).

So the $`L^2`-orthogonal projection onto $`K`, defined on the $`C^n` sections, extends to a
continuous projection of $`W^{k,p}(V)` onto the image of $`K` along $`K^\perp`
({name}`Submodule.projectionL` of this complement), for every exponent $`1 \le p \le \infty` and
every order $`k \le n`. On a $`C^n` section $`u` it is the $`L^2`-orthogonal projection: it sends
$`u` to the $`w \in K` with
$`\int \langle\!\langle \sigma(x), u(x) - w(x) \rangle\!\rangle \, d\nu = 0` for every
$`\sigma \in K` ({forward}`TauCeti.SobolevSection.projectionL_ofContMDiffSection_ofLE_eq_iff`), and
such a $`w` exists
({forward}`TauCeti.SobolevSection.exists_projectionL_ofContMDiffSection_ofLE_eq`).

## Main definitions

* {forward}`TauCeti.SobolevSection.integralInnerL`: the $`L^2` pairing
  $`w \mapsto \int \langle\!\langle \sigma(x), s(x) \rangle\!\rangle \, d\nu` of $`W^{k,p}(V)` with
  a $`C^n` section $`\sigma`, linear in $`\sigma`.

## Main results

* {forward}`TauCeti.SobolevSection.integralInnerL_apply`: the pairing read on any representative of
  $`w`.
* {forward}`TauCeti.SobolevSection.integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff`: the
  pairing of a $`C^n` section with itself vanishes only at $`0`.
* {forward}`TauCeti.SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE`: a
  finite-dimensional space of $`C^n` sections and its $`L^2`-orthogonal complement are topological
  complements in $`W^{k,p}(V)`.
* {forward}`TauCeti.SobolevSection.projectionL_ofContMDiffSection_ofLE_eq_iff`,
  {forward}`TauCeti.SobolevSection.exists_projectionL_ofContMDiffSection_ofLE_eq`: on $`C^n`
  sections the projection onto $`K` along $`K^\perp` is the $`L^2`-orthogonal projection onto $`K`.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of a finite-dimensional space of smooth sections on a compact
  manifold).
* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1 (the $`L^2` pairing of Sobolev sections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti.SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {ν : Measure M} {n : ℕ∞ω}
  (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)

/-! ### The $`L^2` pairing with a continuous section -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The covector field $`\langle\!\langle \sigma, \cdot \rangle\!\rangle` of a $`C^n` section
{lean}`σ` is continuous in the preferred trivializations, so it can be integrated against Sobolev
sections. -/
private theorem continuousOn_innerSL_comp_symmL (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) (x₀ : M) :
    ContinuousOn (fun x ↦ innerSL ℝ (σ x) ∘L (trivializationAt F V x₀).symmL ℝ x)
      (trivializationAt F V x₀).baseSet :=
  (trivializationAt F V x₀).continuousOn_innerSL_comp_symmL subset_rfl
    σ.contMDiff.continuous.continuousOn

/-- The functional {name}`TauCeti.SobolevSection.integralL` of the covector field
$`\langle\!\langle \sigma, \cdot \rangle\!\rangle`, read on a section {lean}`s` representing
{lean}`w`, is $`\int \langle\!\langle \sigma(x), s(x) \rangle\!\rangle \, d\nu`. -/
private theorem integralL_innerSL_apply (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) {w : SobolevSection A μ p k}
    {s : ∀ x, V x} (hs : w.Represents s) :
    integralL A μ p k hν (continuousOn_innerSL_comp_symmL σ) w = ∫ x, ⟪σ x, s x⟫ ∂ν :=
  integralL_apply hν _ hs

variable (A μ p k) in
/-- *The $`L^2` pairing of Sobolev sections with a $`C^n` section.* For a $`C^n` section $`\sigma`,
the continuous linear functional
$`w \mapsto \int \langle\!\langle \sigma(x), s(x) \rangle\!\rangle \, d\nu` on $`W^{k,p}(V)`, where
$`s` is any section representing $`w` ({forward}`TauCeti.SobolevSection.integralInnerL_apply`). It
is the functional {name}`TauCeti.SobolevSection.integralL` of the covector field
$`\langle\!\langle \sigma, \cdot \rangle\!\rangle`, and it is linear in $`\sigma`. -/
def integralInnerL : Cₛ^n⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] SobolevSection A μ p k →L[ℝ] ℝ where
  toFun σ := integralL A μ p k hν (continuousOn_innerSL_comp_symmL σ)
  map_add' σ τ := by
    ext w
    have hw := w.represents_representative
    rw [add_apply, integralL_innerSL_apply hν _ hw, integralL_innerSL_apply hν _ hw,
      integralL_innerSL_apply hν _ hw]
    simpa [inner_add_left] using
      integral_add (integrable_apply hν (continuousOn_innerSL_comp_symmL σ) hw)
        (integrable_apply hν (continuousOn_innerSL_comp_symmL τ) hw)
  map_smul' c σ := by
    ext w
    have hw := w.represents_representative
    rw [smul_apply, integralL_innerSL_apply hν _ hw, integralL_innerSL_apply hν _ hw]
    simp [real_inner_smul_left, integral_const_mul]

/-- *The value of the $`L^2` pairing.* For every section {lean}`s` representing $`w \in W^{k,p}(V)`,
the pairing of {lean}`w` with {lean}`σ` is
$`\int \langle\!\langle \sigma(x), s(x) \rangle\!\rangle \, d\nu`. -/
theorem integralInnerL_apply (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) {w : SobolevSection A μ p k}
    {s : ∀ x, V x} (hs : w.Represents s) :
    integralInnerL A μ p k hν σ w = ∫ x, ⟪σ x, s x⟫ ∂ν :=
  integralL_innerSL_apply hν σ hs

/-- On $`C^k` sections {lean}`τ`, the $`L^2` pairing with {lean}`σ` is
$`\int \langle\!\langle \sigma(x), \tau(x) \rangle\!\rangle \, d\nu`. -/
@[simp]
theorem integralInnerL_ofContMDiffSection [IsManifold 𝓘(ℝ, E) k M]
    [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) (τ : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) :
    integralInnerL A μ p k hν σ (ofContMDiffSection A μ p k τ) = ∫ x, ⟪σ x, τ x⟫ ∂ν :=
  integralInnerL_apply hν σ (chartValueL_ofContMDiffSection_ae A μ p k τ)

/-- *Definiteness of the $`L^2` pairing.* For $`k \le n`, the pairing of a $`C^n` section {lean}`σ`,
as an element of $`W^{k,p}(V)`, with itself is $`\int \lVert \sigma(x) \rVert^2 \, d\nu`, which
vanishes only for $`\sigma = 0`.
-/
theorem integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff [IsManifold 𝓘(ℝ, E) k M]
    [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] (hkn : (k : ℕ∞ω) ≤ n) {σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯} :
    integralInnerL A μ p k hν σ (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn σ)) = 0 ↔
      σ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have := A.compactSpace
  have := hν.isOpenPosMeasure
  have := hν.isLocallyFiniteMeasure
  rw [integralInnerL_ofContMDiffSection, ContMDiffSection.coe_ofLE] at h
  exact ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero σ.isClosed_tsupport.isCompact h

/-! ### The orthogonal complement of a finite-dimensional space of sections -/

variable [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] (hkn : (k : ℕ∞ω) ≤ n)

/-- *A finite-dimensional space of sections and its $`L^2`-orthogonal complement.* Let {lean}`K` be
a finite-dimensional space of $`C^n` sections of {lean}`V`, with $`k \le n`. In $`W^{k,p}(V)`,
$`1 \le p \le \infty`, the image of {lean}`K` and the elements $`w` with
$`\int \langle\!\langle \sigma(x), s(x) \rangle\!\rangle \, d\nu = 0` for every $`\sigma \in K`,
where $`s` represents $`w`, are topological complements. -/
theorem isTopCompl_map_ofContMDiffSection_comp_ofLE (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    [FiniteDimensional ℝ K] :
    (K.map ((ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn))).IsTopCompl
      (⨅ σ : K, (integralInnerL A μ p k hν (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯)).ker) :=
  isTopCompl_map_iInf_ker (B := integralInnerL A μ p k hν) fun _ _ h ↦
    (integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff hν hkn).1 h

/-- *The projection onto a finite-dimensional space of sections is the $`L^2`-orthogonal
projection.* Let {lean}`K` be a finite-dimensional space of $`C^n` sections of {lean}`V`, with
$`k \le n`. For $`C^n` sections {lean}`u` and {lean}`w` with $`w \in K`, the projection of
$`u \in W^{k,p}(V)` onto {lean}`K` along its $`L^2`-orthogonal complement is {lean}`w` exactly when
$`\int \langle\!\langle \sigma(x), u(x) - w(x) \rangle\!\rangle \, d\nu = 0` for every
$`\sigma \in K`. -/
theorem projectionL_ofContMDiffSection_ofLE_eq_iff (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    [FiniteDimensional ℝ K] {u w : Cₛ^n⟮𝓘(ℝ, E); F, V⟯} (hw : w ∈ K) :
    (K.map ((ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn))).projectionL _
        (isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K)
        (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn u)) =
        ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn w) ↔
      ∀ σ ∈ K, ∫ x, ⟪σ x, u x - w x⟫ ∂ν = 0 := by
  set h := isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K (A := A) (μ := μ) (p := p)
  set D := (ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn)
  have hD (v : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) :
      ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn v) = D v :=
    (LinearMap.comp_apply _ _ v).symm
  rw [hD, hD]
  have hDw : D w ∈ K.map D := Submodule.mem_map_of_mem hw
  -- The orthogonality of `u - w` to `K` is membership of `D u - D w` in the complement.
  have horth : D u - D w ∈ ⨅ σ : K, (integralInnerL A μ p k hν (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯)).ker ↔
      ∀ σ ∈ K, ∫ x, ⟪σ x, u x - w x⟫ ∂ν = 0 := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← map_sub, D,
      LinearMap.comp_apply, integralInnerL_ofContMDiffSection, ContMDiffSection.coe_ofLE,
      ContMDiffSection.coe_sub, Pi.sub_apply, Subtype.forall]
  rw [← horth]
  constructor
  · intro hu
    rw [← hu]
    exact Submodule.sub_projection_mem h.isCompl _
  · intro hu
    -- `D u = D w + (D u - D w)` with `D w ∈ D K` and `D u - D w` in the complement.
    rw [← sub_add_cancel (D u) (D w), map_add, Submodule.projectionL_apply_eq_zero_iff h |>.2 hu,
      Submodule.projectionL_apply_left h ⟨D w, hDw⟩, zero_add]

/-- *Existence of the $`L^2`-orthogonal projection.* Let {lean}`K` be a finite-dimensional space of
$`C^n` sections of {lean}`V`, with $`k \le n`. For every $`C^n` section {lean}`u`, the projection of
$`u \in W^{k,p}(V)` onto {lean}`K` along its $`L^2`-orthogonal complement is a $`w \in K` with
$`\int \langle\!\langle \sigma(x), u(x) - w(x) \rangle\!\rangle \, d\nu = 0` for every
$`\sigma \in K`. -/
theorem exists_projectionL_ofContMDiffSection_ofLE_eq (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    [FiniteDimensional ℝ K] (u : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) :
    ∃ w ∈ K, (∀ σ ∈ K, ∫ x, ⟪σ x, u x - w x⟫ ∂ν = 0) ∧
      (K.map ((ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn))).projectionL _
        (isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K)
        (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn u)) =
        ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn w) := by
  obtain ⟨w, hw, hwu⟩ := Submodule.projectionL_apply_mem
    (isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K (A := A) (μ := μ) (p := p))
    (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn u))
  exact ⟨w, hw, (projectionL_ofContMDiffSection_ofLE_eq_iff hν hkn K hw).1 hwu.symm, hwu.symm⟩

end TauCeti.SobolevSection
