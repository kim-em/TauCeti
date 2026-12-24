/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip
public import TauCeti.Geometry.Symplectic.Floer.Transversality.WeakCokernel
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.MeasureTheory.Function.Lp.Dual.SupSpan
import TauCeti.Topology.Algebra.Order.Floor
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal linearized Floer operator on the cylinder and on the strip is onto

Let $`1 < p < \infty` and let
$`D_u : W^{1,p}(\mathbb{R} \times S^1, V) \to L^p(\mathbb{R} \times S^1, V)` be the Sobolev
realization of the linearized Floer operator along a map $`u` of the cylinder into a
finite-dimensional symplectic vector space $`V`
({name}`TauCeti.SymplecticForm.floerSobolevOperator`), for Floer data $`(J, K_s, K_t)`. Varying the
Hamiltonian $`K_s` by $`\delta K` changes the Floer operator by $`-X_{\delta K}(u)`. The *universal
operator* adds these variations to $`D_u`, $`(\xi, \delta K) \mapsto D_u \xi - X_{\delta K}(u)`.
This file proves that it is onto $`L^p` as soon as $`D_u` has closed range of finite codimension, as
a Fredholm operator does, even when $`\delta K` is restricted to smooth compactly supported
variations supported in a set $`W` that is a neighbourhood of the graph of $`u` over an arbitrary
nonempty open subset $`U` of the open strip $`\mathbb{R} \times (0, 1)`, a fundamental domain of the
cylinder: every element of $`L^p` is $`D_u \xi` plus a finite linear combination of such variation
terms, the Hamiltonian variations {forward}`TauCeti.SymplecticForm.hamiltonianVariations`
({forward}`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`).
Since the range of $`D_u` has finite codimension, finitely many Hamiltonian variations already
suffice
({forward (full := TauCeti.SymplecticForm.exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top)}`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`,
in the namespace {name}`TauCeti.SymplecticForm`). This is the surjectivity of the universal operator
on which the Sard–Smale construction of regular Floer data rests, for the free Hamiltonian
directions of an inhomogeneous core. The exponents $`p > 2` matter there: the nonlinear Floer
section {name}`TauCeti.SymplecticForm.floerSection` is defined on $`W^{1,p}`, $`2 < p < \infty`,
where maps have continuous representatives, and its derivative at a solution is $`D_u` on
$`W^{1,p}`.

The argument uses $`D_u` only through the maps supported in the open strip, so it is proved for
every linear operator $`D` into $`L^p(\mathbb{R} \times [0, 1], V)` with closed range of finite
codimension that realizes the linearized Floer operator on these maps
({forward}`TauCeti.SymplecticForm.range_sup_span_hamiltonianVariations_eq_top`). Besides the
cylinder, this covers the strip $`\mathbb{R} \times [0, 1]` with boundary values in subspaces
$`F_0`, $`F_1` of $`V`, the linear model of Floer strips with boundary on two Lagrangians: the maps
supported in the open strip are test sections of the strip for all boundary conditions
({name}`TauCeti.StripSobolev.mem_testSection_of_tsupport_subset`), so the universal operator of the
Sobolev realization
$`D_u : W^{1,p}_F(\mathbb{R} \times [0, 1], V) \to L^p(\mathbb{R} \times [0, 1], V)`
({name}`TauCeti.SymplecticForm.floerStripSobolevOperator`) is onto as well
({forward}`TauCeti.SymplecticForm.range_floerStripSobolevOperator_sup_span_hamiltonianVariations_eq_top`),
and finitely many Hamiltonian variations suffice
({forward (full := TauCeti.SymplecticForm.exists_finset_subset_hamiltonianVariations_range_floerStripSobolevOperator_sup_span_eq_top)}`exists_finset_subset_hamiltonianVariations_range_floerStripSobolevOperator_sup_span_eq_top`,
in the namespace {name}`TauCeti.SymplecticForm`). The variations are supported in the interior of
the strip, so the boundary conditions play no role in the argument.

The proof is the standard one (McDuff–Salamon, Proposition 3.2.1). The statements and the closing
argument follow the Morse analogue
{name (scope := "TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation")}`TauCeti.range_trajectoryOperator_sup_metricVariations_eq_top_of_isClosed_of_coFG`
in {module -checked}`TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation`.

* *Closed range.* The range of $`D_u` is closed and of finite codimension, so every subspace
  containing it is closed ({name}`Submodule.isClosed_mono_of_finiteDimensional_quotient`). By the
  Hahn–Banach theorem, the sum of the range of $`D_u` and the span of the variation terms is
  therefore all of $`L^p` as soon as every continuous functional $`\Lambda` annihilating it vanishes
  ({name (scope := "TauCeti.Analysis.Normed.Module.Annihilator")}`Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero`).
* *Duality.* For a uniformly convex $`V`, such as an inner product space, $`\Lambda` is integration
  against a covector field $`\eta \in L^{p'}(\mathbb{R} \times [0, 1], V^\star)` for the conjugate
  exponent $`p'`, which is $`> 1` since $`p < \infty` ({name}`MeasureTheory.Lp.strongDualEquiv`).
  These two steps are {name}`MeasureTheory.Lp.sup_span_eq_top_of_forall_ae_eq_zero`.
* *The variation terms.* A variation $`\delta K` that is $`C^1`, of compact support and supported
  over $`U` changes the Floer operator by $`-X_{\delta K}(u)`
  ({name}`TauCeti.SymplecticForm.floerOperator_add_const_mul_left_of_tsupport_subset`), and not at
  all off $`U` ({name}`TauCeti.SymplecticForm.floerOperator_add_sub_eq_zero`), so its variation term
  is continuous with compact support, and lies in every $`L^p` of the strip
  ({forward}`TauCeti.SymplecticForm.memLp_floerOperator_add_sub`).
* *Weak cokernel elements.* For a smooth map $`\xi` with compact support in the open strip
  $`\mathbb{R} \times (0, 1)`, $`D_u \xi` lies in the range of $`D`: on the cylinder $`\xi`
  periodizes to a test section ({name}`TauCeti.CylinderSobolev.comp_fract_mem_testSection`) that
  agrees with $`\xi` on the open strip, which carries the strip measure
  ({name}`TauCeti.StripSobolev.ae_mem_openStrip`). So $`\eta` annihilates $`D_u \xi` for every such
  $`\xi`, and every variation term supported in $`W` over $`U`: it is a weak cokernel element of the
  universal operator on the open strip. Such elements vanish
  ({name (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub)}`ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub`
  in the namespace {name}`TauCeti.SymplecticForm`), so $`\Lambda = 0`.

The closed range of finite codimension is a hypothesis. It holds whenever $`D_u` is Fredholm. On
$`W^{1,2}` this is proved for compatible Floer data cylindrical near the ends
({name}`TauCeti.Floer.IsCylindricalNearEnds`) along a map asymptotic to nondegenerate orbits
({name}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`). For
such data, with $`J` and $`u` of class $`C^2` and $`K_s`, $`K_t` of class $`C^3`, the surjectivity
onto $`L^2` holds with no further hypothesis
({forward (full := TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_cylindrical_of_compatible)}`range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_cylindrical_of_compatible`),
and finitely many variations suffice
({forward (full := TauCeti.SymplecticForm.exists_finset_subset_hamiltonianVariations_range_sup_span_eq_top_of_cylindrical_of_compatible)}`exists_finset_subset_hamiltonianVariations_range_sup_span_eq_top_of_cylindrical_of_compatible`),
both in the namespace {name}`TauCeti.SymplecticForm`. These data include continuation cylinders and
the pair of pants capped at an input, whose cases are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Transversality` and
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Transversality`, and
the $`s`-independent data $`(J_t, 0, H_t)` of a Floer trajectory
({forward (full := TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_compatible)}`range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_compatible`).

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 (the universal operator is onto).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev StripSobolev

section VariationTerm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {δK : ℝ × ℝ → V → ℝ}
  {U : Set (ℝ × ℝ)}

/-- *The variation terms lie in every $`L^p`.* Let {lean}`δK` be a $`C^1` variation of $`K_s`, of
compact support and supported over an open set {lean}`U` of the plane, over which $`K_s` is
differentiable along the graph of {lean}`u` and {lean}`u` is continuous. Then the change
$`z \mapsto F(J, K_s + \delta K, K_t)(u)(z) - F(J, K_s, K_t)(u)(z)` of the Floer operator, which is
$`-X_{\delta K}(u)`, is continuous with compact support, and lies in every $`L^p` of the strip. -/
theorem memLp_floerOperator_add_sub (hU : IsOpen U)
    (hKs : ∀ z ∈ U, DifferentiableAt ℝ (Ks z) (u z)) (hu : ContinuousOn u U)
    (hδK : ContDiff ℝ 1 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
      ω.floerOperator J Ks Kt u z) p stripMeasure := by
  set f := fun z ↦ ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
    ω.floerOperator J Ks Kt u z
  -- The variation is supported over the compact set `C ⊆ U` of the domain.
  set C := Prod.fst '' tsupport (uncurry δK)
  have hC : IsCompact C := hδKc.isCompact.image continuous_fst
  have hCU : C ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hδKU hw).1
  have hoff (z : ℝ × ℝ) (hz : z ∉ C) : f z = 0 :=
    ω.floerOperator_add_sub_eq_zero J Ks Kt δK u fun y ↦
      image_eq_zero_of_notMem_tsupport (f := uncurry δK) fun h ↦ hz ⟨(z, y), h, rfl⟩
  -- The variation term is `-X_{δK}(u)`.
  have hon (z : ℝ × ℝ) : f z = -ω.hamiltonianVectorField (δK z) (u z) :=
    ω.floerOperator_add_sub_floerOperator_of_tsupport_subset J Ks Kt u hKs hδK hδKU z
  have hX : Continuous fun w : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (δK w.1) w.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hδK)).continuous
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z ↦ by
    by_cases hz : z ∈ U
    · exact ((hX.comp_continuousOn (continuousOn_id.prodMk hu)).neg.congr
        fun z _ ↦ hon z).continuousAt
        (hU.mem_nhds hz)
    · exact continuousAt_const.congr (Filter.eventually_of_mem
        ((isOpen_compl_iff.2 hC.isClosed).mem_nhds fun h ↦ hz (hCU h)) fun w hw ↦ (hoff w hw).symm)
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.intro hC hoff)

variable (ω J Ks Kt u) in
/-- The *Hamiltonian variations* of the Floer operator in
$`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`: the classes in
$`L^p(\mathbb{R} \times [0, 1], V)` (for the strip measure, shared by the strip and, through its
fundamental domain, the cylinder) of the changes $`F(J, K_s + \delta K, K_t)(u) - F(J, K_s, K_t)(u)`
of the Floer operator, for smooth variations $`\delta K` of $`K_s` of compact support, supported in
{lean}`W`. Where $`K_s` is differentiable along {lean}`u`, the change is $`-X_{\delta K}(u)`, the
direction in which varying $`K_s` moves the Floer equation at {lean}`u`. -/
def hamiltonianVariations (p : ℝ≥0∞) (W : Set ((ℝ × ℝ) × V)) : Set (Lp V p stripMeasure) :=
  {g | ∃ δK : ℝ × ℝ → V → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧ HasCompactSupport (uncurry δK) ∧
    tsupport (uncurry δK) ⊆ W ∧
    g =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
      ω.floerOperator J Ks Kt u z}

/-- Membership in the Hamiltonian variations. -/
theorem mem_hamiltonianVariations {p : ℝ≥0∞} {W : Set ((ℝ × ℝ) × V)} {g : Lp V p stripMeasure} :
    g ∈ ω.hamiltonianVariations J Ks Kt u p W ↔ ∃ δK : ℝ × ℝ → V → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧ HasCompactSupport (uncurry δK) ∧
        tsupport (uncurry δK) ⊆ W ∧
        g =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
          ω.floerOperator J Ks Kt u z :=
  Iff.rfl

/-- Hamiltonian variations supported in a smaller set are Hamiltonian variations supported in a
larger one. -/
theorem hamiltonianVariations_mono {p : ℝ≥0∞} {W W' : Set ((ℝ × ℝ) × V)} (h : W ⊆ W') :
    ω.hamiltonianVariations J Ks Kt u p W ⊆ ω.hamiltonianVariations J Ks Kt u p W' :=
  fun _ ⟨δK, h₁, h₂, h₃, h₄⟩ ↦ ⟨δK, h₁, h₂, h₃.trans h, h₄⟩

end VariationTerm

/-- Integrals over the strip are integrals over the open strip $`\mathbb{R} \times (0, 1)`. -/
private theorem integral_stripMeasure (f : ℝ × ℝ → ℝ) :
    ∫ z, f z ∂stripMeasure = ∫ z in univ ×ˢ Ioo (0 : ℝ) 1, f z := by
  rw [stripMeasure_eq_restrict_univ_prod_Ioo]

section Surjective

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)}
  {W : Set ((ℝ × ℝ) × V)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- *Annihilating the Hamiltonian variations.* A covector field {lean}`η` on the strip annihilating
every Hamiltonian variation in {lean}`W`, $`\int \eta\, g = 0`, annihilates the change of the Floer
operator under each such variation {lean}`δK` supported over an open subset {lean}`U` of the open
strip $`\mathbb{R} \times (0, 1)`, integrated over the plane. -/
private theorem integral_floerOperator_add_sub_eq_zero (hU : IsOpen U)
    (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    (hKs : ∀ z ∈ U, DifferentiableAt ℝ (Ks z) (u z)) (hu : ContinuousOn u U)
    {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ∀ g ∈ ω.hamiltonianVariations J Ks Kt u p W, ∫ z, η z (g z) ∂stripMeasure = 0)
    {δK : ℝ × ℝ → V → ℝ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry δK))
    (h₂ : HasCompactSupport (uncurry δK)) (h₃ : tsupport (uncurry δK) ⊆ W ∩ U ×ˢ univ) :
    ∫ z, η z (ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
      ω.floerOperator J Ks Kt u z) = 0 := by
  have hmem := memLp_floerOperator_add_sub (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (δK := δK) hU
    hKs hu (h₁.of_le (WithTop.coe_le_coe.2 le_top)) h₂ (h₃.trans inter_subset_right) p
  have h0 := hη _ (mem_hamiltonianVariations.2
    ⟨δK, h₁, h₂, h₃.trans inter_subset_left, hmem.coeFn_toLp⟩)
  -- Off `U`, hence off the open strip, the variation does not change the Floer operator.
  rwa [integral_congr_ae (hmem.coeFn_toLp.mono fun z hz ↦ by rw [hz]), integral_stripMeasure,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      beta_reduce
      rw [ω.floerOperator_add_sub_eq_zero J Ks Kt δK u fun y ↦ image_eq_zero_of_notMem_tsupport
        (f := uncurry δK) (x := (z, y)) fun hy ↦ hz (hUΩ (h₃ hy).2.1), map_zero]] at h0

/-- *Annihilating the linearized operator.* A covector field {lean}`η` on the strip annihilating a
representative {lean}`g` of $`D_u \xi`, $`\int \eta\, g = 0`, for a map {lean}`ξ` supported in the
open strip $`\mathbb{R} \times (0, 1)`, annihilates $`D_u \xi` integrated over the plane. -/
private theorem integral_floerLinearization_eq_zero_of_ae_eq {η : ℝ × ℝ → V →L[ℝ] ℝ}
    {ξ g : ℝ × ℝ → V} (hξΩ : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    (hg : g =ᵐ[stripMeasure] ω.floerLinearization J Ks Kt u ξ)
    (hη : ∫ z, η z (g z) ∂stripMeasure = 0) :
    ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0 := by
  -- Off the open strip, which carries the strip measure, `D_u ξ` vanishes.
  rwa [integral_congr_ae (hg.mono fun z hz ↦ by rw [hz]), integral_stripMeasure,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [ω.floerLinearization_of_notMem_tsupport J Ks Kt u fun h ↦ hz (hξΩ h), map_zero]] at hη

/-- *The universal linearized Floer operator is onto.* Let {lean}`V` be a finite-dimensional
uniformly convex real normed space, such as an inner product space, with a symplectic form
{lean}`ω`, and let the Floer data $`(J, K_s, K_t)` and the map {lean}`u` be regular over the open
strip $`\mathbb{R} \times (0, 1)`: {lean}`J` is $`C^2` and the Hamiltonians $`K_s`, $`K_t` are
$`C^3` near the graph of {lean}`u`, {lean}`u` is $`C^2`, and $`J(z, u z)^2 = -1`. Let
$`1 < p < \infty`, and let $`D : X \to L^p(\mathbb{R} \times [0, 1], V)` be a linear operator
realizing the linearized Floer operator on the maps supported in the open strip: for every smooth
map $`\xi` with compact support in the open strip, some $`x \in X` has $`D x = D_u \xi` almost
everywhere on the strip. Suppose that the range of {lean}`D` is closed of finite codimension, as for
a Fredholm operator. Let {lean}`U` be a nonempty open subset of the open strip, and {lean}`W` a
neighbourhood of the graph of {lean}`u` over {lean}`U`. Then every element of $`L^p` is $`D x` plus
a finite linear combination of Hamiltonian variations in {lean}`W`
({name}`TauCeti.SymplecticForm.hamiltonianVariations`).

This applies to the Sobolev realizations of the linearized Floer operator on the cylinder
({forward}`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`),
whose domain contains the periodizations of the maps supported in the open strip, and on the strip
with boundary conditions
({forward}`TauCeti.SymplecticForm.range_floerStripSobolevOperator_sup_span_hamiltonianVariations_eq_top`),
whose domain contains these maps themselves. -/
theorem range_sup_span_hamiltonianVariations_eq_top [UniformConvexSpace V] {X : Type*}
    [AddCommGroup X] [Module ℝ X] {D : X →ₗ[ℝ] Lp V p stripMeasure} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1 →
        ∃ x, D x =ᵐ[stripMeasure] ω.floerLinearization J Ks Kt u ξ)
    (hDc : IsClosed (D.range : Set (Lp V p stripMeasure))) (hDf : D.range.CoFG) (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1) (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    D.range ⊔ Submodule.span ℝ (ω.hamiltonianVariations J Ks Kt u p W) = ⊤ := by
  set Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
  -- The range of `D` is closed of finite codimension, so it suffices that every covector field
  -- `η` in `L^{p'}` annihilating the range and the variations vanishes.
  refine Lp.sup_span_eq_top_of_forall_ae_eq_zero hp hp_top hDc hDf fun η hηD hηT ↦ ?_
  have hη : MemLpLoc p.conjExponent Ω η := MemLp.memLpLoc (by
    rw [← stripMeasure_eq_restrict_univ_prod_Ioo]
    exact Lp.memLp η)
  -- It is a weak cokernel element of the universal operator: it annihilates `D_u ξ`, which is in
  -- the range of `D` and vanishes off the open strip, for every `ξ` supported in the open strip.
  have hDη (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hξc : HasCompactSupport ξ)
      (hξΩ : tsupport ξ ⊆ Ω) : ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0 := by
    obtain ⟨x, hx⟩ := hD ξ hξ hξc hξΩ
    exact integral_floerLinearization_eq_zero_of_ae_eq hξΩ hx
      (hηD _ (LinearMap.mem_range_self D x))
  have hKη (δK : ℝ × ℝ → V → ℝ) (h₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry δK))
      (h₂ : HasCompactSupport (uncurry δK)) (h₃ : tsupport (uncurry δK) ⊆ W ∩ U ×ˢ univ) :
      ∫ z, η z (ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
        ω.floerOperator J Ks Kt u z) = 0 :=
    integral_floerOperator_add_sub_eq_zero (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) hU hUΩ
      (fun z hz ↦ ((hKs z (hUΩ hz)).differentiableAt (by norm_num)).comp (u z)
        ((differentiableAt_const z).prodMk differentiableAt_id))
      (fun z hz ↦ (hu z (hUΩ hz)).continuousAt.continuousWithinAt) hηT h₁ h₂ h₃
  have h0 := ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub
    (isOpen_univ.prod isOpen_Ioo) (isPreconnected_univ.prod isPreconnected_Ioo) hJ hJJ hKs hKt hu
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).1 hp_top.lt_top) hη hDη hU
    hUne hUΩ (fun z hz ↦ inter_mem (hW z hz) ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
    hKη
  -- So `η` vanishes almost everywhere on the open strip, which carries the strip measure.
  rwa [← stripMeasure_eq_restrict_univ_prod_Ioo] at h0

/-- *The universal linearized Floer operator on the cylinder is onto.* Let {lean}`V` be a
finite-dimensional uniformly convex real normed space, such as an inner product space, with a
symplectic form {lean}`ω`, and let the Floer data $`(J, K_s, K_t)` and the map {lean}`u` be regular
over the open strip $`\mathbb{R} \times (0, 1)`: {lean}`J` is $`C^2` and the Hamiltonians $`K_s`,
$`K_t` are $`C^3` near the graph of {lean}`u`, {lean}`u` is $`C^2`, and $`J(z, u z)^2 = -1`. Let
$`1 < p < \infty`. Suppose that the coefficients of the linearized operator are essentially bounded
on the cylinder and that its Sobolev realization
$`D_u : W^{1,p}(\mathbb{R} \times S^1, V) \to L^p(\mathbb{R} \times S^1, V)` has closed range of
finite codimension, as a Fredholm operator does. Let {lean}`U` be a nonempty open subset of the open
strip, and {lean}`W` a neighbourhood of the graph of {lean}`u` over {lean}`U`. Then every element of
$`L^p` is $`D_u \xi` plus a finite linear combination of Hamiltonian variations in {lean}`W`
({name}`TauCeti.SymplecticForm.hamiltonianVariations`), the variation terms
$`F(J, K_s + \delta K, K_t)(u) - F(J, K_s, K_t)(u)` for smooth variations $`\delta K` of $`K_s` of
compact support supported in {lean}`W`. -/
theorem range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top
    [UniformConvexSpace V] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
    (hDc : IsClosed ((ω.floerSobolevOperator p J Ks Kt u).range : Set (Lp V p stripMeasure)))
    (hDf : (ω.floerSobolevOperator p J Ks Kt u).range.CoFG) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1) (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    (ω.floerSobolevOperator p J Ks Kt u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariations J Ks Kt u p W) = ⊤ := by
  refine range_sup_span_hamiltonianVariations_eq_top hp hp_top hJ hJJ hKs hKt hu
    (fun ξ hξ hξc hξS ↦ ?_) hDc hDf hU hUne hUΩ hW
  -- The periodization of `ξ` is a test section of the cylinder, agreeing with `ξ` near every point
  -- of the open strip, which carries the strip measure.
  set ξp : testSection V := ⟨_, comp_fract_mem_testSection (hξ.of_le (by norm_num)) hξc hξS⟩
  refine ⟨⟨jetLp p (testSection V) ξp, jetLp_mem_jetClosure ξp⟩, ?_⟩
  filter_upwards [floerSobolevOperator_jetLp_ae_eq ω (p := p) hM ξp, ae_mem_openStrip]
    with z hz hzΩ
  rw [ContinuousLinearMap.coe_coe, hz, ω.floerLinearization_congr_of_eventuallyEq J Ks Kt u
    (apply_fract_snd_eventuallyEq_self hzΩ.2)]

/-- *Finitely many Hamiltonian variations make the linearized Floer operator onto.* Under the
hypotheses of
{name}`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`,
finitely many Hamiltonian variations in {lean}`W` already span $`L^p(\mathbb{R} \times S^1, V)`
together with the range of the Sobolev realization $`D_u`, which has finite codimension. -/
theorem exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top
    [UniformConvexSpace V] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
    (hDc : IsClosed ((ω.floerSobolevOperator p J Ks Kt u).range : Set (Lp V p stripMeasure)))
    (hDf : (ω.floerSobolevOperator p J Ks Kt u).range.CoFG) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1) (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    ∃ t : Finset (Lp V p stripMeasure), (t : Set _) ⊆ ω.hamiltonianVariations J Ks Kt u p W ∧
      (ω.floerSobolevOperator p J Ks Kt u).range ⊔ Submodule.span ℝ t = ⊤ :=
  have := hDf
  Submodule.exists_finset_subset_sup_span_eq_top
    (range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top hp hp_top hJ hJJ hKs hKt hu
      hM hDc hDf hU hUne hUΩ hW)

/-- *The universal linearized Floer operator on the strip with boundary conditions is onto.* Let
{lean}`V` be a finite-dimensional uniformly convex real normed space, such as an inner product
space, with a symplectic form {lean}`ω`, let {lean}`F₀`, {lean}`F₁` be subspaces of {lean}`V`, and
let the Floer data $`(J, K_s, K_t)` and the map {lean}`u` be regular over the open strip
$`\mathbb{R} \times (0, 1)`: {lean}`J` is $`C^2` and the Hamiltonians $`K_s`, $`K_t` are $`C^3` near
the graph of {lean}`u`, {lean}`u` is $`C^2`, and $`J(z, u z)^2 = -1`. Let $`1 < p < \infty`. Suppose
that the coefficients of the linearized operator are essentially bounded on the strip and that its
Sobolev realization
$`D_u : W^{1,p}_F(\mathbb{R} \times [0, 1], V) \to L^p(\mathbb{R} \times [0, 1], V)` on sections
with boundary values in {lean}`F₀` and {lean}`F₁`
({name}`TauCeti.SymplecticForm.floerStripSobolevOperator`) has closed range of finite codimension,
as a Fredholm operator does. Let {lean}`U` be a nonempty open subset of the open strip, and
{lean}`W` a neighbourhood of the graph of {lean}`u` over {lean}`U`. Then every element of $`L^p` is
$`D_u \xi` plus a finite linear combination of Hamiltonian variations in {lean}`W`
({name}`TauCeti.SymplecticForm.hamiltonianVariations`). -/
theorem range_floerStripSobolevOperator_sup_span_hamiltonianVariations_eq_top
    [UniformConvexSpace V] {F₀ F₁ : Submodule ℝ V} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
    (hDc : IsClosed ((ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).range :
      Set (Lp V p stripMeasure)))
    (hDf : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).range.CoFG) (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1) (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariations J Ks Kt u p W) = ⊤ :=
  -- A map supported in the open strip is itself a test section of the strip.
  range_sup_span_hamiltonianVariations_eq_top hp hp_top hJ hJJ hKs hKt hu
    (fun ξ hξ hξc hξS ↦ ⟨_, floerStripSobolevOperator_jetLp_ae_eq hM
      ⟨ξ, mem_testSection_of_tsupport_subset (hξ.of_le (by norm_num)) hξc hξS⟩⟩)
    hDc hDf hU hUne hUΩ hW

/-- *Finitely many Hamiltonian variations make the linearized Floer operator on the strip onto.*
Under the hypotheses of
{name}`TauCeti.SymplecticForm.range_floerStripSobolevOperator_sup_span_hamiltonianVariations_eq_top`,
finitely many Hamiltonian variations in {lean}`W` already span $`L^p(\mathbb{R} \times [0, 1], V)`
together with the range of the Sobolev realization $`D_u` on $`W^{1,p}_F`, which has finite
codimension. -/
theorem
    exists_finset_subset_hamiltonianVariations_range_floerStripSobolevOperator_sup_span_eq_top
    [UniformConvexSpace V] {F₀ F₁ : Submodule ℝ V} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
    (hDc : IsClosed ((ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).range :
      Set (Lp V p stripMeasure)))
    (hDf : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).range.CoFG) (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1) (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    ∃ t : Finset (Lp V p stripMeasure), (t : Set _) ⊆ ω.hamiltonianVariations J Ks Kt u p W ∧
      (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).range ⊔ Submodule.span ℝ t = ⊤ :=
  have := hDf
  Submodule.exists_finset_subset_sup_span_eq_top
    (range_floerStripSobolevOperator_sup_span_hamiltonianVariations_eq_top hp hp_top hJ hJJ hKs
      hKt hu hM hDc hDf hU hUne hUΩ hW)

end Surjective

section Compatible

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {U : Set (ℝ × ℝ)}

/-- *The linearized Floer operator of $`C^3` data cylindrical near the ends is Fredholm.* This is
{name}`isFredholm_floerSobolevOperator_of_cylindrical_of_compatible` with the $`C^3` regularity of
the end Hamiltonians $`H\pm` derived from that of $`K_t`, of which they are the slices at
$`s = \mp R`. -/
private theorem isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_contDiff
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm :=
  ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω hcyl hJ hKs
    (hKt.of_le (by norm_num)) hJc hu hXm
    (hcyl.contDiff_endData_neg hJ hKt).2 hHmper hxm hxmper hndm huxm hδm hXp
    (hcyl.contDiff_endData_pos hJ hKt).2 hHpper hxp hxpper hndp huxp hδp

/-- *The universal linearized Floer operator of data cylindrical near the ends is onto.* Let
{lean}`F` be a finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let the Floer data $`(J, K_s, K_t)` be
compatible with {lean}`ω`, with {lean}`J` of class $`C^2` and $`K_s`, $`K_t` of class $`C^3` on the
whole cylinder, and cylindrical near the ends: equal to $`({J_-}_t, 0, {H_-}_t)` for $`s \le -R` and
to $`({J_+}_t, 0, {H_+}_t)` for $`s \ge R`. Let the end Hamiltonians $`H\pm`, which are $`C^3` as
slices of $`K_t`, be one-periodic with globally Lipschitz suspended vector fields, with one-periodic
orbits $`x\pm` whose initial points are nondegenerate fixed points of the time-one maps. Let
{lean}`u` be a $`C^2` map whose loops converge uniformly to $`x_-` at $`-\infty` and to $`x_+` at
$`+\infty`, with slice defects $`\partial t u - X_{{H_\pm}_t}(u)` tending uniformly to zero at the
corresponding end. Then for a nonempty open subset {lean}`U` of the open strip
$`\mathbb{R} \times (0, 1)` and a neighbourhood {lean}`W` of the graph of {lean}`u` over {lean}`U`,
every element of $`L^2(\mathbb{R} \times S^1, F)` is $`D_u \xi` plus a finite linear combination of
Hamiltonian variations in {lean}`W`. This covers continuation cylinders and the cylinders obtained
by gluing a plane into an end of a pair of pants. -/
theorem
    range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_cylindrical_of_compatible
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 3 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 2 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × F)} (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariations
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u 2 W) = ⊤ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hJ₁ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap :=
    hJ.of_le (by norm_num)
  -- The data of the ends are those of the cylinder at `s = ∓R`, so their structures are `C¹` and
  -- their Hamiltonians `C³`.
  have hm := hcyl.contDiff_endData_neg hJ₁ hKt
  have hp := hcyl.contDiff_endData_pos hJ₁ hKt
  -- The realization of the linearized operator is Fredholm.
  have hD := isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_contDiff ω hω hcyl hJ₁
    (hKs.of_le (by norm_num)) hKt hJc (hu.of_le (by norm_num)) hXm hHmper hxm hxmper hndm huxm hδm
    hXp hHpper hxp hxpper hndp huxp hδp
  exact range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top ENNReal.one_lt_two
    ENNReal.ofNat_ne_top (fun _ _ ↦ hJ.contDiffAt) (fun _ _ ↦ by ext v; simp)
    (fun _ _ ↦ hKs.contDiffAt) (fun _ _ ↦ hKt.contDiffAt) (fun _ _ ↦ hu.contDiffAt)
    (ω.memLp_floerJetCoeff_of_cylindrical hcyl (hu.of_le (by norm_num)) (hm.2.of_le (by norm_num))
      hm.1 huxm hδm (hp.2.of_le (by norm_num)) hp.1 huxp hδp)
    hD.isClosed_range hD.finite_coker hU hUne hUΩ hW

/-- *Finitely many Hamiltonian variations make the linearized Floer operator of data cylindrical
near the ends onto.* Under the hypotheses of
{name}`range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_cylindrical_of_compatible`,
there are finitely many Hamiltonian variations $`y_1, \ldots, y_N` in {lean}`W` such that every
element of $`L^2(\mathbb{R} \times S^1, F)` is $`D_u \xi + \sum c_i y_i`. -/
theorem
    exists_finset_subset_hamiltonianVariations_range_sup_span_eq_top_of_cylindrical_of_compatible
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 3 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 2 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × F)} (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    ∃ t : Finset (Lp F 2 stripMeasure), (t : Set _) ⊆ ω.hamiltonianVariations
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u 2 W ∧
      (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).range ⊔ Submodule.span ℝ t = ⊤ := by
  have := (isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_contDiff ω hω hcyl
    (hJ.of_le (by norm_num)) (hKs.of_le (by norm_num)) hKt hJc (hu.of_le (by norm_num)) hXm hHmper
    hxm hxmper hndm huxm hδm hXp hHpper hxp hxpper hndp huxp hδp).finite_coker
  exact Submodule.exists_finset_subset_sup_span_eq_top
    (range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_cylindrical_of_compatible
      ω hω hcyl hJ hKs hKt hJc hu hXm hHmper hxm hxmper hndm huxm hδm hXp hHpper hxp hxpper hndp
      huxp hδp hU hUne hUΩ hW)

/-- *The universal linearized Floer operator along a Floer trajectory is onto.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`J_t(y)` be a $`C^2` family of
{lean}`ω`-compatible almost complex structures, and let {lean}`H` be a one-periodic, jointly $`C^3`
time-dependent Hamiltonian whose suspended vector field is globally Lipschitz, with one-periodic
orbits $`x_-` and $`x_+` whose initial points are nondegenerate fixed points of the time-one map.
Let {lean}`u` be a $`C^2` map whose loops converge uniformly to $`x_-` at $`-\infty` and to $`x_+`
at $`+\infty`, with slice defect $`\partial t u - X_{H_t}(u)` tending uniformly to zero at both
ends. For the Floer data $`(J_t, 0, H_t)`, a nonempty open subset {lean}`U` of the open strip
$`\mathbb{R} \times (0, 1)` and a neighbourhood {lean}`W` of the graph of {lean}`u` over {lean}`U`,
every element of $`L^2(\mathbb{R} \times S^1, F)` is $`D_u \xi` plus a finite linear combination of
the variation terms of smooth variations $`\delta K` of $`K_s = 0`, of compact support and supported
in {lean}`W`. -/
theorem range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_compatible
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ → F → AlmostComplexStructure F}
    (hJ : ContDiff ℝ 2 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ t y, ω.Compatible (J t y)) {H : ℝ → F → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × F)} (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariations
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u
        2 W) = ⊤ := by
  -- The data `(J_t, 0, H_t)` are cylindrical near the ends, with end data `(J, H)` at both ends.
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × ℝ) × F ↦ (p.1.2, p.2) := contDiff_fst.snd.prodMk contDiff_snd
  exact
    range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top_of_cylindrical_of_compatible ω
    hω (Floer.isCylindricalNearEnds_comp_snd (hJ.of_le (by norm_num)) (hH.of_le (by norm_num))
      (R := 0) u)
    (hJ.comp (hg.of_le le_top)) contDiff_const (hH.comp (hg.of_le le_top)) (fun z ↦ hJc z.2) hu hX
    hHper hxm hxmper hndm huxm hδm hX hHper hxp hxpper hndp huxp hδp hU hUne hUΩ hW

end Compatible

end TauCeti.SymplecticForm
