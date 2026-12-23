/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Analysis.Distribution.WaveFrontSet.VectorValued
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Closure
import Mathlib.Analysis.Normed.Module.HahnBanach
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev wave front set of a vector-valued distribution

Let $`F` be a complex normed space and $`T : \mathcal{D}'(\Omega, F)` a distribution with values in
$`F`. Each complex-linear functional $`\ell`, a continuous linear map from $`F` to $`\mathbb{C}`
gives a complex component $`\mathcal{l} \circ T : \mathcal{D}'(\Omega, \mathbb{C})`. As for the wave
front set ({name}`Distribution.vectorWaveFrontSet`), the *$`H^s` wave front set* of $`T`
({forward}`Distribution.vectorSobolevWaveFrontSet` applied to $`s` and $`T`) is the union of the
$`H^s` wave front sets of these components, and the *$`H^s` singular support* of $`T`
({forward}`Distribution.vectorSobolevSingularSupport` applied to $`s` and $`T`) is the union of
their $`H^s` singular supports: the points near which some component is not $`H^s`.

When $`F` is finite dimensional and $`(b_i)` is a basis of $`F` (a frame), every component is a
linear combination of the frame components $`b_i^* \circ T`, so both sets are the unions over the
frame components alone, for any frame
({forward}`Distribution.vectorSobolevWaveFrontSet_eq_iUnion_basis`,
{forward}`Distribution.vectorSobolevSingularSupport_eq_iUnion_basis`). This is the notion of local
Sobolev regularity of distributions with values in a vector bundle, where $`T` is localized in a
chart and trivialized by a frame; the results here show that it does not depend on the frame. A
smooth change of frame $`G = \sum_i g_i A_i`, a function on $`E` whose values are continuous
complex-linear maps from $`F` to $`F'` does not enlarge either set
({forward}`Distribution.vectorSobolevWaveFrontSet_sum_mapCLM_smulLeftCLM_subset`,
{forward}`Distribution.vectorSobolevSingularSupport_sum_mapCLM_smulLeftCLM_subset`).

For finite-dimensional $`F` a single cutoff witnesses the regularity of all components at once. A
point $`x \in \Omega` lies outside the $`H^s` singular support of $`T` exactly when some test
function $`\varphi` with $`\varphi x \ne 0` makes
$`\eta \mapsto \langle\eta\rangle^s (\mathcal{l} \circ T) (\varphi e_{\eta})` square integrable for
every $`\mathcal{l}`, that is, $`\varphi T \in H^s` componentwise
({forward}`Distribution.notMem_vectorSobolevSingularSupport_iff`); the microlocal counterpart, with
one cutoff and one cone, is {forward}`Distribution.notMem_vectorSobolevWaveFrontSet_iff`.
Consequently both sets are relatively closed
({forward}`Distribution.isOpen_diff_vectorSobolevWaveFrontSet`,
{forward}`Distribution.isOpen_diff_vectorSobolevSingularSupport`), and every vector-valued
distribution has a finite Sobolev order near every compact set
({forward}`Distribution.exists_disjoint_vectorSobolevSingularSupport`).

## Main declarations

* {forward}`Distribution.vectorSobolevWaveFrontSet` applied to $`s` and $`T`: the $`H^s` wave front
  set of an $`F`-valued distribution.
* {forward}`Distribution.vectorSobolevSingularSupport` applied to $`s` and $`T`: its $`H^s` singular
  support, the projection of the $`H^s` wave front set
  ({forward}`Distribution.fst_image_vectorSobolevWaveFrontSet`).
* {forward}`Distribution.vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet`,
  {forward}`Distribution.vectorSobolevSingularSupport_eq_sobolevSingularSupport`: for
  $`F = \mathbb{C}` they are the $`H^s` wave front set and the $`H^s` singular support of $`T`.
* {forward}`Distribution.vectorSobolevWaveFrontSet_eq_iUnion_basis`,
  {forward}`Distribution.vectorSobolevSingularSupport_eq_iUnion_basis`,
  {forward}`Distribution.notMem_vectorSobolevSingularSupport_iff_forall_basis`: independence of the
  frame.
* {forward}`Distribution.notMem_vectorSobolevWaveFrontSet_iff`,
  {forward}`Distribution.notMem_vectorSobolevSingularSupport_iff`: one cutoff serves all components.
* {forward}`Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet`: a conic
  neighbourhood of a covector outside the $`H^s` wave front set lies outside it.
* {forward}`Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet_span`: if
  $`(x, \pm\xi)` are outside the $`H^s` wave front set, so is $`U \times \Gamma` for an open cone
  $`\Gamma` containing the nonzero multiples of $`\xi`.
* {forward}`Distribution.notMem_vectorSobolevWaveFrontSet_of_forall_re_inner`,
  {forward}`Distribution.isMicrolocallySobolevAt_re_inner_of_notMem_vectorSobolevWaveFrontSet`: for
  values in a complex inner product space, $`(x, \pm\xi)`, with $`x \in \Omega` and $`\xi \ne 0`,
  lie outside the $`H^s` wave front set exactly when the real parts
  $`\operatorname{Re} \langle w, T \rangle` of all components are microlocally $`H^s` at
  $`(x, \pm\xi)`.
* {forward}`Distribution.vectorSobolevWaveFrontSet_eq_empty_iff`: the $`H^s` wave front set is empty
  exactly when that of every component is.
* {forward}`Distribution.vectorSobolevWaveFrontSet_sum_mapCLM_smulLeftCLM_subset`,
  {forward}`Distribution.vectorSobolevSingularSupport_sum_mapCLM_smulLeftCLM_subset`: smooth changes
  of frame.
* {forward}`Distribution.exists_disjoint_vectorSobolevSingularSupport`: the local finite Sobolev
  order.
* {forward}`Distribution.vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet`:
  inclusions of $`H^s` wave front sets with a fixed order shift, on an open set, give the inclusion
  of wave front sets there.
* {forward}`Distribution.vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta_eq_empty`,
  {forward}`Distribution.vectorSobolevSingularSupport_mapCLM_toSpanSingleton_delta_eq_empty`: in
  dimension $`d`, the point mass $`\delta_{x_0} v` is $`H^s` for $`s < -d / 2`.
* {forward}`Distribution.vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta`,
  {forward}`Distribution.vectorSobolevSingularSupport_mapCLM_toSpanSingleton_delta`: in dimension
  $`d > 0`, the point mass $`\delta_{x_0} v` at $`x_0 \in \Omega` with $`v \ne 0` is not $`H^s` at
  $`x_0` for $`s \ge -d / 2`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §8.1 (the wave front set of a vector-valued distribution as the union over its
  components).
* L. Hörmander, _Lectures on Nonlinear Hyperbolic Differential Equations_, Springer, 1997,
  §11.1 (the $`H^s` wave front set).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter Module Set TopologicalSpace TestFunction MeasureTheory
open scoped Distributions Topology ContDiff InnerProduct

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-! ### The $`H^s` wave front set -/

/-- The *$`H^s` wave front set* of a distribution {lean}`T` with values in a complex normed space
{lean}`F`: the union of the $`H^s` wave front sets of its complex components $`\mathcal{l} \circ T`,
for $`\ell`, a continuous linear map from $`F` to $`\mathbb{C}`. -/
def vectorSobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, F)) : Set (E × E) :=
  ⋃ ℓ : F →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s

theorem mem_vectorSobolevWaveFrontSet_iff {s : ℝ} {T : 𝓓'(Ω, F)} {p : E × E} :
    p ∈ T.vectorSobolevWaveFrontSet s ↔
      ∃ ℓ : F →L[ℂ] ℂ, p ∈ (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s :=
  mem_iUnion

/-- The $`H^s` wave front set of each component lies in the $`H^s` wave front set. -/
theorem sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet (s : ℝ) (ℓ : F →L[ℂ] ℂ)
    (T : 𝓓'(Ω, F)) :
    (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s ⊆ T.vectorSobolevWaveFrontSet s :=
  subset_iUnion (fun ℓ : F →L[ℂ] ℂ ↦ (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s) ℓ

/-- A distribution has empty $`H^s` wave front set exactly when each of its components does. -/
theorem vectorSobolevWaveFrontSet_eq_empty_iff {s : ℝ} {T : 𝓓'(Ω, F)} :
    T.vectorSobolevWaveFrontSet s = ∅ ↔
      ∀ ℓ : F →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s = ∅ :=
  iUnion_eq_empty

/-- The $`H^s` wave front set lies in $`\Omega \times (E \setminus \{0\})`. -/
theorem vectorSobolevWaveFrontSet_subset (s : ℝ) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevWaveFrontSet s ⊆ (Ω : Set E) ×ˢ {0}ᶜ :=
  iUnion_subset fun _ ↦ sobolevWaveFrontSet_subset _ _

/-- The $`H^s` wave front set is conic in the frequency variable. -/
theorem smul_mem_vectorSobolevWaveFrontSet_iff {s : ℝ} {T : 𝓓'(Ω, F)} {x ξ : E} {t : ℝ}
    (ht : 0 < t) :
    (x, t • ξ) ∈ T.vectorSobolevWaveFrontSet s ↔ (x, ξ) ∈ T.vectorSobolevWaveFrontSet s := by
  simp only [mem_vectorSobolevWaveFrontSet_iff, smul_mem_sobolevWaveFrontSet_iff ht]

/-- The $`H^s` wave front set grows with {lean}`s`. -/
theorem vectorSobolevWaveFrontSet_mono {s t : ℝ} (hts : t ≤ s) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevWaveFrontSet t ⊆ T.vectorSobolevWaveFrontSet s :=
  iUnion_mono fun _ ↦ sobolevWaveFrontSet_mono hts _

/-- The $`H^s` wave front set is contained in the wave front set. -/
theorem vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevWaveFrontSet s ⊆ T.vectorWaveFrontSet :=
  iUnion_subset fun ℓ ↦ (sobolevWaveFrontSet_subset_waveFrontSet s _).trans
    (waveFrontSet_mapCLM_subset_vectorWaveFrontSet ℓ T)

/-- The $`H^s` wave front set lies over the support of {lean}`T`. -/
theorem vectorSobolevWaveFrontSet_subset_dsupport (s : ℝ) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevWaveFrontSet s ⊆ dsupport T ×ˢ univ :=
  (vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet s T).trans
    (vectorWaveFrontSet_subset_dsupport T)

/-- For a complex distribution the $`H^s` wave front set of {lean}`T` as a vector-valued
distribution is its $`H^s` wave front set: every component is a scalar multiple of {lean}`T`. -/
@[simp]
theorem vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, ℂ)) :
    T.vectorSobolevWaveFrontSet s = T.sobolevWaveFrontSet s := by
  refine (iUnion_subset fun ℓ ↦ ?_).antisymm ?_
  · rw [mapCLM_restrictScalars_eq_smul]
    exact sobolevWaveFrontSet_smul_subset s _ T
  -- `(ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ` is `ContinuousLinearMap.id ℝ ℂ` by definition.
  · exact (mapCLM_id T : mapCLM ((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) T = T) ▸
      sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s (.id ℂ ℂ) T

/-! #### Linear maps of the values and scalar multiples -/

/-- A complex-linear map of the values does not enlarge the $`H^s` wave front set. -/
theorem vectorSobolevWaveFrontSet_mapCLM_subset (s : ℝ) (A : F →L[ℂ] F') (T : 𝓓'(Ω, F)) :
    (mapCLM (A.restrictScalars ℝ) T).vectorSobolevWaveFrontSet s ⊆
      T.vectorSobolevWaveFrontSet s :=
  iUnion_subset fun ℓ ↦ sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s (ℓ.comp A) T

/-- An isomorphism of the values preserves the $`H^s` wave front set. -/
@[simp]
theorem vectorSobolevWaveFrontSet_mapCLM_equiv (s : ℝ) (A : F ≃L[ℂ] F') (T : 𝓓'(Ω, F)) :
    (mapCLM ((A : F →L[ℂ] F').restrictScalars ℝ) T).vectorSobolevWaveFrontSet s =
      T.vectorSobolevWaveFrontSet s := by
  refine (vectorSobolevWaveFrontSet_mapCLM_subset s _ T).antisymm ?_
  conv_lhs => rw [← mapCLM_restrictScalars_symm_mapCLM A T]
  exact vectorSobolevWaveFrontSet_mapCLM_subset s _ _

/-- A scalar multiple of {lean}`T` has $`H^s` wave front set contained in that of {lean}`T`. -/
theorem vectorSobolevWaveFrontSet_smul_subset (s : ℝ) (c : ℂ) (T : 𝓓'(Ω, F)) :
    (c • T).vectorSobolevWaveFrontSet s ⊆ T.vectorSobolevWaveFrontSet s :=
  iUnion_subset fun ℓ ↦ by
    rw [mapCLM_restrictScalars_smul]
    exact (sobolevWaveFrontSet_smul_subset s c _).trans
      (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ T)

/-- A nonzero scalar multiple of {lean}`T` has the same $`H^s` wave front set as {lean}`T`. -/
@[simp]
theorem vectorSobolevWaveFrontSet_smul (s : ℝ) {c : ℂ} (hc : c ≠ 0) (T : 𝓓'(Ω, F)) :
    (c • T).vectorSobolevWaveFrontSet s = T.vectorSobolevWaveFrontSet s := by
  refine (vectorSobolevWaveFrontSet_smul_subset s c T).antisymm ?_
  simpa [smul_smul, inv_mul_cancel₀ hc] using vectorSobolevWaveFrontSet_smul_subset s c⁻¹ (c • T)

/-- The negative of {lean}`T` has the same $`H^s` wave front set as {lean}`T`. -/
@[simp]
theorem vectorSobolevWaveFrontSet_neg (s : ℝ) (T : 𝓓'(Ω, F)) :
    (-T).vectorSobolevWaveFrontSet s = T.vectorSobolevWaveFrontSet s := by
  rw [← neg_one_smul ℂ T, vectorSobolevWaveFrontSet_smul s (neg_ne_zero.2 one_ne_zero)]

/-- The zero distribution has empty $`H^s` wave front set. -/
@[simp]
theorem vectorSobolevWaveFrontSet_zero (s : ℝ) :
    (0 : 𝓓'(Ω, F)).vectorSobolevWaveFrontSet s = ∅ := by
  simp [vectorSobolevWaveFrontSet]

/-! #### Sums -/

/-- The $`H^s` wave front set of a sum lies in the union of the $`H^s` wave front sets. -/
theorem vectorSobolevWaveFrontSet_add_subset (s : ℝ) (S T : 𝓓'(Ω, F)) :
    (S + T).vectorSobolevWaveFrontSet s ⊆
      S.vectorSobolevWaveFrontSet s ∪ T.vectorSobolevWaveFrontSet s :=
  iUnion_subset fun ℓ ↦ by
    rw [map_add]
    exact (sobolevWaveFrontSet_add_subset s _ _).trans <| union_subset_union
      (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ S)
      (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ T)

/-- The $`H^s` wave front set of a finite sum lies in the union of the $`H^s` wave front sets. -/
theorem vectorSobolevWaveFrontSet_sum_subset (s : ℝ) {ι : Type*} (t : Finset ι)
    (T : ι → 𝓓'(Ω, F)) :
    (∑ i ∈ t, T i).vectorSobolevWaveFrontSet s ⊆ ⋃ i ∈ t, (T i).vectorSobolevWaveFrontSet s :=
  iUnion_subset fun ℓ ↦ by
    rw [map_sum]
    exact (sobolevWaveFrontSet_sum_subset s _ _).trans <| iUnion₂_mono fun i _ ↦
      sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ (T i)

/-- The $`H^s` wave front set of a difference lies in the union of the $`H^s` wave front sets. -/
theorem vectorSobolevWaveFrontSet_sub_subset (s : ℝ) (S T : 𝓓'(Ω, F)) :
    (S - T).vectorSobolevWaveFrontSet s ⊆
      S.vectorSobolevWaveFrontSet s ∪ T.vectorSobolevWaveFrontSet s := by
  simpa [sub_eq_add_neg] using vectorSobolevWaveFrontSet_add_subset s S (-T)

/-! #### Smooth multiples, restriction and linear changes of coordinates -/

section SmulLeft

variable {g : E → ℝ}

/-- The $`H^s` wave front set of a smooth multiple $`g T` lies in that of {lean}`T` over
{lean}`tsupport g`. -/
theorem vectorSobolevWaveFrontSet_smulLeftCLM_subset (s : ℝ) (T : 𝓓'(Ω, F))
    (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM Ω F ⊤ g T).vectorSobolevWaveFrontSet s ⊆
      T.vectorSobolevWaveFrontSet s ∩ tsupport g ×ˢ univ :=
  iUnion_subset fun ℓ ↦ by
    rw [mapCLM_smulLeftCLM]
    exact (sobolevWaveFrontSet_smulLeftCLM_subset s _ hg).trans <|
      inter_subset_inter_left _ (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ T)

/-- At a point where $`g \ne 0`, the smooth multiple $`g T` has the same $`H^s` wave front set as
{lean}`T`. -/
theorem mem_vectorSobolevWaveFrontSet_smulLeftCLM_iff {s : ℝ} {T : 𝓓'(Ω, F)} {x ξ : E}
    (hg : ContDiff ℝ ∞ g) (hx : g x ≠ 0) :
    (x, ξ) ∈ (smulLeftCLM Ω F ⊤ g T).vectorSobolevWaveFrontSet s ↔
      (x, ξ) ∈ T.vectorSobolevWaveFrontSet s := by
  simp only [mem_vectorSobolevWaveFrontSet_iff, mapCLM_smulLeftCLM,
    mem_sobolevWaveFrontSet_smulLeftCLM_iff hg hx]

/-- Multiplying by a smooth function that vanishes nowhere on {lean}`Ω` does not change the $`H^s`
wave front set. -/
theorem vectorSobolevWaveFrontSet_smulLeftCLM_of_ne_zero (s : ℝ) (T : 𝓓'(Ω, F))
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x ∈ Ω, g x ≠ 0) :
    (smulLeftCLM Ω F ⊤ g T).vectorSobolevWaveFrontSet s = T.vectorSobolevWaveFrontSet s := by
  simp only [vectorSobolevWaveFrontSet, mapCLM_smulLeftCLM,
    sobolevWaveFrontSet_smulLeftCLM_of_ne_zero s _ hg hg0]

/-- *Smooth changes of frame.* For smooth real functions $`g_i` and complex-linear maps $`A_i` from
$`F` to $`F'`, the distribution $`\sum_i A_i(g_i T)` has $`H^s` wave front set contained in that of
{lean}`T`. This sum is the product of {lean}`T` with the smooth function
$`G = \sum_i g_i A_i \colon E \to (F \to_{L[\mathbb{C}]} F')`. -/
theorem vectorSobolevWaveFrontSet_sum_mapCLM_smulLeftCLM_subset (s : ℝ) {ι : Type*}
    (t : Finset ι) (A : ι → F →L[ℂ] F') {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (T : 𝓓'(Ω, F)) :
    vectorSobolevWaveFrontSet s
      (∑ i ∈ t, mapCLM ((A i).restrictScalars ℝ) (smulLeftCLM Ω F ⊤ (g i) T)) ⊆
      T.vectorSobolevWaveFrontSet s :=
  (vectorSobolevWaveFrontSet_sum_subset s _ _).trans <| iUnion₂_subset fun i _ ↦
    (vectorSobolevWaveFrontSet_mapCLM_subset s _ _).trans <|
      (vectorSobolevWaveFrontSet_smulLeftCLM_subset s T (hg i)).trans inter_subset_left

end SmulLeft

section Restriction

variable {Ω' : Opens E}

/-- For an open subset $`\Omega' \le \Omega`, the $`H^s` wave front set of the restriction
$`T|_{\Omega'}` is the part of the $`H^s` wave front set of {lean}`T` lying over {lean}`Ω'`. -/
theorem vectorSobolevWaveFrontSet_restrictCLM (h : Ω' ≤ Ω) (s : ℝ) (T : 𝓓'(Ω, F)) :
    (restrictCLM T : 𝓓'(Ω', F)).vectorSobolevWaveFrontSet s =
      T.vectorSobolevWaveFrontSet s ∩ (Ω' : Set E) ×ˢ univ := by
  simp only [vectorSobolevWaveFrontSet, mapCLM_restrictCLM, sobolevWaveFrontSet_restrictCLM h,
    iUnion_inter]

end Restriction

section LinearEquiv

variable {V : Opens E}

/-- *Linear changes of coordinates.* If a linear automorphism {lean}`e` of {lean}`E` identifies
{lean}`V` with {lean}`Ω`, then $`(x, \xi)` lies in the $`H^s` wave front set of the pullback
$`e^* T` exactly when $`(e x, (e^{-1})^T \xi)` lies in that of {lean}`T`. -/
theorem vectorSobolevWaveFrontSet_compCLMOfContinuousLinearEquiv (s : ℝ) (e : E ≃L[ℝ] E)
    (hVO : MapsTo e V Ω) (hOV : MapsTo e.symm Ω V) (T : 𝓓'(Ω, F)) :
    (compCLMOfContinuousLinearEquiv e hVO T).vectorSobolevWaveFrontSet s =
      Prod.map e ((e.symm : E →L[ℝ] E)†) ⁻¹' T.vectorSobolevWaveFrontSet s := by
  simp only [vectorSobolevWaveFrontSet, mapCLM_compCLMOfContinuousLinearEquiv,
    sobolevWaveFrontSet_compCLMOfContinuousLinearEquiv s e hVO hOV, preimage_iUnion]

end LinearEquiv

/-! ### Values in an inner product space -/

section InnerProductValues

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- *Real parts detect the $`H^s` wave front set.* If the real parts
$`\operatorname{Re} \langle w, T \rangle` of all components of {lean}`T` are microlocally $`H^s` at
$`(x, \xi)`, then $`(x, \xi)` lies outside the $`H^s` wave front set of {lean}`T`: every component
of {lean}`T` is
$`\operatorname{Re} \langle w, T \rangle + i \operatorname{Re} \langle i w, T \rangle` for the
vector $`w` representing it. -/
theorem notMem_vectorSobolevWaveFrontSet_of_forall_re_inner [CompleteSpace G] {s : ℝ}
    {T : 𝓓'(Ω, G)} {x ξ : E}
    (h : ∀ w : G, (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) T)).IsMicrolocallySobolevAt s x ξ) :
    (x, ξ) ∉ T.vectorSobolevWaveFrontSet s := fun hp ↦ by
  obtain ⟨ℓ, hℓ⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  exact (mem_sobolevWaveFrontSet_iff.1 hℓ).2.2
    (mapCLM_eq_re_inner_add_I_smul_re_inner ℓ T ▸ (h _).add ((h _).smul I))

/-- If $`(x, \xi)` and $`(x, -\xi)`, with $`x \in \Omega` and $`\xi \ne 0`, lie outside the $`H^s`
wave front set of {lean}`T`, then the real part $`\operatorname{Re} \langle w, T \rangle` of every
component of {lean}`T` is microlocally $`H^s` at $`(x, \xi)`. -/
theorem isMicrolocallySobolevAt_re_inner_of_notMem_vectorSobolevWaveFrontSet {s : ℝ}
    {T : 𝓓'(Ω, G)} {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ≠ 0)
    (hp : (x, ξ) ∉ T.vectorSobolevWaveFrontSet s) (hm : (x, -ξ) ∉ T.vectorSobolevWaveFrontSet s)
    (w : G) :
    (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) T)).IsMicrolocallySobolevAt s x ξ := by
  have h (ζ : E) (hζ : ζ ≠ 0) (hζT : (x, ζ) ∉ T.vectorSobolevWaveFrontSet s) :
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) T).IsMicrolocallySobolevAt s x ζ :=
    isMicrolocallySobolevAt_of_notMem_sobolevWaveFrontSet hx hζ fun h ↦
      hζT (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s _ T h)
  exact (h ξ hξ hp).re (h (-ξ) (neg_ne_zero.2 hξ) hm)

end InnerProductValues

/-! ### The $`H^s` singular support -/

/-- The *$`H^s` singular support* of a distribution {lean}`T` with values in a complex normed space
{lean}`F`: the union of the $`H^s` singular supports of its complex components
$`\mathcal{l} \circ T`, for $`\ell`, a continuous linear map from $`F` to $`\mathbb{C}`, that is,
the points of {lean}`Ω` near which some component of {lean}`T` is not $`H^s`. -/
def vectorSobolevSingularSupport (s : ℝ) (T : 𝓓'(Ω, F)) : Set E :=
  ⋃ ℓ : F →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).sobolevSingularSupport s

theorem mem_vectorSobolevSingularSupport_iff {s : ℝ} {T : 𝓓'(Ω, F)} {x : E} :
    x ∈ T.vectorSobolevSingularSupport s ↔
      ∃ ℓ : F →L[ℂ] ℂ, x ∈ (mapCLM (ℓ.restrictScalars ℝ) T).sobolevSingularSupport s :=
  mem_iUnion

/-- A point of {lean}`Ω` lies outside the $`H^s` singular support of {lean}`T` exactly when every
component of {lean}`T` is $`H^s` near it. -/
theorem notMem_vectorSobolevSingularSupport_iff_forall_isLocallySobolevAt {s : ℝ}
    {T : 𝓓'(Ω, F)} {x : E} (hx : x ∈ Ω) :
    x ∉ T.vectorSobolevSingularSupport s ↔
      ∀ ℓ : F →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallySobolevAt s x := by
  simp [mem_vectorSobolevSingularSupport_iff, hx]

/-- The $`H^s` singular support of each component lies in the $`H^s` singular support. -/
theorem sobolevSingularSupport_mapCLM_subset_vectorSobolevSingularSupport (s : ℝ)
    (ℓ : F →L[ℂ] ℂ) (T : 𝓓'(Ω, F)) :
    (mapCLM (ℓ.restrictScalars ℝ) T).sobolevSingularSupport s ⊆
      T.vectorSobolevSingularSupport s :=
  subset_iUnion (fun ℓ : F →L[ℂ] ℂ ↦ (mapCLM (ℓ.restrictScalars ℝ) T).sobolevSingularSupport s) ℓ

/-- *The projection of the $`H^s` wave front set is the $`H^s` singular support.* -/
theorem fst_image_vectorSobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, F)) :
    Prod.fst '' T.vectorSobolevWaveFrontSet s = T.vectorSobolevSingularSupport s := by
  simp only [vectorSobolevWaveFrontSet, vectorSobolevSingularSupport, image_iUnion,
    fst_image_sobolevWaveFrontSet]

/-- A distribution has empty $`H^s` singular support exactly when it has empty $`H^s` wave front
set. -/
theorem vectorSobolevSingularSupport_eq_empty_iff {s : ℝ} {T : 𝓓'(Ω, F)} :
    T.vectorSobolevSingularSupport s = ∅ ↔ T.vectorSobolevWaveFrontSet s = ∅ := by
  rw [← fst_image_vectorSobolevWaveFrontSet, image_eq_empty]

/-- The $`H^s` singular support lies in {lean}`Ω`. -/
theorem vectorSobolevSingularSupport_subset (s : ℝ) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevSingularSupport s ⊆ Ω :=
  iUnion_subset fun _ ↦ sobolevSingularSupport_subset _ _

/-- The $`H^s` singular support grows with {lean}`s`. -/
theorem vectorSobolevSingularSupport_mono {s t : ℝ} (hts : t ≤ s) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevSingularSupport t ⊆ T.vectorSobolevSingularSupport s :=
  iUnion_mono fun _ ↦ sobolevSingularSupport_mono hts _

/-- The $`H^s` singular support lies in the support. -/
theorem vectorSobolevSingularSupport_subset_dsupport (s : ℝ) (T : 𝓓'(Ω, F)) :
    T.vectorSobolevSingularSupport s ⊆ dsupport T := by
  rw [← fst_image_vectorSobolevWaveFrontSet]
  exact (image_mono (vectorSobolevWaveFrontSet_subset_dsupport s T)).trans
    (fst_image_prod_subset _ _)

/-- For a complex distribution the $`H^s` singular support of {lean}`T` as a vector-valued
distribution is its $`H^s` singular support. -/
@[simp]
theorem vectorSobolevSingularSupport_eq_sobolevSingularSupport (s : ℝ) (T : 𝓓'(Ω, ℂ)) :
    T.vectorSobolevSingularSupport s = T.sobolevSingularSupport s := by
  rw [← fst_image_vectorSobolevWaveFrontSet, vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet,
    fst_image_sobolevWaveFrontSet]

/-- A complex-linear map of the values does not enlarge the $`H^s` singular support. -/
theorem vectorSobolevSingularSupport_mapCLM_subset (s : ℝ) (A : F →L[ℂ] F') (T : 𝓓'(Ω, F)) :
    (mapCLM (A.restrictScalars ℝ) T).vectorSobolevSingularSupport s ⊆
      T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet]
  exact image_mono (vectorSobolevWaveFrontSet_mapCLM_subset s A T)

/-- An isomorphism of the values preserves the $`H^s` singular support. -/
@[simp]
theorem vectorSobolevSingularSupport_mapCLM_equiv (s : ℝ) (A : F ≃L[ℂ] F') (T : 𝓓'(Ω, F)) :
    (mapCLM ((A : F →L[ℂ] F').restrictScalars ℝ) T).vectorSobolevSingularSupport s =
      T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, vectorSobolevWaveFrontSet_mapCLM_equiv]

/-- A scalar multiple of {lean}`T` has $`H^s` singular support contained in that of {lean}`T`. -/
theorem vectorSobolevSingularSupport_smul_subset (s : ℝ) (c : ℂ) (T : 𝓓'(Ω, F)) :
    (c • T).vectorSobolevSingularSupport s ⊆ T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet]
  exact image_mono (vectorSobolevWaveFrontSet_smul_subset s c T)

/-- A nonzero scalar multiple of {lean}`T` has the same $`H^s` singular support as {lean}`T`. -/
@[simp]
theorem vectorSobolevSingularSupport_smul (s : ℝ) {c : ℂ} (hc : c ≠ 0) (T : 𝓓'(Ω, F)) :
    (c • T).vectorSobolevSingularSupport s = T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, vectorSobolevWaveFrontSet_smul s hc]

/-- The negative of {lean}`T` has the same $`H^s` singular support as {lean}`T`. -/
@[simp]
theorem vectorSobolevSingularSupport_neg (s : ℝ) (T : 𝓓'(Ω, F)) :
    (-T).vectorSobolevSingularSupport s = T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, vectorSobolevWaveFrontSet_neg]

/-- The zero distribution has empty $`H^s` singular support. -/
@[simp]
theorem vectorSobolevSingularSupport_zero (s : ℝ) :
    (0 : 𝓓'(Ω, F)).vectorSobolevSingularSupport s = ∅ := by
  simp [← fst_image_vectorSobolevWaveFrontSet]

/-- The $`H^s` singular support of a sum lies in the union of the $`H^s` singular supports. -/
theorem vectorSobolevSingularSupport_add_subset (s : ℝ) (S T : 𝓓'(Ω, F)) :
    (S + T).vectorSobolevSingularSupport s ⊆
      S.vectorSobolevSingularSupport s ∪ T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, ← image_union]
  exact image_mono (vectorSobolevWaveFrontSet_add_subset s S T)

/-- The $`H^s` singular support of a finite sum lies in the union of the $`H^s` singular
supports. -/
theorem vectorSobolevSingularSupport_sum_subset (s : ℝ) {ι : Type*} (t : Finset ι)
    (T : ι → 𝓓'(Ω, F)) :
    (∑ i ∈ t, T i).vectorSobolevSingularSupport s ⊆
      ⋃ i ∈ t, (T i).vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, ← image_iUnion₂]
  exact image_mono (vectorSobolevWaveFrontSet_sum_subset s t T)

/-- The $`H^s` singular support of a difference lies in the union of the $`H^s` singular
supports. -/
theorem vectorSobolevSingularSupport_sub_subset (s : ℝ) (S T : 𝓓'(Ω, F)) :
    (S - T).vectorSobolevSingularSupport s ⊆
      S.vectorSobolevSingularSupport s ∪ T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, ← image_union]
  exact image_mono (vectorSobolevWaveFrontSet_sub_subset s S T)

/-- The $`H^s` singular support of a smooth multiple $`g T` lies in that of {lean}`T`, over the
support of {lean}`g`. -/
theorem vectorSobolevSingularSupport_smulLeftCLM_subset (s : ℝ) (T : 𝓓'(Ω, F)) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM Ω F ⊤ g T).vectorSobolevSingularSupport s ⊆
      T.vectorSobolevSingularSupport s ∩ tsupport g := by
  rw [← fst_image_vectorSobolevWaveFrontSet, ← fst_image_vectorSobolevWaveFrontSet,
    ← image_inter_preimage, ← prod_univ]
  exact image_mono (vectorSobolevWaveFrontSet_smulLeftCLM_subset s T hg)

/-- At a point where $`g \ne 0`, the smooth multiple $`g T` has the same $`H^s` singular support as
{lean}`T`. -/
theorem mem_vectorSobolevSingularSupport_smulLeftCLM_iff {s : ℝ} {T : 𝓓'(Ω, F)} {g : E → ℝ}
    {x : E} (hg : ContDiff ℝ ∞ g) (hx : g x ≠ 0) :
    x ∈ (smulLeftCLM Ω F ⊤ g T).vectorSobolevSingularSupport s ↔
      x ∈ T.vectorSobolevSingularSupport s := by
  simp only [mem_vectorSobolevSingularSupport_iff, mapCLM_smulLeftCLM,
    mem_sobolevSingularSupport_smulLeftCLM_iff hg hx]

/-- Multiplying by a smooth function that vanishes nowhere on {lean}`Ω` does not change the $`H^s`
singular support. -/
theorem vectorSobolevSingularSupport_smulLeftCLM_of_ne_zero (s : ℝ) (T : 𝓓'(Ω, F)) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x ∈ Ω, g x ≠ 0) :
    (smulLeftCLM Ω F ⊤ g T).vectorSobolevSingularSupport s = T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet,
    vectorSobolevWaveFrontSet_smulLeftCLM_of_ne_zero s T hg hg0]

/-- *Smooth changes of frame.* For smooth real functions $`g_i` and complex-linear maps $`A_i` from
$`F` to $`F'`, the distribution $`\sum_i A_i(g_i T)` has $`H^s` singular support contained in that
of {lean}`T`. -/
theorem vectorSobolevSingularSupport_sum_mapCLM_smulLeftCLM_subset (s : ℝ) {ι : Type*}
    (t : Finset ι) (A : ι → F →L[ℂ] F') {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (T : 𝓓'(Ω, F)) :
    vectorSobolevSingularSupport s
      (∑ i ∈ t, mapCLM ((A i).restrictScalars ℝ) (smulLeftCLM Ω F ⊤ (g i) T)) ⊆
      T.vectorSobolevSingularSupport s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet]
  exact image_mono (vectorSobolevWaveFrontSet_sum_mapCLM_smulLeftCLM_subset s t A hg T)

/-- *Restriction* to an open subset $`\Omega' \le \Omega` cuts the $`H^s` singular support down to
the points of {lean}`Ω'`. -/
theorem vectorSobolevSingularSupport_restrictCLM {Ω' : Opens E} (h : Ω' ≤ Ω) (s : ℝ)
    (T : 𝓓'(Ω, F)) :
    (restrictCLM T : 𝓓'(Ω', F)).vectorSobolevSingularSupport s =
      T.vectorSobolevSingularSupport s ∩ Ω' := by
  rw [← fst_image_vectorSobolevWaveFrontSet, ← fst_image_vectorSobolevWaveFrontSet,
    vectorSobolevWaveFrontSet_restrictCLM h, prod_univ, image_inter_preimage]

/-! ### Frames -/

section Frame

variable [FiniteDimensional ℂ F] {ι : Type*}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If every frame component of {lean}`T` has square-integrable weighted localized Fourier transform
for the cutoff {lean}`φ`, then so does every component. -/
private theorem memLp_weight_smul_localFourier_mapCLM_of_basis [Finite ι]
    (b : Module.Basis ι ℂ F) {s : ℝ} {T : 𝓓'(Ω, F)} {φ : 𝓓(Ω, ℂ)} {μ : Measure E}
    (h : ∀ i, MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) •
      (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).localFourier φ η) 2 μ)
    (ℓ : F →L[ℂ] ℂ) :
    MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) •
      (mapCLM (ℓ.restrictScalars ℝ) T).localFourier φ η) 2 μ := by
  have := Fintype.ofFinite ι
  convert memLp_finsetSum Finset.univ fun i _ ↦ (h i).const_smul (ℓ (b i)) using 1
  funext η
  simp only [mapCLM_eq_sum_basis b ℓ T, localFourier_sum, localFourier_smul, Finset.smul_sum,
    Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- *Independence of the frame.* For every basis {lean}`b` of {lean}`F`, the $`H^s` wave front set
of {lean}`T` is the union of the $`H^s` wave front sets of the frame components $`b_i^* \circ T`. -/
theorem vectorSobolevWaveFrontSet_eq_iUnion_basis (s : ℝ) (b : Module.Basis ι ℂ F)
    (T : 𝓓'(Ω, F)) :
    T.vectorSobolevWaveFrontSet s =
      ⋃ i, (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).sobolevWaveFrontSet
        s := by
  have := FiniteDimensional.fintypeBasisIndex b
  refine (iUnion_subset fun ℓ ↦ ?_).antisymm
    (iUnion_subset fun i ↦ sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s _ T)
  rw [mapCLM_eq_sum_basis b]
  exact (sobolevWaveFrontSet_sum_subset s _ _).trans <| iUnion₂_subset fun i _ ↦
    (sobolevWaveFrontSet_smul_subset s _ _).trans (subset_iUnion_of_subset i subset_rfl)

/-- *Independence of the frame.* For every basis {lean}`b` of {lean}`F`, the $`H^s` singular support
of {lean}`T` is the union of the $`H^s` singular supports of the frame components $`b_i^* \circ T`.
-/
theorem vectorSobolevSingularSupport_eq_iUnion_basis (s : ℝ) (b : Module.Basis ι ℂ F)
    (T : 𝓓'(Ω, F)) :
    T.vectorSobolevSingularSupport s =
      ⋃ i, (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).sobolevSingularSupport
        s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, vectorSobolevWaveFrontSet_eq_iUnion_basis s b,
    image_iUnion, fst_image_sobolevWaveFrontSet]

/-- *Independence of the frame.* For every basis {lean}`b` of {lean}`F`, a point of {lean}`Ω` lies
outside the $`H^s` singular support of {lean}`T` exactly when every frame component $`b_i^* \circ T`
is $`H^s` near it. -/
theorem notMem_vectorSobolevSingularSupport_iff_forall_basis {s : ℝ} (b : Module.Basis ι ℂ F)
    {T : 𝓓'(Ω, F)} {x : E} (hx : x ∈ Ω) :
    x ∉ T.vectorSobolevSingularSupport s ↔
      ∀ i, (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallySobolevAt
        s x := by
  simp [vectorSobolevSingularSupport_eq_iUnion_basis s b, hx]

/-- *A common cutoff and cone.* A point $`(x, \xi)` with $`x \in \Omega` and $`\xi \ne 0` lies
outside the $`H^s` wave front set of {lean}`T` exactly when one test function $`\varphi` with
$`\varphi x \ne 0` and one open cone $`\Gamma` containing {lean}`ξ` witness that every component is
microlocally $`H^s`: the weighted localized Fourier transforms
$`\eta \mapsto \langle\eta\rangle^s (\mathcal{l} \circ T) (\varphi e_{\eta})` are all square
integrable on $`\Gamma`. -/
theorem notMem_vectorSobolevWaveFrontSet_iff {s : ℝ} {T : 𝓓'(Ω, F)} {x ξ : E} (hx : x ∈ Ω)
    (hξ : ξ ≠ 0) :
    (x, ξ) ∉ T.vectorSobolevWaveFrontSet s ↔
      ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧ ∀ ℓ : F →L[ℂ] ℂ,
          MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) •
            (mapCLM (ℓ.restrictScalars ℝ) T).localFourier φ η) 2 (volume.restrict Γ) := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, Γ, hΓ, hξΓ, hcone, hL⟩ ↦ ?_⟩
  · set b := Module.finBasis ℂ F
    -- Each frame component is microlocally `H^s` at `(x, ξ)`, with a neighbourhood and a cone
    -- serving every cutoff supported in it.
    have hb (i : Fin (finrank ℂ F)) :
        (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).IsMicrolocallySobolevAt
          s x ξ := by
      by_contra hi
      exact h (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s _ T
        (mem_sobolevWaveFrontSet_iff.2 ⟨hx, hξ, hi⟩))
    choose U hU Γ hΓ hξΓ hcone hL using fun i ↦ (hb i).exists_nhds_cone
    obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
      (Filter.iInter_mem.2 hU) hx (1 : ℂ)
    refine ⟨φ, by simp [hφx], ⋂ i, Γ i, isOpen_iInter_of_finite hΓ, mem_iInter.2 hξΓ,
      fun t ht η hη ↦ mem_iInter.2 fun i ↦ hcone i t ht η (mem_iInter.1 hη i),
      memLp_weight_smul_localFourier_mapCLM_of_basis b fun i ↦ ?_⟩
    exact (hL i φ (hφ.trans (iInter_subset U i))).mono_measure
      (Measure.restrict_mono_set volume (iInter_subset Γ i))
  · rw [mem_vectorSobolevWaveFrontSet_iff, not_exists]
    exact fun ℓ hℓ ↦ (mem_sobolevWaveFrontSet_iff.1 hℓ).2.2
      (isMicrolocallySobolevAt_iff.2 ⟨φ, hφ, Γ, hΓ, hξΓ, hcone, hL ℓ⟩)

/-- *A conic neighbourhood without $`H^s` singularities.* If $`(x, \xi)`, with $`x \in \Omega` and
$`\xi \ne 0`, lies outside the $`H^s` wave front set of {lean}`T`, then so does every point of
$`U \times \Gamma`, for an open neighbourhood $`U \subseteq \Omega` of {lean}`x` and an open cone
$`\Gamma` containing {lean}`ξ`. -/
theorem exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet {s : ℝ} {T : 𝓓'(Ω, F)}
    {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ≠ 0) (h : (x, ξ) ∉ T.vectorSobolevWaveFrontSet s) :
    ∃ U Γ : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ IsOpen Γ ∧ ξ ∈ Γ ∧
      (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        ∀ y ∈ U, ∀ η ∈ Γ, (y, η) ∉ T.vectorSobolevWaveFrontSet s := by
  obtain ⟨φ, hφ, Γ, hΓ, hξΓ, hcone, hL⟩ := (notMem_vectorSobolevWaveFrontSet_iff hx hξ).1 h
  refine ⟨Ω ∩ {y | φ y ≠ 0}, Γ, Ω.isOpen.inter (isOpen_ne_fun φ.continuous continuous_const),
    ⟨hx, hφ⟩, inter_subset_left, hΓ, hξΓ, hcone, fun y hy η hη hp ↦ ?_⟩
  exact (notMem_vectorSobolevWaveFrontSet_iff hy.1 (vectorSobolevWaveFrontSet_subset s T hp).2).2
    ⟨φ, hy.2, Γ, hΓ, hη, hcone, hL⟩ hp

/-- *A conic neighbourhood of a line without $`H^s` singularities.* If $`(x, \xi)` and $`(x, -\xi)`,
with $`x \in \Omega` and $`\xi \ne 0`, lie outside the $`H^s` wave front set of {lean}`T`, then so
does every point of $`U \times \Gamma`, for an open neighbourhood $`U \subseteq \Omega` of {lean}`x`
and an open cone $`\Gamma` containing every nonzero multiple of {lean}`ξ`. -/
theorem exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet_span {s : ℝ} {T : 𝓓'(Ω, F)}
    {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ≠ 0) (hp : (x, ξ) ∉ T.vectorSobolevWaveFrontSet s)
    (hm : (x, -ξ) ∉ T.vectorSobolevWaveFrontSet s) :
    ∃ U Γ : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ IsOpen Γ ∧
      (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      (∀ η ∈ ((ℝ ∙ ξ : Submodule ℝ E) : Set E), η ≠ 0 → η ∈ Γ) ∧
        ∀ y ∈ U, ∀ η ∈ Γ, (y, η) ∉ T.vectorSobolevWaveFrontSet s := by
  obtain ⟨Up, Γp, hUp, hxUp, hUpΩ, hΓp, hξΓp, hΓpc, hUΓp⟩ :=
    exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet hx hξ hp
  obtain ⟨Um, Γm, hUm, hxUm, -, hΓm, hξΓm, hΓmc, hUΓm⟩ :=
    exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet hx (neg_ne_zero.2 hξ) hm
  refine ⟨Up ∩ Um, Γp ∪ Γm, hUp.inter hUm, ⟨hxUp, hxUm⟩, inter_subset_left.trans hUpΩ,
    hΓp.union hΓm, fun t ht η hη ↦ hη.imp (hΓpc t ht η) (hΓmc t ht η), fun η hη hη0 ↦ ?_,
    fun y hy η hη ↦ hη.elim (hUΓp y hy.1 η) (hUΓm y hy.2 η)⟩
  -- A positive multiple of `ξ` lies in `Γp`, a negative one in `Γm`.
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hη
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact Or.inr (by simpa using hΓmc (-t) (neg_pos.2 ht) _ hξΓm)
  · simp at hη0
  · exact Or.inl (hΓpc t ht _ hξΓp)

/-- The $`H^s` wave front set is closed in $`\Omega \times (E \setminus \{0\})`. -/
theorem isOpen_diff_vectorSobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, F)) :
    IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ T.vectorSobolevWaveFrontSet s) := by
  refine isOpen_iff_mem_nhds.2 fun ⟨x, ξ⟩ ⟨⟨hx, hξ⟩, hp⟩ ↦ ?_
  -- A common cutoff `φ` and cone `Γ` at `(x, ξ)` serve at every point of `{φ ≠ 0} × Γ`.
  obtain ⟨φ, hφ, Γ, hΓ, hξΓ, hcone, hL⟩ := (notMem_vectorSobolevWaveFrontSet_iff hx hξ).1 hp
  have hU : IsOpen {y : E | φ y ≠ 0} := isOpen_ne_fun φ.continuous continuous_const
  filter_upwards [((Ω.isOpen.inter hU).prod (hΓ.inter isOpen_compl_singleton)).mem_nhds
    ⟨⟨hx, hφ⟩, hξΓ, hξ⟩] with q hq
  exact ⟨⟨hq.1.1, hq.2.2⟩, (notMem_vectorSobolevWaveFrontSet_iff hq.1.1 hq.2.2).2
    ⟨φ, hq.1.2, Γ, hΓ, hq.2.1, hcone, hL⟩⟩

/-- *A common cutoff.* A point $`x \in \Omega` lies outside the $`H^s` singular support of {lean}`T`
exactly when one test function $`\varphi` with $`\varphi x \ne 0` witnesses that every component is
$`H^s` near {lean}`x`: the weighted localized Fourier transforms
$`\eta \mapsto \langle\eta\rangle^s (\mathcal{l} \circ T) (\varphi e_{\eta})` are all square
integrable, so that $`\varphi T \in H^s` componentwise. -/
theorem notMem_vectorSobolevSingularSupport_iff {s : ℝ} {T : 𝓓'(Ω, F)} {x : E} (hx : x ∈ Ω) :
    x ∉ T.vectorSobolevSingularSupport s ↔
      ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∀ ℓ : F →L[ℂ] ℂ,
        MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) •
          (mapCLM (ℓ.restrictScalars ℝ) T).localFourier φ η) 2 volume := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, hL⟩ ↦ ?_⟩
  · set b := Module.finBasis ℂ F
    -- Each frame component is `H^s` near `x`, with a neighbourhood serving every cutoff
    -- supported in it.
    have hb (i : Fin (finrank ℂ F)) :
        (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallySobolevAt s x :=
      (notMem_vectorSobolevSingularSupport_iff_forall_isLocallySobolevAt hx).1 h _
    choose U hU hL using fun i ↦ (hb i).exists_nhds
    obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
      (Filter.iInter_mem.2 hU) hx (1 : ℂ)
    exact ⟨φ, by simp [hφx], memLp_weight_smul_localFourier_mapCLM_of_basis b fun i ↦
      hL i φ (hφ.trans (iInter_subset U i))⟩
  · exact (notMem_vectorSobolevSingularSupport_iff_forall_isLocallySobolevAt hx).2
      fun ℓ ↦ isLocallySobolevAt_iff.2 ⟨φ, hφ, hL ℓ⟩

/-- The $`H^s` singular support is closed in {lean}`Ω`. -/
theorem isOpen_diff_vectorSobolevSingularSupport (s : ℝ) (T : 𝓓'(Ω, F)) :
    IsOpen ((Ω : Set E) \ T.vectorSobolevSingularSupport s) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hT⟩ ↦ ?_
  -- A common cutoff `φ` at `x` serves at every point of `{φ ≠ 0}`.
  obtain ⟨φ, hφ, hL⟩ := (notMem_vectorSobolevSingularSupport_iff hx).1 hT
  filter_upwards [(Ω.isOpen.inter (isOpen_ne_fun φ.continuous continuous_const)).mem_nhds
    ⟨hx, hφ⟩] with y hy
  exact ⟨hy.1, (notMem_vectorSobolevSingularSupport_iff hy.1).2 ⟨φ, hy.2, hL⟩⟩

/-- *Distributions have finite Sobolev order locally.* For every compact set $`K \subseteq \Omega`
there is an order $`s` such that every component of {lean}`T` is $`H^s` near every point of
{lean}`K`. -/
theorem exists_disjoint_vectorSobolevSingularSupport (T : 𝓓'(Ω, F)) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ s : ℝ, Disjoint K (T.vectorSobolevSingularSupport s) := by
  set b := Module.finBasis ℂ F
  choose r hr using fun i : Fin (finrank ℂ F) ↦ exists_forall_isLocallySobolevAt
    (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T) hK hKΩ
  -- The order `-∑ᵢ |rᵢ|` lies below the order of every frame component.
  refine ⟨-∑ i, |r i|, disjoint_left.2 fun x hx hxs ↦ ?_⟩
  rw [vectorSobolevSingularSupport_eq_iUnion_basis _ b, mem_iUnion] at hxs
  obtain ⟨i, hi⟩ := hxs
  refine (mem_sobolevSingularSupport_iff.1 hi).2 ((hr i x hx).mono ?_)
  calc -∑ j, |r j| ≤ -|r i| :=
        neg_le_neg (Finset.single_le_sum (fun j _ ↦ abs_nonneg (r j)) (Finset.mem_univ i))
    _ ≤ r i := neg_abs_le (r i)

/-- *From $`H^s` order shifts to the wave front set.* If on an open set {lean}`O`, for every $`s`,
the $`H^{s+m}` wave front set of {lean}`T` lies in the $`H^s` wave front set of {lean}`Y`, then on
{lean}`O` the wave front set of {lean}`T` lies in that of {lean}`Y`. Away from $`\xi = 0`, the wave
front set of a component of {lean}`T` is the closure of the union of its $`H^s` wave front sets
({name}`Distribution.waveFrontSet_eq_inter_closure_iUnion_sobolevWaveFrontSet`), and the points of
{lean}`O` at which {lean}`Y` is microlocally smooth form an open set. -/
theorem vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet {T : 𝓓'(Ω, F')}
    {Y : 𝓓'(Ω, F)} {O : Set (E × E)} (hO : IsOpen O) (m : ℝ)
    (h : ∀ s, T.vectorSobolevWaveFrontSet (s + m) ∩ O ⊆ Y.vectorSobolevWaveFrontSet s) :
    T.vectorWaveFrontSet ∩ O ⊆ Y.vectorWaveFrontSet := by
  rintro p ⟨hp, hpO⟩
  by_contra hY
  -- Some `H^s` wave front set of a component `ℓ T` meets the open neighbourhood of `p` in `O` on
  -- which `Y` is microlocally smooth.
  obtain ⟨ℓ, hℓ⟩ := mem_vectorWaveFrontSet_iff.1 hp
  rw [waveFrontSet_eq_inter_closure_iUnion_sobolevWaveFrontSet] at hℓ
  obtain ⟨q, ⟨⟨-, hqY⟩, hqO⟩, hq⟩ := mem_closure_iff_nhds.1 hℓ.2 _
    (((isOpen_diff_vectorWaveFrontSet Y).inter hO).mem_nhds ⟨⟨hℓ.1, hY⟩, hpO⟩)
  obtain ⟨s, hs⟩ := mem_iUnion.1 hq
  refine hqY (vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet (s - m) _ (h (s - m) ⟨?_, hqO⟩))
  rw [sub_add_cancel]
  exact sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ T hs

end Frame

/-! ### Point masses -/

/-- *Point masses are $`H^s` below the critical order.* In dimension $`d`, the point mass
$`\delta_{x_0} v : \varphi \mapsto \varphi x_0 \cdot v` has empty $`H^s` wave front set for
$`s < -d / 2`. -/
theorem vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta_eq_empty {s : ℝ}
    (hs : (finrank ℝ E : ℝ) < -2 * s) (x₀ : E) (v : F) :
    (mapCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
      (delta x₀ : 𝓓'(Ω, ℝ))).vectorSobolevWaveFrontSet s = ∅ := by
  refine subset_empty_iff.1 (iUnion_subset fun ℓ ↦ ?_)
  rw [mapCLM_restrictScalars_mapCLM_toSpanSingleton_delta,
    ← sobolevWaveFrontSet_delta_eq_empty hs x₀]
  exact sobolevWaveFrontSet_smul_subset s _ _

/-- *Point masses are $`H^s` below the critical order.* In dimension $`d`, the point mass
$`\delta_{x_0} v : \varphi \mapsto \varphi x_0 \cdot v` has empty $`H^s` singular support for
$`s < -d / 2`. -/
theorem vectorSobolevSingularSupport_mapCLM_toSpanSingleton_delta_eq_empty {s : ℝ}
    (hs : (finrank ℝ E : ℝ) < -2 * s) (x₀ : E) (v : F) :
    (mapCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
      (delta x₀ : 𝓓'(Ω, ℝ))).vectorSobolevSingularSupport s = ∅ :=
  vectorSobolevSingularSupport_eq_empty_iff.2
    (vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta_eq_empty hs x₀ v)

/-- *The $`H^s` wave front set of a point mass.* In dimension $`d`, the point mass
$`\delta_{x_0} v : \varphi \mapsto \varphi x_0 \cdot v` at $`x_0 \in \Omega` with value $`v \ne 0`
has $`H^s` wave front set $`\{x_0\} \times (E \setminus \{0\})` for $`s \ge -d / 2`. -/
theorem vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta {s : ℝ}
    (hs : -2 * s ≤ finrank ℝ E) {x₀ : E} (hx₀ : x₀ ∈ Ω) {v : F} (hv : v ≠ 0) :
    (mapCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
      (delta x₀ : 𝓓'(Ω, ℝ))).vectorSobolevWaveFrontSet s = {x₀} ×ˢ {0}ᶜ := by
  -- Each component is the complex point mass at `x₀` times `ℓ v`, and some `ℓ v` is nonzero.
  refine (iUnion_subset fun ℓ ↦ ?_).antisymm ?_
  · rw [mapCLM_restrictScalars_mapCLM_toSpanSingleton_delta, ← sobolevWaveFrontSet_delta hs hx₀]
    exact sobolevWaveFrontSet_smul_subset s _ _
  · obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.2 hv)
    have hℓv : ℓ v ≠ 0 := by simp [hℓ, hv]
    have h := sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s ℓ
      (mapCLM (ContinuousLinearMap.toSpanSingleton ℝ v) (delta x₀ : 𝓓'(Ω, ℝ)))
    rwa [mapCLM_restrictScalars_mapCLM_toSpanSingleton_delta, sobolevWaveFrontSet_smul s hℓv,
      sobolevWaveFrontSet_delta hs hx₀] at h

/-- *The $`H^s` singular support of a point mass.* In dimension $`d > 0`, the point mass
$`\delta_{x_0} v` at $`x_0 \in \Omega` with value $`v \ne 0` has $`H^s` singular support
{lean}`({x₀} : Set E)` for $`s \ge -d / 2`. -/
theorem vectorSobolevSingularSupport_mapCLM_toSpanSingleton_delta [Nontrivial E] {s : ℝ}
    (hs : -2 * s ≤ finrank ℝ E) {x₀ : E} (hx₀ : x₀ ∈ Ω) {v : F} (hv : v ≠ 0) :
    (mapCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
      (delta x₀ : 𝓓'(Ω, ℝ))).vectorSobolevSingularSupport s = {x₀} := by
  rw [← fst_image_vectorSobolevWaveFrontSet,
    vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta hs hx₀ hv]
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  exact fst_image_prod _ ⟨ξ, hξ⟩

end Distribution
