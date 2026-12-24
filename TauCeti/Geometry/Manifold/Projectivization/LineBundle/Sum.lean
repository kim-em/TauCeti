/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of the line bundles $`\mathcal{O}(k)` on projective space

For a finite family of integers $`k : \kappa \to \mathbb{Z}`, the vector bundle
$`\bigoplus_l \mathcal{O}(k l)` on projective space
$`\mathbb{P}_{\mathbb{k}}(\operatorname{Fin}(n + 1) \to \mathbb{k})` is glued, like each
$`\mathcal{O}(k)` ({name}`Projectivization.twistCore`), from the trivial bundles with fibre
$`\kappa \to \mathbb{k}` over the standard affine opens $`U_i`, now along the diagonal transition
functions $`c \mapsto (l \mapsto (v(i) / v(j))^{k(l)} \cdot c(l))` on $`U_i \cap U_j`. It is the
Mathlib vector-bundle core {forward}`Projectivization.twistSumCore` applied to $`k`, with model
fibre $`\kappa \to \mathbb{k}`; the coordinate $`c(l)` of a vector in the frame of the chart $`i` is
its component in the summand $`\mathcal{O}(k l)`. The transitions are analytic, so it is an analytic
vector bundle ({forward}`Projectivization.isContMDiff_twistSumCore`).

The summands are visible on total spaces: the projection onto the summand $`l` and the inclusion of
the summand $`l` are analytic maps between the total spaces of $`\bigoplus_l \mathcal{O}(k l)` and
of $`\mathcal{O}(k l)` ({forward}`Projectivization.contMDiff_twistSumCore_apply`,
{forward}`Projectivization.contMDiff_twistSumCore_single`), since in every frame they are the
coordinate projection and the coordinate inclusion. Likewise, for $`e : \kappa' \to \kappa` keeping
the components indexed by $`e` is an analytic map from $`\bigoplus_l \mathcal{O}(k l)` to
$`\bigoplus_{l'} \mathcal{O}(k(e(l')))` ({forward}`Projectivization.contMDiff_twistSumCore_comp`),
and a split bundle with a single summand is that summand
({forward}`Projectivization.twistSumCoreUniqueDiffeomorph`).

Split bundles of this form are the normal forms of holomorphic bundles on the projective line, and
the restriction of the tangent bundle of $`\mathbb{P}^n` to the coordinate line is
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^{n-1}`
({name (scope := "TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tangent")}`Projectivization.coordLineTangentDiffeomorph`,
in {module -checked}`TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tangent`).

## Main declarations

* {forward}`Projectivization.twistSumCore` applied to $`k`: the vector-bundle core of
  $`\bigoplus_l \mathcal{O}(k l)`.
* {forward}`Projectivization.isContMDiff_twistSumCore`: it is an analytic vector bundle.
* {forward}`Projectivization.contMDiff_twistSumCore_apply`: the projection onto a summand is
  analytic.
* {forward}`Projectivization.contMDiff_twistSumCore_single`: the inclusion of a summand is analytic.
* {forward}`Projectivization.contMDiff_twistSumCore_comp`: keeping a family of summands is analytic.
* {forward}`Projectivization.twistSumCoreUniqueDiffeomorph`: $`\bigoplus_l \mathcal{O}(k)` over a
  one-element type is $`\mathcal{O}(k)`.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, §5
  (vector bundles given by transition functions).
* C. Okonek, M. Schneider and H. Spindler, _Vector Bundles on Complex Projective Spaces_,
  Birkhäuser, 1980, Chapter I, §2 (split bundles).
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} {κ : Type*} [Fintype κ]

/-- The vector bundle $`\bigoplus_l \mathcal{O}(k l)` on projective space
{lean}`ℙ 𝕜 (Fin (n + 1) → 𝕜)`, as a Mathlib vector-bundle core with model fibre
$`\kappa \to \mathbb{k}`. The chart $`i` is trivial over the standard affine open $`U_i`, the
coordinate change from the chart $`i` to the chart $`j` multiplies the coordinate $`l` by
$`\operatorname{twistTransition}(k(l), i, j)`, the transition of $`\mathcal{O}(k l)`, and the
preferred chart at $`x` is the one used by {name}`chartAt`, as for
{name}`Projectivization.twistCore`. -/
def twistSumCore (k : κ → ℤ) :
    VectorBundleCore 𝕜 (ℙ 𝕜 (Fin (n + 1) → 𝕜)) (κ → 𝕜) (Fin (n + 1)) where
  baseSet i := affineOpen i
  isOpen_baseSet i := isOpen_affineOpen i
  indexAt x := (exists_mem_affineOpen x).choose
  mem_baseSet_at x := (exists_mem_affineOpen x).choose_spec
  coordChange i j x := ContinuousLinearMap.mul 𝕜 (κ → 𝕜) fun l ↦ twistTransition (k l) i j x
  coordChange_self i x hx v := by
    ext l
    simp [twistTransition_self _ hx]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.mul 𝕜 (κ → 𝕜)).continuous.comp_continuousOn <|
      continuousOn_pi.2 fun l ↦ (contMDiffOn_twistTransition (k l) i j 0).continuousOn
  coordChange_comp i j l x hx v := by
    ext l'
    simp only [ContinuousLinearMap.mul_apply', Pi.mul_apply, ← mul_assoc]
    rw [twistTransition_mul_twistTransition _ i l hx.1.2]

variable (k : κ → ℤ)

/-- The chart {lean}`i` of $`\bigoplus_l \mathcal{O}(k l)` is defined over the standard affine open
$`U_i`. It is not a simp lemma, since {name}`VectorBundleCore.baseSet_at` already rewrites its left
side into the left side of {forward}`twistSumCore_localTriv_baseSet`. -/
theorem twistSumCore_baseSet (i : Fin (n + 1)) :
    (twistSumCore (𝕜 := 𝕜) k).baseSet i = affineOpen i :=
  (rfl)

/-- The chart {lean}`i` of $`\bigoplus_l \mathcal{O}(k l)` is trivial over the standard affine open
$`U_i`. -/
@[simp]
theorem twistSumCore_localTriv_baseSet (i : Fin (n + 1)) :
    ((twistSumCore (𝕜 := 𝕜) k).localTriv i).baseSet = affineOpen i :=
  (rfl)

/-- A point lies in the affine open of its preferred chart. -/
theorem mem_affineOpen_twistSumCore_indexAt (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    x ∈ affineOpen ((twistSumCore (𝕜 := 𝕜) k).indexAt x) := by
  rw [← twistSumCore_baseSet k]
  exact (twistSumCore k).mem_baseSet_at x

/-- The preferred chart of $`\bigoplus_l \mathcal{O}(k l)` at {lean}`x` is the affine open chosen by
{name}`exists_mem_affineOpen`, as for each $`\mathcal{O}(k')`
({name}`Projectivization.twistCore_indexAt`). -/
theorem twistSumCore_indexAt (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistSumCore (𝕜 := 𝕜) k).indexAt x = (exists_mem_affineOpen x).choose :=
  (rfl)

/-- The coordinate change of $`\bigoplus_l \mathcal{O}(k l)` from the chart {lean}`i` to the chart
{lean}`j` multiplies the coordinate {lean}`l` by the transition of $`\mathcal{O}(k l)`. -/
@[simp]
theorem twistSumCore_coordChange_apply (i j : Fin (n + 1)) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (v : κ → 𝕜) (l : κ) :
    (twistSumCore k).coordChange i j x v l = twistTransition (k l) i j x * v l :=
  (rfl)

/-- The preferred chart for a split bundle is independent of the summand degrees. -/
theorem twistSumCore_trivializationAt_baseSet (x₀ : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀).baseSet =
      affineOpen ((twistSumCore k).indexAt x₀) := (rfl)

/-- In the trivialization of $`\bigoplus_l \mathcal{O}(k l)` at {lean}`x₀`, a vector at {lean}`x` is
read by the coordinate change from the preferred chart at {lean}`x` to the preferred chart at
{lean}`x₀`. -/
theorem twistSumCore_trivializationAt_snd (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : κ → 𝕜) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 =
      (twistSumCore k).coordChange ((twistSumCore k).indexAt x) ((twistSumCore k).indexAt x₀) x v :=
  (rfl)

/-- In the trivialization of $`\bigoplus_l \mathcal{O}(k l)` at {lean}`x₀`, the coordinate {lean}`l`
of a vector at {lean}`x` is its coordinate {lean}`l` in the frame of the preferred chart at
{lean}`x`, multiplied by the transition of $`\mathcal{O}(k l)` to the preferred chart at {lean}`x₀`.
-/
theorem twistSumCore_trivializationAt_apply_snd (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : κ → 𝕜)
    (l : κ) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 l =
      twistTransition (k l) ((twistSumCore k).indexAt x) ((twistSumCore k).indexAt x₀) x * v l :=
  (rfl)

/-- In the trivializations at {lean}`x₀`, the coordinate {lean}`l` of a vector {lean}`v` of
$`\bigoplus_l \mathcal{O}(k l)` at {lean}`x` is the coordinate of its component {lean}`v l` in
$`\mathcal{O}(k l)`: both read the frame of the preferred chart at {lean}`x` in that of the
preferred chart at {lean}`x₀`. -/
theorem twistSumCore_trivializationAt_apply_snd_eq_twistCore (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (v : κ → 𝕜) (l : κ) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 l =
      (trivializationAt 𝕜 (twistCore (k l)).Fiber x₀ ⟨x, v l⟩).2 := by
  rw [twistSumCore_trivializationAt_apply_snd, twistCore_trivializationAt_apply_snd,
    twistSumCore_indexAt, twistSumCore_indexAt, twistCore_indexAt, twistCore_indexAt]

/-- *The frames of $`\bigoplus_l \mathcal{O}(0)` agree.* All transitions of the sum of copies of
$`\mathcal{O}(0)` are $`1`, so its trivialization at any point reads a vector at any point as
itself. -/
@[simp]
theorem twistSumCore_zero_trivializationAt_snd (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : κ → 𝕜) :
    (trivializationAt (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) (0 : κ → ℤ)).Fiber x₀ ⟨x, v⟩).2 =
      v := by
  ext l
  simp [twistSumCore_trivializationAt_apply_snd, twistTransition_def]

/-- *$`\bigoplus_l \mathcal{O}(k l)` is an analytic vector bundle.* Its transition functions are
analytic, so for $`\mathbb{k} = \mathbb{C}` it is a holomorphic vector bundle on
$`\mathbb{C}\mathbb{P}^n`. -/
instance isContMDiff_twistSumCore :
    (twistSumCore (𝕜 := 𝕜) (n := n) k).IsContMDiff 𝓘(𝕜, Fin n → 𝕜) ω where
  contMDiffOn_coordChange i j :=
    (ContinuousLinearMap.mul 𝕜 (κ → 𝕜)).contMDiff.comp_contMDiffOn <|
      contMDiffOn_pi_module_iff.2 fun l ↦ contMDiffOn_twistTransition (k l) i j ω

/-- The fibres of $`\bigoplus_l \mathcal{O}(k l)` are the model fibre $`\kappa \to \mathbb{k}`,
which is finite-dimensional. -/
instance (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : FiniteDimensional 𝕜 ((twistSumCore k).Fiber x) :=
  inferInstanceAs (FiniteDimensional 𝕜 (κ → 𝕜))

/-- The fibres of $`\bigoplus_l \mathcal{O}(k l)` are the model fibre $`\kappa \to \mathbb{k}`,
which is Hausdorff. -/
instance (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : T2Space ((twistSumCore k).Fiber x) :=
  inferInstanceAs (T2Space (κ → 𝕜))

/-! ### The summands -/

/-- *The projection onto a summand is analytic.* The map of total spaces from
$`\bigoplus_l \mathcal{O}(k l)` to $`\mathcal{O}(k l)` taking a vector to its component {lean}`l` is
analytic, and so $`C^r` for every {lean}`r`. -/
theorem contMDiff_twistSumCore_apply (l : κ) {r : ℕ∞ω} :
    ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)) r
      (fun p : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) k).Fiber ↦
        TotalSpace.mk' 𝕜 (E := (twistCore (k l)).Fiber) p.proj (p.snd l)) := by
  refine ContMDiff.of_le (fun p ↦ ?_) le_top
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(𝕜, Fin n → 𝕜))
    (IM := 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜))
    (f := fun q : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) k).Fiber ↦ q)
    (x₀ := p)).1 contMDiffAt_id
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hid.1, ?_⟩
  -- In the frames of the preferred chart at `p.proj`, the projection is the coordinate `l`.
  refine (((contDiff_apply 𝕜 (fun _ : κ ↦ 𝕜) l).contMDiff.contMDiffAt).comp p
    hid.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨x, v⟩ ↦ ?_)
  exact (twistSumCore_trivializationAt_apply_snd_eq_twistCore k p.proj x v l).symm

/-- *The inclusion of a summand is analytic.* The map of total spaces from $`\mathcal{O}(k l)` to
$`\bigoplus_l \mathcal{O}(k l)` placing a vector in the summand {lean}`l` is analytic, and so $`C^r`
for every {lean}`r`. -/
theorem contMDiff_twistSumCore_single [DecidableEq κ] (l : κ) {r : ℕ∞ω} :
    ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) r
      (fun p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (k l)).Fiber ↦
        TotalSpace.mk' (κ → 𝕜) (E := (twistSumCore k).Fiber) p.proj (Pi.single l p.snd)) := by
  refine ContMDiff.of_le (fun p ↦ ?_) le_top
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(𝕜, Fin n → 𝕜))
    (IM := 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜))
    (f := fun q : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (k l)).Fiber ↦ q)
    (x₀ := p)).1 contMDiffAt_id
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hid.1, ?_⟩
  -- In the frames of the preferred chart at `p.proj`, the inclusion is the coordinate inclusion.
  refine (((ContinuousLinearMap.single 𝕜 (fun _ : κ ↦ 𝕜) l).contMDiff.contMDiffAt).comp p
    hid.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
  ext l'
  refine (twistSumCore_trivializationAt_apply_snd_eq_twistCore k p.proj x (Pi.single l c) l').trans
    ?_
  simp only [Function.comp_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
  -- The fibres of `twistCore` are `𝕜` only up to unfolding, so `Pi.single` is evaluated by `erw`.
  split_ifs with h
  · subst h
    erw [Pi.single_eq_same]
  · rw [twistCore_trivializationAt_apply_snd]
    erw [Pi.single_eq_of_ne h, mul_zero]

/-- *Keeping a family of summands is analytic.* For $`e : \kappa' \to \kappa`, the map of total
spaces from $`\bigoplus_l \mathcal{O}(k l)` to $`\bigoplus_{l'} \mathcal{O}(k(e(l')))` taking a
vector $`c` to $`c \circ e`, whose component $`l'` is the component $`e(l')` of $`c`, is analytic,
and so $`C^r` for every {lean}`r`. -/
theorem contMDiff_twistSumCore_comp {κ' : Type*} [Fintype κ'] (e : κ' → κ) {k' : κ' → ℤ}
    (hk : k ∘ e = k') {r : ℕ∞ω} :
    ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ' → 𝕜)) r
      (fun p : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) k).Fiber ↦
        TotalSpace.mk' (κ' → 𝕜) (E := (twistSumCore k').Fiber) p.proj fun l' ↦ p.snd (e l')) := by
  subst hk
  -- In the frames of the preferred chart at any point, both sides multiply `v (e l')` by the
  -- transition of `𝒪(k (e l'))`, so the map is the precomposition with `e`.
  exact TauCeti.contMDiff_bundleMap_of_constant_coordinates (E₁ := (twistSumCore k).Fiber)
    (E₂ := (twistSumCore (k ∘ e)).Fiber) (fun _ c l' ↦ c (e l'))
    (ContinuousLinearMap.pi fun l' ↦ ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : κ ↦ 𝕜) (e l'))
    fun a x _ v ↦ funext fun l' ↦ (twistSumCore_trivializationAt_apply_snd (k ∘ e) a x _ l').trans
      (twistSumCore_trivializationAt_apply_snd k a x v (e l')).symm

section Unique

variable [CompleteSpace 𝕜]

/-- The fibres of $`\bigoplus_l \mathcal{O}(k)` over a one-element type {lean}`κ` are those of
$`\mathcal{O}(k)`: a vector is its only component. -/
private def twistSumCoreUniqueEquiv [Unique κ] (k : ℤ) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistSumCore (𝕜 := 𝕜) (n := n) fun _ : κ ↦ k).Fiber x ≃L[𝕜] (twistCore k).Fiber x :=
  -- The fibres of both cores are their model fibres `κ → 𝕜` and `𝕜`, by definition.
  ContinuousLinearEquiv.funUnique κ 𝕜 𝕜

variable (𝕜 n κ) in
/-- *A split bundle with one summand is that summand.* For a type {lean}`κ` with a single element,
the map taking a vector $`c` of $`\bigoplus_l \mathcal{O}(k)` to its only component
$`c(\operatorname{default})` is a $`C^r` diffeomorphism of total spaces onto $`\mathcal{O}(k)` over
the identity of projective space, for every {lean}`r` and hence analytic at $`r = \omega`. -/
def twistSumCoreUniqueDiffeomorph [Unique κ] (k : ℤ) (r : ℕ∞ω) :
    TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) fun _ : κ ↦ k).Fiber
      ≃ₘ^r⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜), 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber :=
  TauCeti.bundleDiffeomorph (twistSumCoreUniqueEquiv k)
    (contMDiff_twistSumCore_apply (fun _ : κ ↦ k) default)

/-- The diffeomorphism $`\bigoplus_l \mathcal{O}(k) \simeq \mathcal{O}(k)` takes a vector to its
only component. -/
@[simp]
theorem twistSumCoreUniqueDiffeomorph_apply [Unique κ] (k : ℤ) (r : ℕ∞ω)
    (p : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) fun _ : κ ↦ k).Fiber) :
    twistSumCoreUniqueDiffeomorph 𝕜 n κ k r p = ⟨p.proj, p.snd default⟩ :=
  TauCeti.bundleDiffeomorph_apply _ _ p

/-- The inverse diffeomorphism $`\mathcal{O}(k) \simeq \bigoplus_l \mathcal{O}(k)` takes a vector to
the constant family. -/
@[simp]
theorem twistSumCoreUniqueDiffeomorph_symm_apply [Unique κ] (k : ℤ) (r : ℕ∞ω)
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber) :
    (twistSumCoreUniqueDiffeomorph 𝕜 n κ k r).symm p = ⟨p.proj, fun _ ↦ p.snd⟩ :=
  TauCeti.bundleDiffeomorph_symm_apply _ _ p

end Unique

end Projectivization
