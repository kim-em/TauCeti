/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
public import TauCeti.Topology.Sym.Incidence
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Sym.Basic
import TauCeti.Topology.Constructions.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient map onto the symmetric power of a complex curve

Let $`\alpha` be a Hausdorff one-dimensional complex manifold, such as a Riemann surface $`\Sigma`.
Its $`n`-th symmetric power $`\operatorname{Sym} \alpha n` is a complex manifold for the
elementary-symmetric charts ({name}`TauCeti.isManifold_symChartedSpace`), and the product
$`\alpha^n = \operatorname{Fin}(n) \to \alpha` is a complex manifold for the product charts. The
quotient map

{name}`Sym.ofFn` $`\colon \alpha^n \to \operatorname{Sym} \alpha n`,
$`(z_1, \ldots, z_n) \mapsto \{z_1, \ldots, z_n\}`

forgets the order of the points. This file shows that it is holomorphic at every tuple
({forward}`Sym.contMDiff_ofFn`), and a local biholomorphism exactly at the tuples of pairwise
distinct points ({forward}`Sym.isLocalDiffeomorphAt_ofFn_iff`).

* *Everywhere.* At any tuple $`p`, repeated points allowed, the chart of
  $`\operatorname{Sym} \alpha n` at {forward_lean}`Sym.ofFn p` is built from disjoint coordinate
  patches $`V(i)` around the distinct points of $`p`. A tuple $`w` near $`p` has its point $`w(j)`
  in the patch of $`p(j)`, and the coordinates of {forward_lean}`Sym.ofFn w` in the patch $`V(i)`
  are the elementary symmetric functions of the points $`w(j)` with $`p j \in V i`, read in the
  coordinate of $`V(i)`. These are polynomials in the product coordinates of $`w` composed with
  changes of coordinate of $`\alpha`, so {name}`Sym.ofFn` is holomorphic
  ({forward}`Sym.contMDiff_ofFn`). For two points of $`\mathbb{C}` near a collision $`z_1 = z_2 = 0`
  the two coordinates are $`z_1 z_2` and $`-(z_1 + z_2)`, which are polynomial in $`(z_1, z_2)`
  through the collision.
* *Off the diagonal.* At a tuple $`p` of distinct points, read in the product chart at $`p` and in
  any chart of $`\operatorname{Sym} \alpha n`, the quotient map is a complex analytic function of
  the product coordinates with injective, hence bijective, derivative
  ({name}`TauCeti.exists_injective_hasFDerivAt_symChartAt_ofFn`). So {name}`Sym.ofFn` has bijective
  differential there ({forward}`Sym.bijective_mfderiv_ofFn`), and the holomorphic inverse function
  theorem makes it a local biholomorphism ({forward}`Sym.isLocalDiffeomorphAt_ofFn`). The tuples of
  distinct points form an open set, on which {name}`Sym.ofFn` is a local biholomorphism
  ({forward}`Sym.isLocalDiffeomorphOn_ofFn`).
* *On the diagonal.* If $`p(i) = p(j)` for $`i \ne j`, then {name}`Sym.ofFn` is not injective near
  $`p`: since $`\alpha` has no isolated points, moving the $`i`-th point of $`p` slightly to
  $`q \ne p i` gives a tuple $`w` near $`p`, and swapping its $`i`-th and $`j`-th points gives a
  different tuple near $`p` with the same image ({name}`Sym.frequently_ofFn_eq_ofFn_and_ne`). So
  {name}`Sym.ofFn` is not injective on any neighbourhood of $`p`, hence not a local diffeomorphism
  there ({forward}`Sym.injective_of_isLocalDiffeomorphAt_ofFn`). For two points of $`\mathbb{C}`,
  the coordinates $`(z_1 + z_2, z_1 z_2)` do not separate $`(z_1, z_2)` from $`(z_2, z_1)`, and the
  collision $`z_1 = z_2` is where these two tuples come together.
* *One point.* For $`n = 1` every tuple is injective, and the quotient map identifies $`\alpha` with
  its first symmetric power: the singleton map {name}`Sym.oneEquiv` is a biholomorphism
  $`\alpha \simeq \operatorname{Sym} \alpha 1` ({forward}`Sym.oneDiffeomorph`).

The local inverses of {name}`Sym.ofFn` off the diagonal are what carry objects on $`\alpha^n` that
are invariant under permutations of the factors, such as the sum of the pullbacks of an area form of
$`\Sigma` along the projections, down to the part of $`\operatorname{Sym} \alpha n` away from the
diagonal. That part contains the tori $`T_{\alpha} = \alpha_1 \times \cdots \times \alpha_g` of a
Heegaard diagram, whose points are tuples of points on pairwise disjoint curves.

Over $`\mathbb{R}`, the quotient map is smooth with bijective differential at the tuples of distinct
points ({forward}`Sym.contMDiffOn_ofFn_real`, {forward}`Sym.bijective_mfderiv_ofFn_real`), and its
real differential is its complex differential ({forward}`Sym.mfderiv_ofFn_real_apply`); the
symmetric power is a smooth real manifold ({name}`TauCeti.isManifold_symChartedSpace_real`, in
{module}`TauCeti.Geometry.Manifold.SymmetricPower.Manifold`). Its restriction
{name}`TauCeti.ofFnNodup` from the open set {name}`TauCeti.injectiveTupleOpens` of tuples of
distinct points to the open set {name}`TauCeti.nodupSymOpens` of unordered tuples without repeated
points (both defined with the topology, in {module}`TauCeti.Topology.Constructions.Pi` and
{module}`TauCeti.Topology.Sym.Incidence`) is a smooth local diffeomorphism of the underlying real
manifolds ({forward}`TauCeti.isLocalDiffeomorph_ofFnNodup`) whose real differential is complex
linear ({forward}`TauCeti.mfderiv_ofFnNodup_smul`).

## Main results

* {forward}`Sym.contMDiff_ofFn`: the quotient map is holomorphic, of every regularity $`C^k`
  including $`C^{\omega}`, on the diagonal as well as off it.
* {forward}`Sym.bijective_mfderiv_ofFn`: its differential at a tuple of distinct points is
  bijective.
* {forward}`Sym.isLocalDiffeomorphAt_ofFn`, {forward}`Sym.isLocalDiffeomorphOn_ofFn`: it is a local
  biholomorphism at the tuples of distinct points.
* {forward}`Sym.injective_of_isLocalDiffeomorphAt_ofFn`,
  {forward}`Sym.isLocalDiffeomorphAt_ofFn_iff`: it is a local biholomorphism at a tuple exactly when
  the points of the tuple are distinct.
* {forward}`Sym.contMDiffOn_ofFn_real`, {forward}`Sym.bijective_mfderiv_ofFn_real`: the same
  smoothness and bijectivity over $`\mathbb{R}`.
* {forward}`Sym.mfderiv_ofFn_real_apply`: the real differential of the quotient map is its complex
  differential.
* {forward}`TauCeti.isLocalDiffeomorph_ofFnNodup`: the quotient map {name}`TauCeti.ofFnNodup` from
  tuples of distinct points to unordered tuples without repeated points is a smooth local
  diffeomorphism of the underlying real manifolds.
* {forward}`TauCeti.mfderiv_ofFnNodup_smul`: the real differential of {name}`TauCeti.ofFnNodup` is
  complex linear.
* {forward}`Sym.oneDiffeomorph`: the first symmetric power of a complex curve is biholomorphic to
  the curve.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.2 (the complex structure of
  $`\operatorname{Sym}^g(\Sigma)`, for which the quotient map from $`\Sigma^g` is holomorphic, and a
  local biholomorphism off the diagonal).
* T. Perutz, _Hamiltonian handleslides for Heegaard Floer homology_, Proceedings of Gökova
  Geometry-Topology Conference 2007, [arXiv:0801.0564](https://arxiv.org/abs/0801.0564), §1
  (forms on $`\operatorname{Sym}^g(\Sigma)` agreeing with the product form near the Heegaard tori).
-/

public section

open Filter Function Set Topology TauCeti
open scoped Manifold ContDiff

namespace Sym

variable {α : Type*} [TopologicalSpace α] [ChartedSpace ℂ α] {n : ℕ} {p : Fin n → α}

/-- The point of the product coordinates at a tuple {lean}`p` is the tuple of the chart coordinates
of its points. -/
private theorem extChartAt_pi_self_eq (p : Fin n → α) :
    extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) p p = fun j => chartAt ℂ (p j) (p j) :=
  funext fun j => by simp

/-! ### Everywhere: the quotient map in charts -/

section Everywhere

variable [T2Space α]

/-- If the chosen elementary-symmetric chart at {lean}`Sym.ofFn p` reads {forward_lean}`Sym.ofFn w`,
for $`w` near {lean}`p`, as a function {lean}`T` of the product coordinates $`(\varphi_j(w_j))_j`,
then {lean}`T` is the quotient map written in the extended charts at {lean}`p` and at
{lean}`Sym.ofFn p`, near the coordinates of {lean}`p`. -/
private theorem writtenInExtChartAt_ofFn_eventuallyEq {T : (Fin n → ℂ) → Fin n → ℂ}
    (hT : ∀ᶠ w in 𝓝 p, symChartAt (K := ℂ) (ofFn p) (ofFn w) = T fun j => chartAt ℂ (p j) (w j)) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) p Sym.ofFn
      =ᶠ[𝓝 (extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) p p)] T := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  set I := ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)
  -- the inverse product chart sends coordinates near those of `p` to tuples near `p`
  have hsymm : Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) p).tendsto
  filter_upwards [extChartAt_target_mem_nhds (I := I) p, hsymm.eventually hT] with u hu hTu
  simp only [writtenInExtChartAt, comp_apply, extChartAt_coe, modelWithCornersSelf_coe,
    symChartedSpace_chartAt, id_eq, hTu]
  congr 1
  funext j
  -- the product chart reads the tuple `(extChartAt I p).symm u` back as `u`
  simpa only [extChartAt_coe, modelWithCornersSelf_coe, comp_apply, id_eq] using
    (extChartAt_pi_apply p _ j).symm.trans (congrFun ((extChartAt I p).right_inv hu) j)

variable [IsManifold 𝓘(ℂ) 1 α]

open scoped Classical in
/-- At any tuple {lean}`p`, repeated points allowed, the chosen elementary-symmetric chart at
{lean}`Sym.ofFn p` reads {forward_lean}`Sym.ofFn w`, for $`w` near {lean}`p`, as a complex analytic
function of the product coordinates $`(\varphi_j(w_j))_j`, where $`\varphi_j` is the chart of
{lean}`α` at $`p(j)`. In each coordinate patch $`V(i)` of the chart this function takes the
elementary symmetric functions of the points $`w_j` with $`p_j \in V i`, read in the coordinate of
the patch.
-/
private theorem exists_analyticAt_symChartAt_ofFn (p : Fin n → α) :
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, AnalyticAt ℂ T (fun j => chartAt ℂ (p j) (p j)) ∧
      ∀ᶠ w in 𝓝 p, symChartAt (K := ℂ) (ofFn p) (ofFn w) = T fun j => chartAt ℂ (p j) (w j) := by
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hne, hC⟩ := symChartAt_spec (K := ℂ) (ofFn p)
  have hsrc (s) : s ∈ (symChartAt (K := ℂ) (ofFn p)).source ↔ s ∈ range (sumSubtype V m hm) := by
    rw [hC, symOpenPartialHomeomorph_source]
  obtain ⟨hp₀, hcard₀⟩ := (mem_range_sumSubtype hVdisj hm).1 ((hsrc _).1 (mem_symChartAt_source _))
  -- the patch `V (b j)` containing the point `p j`
  choose b hb using fun j => hp₀ (p j) (mem_ofFn.2 ⟨j, rfl⟩)
  -- the change of coordinate on `α` from the chart at `p j` to that of its patch
  set g : Fin n → ℂ → ℂ := fun j z => chartAt ℂ (b j : α) ((chartAt ℂ (p j)).symm z)
  set T : (Fin n → ℂ) → Fin n → ℂ := fun u k =>
    (-1) ^ (m (e.symm k).1 - (e.symm k).2) * ((Finset.univ.filter (b · = (e.symm k).1)).val.map
      fun j => g j (u j)).esymm (m (e.symm k).1 - (e.symm k).2)
  refine ⟨T, AnalyticAt.pi fun k => analyticAt_const.mul ?_, ?_⟩
  · -- elementary symmetric functions are sums of products of the coordinates
    simp only [Finset.esymm_map_val]
    refine Finset.analyticAt_fun_sum _ fun t _ => Finset.analyticAt_fun_prod _ fun j _ => ?_
    exact (analyticAt_symm_trans (IsManifold.chart_mem_maximalAtlas (p j))
      (IsManifold.chart_mem_maximalAtlas (b j : α)) (mem_chart_source ℂ (p j))
        (hVsub _ (hb j))).comp_of_eq (f := fun u : Fin n → ℂ => u j)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt _) rfl
  -- near `p`, each `w j` stays in the patch of `p j` and in the chart at `p j`
  have hnear : ∀ᶠ w in 𝓝 p, ∀ j, w j ∈ V (b j) ∧ w j ∈ (chartAt ℂ (p j)).source :=
    eventually_all.2 fun j => (continuous_apply j).continuousAt.preimage_mem_nhds <|
      ((hVo _).inter (chartAt ℂ (p j)).open_source).mem_nhds ⟨hb j, mem_chart_source ℂ (p j)⟩
  filter_upwards [hnear] with w hw
  have hfw := filter_mem_ofFn hVdisj fun j => (hw j).1
  -- the tuple `ofFn w` has as many points as `ofFn p` in each patch, so it lies in the chart
  obtain ⟨q, hq⟩ := (mem_range_sumSubtype hVdisj hm).2
    ⟨fun a ha => by obtain ⟨j, rfl⟩ := mem_ofFn.1 ha; exact ⟨b j, (hw j).1⟩, fun i => by
      rw [hfw, ← hcard₀ i, filter_mem_ofFn hVdisj hb, Multiset.card_map,
        Multiset.card_map]⟩
  -- the points of the `i`-th block, read in the coordinate of its patch
  have hblock (i) : ((q i : Multiset ↥(V i)).map fun x : ↥(V i) => chartAt ℂ (i : α) x) =
      (Finset.univ.filter (b · = i)).val.map fun j => g j (chartAt ℂ (p j) (w j)) := by
    rw [← Function.comp_def (chartAt ℂ (i : α)) Subtype.val, ← Multiset.map_map,
      ← filter_mem_sumSubtype hVdisj hm, hq, hfw, Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj => ?_
    rw [Finset.mem_val, Finset.mem_filter] at hj
    simp only [Function.comp_apply, g, hj.2, (chartAt ℂ (p j)).left_inv (hw j).2]
  rw [hC, ← hq, symOpenPartialHomeomorph_apply]
  funext k
  rw [piSigmaConstHomeomorph_apply, coeffEquiv_apply, coe_map, hblock]

/-- *The quotient map onto the symmetric power is holomorphic.* For a Hausdorff complex curve
{lean}`α`, the map {lean}`(Sym.ofFn : (Fin n → α) → Sym α n)` is $`C^k`, for every {lean}`k`
including $`\omega`, for the product charts of $`\alpha^n` and the elementary-symmetric charts of
{lean}`Sym α n`, at every tuple: on the diagonal, where points collide, as well as off it. For two
points of $`\mathbb{C}` near the collision $`z_1 = z_2 = 0`, its two coordinates are $`z_1 z_2` and
$`-(z_1 + z_2)`, polynomials in $`(z_1, z_2)` through the collision. -/
theorem contMDiff_ofFn (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    ContMDiff (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) k
      (Sym.ofFn : (Fin n → α) → Sym α n) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  intro p
  obtain ⟨T, hTa, hT⟩ := exists_analyticAt_symChartAt_ofFn p
  rw [← extChartAt_pi_self_eq] at hTa
  rw [contMDiffAt_iff, ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]
  exact ⟨continuous_ofFn.continuousAt,
    hTa.contDiffAt.congr_of_eventuallyEq (writtenInExtChartAt_ofFn_eventuallyEq hT)⟩

/-- *Adjoining a moving point to a fixed tuple is holomorphic.* For a Hausdorff complex curve
{lean}`α` and a fixed unordered tuple {lean}`s`, the map
{lean}`(fun a : α => a ::ₛ s : α → Sym α (n + 1))` is $`C^k`, for every {lean}`k` including
$`\omega`, for the elementary-symmetric charts, also where $`a` collides with a point of {lean}`s`.
-/
theorem contMDiff_cons_left (k : ℕ∞ω) (s : Sym α n) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n + 1)
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) k (fun a : α => a ::ₛ s) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n + 1)
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  have hcons : (fun a : α => a ::ₛ ofFn f) = ofFn ∘ fun a => (Fin.cons a f : Fin (n + 1) → α) :=
    funext fun a => (ofFn_cons a f).symm
  rw [hcons]
  refine (contMDiff_ofFn k).comp (contMDiff_pi_iff.2 fun i => ?_)
  induction i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact contMDiff_id
  | succ j => simpa using contMDiff_const

/-- *Moving {lean}`m` coinciding points together is holomorphic.* For a Hausdorff complex curve
{lean}`α`, a fixed unordered tuple {lean}`s` and $`m : \mathbb{N}`, the map
{lean}`(fun a : α => (replicate m a).append s : α → Sym α (m + n))`, which adjoins the point $`a`
with multiplicity {lean}`m` to {lean}`s`, is $`C^k`, for every {lean}`k` including $`\omega`, for
the elementary-symmetric charts, also where $`a` collides with a point of {lean}`s`. -/
theorem contMDiff_replicate_append (k : ℕ∞ω) (m : ℕ) (s : Sym α n) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := m + n)
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (m + n) → ℂ) k (fun a : α => (replicate m a).append s) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := m + n)
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  have happend : (fun a : α => (replicate m a).append (ofFn f)) =
      ofFn ∘ fun a => (Fin.append (fun _ : Fin m => a) f : Fin (m + n) → α) :=
    funext fun a => by simp [ofFn_const]
  rw [happend]
  refine (contMDiff_ofFn k).comp (contMDiff_pi_iff.2 fun i => ?_)
  induction i using Fin.addCases with
  | left j => simp only [Fin.append_left]; exact contMDiff_id
  | right j => simp only [Fin.append_right]; exact contMDiff_const

end Everywhere

/-! ### Off the diagonal: the quotient map in charts -/

section Distinct

variable [T2Space α] [IsManifold 𝓘(ℂ) 1 α]

/-- *The differential of the quotient map onto the symmetric power is bijective off the
diagonal.* At a tuple of pairwise distinct points of a Hausdorff complex curve, the complex
differential of {lean}`(Sym.ofFn : (Fin n → α) → Sym α n)` is a bijection between the tangent
spaces. -/
theorem bijective_mfderiv_ofFn (hp : Injective p) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) Sym.ofFn p) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  obtain ⟨T, T', -, hT'inj, hT', hT⟩ :=
    exists_injective_hasFDerivAt_symChartAt_ofFn hp (Sym.ofFn p) (mem_symChartAt_source _)
  rw [← extChartAt_pi_self_eq] at hT'
  have hM : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) Sym.ofFn p
      T' := by
    refine ⟨continuous_ofFn.continuousAt, ?_⟩
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ]
    exact hT'.congr_of_eventuallyEq (writtenInExtChartAt_ofFn_eventuallyEq hT)
  rw [hM.mfderiv]
  -- an injective endomorphism of a finite-dimensional space is bijective
  exact ⟨hT'inj, LinearMap.injective_iff_surjective.1 hT'inj⟩

/-- *The quotient map onto the symmetric power is a local biholomorphism off the diagonal.* At a
tuple of pairwise distinct points of a Hausdorff complex curve {lean}`α`, the map
{lean}`(Sym.ofFn : (Fin n → α) → Sym α n)` is a local diffeomorphism of class $`C^k`, for every
{lean}`k` including $`\omega`, for the product charts of $`\alpha^n` and the elementary-symmetric
charts of {lean}`Sym α n`. -/
theorem isLocalDiffeomorphAt_ofFn (hp : Injective p) (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    IsLocalDiffeomorphAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) k Sym.ofFn
      p := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have : IsManifold 𝓘(ℂ, Fin n → ℂ) 1 (Sym α n) :=
    have := isManifold_symChartedSpace (α := α) (n := n)
    .of_le le_top
  exact ((contMDiff_ofFn 1).contMDiffOn (s := {p | Injective p}).mdifferentiableOn one_ne_zero
    ).isLocalDiffeomorphAt_of_bijective_mfderiv (isOpen_setOf_injective.mem_nhds hp)
    (bijective_mfderiv_ofFn hp)

/-- The quotient map onto the symmetric power of a Hausdorff complex curve is a local
biholomorphism, of class $`C^k` for every {lean}`k` including $`\omega`, on the open set of tuples
of pairwise distinct points. -/
theorem isLocalDiffeomorphOn_ofFn (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    IsLocalDiffeomorphOn (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) k Sym.ofFn
      {p : Fin n → α | Injective p} := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  exact fun p => isLocalDiffeomorphAt_ofFn p.property k

/-- The quotient map {name}`Sym.ofFn` is smooth, for the underlying real manifolds, on the tuples of
distinct points. -/
theorem contMDiffOn_ofFn_real :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (Sym.ofFn : (Fin n → α) → Sym α n) {p | Injective p} := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  simpa only [ModelWithCorners.restrictScalars_pi, modelWithCornersSelf_restrictScalars] using
    ((contMDiff_ofFn (α := α) (n := n) ∞).contMDiffOn (s := {p | Injective p})).restrictScalars ℝ

/-- The real differential of the holomorphic quotient map {name}`Sym.ofFn` at any tuple is its
complex differential, read over $`\mathbb{R}`. -/
theorem mfderiv_ofFn_real_apply (p : Fin n → α) (v : Fin n → ℂ) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
        (Sym.ofFn : (Fin n → α) → Sym α n) p v =
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ)
        (Sym.ofFn : (Fin n → α) → Sym α n) p v := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have hd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ)
      (Sym.ofFn : (Fin n → α) → Sym α n) p :=
    (contMDiff_ofFn 1 p).mdifferentiableAt one_ne_zero
  -- The real models are the scalar restrictions of the complex ones.
  have hI : (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) =
      (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)).restrictScalars ℝ := by simp
  have hJ : 𝓘(ℝ, Fin n → ℂ) = 𝓘(ℂ, Fin n → ℂ).restrictScalars ℝ := by simp
  rw [hI, hJ, hd.mfderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalarsTangent]

/-- The real differential of {name}`Sym.ofFn` at a tuple of distinct points is bijective: it is the
complex differential, which is bijective, read over $`\mathbb{R}`. -/
theorem bijective_mfderiv_ofFn_real (hp : Injective p) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
      (Sym.ofFn : (Fin n → α) → Sym α n) p) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  rw [show ⇑(mfderiv _ _ Sym.ofFn p) = _ from funext (mfderiv_ofFn_real_apply p)]
  exact bijective_mfderiv_ofFn hp

end Distinct

/-! ### On the diagonal: the quotient map is not locally injective -/

section Diagonal

variable [T2Space α]

/-- If the quotient map {lean}`(Sym.ofFn : (Fin n → α) → Sym α n)` is a $`C^k` local diffeomorphism
(for $`k = \omega`, a local biholomorphism) at a tuple {lean}`p`, then the points of {lean}`p` are
distinct. -/
theorem injective_of_isLocalDiffeomorphAt_ofFn {k : ℕ∞ω}
    (h : letI := symChartedSpace (K := ℂ) (α := α) (n := n)
      IsLocalDiffeomorphAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) k Sym.ofFn
        p) :
    Injective p := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have : PerfectSpace α := ChartedSpace.perfectSpace (H := ℂ)
  intro i j hp
  by_contra hij
  -- near `p` the local inverse recovers each tuple from its image
  have hinv := h.localInverse_eventuallyEq_left
  obtain ⟨w, ⟨hw, hne⟩, h₁, h₂⟩ :=
    ((frequently_ofFn_eq_ofFn_and_ne hij hp).and_eventually (hinv.prod_nhds hinv)).exists
  exact hne (h₁.symm.trans ((congrArg h.localInverse hw).trans h₂))

variable [IsManifold 𝓘(ℂ) 1 α]

/-- *The quotient map onto the symmetric power is a local biholomorphism exactly off the diagonal.*
For a Hausdorff complex curve {lean}`α` and every regularity {lean}`k`, including $`\omega`, the map
{lean}`(Sym.ofFn : (Fin n → α) → Sym α n)` is a $`C^k` local diffeomorphism at a tuple {lean}`p`
exactly when the points of {lean}`p` are pairwise distinct. -/
theorem isLocalDiffeomorphAt_ofFn_iff (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    IsLocalDiffeomorphAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) k Sym.ofFn
      p ↔ Injective p :=
  ⟨injective_of_isLocalDiffeomorphAt_ofFn, fun hp => isLocalDiffeomorphAt_ofFn hp k⟩

end Diagonal

/-! ### One point: the first symmetric power is the curve -/

section One

variable [T2Space α] [IsManifold 𝓘(ℂ) 1 α]

/-- Reading off the single point of a one-point tuple, {lean}`Sym.oneEquiv.symm : Sym α 1 → α`, is
holomorphic: near each one-point tuple it is a coordinate of the local inverse of the quotient map,
which is a local biholomorphism there. -/
private theorem contMDiff_oneEquiv_symm (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := 1)
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) k (oneEquiv.symm : Sym α 1 → α) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := 1)
  intro s
  have hf := isLocalDiffeomorphAt_ofFn
    (Function.injective_of_subsingleton fun _ : Fin 1 => oneEquiv.symm s) k
  have hs : ofFn (fun _ : Fin 1 => oneEquiv.symm s) = s := by
    rw [ofFn_eq_oneEquiv, Equiv.apply_symm_apply]
  have hsrc : hf.localInverse.source ∈ 𝓝 s := by
    have h := hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source
    rwa [hs] at h
  refine ((contMDiff_apply (i := (0 : Fin 1))).contMDiffAt.comp s
    (hf.contMDiffOn_localInverse.contMDiffAt hsrc)).congr_of_eventuallyEq ?_
  -- on the source of the local inverse, a one-point tuple is the image of its local inverse
  filter_upwards [hsrc] with y hy
  conv_lhs => rw [← hf.localInverse_right_inv hy, ofFn_eq_oneEquiv]
  exact oneEquiv.symm_apply_apply _

/-- *The first symmetric power of a complex curve is the curve.* For a Hausdorff complex curve
{lean}`α`, the singleton map {lean}`Sym.oneEquiv : α → Sym α 1` is a biholomorphism, a $`C^k`
diffeomorphism for every {lean}`k` including $`\omega`, onto the first symmetric power with its
elementary-symmetric chart structure. -/
noncomputable def oneDiffeomorph (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := 1)
    α ≃ₘ^k⟮𝓘(ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ Sym α 1 :=
  letI := symChartedSpace (K := ℂ) (α := α) (n := 1)
  { toEquiv := oneEquiv
    contMDiff_toFun := by
      have h : (oneEquiv : α → Sym α 1) = fun a => ofFn fun _ : Fin 1 => a :=
        funext fun a => (ofFn_eq_oneEquiv fun _ => a).symm
      rw [h]
      exact (contMDiff_ofFn k).comp (contMDiff_pi_iff.2 fun _ => contMDiff_id)
    contMDiff_invFun := contMDiff_oneEquiv_symm k }

/-- The biholomorphism {name}`Sym.oneDiffeomorph` is the singleton map {name}`Sym.oneEquiv`. -/
@[simp]
theorem coe_oneDiffeomorph (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := 1)
    ⇑(oneDiffeomorph (α := α) k) = oneEquiv :=
  (rfl)

/-- The inverse of the biholomorphism {name}`Sym.oneDiffeomorph` is {lean}`Sym.oneEquiv.symm`, which
reads off the single point of a one-point tuple. -/
@[simp]
theorem coe_oneDiffeomorph_symm (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := 1)
    ⇑(oneDiffeomorph (α := α) k).symm = oneEquiv.symm :=
  (rfl)

/-- The underlying homeomorphism of the biholomorphism {name}`Sym.oneDiffeomorph` is
{name}`Sym.oneHomeomorph`. -/
@[simp]
theorem oneDiffeomorph_toHomeomorph (k : ℕ∞ω) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := 1)
    (oneDiffeomorph (α := α) k).toHomeomorph = oneHomeomorph :=
  Homeomorph.ext fun a => (oneHomeomorph_apply a).symm

end One

end Sym

/-! ### The real quotient map from tuples of distinct points to reduced unordered tuples -/

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}
  [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

-- The symmetric power is charted by its elementary-symmetric charts in the rest of this file.
attribute [local instance] symChartedSpace isManifold_symChartedSpace_real

/-- A complex curve is a smooth real surface ({name}`IsManifold.restrictScalars_of_ne_zero`). -/
local instance : IsManifold 𝓘(ℝ, ℂ) ∞ α := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›

omit [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α] in
/-- Read in the ambient spaces, {name}`ofFnNodup` is the quotient map {name}`Sym.ofFn`. -/
private theorem val_comp_ofFnNodup :
    Subtype.val ∘ ofFnNodup (α := α) (n := n) = (Sym.ofFn : (Fin n → α) → Sym α n) ∘
      (Subtype.val : injectiveTupleOpens α n → Fin n → α) :=
  funext coe_ofFnNodup

/-- The quotient map {name}`ofFnNodup` is smooth for the underlying real manifolds. -/
theorem contMDiff_ofFnNodup :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (ofFnNodup (α := α) (n := n)) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 <| by
    rw [val_comp_ofFnNodup]
    exact Sym.contMDiffOn_ofFn_real.comp_contMDiff contMDiff_subtypeVal fun p ↦
      mem_injectiveTupleOpens.1 p.property

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- The real differential of {name}`ofFnNodup` at a tuple of distinct points is the real
differential of {name}`Sym.ofFn` there. -/
private theorem mfderiv_ofFnNodup_apply (p : injectiveTupleOpens α n)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) p) :
    mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p v =
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
        (Sym.ofFn : (Fin n → α) → Sym α n) p v :=
  -- Both sides come from `Subtype.val ∘ ofFnNodup = Sym.ofFn ∘ Subtype.val`.
  (Manifold.mfderiv_subtype_val_comp_apply v).symm.trans <| by
    rw [val_comp_ofFnNodup]
    exact Manifold.mfderiv_comp_subtype_val_apply v

/-- *The quotient map onto the reduced symmetric power is a local diffeomorphism.* The map
$`(z_1, \ldots, z_n) \mapsto \{z_1, \ldots, z_n\}` from tuples of pairwise distinct points of a
Hausdorff complex curve to unordered tuples without repeated points is a smooth local diffeomorphism
of the underlying real manifolds. -/
theorem isLocalDiffeomorph_ofFnNodup :
    IsLocalDiffeomorph (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (ofFnNodup (α := α) (n := n)) := fun p ↦
  have hb : Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin n → ℂ) (ofFnNodup (α := α) (n := n)) p) := by
    rw [show ⇑(mfderiv _ _ ofFnNodup p) = _ from funext (mfderiv_ofFnNodup_apply p)]
    exact Sym.bijective_mfderiv_ofFn_real (mem_injectiveTupleOpens.1 p.property)
  isLocalDiffeomorphAt_of_mfderiv_eq contMDiff_ofFnNodup.contMDiffOn isOpen_univ (mem_univ p)
    (BoundarylessManifold.isInteriorPoint) (by simp)
    (e := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv) (by ext; simp)

/-- The real differential of {name}`ofFnNodup` is complex linear: it commutes with multiplication by
every complex scalar, since {name}`Sym.ofFn` is holomorphic. -/
theorem mfderiv_ofFnNodup_smul (p : injectiveTupleOpens α n) (c : ℂ) (w : Fin n → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p (c • w) =
      -- The tangent space of `Sym α n` is `Fin n → ℂ`, where `c` acts.
      HSMul.hSMul (β := Fin n → ℂ) c
        (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p w) := by
  rw [mfderiv_ofFnNodup_apply p w, Sym.mfderiv_ofFn_real_apply]
  exact (mfderiv_ofFnNodup_apply p (c • w)).trans <|
    (Sym.mfderiv_ofFn_real_apply _ _).trans (map_smul (mfderiv
      (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) Sym.ofFn (p : Fin n → α)) c w)

end TauCeti
