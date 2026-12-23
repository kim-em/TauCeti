/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.DualProjectiveLimit
public import TauCeti.Analysis.LocallyConvex.FinalTopology
import Mathlib.Analysis.LocallyConvex.StrongTopology
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.Spaces.StrongDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Inductive limits of normed spaces with compact bonding maps

Let $`B_0 \to B_1 \to B_2 \to \cdots` be a sequence of normed spaces with continuous linear bonding
maps $`T j : B j \to B (j + 1)`, and let $`L` be a topological vector space with compatible
continuous linear maps $`\iota j : B j \to L`, $`\iota (j + 1) \circ T j = \iota j`. We say that
$`L` is the inductive limit of the spectrum when every $`\iota j` is injective, every vector of $`L`
lies in the range of some $`\iota j`, and a linear functional on $`L` is continuous as soon as its
composites with all $`\iota j` are continuous. The last condition holds for the final locally convex
topology of the maps $`\iota j`, by
{name}`TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp`.

Precomposition with the maps $`\iota j` sends a continuous functional on $`L` to a point of the
projective limit {name}`TauCeti.dualProjectiveLimit` $`T`
({name}`TauCeti.dualProjectiveLimit.precomp`), and for an inductive limit it is bijective
({name}`TauCeti.dualProjectiveLimit.precomp_injective`,
{name}`TauCeti.dualProjectiveLimit.precomp_surjective`).

When the bonding maps are weakly compact, in particular when they are compact, and continuous
functionals separate the points of $`L`, the inductive limit is *regular*: a subset of $`L` is
bounded exactly when it is the image of a bounded subset of a single space $`B j`
({forward}`TauCeti.isVonNBounded_iff_exists_subset_image_closedBall`). Indeed, evaluations at the
points of a bounded subset of $`L` form a pointwise bounded family of functionals on the Fréchet
space $`\lim_j B j'`, and such a family consists of evaluations at a bounded subset of one space
$`B j` ({name}`TauCeti.dualProjectiveLimit.exists_forall_exists_norm_le_eval_eq`). Consequently the
strong topology on the dual of $`L`, the topology of uniform convergence on bounded subsets, is the
projective-limit topology, and precomposition is an isomorphism of topological vector spaces
$`L'_b \simeq \lim_j B j'` ({forward}`TauCeti.dualProjectiveLimit.strongDualEquiv`).

In the dual direction, gluing the continuous stage evaluations (continuous $`\mathbb{k}`-linear maps
from $`B j` to $`(\lim_k B k')'_b`) yields {name}`TauCeti.dualProjectiveLimit.evalInductive`. Over a
nontrivially normed $`\mathbb{R}`-algebra $`\mathbb{k}`, forward continuity of
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` holds whenever the
topology of $`L` is at least as fine as the final locally convex topology of the maps $`\iota j`
({forward}`TauCeti.dualProjectiveLimit.continuous_evalInductive_of_le_finalLocallyConvexTopology`),
and over any nontrivially normed field whenever $`L` is a topological additive group and every
$`\mathbb{k}`-seminorm on $`L` whose composites with all $`\iota j` are continuous is itself
continuous
({forward}`TauCeti.dualProjectiveLimit.continuous_evalInductive_of_continuous_comp_seminorm`). Over
$`\mathbb{R}` or $`\mathbb{C}`, an explicit polar and bipolar comparison relates
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` to the topology of $`L`:
for any $`0`-neighborhood $`U` in $`L`, the image under
{name (full := TauCeti.dualProjectiveLimit.precomp)}`precomp` (applied to ι and hι) of
the polar {name}`StrongDual.polar` of $`U`
is von Neumann bounded in $`\operatorname{dualProjectiveLimit}(T)`
({forward}`TauCeti.dualProjectiveLimit.isVonNBounded_image_precomp_polar`), coincides with the
evaluation polar when $`L` has the final functional-continuity property
({forward}`TauCeti.dualProjectiveLimit.image_precomp_polar_eq`), and pulls back under
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` via its polar to
{name}`_root_.closure` of $`U` when $`U` is nonempty and absolutely convex
({forward}`TauCeti.dualProjectiveLimit.preimage_polar_image_precomp_polar_eq_closure`). Inverse
continuity of {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` at $`0`
({forward}`TauCeti.dualProjectiveLimit.comap_evalInductive_le_nhds_zero`) and its inducing property
when continuous ({forward}`TauCeti.dualProjectiveLimit.isInducing_evalInductive_of_continuous`)
follow from the general strong-dual evaluation criterion in
{module}`TauCeti.Analysis.LocallyConvex.DoubleDual`. Continuity of
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` in fact forces the
topology of $`L` to equal that final locally convex topology
({forward}`TauCeti.dualProjectiveLimit.finalLocallyConvexTopology_eq_of_continuous_evalInductive`).
Conversely, when $`L` carries a topology equal to
{name (full := TauCeti.finalLocallyConvexTopology)}`finalLocallyConvexTopology` via an equality
hypothesis,
{forward (full := TauCeti.dualProjectiveLimit.continuous_evalInductive_of_le_finalLocallyConvexTopology)}`continuous_evalInductive_of_le_finalLocallyConvexTopology`
(applied to the inequality given by that equality hypothesis) supplies
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive`-continuity directly (and
{forward (full := TauCeti.dualProjectiveLimit.continuous_of_continuous_evalInductive_of_continuous_comp)}`continuous_of_continuous_evalInductive_of_continuous_comp`
then supplies functional continuity for
{forward (full := TauCeti.dualProjectiveLimit.strongDualEquiv)}`strongDualEquiv`). When the bonding
maps are weakly compact over $`\mathbb{R}` or $`\mathbb{C}` and
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` is continuous
(equivalently, $`L` carries the final locally convex topology), if $`L` is a locally convex uniform
additive group then it is complete for its additive uniformity by transporting completeness from the
strong dual of the Fréchet space $`\operatorname{dualProjectiveLimit}(T)` along the surjective
uniformly inducing map {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive`
({forward}`TauCeti.dualProjectiveLimit.completeSpace_of_continuous_evalInductive`), and when $`L` is
a $`T_1` locally convex space,
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` upgrades to the
topological linear isomorphism from $`L` onto the strong dual of
$`\operatorname{dualProjectiveLimit}(T)` ({forward}`TauCeti.dualProjectiveLimit.evalEquiv`).

Finally, still when $`L` is a $`T_1` locally convex space over $`\mathbb{R}` or $`\mathbb{C}`, the
bonding maps are weakly compact, and
{name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` is continuous, composing
{forward (full := TauCeti.dualProjectiveLimit.evalEquiv)}`evalEquiv` with
{name}`ContinuousLinearEquiv.arrowCongr` applied to the inverse ({name}`ContinuousLinearEquiv.symm`)
of {forward}`TauCeti.dualProjectiveLimit.strongDualEquiv` and the identity
{name}`ContinuousLinearEquiv.refl` of 𝕜 constructs the canonical strong-bidual isomorphism from $`L`
onto its strong bidual, the strong dual of the strong dual of $`L`
({forward}`TauCeti.dualProjectiveLimit.inductiveBidualEquiv`), which agrees pointwise with canonical
evaluation ({forward}`TauCeti.dualProjectiveLimit.inductiveBidualEquiv_apply_apply`), intertwines
continuous linear maps between such limits with their double strong transposes
({forward}`TauCeti.dualProjectiveLimit.precomp_precomp_comp_inductiveBidualEquiv`), and matches
{forward (full := TauCeti.dualProjectiveLimit.strongDualEquiv)}`strongDualEquiv` followed by
{name (full := TauCeti.dualProjectiveLimit.bidualEquiv)}`bidualEquiv` with
{name}`ContinuousLinearEquiv.arrowCongr` applied to {forward}`TauCeti.dualProjectiveLimit.evalEquiv`
and the identity {name}`ContinuousLinearEquiv.refl` of 𝕜
({forward}`TauCeti.dualProjectiveLimit.strongDualEquiv_trans_bidualEquiv`).

A typical example is the space of holomorphic germs along a compact subset of $`\mathbb{C}^n`, the
inductive limit of the Banach spaces of bounded holomorphic functions on a shrinking sequence of
neighbourhoods, whose restriction maps are compact by Montel's theorem.

## Main declarations

* {forward}`TauCeti.isVonNBounded_iff_exists_subset_image_closedBall`: regularity of the inductive
  limit.
* {forward}`TauCeti.dualProjectiveLimit.strongDualEquiv`: the strong dual of the inductive limit is
  the projective limit of the dual spaces.
* {forward}`TauCeti.dualProjectiveLimit.preimage_polar_image_precomp_polar_eq_closure`: explicit
  polar and bipolar comparison for
  {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive`.
* {forward}`TauCeti.dualProjectiveLimit.comap_evalInductive_le_nhds_zero`: inverse continuity of
  {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` at $`0`.
* {forward}`TauCeti.dualProjectiveLimit.continuous_evalInductive_of_le_finalLocallyConvexTopology`,
  {forward}`TauCeti.dualProjectiveLimit.continuous_evalInductive_of_continuous_comp_seminorm`,
  {forward}`TauCeti.dualProjectiveLimit.finalLocallyConvexTopology_eq_of_continuous_evalInductive`:
  forward continuity and final-topology characterization.
* {forward}`TauCeti.dualProjectiveLimit.evalEquiv`: topological linear isomorphism from $`L` onto
  the strong dual of $`\operatorname{dualProjectiveLimit}(T)` over $`\mathbb{R}` or $`\mathbb{C}`
  when $`L` is $`T_1` locally convex, the bonding maps are weakly compact, and
  {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` is continuous.
* {forward}`TauCeti.dualProjectiveLimit.completeSpace_of_continuous_evalInductive`: completeness of
  a locally convex uniform additive group $`L` over $`\mathbb{R}` or $`\mathbb{C}` (with an instance
  {name}`IsUniformAddGroup` on $`L`) when the bonding maps are weakly compact and
  {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` is continuous.
* {forward}`TauCeti.dualProjectiveLimit.inductiveBidualEquiv`: canonical strong-bidual isomorphism
  from $`L` onto its strong bidual, the strong dual of the strong dual of $`L` over $`\mathbb{R}` or
  $`\mathbb{C}` when $`L` is $`T_1` locally convex, the bonding maps are weakly compact, and
  {name (full := TauCeti.dualProjectiveLimit.evalInductive)}`evalInductive` is continuous, and its
  naturality.

## References

* H. Komatsu, *Projective and injective limits of weakly compact sequences of locally convex
  spaces*, J. Math. Soc. Japan 19 (1967), 366–383.
* H. H. Schaefer, _Topological Vector Spaces_, Chapter IV, §5.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Metric Topology
open scoped ComplexOrder NNReal

namespace TauCeti

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

open dualProjectiveLimit

/-- *Regularity of compact inductive limits.* Let {lean}`L` be the inductive limit of a sequence of
normed spaces $`B j` with weakly compact bonding maps, in particular with compact bonding maps, and
suppose that continuous functionals separate the points of {lean}`L`. Then a subset of {lean}`L` is
bounded if and only if it lies in the image of a ball of a single space $`B j`. -/
theorem isVonNBounded_iff_exists_subset_image_closedBall [SeparatingDual 𝕜 L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) {A : Set L} :
    Bornology.IsVonNBounded 𝕜 A ↔ ∃ j, ∃ R : ℝ, A ⊆ ι j '' closedBall 0 R := by
  refine ⟨fun hA ↦ ?_, fun ⟨j, R, hA⟩ ↦ ((NormedSpace.isVonNBounded_closedBall 𝕜 (B j) R).image
    (ι j)).subset hA⟩
  -- Evaluation at the points of `A` is a pointwise bounded subset of `(lim_j B j′)′_b`.
  have hbdd (f : dualProjectiveLimit T) :
      BddAbove (Set.range fun Φ : evalInductive hι hinj hcover '' A ↦
        ‖(Φ : StrongDual 𝕜 (dualProjectiveLimit T)) f‖) := by
    obtain ⟨φ, rfl⟩ := precomp_surjective hι hinj hcover hfinal f
    obtain ⟨r, hr⟩ := hA.bddAbove_range_norm_apply φ
    refine ⟨r, Set.forall_mem_range.2 ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    simpa [evalInductive_apply_precomp] using hr ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨j, R, hsub⟩ := exists_subset_image_closedBall_eval hT hbdd
  refine ⟨j, R, (Set.image_subset_image_iff (evalInductive_injective hι hinj hcover)).1 ?_⟩
  simpa [Set.image_image, evalInductive_ι] using hsub

end RCLike

namespace dualProjectiveLimit

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- Inverse continuity of precomposition: by regularity, a bounded subset of {lean}`L` lies in the
image of a ball of some $`B j`, on which a functional is controlled by its $`j`-th coordinate norm.
-/
private theorem continuous_symm_precomp [SeparatingDual 𝕜 L] (hT : ∀ n, (T n).IsWeaklyCompact)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    Continuous (LinearEquiv.ofBijective (precomp ι hι).toLinearMap
      ⟨precomp_injective hι hcover, precomp_surjective hι hinj hcover hfinal⟩).symm := by
  have hbij : Function.Bijective (precomp ι hι).toLinearMap :=
    ⟨precomp_injective hι hcover, precomp_surjective hι hinj hcover hfinal⟩
  set e := LinearEquiv.ofBijective (precomp ι hι).toLinearMap hbij
  have he (f : dualProjectiveLimit T) {n : ℕ} (z : B n) :
      e.symm f (ι n z) = (f : ∀ n, StrongDual 𝕜 (B n)) n z := by
    conv_rhs =>
      rw [← LinearEquiv.apply_ofBijective_symm_apply (precomp ι hι).toLinearMap (h := hbij) f]
    rw [ContinuousLinearMap.coe_coe, precomp_apply, coe_comp, Function.comp_apply]
  refine continuous_of_continuousAt_zero e.symm.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  refine ((ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := L) (σ := RingHom.id 𝕜)
    nhds_basis_ball).tendsto_right_iff).2 fun ⟨S, ε⟩ ⟨hS, hε⟩ ↦ ?_
  obtain ⟨j, R, hSR⟩ :=
    (isVonNBounded_iff_exists_subset_image_closedBall hT hι hinj hcover hfinal).1 hS
  have hR : 0 < |R| + 1 := by positivity
  filter_upwards [(coord T j).continuous.tendsto' 0 0 (map_zero _) (ball_mem_nhds 0
    (div_pos hε hR))] with f hf x hx
  obtain ⟨z, hz, rfl⟩ := hSR hx
  rw [Set.mem_preimage, mem_ball_zero_iff, coord_apply, lt_div_iff₀ hR] at hf
  simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, mem_ball_zero_iff, he]
  calc ‖(f : ∀ n, StrongDual 𝕜 (B n)) j z‖ ≤ ‖(f : ∀ n, StrongDual 𝕜 (B n)) j‖ * (|R| + 1) :=
        (le_opNorm _ z).trans (mul_le_mul_of_nonneg_left
          ((mem_closedBall_zero_iff.1 hz).trans ((le_abs_self R).trans (le_add_of_nonneg_right
            zero_le_one))) (norm_nonneg _))
    _ < ε := hf

/-- *The strong dual of a compact inductive limit.* Let {lean}`L` be the inductive limit of a
sequence of normed spaces $`B j` with weakly compact bonding maps, in particular with compact
bonding maps, and suppose that continuous functionals separate the points of {lean}`L`. Then
precomposition with the maps $`\iota j` is an isomorphism of topological vector spaces from the
strong dual $`L'_b` onto the projective limit $`\lim_j B j'` of the dual Banach spaces. -/
def strongDualEquiv [SeparatingDual 𝕜 L] (hT : ∀ n, (T n).IsWeaklyCompact)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    StrongDual 𝕜 L ≃L[𝕜] dualProjectiveLimit T where
  __ := LinearEquiv.ofBijective (precomp ι hι).toLinearMap
    ⟨precomp_injective hι hcover, precomp_surjective hι hinj hcover hfinal⟩
  continuous_toFun := (precomp ι hι).continuous
  continuous_invFun := continuous_symm_precomp hT hι hinj hcover hfinal

section StrongDualEquiv

variable [SeparatingDual 𝕜 L] (hT : ∀ n, (T n).IsWeaklyCompact)
  (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Function.Injective (ι n))
  (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
  (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)

@[simp]
theorem coe_strongDualEquiv :
    ⇑(strongDualEquiv hT hι hinj hcover hfinal) = precomp ι hι :=
  (rfl)

@[simp]
theorem strongDualEquiv_symm_precomp (φ : StrongDual 𝕜 L) :
    (strongDualEquiv hT hι hinj hcover hfinal).symm (precomp ι hι φ) = φ := by
  rw [← coe_strongDualEquiv hT hι hinj hcover hfinal, ContinuousLinearEquiv.symm_apply_apply]

/-- The functional on {lean}`L` corresponding to a compatible family {lean}`f` takes the value
$`f(j)(z)` at $`\iota j z`. -/
@[simp]
theorem strongDualEquiv_symm_apply_apply (f : dualProjectiveLimit T) {n : ℕ} (z : B n) :
    (strongDualEquiv hT hι hinj hcover hfinal).symm f (ι n z) =
      (f : ∀ n, StrongDual 𝕜 (B n)) n z := by
  conv_rhs => rw [← (strongDualEquiv hT hι hinj hcover hfinal).apply_symm_apply f]
  rw [coe_strongDualEquiv, precomp_apply, coe_comp, Function.comp_apply]

/-- Evaluating the functional {lean}`(strongDualEquiv hT hι hinj hcover hfinal).symm f` at any
$`x : L` agrees with pairing {lean}`evalInductive hι hinj hcover x` against {lean}`f`. -/
theorem strongDualEquiv_symm_apply_eq_evalInductive (f : dualProjectiveLimit T) (x : L) :
    (strongDualEquiv hT hι hinj hcover hfinal).symm f x =
      evalInductive hι hinj hcover x f := by
  obtain ⟨n, z, rfl⟩ := hcover x
  simp

end StrongDualEquiv

end RCLike

section PolarComparison

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- For any $`0`-neighborhood {lean}`U` in {lean}`L`, the image in {lean}`dualProjectiveLimit T` of
its strong polar {lean}`StrongDual.polar 𝕜 U` under {lean}`precomp ι hι` is von Neumann bounded. -/
theorem isVonNBounded_image_precomp_polar
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) {U : Set L} (hU : U ∈ 𝓝 (0 : L)) :
    Bornology.IsVonNBounded 𝕜 (precomp ι hι '' StrongDual.polar 𝕜 U) :=
  (StrongDual.isVonNBounded_polar hU).image (precomp ι hι)

/-- Under the final functional-continuity property on {lean}`L`, the image under
{lean}`precomp ι hι` of the strong polar of $`U \subseteq L` coincides with the polar of
{lean}`evalInductive hι hinj hcover '' U` in {lean}`dualProjectiveLimit T`. -/
theorem image_precomp_polar_eq (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) (U : Set L) :
    precomp ι hι '' StrongDual.polar 𝕜 U =
      (topDualPairing 𝕜 (dualProjectiveLimit T)).polar (evalInductive hι hinj hcover '' U) := by
  ext f
  rw [Set.mem_image, LinearMap.polar_mem_iff]
  simp only [StrongDual.mem_polar_iff, Set.forall_mem_image, topDualPairing_apply]
  refine ⟨fun ⟨φ, hφ, hf⟩ x hx ↦ ?_, fun hf ↦ ?_⟩
  · subst hf
    rw [evalInductive_apply_precomp]
    exact hφ x hx
  · obtain ⟨φ, rfl⟩ := precomp_surjective hι hinj hcover hfinal f
    refine ⟨φ, fun x hx ↦ ?_, rfl⟩
    simpa using hf hx

/-- Pulling back the polar in {lean}`StrongDual 𝕜 (dualProjectiveLimit T)` of
{lean}`precomp ι hι '' StrongDual.polar 𝕜 U` along {name}`evalInductive` recovers the bipolar of
{lean}`U` in {lean}`L`. -/
theorem preimage_polar_image_precomp_polar (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x) (U : Set L) :
    evalInductive hι hinj hcover ⁻¹' StrongDual.polar 𝕜 (precomp ι hι '' StrongDual.polar 𝕜 U) =
      (topDualPairing 𝕜 L).polar (StrongDual.polar 𝕜 U) := by
  ext x
  simp [StrongDual.mem_polar_iff, LinearMap.polar_mem_iff]

end

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- *Explicit bipolar comparison for {name}`evalInductive`.* For a nonempty absolutely convex subset
{lean}`U` of a locally convex space {lean}`L` over $`\mathbb{R}` or $`\mathbb{C}`, pulling back the
strong polar of {lean}`precomp ι hι '' StrongDual.polar 𝕜 U` along {name}`evalInductive` gives
{lean}`_root_.closure U`. -/
theorem preimage_polar_image_precomp_polar_eq_closure
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L]
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    {U : Set L} (hU : AbsConvex 𝕜 U) (hne : U.Nonempty) :
    evalInductive hι hinj hcover ⁻¹' StrongDual.polar 𝕜 (precomp ι hι '' StrongDual.polar 𝕜 U) =
      _root_.closure U := by
  rw [preimage_polar_image_precomp_polar, hU.bipolar_eq_closure hne]

end RCLike

end PolarComparison

section EvaluationIsomorphism

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- *Inverse continuity of {name}`evalInductive` at $`0`.* In any locally convex space {lean}`L`
over $`\mathbb{R}` or $`\mathbb{C}` with compatible injective covering continuous linear maps
{lean}`(ι : ∀ n, B n →L[𝕜] L)`, the pullback of {lean}`𝓝 0` along {name}`evalInductive` is finer
than or equal to {lean}`𝓝 (0 : L)`. -/
theorem comap_evalInductive_le_nhds_zero
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L]
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x) :
    Filter.comap (evalInductive hι hinj hcover) (𝓝 0) ≤ 𝓝 (0 : L) :=
  comap_le_nhds_zero_of_forall_apply_eq (evalInductive_apply_precomp hι hinj hcover)

/-- If {name}`evalInductive` is continuous on a locally convex space {lean}`L` over $`\mathbb{R}` or
$`\mathbb{C}`, then it is inducing. -/
theorem isInducing_evalInductive_of_continuous
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L]
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    IsInducing (evalInductive hι hinj hcover) :=
  isInducing_of_forall_apply_eq_of_continuous (evalInductive_apply_precomp hι hinj hcover) hcont

end RCLike

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- *Forward continuity from the final locally convex topology.* Over a nontrivially normed
$`\mathbb{R}`-algebra {lean}`𝕜`, whenever the topology of {lean}`L` is at least as fine as the final
locally convex topology of the maps $`\iota n`, the glued evaluation map {name}`evalInductive` is
continuous into {lean}`StrongDual 𝕜 (dualProjectiveLimit T)`. -/
theorem continuous_evalInductive_of_le_finalLocallyConvexTopology
    [NormedAlgebra ℝ 𝕜] [∀ n, Module ℝ (B n)] [∀ n, IsScalarTower ℝ 𝕜 (B n)]
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hle : ‹TopologicalSpace L› ≤
      finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    Continuous (evalInductive hι hinj hcover) := by
  have : ContinuousSMul ℝ (StrongDual 𝕜 (dualProjectiveLimit T)) :=
    IsScalarTower.continuousSMul 𝕜
  have hcont₀ := (FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) (evalInductive hι hinj hcover)).2 fun n ↦
      (eval T n).continuous.congr fun z ↦ (evalInductive_ι hι hinj hcover n z).symm
  exact continuous_iff_le_induced.2 (hle.trans (continuous_iff_le_induced.1 hcont₀))

/-- If {name}`evalInductive` is continuous, then every linear functional on {lean}`L` whose
composites with all stage maps $`\iota n` are continuous is itself continuous on {lean}`L`. -/
theorem continuous_of_continuous_evalInductive_of_continuous_comp
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover))
    (ψ : L →ₗ[𝕜] 𝕜) (hψ : ∀ n, Continuous (ψ ∘ ι n)) :
    Continuous ψ := by
  let f : dualProjectiveLimit T :=
    ⟨fun n ↦ ⟨ψ.comp (ι n).toLinearMap, hψ n⟩, mem_dualProjectiveLimit.2 fun n ↦ by
      ext z
      exact congrArg ψ (congr($(hι n) z))⟩
  refine ((continuous_eval_const f).comp hcont).congr fun x ↦ ?_
  obtain ⟨n, z, rfl⟩ := hcover x
  simp [f]

/-- *Forward continuity from stagewise-tested seminorms.* On a topological additive group {lean}`L`,
if every {lean}`𝕜`-seminorm on {lean}`L` whose composites with all stage maps $`\iota n` are
continuous is itself continuous, then the glued evaluation map {name}`evalInductive` is continuous:
on a bounded subset $`Q` of {lean}`dualProjectiveLimit T`, each coordinate projection is
norm-bounded, so the supremum seminorm over $`Q` is bounded on every stage $`B n` and therefore
continuous on {lean}`L`. -/
theorem continuous_evalInductive_of_continuous_comp_seminorm [IsTopologicalAddGroup L]
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hsem : ∀ q : Seminorm 𝕜 L, (∀ n, Continuous (q ∘ ι n)) → Continuous q) :
    Continuous (evalInductive hι hinj hcover) := by
  refine continuous_of_continuousAt_zero (evalInductive hι hinj hcover).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  refine ((ContinuousLinearMap.hasBasis_nhds_zero_of_basis (σ := RingHom.id 𝕜)
    nhds_basis_ball).tendsto_right_iff).2 fun ⟨Q, ε⟩ ⟨hQ, hε⟩ ↦ ?_
  set p : Q → Seminorm 𝕜 L := fun f ↦ (normSeminorm 𝕜 𝕜).comp
    ((applyₗ 𝕜 (RingHom.id 𝕜) f.val).toLinearMap ∘ₗ evalInductive hι hinj hcover)
  have hp_apply (f : Q) (x : L) : p f x = ‖evalInductive hι hinj hcover x f.val‖ := by
    simp [p]
  have hstage (n : ℕ) : ∃ C : ℝ≥0, ∀ f : Q, ∀ z : B n, p f (ι n z) ≤ C * ‖z‖ := by
    obtain ⟨C, hC⟩ := dualProjectiveLimit.isVonNBounded_iff.mp hQ n
    refine ⟨C.toNNReal, fun f z ↦ ?_⟩
    have hfC : ‖(f.val : ∀ k, StrongDual 𝕜 (B k)) n‖ ≤ C.toNNReal :=
      (hC f.val f.property).trans (Real.le_coe_toNNReal C)
    rw [hp_apply, evalInductive_ι, eval_apply]
    exact (le_opNorm _ z).trans (mul_le_mul_of_nonneg_right hfC (norm_nonneg z))
  have hbdd : BddAbove (Set.range p) := Seminorm.bddAbove_range_iff.2 fun x ↦ by
    obtain ⟨n, z, rfl⟩ := hcover x
    obtain ⟨C, hC⟩ := hstage n
    exact ⟨C * ‖z‖, by rintro _ ⟨f, rfl⟩; exact hC f z⟩
  have hp : Continuous ⇑(⨆ f, p f : Seminorm 𝕜 L) := hsem (⨆ f, p f) fun n ↦ by
    obtain ⟨C, hC⟩ := hstage n
    exact Seminorm.continuous_of_le (p := (⨆ f, p f).comp (ι n).toLinearMap)
      (q := C • normSeminorm 𝕜 (B n)) (continuous_const.mul continuous_norm) fun z ↦ by
      rw [Seminorm.comp_apply, Seminorm.coe_iSup_eq hbdd, iSup_apply]
      simpa [NNReal.smul_def] using Real.iSup_le (fun f ↦ hC f z) (by positivity)
  filter_upwards [(⨆ f, p f).ball_mem_nhds hp hε] with x hx f hf
  rw [Seminorm.mem_ball_zero] at hx
  simpa [mem_ball_zero_iff, hp_apply] using
    (Seminorm.le_def.1 (le_ciSup hbdd ⟨f, hf⟩) x).trans_lt hx

end

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- Auxiliary helper identifying {name}`finalLocallyConvexTopology` with the topology induced by
{name}`evalInductive` on a fresh module {lean}`L₀` carrying no prior {name}`TopologicalSpace`
instance. -/
private theorem eq_induced_finalLocallyConvexTopology
    [∀ n, Module ℝ (B n)] [∀ n, IsScalarTower ℝ 𝕜 (B n)]
    {L₀ : Type*} [AddCommGroup L₀] [Module 𝕜 L₀] [Module ℝ L₀] [IsScalarTower ℝ 𝕜 L₀]
    (ιₗ : ∀ n, B n →ₗ[𝕜] L₀) (hι : ∀ n, (ιₗ (n + 1)).comp (T n).toLinearMap = ιₗ n)
    (hinj : ∀ n, Function.Injective (ιₗ n)) (hcover : ∀ x : L₀, ∃ n, ∃ y, ιₗ n y = x) :
    ∃ ev : L₀ → StrongDual 𝕜 (dualProjectiveLimit T),
      (∀ n z, ev (ιₗ n z) = eval T n z) ∧
      finalLocallyConvexTopology (fun n ↦ (ιₗ n).restrictScalars ℝ) =
        TopologicalSpace.induced ev inferInstance := by
  let f : ∀ n, B n →ₗ[ℝ] L₀ := fun n ↦ (ιₗ n).restrictScalars ℝ
  let _ : TopologicalSpace L₀ := finalLocallyConvexTopology f
  let _ : ContinuousSMul 𝕜 L₀ :=
    FinalLocallyConvexTopology.continuousSMul f fun n ↦ (ιₗ n).map_smul
  let ι₀ : ∀ n, B n →L[𝕜] L₀ := fun n ↦ ⟨ιₗ n, FinalLocallyConvexTopology.continuous f n⟩
  have hι₀ : ∀ n, (ι₀ (n + 1)).comp (T n) = ι₀ n := fun n ↦ by
    ext z
    exact congr($(hι n) z)
  have hcont₀ : Continuous (evalInductive hι₀ hinj hcover) :=
    continuous_evalInductive_of_le_finalLocallyConvexTopology hι₀ hinj hcover le_rfl
  exact ⟨evalInductive hι₀ hinj hcover, evalInductive_ι hι₀ hinj hcover,
    (isInducing_evalInductive_of_continuous hι₀ hinj hcover hcont₀).eq_induced⟩

/-- On a locally convex space {lean}`L` over $`\mathbb{R}` or $`\mathbb{C}` with compatible
injective covering continuous linear maps {lean}`(ι : ∀ n, B n →L[𝕜] L)`, continuity of
{name}`evalInductive` forces the topology of {lean}`L` to equal the final locally convex topology of
the maps $`\iota n`.
-/
theorem finalLocallyConvexTopology_eq_of_continuous_evalInductive
    [∀ n, Module ℝ (B n)] [∀ n, IsScalarTower ℝ 𝕜 (B n)]
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L]
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    finalLocallyConvexTopology (fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) =
      ‹TopologicalSpace L› := by
  obtain ⟨ev, hev, ht₀⟩ := eq_induced_finalLocallyConvexTopology (fun n ↦ (ι n).toLinearMap)
    (fun n ↦ congrArg ContinuousLinearMap.toLinearMap (hι n)) hinj hcover
  have heq : ev = evalInductive hι hinj hcover := funext fun x ↦ by
    obtain ⟨n, z, rfl⟩ := hcover x
    exact (hev n z).trans (evalInductive_ι hι hinj hcover n z).symm
  rw [ht₀, heq, ← (isInducing_evalInductive_of_continuous hι hinj hcover hcont).eq_induced]

/-- *Canonical evaluation isomorphism onto the strong dual of {lean}`dualProjectiveLimit T`.* Let
{lean}`L` be a $`T_1` locally convex space over $`\mathbb{R}` or $`\mathbb{C}`, covered by
compatible injective continuous linear maps {lean}`(ι : ∀ n, B n →L[𝕜] L)` from normed spaces with
weakly compact bonding maps $`T n`. Whenever {name}`evalInductive` is continuous — in particular
when {lean}`L` carries the final locally convex topology of the $`\iota n` — it is a topological
linear isomorphism {lean}`L ≃L[𝕜] StrongDual 𝕜 (dualProjectiveLimit T)`.
-/
def evalEquiv [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    L ≃L[𝕜] StrongDual 𝕜 (dualProjectiveLimit T) :=
  strongDualEquivOfForallApplyEq (evalInductive_apply_precomp hι hinj hcover) hcont
    (evalInductive_surjective hT hι hinj hcover)

@[simp]
theorem coe_evalEquiv [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L]
    [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    ⇑(evalEquiv hT hι hinj hcover hcont) = evalInductive hι hinj hcover :=
  coe_strongDualEquivOfForallApplyEq _ _ _

@[simp]
theorem toLinearMap_evalEquiv [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L]
    [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    (evalEquiv hT hι hinj hcover hcont).toLinearMap = evalInductive hι hinj hcover :=
  toLinearMap_strongDualEquivOfForallApplyEq _ _ _

@[simp]
theorem evalEquiv_ι [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L]
    [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) (n : ℕ) (z : B n) :
    evalEquiv hT hι hinj hcover hcont (ι n z) = eval T n z := by
  simp

@[simp]
theorem evalEquiv_symm_eval [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L]
    [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) (n : ℕ) (z : B n) :
    (evalEquiv hT hι hinj hcover hcont).symm (eval T n z) = ι n z :=
  (evalEquiv hT hι hinj hcover hcont).symm_apply_eq.2
    (evalEquiv_ι hT hι hinj hcover hcont n z).symm

/-- Precomposition {name}`strongDualEquiv` followed by canonical bidual evaluation
{name}`dualProjectiveLimit.bidualEquiv` on {lean}`dualProjectiveLimit T` agrees with the inverse
strong transpose {name (full := ContinuousLinearEquiv.arrowCongr)}`arrowCongr` of {name}`evalEquiv`.
-/
theorem strongDualEquiv_trans_bidualEquiv [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    (strongDualEquiv hT hι hinj hcover
      (continuous_of_continuous_evalInductive_of_continuous_comp hι hinj hcover hcont)).trans
      (dualProjectiveLimit.bidualEquiv hT) =
    (evalEquiv hT hι hinj hcover hcont).arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜) := by
  let a := strongDualEquiv hT hι hinj hcover
    (continuous_of_continuous_evalInductive_of_continuous_comp hι hinj hcover hcont)
  let b := evalEquiv hT hι hinj hcover hcont
  have hbidual : dualProjectiveLimit.bidualEquiv hT =
      ContinuousLinearEquiv.bidualEquivOfDualEquiv b.symm a.symm := by
    ext f φ
    obtain ⟨x, rfl⟩ := b.surjective φ
    obtain ⟨n, z, rfl⟩ := hcover x
    simp [ContinuousLinearEquiv.bidualEquivOfDualEquiv_eq_trans, a, b]
  rw [hbidual]
  exact a.trans_bidualEquivOfDualEquiv b

/-- *Completeness of compact inductive limits.* Let {lean}`L` be a locally convex uniform additive
group over $`\mathbb{R}` or $`\mathbb{C}`, covered by compatible injective continuous linear maps
{lean}`(ι : ∀ n, B n →L[𝕜] L)` with weakly compact bonding maps $`T n`. If {name}`evalInductive` is
continuous — in particular if {lean}`L` carries the final locally convex topology — then {lean}`L`
is complete with respect to its additive uniformity. -/
theorem completeSpace_of_continuous_evalInductive {L : Type*} [AddCommGroup L] [Module 𝕜 L]
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [UniformSpace L] [IsUniformAddGroup L]
    [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] {ι : ∀ n, B n →L[𝕜] L}
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    CompleteSpace L :=
  ((AddMonoidHom.isUniformInducing_of_isInducing
    (isInducing_evalInductive_of_continuous hι hinj hcover hcont)).completeSpace_congr
    (evalInductive_surjective hT hι hinj hcover)).mpr inferInstance

/-- *Strong reflexivity of compact inductive limits.* When {lean}`L` is a $`T_1` locally convex
space over $`\mathbb{R}` or $`\mathbb{C}` covered by compatible injective continuous linear maps
with weakly compact bonding maps and {name}`evalInductive` is continuous, canonical bidual
evaluation yields a topological linear isomorphism from {lean}`L` onto its strong bidual
{lean}`StrongDual 𝕜 (StrongDual 𝕜 L)`, factoring as {name}`evalEquiv` followed by
{name}`ContinuousLinearEquiv.arrowCongr` applied to the inverse ({name}`ContinuousLinearEquiv.symm`)
of {forward}`TauCeti.dualProjectiveLimit.strongDualEquiv` and the identity
{name}`ContinuousLinearEquiv.refl` of 𝕜. -/
def inductiveBidualEquiv [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L]
    [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    L ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 L) :=
  ContinuousLinearEquiv.bidualEquivOfDualEquiv
    (strongDualEquiv hT hι hinj hcover
      (continuous_of_continuous_evalInductive_of_continuous_comp hι hinj hcover hcont))
    (evalEquiv hT hι hinj hcover hcont)

/-- {name}`inductiveBidualEquiv` factors as {name}`evalEquiv` followed by the strong transpose of
{name}`strongDualEquiv`. -/
theorem inductiveBidualEquiv_eq_trans [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    inductiveBidualEquiv hT hι hinj hcover hcont =
      (evalEquiv hT hι hinj hcover hcont).trans
        ((strongDualEquiv hT hι hinj hcover
          (continuous_of_continuous_evalInductive_of_continuous_comp hι hinj hcover
            hcont)).symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)) :=
  ContinuousLinearEquiv.bidualEquivOfDualEquiv_eq_trans _ _

/-- {name}`inductiveBidualEquiv` agrees pointwise with canonical evaluation, sending $`x : L` and
{lean}`ℓ : StrongDual 𝕜 L` to {lean}`ℓ x`. -/
@[simp]
theorem inductiveBidualEquiv_apply_apply [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) (x : L) (ℓ : StrongDual 𝕜 L) :
    inductiveBidualEquiv hT hι hinj hcover hcont x ℓ = ℓ x :=
  ContinuousLinearEquiv.bidualEquivOfDualEquiv_apply_apply _ _
    (fun x ℓ ↦ by simp [evalInductive_apply_precomp]) x ℓ

/-- The underlying linear map of {name}`inductiveBidualEquiv` is the canonical bidual evaluation
{name}`ContinuousLinearMap.applyₗ` over 𝕜 with {name}`RingHom.id` 𝕜. -/
@[simp]
theorem toLinearMap_inductiveBidualEquiv [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    (inductiveBidualEquiv hT hι hinj hcover hcont).toLinearMap =
      ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :=
  ContinuousLinearEquiv.toLinearMap_bidualEquivOfDualEquiv _ _
    (fun x ℓ ↦ by simp [evalInductive_apply_precomp])

/-- The inverse of the strong transpose of {name}`inductiveBidualEquiv` is the canonical
strong-bidual evaluation map of {lean}`StrongDual 𝕜 L`. -/
@[simp]
theorem toLinearMap_inductiveBidualEquiv_arrowCongr_refl [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover)) :
    ((inductiveBidualEquiv hT hι hinj hcover hcont).arrowCongr (.refl 𝕜 𝕜)).toLinearMap =
      ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :=
  (inductiveBidualEquiv hT hι hinj hcover hcont).toLinearMap_arrowCongr_refl_of_forall_apply_eq
    (inductiveBidualEquiv_apply_apply hT hι hinj hcover hcont)

/-- *Naturality of {name}`inductiveBidualEquiv` for continuous linear maps.* Any continuous linear
map {lean}`u : L →L[𝕜] L'` between compact inductive limits is intertwined with its double strong
transpose $`\operatorname{precomp}(\mathbb{k}, \operatorname{precomp}(\mathbb{k}, u))` by
{name}`inductiveBidualEquiv`. -/
theorem precomp_precomp_comp_inductiveBidualEquiv
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L] [T1Space L]
    (hT : ∀ n, (T n).IsWeaklyCompact) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hcont : Continuous (evalInductive hι hinj hcover))
    {B' : ℕ → Type*} [∀ n, NormedAddCommGroup (B' n)] [∀ n, NormedSpace 𝕜 (B' n)]
    {T' : ∀ n, B' n →L[𝕜] B' (n + 1)} {L' : Type*} [AddCommGroup L'] [Module 𝕜 L']
    [Module ℝ L'] [IsScalarTower ℝ 𝕜 L'] [TopologicalSpace L'] [IsTopologicalAddGroup L']
    [ContinuousSMul 𝕜 L'] [LocallyConvexSpace ℝ L'] [T1Space L'] {ι' : ∀ n, B' n →L[𝕜] L'}
    (hT' : ∀ n, (T' n).IsWeaklyCompact) (hι' : ∀ n, (ι' (n + 1)).comp (T' n) = ι' n)
    (hinj' : ∀ n, Function.Injective (ι' n)) (hcover' : ∀ x : L', ∃ n, ∃ y, ι' n y = x)
    (hcont' : Continuous (evalInductive hι' hinj' hcover'))
    (u : L →L[𝕜] L') :
    (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 u)).comp
        (inductiveBidualEquiv hT hι hinj hcover hcont).toContinuousLinearMap =
      (inductiveBidualEquiv hT' hι' hinj' hcover' hcont').toContinuousLinearMap.comp u :=
  u.precomp_precomp_comp_of_forall_apply_eq
    (inductiveBidualEquiv_apply_apply hT hι hinj hcover hcont)
    (inductiveBidualEquiv_apply_apply hT' hι' hinj' hcover' hcont')

end RCLike

end EvaluationIsomorphism

end dualProjectiveLimit

end TauCeti
