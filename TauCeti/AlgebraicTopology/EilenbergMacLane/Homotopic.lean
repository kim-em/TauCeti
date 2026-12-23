/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.Topology.Homotopy.Homotopic.Rel

import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.CWComplex.Classical.Zero
import TauCeti.Topology.Homotopy.Extension.Basepoint
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps from a CW complex into a space without higher homotopy

Let $`Y` be a space whose homotopy groups $`\pi_n(Y, y)` vanish for $`n \ge 2` at every point $`y`,
such as a $`K(H, 1)`. A map from a CW complex into $`Y` is determined up to homotopy by what it does
on the $`1`-skeleton up to homotopy: two maps $`f g : C \to Y` out of a relative CW complex
$`(C, D)` that, on every path in $`C` between points of the $`0`-skeleton, agree up to homotopy
relative to the endpoints, are homotopic relative to the $`0`-skeleton
({forward}`TauCeti.homotopicRel_skeletonLT_one_of_forall_homotopicRel`). For a relative CW complex
whose relative $`0`-skeleton is a single point $`x_0`, this says that pointed maps inducing the same
homomorphism of fundamental groups are homotopic relative to $`\{x_0\}`
({forward}`TauCeti.homotopicRel_singleton_of_mapOfEq_eq`).

More generally, for any path-connected Hausdorff CW complex $`(C, x_0)` — with arbitrary
$`0`-skeleton and arbitrary base point $`x_0` — and any target $`(Y, y_0)` with $`\pi_n(Y, y_0) = 0`
for $`n \ge 2` (only at $`y_0`, without requiring $`Y` to be path connected), pointed maps
$`f, g : (C, x_0) \to (Y, y_0)` are homotopic relative to $`\{x_0\}` if and only if they induce the
same homomorphism from $`\pi_1(C, x_0)` to $`\pi_1(Y, y_0)`
({forward}`TauCeti.homotopicRel_of_mapOfEq_eq`,
{forward}`TauCeti.homotopicRel_singleton_iff_mapOfEq_eq`). This is the uniqueness half of Hatcher's
Proposition 1B.9 in full generality. Changing base point along a path at $`x_0` then characterizes
free homotopy: unbased maps $`f, g : C \to Y` out of a path-connected Hausdorff CW complex are
freely homotopic if and only if their induced homomorphisms on $`\pi_1` are intertwined by basepoint
change along some path from $`f x_0` to $`g x_0`
({forward}`TauCeti.homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath`).

The proof reads a homotopy from $`f` to $`g` relative to a set $`A` as a deformation, relative to
$`A`, of the map $`(f, g) : C \to Y \times Y` into the diagonal. Since the diagonal
$`\Delta \subseteq Y \times Y` is a retract of $`Y \times Y` and $`\pi_n(Y \times Y)` vanishes for
$`n \ge 2`, the exact sequence of the pair shows that the relative homotopy sets
$`\pi_n(Y \times Y, \Delta)` vanish for $`n \ge 2`
({forward}`TauCeti.subsingleton_relHomotopyGroup_diagonal`). So the compression lemma deforms
$`(f, g)` into $`\Delta` relative to $`D` as soon as $`(C, D)` has no cells of dimension $`0` or
$`1` and $`f = g` on $`D` ({forward}`TauCeti.homotopicRel_base_of_isEmpty_cell`). In general the
hypothesis on paths first lets one homotope $`f`, relative to the $`0`-skeleton, to agree with $`g`
on every $`1`-cell, and the compression lemma then applies to $`C` relative to its $`1`-skeleton
({name}`Topology.RelCWComplex.Subcomplex.relCWComplex`), which has no cells of dimension below $`2`.

For an arbitrary $`0`-cell $`v_0`, choose a path $`\alpha v` from $`v_0` to every $`0`-cell $`v`,
constant at $`v_0`. The paths $`(g \circ \alpha v)^{-1} \cdot (f \circ \alpha v)` from $`g(v)` to
$`f(v)` form a homotopy on the $`0`-skeleton, which is discrete, and the homotopy extension property
of the $`0`-skeleton extends it to a homotopy, stationary at $`v_0`, from $`g` to a map $`f'` that
agrees with $`f` on the $`0`-skeleton. The square of this homotopy over a path $`p` from a $`0`-cell
$`a` to a $`0`-cell $`b` shows that $`f' \circ p` is homotopic to
$`(f \circ \alpha a)^{-1} \cdot g \circ (\alpha a \cdot p \cdot (\alpha b)^{-1}) \cdot (f \circ \alpha b)`
relative to the endpoints, which is homotopic to $`f \circ p` because $`f` and $`g` agree on loops
at $`v_0`. For an arbitrary base point $`x_0`, transporting to a $`0`-cell $`v_0` along a path
$`\delta` yields a homotopy whose trace loop at $`x_0` is nullhomotopic by trace naturality along
$`\delta`, and {name}`TauCeti.HasHomotopyExtensionProperty.homotopicRel_singleton_of_homotopic_refl`
makes the homotopy stationary at $`x_0`. Corestricting to $`\operatorname{pathComponent}(y_0)`
eliminates higher-homotopy assumptions outside the base point's path component.

## Main results

* {forward}`TauCeti.subsingleton_relHomotopyGroup_diagonal`: the relative homotopy sets of the
  diagonal in $`Y \times Y` vanish from degree $`2` on.
* {forward}`TauCeti.homotopicRel_base_of_isEmpty_cell`: maps agreeing on the base of a relative CW
  complex without cells of dimension $`0` and $`1` are homotopic relative to the base.
* {forward}`TauCeti.homotopicRel_skeletonLT_one_of_forall_homotopicRel`: maps agreeing up to
  homotopy on paths between points of the $`0`-skeleton are homotopic relative to the $`0`-skeleton.
* {forward}`TauCeti.homotopicRel_singleton_of_mapOfEq_eq`: pointed uniqueness for a relative CW
  complex whose relative $`0`-skeleton is $`\{x_0\}`.
* {forward}`TauCeti.homotopicRel_of_mapOfEq_eq`,
  {forward}`TauCeti.homotopicRel_singleton_iff_mapOfEq_eq`,
  {forward}`TauCeti.homotopicRel_of_mapOfEq_eq_of_cwComplex`,
  {forward}`TauCeti.homotopicRel_singleton_iff_mapOfEq_eq_of_cwComplex`: *pointed maps from any
  path-connected Hausdorff CW complex into a space with $`\pi_n(Y, y_0) = 0` ($`n \ge 2`) are
  determined, up to homotopy relative to $`\{x_0\}`, by the homomorphism they induce on $`\pi_1`.*
* {forward}`TauCeti.homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath`,
  {forward}`TauCeti.homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath_of_cwComplex`: *unbased
  maps out of a path-connected Hausdorff CW complex into a space with $`\pi_n(Y, g x_0) = 0`
  ($`n \ge 2`) are freely homotopic if and only if their induced maps on $`\pi_1` agree up to
  basepoint change along a path.*

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.B, Proposition 1B.9, and Section 4.1, Lemma 4.6 (the compression lemma).
-/

public section

noncomputable section

universe u v

open Metric Set Topology Topology.RelCWComplex
open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {Y : Type v} [TopologicalSpace Y]

/-- If the homotopy groups of {lean}`Y` vanish from degree $`2` on, at every point, then so do the
relative homotopy sets $`\pi_{n+2}(Y \times Y, \Delta, b)` of the diagonal
$`\Delta \subseteq Y \times Y`, at every point {lean}`b` of the diagonal. -/
theorem subsingleton_relHomotopyGroup_diagonal
    (hY : ∀ (y : Y) (n : ℕ), Subsingleton (π_ (n + 2) Y y)) (n : ℕ) (b : diagonal Y) :
    Subsingleton (RelHomotopyGroup (Fin (n + 1))
      ⟨TopPair.ofSubset (X := TopCat.of (Y × Y)) (diagonal Y), b⟩) := by
  -- The diagonal is a retract of `Y × Y`, so its inclusion is injective on homotopy groups.
  let r : C(Y × Y, diagonal Y) := ⟨fun p ↦ ⟨(p.1, p.1), rfl⟩, by fun_prop⟩
  have hr : r (b : Y × Y) = b := Subtype.ext (Prod.ext rfl b.property)
  have hrι : r.comp (ContinuousMap.subtypeVal (diagonal Y)) = ContinuousMap.id _ := by
    ext ⟨p, hp⟩
    · simp [r]
    · simpa [r] using hp
  -- `π_{n+2}(Y × Y, b)` is the product of two homotopy groups of `Y`.
  have hY' (y : Y) : Subsingleton (HomotopyGroup (Option (Fin (n + 1))) Y y) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv (n + 1))).subsingleton_congr.1 (hY y n)
  have hYY : Subsingleton (HomotopyGroup (Option (Fin (n + 1))) (Y × Y) (b : Y × Y)) :=
    (HomotopyGroup.prodEquiv (b : Y × Y).1 (b : Y × Y).2).subsingleton_congr.2 inferInstance
  -- The absolute group of the pair is `π_{n+2}(Y × Y, b)` up to unfolding `TopPair.ofSubset`, so
  -- `hYY` is passed explicitly rather than found by instance search.
  exact RelHomotopyGroup.subsingleton_of_injective_of_surjective
    (Function.LeftInverse.injective (g := HomotopyGroup.map r hr)
      (HomotopyGroup.map_map_of_comp_eq_id r _ rfl hr hrι))
    (@Function.surjective_to_subsingleton _ _ _ hYY _)

section RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- Let $`(C, D)` be a relative CW complex without cells of dimension $`0` and $`1`, and let
{lean}`Y` be a space whose homotopy groups vanish from degree $`2` on, at every point. Then two maps
$`C \to Y` that agree on {lean}`D` are homotopic relative to {lean}`D`. -/
theorem homotopicRel_base_of_isEmpty_cell (h₀ : IsEmpty (cell C 0)) (h₁ : IsEmpty (cell C 1))
    (hY : ∀ (y : Y) (n : ℕ), Subsingleton (π_ (n + 2) Y y)) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ D → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ D} := by
  -- Deform `(f, g)` into the diagonal relative to `D`, and project to either factor.
  obtain ⟨G, hG, hGΔ⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (Y := TopCat.of (Y × Y)) (B := diagonal Y) (fun h ↦ (h₀.false h.some).elim)
    (fun n hn b ↦ by
      rcases n with _ | n
      · exact (h₁.false hn.some).elim
      · exact subsingleton_relHomotopyGroup_diagonal hY n b)
    (f.prodMk g) fun x hx ↦ hfg x hx
  have hG' : ContinuousMap.fst.comp G = ContinuousMap.snd.comp G := by
    ext x
    exact hGΔ ⟨x, rfl⟩
  have h₁ := hG.comp_continuousMap ContinuousMap.fst
  have h₂ := hG.comp_continuousMap ContinuousMap.snd
  have hf : ContinuousMap.fst.comp (f.prodMk g) = f := by ext; simp
  have hg : ContinuousMap.snd.comp (f.prodMk g) = g := by ext; simp
  rw [hf, hG'] at h₁
  rw [hg] at h₂
  exact h₁.trans h₂.symm

/-- Let $`(C, D)` be a relative CW complex, and let {lean}`Y` be a space whose homotopy groups
vanish from degree $`2` on, at every point. Let $`f g : C \to Y` be such that, for every path
$`\gamma` in {lean}`C` between points of the $`0`-skeleton {lean}`skeletonLT C 1`, the paths
$`f \circ \gamma` and $`g \circ \gamma` are homotopic relative to their endpoints. Then {lean}`f`
and {lean}`g` are homotopic relative to the $`0`-skeleton. -/
theorem homotopicRel_skeletonLT_one_of_forall_homotopicRel
    (hY : ∀ (y : Y) (n : ℕ), Subsingleton (π_ (n + 2) Y y)) {f g : C(C, Y)}
    (hfg : ∀ γ : C(I, C), (γ 0 : X) ∈ skeletonLT C 1 → (γ 1 : X) ∈ skeletonLT C 1 →
      (f.comp γ).HomotopicRel (g.comp γ) {0, 1}) :
    f.HomotopicRel g {x : C | (x : X) ∈ skeletonLT C 1} := by
  -- The interval as the closed unit ball of `Fin 1 → ℝ`, by `t ↦ 2 * t - 1`.
  let e : I ≃ₜ closedBall (0 : Fin 1 → ℝ) 1 :=
    (Homeomorph.funUnique (Fin 1) I).symm.trans (cubeHomeomorphClosedBall (Fin 1))
  have he (t : I) : (e t : Fin 1 → ℝ) ∈ sphere 0 1 ↔ t = 0 ∨ t = 1 := by
    rw [mem_sphere_zero_iff_norm, Homeomorph.trans_apply, norm_cubeHomeomorphClosedBall_eq_one_iff]
    simp [Cube.boundary]
  -- Through the characteristic map, each `1`-cell is a path between points of the `0`-skeleton.
  have hcell (j : cell C 1) : (f.comp (cellMap j)).HomotopicRel (g.comp (cellMap j))
      {y | (y : Fin 1 → ℝ) ∈ sphere 0 1} := by
    have hγ (t : I) (ht : t = 0 ∨ t = 1) : ((cellMap j (e t) : C) : X) ∈ skeletonLT C 1 :=
      cellFrontier_subset_skeletonLT 1 j
        ⟨e t, (he t).2 ht, (coe_cellMap_apply j _).symm⟩
    have h := (hfg ((cellMap j).comp e.toContinuousMap) (hγ 0 (Or.inl rfl))
      (hγ 1 (Or.inr rfl))).precomp
      e.symm.toContinuousMap
    have hΦ : ((cellMap j).comp e.toContinuousMap).comp
        e.symm.toContinuousMap = cellMap j := by
      ext y
      simp
    simp only [ContinuousMap.comp_assoc, hΦ] at h
    refine h.mono fun y hy ↦ (he _).1 ?_
    simpa using hy
  -- Homotope `f`, relative to the `0`-skeleton, to agree with `g` on every `1`-cell.
  obtain ⟨f₁, hff₁, hf₁⟩ := exists_homotopicRel_cellMap 1 f (fun j ↦ g.comp (cellMap j)) hcell
  -- `f₁` agrees with `g` on the `1`-skeleton, and `C` has no cells of dimension `0` or `1`
  -- relative to its `1`-skeleton.
  let E := skeletonLT C 2
  have hf₁g : ∀ x : C, (x : X) ∈ E → f₁ x = g x := by
    have h : MapsTo (f₁.prodMk g) {x : C | (x : X) ∈ skeletonLT C ((1 + 1 : ℕ) : ℕ∞)}
        (diagonal Y) := by
      refine mapsTo_skeletonLT_succ_iff.2 ⟨fun x hx ↦ ?_, fun j y ↦ hf₁ j y⟩
      simp only [mem_diagonal_iff, ContinuousMap.prod_eval]
      rw [← hff₁.fst_eq_snd hx]
      exact (hfg (.const I x) hx hx).fst_eq_snd (Or.inl rfl)
    exact fun x hx ↦ h hx
  have hE (n : ℕ) (hn : n < 2) : IsEmpty (@cell X _ C E E.relCWComplex n) := by
    refine ⟨fun i ↦ (E.relCWComplexCellEquiv n i).property ?_⟩
    simp only [E, skeletonLT_I, mem_ofPred_eq]
    exact_mod_cast hn
  -- The structure relative to `E` is not an instance: `C` already carries one relative to `D`.
  have h := @homotopicRel_base_of_isEmpty_cell Y _ X _ _ C E E.relCWComplex (hE 0 two_pos)
    (hE 1 one_lt_two) hY f₁ g hf₁g
  exact hff₁.trans (h.mono fun x hx ↦ skeletonLT_mono (by norm_num) hx)

/-- *Maps out of a relative CW complex with a singleton relative $`0`-skeleton are determined by
their effect on $`\pi_1`.* Let $`(C, D)` be a relative CW complex whose relative $`0`-skeleton
{lean}`skeletonLT C 1` is a single point {lean}`x₀` (for an absolute CW complex with an arbitrary
$`0`-skeleton, see {forward}`TauCeti.homotopicRel_of_mapOfEq_eq`), and let {lean}`Y` be a space
whose homotopy groups vanish from degree $`2` on, at every point. Two maps $`C \to Y` sending
{lean}`x₀` to {lean}`y₀` and inducing the same homomorphism $`\pi_1(C, x_0) \to \pi_1(Y, y_0)` are
homotopic relative to {lean}`x₀`. -/
theorem homotopicRel_singleton_of_mapOfEq_eq
    (hY : ∀ (y : Y) (n : ℕ), Subsingleton (π_ (n + 2) Y y)) {x₀ : C}
    (hx₀ : {x : C | (x : X) ∈ skeletonLT C 1} = {x₀}) {f g : C(C, Y)} {y₀ : Y}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (hfg : FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg) :
    f.HomotopicRel g {x₀} := by
  rw [← hx₀]
  refine homotopicRel_skeletonLT_one_of_forall_homotopicRel hY fun γ h₀ h₁ ↦ ?_
  -- A path between points of the `0`-skeleton is a loop at `x₀`.
  have h₀' : γ 0 = x₀ := by
    rw [← mem_singleton_iff, ← hx₀]
    exact h₀
  have h₁' : γ 1 = x₀ := by
    rw [← mem_singleton_iff, ← hx₀]
    exact h₁
  let p : Path x₀ x₀ := ⟨γ, h₀', h₁'⟩
  have h := congrArg CategoryTheory.End.asHom <|
    DFunLike.congr_fun hfg (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  simp only [FundamentalGroup.mapOfEq_apply] at h
  -- A homotopy of paths is a homotopy relative to `{0, 1}` of the underlying maps `f ∘ γ` and
  -- `g ∘ γ`; the casts along `hf` and `hg` only change the endpoint proofs.
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact h
  exact ⟨H⟩

end RelCWComplex

section Vertex

/-! ### An arbitrary $`0`-cell as base point -/

open CategoryTheory

variable {Z : Type*} [TopologicalSpace Z]

/-- Let {lean}`α` be a path from {lean}`x₀` to {lean}`v`, and let {lean}`g x₀ = f x₀`. A path
{lean}`q` from {lean}`g v` running through the points of
$`(g \circ \alpha)^{-1} \cdot (f \circ \alpha)` has, in the fundamental groupoid, the class of that
composite, read along the equality of its end point with {lean}`f v`. -/
private theorem mk_eq_inv_comp_of_apply_eq {f g : C(Z, Y)} {x₀ v : Z} (hg : g x₀ = f x₀)
    (α : Path x₀ v) {y : Y} (q : Path (g v) y) (hy : y = f v)
    (hq : ∀ t, q t = ((α.map g.continuous).symm.trans ((α.map f.continuous).cast hg rfl)) t) :
    (Path.Homotopic.Quotient.mk q : FundamentalGroupoid.mk (g v) ⟶ FundamentalGroupoid.mk y) =
      inv (Path.Homotopic.Quotient.mk (α.map g.continuous) :
        FundamentalGroupoid.mk (g x₀) ⟶ FundamentalGroupoid.mk (g v)) ≫
      eqToHom congr(FundamentalGroupoid.mk $hg) ≫
      (Path.Homotopic.Quotient.mk (α.map f.continuous) :
        FundamentalGroupoid.mk (f x₀) ⟶ FundamentalGroupoid.mk (f v)) ≫
      eqToHom congr(FundamentalGroupoid.mk $(hy.symm)) := by
  subst hy
  obtain rfl := Path.ext (funext hq)
  rw [Path.Homotopic.Quotient.mk_trans, ← FundamentalGroupoid.comp_eq,
    Path.Homotopic.Quotient.mk_cast, ← FundamentalGroupoid.conj_eqToHom,
    Path.Homotopic.Quotient.mk_symm]
  simp only [eqToHom_refl, Category.comp_id, ← Groupoid.inv_eq_inv]
  -- The inverse in Mathlib's fundamental groupoid is defined as the reversal of path classes.
  rfl

/-- Let {lean}`G` be a homotopy from {lean}`g` to {lean}`f'`, and let {lean}`f` be a map with
{lean}`g x₀ = f x₀` inducing the same homomorphism as {lean}`g` on $`\pi_1(Z, x_0)`. If at the two
ends {lean}`a` and {lean}`b` of a path {lean}`p` the trace of {lean}`G` is the path
$`(g \circ \alpha)^{-1} \cdot (f \circ \alpha)` for a path $`\alpha` from {lean}`x₀`, then
$`f \circ p` and $`f' \circ p` are homotopic relative to their endpoints. -/
private theorem homotopicRel_comp_of_apply_eq_trans {f g f' : C(Z, Y)} {x₀ a b : Z}
    (hg : g x₀ = f x₀) (hfg : FundamentalGroup.mapOfEq f rfl = FundamentalGroup.mapOfEq g hg)
    (G : g.Homotopy f') (α₀ : Path x₀ a) (α₁ : Path x₀ b)
    (h₀ : ∀ t, G (t, a) = ((α₀.map g.continuous).symm.trans ((α₀.map f.continuous).cast hg rfl)) t)
    (h₁ : ∀ t, G (t, b) = ((α₁.map g.continuous).symm.trans ((α₁.map f.continuous).cast hg rfl)) t)
    (p : Path a b) :
    (f.comp p.toContinuousMap).HomotopicRel (f'.comp p.toContinuousMap) {0, 1} := by
  have ha : f' a = f a := by rw [← G.apply_one, h₀, Path.target]
  have hb : f' b = f b := by rw [← G.apply_one, h₁, Path.target]
  -- The square of `G` over `p`, solved for the image of `p` under `f'`.
  have hN := (FundamentalGroupoidFunctor.homotopicMapsNatIso G).naturality
    (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ _)
  simp only [FundamentalGroupoidFunctor.homotopicMapsNatIso_app, FundamentalGroupoid.map_map,
    ← Path.Homotopic.Quotient.mk_map] at hN
  have hN' : inv (X := FundamentalGroupoid.mk (g a)) (Y := FundamentalGroupoid.mk (f' a))
        (Path.Homotopic.Quotient.mk (G.evalAt a)) ≫
      (Path.Homotopic.Quotient.mk (p.map g.continuous) :
        FundamentalGroupoid.mk (g a) ⟶ FundamentalGroupoid.mk (g b)) ≫
      (Path.Homotopic.Quotient.mk (G.evalAt b) :
        FundamentalGroupoid.mk (g b) ⟶ FundamentalGroupoid.mk (f' b)) =
      (Path.Homotopic.Quotient.mk (p.map f'.continuous) :
        FundamentalGroupoid.mk (f' a) ⟶ FundamentalGroupoid.mk (f' b)) := by
    rw [IsIso.inv_comp_eq]
    exact hN
  have key : (Path.Homotopic.Quotient.mk (p.map f.continuous) :
        FundamentalGroupoid.mk (f a) ⟶ FundamentalGroupoid.mk (f b)) =
      eqToHom congr(FundamentalGroupoid.mk $(ha.symm)) ≫
      (Path.Homotopic.Quotient.mk (p.map f'.continuous) :
        FundamentalGroupoid.mk (f' a) ⟶ FundamentalGroupoid.mk (f' b)) ≫
      eqToHom congr(FundamentalGroupoid.mk $hb) := by
    have hL := FundamentalGroup.mk_map_comp_eq_of_mapOfEq_eq hg hfg α₀ p α₁
    simp only [Category.assoc] at hL
    rw [← hN', mk_eq_inv_comp_of_apply_eq hg α₀ _ ha h₀, mk_eq_inv_comp_of_apply_eq hg α₁ _ hb h₁]
    simp [← reassoc_of% hL]
  rw [FundamentalGroupoid.conj_eqToHom ha.symm hb.symm, ← Path.Homotopic.Quotient.mk_cast] at key
  -- A homotopy of paths is a homotopy relative to `{0, 1}` of the underlying maps.
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact key
  exact ⟨H⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Pointed uniqueness at a $`0`-cell {lean}`x₀`, when higher homotopy groups of {lean}`Y` vanish
everywhere. -/
private theorem homotopicRel_singleton_of_mapOfEq_eq_of_mem_skeletonLT [PathConnectedSpace C]
    (hY : ∀ (y : Y) (n : ℕ), Subsingleton (π_ (n + 2) Y y)) {x₀ : C}
    (hx₀ : (x₀ : X) ∈ skeletonLT C 1) {f g : C(C, Y)} {y₀ : Y}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (hfg : FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg) :
    f.HomotopicRel g {x₀} := by
  classical
  subst hf
  -- `A` is the `0`-skeleton, a discrete subspace with the homotopy extension property.
  let A : Set C := Subtype.val ⁻¹' (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X)
  have hA : HasHomotopyExtensionProperty A := hasHomotopyExtensionProperty_skeletonLT 1
  have : DiscreteTopology A := by
    let e : A → skeletonLT C ((1 : ℕ) : ℕ∞) := fun v ↦ ⟨v.val.val, v.property⟩
    have h : IsEmbedding ((Subtype.val : C → X) ∘ (Subtype.val : A → C)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (IsEmbedding.of_comp (f := e) (g := Subtype.val) (by fun_prop) continuous_subtypeVal
      h).discreteTopology
  have hx₀A : x₀ ∈ A := by simpa [A] using hx₀
  -- A path `α v` from `x₀` to every point `v`, constant at `x₀` itself, and the path
  -- `K v = (g ∘ α v)⁻¹ · (f ∘ α v)` from `g v` to `f v`, constant at `x₀`.
  let α (v : C) : Path x₀ v :=
    if h : v = x₀ then (Path.refl x₀).cast rfl h else PathConnectedSpace.somePath x₀ v
  let K (v : C) : Path (g v) (f v) :=
    ((α v).map g.continuous).symm.trans (((α v).map f.continuous).cast hg rfl)
  have hK₀ (t : I) : K x₀ t = g x₀ := by
    simp only [K, α, dite_true, Path.trans_apply]
    split_ifs <;> simp [hg]
  -- Extend the homotopy `v ↦ K v` on the `0`-skeleton to a homotopy `G` from `g` to `f'`; then
  -- `f'` agrees with `f` on the `0`-skeleton, and `G` is stationary at `x₀`.
  let H : (g.restrict A).Homotopy (f.restrict A) :=
    { toFun := fun p ↦ K p.2 p.1
      continuous_toFun := continuous_prod_of_discrete_right.2 fun v ↦ (K v).continuous
      map_zero_left := fun v ↦ (K v).source
      map_one_left := fun v ↦ (K v).target }
  obtain ⟨f', G, hG⟩ := hA.exists_homotopy_of_restrict hA.isClosed g H
  have hGK (v : C) (hv : v ∈ A) (t : I) : G (t, v) = K v t := hG t ⟨v, hv⟩
  have h₁ : g.HomotopicRel f' {x₀} :=
    ⟨{ toHomotopy := G, prop' := fun t x hx ↦ by
        obtain rfl : x = x₀ := hx
        exact (hGK x hx₀A t).trans (hK₀ t) }⟩
  -- On every path between points of the `0`-skeleton, `f` and `f'` agree up to homotopy.
  refine ((homotopicRel_skeletonLT_one_of_forall_homotopicRel hY (g := f')
    fun γ ha hb ↦ ?_).mono ?_).trans h₁.symm
  · exact homotopicRel_comp_of_apply_eq_trans hg hfg G (α _) (α _)
      (hGK _ (by simpa [A] using ha)) (hGK _ (by simpa [A] using hb)) ⟨γ, rfl, rfl⟩
  · simpa [A] using hx₀A

end Vertex

section ArbitraryCWComplex

/-! ### Arbitrary base points and free homotopy classification -/

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- Pointed uniqueness at an arbitrary base point $`x_0 : C`, when higher homotopy groups of
{lean}`Y` vanish everywhere. -/
private lemma homotopicRel_of_forall_subsingleton {C : Set X} [CWComplex C] [PathConnectedSpace C]
    (hY : ∀ (y : Y) (n : ℕ), Subsingleton (π_ (n + 2) Y y)) {x₀ : C} {f g : C(C, Y)} {y₀ : Y}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (hfg : FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg) :
    f.HomotopicRel g {x₀} := by
  subst hf
  -- Step 1: Move `f` at a `0`-cell `v₀` along `γ_v = (f ∘ δ)⁻¹ · (g ∘ δ)` so `f₁ v₀ = g v₀` and
  -- `(f₁)_* = g_*` at `v₀`, then apply `0`-cell uniqueness relative to `{v₀}`.
  obtain ⟨w₀, hw₀⟩ := nonempty_skeletonLT_one (C := C) ⟨x₀, x₀.property⟩
  let v₀ : C := ⟨w₀, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex hw₀⟩
  let δ : Path x₀ v₀ := PathConnectedSpace.somePath x₀ v₀
  let γ_v : Path (f v₀) (g v₀) :=
    (δ.map f.continuous).symm.trans ((δ.map g.continuous).cast hg.symm rfl)
  obtain ⟨f₁, hf₁v, H₁, hH₁, -⟩ :=
    (hasHomotopyExtensionProperty_singleton
      (notMem_empty _)).exists_mapOfEq_eq_fundamentalGroupMulEquivOfPath_map
      isClosed_singleton f γ_v
  have heval₁ : H₁.evalAt v₀ = γ_v.cast rfl hf₁v := Path.ext (funext hH₁)
  have hf₁g_v₀ := H₁.mapOfEq_eq_of_evalAt_basepointChange δ rfl hg hf₁v rfl heval₁ hfg
  obtain ⟨H₂⟩ := homotopicRel_singleton_of_mapOfEq_eq_of_mem_skeletonLT hY hw₀ hf₁v rfl hf₁g_v₀
  -- Step 2: The combined homotopy `H = H₁.trans H₂` has trace `γ_v` at `v₀`, so trace naturality
  -- along `δ` makes `H.evalAt x₀` null-homotopic; straighten `H` at `{x₀}`.
  let H : f.Homotopy g := H₁.trans H₂.toHomotopy
  have hH₂ : H₂.toHomotopy.evalAt v₀ = (Path.refl (g v₀)).cast hf₁v rfl :=
    Path.ext <| funext fun t ↦ (H₂.prop t v₀ (mem_singleton v₀)).trans hf₁v
  exact (hasHomotopyExtensionProperty_singleton
    (notMem_empty _)).homotopicRel_singleton_of_homotopic_refl isClosed_singleton H rfl hg
    (Path.Homotopic.Quotient.homotopic_refl_evalAt_of_mk_evalAt_eq H δ hg
      (by simp [H, heval₁, hH₂]; simp [γ_v]))

/-- *Pointed maps out of a path-connected Hausdorff CW complex are determined by $`\pi_1` (Hatcher,
Proposition 1B.9, uniqueness).* Let {lean}`C` be a path-connected CW complex in a Hausdorff space
{lean}`X` with arbitrary base point {lean}`x₀`, and let $`(Y, y_0)` be a based space (in any
universe) with $`\pi_n(Y, y_0) = 0` for all $`n \ge 2` (without assuming {lean}`Y` is path
connected). Two pointed maps $`f, g : (C, x_0) \to (Y, y_0)` inducing the same homomorphism
from $`\pi_1(C, x_0)` to $`\pi_1(Y, y_0)` are homotopic relative to $`\{x_0\}`. -/
theorem homotopicRel_of_mapOfEq_eq {C : Set X} [CWComplex C] [PathConnectedSpace C]
    {x₀ : C} {y₀ : Y} (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀))
    {f g : C(C, Y)} (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (hfg : FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg) :
    f.HomotopicRel g {x₀} := by
  -- Corestrict `f` and `g` to `pathComponent y₀`, where all higher homotopy groups vanish.
  let f' := f.codRestrictPathComponent hf
  let g' := g.codRestrictPathComponent hg
  have hf' : f' x₀ = pathComponentSelf y₀ := f.codRestrictPathComponent_apply_self hf
  have hg' : g' x₀ = pathComponentSelf y₀ := g.codRestrictPathComponent_apply_self hg
  have hinj := (FundamentalGroup.bijective_mapOfEq_subtypeVal_of_pathComponent_subset
    (x := pathComponentSelf y₀) subset_rfl rfl).1
  have hfg' : FundamentalGroup.mapOfEq f' hf' = FundamentalGroup.mapOfEq g' hg' :=
    MonoidHom.ext fun a ↦ hinj <|
      (FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq
        (f.subtypeVal_comp_codRestrictPathComponent hf) hf'
        (rfl : ContinuousMap.subtypeVal (pathComponent y₀) (pathComponentSelf y₀) = y₀) hf a).trans
        ((DFunLike.congr_fun hfg a).trans
          (FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq
            (g.subtypeVal_comp_codRestrictPathComponent hg) hg' _ hg a).symm)
  simpa [f', g'] using (homotopicRel_of_forall_subsingleton
    (fun z n ↦ subsingleton_homotopyGroup_pathComponent (hY n) z) hf' hg' hfg').comp_continuousMap
    (ContinuousMap.subtypeVal (pathComponent y₀))

/-- *Pointed homotopy classification out of a path-connected Hausdorff CW complex.* Pointed maps
$`(C, x_0) \to (Y, y_0)` into a space with $`\pi_n(Y, y_0) = 0` ($`n \ge 2`) are homotopic relative
to $`\{x_0\}` if and only if they induce the same homomorphism on fundamental groups. -/
theorem homotopicRel_singleton_iff_mapOfEq_eq {C : Set X} [CWComplex C] [PathConnectedSpace C]
    {x₀ : C} {y₀ : Y} (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀))
    {f g : C(C, Y)} (hf : f x₀ = y₀) (hg : g x₀ = y₀) :
    f.HomotopicRel g {x₀} ↔ FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg :=
  ⟨FundamentalGroup.mapOfEq_eq_of_homotopicRel hf hg (mem_singleton x₀),
    homotopicRel_of_mapOfEq_eq hY hf hg⟩

/-- *Pointed maps out of a path-connected Hausdorff CW complex on {name}`univ` are determined by
$`\pi_1` (Hatcher, Proposition 1B.9, uniqueness).* Two maps $`f, g : X \to Y` sending an arbitrary
base point {lean}`x₀` to {lean}`y₀` into a space with $`\pi_n(Y, y_0) = 0` ($`n \ge 2`) that induce
the same homomorphism from $`\pi_1(X, x_0)` to $`\pi_1(Y, y_0)` are homotopic relative to
$`\{x_0\}`. -/
theorem homotopicRel_of_mapOfEq_eq_of_cwComplex [CWComplex (univ : Set X)] [PathConnectedSpace X]
    {x₀ : X} {y₀ : Y} (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀))
    {f g : C(X, Y)} (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (hfg : FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg) :
    f.HomotopicRel g {x₀} :=
  (ContinuousMap.homotopicRel_comp_homeomorph_iff (Homeomorph.Set.univ X)).1 <|
    (homotopicRel_of_mapOfEq_eq (C := (univ : Set X)) (x₀ := ⟨x₀, trivial⟩) hY hf hg
      (FundamentalGroup.mapOfEq_comp_eq_of_mapOfEq_eq _ rfl hf hg hfg)).mono
      fun _ hx ↦ Subtype.ext hx

/-- *Pointed homotopy classification for a path-connected Hausdorff CW structure on {name}`univ`.*
-/
theorem homotopicRel_singleton_iff_mapOfEq_eq_of_cwComplex [CWComplex (univ : Set X)]
    [PathConnectedSpace X] {x₀ : X} {y₀ : Y} (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀))
    {f g : C(X, Y)} (hf : f x₀ = y₀) (hg : g x₀ = y₀) :
    f.HomotopicRel g {x₀} ↔ FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg :=
  ⟨FundamentalGroup.mapOfEq_eq_of_homotopicRel hf hg (mem_singleton x₀),
    homotopicRel_of_mapOfEq_eq_of_cwComplex hY hf hg⟩

/-- *Free homotopy criterion out of a path-connected Hausdorff CW complex.* Deduced from
{name}`TauCeti.homotopicRel_of_mapOfEq_eq` via basepoint change: let {lean}`C` be a path-connected
CW complex in a Hausdorff space {lean}`X` with base point {lean}`x₀`, and let $`f, g : C \to Y` be
continuous maps into a space with $`\pi_n(Y, g x_0) = 0` for all $`n \ge 2`. Then {lean}`f` and
{lean}`g` are freely homotopic if and only if there is a path $`\gamma` from {lean}`f x₀` to
{lean}`g x₀` such that changing base point along $`\gamma` intertwines $`f_*` and $`g_*` on
$`\pi_1(C, x_0)`. -/
theorem homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath {C : Set X} [CWComplex C]
    [PathConnectedSpace C] (x₀ : C) {f g : C(C, Y)}
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y (g x₀))) :
    f.Homotopic g ↔
      ∃ γ : Path (f x₀) (g x₀),
        ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f x₀ a) =
          FundamentalGroup.map g x₀ a := by
  refine ⟨fun ⟨H⟩ ↦ ⟨H.evalAt x₀, H.fundamentalGroupMulEquivOfPath_evalAt_map x₀⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  -- Deform `f` along `γ` at `x₀` to obtain `f₁` with `f₁ x₀ = g x₀` and `(f₁)_* = g_*`.
  obtain ⟨f₁, hf₁, F, -, hf₁π⟩ :=
    (hasHomotopyExtensionProperty_singleton
      (notMem_empty _)).exists_mapOfEq_eq_fundamentalGroupMulEquivOfPath_map
      isClosed_singleton f γ
  have hmap : FundamentalGroup.mapOfEq f₁ hf₁ = FundamentalGroup.mapOfEq g rfl :=
    MonoidHom.ext fun a ↦
      (hf₁π a).trans ((hγ a).trans (DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl g) a).symm)
  exact ContinuousMap.Homotopic.trans ⟨F⟩
    (homotopicRel_of_mapOfEq_eq hY hf₁ rfl hmap).homotopic

/-- *Free homotopy criterion out of a path-connected Hausdorff CW complex on {name}`univ`.* Deduced
from {name}`TauCeti.homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath` via
{lean}`(Set.univ : Set X) ≃ₜ X`: maps $`f, g : C(X, Y)` into a space with $`\pi_n(Y, g x_0) = 0`
($`n \ge 2`) are freely homotopic if and only if basepoint change along some path $`\gamma` of type
{lean}`Path (f x₀) (g x₀)` intertwines $`f_*` and $`g_*`.
-/
theorem homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath_of_cwComplex
    [CWComplex (univ : Set X)] [PathConnectedSpace X] (x₀ : X) {f g : C(X, Y)}
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y (g x₀))) :
    f.Homotopic g ↔
      ∃ γ : Path (f x₀) (g x₀),
        ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f x₀ a) =
          FundamentalGroup.map g x₀ a := by
  refine ⟨fun ⟨H⟩ ↦ ⟨H.evalAt x₀, H.fundamentalGroupMulEquivOfPath_evalAt_map x₀⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  let e := Homeomorph.Set.univ X
  let u₀ : (univ : Set X) := ⟨x₀, mem_univ x₀⟩
  refine (ContinuousMap.homotopic_comp_homeomorph_iff e).1
    ((homotopic_iff_exists_path_fundamentalGroupMulEquivOfPath
      (f := f.comp e.toContinuousMap) (g := g.comp e.toContinuousMap)
      u₀ hY).2 ⟨γ, fun a ↦ ?_⟩)
  have hcomp (k : C(X, Y)) :
      FundamentalGroup.map (k.comp e.toContinuousMap) u₀ a =
        FundamentalGroup.map k x₀ (FundamentalGroup.map e.toContinuousMap u₀ a) := by
    simp only [← FundamentalGroup.mapOfEq_rfl]
    exact (FundamentalGroup.mapOfEq_comp k e.toContinuousMap rfl rfl a).symm
  rw [hcomp f, hcomp g]
  exact hγ _

end ArbitraryCWComplex

end TauCeti
