/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Connectivity of a Serre fibration and of its fibres

Let $`p : E \to B` be a Serre fibration ({name}`TauCeti.TopCat.serreFibrations`). Then $`p` is an
$`n`-connected map ({name}`ContinuousMap.IsNConnected`) exactly when every fibre $`p^{-1}(b)` is
nonempty and $`(n - 1)`-connected, that is, when $`\pi_k(p^{-1}(b), e)` is trivial for every
$`k < n` and every point $`e` of the fibre
({forward}`TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations`). In particular $`p` is a weak
homotopy equivalence exactly when every fibre is nonempty and weakly contractible
({forward}`TauCeti.TopCat.isWeakHomotopyEquivalence_iff_of_mem_serreFibrations`).

The hypothesis is on every fibre. A condition on a single fibre says nothing about the path
components of $`B` that do not contain its base point, and nonemptiness of the fibres is part of
the hypothesis: the empty map to a nonempty space is a Serre fibration, and its fibres have no
points at which to evaluate homotopy groups.

Dually, over an $`n`-connected base the fibre is $`n`-connected in the total space: if
$`\pi_k(B, b)` is trivial for every $`k \le n` (for $`k = 0` this says that $`B` is path-connected),
then the inclusion of the fibre $`p^{-1}(b) \to E` is an $`n`-connected map
({forward}`TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations`). In the opposite range, where
the base has no homotopy, the fibre inclusion is bijective: if $`\pi_{k+1}(B, b)` and
$`\pi_{k+2}(B, b)` are trivial, it induces a bijection $`\pi_{k+1}(p^{-1}(b)) \to \pi_{k+1}(E)`
({forward}`TauCeti.TopCat.bijective_homotopyGroupMap_fiberι_of_mem_serreFibrations`). In particular,
over a simply connected base, a nonempty fibre of a Serre fibration with path-connected total space
is path-connected ({forward}`TauCeti.TopCat.pathConnectedSpace_fiber_of_mem_serreFibrations`).

## Implementation notes

Both directions read the long exact homotopy sequence of the fibration
({name}`TauCeti.TopCat.mem_range_fibrationBoundary_iff`,
{name}`TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff`,
{name}`TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq`). At its low end, where
$`\pi_0` is only a pointed set, the comparisons go through path components
({name}`HomotopyGroup.map_injective_of_isEmpty_of_joined`,
{name}`HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined`), and path lifting supplies them: a
path in $`B` between the projections of two points of $`E` lifts to a path from the first point into
the fibre of the second ({name}`TauCeti.TopCat.joined_of_mem_serreFibrations`), and a path from the
image of $`p` to a point $`b` lifts to a point of the fibre over $`b`
({name}`TauCeti.TopCat.nonempty_fiber_of_mem_serreFibrations`).

## Main results

* {forward}`TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations`: a Serre fibration is
  $`n`-connected exactly when its fibres are nonempty and $`(n - 1)`-connected.
* {forward}`TauCeti.TopCat.isWeakHomotopyEquivalence_iff_of_mem_serreFibrations`: a Serre fibration
  is a weak homotopy equivalence exactly when its fibres are nonempty and weakly contractible.
* {forward}`TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations`: over an $`n`-connected base,
  the inclusion of a fibre is $`n`-connected.
* {forward}`TauCeti.TopCat.bijective_homotopyGroupMap_fiberι_of_mem_serreFibrations`: where the
  homotopy groups of the base vanish, the inclusion of a fibre is bijective on homotopy groups.
* {forward}`TauCeti.TopCat.pathConnectedSpace_fiber_of_mem_serreFibrations`: over a simply connected
  base, the nonempty fibres of a Serre fibration with path-connected total space are path-connected.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.41.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter IV.8.
-/

public section

open CategoryTheory
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} {n : ℕ}

/-- A Serre fibration whose fibres are nonempty and $`(n - 1)`-connected is {lean}`n`-connected. -/
private theorem isNConnected_of_forall_fiber (hp : serreFibrations p)
    (hF : ∀ b, Nonempty (p.fiber b) ∧
      ∀ (e : p.fiber b) k, k < n → Subsingleton (π_ k (p.fiber b) e)) :
    p.hom.IsNConnected n := by
  classical
  refine ⟨fun b ↦ ?_, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · -- Every fibre is nonempty, so `p` is surjective.
    obtain ⟨e⟩ := (hF b).1
    have he : p.hom e.val = b := Set.mem_singleton_iff.1 e.property
    exact ⟨e.val, by rw [he]⟩
  · cases k with
    | zero =>
      -- In degree zero, homotopy classes are path components, and paths lift into the fibre.
      refine HomotopyGroup.map_injective_of_isEmpty_of_joined _ rfl fun a c h ↦ ?_
      have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (⟨c, rfl⟩ : p.fiber (p c))).2
        ((hF _).2 _ 0 hk)
      exact joined_of_mem_serreFibrations hp h
    | succ k =>
      -- In positive degrees the induced map is a homomorphism, and by exactness at `π_k(E)` its
      -- kernel comes from the trivial group `π_k(F)`.
      have := (hF (p x)).2 ⟨x, rfl⟩ (k + 1) hk
      exact injective_homotopyGroupMap_of_subsingleton (N := Fin (k + 1)) hp (e := ⟨x, rfl⟩)
  · cases k with
    | zero =>
      -- In degree zero, every point of `B` is the projection of a point of its fibre.
      refine HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined _ rfl fun b ↦ ?_
      obtain ⟨e⟩ := (hF b).1
      exact ⟨e.val, by rw [Set.mem_singleton_iff.1 e.property]⟩
    | succ k =>
      -- Split off the first direction: by exactness at `π_{k+1}(B)`, a class lifts to `E` since
      -- its boundary lies in the trivial group `π_k(F)`.
      have := (hF (p x)).2 ⟨x, rfl⟩ k hk
      let φ := (finSuccEquiv k).symm
      intro c
      obtain ⟨a, ha⟩ := surjective_homotopyGroupMap_of_subsingleton hp (e := ⟨x, rfl⟩)
        ((HomotopyGroup.congrEquiv φ).symm c)
      exact ⟨HomotopyGroup.congrEquiv φ a,
        (HomotopyGroup.map_congrEquiv _ _ φ a).trans ((Equiv.eq_symm_apply _).1 ha)⟩

/-- The fibres of an {lean}`n`-connected Serre fibration are $`(n - 1)`-connected. -/
private theorem subsingleton_homotopyGroup_fiber (hp : serreFibrations p)
    (hf : p.hom.IsNConnected n) {b : B} (e : p.fiber b) {k : ℕ} (hk : k < n) :
    Subsingleton (π_ k (p.fiber b) e) := by
  obtain ⟨x, hx⟩ := e
  obtain rfl : p x = b := Set.mem_singleton_iff.1 hx
  suffices h : ∀ a : π_ k (p.fiber (p x)) ⟨x, hx⟩, a = ⟦GenLoop.const⟧ from
    ⟨fun a c ↦ (h a).trans (h c).symm⟩
  intro a
  -- The image of `a` in `π_k(E)` projects trivially, and `p` is injective on `π_k`.
  have h₁ : HomotopyGroup.map (p.fiberι (p x)).hom (TopCat.Hom.fiberι_apply p (p x) ⟨x, hx⟩) a =
      ⟦GenLoop.const⟧ := by
    apply hf.map_injective (Fin k) (by simpa using hk) x
    exact ((mem_range_homotopyGroupMap_fiberι_iff hp).1 ⟨a, rfl⟩).trans
      (by rw [HomotopyGroup.map_mk, GenLoop.map_const])
  -- So `a` is the boundary of a class of `π_{k+1}(B)`, which lifts to `E` since `p` is surjective
  -- on `π_{k+1}`; the boundary of a lifted class is trivial.
  obtain ⟨c, rfl⟩ := (mem_range_fibrationBoundary_iff hp).2 h₁
  obtain ⟨d, rfl⟩ := hf.map_surjective (Option (Fin k)) (by simpa using hk) x c
  exact (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).1 ⟨d, rfl⟩

/-- *A Serre fibration is {lean}`n`-connected exactly when its fibres are nonempty and
$`(n - 1)`-connected.* For a Serre fibration $`p : E \to B`, the map {lean}`p` is
{lean}`n`-connected exactly when, for every $`b : B`, the fibre $`p^{-1}(b)` is nonempty and
$`\pi_k(p^{-1}(b), e)` is trivial for every $`k < n` and every point $`e` of the fibre. For $`k = 0`
this says that the fibre is path-connected, and for $`n = 0` the condition is that every fibre is
nonempty. -/
theorem isNConnected_iff_of_mem_serreFibrations (hp : serreFibrations p) (n : ℕ) :
    p.hom.IsNConnected n ↔ ∀ b, Nonempty (p.fiber b) ∧
      ∀ (e : p.fiber b) k, k < n → Subsingleton (π_ k (p.fiber b) e) :=
  ⟨fun hf b ↦ ⟨(hf.exists_joined b).elim fun _ ↦ nonempty_fiber_of_mem_serreFibrations hp,
      fun e _ hk ↦ subsingleton_homotopyGroup_fiber hp hf e hk⟩,
    isNConnected_of_forall_fiber hp⟩

/-- *A Serre fibration is a weak homotopy equivalence exactly when its fibres are nonempty and
weakly contractible.* For a Serre fibration $`p : E \to B`, the map {lean}`p` is a weak homotopy
equivalence exactly when, for every $`b : B`, the fibre $`p^{-1}(b)` is nonempty and every homotopy
group $`\pi_k(p^{-1}(b), e)`, including the set $`\pi_0` of path components, is trivial. -/
theorem isWeakHomotopyEquivalence_iff_of_mem_serreFibrations (hp : serreFibrations p) :
    p.hom.IsWeakHomotopyEquivalence ↔ ∀ b, Nonempty (p.fiber b) ∧
      ∀ (e : p.fiber b) k, Subsingleton (π_ k (p.fiber b) e) := by
  simp_rw [ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected,
    isNConnected_iff_of_mem_serreFibrations hp]
  exact ⟨fun h b ↦ ⟨(h 0 b).1, fun e k ↦ (h (k + 1) b).2 e k (Nat.lt_add_one k)⟩,
    fun h _ b ↦ ⟨(h b).1, fun e k _ ↦ (h b).2 e k⟩⟩

/-! ### The fibre inclusion over a highly connected base -/

section FiberInclusion

variable {b : B}

/-- The fibre inclusion $`p^{-1}(b) \to E` as the inclusion of a subspace. Unlike
{lean}`ContinuousMap.subtypeVal (p ⁻¹' {b})`, whose domain is {name}`Set.Elem` with the subtype
topology, its domain is the {name}`TopCat` fibre {lean}`p.fiber b`, so it matches {lean}`p.fiberι b`
and the homotopy groups of {lean}`p.fiber b` under {tactic}`rw`, and its value at $`e` reduces to
{lean}`fun (e : p.fiber b) => e.1`, evaluated at $`e`. -/
private abbrev fiberVal (p : E ⟶ B) (b : B) : C(p.fiber b, E) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

private theorem fiberι_hom_eq_fiberVal : (p.fiberι b).hom = fiberVal p b :=
  ContinuousMap.ext (TopCat.Hom.fiberι_apply p b)

/-- The map induced by the fibre inclusion on homotopy groups, read through {name}`fiberVal`, whose
value at a point of the fibre is the underlying point of {lean}`E`. -/
private theorem homotopyGroupMap_fiberι_eq {N : Type*} {e : p.fiber b}
    (a : HomotopyGroup N (p.fiber b) e) :
    HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) a =
      HomotopyGroup.map (fiberVal p b) rfl a :=
  HomotopyGroup.map_congr fiberι_hom_eq_fiberVal _ _ a

/-- *Injectivity on path components of the fibre inclusion.* If $`\pi_1(B, b)` is trivial, two
points of the fibre over {lean}`b` that are joined in {lean}`E` are joined in the fibre. -/
private theorem joined_of_joined_fiberι (hp : serreFibrations p) (hB : Subsingleton (π_ 1 B b))
    {e y : p.fiber b} (h : Joined e.val y.val) : Joined e y := by
  -- The point `y` is joined to `e` in `E`, so its class is a boundary.
  obtain ⟨c, hc⟩ := (joined_iff_mem_range_fibrationBoundary hp y).1 h
  -- Since `π_1(B, b)` is trivial, it is the boundary of the constant loop, which is constant.
  have : Subsingleton (HomotopyGroup (Option (Fin 0)) B b) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv 0).symm).subsingleton
  rw [Subsingleton.elim c ⟦GenLoop.const⟧, fibrationBoundary_const] at hc
  have h1 := HomotopyGroup.mk_eq_mk_iff_joined.1 hc
  rw [GenLoop.const_apply, genLoopHomeoOfIsEmpty_symm_apply] at h1
  exact h1

/-- *The fibre over a simply connected base is path-connected.* If $`p : E \to B` is a Serre
fibration with path-connected total space and $`\pi_1(B, b)` is trivial, then the fibre $`p^{-1}(b)`
is path-connected as soon as it is nonempty. -/
theorem pathConnectedSpace_fiber_of_mem_serreFibrations (hp : serreFibrations p)
    [PathConnectedSpace E] (hB : Subsingleton (π_ 1 B b)) [Nonempty (p.fiber b)] :
    PathConnectedSpace (p.fiber b) :=
  ⟨inferInstance, fun e y ↦ joined_of_joined_fiberι hp hB (PathConnectedSpace.joined e.val y.val)⟩

/-- *The fibre of a Serre fibration over an {lean}`n`-connected base is {lean}`n`-connected in the
total space.* Let $`p : E \to B` be a Serre fibration and $`b : B` a point such that $`\pi_k(B, b)`
is trivial for every $`k \le n`; for $`k = 0` this says that {lean}`B` is path-connected. Then the
inclusion of the fibre $`p^{-1}(b) \to E` is an {lean}`n`-connected map: it induces isomorphisms
$`\pi_k(p^{-1}(b)) \to \pi_k(E)` for $`k < n` and surjections for $`k = n`, and every point of
{lean}`E` is joined to the fibre. -/
theorem isNConnected_fiberι_of_mem_serreFibrations (hp : serreFibrations p) {n : ℕ}
    (hB : ∀ k ≤ n, Subsingleton (π_ k B b)) : (p.fiberι b).hom.IsNConnected n := by
  classical
  have : PathConnectedSpace B :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b).2 (hB 0 n.zero_le)
  have hpI := hasHomotopyLiftingProperty_unitInterval_of_mem_serreFibrations hp
  rw [fiberι_hom_eq_fiberVal]
  refine ⟨fun x ↦ hpI.exists_joined b x, fun k hk e ↦ ?_, fun k hk e ↦ ?_⟩
  · cases k with
    | zero =>
      -- In degree zero, homotopy classes are path components.
      exact HomotopyGroup.map_injective_of_isEmpty_of_joined _ rfl fun a c h ↦
        joined_of_joined_fiberι hp (hB 1 hk) h
    | succ k =>
      -- In positive degrees the induced map is a homomorphism, and by exactness at `π_k(F)` its
      -- kernel consists of boundaries of classes of the trivial group `π_{k+1}(B, b)`.
      have : Subsingleton (HomotopyGroup (Option (Fin (k + 1))) B b) :=
        @Equiv.subsingleton _ _ (HomotopyGroup.congrEquiv (finSuccEquiv (k + 1)).symm)
          (hB (k + 2) hk)
      refine (injective_iff_map_eq_one
        (HomotopyGroup.mapHom (N := Fin (k + 1)) (x := e) (fiberVal p b) rfl)).2 fun c hc ↦ ?_
      rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one,
        ← homotopyGroupMap_fiberι_eq] at hc
      obtain ⟨a, rfl⟩ := (mem_range_fibrationBoundary_iff hp).2 hc
      rw [Subsingleton.elim a ⟦GenLoop.const⟧, fibrationBoundary_const,
        HomotopyGroup.mk_const_eq_one]
  · cases k with
    | zero =>
      -- In degree zero, every point of `E` is joined to the fibre.
      exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined _ rfl fun x ↦
        hpI.exists_joined b x
    | succ k =>
      -- By exactness at `π_{k+1}(E)`, a class comes from the fibre since its projection lies in
      -- the trivial group `π_{k+1}(B, b)`.
      have := hB (k + 1) hk
      intro c
      obtain ⟨a, ha⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp (e := e) (a := c)).2
        (Subsingleton.elim _ _)
      exact ⟨a, (homotopyGroupMap_fiberι_eq a).symm.trans ha⟩

/-- *The fibre inclusion is bijective where the base has no homotopy.* Let $`p : E \to B` be a Serre
fibration and $`b : B` a point such that $`\pi_{k+1}(B, b)` and $`\pi_{k+2}(B, b)` are trivial. Then
the inclusion of the fibre $`p^{-1}(b) \to E` induces a bijection
$`\pi_{k+1}(p^{-1}(b), e) \to \pi_{k+1}(E, e)` at every point {lean}`e` of the fibre. -/
theorem bijective_homotopyGroupMap_fiberι_of_mem_serreFibrations (hp : serreFibrations p) {k : ℕ}
    (hB₁ : Subsingleton (π_ (k + 1) B b)) (hB₂ : Subsingleton (π_ (k + 2) B b)) (e : p.fiber b) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) (p.fiberι b).hom
      (TopCat.Hom.fiberι_apply p b e)) := by
  have : Subsingleton (HomotopyGroup (Option (Fin (k + 1))) B b) :=
    @Equiv.subsingleton _ _ (HomotopyGroup.congrEquiv (finSuccEquiv (k + 1)).symm) hB₂
  -- By exactness at `π_{k+1}(E)`, every class comes from the fibre, since its projection lies in
  -- the trivial group `π_{k+1}(B, b)`.
  refine ⟨?_, fun c ↦ (mem_range_homotopyGroupMap_fiberι_iff hp).2 (Subsingleton.elim _ _)⟩
  -- By exactness at `π_{k+1}(F)`, the kernel consists of boundaries of classes of the trivial
  -- group `π_{k+2}(B, b)`.
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Fin (k + 1)) (p.fiberι b).hom
    (TopCat.Hom.fiberι_apply p b e))).2 fun c hc ↦ ?_
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at hc
  obtain ⟨a, rfl⟩ := (mem_range_fibrationBoundary_iff hp).2 hc
  rw [Subsingleton.elim a ⟦GenLoop.const⟧, fibrationBoundary_const, HomotopyGroup.mk_const_eq_one]

end FiberInclusion

end TauCeti.TopCat
