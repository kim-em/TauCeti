/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.CoordGroup
public import TauCeti.GroupTheory.GroupAlgGeom.Lift.Twist.Map
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import TauCeti.Data.List.TakeDrop
import scripts.DocRoles

set_option doc.verso true

/-!
# Twist towers are discriminated along dominated exponents

Let $`v : X \to H` be a point of $`G[X]` in a group $`H` and $`d_1, \ldots, d_L` twist data. The
tower $`H = Z_0 \le Z_1 \le \cdots \le Z_L` of extensions of centralizers along the twists, with its
top point $`\lambda` ({name}`TauCeti.GroupAlgGeom.Lift.twistTower`, \[IFT\], §7.2, Proposition 4),
retracts onto $`H` with exponents $`p = (p_1, \ldots, p_L)`
({name}`TauCeti.GroupAlgGeom.Lift.towerRetraction`), sending $`\lambda` to the twisted point
$`\varphi_{L,p} v` ({name}`TauCeti.GroupAlgGeom.Lift.eval_towerRetraction`). This file shows that
over a CSA group with the big powers property these retractions discriminate a nondegenerate tower:
every finite set of nonidentity elements of the tower is kept by the retractions with all tuples
$`p` of $`L` natural numbers in which each exponent is large compared with the earlier ones
({forward (full := TauCeti.GroupAlgGeom.Lift.exists_bound_forall_towerRetraction_ne_one)}`exists_bound_forall_towerRetraction_ne_one`).
In particular every word with nontrivial value at the top point keeps a nontrivial value at
$`\varphi_{L,p} v` for these tuples
({forward (full := TauCeti.GroupAlgGeom.Lift.exists_bound_forall_eval_phi_ne_one)}`exists_bound_forall_eval_phi_ne_one`),
and the kernel of $`\lambda` is the set of words vanishing at all the points $`\varphi_{L,p} v` with
$`p` a tuple of $`L` natural numbers
({forward (full := TauCeti.GroupAlgGeom.Lift.eval_twistTower_eq_one_iff)}`eval_twistTower_eq_one_iff`).

The proof retracts the bottom letter first. Morphisms of stages
({name}`TauCeti.GroupAlgGeom.Lift.TowerStage.Hom`) that eventually keep every nonidentity element of
the base induce homomorphisms of towers that eventually keep every nonidentity element of the tower
({name}`TauCeti.GroupAlgGeom.Lift.TowerStage.Hom.eventually_tower_ne_one`). The retractions
$`t_1 \mapsto u_1^k` of the first step are morphisms onto the stage twisted $`k` times
({name}`TauCeti.GroupAlgGeom.Lift.TowerStage.liftRetraction`), and by the theorem of \[IFT\], §2.5,
they eventually keep every nonidentity element
({name}`TauCeti.LimitGroup.CentralizerExt.exists_forall_retraction_ne_one`). So for large $`k` the
tower over the twisted point $`v \circ \gamma_1^k` is again nondegenerate and keeps the given
elements; this is why the bound for each exponent depends on the earlier ones.

The order of the quantifiers matters. Retracting the top letter first, as in \[IFT\], §2.5, gives
instead the tuples in which each exponent is large compared with the later ones. Neither order gives
all tuples with all exponents large: for two successive extensions of the centralizer of one element
$`u`, by $`t_1` and then by $`t_2`, the element $`t_2 t_1^{-1}` is nontrivial but every tuple with
two equal exponents kills it. The corollary of \[IFT\], §2.5, which claims all such tuples, is false
as stated.

If the twists map the radical of a system $`S` into itself and $`v` is a solution of $`S`, the
twisted points $`\varphi_{L,p} v` are solutions
({name}`TauCeti.GroupAlgGeom.Lift.wordMap_phi_mem_V`), so for a nondegenerate tower over a CSA group
with the big powers property every word of the radical of $`S` vanishes at the top point
({forward (full := TauCeti.GroupAlgGeom.Lift.eval_twistTower_eq_one_of_mem_Rad)}`eval_twistTower_eq_one_of_mem_Rad`):
the top point is a point of the coordinate group $`G_{R(S)}`, which maps to the tower
({forward (full := TauCeti.GroupAlgGeom.Lift.twistTowerGHom)}`twistTowerGHom`), and the retraction
with exponents $`p` composed with this map is evaluation at $`\varphi_{L,p} v`
({forward (full := TauCeti.GroupAlgGeom.Lift.towerRetraction_twistTowerGHom)}`towerRetraction_twistTowerGHom`).
This holds for the basic tower of $`J` rounds of the basic sequence over a solution $`\beta` of a
standard orientable quadratic equation ({name}`TauCeti.GroupAlgGeom.Lift.basicTower`,
{name}`TauCeti.GroupAlgGeom.Lift.mapsTo_twistHom_Rad_of_mem_replicate_basicSeqData`,
{forward (full := TauCeti.GroupAlgGeom.Lift.eval_basicTower_eq_one_of_mem_Rad)}`eval_basicTower_eq_one_of_mem_Rad`),
whose twists fix the equation, and there the retraction composed with the map is evaluation at the
point $`\varphi_{j,p} \beta` ({name}`TauCeti.GroupAlgGeom.Lift.twistPoint`,
{forward (full := TauCeti.GroupAlgGeom.Lift.towerRetraction_twistTowerGHom_replicate_basicSeqData)}`towerRetraction_twistTowerGHom_replicate_basicSeqData`);
for $`J = 2` the map is the homomorphism $`\lambda_\beta : G_{R(S)} \to G(U, T)` of \[IFT\], §7.2,
Proposition 4, and no regularity of the equation is needed.

## Main definitions

* {forward}`TauCeti.GroupAlgGeom.Lift.twistTowerGHom`: the $`G`-homomorphism from the coordinate
  group of a system whose radical the twists preserve to a nondegenerate tower over a solution, over
  a CSA group with the big powers property.

## Main results

* {forward}`TauCeti.GroupAlgGeom.Lift.exists_bound_forall_towerRetraction_ne_one`: the retractions
  with exponent tuples dominating a bound function keep a given finite set of nonidentity elements.
* {forward}`TauCeti.GroupAlgGeom.Lift.exists_bound_forall_eval_phi_ne_one`: survival at
  $`\varphi_{L,p} v` for exponent tuples dominating a bound function.
* {forward}`TauCeti.GroupAlgGeom.Lift.eval_twistTower_eq_one_iff`: the kernel of the top point,
  tested on the tuples of $`L` natural numbers.
* {forward}`TauCeti.GroupAlgGeom.Lift.eval_twistTower_eq_one_of_mem_Rad`,
  {forward}`TauCeti.GroupAlgGeom.Lift.eval_basicTower_eq_one_of_mem_Rad`: over a CSA group with the
  big powers property, the top point of a nondegenerate tower over a solution of a system whose
  radical the twists preserve, in particular of a nondegenerate basic tower of a solution, vanishes
  on the radical.
* {forward}`TauCeti.GroupAlgGeom.Lift.towerRetraction_twistTowerGHom`: the retraction with exponents
  $`p` composed with {forward (full := TauCeti.GroupAlgGeom.Lift.twistTowerGHom)}`twistTowerGHom` is
  evaluation at $`\varphi_{L,p} v`.
* {forward}`TauCeti.GroupAlgGeom.Lift.towerRetraction_twistTowerGHom_replicate_basicSeqData`: for
  the basic tower, the retraction with exponents $`p` composed with
  {forward (full := TauCeti.GroupAlgGeom.Lift.twistTowerGHom)}`twistTowerGHom` is evaluation at the
  point $`\varphi_{j,p} \beta` (\[IFT\], p. 104: $`\lambda_\beta \xi_p = \varphi_{2K,p} \beta`).

## References

* \[IFT\] O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra
  290 (2005), §2.5 (the theorem of \[40\] and its corollary) and §7.2, (84)–(85), Proposition 4 and
  p. 104.
-/

public section

universe u v w

open Monoid.Coprod TauCeti.LimitGroup Filter

namespace TauCeti.GroupAlgGeom.Lift

variable {G : Type u} [Group G] {X : Type v}

/-! ### Discrimination along dominated exponents -/

/-- *Discrimination along dominated exponents.* Let {lean}`P` be a point in a CSA group with the big
powers property and {lean}`l` a list of $`L` twist data along which the tower over {lean}`P` is
nondegenerate. For every finite set {lean}`M` of nonidentity elements of the tower there is a bound
function $`N` such that the retraction of the tower with exponents $`p` keeps every element of
{lean}`M`, for every tuple $`p` of $`L` natural numbers in which each exponent is at least $`N` of
the tuple of the earlier ones. -/
theorem exists_bound_forall_towerRetraction_ne_one {P : TowerStage.{u, v, w} G X}
    (hBP : Group.IsBP P.carrier) (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)}
    (hl : P.IsNondegenerate l) {M : Finset (twistTower l P).carrier} (hM : ∀ x ∈ M, x ≠ 1) :
    ∃ N : List ℕ → ℕ, ∀ p : List ℕ, p.length = l.length →
      (∀ i (hi : i < p.length), N (p.take i) ≤ p[i]) → ∀ x ∈ M, towerRetraction l P p x ≠ 1 := by
  classical
  induction l generalizing P with
  | nil => exact ⟨0, fun p _ _ x hx => by rw [towerRetraction_nil]; exact hM x hx⟩
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := (P.isNondegenerate_cons_iff d l).1 hl
    -- The retractions `t ↦ u ^ k` of the first step eventually keep every nonidentity element, so
    -- for `k` large the tower along `l` over the point twisted `k` times along `d` is
    -- nondegenerate and the homomorphism onto it induced by the retraction keeps `M`.
    have hf (g : (P.lift d).carrier) (hg : g ≠ 1) :
        ∀ᶠ k : ℕ in atTop, P.liftRetraction d k g ≠ 1 := by
      obtain ⟨N, hN⟩ := CentralizerExt.exists_forall_retraction_ne_one hBP hCSA hd hg
      exact eventually_atTop.2 ⟨N, fun k hk => by
        rw [TowerStage.liftRetraction_apply]
        exact hN k hk⟩
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((TowerStage.Hom.eventually_isNondegenerate _ hf hl).and
      ((eventually_all_finset M).2 fun x hx => TowerStage.Hom.eventually_tower_ne_one _ hf l
        (hM x hx)))
    -- The stage twisted `k` times has the same group as `P`; the induction hypothesis gives a
    -- bound function for the remaining exponents.
    refine List.exists_bound_of_forall_cons K fun k hk => ?_
    obtain ⟨N, hN⟩ := ih (P := P.twisted d k) hBP hCSA (hK k hk).1
      (M := M.image ((P.liftRetraction d k).tower l)) (Finset.forall_mem_image.2 (hK k hk).2)
    refine ⟨N, fun q hq hdom x hx h1 => hN q hq hdom _ (Finset.mem_image_of_mem _ hx) ?_⟩
    rw [towerRetraction_cons_apply, List.headD_cons, List.tail_cons] at h1
    exact ((TowerStage.Hom.towerRetraction_tower _ l q x).trans
      (TowerStage.liftRetraction_apply _ _ _ _)).trans h1

/-- *Survival along dominated exponents.* Let {lean}`P` be a point in a CSA group with the big
powers property and {lean}`l` a list of $`L` twist data along which the tower over {lean}`P` is
nondegenerate. For every finite set {lean}`M` of words with nontrivial values at the top point of
the tower there is a bound function $`N` such that every word of {lean}`M` has nontrivial value at
$`\varphi_{L,p} v` for every tuple $`p` of $`L` natural numbers in which each exponent is at least
$`N` of the tuple of the earlier ones. -/
theorem exists_bound_forall_eval_phi_ne_one {P : TowerStage.{u, v, w} G X}
    (hBP : Group.IsBP P.carrier) (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)}
    (hl : P.IsNondegenerate l) {M : Finset (GX G X)}
    (hM : ∀ w ∈ M, eval (twistTower l P).coeff (twistTower l P).point w ≠ 1) :
    ∃ N : List ℕ → ℕ, ∀ p : List ℕ, p.length = l.length →
      (∀ i (hi : i < p.length), N (p.take i) ≤ p[i]) →
        ∀ w ∈ M, eval P.coeff P.point (phi (l.map TwistData.toMulAut) p w) ≠ 1 := by
  classical
  obtain ⟨N, hN⟩ := exists_bound_forall_towerRetraction_ne_one hBP hCSA hl
    (M := M.image (eval (twistTower l P).coeff (twistTower l P).point))
    (Finset.forall_mem_image.2 hM)
  refine ⟨N, fun p hp hdom w hw => ?_⟩
  rw [← eval_towerRetraction l P hp.le]
  exact hN p hp hdom _ (Finset.mem_image_of_mem _ hw)

/-- The kernel of the point of a nondegenerate tower of $`L` steps over a CSA group with the big
powers property is the set of words that vanish at every point $`\varphi_{L,p} v`, $`p` a tuple of
$`L` natural numbers. -/
theorem eval_twistTower_eq_one_iff {P : TowerStage.{u, v, w} G X} (hBP : Group.IsBP P.carrier)
    (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)} (hl : P.IsNondegenerate l)
    (w : GX G X) :
    eval (twistTower l P).coeff (twistTower l P).point w = 1 ↔
      ∀ p : List ℕ, p.length = l.length →
        eval P.coeff P.point (phi (l.map TwistData.toMulAut) p w) = 1 := by
  refine ⟨fun h p hp => ?_, fun h => ?_⟩
  · rw [← eval_towerRetraction l P hp.le, h, map_one]
  · by_contra hne
    obtain ⟨N, hN⟩ := exists_bound_forall_eval_phi_ne_one hBP hCSA hl (M := {w}) (by simpa)
    obtain ⟨p, hp, hdom⟩ := List.exists_length_eq_forall_getElem_eq N l.length
    exact hN p hp (fun i hi => (hdom i hi).ge) w (Finset.mem_singleton_self w) (h p hp)

/-! ### Points of coordinate groups -/

/-- Let {lean}`P` be a solution of a system {lean}`S` in a CSA group with the big powers property,
{lean}`l` a list of twist data whose substitutions map the radical of {lean}`S` into itself, and
suppose that the tower over {lean}`P` along {lean}`l` is nondegenerate. Then every word of the
radical of {lean}`S` vanishes at the point of the tower. -/
theorem eval_twistTower_eq_one_of_mem_Rad {P : TowerStage.{u, v, w} G X}
    (hBP : Group.IsBP P.carrier) (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)}
    (hl : P.IsNondegenerate l) {S : Set (GX G X)}
    (hS : ∀ d ∈ l, Set.MapsTo (twistHom d.A d.e) (Rad P.coeff S) (Rad P.coeff S))
    (hv : P.point ∈ V P.coeff S) {w : GX G X} (hw : w ∈ Rad P.coeff S) :
    eval (twistTower l P).coeff (twistTower l P).point w = 1 :=
  (eval_twistTower_eq_one_iff hBP hCSA hl w).2 fun p _ =>
    mem_Rad.1 (mapsTo_phi_map_toMulAut hS p hw) P.point hv

/-- The {lean}`G`-homomorphism $`G_{R(S)} \to Z_L` from the coordinate group of a system {lean}`S`
over the group of {lean}`P` to a nondegenerate tower over a solution {lean}`P` of {lean}`S` in a CSA
group with the big powers property, along twist data whose substitutions map the radical of
{lean}`S` into itself: the evaluation at the point of the tower. For the basic tower of two rounds
($`J = 2`) of the basic sequence over a solution $`\beta` of a standard orientable quadratic
equation ({name}`TauCeti.GroupAlgGeom.Lift.basicTower`), this is the homomorphism
$`\lambda_\beta : G_{R(S)} \to G(U, T)` of \[IFT\], §7.2, Proposition 4. -/
noncomputable def twistTowerGHom {P : TowerStage.{u, v, w} G X} (hBP : Group.IsBP P.carrier)
    (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)} (hl : P.IsNondegenerate l)
    {S : Set (GX G X)} (hS : ∀ d ∈ l, Set.MapsTo (twistHom d.A d.e) (Rad P.coeff S) (Rad P.coeff S))
    (hv : P.point ∈ V P.coeff S) : GHom (CoordGroup.coeff P.coeff S) (twistTower l P).coeff :=
  CoordGroup.evalGHomOfMemVRad (twistTower l P).point
    (mem_V.2 fun _ hw => eval_twistTower_eq_one_of_mem_Rad hBP hCSA hl hS hv hw)

@[simp]
theorem twistTowerGHom_mk {P : TowerStage.{u, v, w} G X} (hBP : Group.IsBP P.carrier)
    (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)} (hl : P.IsNondegenerate l)
    {S : Set (GX G X)} (hS : ∀ d ∈ l, Set.MapsTo (twistHom d.A d.e) (Rad P.coeff S) (Rad P.coeff S))
    (hv : P.point ∈ V P.coeff S) (w : GX G X) :
    twistTowerGHom hBP hCSA hl hS hv (w : CoordGroup P.coeff S) =
      eval (twistTower l P).coeff (twistTower l P).point w :=
  CoordGroup.evalGHomOfMemVRad_mk _ w

/-- {name}`twistTowerGHom` sends each coordinate of the generic point to that of the point of the
tower. -/
@[simp]
theorem twistTowerGHom_genericPoint {P : TowerStage.{u, v, w} G X} (hBP : Group.IsBP P.carrier)
    (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)} (hl : P.IsNondegenerate l)
    {S : Set (GX G X)} (hS : ∀ d ∈ l, Set.MapsTo (twistHom d.A d.e) (Rad P.coeff S) (Rad P.coeff S))
    (hv : P.point ∈ V P.coeff S) (x : X) :
    twistTowerGHom hBP hCSA hl hS hv (CoordGroup.genericPoint P.coeff S x) =
      (twistTower l P).point x :=
  CoordGroup.evalGHomOfMemVRad_genericPoint _ x

/-- Composing the generic point with {name}`twistTowerGHom` gives the point of the tower. -/
@[simp]
theorem twistTowerGHom_comp_genericPoint {P : TowerStage.{u, v, w} G X}
    (hBP : Group.IsBP P.carrier) (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)}
    (hl : P.IsNondegenerate l) {S : Set (GX G X)}
    (hS : ∀ d ∈ l, Set.MapsTo (twistHom d.A d.e) (Rad P.coeff S) (Rad P.coeff S))
    (hv : P.point ∈ V P.coeff S) :
    twistTowerGHom hBP hCSA hl hS hv ∘ CoordGroup.genericPoint P.coeff S = (twistTower l P).point :=
  CoordGroup.evalGHomOfMemVRad_comp_genericPoint _

/-- The retraction of the tower with exponents {lean}`p`, a tuple no longer than {lean}`l`, composed
with {name}`twistTowerGHom`, is evaluation at the solution $`\varphi_{L,p} v` of {lean}`S`. -/
theorem towerRetraction_twistTowerGHom {P : TowerStage.{u, v, w} G X}
    (hBP : Group.IsBP P.carrier) (hCSA : Group.IsCSA P.carrier) {l : List (TwistData G X)}
    (hl : P.IsNondegenerate l) {S : Set (GX G X)}
    (hS : ∀ d ∈ l, Set.MapsTo (twistHom d.A d.e) (Rad P.coeff S) (Rad P.coeff S))
    (hv : P.point ∈ V P.coeff S) {p : List ℕ} (hp : p.length ≤ l.length)
    (q : CoordGroup P.coeff S) :
    towerRetraction l P p (twistTowerGHom hBP hCSA hl hS hv q) =
      CoordGroup.evalGHom _ (wordMap_phi_mem_V hS hv p) q := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  rw [twistTowerGHom_mk, eval_towerRetraction l P hp, CoordGroup.evalGHom_mk, eval_wordMap_phi]

/-- The point of a nondegenerate basic tower of {lean}`J` rounds over a solution {lean}`β` of a
standard orientable quadratic equation $`S = 1` over a CSA group with the big powers property is a
point of the coordinate group: every word of the radical of {lean}`S` vanishes at it. For $`J = 2`
this says that the homomorphism $`\lambda_\beta : G_{R(S)} \to G(U, T)` of \[IFT\], §7.2,
Proposition 4, is defined. -/
theorem eval_basicTower_eq_one_of_mem_Rad (hBP : Group.IsBP G) (hCSA : Group.IsCSA G)
    {S : Quadratic.Standard G X} (hS : S.IsOrientable) {β : X → G}
    (hβ : β ∈ V (.id G) {S.toWord}) (J : ℕ)
    (hnd : (⟨G, .id G, β⟩ : TowerStage.{u, v, u} G X).IsNondegenerate
      (List.replicate J (basicSeqData S hS)).flatten) {w : GX G X}
    (hw : w ∈ Rad (.id G) {S.toWord}) :
    eval (basicTower S hS β J).coeff (basicTower S hS β J).point w = 1 := by
  rw [basicTower_def]
  exact eval_twistTower_eq_one_of_mem_Rad (P := ⟨G, .id G, β⟩) hBP hCSA hnd
    (fun _ => mapsTo_twistHom_Rad_of_mem_replicate_basicSeqData (.id G) hS) hβ hw

/-- For a nondegenerate basic tower of {lean}`J` rounds over a solution {lean}`β` of a standard
orientable quadratic equation $`S = 1` over a CSA group with the big powers property, the retraction
with exponents {lean}`p`, a tuple no longer than the tower, composed with the map
{name}`twistTowerGHom` from the coordinate group (for $`J = 2`, $`\lambda_\beta`), is evaluation at
the solution $`\varphi_{j,p} \beta` of {lean}`S` (\[IFT\], p. 104:
$`\lambda_\beta \xi_p = \varphi_{2K,p} \beta`). -/
theorem towerRetraction_twistTowerGHom_replicate_basicSeqData (hBP : Group.IsBP G)
    (hCSA : Group.IsCSA G) {S : Quadratic.Standard G X} (hS : S.IsOrientable) {β : X → G}
    (hβ : β ∈ V (.id G) {S.toWord}) {J : ℕ}
    (hnd : (⟨G, .id G, β⟩ : TowerStage.{u, v, u} G X).IsNondegenerate
      (List.replicate J (basicSeqData S hS)).flatten) {p : List ℕ}
    (hp : p.length ≤ (List.replicate J (basicSeqData S hS)).flatten.length)
    (q : CoordGroup (.id G) {S.toWord}) :
    towerRetraction (List.replicate J (basicSeqData S hS)).flatten ⟨G, .id G, β⟩ p
        (twistTowerGHom hBP hCSA hnd
          (fun _ => mapsTo_twistHom_Rad_of_mem_replicate_basicSeqData (.id G) hS) hβ q) =
      CoordGroup.evalGHom _ (twistPoint_mem_V hS hβ p) q := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  rw [towerRetraction_twistTowerGHom _ _ _ _ _ hp, CoordGroup.evalGHom_mk, CoordGroup.evalGHom_mk,
    eval_wordMap_phi, eval_twistPoint, List.map_flatten, List.map_replicate,
    map_toMulAut_basicSeqData]
  obtain rfl | hJ := eq_or_ne J 0
  · -- The tower of no rounds has no steps, so the only exponent tuple is empty.
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hp)
    simp [phi_nil]
  · rw [phi_flatten_replicate _ hJ]

end TauCeti.GroupAlgGeom.Lift
