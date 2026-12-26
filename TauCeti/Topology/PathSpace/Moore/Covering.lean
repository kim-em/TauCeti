/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.PathSpace.Moore.Comparison.FundamentalGroup
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting Moore paths along a covering map

Let $`p : E \to B` be a covering map. A Moore path in $`B` starting at $`p(e)` lifts to a unique
Moore path in $`E` starting at $`e`, of the same length
({forward}`IsCoveringMap.moorePath_eq_of_map_eq` for uniqueness). The lifts depend continuously on
the point and the path, so they form a lifting function for $`p` on Moore paths
({forward}`IsCoveringMap.mooreLiftingFunction`), and by uniqueness every lifting function of $`p` is
this one ({forward}`IsCoveringMap.subsingleton_mooreLiftingFunction`) and is transitive
({forward}`IsCoveringMap.isTransitive`).

The end point of the lift of $`\gamma` from $`e` is the image of $`e` under Mathlib's monodromy
{name}`IsCoveringMap.monodromy` along the homotopy class of $`\gamma`, read as a path on the unit
interval ({forward}`IsCoveringMap.target_lift_eq_monodromy`). So the transport $`F' \to F` from the
fibre of the Moore-path replacement to the fibre of $`p` is monodromy along the path of each pair
({forward}`IsCoveringMap.coe_transport_eq_monodromy`), and the strict action of the Moore loops on
the fibre is the monodromy action of the fundamental group
({forward}`IsCoveringMap.coe_fiberAct_eq_monodromy`,
{forward}`IsCoveringMap.coe_fiberAct_eq_monodromyPerm`). In particular a Moore loop acts on the
fibre only through its homotopy class
({forward}`IsCoveringMap.fiberAct_eq_of_fundamentalGroupHom_eq`).

The lift of a Moore path $`\gamma` from $`e` is read off Mathlib's homotopy lifting for covering
maps ({name}`IsCoveringMap.liftHomotopy`), applied to the family of paths $`t \mapsto \gamma(t m)`
on the unit interval, parametrized by the time $`m \ge 0` and the pair $`(e, \gamma)`: the end
points of these lifts, as $`m` varies, trace the lift of $`\gamma`.

The Moore loop analogue of Mathlib's identification of the higher homotopy groups of a covering
space with those of the base holds on the nose for double loops. A Moore loop at the unit of
$`\Omega_{p e} B` is a family of Moore loops in $`B` starting at the unit; lifting each of them from
$`e` gives Moore paths whose end points lie in the discrete fibre and depend continuously on the
family's parameter, so they all end at $`e`. Hence the double Moore loop map of $`p` is a
homeomorphism $`\Omega_1 \Omega_e E \simeq_{t} \Omega_1 \Omega_{p e} B`
({forward}`IsCoveringMap.doubleMooreLoopSpaceHomeomorph`). The single Moore loop map is not
surjective in general, since a loop in $`B` whose lift from $`e` does not close up has no preimage.

## Main results

* {forward}`IsCoveringMap.moorePath_eq_of_map_eq`: Moore paths in $`E` with the same source and the
  same image under $`p` are equal.
* {forward}`IsCoveringMap.mooreLiftingFunction`: the lifting function of a covering map on Moore
  paths.
* {forward}`IsCoveringMap.subsingleton_mooreLiftingFunction`, {forward}`IsCoveringMap.isTransitive`:
  it is the only lifting function of $`p`, and every lifting function of $`p` is transitive.
* {forward}`IsCoveringMap.target_lift_eq_monodromy`: lifts of Moore paths end at the monodromy.
* {forward}`IsCoveringMap.coe_transport_eq_monodromy`: transport along a lifting function is
  monodromy.
* {forward}`IsCoveringMap.coe_fiberAct_eq_monodromy`,
  {forward}`IsCoveringMap.coe_fiberAct_eq_monodromyPerm`: the action of the Moore loops on the fibre
  is the monodromy action of the fundamental group.
* {forward}`IsCoveringMap.doubleMooreLoopSpaceHomeomorph`: the double Moore loop map of a covering
  map is a homeomorphism.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Propositions 1.30 and 4.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 (transitive lifting
  functions).
-/

public noncomputable section

open scoped NNReal unitInterval
open unitInterval

namespace IsCoveringMap

open TauCeti

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (hp : IsCoveringMap p)

include hp

/-- *Moore paths lift uniquely along a covering map*: two Moore paths in {lean}`E` with the same
source and the same image under {lean}`p` are equal. -/
theorem moorePath_eq_of_map_eq {δ₁ δ₂ : MoorePath E} (hs : δ₁.source = δ₂.source)
    (h : δ₁.map p = δ₂.map p) : δ₁ = δ₂ := by
  have hfun : ⇑δ₁ = ⇑δ₂ :=
    hp.eq_of_comp_eq δ₁.continuous δ₂.continuous
      (funext fun t ↦ by simpa using congr($h t)) 0 (by simpa only [MoorePath.source_def] using hs)
  exact MoorePath.ext (by rw [← MoorePath.length_map p, h, MoorePath.length_map])
    (congrFun hfun)

/-! ### The lifting function -/

/-- The family of paths $`t \mapsto \gamma(t m)` on the unit interval, parametrized by the time $`m`
and the pair $`(e, \gamma)`. -/
private def timeHomotopy (p : C(E, B)) : C(I × (ℝ≥0 × MooreReplacement p), B) :=
  ⟨fun q ↦ q.2.2.path (toNNReal q.1 * q.2.1), by fun_prop⟩

/-- The lift of {name}`timeHomotopy` starting at the point $`e` of each pair $`(e, \gamma)`. -/
private def timeLift : C(I × (ℝ≥0 × MooreReplacement p), E) :=
  hp.liftHomotopy (timeHomotopy p) ⟨fun q ↦ q.2.point, by fun_prop⟩
    fun q ↦ by simp [timeHomotopy, ← MoorePath.source_def]

private theorem apply_timeLift (q : I × (ℝ≥0 × MooreReplacement p)) :
    p (timeLift hp q) = q.2.2.path (toNNReal q.1 * q.2.1) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) q

private theorem timeLift_zero (q : ℝ≥0 × MooreReplacement p) : timeLift hp (0, q) = q.2.point :=
  hp.liftHomotopy_zero _ _ _ q

/-- At time $`m = 0` the end point of the lifted path is the point of the pair: the lifted path lies
over a constant path, so it is constant. -/
private theorem timeLift_one_zero (x : MooreReplacement p) : timeLift hp (1, (0, x)) = x.point := by
  -- The lifted path at `m = 0` lies over the constant path at `γ 0`, so it is constant.
  have := hp.const_of_comp (g := fun t : I ↦ timeLift hp (t, (0, x))) (by fun_prop)
    (fun t t' ↦ by simp [apply_timeLift]) 1 0
  rw [this, timeLift_zero]

/-- Past the length of $`\gamma`, the end point of the lift no longer moves. -/
private theorem timeLift_one_of_length_le (x : MooreReplacement p) {s : ℝ≥0}
    (hs : x.path.length ≤ s) :
    timeLift hp (1, (s, x)) = timeLift hp (1, (x.path.length, x)) := by
  -- The end points over the times between `length γ` and `s` lie over the stopped part of `γ`.
  have := hp.const_of_comp
    (g := fun t : I ↦ timeLift hp (1, (x.path.length + toNNReal t * (s - x.path.length), x)))
    (by fun_prop)
    (fun t t' ↦ by
      simp only [apply_timeLift, toNNReal_one, one_mul]
      rw [x.path.apply_of_length_le le_self_add, x.path.apply_of_length_le le_self_add])
    1 0
  simpa [add_tsub_cancel_of_le hs] using this

/-- The lift of the Moore path of a pair $`(e, \gamma)` from $`e`. -/
private def mooreLift (x : MooreReplacement p) : MoorePath E where
  toFun s := timeLift hp (1, (s, x))
  continuous_toFun := by fun_prop
  length := x.path.length
  apply_of_length_le' _ hs := timeLift_one_of_length_le hp x hs

private theorem mooreLift_apply (x : MooreReplacement p) (s : ℝ≥0) :
    mooreLift hp x s = timeLift hp (1, (s, x)) :=
  rfl

private theorem length_mooreLift (x : MooreReplacement p) :
    (mooreLift hp x).length = x.path.length :=
  rfl

private theorem continuous_mooreLift : Continuous (mooreLift hp) :=
  MoorePath.continuous_iff.2
    ⟨(MoorePath.continuous_length.comp MooreReplacement.continuous_path).congr fun x ↦
        (length_mooreLift hp x).symm,
      ((timeLift hp).continuous.comp (continuous_const.prodMk
        (continuous_snd.prodMk continuous_fst))).congr fun q ↦ (mooreLift_apply hp q.1 q.2).symm⟩

/-- *The lifting function of a covering map on Moore paths*: a Moore path $`\gamma` in {lean}`B`
starting at $`p(e)` lifts to the unique Moore path in {lean}`E` starting at $`e` over $`\gamma`,
continuously in $`(e, \gamma)`. -/
def mooreLiftingFunction : MooreLiftingFunction p where
  toContinuousMap := ⟨mooreLift hp, continuous_mooreLift hp⟩
  source_apply' x := by
    rw [ContinuousMap.coe_mk, MoorePath.source_def, mooreLift_apply, timeLift_one_zero]
  map_apply' x := MoorePath.ext (by simp [length_mooreLift]) fun s ↦ by
    simp [mooreLift_apply, apply_timeLift]

/-- *The lift is characterized by its start and its image*: a Moore path in {lean}`E` is the lift of
{lean}`γ` from {lean}`e` exactly when it starts at {lean}`e` and lies over {lean}`γ`. -/
theorem eq_mooreLiftingFunction_lift_iff {δ : MoorePath E} {e : E} {γ : MoorePath B}
    (h : γ.source = p e) :
    δ = hp.mooreLiftingFunction.lift e γ h ↔ δ.source = e ∧ δ.map p = γ := by
  refine ⟨?_, fun ⟨hs, hm⟩ ↦ hp.moorePath_eq_of_map_eq (by simp [hs]) (by simp [hm])⟩
  rintro rfl
  simp

/-- *A covering map has a unique lifting function on Moore paths.* -/
theorem subsingleton_mooreLiftingFunction : Subsingleton (MooreLiftingFunction p) :=
  ⟨fun Φ Ψ ↦ MooreLiftingFunction.ext <| ContinuousMap.ext fun x ↦
    hp.moorePath_eq_of_map_eq ((Φ.source_apply' x).trans (Ψ.source_apply' x).symm)
      ((Φ.map_apply' x).trans (Ψ.map_apply' x).symm)⟩

/-- *Every lifting function of a covering map is transitive*: the lift of a concatenation and the
concatenation of the lifts are both lifts from the same point, so they agree. -/
theorem isTransitive (Φ : MooreLiftingFunction p) : Φ.IsTransitive :=
  ⟨fun e γ δ hγ h ↦ hp.moorePath_eq_of_map_eq (by simp) (by simp)⟩

/-! ### Lifts end at the monodromy -/

/-- The end point of the lift of {lean}`γ` is the monodromy along any path on the unit interval that
traces {lean}`γ` at constant speed. -/
private theorem coe_monodromy_eq_target_lift (Φ : MooreLiftingFunction p) {x y : B}
    (δ : Path x y) (e : p ⁻¹' {x}) (γ : MoorePath B) (h : γ.source = p e)
    (hδ : ∀ s, δ s = γ.toUnitPath s) :
    (hp.monodromy (.mk δ) e : E) = (Φ.lift e γ h).target := by
  refine (hp.monodromy_eq_apply_one (Γ := (Φ.lift e γ h).toUnitPath) (funext fun s ↦ ?_) ?_).trans
    (MoorePath.toUnitPath_one _)
  · rw [Function.comp_apply, hδ, MoorePath.toUnitPath_apply, MoorePath.toUnitPath_apply,
      Φ.length_lift, Φ.apply_lift]
  · rw [MoorePath.toUnitPath_zero, Φ.source_lift]

/-- *The lift of a Moore path along a covering map ends at its monodromy*: for every lifting
function {lean}`Φ` of {lean}`p`, the lift of a Moore path {lean}`γ` from {lean}`e` ends where
Mathlib's monodromy {name}`IsCoveringMap.monodromy` sends {lean}`e` along the homotopy class of
{lean}`γ`, read as a path on the unit interval. -/
theorem target_lift_eq_monodromy (Φ : MooreLiftingFunction p) (e : E) (γ : MoorePath B)
    (h : γ.source = p e) :
    (Φ.lift e γ h).target = hp.monodromy (.mk γ.toPath) ⟨e, h.symm⟩ :=
  (hp.coe_monodromy_eq_target_lift Φ γ.toPath ⟨e, h.symm⟩ γ h fun s ↦ by
    rw [MoorePath.toPath_apply, MoorePath.toUnitPath_apply]).symm

/-- *Transport along a lifting function of a covering map is monodromy*: a point $`(e, \gamma)` of
the fibre $`F'` of the Moore-path replacement is sent to the image of $`e` under the monodromy along
the homotopy class of $`\gamma`. -/
theorem coe_transport_eq_monodromy (Φ : MooreLiftingFunction p) (b : B)
    (x : MooreReplacement.Fiber p b) :
    (Φ.transport b x : E) =
      hp.monodromy (.mk x.val.path.toPath) ⟨x.val.point, x.val.source_path.symm⟩ := by
  rw [MooreLiftingFunction.coe_transport, hp.target_lift_eq_monodromy]

/-- *The action of the Moore loops on the fibre of a covering map is monodromy*: through any lifting
function, a Moore loop {lean}`ω` at {lean}`b` sends a point {lean}`f` of the fibre over {lean}`b` to
its image under the monodromy along the homotopy class of {lean}`ω`. -/
theorem coe_fiberAct_eq_monodromy (Φ : MooreLiftingFunction p) (b : B) (f : {e // p e = b})
    (ω : MooreLoopSpace B b) :
    (Φ.fiberAct b f ω : E) = hp.monodromy (.mk ω.toPath) ⟨f, f.property⟩ := by
  rw [MooreLiftingFunction.coe_fiberAct]
  exact (hp.coe_monodromy_eq_target_lift Φ ω.toPath ⟨f, f.property⟩ ω.toMoorePath _ fun s ↦ by
    rw [MooreLoopSpace.toPath_apply, MoorePath.toUnitPath_apply]).symm

/-- The action of the Moore loops on the fibre of a covering map, in terms of the fundamental group:
a Moore loop {lean}`ω` acts by Mathlib's monodromy permutation {name}`IsCoveringMap.monodromyPerm`
of the inverse of its multiplicative class {lean}`MooreLoopSpace.fundamentalGroupHom b ω`. The
inverse converts the right action of the Moore loops into the left action of the fundamental group.
-/
theorem coe_fiberAct_eq_monodromyPerm (Φ : MooreLiftingFunction p) (b : B) (f : {e // p e = b})
    (ω : MooreLoopSpace B b) :
    (Φ.fiberAct b f ω : E) =
      hp.monodromyPerm b (MooreLoopSpace.fundamentalGroupHom b ω)⁻¹ ⟨f, f.property⟩ := by
  rw [MooreLoopSpace.fundamentalGroupHom_apply, inv_inv, coe_monodromyPerm,
    hp.coe_fiberAct_eq_monodromy]

/-- *A Moore loop acts on the fibre of a covering map through its homotopy class*: two Moore
loops with the same class in the fundamental group act in the same way. -/
theorem fiberAct_eq_of_fundamentalGroupHom_eq (Φ : MooreLiftingFunction p) {b : B}
    {ω ω' : MooreLoopSpace B b}
    (h : MooreLoopSpace.fundamentalGroupHom b ω = MooreLoopSpace.fundamentalGroupHom b ω')
    (f : {e // p e = b}) :
    Φ.fiberAct b f ω = Φ.fiberAct b f ω' :=
  Subtype.ext <| by rw [hp.coe_fiberAct_eq_monodromyPerm, hp.coe_fiberAct_eq_monodromyPerm, h]

/-! ### Double Moore loops -/

variable (e : E)

/-- A Moore loop at {lean}`p e` in the family of a double Moore loop lifts to a Moore loop at
{lean}`e`: the end points of the lifts lie in the fibre over {lean}`p e` and vary continuously along
the family, which starts at the unit, so they stay at {lean}`e`. -/
private theorem target_lift_apply (Γ : MooreLoopSpace (MooreLoopSpace B (p e)) 1) (s : ℝ≥0) :
    (hp.mooreLiftingFunction.lift e (Γ.toMoorePath s).toMoorePath (by simp)).target = e := by
  have hconst := hp.const_of_comp
    (g := fun s ↦ (hp.mooreLiftingFunction.lift e (Γ.toMoorePath s).toMoorePath (by simp)).target)
    (MoorePath.continuous_target.comp <| hp.mooreLiftingFunction.continuous_lift continuous_const
      (MooreLoopSpace.continuous_toMoorePath.comp Γ.toMoorePath.continuous) fun _ ↦ by simp)
    (fun s s' ↦ by simp) s 0
  -- At time zero the family is at the unit, whose lift is the constant path at `e`.
  rw [hconst]
  simp

/-- The lift from {lean}`e` of the Moore loop at time {lean}`s` of a double Moore loop, as a Moore
loop at {lean}`e`. -/
private def liftLoop (Γ : MooreLoopSpace (MooreLoopSpace B (p e)) 1) (s : ℝ≥0) :
    MooreLoopSpace E e :=
  ⟨hp.mooreLiftingFunction.lift e (Γ.toMoorePath s).toMoorePath (by simp), by simp,
    target_lift_apply hp e Γ s⟩

private theorem continuous_liftLoop :
    Continuous fun q : MooreLoopSpace (MooreLoopSpace B (p e)) 1 × ℝ≥0 ↦ liftLoop hp e q.1 q.2 :=
  MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    hp.mooreLiftingFunction.continuous_lift continuous_const
      (MooreLoopSpace.continuous_toMoorePath.comp
        ((MooreLoopSpace.continuous_toMoorePath.comp continuous_fst).moorePath_eval
          continuous_snd)) fun _ ↦ by simp

/-- The lift of a double Moore loop in {lean}`B` at the unit to a double Moore loop in {lean}`E`. -/
private def doubleLift (Γ : MooreLoopSpace (MooreLoopSpace B (p e)) 1) :
    MooreLoopSpace (MooreLoopSpace E e) 1 where
  toMoorePath :=
    { toFun := liftLoop hp e Γ
      continuous_toFun := (continuous_liftLoop hp e).comp (continuous_const.prodMk continuous_id)
      length := Γ.toMoorePath.length
      apply_of_length_le' s hs := by
        have h : Γ.toMoorePath s = Γ.toMoorePath Γ.toMoorePath.length := by
          rw [Γ.toMoorePath.apply_of_length_le hs, MoorePath.target_def]
        exact MooreLoopSpace.ext (congrArg (fun γ : MooreLoopSpace B (p e) ↦
          hp.mooreLiftingFunction.lift e γ.toMoorePath (by simp)) h) }
  source_eq := MooreLoopSpace.ext <| by simp [MoorePath.source_def, liftLoop]
  target_eq := MooreLoopSpace.ext <| by simp [MoorePath.target_def, liftLoop]

private theorem doubleLift_apply (Γ : MooreLoopSpace (MooreLoopSpace B (p e)) 1) (s : ℝ≥0) :
    ((doubleLift hp e Γ).toMoorePath s).toMoorePath =
      hp.mooreLiftingFunction.lift e (Γ.toMoorePath s).toMoorePath (by simp) :=
  rfl

private theorem length_doubleLift (Γ : MooreLoopSpace (MooreLoopSpace B (p e)) 1) :
    (doubleLift hp e Γ).length = Γ.length := by
  rw [← MooreLoopSpace.length_toMoorePath, ← MooreLoopSpace.length_toMoorePath]
  rfl

private theorem continuous_doubleLift : Continuous (doubleLift hp e) :=
  MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <| MoorePath.continuous_iff.2
    ⟨MooreLoopSpace.continuous_length.congr fun Γ ↦ by
        rw [Function.comp_apply, MooreLoopSpace.length_toMoorePath, length_doubleLift],
      continuous_liftLoop hp e⟩

/-- *The double Moore loop map of a covering map is a homeomorphism*: postcomposition with {lean}`p`
identifies the double Moore loops $`\Omega_1 \Omega_e E` with $`\Omega_1 \Omega_{p e} B`. Its
inverse lifts each Moore loop of a double Moore loop in {lean}`B` from {lean}`e`. -/
def doubleMooreLoopSpaceHomeomorph :
    MooreLoopSpace (MooreLoopSpace E e) 1 ≃ₜ MooreLoopSpace (MooreLoopSpace B (p e)) 1 where
  toFun := MooreLoopSpace.map
    (MooreLoopSpace.map p (rfl : p e = p e)).toContinuousMap
    (map_one (MooreLoopSpace.map p (rfl : p e = p e)))
  invFun := doubleLift hp e
  left_inv Δ := MooreLoopSpace.ext <| MoorePath.ext (by simp [length_doubleLift])
      fun s ↦ MooreLoopSpace.ext <| by
    rw [doubleLift_apply]
    exact hp.moorePath_eq_of_map_eq (by simp) (by simp)
  right_inv Γ := MooreLoopSpace.ext <| MoorePath.ext (by simp [length_doubleLift])
      fun s ↦ MooreLoopSpace.ext <| by
    simp [doubleLift_apply]
  continuous_toFun := map_continuous _
  continuous_invFun := continuous_doubleLift hp e

@[simp]
theorem doubleMooreLoopSpaceHomeomorph_apply (Δ : MooreLoopSpace (MooreLoopSpace E e) 1) :
    hp.doubleMooreLoopSpaceHomeomorph e Δ =
      MooreLoopSpace.map
        (MooreLoopSpace.map p (rfl : p e = p e)).toContinuousMap
        (map_one (MooreLoopSpace.map p (rfl : p e = p e))) Δ :=
  (rfl)

/-- The inverse of {name}`doubleMooreLoopSpaceHomeomorph` lifts the Moore loop at each time from
{lean}`e`. -/
@[simp]
theorem toMoorePath_doubleMooreLoopSpaceHomeomorph_symm_apply
    (Γ : MooreLoopSpace (MooreLoopSpace B (p e)) 1) (s : ℝ≥0) :
    (((hp.doubleMooreLoopSpaceHomeomorph e).symm Γ).toMoorePath s).toMoorePath =
      (hp.mooreLiftingFunction).lift e (Γ.toMoorePath s).toMoorePath (by simp) :=
  doubleLift_apply hp e Γ s

end IsCoveringMap
