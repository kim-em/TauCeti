/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Ray
public import TauCeti.RepresentationTheory.LSPath.Distinguished
import TauCeti.Algebra.GroupWithZero.Action.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Root operators preserve velocities in a Weyl orbit

A Lakshmibai–Seshadri path of shape $`\lambda` runs along each of its segments at a constant
velocity in the Weyl orbit $`W \lambda`. Littelmann's lowering operator $`f_{\alpha}` reflects some
pieces of a path by $`s_{\alpha}` and translates the rest, so it changes velocities only by
$`s_{\alpha}`. Since $`W \lambda` is stable under $`s_{\alpha}`, the lowered path again runs at
velocities in $`W \lambda`, with the same total time. This file proves that statement, for the
raising operator $`e_{\alpha}` as well, and for an arbitrary set $`S` of velocities stable under the
reflection {name}`Module.preReflection` of $`x` and $`f`. This is the velocity half of Littelmann's
theorem that the root operators preserve the Lakshmibai–Seshadri paths of shape $`\lambda`; the
other half concerns the Bruhat order and the $`a`-chains between consecutive directions.

The proof lowers time–weight graphs. A timed presentation $`p` also presents a path in
$`\mathbb{k} \times V`, its graph, whose first coordinate is time; forgetting time gives the path
presented by $`p`. Lowering commutes with forgetting time, for the lifted root $`(0, x)` and coroot
form $`f \circ \operatorname{snd}` ({name}`TauCeti.PLPath.lower_ofSegments_map_snd`, the case
$`\chi = 0` of {name}`TauCeti.PLPath.lower_ofSegments_shiftTimed`). The reflection along $`(0, x)`
and $`f \circ \operatorname{snd}` keeps the time coordinate, so capped reflection of the graph cuts
each segment and its duration at the same fraction, and reflects the velocity of the initial piece
by $`s_{\alpha}`. The segments of the lowered graph thus have positive durations and velocities in
$`S`, and normalization has merged the adjacent ones of equal velocity: they form a distinguished
presentation of $`f_{\alpha} \pi` ({name}`TauCeti.PLPath.isDistinguished_normalize`). When no two
distinct points of $`S` lie in the same ray, this is the distinguished presentation of
$`f_{\alpha} \pi`.

## Main results

* {forward}`TauCeti.PLPath.isDistinguished_segments_of_lower_eq_some`: if $`S` is stable under
  $`s = \operatorname{preReflection}(x, f)`, the segments of the lowered graph of a duration-one
  timed presentation with velocities in $`S` form a distinguished presentation for $`S`.
* {forward}`TauCeti.PLPath.hasDistinguished_of_lower_eq_some`,
  {forward}`TauCeti.PLPath.hasDistinguished_of_raise_eq_some`: *the root operators preserve paths
  with a distinguished presentation for a reflection-stable set $`S`*.
* {forward}`TauCeti.PLPath.distinguished_of_lower_eq_some`: the distinguished presentation of
  $`f_{\alpha} \pi` is the segment list of the lowered graph of the distinguished presentation of
  $`\pi`.
* {forward}`TauCeti.PLPath.lower_shiftDistinguished`: *lowering commutes with the central shift* by
  a vector annihilated by the coroot form.
* {forward}`TauCeti.LSPath.hasDistinguished_of_lower_eq_some`,
  {forward}`TauCeti.LSPath.hasDistinguished_of_raise_eq_some`: lowering or raising an LS path of
  shape $`\lambda` along any root gives a path with velocities in the Weyl orbit $`W \lambda`.

## References

* P. Littelmann, _Paths and root operators in representation theory_, Ann. of Math. 142 (1995),
  §§1, 4.
-/

public section

namespace TauCeti.PLPath

open Module Set
open scoped Pointwise

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] {S : Set V} {p : List (𝕜 × V)} {π π' : PLPath 𝕜 V} {f : Dual 𝕜 V} {x : V}

/-! ### Lowering time–weight graphs -/

/-- *Lowered time–weight graphs are distinguished.* If {lean}`S` is stable under
$`s = \operatorname{preReflection}(x, f)` and {lean}`p` is a duration-one timed presentation with
velocities in {lean}`S`, the segments of the lowered time–weight graph of {lean}`p` form a
distinguished presentation for {lean}`S`. -/
theorem isDistinguished_segments_of_lower_eq_some (hS : MapsTo (preReflection x f) S S)
    (hp : IsTimed p) (hd : duration p = 1) (hpS : ∀ z ∈ p, z.1⁻¹ • z.2 ∈ S)
    {Γ : PLPath 𝕜 (𝕜 × V)}
    (h : lower (f.comp (LinearMap.snd 𝕜 𝕜 V)) (0, x) (ofSegments 𝕜 p) = some Γ) :
    IsDistinguished S Γ.segments := by
  rw [lower_ofSegments, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  rw [listLower_def] at hq
  split_ifs at hq
  cases hq
  rw [segments_ofSegments]
  refine isDistinguished_normalize (fun z hz hz0 ↦ ?_) ?_
  -- Capped reflection of the graph cuts segments at fractions in `[0, 1]` and reflects some
  -- pieces along `(0, x)` and `f ∘ snd`, which keeps durations and reflects velocities by `s`.
  -- The segments of positive duration and velocity in `S` are stable under positive rescaling
  -- and under the reflection of the graph.
  · refine mem_of_mem_reflectRecords (T := {z | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ S}) ?_ ?_
      (fun z hz ↦ ⟨isTimed_iff.1 hp z hz, hpS z hz⟩) hz hz0
    · rintro a ha z ⟨hz, hzS⟩
      exact ⟨by simpa using mul_pos ha hz, by rwa [Prod.inv_fst_smul_snd_smul ha.ne']⟩
    · rintro z ⟨hz, hzS⟩
      have hz' : preReflection (0, x) (f.comp (LinearMap.snd 𝕜 𝕜 V)) z =
          (z.1, preReflection x f z.2) := by
        ext <;> simp [preReflection_apply]
      rw [Set.mem_ofPred_eq, hz', ← map_smul]
      exact ⟨hz, hS hzS⟩
  · simpa [duration_eq_fst_sum, sum_reflectRecords] using hd

/-- *Lowering preserves distinguished presentations.* If {lean}`S` is stable under the reflection
$`s = \operatorname{preReflection}(x, f)` and {lean}`π` has a distinguished presentation for
{lean}`S`, so does $`f_{\alpha} \pi`. For a Lakshmibai–Seshadri path, {lean}`S` is the Weyl orbit
$`W \lambda`. -/
theorem hasDistinguished_of_lower_eq_some (h : HasDistinguished S π)
    (hS : MapsTo (preReflection x f) S S) (hπ : lower f x π = some π') :
    HasDistinguished S π' := by
  obtain ⟨p, hp, rfl⟩ := hasDistinguished_iff.1 h
  rw [lower_ofSegments_map_snd, Option.map_eq_some_iff] at hπ
  obtain ⟨Γ, hΓ, rfl⟩ := hπ
  have hΓd := isDistinguished_segments_of_lower_eq_some hS hp.isTimed hp.duration_eq_one
    hp.slope_mem hΓ
  simpa [map_def] using hΓd.hasDistinguished

/-- *The distinguished presentation of a lowered path.* If no two distinct points of {lean}`S` lie
in the same ray, {lean}`S` is stable under $`s = \operatorname{preReflection}(x, f)`, and {lean}`p`
is a distinguished presentation of $`\pi` for {lean}`S`, then the distinguished presentation of
$`f_{\alpha} \pi` is the segment list of the lowered time–weight graph of {lean}`p`. -/
theorem distinguished_of_lower_eq_some (hp : IsDistinguished S p)
    (hS : MapsTo (preReflection x f) S S) (hS' : S.Pairwise fun u v ↦ ¬ SameRay 𝕜 u v)
    (h : lower f x (ofSegments 𝕜 (p.map Prod.snd)) = some π') :
    ∃ Γ, lower (f.comp (LinearMap.snd 𝕜 𝕜 V)) (0, x) (ofSegments 𝕜 p) = some Γ ∧
      distinguished S π' = Γ.segments := by
  rw [lower_ofSegments_map_snd, Option.map_eq_some_iff] at h
  obtain ⟨Γ, hΓ, rfl⟩ := h
  refine ⟨Γ, hΓ, ?_⟩
  have hΓd := isDistinguished_segments_of_lower_eq_some hS hp.isTimed hp.duration_eq_one
    hp.slope_mem hΓ
  simpa [map_def] using distinguished_ofSegments hΓd hS'

/-! ### The raising operator -/

/-- *Raising preserves distinguished presentations.* If {lean}`S` is stable under the reflection
$`s = \operatorname{preReflection}(x, f)` and {lean}`π` has a distinguished presentation for
{lean}`S`, so does $`e_{\alpha} \pi`. -/
theorem hasDistinguished_of_raise_eq_some (h : HasDistinguished S π)
    (hS : MapsTo (preReflection x f) S S) (hπ : raise f x π = some π') :
    HasDistinguished S π' := by
  rw [raise_def, Option.map_eq_some_iff] at hπ
  obtain ⟨ρ, hρ, rfl⟩ := hπ
  -- The set `-S` is stable under the linear reflection `s` too.
  have hS' : MapsTo (preReflection x f) (-S) (-S) := fun u hu ↦ by
    simpa [Set.mem_neg, map_neg] using hS (Set.mem_neg.1 hu)
  simpa using (hasDistinguished_of_lower_eq_some h.reverse hS' hρ).reverse

/-! ### Root operators and the central shift -/

/-- *Lowering commutes with the central shift.* Suppose that no two distinct points of {lean}`S` lie
in the same ray, that {lean}`S` is stable under the reflection
$`s = \operatorname{preReflection}(x, f)`, and that {lean}`f` annihilates {lean}`χ`. If {lean}`π`
has a distinguished presentation for {lean}`S`, then lowering the shift of {lean}`π` by {lean}`χ` is
shifting the lowering of {lean}`π` by {lean}`χ`. -/
theorem lower_shiftDistinguished (h : HasDistinguished S π) (hS : MapsTo (preReflection x f) S S)
    (hS' : S.Pairwise fun u v ↦ ¬ SameRay 𝕜 u v) {χ : V} (hχ : f χ = 0) :
    lower f x (shiftDistinguished S χ π) = (lower f x π).map (shiftDistinguished S χ) := by
  obtain ⟨p, hp, rfl⟩ := hasDistinguished_iff.1 h
  rw [shiftDistinguished_ofSegments hp hS' χ, lower_ofSegments_shiftTimed p hχ x,
    lower_ofSegments_map_snd, Option.map_map]
  refine Option.map_congr fun Γ hΓ ↦ ?_
  -- The segments of the lowered time–weight graph `Γ` are the distinguished presentation of
  -- its projection, so the central shift of the projection is computed on them.
  have hΓd := isDistinguished_segments_of_lower_eq_some hS hp.isTimed hp.duration_eq_one
    hp.slope_mem hΓ
  have hΓχ : Γ.shiftGraph χ = ofSegments 𝕜 (shiftTimed χ Γ.segments) := by
    rw [← shiftGraph_ofSegments, ofSegments_segments]
  dsimp only [Function.comp_apply]
  rw [hΓχ, map_ofSegments, map_def]
  simpa using (shiftDistinguished_ofSegments hΓd hS' χ).symm

end TauCeti.PLPath

namespace TauCeti.LSPath

open Module RootPairing Set

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} [Finite ι] [P.IsReduced] {lam : M} (π : LSPath P b lam)
  {𝕜 : Type*} {V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] {f : M →+ V}

/-- *Lowering an LS path stays in the Weyl orbit.* For a height form {lean}`F` agreeing with the
coroot $`\alpha_i^\vee` on the weight lattice, lowering the realized LS path along the realized root
$`f \alpha_i` gives a path with a distinguished presentation for the realized orbit $`f(W \lambda)`.
-/
theorem hasDistinguished_of_lower_eq_some (i : ι) {F : Dual 𝕜 V}
    (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) {π' : PLPath 𝕜 V}
    (h : PLPath.lower F (f (P.root i)) (π.toPLPath 𝕜 f) = some π') :
    PLPath.HasDistinguished (range fun w : P.weylGroup ↦ f (w • lam)) π' := by
  have hS := P.mapsTo_preReflection_image_orbit_weylGroup i hF lam
  rw [MulAction.orbit, ← range_comp] at hS
  exact PLPath.hasDistinguished_of_lower_eq_some (π.hasDistinguished_toPLPath 𝕜 f) hS h

/-- *Raising an LS path stays in the Weyl orbit.* For a height form {lean}`F` agreeing with the
coroot $`\alpha_i^\vee` on the weight lattice, raising the realized LS path along the realized root
$`f \alpha_i` gives a path with a distinguished presentation for the realized orbit $`f(W \lambda)`.
-/
theorem hasDistinguished_of_raise_eq_some (i : ι) {F : Dual 𝕜 V}
    (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) {π' : PLPath 𝕜 V}
    (h : PLPath.raise F (f (P.root i)) (π.toPLPath 𝕜 f) = some π') :
    PLPath.HasDistinguished (range fun w : P.weylGroup ↦ f (w • lam)) π' := by
  have hS := P.mapsTo_preReflection_image_orbit_weylGroup i hF lam
  rw [MulAction.orbit, ← range_comp] at hS
  exact PLPath.hasDistinguished_of_raise_eq_some (π.hasDistinguished_toPLPath 𝕜 f) hS h

end TauCeti.LSPath
