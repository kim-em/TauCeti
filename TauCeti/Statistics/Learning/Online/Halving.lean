/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import TauCeti.Statistics.Learning.Online.MistakeBound
public import TauCeti.Statistics.Learning.Online.StandardOptimalLearner
import scripts.DocRoles

set_option doc.verso true

/-!
# The halving bound

The version space {forward_lean}`Set.versionSpace H s` of a class $`H` in
{forward_lean}`Set (X → Bool)` after a sequence $`s` of labelled examples, defined in
{module}`TauCeti.Statistics.Learning.Online.MistakeBound`, is the set of the members of $`H` that
give every example of $`s` its label. The halving learner predicts {name}`true` at $`x` exactly when
$`|V| \le 2 \cdot |\{h \in V \mid h(x) = \mathrm{true}\}|`, where $`V` is the version space and
$`|\cdot|` is {name}`Set.ncard`. On a finite version space this is the majority vote, with ties
broken towards {name}`true`. On an infinite version space the left side is $`0`, and the learner
predicts {name}`true`.

On a finite class, at each mistake the members that voted for the wrong label leave the version
space, and they are at least half of it. So after $`M` mistakes the version space has at most
$`|H| / 2^M` members. On a realizable sequence it is never empty, and the learner makes at most
$`\lfloor\log_2 |H|\rfloor` mistakes.

## Main definitions

* {forward_lean}`Set.halvingLearner H`: on a finite version space, the majority vote of the version
  space, ties to {name}`true`.

## Main results

* {forward}`Set.two_mul_ncard_versionSpace_append_singleton_le`: a mistake of the halving learner at
  least halves a finite version space.
* {forward}`Set.two_pow_mistakes_halvingLearner_mul_ncard_versionSpace_le`: on a finite class,
  $`2^M \cdot |\operatorname{versionSpace}(H, s)| \le |H|`, where $`M` is the number of mistakes of
  the halving learner on $`s`.
* {forward}`Set.mistakeBound_halvingLearner_le`: the halving bound,
  $`\operatorname{mistakeBound}(\operatorname{halvingLearner}(H), H) \le \lfloor \log_2 |H| \rfloor`
  for a finite class $`H`.
* {forward}`Set.mistakeBound_halvingLearner_univ`: on the class of all classifiers on $`X`, the
  halving learner has mistake bound the number of elements of $`X`. By Littlestone's theorem no
  learner does better, and on a finite type the halving bound is attained.

The finiteness of $`H` is necessary: {name}`Set.ncard` is $`0` on an infinite set, so the right-hand
side is then $`0`, while the halving learner on the thresholds
{forward_lean}`fun x : ℕ => decide (x < a)` on $`\mathbb{N}` predicts {name}`true` in round $`0` and
errs on the realizable sequence {lean}`[(0, false)]`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Theorem 21.3.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, _Foundations of Machine Learning_, 2nd ed.,
  MIT Press (2018), Theorem 8.1.
-/

public section

namespace Set

open TauCeti

variable {X : Type*}

/-- The halving learner of the class {lean}`H`: it predicts {name}`true` at $`x` exactly when
{forward_lean}`(versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard`. On a
finite version space this is the majority vote, with ties to {name}`true`. On an infinite version
space the left side is $`0`, and the learner predicts {name}`true`. -/
noncomputable def halvingLearner (H : Set (X → Bool)) : Learner X := fun s x ↦
  decide ((versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard)

/-- The halving learner predicts {name}`true` at {lean}`x` exactly when
{lean}`(versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard`. For a finite
version space, this says that at least half of its members are {name}`true` at {lean}`x`. -/
@[simp]
theorem halvingLearner_eq_true_iff {H : Set (X → Bool)} {s : List (X × Bool)} {x : X} :
    halvingLearner H s x = true ↔
      (versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard := by
  simp [halvingLearner]

/-- A mistake of the halving learner at least halves a finite version space. -/
theorem two_mul_ncard_versionSpace_append_singleton_le {H : Set (X → Bool)}
    {s : List (X × Bool)} {x : X} {y : Bool} (hs : (versionSpace H s).Finite)
    (hy : halvingLearner H s x ≠ y) :
    2 * (versionSpace H (s ++ [(x, y)])).ncard ≤ (versionSpace H s).ncard := by
  rw [versionSpace_append_singleton]
  have hsplit : {h ∈ versionSpace H s | h x = true}.ncard +
      {h ∈ versionSpace H s | h x = false}.ncard = (versionSpace H s).ncard := by
    have hfalse : {h ∈ versionSpace H s | h x = false} =
        versionSpace H s \ {h | h x = true} := by
      ext h
      simp
    rw [hfalse]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {h | h x = true} hs
  cases y with
  | false =>
    rw [ne_eq, Bool.not_eq_false, halvingLearner_eq_true_iff] at hy
    omega
  | true =>
    rw [ne_eq, halvingLearner_eq_true_iff] at hy
    omega

/-- On a finite class, after $`M` mistakes of the halving learner on {lean}`s`, the version space
has at most $`|H| / 2^M` members: $`2^M \cdot |\operatorname{versionSpace}(H, s)| \le |H|`. -/
theorem two_pow_mistakes_halvingLearner_mul_ncard_versionSpace_le (H : Set (X → Bool))
    (hH : H.Finite) (s : List (X × Bool)) :
    2 ^ mistakes (halvingLearner H) s * (versionSpace H s).ncard ≤ H.ncard := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s p ih =>
    obtain ⟨x, y⟩ := p
    have hs : (versionSpace H s).Finite := hH.subset (versionSpace_subset H s)
    rw [mistakes_append_singleton]
    by_cases hp : halvingLearner H s x = y
    · simp only [hp, ↓reduceIte, add_zero]
      exact (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (versionSpace_append_subset H s _)
        hs)).trans ih
    · simp only [hp, ↓reduceIte, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _
        (two_mul_ncard_versionSpace_append_singleton_le hs hp)).trans ih

/-- *The halving bound.* On a finite class {lean}`H`, the halving learner makes at most
$`\lfloor\log_2 |H|\rfloor` mistakes on every sequence realizable by {lean}`H`. -/
theorem mistakeBound_halvingLearner_le (H : Set (X → Bool)) (hH : H.Finite) :
    mistakeBound (halvingLearner H) H ≤ (Nat.log 2 H.ncard : ℕ∞) := by
  refine mistakeBound_le_iff.2 fun s hs ↦ ?_
  have hV : 0 < (versionSpace H s).ncard :=
    (Set.ncard_pos (hH.subset (versionSpace_subset H s))).2
      (isRealizable_iff_versionSpace_nonempty.1 hs)
  exact_mod_cast Nat.le_log_of_pow_le one_lt_two
    ((Nat.le_mul_of_pos_right _ hV).trans
      (two_pow_mistakes_halvingLearner_mul_ncard_versionSpace_le H hH s))

/-- On the class of all classifiers on {lean}`X`, the halving learner makes at most as many mistakes
as {lean}`X` has elements, and no learner does better: its mistake bound is the number of elements
of {lean}`X`, {lean}`(⊤ : ℕ∞)` when {lean}`X` is infinite. On a finite type this attains the halving
bound. -/
theorem mistakeBound_halvingLearner_univ :
    mistakeBound (halvingLearner univ) (univ : Set (X → Bool)) = ENat.card X := by
  refine le_antisymm ?_ (littlestoneDim_univ.symm.trans_le (littlestoneDim_le_mistakeBound _ _))
  cases finite_or_infinite X
  · exact (mistakeBound_halvingLearner_le _ (toFinite _)).trans_eq natCast_log_ncard_univ
  · simp [ENat.card_eq_top_of_infinite]

end Set
