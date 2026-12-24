/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Cohesive
public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Low
import scripts.DocRoles

set_option doc.verso true

/-!
# Instance–solution problems

Reverse mathematics compares theorems of the form
$`\forall X\, (\varphi(X) \to \exists Y\, \psi(X, Y))` through the _problems_ they pose: an instance
$`X` is a set of naturals satisfying $`\varphi`, and its solutions are the sets $`Y` satisfying
$`\psi(X, Y)`. This file sets up these problems extensionally, records which ones are total and
which collections of sets ($`\omega`-models) satisfy them, and introduces the basic measures of how
hard their solutions are to compute.

A {forward (full := TauCeti.ReverseMathematics.Problem)}`Problem` consists of a collection of
instances and, for each set $`X`, a collection of solutions, required to be empty when $`X` is not
an instance. This normalisation makes problems extensional: two problems with the same instances and
the same solutions to each instance are equal
({forward (full := TauCeti.ReverseMathematics.Problem.ext)}`Problem.ext`,
{forward (full := TauCeti.ReverseMathematics.Problem.ext_iff_of_instances)}`Problem.ext_iff_of_instances`).
The smart constructor {forward (full := TauCeti.ReverseMathematics.Problem.of)}`Problem.of`
restricts an arbitrary solution assignment to the instances.

The complexity predicates compare solutions with the instance, relative to an arbitrary base set
$`A` computing the instance:

* {forward}`TauCeti.ReverseMathematics.Problem.AdmitsComputableSolutions` of $`P`: every instance
  $`X` has a solution computable from $`X`;
* {forward}`TauCeti.ReverseMathematics.Problem.CodesJump` of $`P`: relative to every $`A`, some
  $`A`-computable instance has only solutions $`Y` such that $`Y \oplus A` computes the jump $`A'`;
* {forward}`TauCeti.ReverseMathematics.Problem.AdmitsConeAvoidance` of $`P`: whenever $`A` does not
  compute $`C`, every $`A`-computable instance has a solution $`Y` such that $`Y \oplus A` still
  does not compute $`C`;
* {forward}`TauCeti.ReverseMathematics.Problem.AdmitsLowSolutions` of $`P`: every $`A`-computable
  instance has a solution $`Y` with $`(Y \oplus A)' \le_T A'`.

Computable solutions give low solutions and cone avoidance, while coding the jump rules out all
three
({forward (full := TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsLowSolutions)}`Problem.CodesJump.not_admitsLowSolutions`,
{forward (full := TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsConeAvoidance)}`not_admitsConeAvoidance`,
{forward (full := TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsComputableSolutions)}`not_admitsComputableSolutions`).

The benchmark problems treated here are the identity problem
{forward (full := TauCeti.ReverseMathematics.Problem.id)}`Problem.id`, the Turing jump problem
{forward (full := TauCeti.ReverseMathematics.Problem.tj)}`Problem.tj`, and the cohesiveness problem
{forward (full := TauCeti.ReverseMathematics.Problem.coh)}`Problem.coh`. Every instance of
$`\mathsf{COH}`, a sequence of sets coded as the columns of a set $`R`, has a cohesive solution
({forward (full := TauCeti.ReverseMathematics.Problem.coh_isTotal)}`Problem.coh_isTotal`).

## Main definitions

* {forward}`TauCeti.ReverseMathematics.Problem`: an extensional instance–solution problem on
  {lean}`Set ℕ`.
* {forward}`TauCeti.ReverseMathematics.Problem.of`: the problem with given instances and solutions.
* {forward}`TauCeti.ReverseMathematics.Problem.IsTotal`: every instance has a solution.
* {forward}`TauCeti.ReverseMathematics.ModelsProblem`: the $`\omega`-model $`S` satisfies the
  problem $`P`.
* {forward}`TauCeti.ReverseMathematics.Problem.AdmitsComputableSolutions`,
  {forward}`TauCeti.ReverseMathematics.Problem.CodesJump`,
  {forward}`TauCeti.ReverseMathematics.Problem.AdmitsConeAvoidance`,
  {forward}`TauCeti.ReverseMathematics.Problem.AdmitsLowSolutions`: complexity of solutions.
* {forward}`TauCeti.ReverseMathematics.Problem.id`,
  {forward}`TauCeti.ReverseMathematics.Problem.tj`,
  {forward}`TauCeti.ReverseMathematics.Problem.coh`: the identity, Turing jump and cohesiveness
  problems.

## Main results

* {forward}`TauCeti.ReverseMathematics.modelsProblem_univ_iff`: the full $`\omega`-model
  $`P(\mathbb{N})` satisfies a problem exactly when the problem is total.
* {forward}`TauCeti.ReverseMathematics.Problem.AdmitsComputableSolutions.admitsLowSolutions`,
  {forward}`TauCeti.ReverseMathematics.Problem.AdmitsComputableSolutions.admitsConeAvoidance`.
* {forward}`TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsConeAvoidance`,
  {forward}`TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsLowSolutions`,
  {forward}`TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsComputableSolutions`.
* {forward}`TauCeti.ReverseMathematics.Problem.id_admitsComputableSolutions`,
  {forward}`TauCeti.ReverseMathematics.modelsProblem_id`: the identity problem has computable
  solutions and every $`\omega`-model satisfies it.
* {forward}`TauCeti.ReverseMathematics.Problem.tj_codesJump`,
  {forward}`TauCeti.ReverseMathematics.modelsProblem_tj_iff`: the jump problem codes the jump, and
  an $`\omega`-model satisfies it exactly when it is closed under the jump.
* {forward}`TauCeti.ReverseMathematics.Problem.coh_isTotal`: every instance of $`\mathsf{COH}` has a
  cohesive solution.

## References

* D. D. Dzhafarov and C. Mummert, _Reverse Mathematics: Problems, Reductions, and Proofs_,
  Theory and Applications of Computability, Springer, 2022, Sections 3.1, 3.6, 4.6 and 8.4.
-/

public section

namespace TauCeti.ReverseMathematics

/-- An *instance–solution problem* on sets of naturals: a collection of
{forward (full := TauCeti.ReverseMathematics.Problem.instances)}`instances` and, for each set $`X`,
a collection of {forward (full := TauCeti.ReverseMathematics.Problem.solutions)}`solutions`, which
is empty unless $`X` is an instance. The normalisation off the instances makes a problem determined
by its instances and the solutions to them ({forward}`Problem.ext_iff_of_instances`). -/
@[ext]
structure Problem where
  /-- The instances of the problem. -/
  instances : Set (Set ℕ)
  /-- The solutions to a set $`X`, empty unless $`X` is an instance. -/
  solutions : Set ℕ → Set (Set ℕ)
  /-- A set that is not an instance has no solutions. -/
  solutions_eq_empty_of_notMem : ∀ {X}, X ∉ instances → solutions X = ∅

namespace Problem

variable {P Q : Problem} {X Y : Set ℕ}

/-- Only instances have solutions. -/
theorem mem_instances_of_mem_solutions (h : Y ∈ P.solutions X) : X ∈ P.instances := by
  by_contra hX
  simp [P.solutions_eq_empty_of_notMem hX] at h

/-- Two problems with the same instances and the same solutions to each instance are equal. -/
theorem ext_iff_of_instances :
    P = Q ↔ P.instances = Q.instances ∧ ∀ X ∈ P.instances, P.solutions X = Q.solutions X := by
  refine ⟨fun h => h ▸ ⟨rfl, fun _ _ => rfl⟩, fun ⟨hi, hs⟩ => Problem.ext hi (funext fun X => ?_)⟩
  by_cases hX : X ∈ P.instances
  · exact hs X hX
  · rw [P.solutions_eq_empty_of_notMem hX,
      Q.solutions_eq_empty_of_notMem (hi ▸ hX : X ∉ Q.instances)]

/-- The problem with the given {name}`instances`, whose solutions to an instance $`X` are
{forward_lean}`solutions X`. -/
def of (instances : Set (Set ℕ)) (solutions : Set ℕ → Set (Set ℕ)) : Problem where
  instances := instances
  solutions X := {Y | X ∈ instances ∧ Y ∈ solutions X}
  solutions_eq_empty_of_notMem hX := by simp [hX]

@[simp]
theorem instances_of (I : Set (Set ℕ)) (s : Set ℕ → Set (Set ℕ)) : (of I s).instances = I :=
  (rfl)

@[simp]
theorem mem_solutions_of {I : Set (Set ℕ)} {s : Set ℕ → Set (Set ℕ)} :
    Y ∈ (of I s).solutions X ↔ X ∈ I ∧ Y ∈ s X :=
  Iff.rfl

/-- Every problem is obtained from its own instances and solutions by {name}`Problem.of`. -/
@[simp]
theorem of_instances_solutions (P : Problem) : of P.instances P.solutions = P :=
  Problem.ext rfl <| funext fun _ => Set.ext fun _ =>
    ⟨fun h => h.2, fun h => ⟨mem_instances_of_mem_solutions h, h⟩⟩

/-- A problem is *total* when every instance has a solution. -/
def IsTotal (P : Problem) : Prop :=
  ∀ X ∈ P.instances, (P.solutions X).Nonempty

theorem isTotal_iff : P.IsTotal ↔ ∀ X ∈ P.instances, (P.solutions X).Nonempty :=
  Iff.rfl

end Problem

/-- The *$`\omega`-model* {lean}`S` (a collection of sets of naturals) *satisfies* the problem
{lean}`P` when every instance of {lean}`P` in {lean}`S` has a solution in {lean}`S`. -/
def ModelsProblem (S : Set (Set ℕ)) (P : Problem) : Prop :=
  ∀ X ∈ P.instances, X ∈ S → ∃ Y ∈ P.solutions X, Y ∈ S

theorem modelsProblem_iff {S : Set (Set ℕ)} {P : Problem} :
    ModelsProblem S P ↔ ∀ X ∈ P.instances, X ∈ S → ∃ Y ∈ P.solutions X, Y ∈ S :=
  Iff.rfl

/-- The full $`\omega`-model of all sets of naturals satisfies a problem exactly when the problem is
total. -/
theorem modelsProblem_univ_iff {P : Problem} : ModelsProblem Set.univ P ↔ P.IsTotal := by
  simp [modelsProblem_iff, Problem.isTotal_iff, Set.Nonempty]

namespace Problem

variable {P : Problem}

/-! ### Complexity of solutions -/

/-- {lean}`P` *admits computable solutions* when every instance $`X` has a solution computable
from $`X`. -/
def AdmitsComputableSolutions (P : Problem) : Prop :=
  ∀ X ∈ P.instances, ∃ Y ∈ P.solutions X, TuringReducible Y.oracle X.oracle

theorem admitsComputableSolutions_iff :
    P.AdmitsComputableSolutions ↔
      ∀ X ∈ P.instances, ∃ Y ∈ P.solutions X, TuringReducible Y.oracle X.oracle :=
  Iff.rfl

/-- {lean}`P` *codes the jump* when relative to every set $`A` some $`A`-computable instance has
only solutions $`Y` for which $`Y \oplus A` computes the jump $`A'`. -/
def CodesJump (P : Problem) : Prop :=
  ∀ A : Set ℕ, ∃ X ∈ P.instances, TuringReducible X.oracle A.oracle ∧
    ∀ Y ∈ P.solutions X, TuringReducible A.jump.oracle (Y.join A).oracle

theorem codesJump_iff :
    P.CodesJump ↔ ∀ A : Set ℕ, ∃ X ∈ P.instances, TuringReducible X.oracle A.oracle ∧
      ∀ Y ∈ P.solutions X, TuringReducible A.jump.oracle (Y.join A).oracle :=
  Iff.rfl

/-- {lean}`P` *admits cone avoidance* when, for all sets $`A` and $`C` such that $`A` does not
compute $`C`, every $`A`-computable instance has a solution $`Y` such that $`Y \oplus A` does not
compute $`C`. -/
def AdmitsConeAvoidance (P : Problem) : Prop :=
  ∀ A C X : Set ℕ, ¬TuringReducible C.oracle A.oracle → X ∈ P.instances →
    TuringReducible X.oracle A.oracle →
      ∃ Y ∈ P.solutions X, ¬TuringReducible C.oracle (Y.join A).oracle

theorem admitsConeAvoidance_iff :
    P.AdmitsConeAvoidance ↔ ∀ A C X : Set ℕ, ¬TuringReducible C.oracle A.oracle →
      X ∈ P.instances → TuringReducible X.oracle A.oracle →
        ∃ Y ∈ P.solutions X, ¬TuringReducible C.oracle (Y.join A).oracle :=
  Iff.rfl

/-- {lean}`P` *admits low solutions* when, for every set $`A`, every $`A`-computable instance has a
solution $`Y` that is low over $`A`: the jump of $`Y \oplus A` is computable from $`A'`. -/
def AdmitsLowSolutions (P : Problem) : Prop :=
  ∀ A X : Set ℕ, X ∈ P.instances → TuringReducible X.oracle A.oracle →
    ∃ Y ∈ P.solutions X, TuringReducible (Y.join A).jump.oracle A.jump.oracle

theorem admitsLowSolutions_iff :
    P.AdmitsLowSolutions ↔ ∀ A X : Set ℕ, X ∈ P.instances → TuringReducible X.oracle A.oracle →
      ∃ Y ∈ P.solutions X, TuringReducible (Y.join A).jump.oracle A.jump.oracle :=
  Iff.rfl

/-- A computable instance of a problem admitting low solutions has a low solution. -/
theorem AdmitsLowSolutions.exists_low (hP : P.AdmitsLowSolutions) {X : Set ℕ}
    (hX : X ∈ P.instances) (hXc : ComputablePred (· ∈ X)) :
    ∃ Y ∈ P.solutions X, Y.Low := by
  obtain ⟨Y, hY, hlow⟩ := hP ∅ X hX ((Set.turingReducible_empty_iff X).2 hXc)
  exact ⟨Y, hY, Set.low_iff_jump_turingReducible.2
    ((Set.turingReducible_jump_jump Set.turingReducible_join_left).trans hlow)⟩

/-- Computable solutions are low over every set computing the instance. -/
theorem AdmitsComputableSolutions.admitsLowSolutions (hP : P.AdmitsComputableSolutions) :
    P.AdmitsLowSolutions := by
  intro A X hX hXA
  obtain ⟨Y, hY, hYX⟩ := hP X hX
  exact ⟨Y, hY, Set.turingReducible_jump_jump
    (Set.join_turingReducible (hYX.trans hXA) (TuringReducible.refl _))⟩

/-- Computable solutions avoid every cone the instance avoids. -/
theorem AdmitsComputableSolutions.admitsConeAvoidance (hP : P.AdmitsComputableSolutions) :
    P.AdmitsConeAvoidance := by
  intro A C X hCA hX hXA
  obtain ⟨Y, hY, hYX⟩ := hP X hX
  exact ⟨Y, hY, fun hC =>
    hCA (hC.trans (Set.join_turingReducible (hYX.trans hXA) (TuringReducible.refl _)))⟩

/-- A problem coding the jump does not admit cone avoidance. -/
theorem CodesJump.not_admitsConeAvoidance (hP : P.CodesJump) : ¬P.AdmitsConeAvoidance := by
  intro hca
  obtain ⟨X, hX, hXA, hsol⟩ := hP ∅
  obtain ⟨Y, hY, hYC⟩ :=
    hca ∅ (∅ : Set ℕ).jump X (Set.not_jump_turingReducible _) hX hXA
  exact hYC (hsol Y hY)

/-- A problem coding the jump does not admit low solutions. -/
theorem CodesJump.not_admitsLowSolutions (hP : P.CodesJump) : ¬P.AdmitsLowSolutions := by
  intro hlow
  obtain ⟨X, hX, hXA, hsol⟩ := hP ∅
  obtain ⟨Y, hY, hYlow⟩ := hlow ∅ X hX hXA
  exact Set.not_jump_turingReducible _ (hYlow.trans (hsol Y hY))

/-- A problem coding the jump does not admit computable solutions. -/
theorem CodesJump.not_admitsComputableSolutions (hP : P.CodesJump) :
    ¬P.AdmitsComputableSolutions :=
  fun h => hP.not_admitsConeAvoidance h.admitsConeAvoidance

/-! ### The identity problem -/

/-- The *identity problem* {name}`Id`: every set is an instance, and its unique solution is
itself. -/
def id : Problem :=
  of Set.univ fun X => {X}

@[simp]
theorem instances_id : id.instances = Set.univ :=
  (rfl)

@[simp]
theorem mem_solutions_id : Y ∈ id.solutions X ↔ Y = X := by
  simp [id]

/-- The identity problem is total. -/
theorem id_isTotal : id.IsTotal :=
  fun X _ => ⟨X, mem_solutions_id.2 rfl⟩

/-- The identity problem admits computable solutions: each instance is its own solution. -/
theorem id_admitsComputableSolutions : id.AdmitsComputableSolutions :=
  fun X _ => ⟨X, mem_solutions_id.2 rfl, TuringReducible.refl _⟩

/-- The identity problem admits low solutions. -/
theorem id_admitsLowSolutions : id.AdmitsLowSolutions :=
  id_admitsComputableSolutions.admitsLowSolutions

/-- The identity problem admits cone avoidance. -/
theorem id_admitsConeAvoidance : id.AdmitsConeAvoidance :=
  id_admitsComputableSolutions.admitsConeAvoidance

/-! ### The Turing jump problem -/

/-- The *Turing jump problem* $`\mathsf{TJ}`: every set $`X` is an instance, and its unique solution
is the jump $`X'`. -/
def tj : Problem :=
  of Set.univ fun X => {X.jump}

@[simp]
theorem instances_tj : tj.instances = Set.univ :=
  (rfl)

@[simp]
theorem mem_solutions_tj : Y ∈ tj.solutions X ↔ Y = X.jump := by
  simp [tj]

/-- The jump problem is total. -/
theorem tj_isTotal : tj.IsTotal :=
  fun X _ => ⟨X.jump, mem_solutions_tj.2 rfl⟩

/-- The jump problem codes the jump: the instance {lean}`A` has the jump $`A'` as its only solution.
-/
theorem tj_codesJump : tj.CodesJump := by
  intro A
  refine ⟨A, Set.mem_univ _, TuringReducible.refl _, fun Y hY => ?_⟩
  rw [mem_solutions_tj.1 hY]
  exact Set.turingReducible_join_left

/-- The jump problem does not admit computable solutions. -/
theorem tj_not_admitsComputableSolutions : ¬tj.AdmitsComputableSolutions :=
  tj_codesJump.not_admitsComputableSolutions

/-- The jump problem does not admit low solutions. -/
theorem tj_not_admitsLowSolutions : ¬tj.AdmitsLowSolutions :=
  tj_codesJump.not_admitsLowSolutions

/-- The jump problem does not admit cone avoidance. -/
theorem tj_not_admitsConeAvoidance : ¬tj.AdmitsConeAvoidance :=
  tj_codesJump.not_admitsConeAvoidance

end Problem

/-- Every $`\omega`-model satisfies the identity problem. -/
theorem modelsProblem_id (S : Set (Set ℕ)) : ModelsProblem S Problem.id :=
  fun X _ hXS => ⟨X, Problem.mem_solutions_id.2 rfl, hXS⟩

/-- An $`\omega`-model satisfies the jump problem exactly when it is closed under the jump. -/
theorem modelsProblem_tj_iff {S : Set (Set ℕ)} :
    ModelsProblem S Problem.tj ↔ ∀ X ∈ S, X.jump ∈ S := by
  simp [modelsProblem_iff]

namespace Problem

/-- The *cohesiveness problem* $`\mathsf{COH}`: every set $`R` is an instance, coding the sequence
of its columns $`R(i) = \{x \mid \langle i, x \rangle \in R\}`, and its solutions are the sets
cohesive for that sequence. -/
def coh : Problem :=
  of Set.univ fun R => {G | G.IsCohesive fun i => {x | Nat.pair i x ∈ R}}

@[simp]
theorem instances_coh : coh.instances = Set.univ :=
  (rfl)

@[simp]
theorem mem_solutions_coh {R G : Set ℕ} :
    G ∈ coh.solutions R ↔ G.IsCohesive fun i => {x | Nat.pair i x ∈ R} := by
  simp [coh]

/-- Every instance of $`\mathsf{COH}` has a cohesive solution. -/
theorem coh_isTotal : coh.IsTotal := fun R _ =>
  let ⟨G, hG⟩ := Set.exists_isCohesive fun i => {x | Nat.pair i x ∈ R}
  ⟨G, mem_solutions_coh.2 hG⟩

end Problem

end TauCeti.ReverseMathematics
