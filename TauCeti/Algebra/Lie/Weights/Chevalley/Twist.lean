/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.Automorphism
public import TauCeti.Algebra.Lie.Weights.Chevalley.System
public import TauCeti.Algebra.Lie.Weights.StructureConstant.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# Rescaling a normalised system against an automorphism inverting the Cartan subalgebra

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field $`K` of
characteristic zero, let $`H` be a splitting Cartan subalgebra, and let $`\omega` be a Lie
automorphism of $`L` acting by $`-1` on $`H`. Such an $`\omega` inverts every weight, so it carries
the root space of $`\alpha` onto the root space of $`-\alpha`; since those spaces are lines, a
normalised family $`x` of root vectors is scaled by $`\omega`:

$$`\omega(x(\alpha)) = c(\alpha) \cdot x(-\alpha).`

A *Chevalley system* is the special case $`c \equiv -1`, which is what
{name (scope := "TauCeti.Algebra.Lie.Weights.Chevalley.Involution")}`TauCeti.IsSl2System.isChevalleyNormalized_iff_exists_isChevalleySystem`
shows to be the same thing as having the Chevalley integers $`\pm(p + 1)` as structure constants.
The family in hand need not satisfy $`c \equiv -1`, and this file is about what has to be true for a
rescaling of it to.

Two facts govern the scalars, and both are proved here.

_They are almost multiplicative._ Applying $`\omega` to
$`[x(\alpha), x(\beta)] = N(\alpha, \beta) \cdot x(\gamma)` for $`\gamma = \alpha + \beta` gives

```
c γ * N(α, β) = c α * c β * N(-α, -β),
```

and multiplying by $`N(\alpha, \beta)` turns the right-hand factor into the invariant
$`N(\alpha, \beta) N(-\alpha, -\beta) = -(p + 1)^2` of
{name}`TauCeti.IsSl2System.structureConstant_mul_structureConstant_neg_neg`. So $`-c \gamma` differs
from $`(-c \alpha) (-c \beta)` by the square $`((p + 1) / N(\alpha, \beta))^2`, and the integrality
of $`N(\alpha, \beta)` is _exactly_ the equation $`c(\gamma) = -(c(\alpha) \cdot c(\beta))`. In
particular the square class of $`-c \alpha` is multiplicative along root sums, which is the
induction step of a reduction to the simple roots.

_Square roots of them rescale the family._ Rescaling $`x \alpha` to $`s \alpha \cdot x \alpha`
preserves the normalisation exactly when $`s(\alpha) \cdot s(-\alpha) = 1`, and it multiplies
$`c \alpha` by $`s \alpha^2`. So $`c \alpha` can be moved to $`-1` precisely when $`-c \alpha` is a
square, and choosing one root out of each opposite pair with
{name}`TauCeti.exists_rootPairRepresentatives` makes the rescaling factors used at $`\alpha` and
$`-\alpha` inverse to each other. This is
{forward}`TauCeti.IsSl2System.exists_isChevalleySystem_of_forall_exists_sq`.

Together these reduce the existence of a Chevalley system for a given $`\omega` to the statement
that $`-c \alpha` is a square at every root, and make that statement multiplicative along root sums.
Two things are deliberately left out. The automorphism $`\omega` is an input and is not produced
here; and no induction over root heights is carried out, so the reduction of the square condition
from all roots to a base is available as a step and is not taken. Carter builds a Chevalley basis by
a different route, a sign recursion over the extraspecial pairs enumerated in
{module -checked}`TauCeti.LinearAlgebra.RootSystem.ExtraspecialPair`; going through an automorphism
is the route Bourbaki's definition of a Chevalley system suggests, and it is the one available when
the Chevalley involution is already visible on a presentation of $`L`.

## Main results

* {forward}`TauCeti.IsSl2System.ne_zero_of_map_eq_smul_neg`: a scalar by which the automorphism
  moves a root vector is nonzero.
* {forward}`TauCeti.IsSl2System.mul_eq_one_of_map_eq_smul_neg`: the scalars at $`\alpha` and
  $`-\alpha` are inverse.
* {name}`TauCeti.IsSl2System.mul_structureConstant_eq_of_map_eq_smul_neg`: the multiplicativity
  relation along a root sum.
* {forward}`TauCeti.IsSl2System.structureConstant_eq_natCast_or_eq_neg_natCast_iff_of_map_eq_smul_neg`:
  a structure constant is a Chevalley integer exactly when the scalars multiply up to the expected
  sign.
* {forward}`TauCeti.IsSl2System.neg_eq_mul_sq_of_map_eq_smul_neg` and
  {forward}`TauCeti.IsSl2System.isSquare_neg_of_map_eq_smul_neg`: the square class of $`-c \alpha`
  is multiplicative along root sums.
* {forward}`TauCeti.IsSl2System.exists_sq_map_eq_smul_neg_of_isSquare`: the bridge from that
  square-class statement to a square-root form of the root-vector equation.
* {forward}`TauCeti.IsSl2System.exists_isChevalleySystem_of_forall_exists_sq`: if every $`-c \alpha`
  is a square, the family rescales to a Chevalley system for $`\omega`.
* {forward}`TauCeti.exists_isChevalleySystem_of_isAlgClosed`: over an algebraically closed field
  every $`-c \alpha` is a square, so every automorphism inverting $`H` carries a Chevalley system.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapter VIII, §2, no. 4.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §25.2.
* R. W. Carter, _Simple Groups of Lie Type_, §§4.1--4.2.
-/

public section

namespace TauCeti

open LieAlgebra LieModule LieAlgebra.IsKilling

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

variable (ω : L ≃ₗ⁅K⁆ L) (hω : ∀ y ∈ H, ω y = -y)

/-! ## The scalars by which the automorphism moves a normalised family -/

namespace IsSl2System

variable {x : Weight K H L → L} (hx : IsSl2System x)

include hx

/-- A scalar witnessing the action of the automorphism on a root vector is nonzero. -/
theorem ne_zero_of_map_eq_smul_neg {α : Weight K H L} (hα : α.IsNonZero) {c : K}
    (hc : ω (x α) = c • x (-α)) : c ≠ 0 := by
  rintro rfl
  rw [zero_smul] at hc
  exact hx.ne_zero α hα (by simpa using congrArg ω.symm hc)

include hω in
/-- *The scalars at {lean}`α` and $`-\alpha` are inverse to one another.* This is the constraint the
normalisation $`[x(\alpha), x(-\alpha)] = \alpha^\vee` imposes on an opposite pair; the constraints
coming from a root sum are recorded separately below. -/
theorem mul_eq_one_of_map_eq_smul_neg {α : Weight K H L} (hα : α.IsNonZero) {c d : K}
    (hc : ω (x α) = c • x (-α)) (hd : ω (x (-α)) = d • x α) : c * d = 1 := by
  refine hx.mul_eq_one_of_map_eq_smul ω
    (LieSubalgebra.map_eq_self_of_forall_mem_apply_eq_neg ω hω) hα ?_ ?_
  · rwa [weightPerm_eq_neg ω hω]
  · rwa [weightPerm_eq_neg ω hω, neg_neg]

/-- *Integrality of a structure constant is multiplicativity of the scalars.* The structure constant
at $`(\alpha, \beta)` is one of the Chevalley integers $`\pm(p + 1)` exactly when the scalar at
$`\gamma = \alpha + \beta` is the negative of the product of the scalars at {lean}`α` and {lean}`β`.

Taking every scalar to be $`-1`, which is what a Chevalley system does, makes the right-hand
condition hold at every root sum; this is the mechanism behind
{name (scope := "TauCeti.Algebra.Lie.Weights.Chevalley.Involution")}`TauCeti.IsSl2System.isChevalleyNormalized_iff_exists_isChevalleySystem`.
-/
theorem structureConstant_eq_natCast_or_eq_neg_natCast_iff_of_map_eq_smul_neg
    (α β γ : Weight K H L) (hα : α.IsNonZero) (hβ : β.IsNonZero) (hγ : γ.IsNonZero)
    (hαβ : (γ : H → K) = (α : H → K) + β) {a b c : K}
    (ha : ω (x α) = a • x (-α)) (hb : ω (x β) = b • x (-β)) (hc : ω (x γ) = c • x (-γ)) :
    (hx.structureConstant α β γ hγ hαβ = ((chainBotCoeff α β + 1 : ℕ) : K) ∨
        hx.structureConstant α β γ hγ hαβ = -((chainBotCoeff α β + 1 : ℕ) : K)) ↔
      c = -(a * b) := by
  rw [← hx.structureConstant_neg_neg_eq_neg_iff α β γ hα hβ hγ hαβ]
  have h₁ := hx.mul_structureConstant_eq_of_map_eq_smul_neg α β γ hγ hαβ ω.toLieHom ha hb hc
  have hN := hx.structureConstant_ne_zero α β γ hγ hαβ hα hβ
  have hab : a * b ≠ 0 :=
    mul_ne_zero (hx.ne_zero_of_map_eq_smul_neg ω hα ha)
      (hx.ne_zero_of_map_eq_smul_neg ω hβ hb)
  refine ⟨fun h ↦ mul_right_cancel₀ hN ?_, fun h ↦ mul_left_cancel₀ hab ?_⟩
  · rw [h₁, h]
    ring
  · rw [← h₁, h]
    ring

/-- *The square class of the negated scalar is multiplicative along a root sum.* The correcting
factor is the square of the ratio between the root-string coefficient and the structure constant. -/
theorem neg_eq_mul_sq_of_map_eq_smul_neg (e : L →ₗ⁅K⁆ L) (α β γ : Weight K H L) (hα : α.IsNonZero)
    (hβ : β.IsNonZero) (hγ : γ.IsNonZero) (hαβ : (γ : H → K) = (α : H → K) + β) {a b c : K}
    (ha : e (x α) = a • x (-α)) (hb : e (x β) = b • x (-β)) (hc : e (x γ) = c • x (-γ)) :
    -c = -a * -b *
      (((chainBotCoeff α β + 1 : ℕ) : K) / hx.structureConstant α β γ hγ hαβ) ^ 2 := by
  have hN := hx.structureConstant_ne_zero α β γ hγ hαβ hα hβ
  have h₁ := hx.mul_structureConstant_eq_of_map_eq_smul_neg α β γ hγ hαβ e ha hb hc
  have h₂ := hx.structureConstant_mul_structureConstant_neg_neg α β γ hα hβ hγ hαβ
  field_simp
  linear_combination -(hx.structureConstant α β γ hγ hαβ * h₁ + a * b * h₂)

/-- *If the negated scalars at {lean}`α` and {lean}`β` are squares, so is the one at
$`\alpha + \beta`.* Iterating this along a decomposition of a positive root into simple roots would
reduce the square condition of
{forward}`TauCeti.IsSl2System.exists_isChevalleySystem_of_forall_exists_sq` to the simple roots;
that induction is not carried out here. -/
theorem isSquare_neg_of_map_eq_smul_neg (e : L →ₗ⁅K⁆ L) (α β γ : Weight K H L) (hα : α.IsNonZero)
    (hβ : β.IsNonZero) (hγ : γ.IsNonZero) (hαβ : (γ : H → K) = (α : H → K) + β) {a b c : K}
    (ha : e (x α) = a • x (-α)) (hb : e (x β) = b • x (-β)) (hc : e (x γ) = c • x (-γ))
    (hsa : IsSquare (-a)) (hsb : IsSquare (-b)) : IsSquare (-c) := by
  rw [hx.neg_eq_mul_sq_of_map_eq_smul_neg e α β γ hα hβ hγ hαβ ha hb hc]
  exact (hsa.mul hsb).mul ⟨_, sq _⟩

/-! ## Rescaling to a Chevalley system -/

omit [CharZero K] hx in
/-- A square-class witness for the negated scalar can be rewritten as the square-root form used by
the rescaling construction. -/
theorem exists_sq_map_eq_smul_neg_of_isSquare {α : Weight K H L} {c : K}
    (e : L → L) (hc : e (x α) = c • x (-α)) (hsq : IsSquare (-c)) :
    ∃ t : K, e (x α) = -(t ^ 2) • x (-α) := by
  obtain ⟨t, ht⟩ := hsq.exists_sq
  refine ⟨t, hc.trans (congrArg (· • x (-α)) ?_)⟩
  simpa using congrArg Neg.neg ht

include hω in
/-- *A normalised family rescales to a Chevalley system when the negated scalars are squares.*
Writing $`\omega(x(\alpha)) = c(\alpha) \cdot x(-\alpha)`, the hypothesis is that $`-c \alpha` is a
square at every root; the conclusion is a normalised family $`y` with
$`\omega(y(\alpha)) = -y(-\alpha)`, that is, a Chevalley system for the given automorphism.

The constraint $`c(\alpha) \cdot c(-\alpha) = 1` forces the chosen square roots to satisfy
$`t(\alpha)^2 \cdot t(-\alpha)^2 = 1`. Choosing one root from each opposite pair with
{name}`TauCeti.exists_rootPairRepresentatives` then makes the rescaling factors used at $`\alpha`
and $`-\alpha` inverse, which keeps the normalisation $`[y(\alpha), y(-\alpha)] = \alpha^\vee`
intact. -/
theorem exists_isChevalleySystem_of_forall_exists_sq
    (hsq : ∀ α : Weight K H L, α.IsNonZero → ∃ t : K, ω (x α) = -(t ^ 2) • x (-α)) :
    ∃ y : Weight K H L → L, IsChevalleySystem ω y := by
  classical
  obtain ⟨s, hs⟩ := exists_rootPairRepresentatives K H (L := L)
  have key : ∀ α : Weight K H L, ∃ t : K, α.IsNonZero → ω (x α) = -(t ^ 2) • x (-α) := by
    intro α
    by_cases hα : α.IsNonZero
    · obtain ⟨t, ht⟩ := hsq α hα
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨1, fun h ↦ absurd h hα⟩
  choose t ht using key
  have htne : ∀ α : Weight K H L, α.IsNonZero → t α ≠ 0 := by
    intro α hα h₀
    have h := hx.ne_zero_of_map_eq_smul_neg ω hα (ht α hα)
    exact h (by simp [h₀])
  have hopp : ∀ α : Weight K H L, α.IsNonZero → ω (x (-α)) = -(t (-α) ^ 2) • x α := by
    intro α hα
    simpa using ht (-α) hα.neg
  have hsqmul : ∀ α : Weight K H L, α.IsNonZero → t α ^ 2 * t (-α) ^ 2 = 1 := by
    intro α hα
    have h := hx.mul_eq_one_of_map_eq_smul_neg ω hω hα (ht α hα) (hopp α hα)
    linear_combination h
  set u : Weight K H L → K := fun α ↦ if α ∈ s then (t α)⁻¹ else t (-α)
  have humem : ∀ α : Weight K H L, α ∈ s → u α = (t α)⁻¹ := fun _ h ↦ ite_eq_left h
  have hunot : ∀ α : Weight K H L, α ∉ s → u α = t (-α) := fun _ h ↦ ite_eq_right h
  have huneg : ∀ α : Weight K H L, α.IsNonZero → α ∈ s → u (-α) = t α := by
    intro α hα h
    rw [hunot _ ((hs α hα).1 h), neg_neg]
  have huneg' : ∀ α : Weight K H L, α.IsNonZero → α ∉ s → u (-α) = (t (-α))⁻¹ := by
    intro α hα h
    exact humem _ (not_not.1 fun h' ↦ h ((hs α hα).2 h'))
  have hu_mul : ∀ α : Weight K H L, α.IsNonZero → u α * u (-α) = 1 := by
    intro α hα
    by_cases h : α ∈ s
    · rw [humem α h, huneg α hα h, inv_mul_cancel₀ (htne α hα)]
    · rw [hunot α h, huneg' α hα h, mul_inv_cancel₀ (htne (-α) hα.neg)]
  have hu_key : ∀ α : Weight K H L, α.IsNonZero → u α * t α ^ 2 = u (-α) := by
    intro α hα
    by_cases h : α ∈ s
    · rw [humem α h, huneg α hα h]
      field_simp
    · rw [hunot α h, huneg' α hα h]
      have h₁ := hsqmul α hα
      have h₂ := htne (-α) hα.neg
      field_simp
      linear_combination h₁
  refine ⟨fun α ↦ u α • x α, ⟨hx.smul u hu_mul, fun α ↦ ?_⟩⟩
  by_cases hα : α.IsNonZero
  · rw [map_smul, ht α hα, smul_smul, mul_neg, hu_key α hα, neg_smul]
  · rw [hx.eq_zero_of_isZero α (not_not.1 hα),
      hx.eq_zero_of_isZero (-α) (not_not.1 hα).neg, smul_zero, smul_zero, map_zero, neg_zero]

end IsSl2System

variable {ω} in
/-- *Chevalley systems over an algebraically closed field.* A Lie automorphism acting by $`-1` on a
splitting Cartan subalgebra carries a Chevalley system: the scalars $`c \alpha` with
$`\omega(x(\alpha)) = c(\alpha) \cdot x(-\alpha)` of any normalised family have square roots of
$`-c \alpha`, by which the family rescales. -/
theorem exists_isChevalleySystem_of_isAlgClosed [IsAlgClosed K] (hω : ∀ y ∈ H, ω y = -y) :
    ∃ x : Weight K H L → L, IsChevalleySystem ω x := by
  obtain ⟨x, hx⟩ := exists_isSl2System K H (L := L)
  refine hx.exists_isChevalleySystem_of_forall_exists_sq ω hω fun α hα ↦ ?_
  have hσ := LieSubalgebra.map_eq_self_of_forall_mem_apply_eq_neg ω hω
  obtain ⟨c, -, hc⟩ := hx.exists_map_eq_smul ω hσ hα
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
  exact ⟨t, by rw [hc, weightPerm_eq_neg ω hω, ht, neg_neg]⟩

end TauCeti
