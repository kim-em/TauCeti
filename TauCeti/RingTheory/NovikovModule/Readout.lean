/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Leibniz
public import TauCeti.RingTheory.NovikovModule.Tensor.Basic
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Operator readout of count functionals

Counts of rigid moduli spaces with inputs in a graded complex $`X` (for instance the tensor product
$`C_1 \otimes C_2` of two Floer complexes) and output in a graded complex $`C_0` are naturally
functionals on $`X \otimes C_0^\vee`: the orientation of a moduli space is read off from an ordered
determinant sequence in which the inputs come first and the output enters through its dual. On
generators such a functional is a kernel $`\varphi : S \to S_0 \to R`, where $`\varphi(x, q)` is its
value on $`x \otimes q^\vee`. Operations, on the other hand, are given by operator kernels
$`t : S \to S_0 \to R`, where $`t(x, q)` is the coefficient of $`q` in the image of $`x`, as in
{name}`TauCeti.NovikovModule.kernelMap`.

The two are related by a coefficientwise sign involution of kernels
({forward (full := TauCeti.NovikovModule.kernelReadout)}`NovikovModule.kernelReadout`): the
coefficient at an output generator $`q` of degree $`d_0 q` is multiplied by $`(-1)^{d_0 q}`, and the
same formula converts functionals back to operators. It is not the ungraded transpose. The sign is
the one of the graded bidual map $`p \mapsto (f \mapsto (-1)^{|p| |f|} f(p))`; when $`C_0` is free
of finite rank in each degree this map is an isomorphism, and composing it with currying gives the
identification
$`\operatorname{Hom}(X, C_0) \cong \operatorname{Hom}(X, C_0^{\vee\vee}) \cong \operatorname{Hom}(X \otimes C_0^\vee, R)`.
For general complexes only the kernel-level involution is used here; no duality isomorphism is
claimed.

The differentials are the Koszul ones: $`C_0^\vee` carries
$`\delta_0^\vee f = -(-1)^{|f|} f \circ \delta_0`, the tensor product carries
$`\delta \otimes 1 + (-1)^{|x|} 1 \otimes \delta_0^\vee`, and the value at $`x \otimes q^\vee` of a
functional $`\psi` composed with this total differential is

$`\sum \delta(x, x') \psi(x', q) - (-1)^{d x + d_0 q} \sum \psi(x, p) \delta_0(p, q)`

({forward (full := TauCeti.NovikovModule.functionalBoundary)}`NovikovModule.functionalBoundary`). In
a count, the first sum collects the breakings at the inputs and the second the breakings at the
output. Operators of degree $`j` carry the Hom differential
$`D t = \delta_0 \circ t - (-1)^j t \circ \delta`. The readout intertwines the two
({forward (full := TauCeti.NovikovModule.functionalBoundary_kernelReadout)}`NovikovModule.functionalBoundary_kernelReadout`):

$`\psi \circ D = (-1)^{j + 1} (\text{readout of } D t)`  for $`\psi` the readout of $`t`.

This is the precise sense in which the operator sign equations follow from the ordered functional
conventions, without multiplying any count by an extra sign afterwards. A closed functional of
degree $`0` is the readout of a chain map
({forward (full := TauCeti.NovikovModule.functionalBoundary_kernelReadout_eq_zero_iff)}`NovikovModule.functionalBoundary_kernelReadout_eq_zero_iff`).
A functional of degree $`-1` whose boundary is the difference of two readouts is the readout of a
chain homotopy $`K` between the two operators, $`T - T' = \delta_0 \circ K + K \circ \delta`
({forward (full := TauCeti.NovikovModule.functionalBoundary_kernelReadout_eq_kernelReadout_iff)}`NovikovModule.functionalBoundary_kernelReadout_eq_kernelReadout_iff`).

For the product, the source is $`C_1 \otimes C_2` with total degree $`d_1 + d_2` and the Koszul
tensor differential {name}`TauCeti.NovikovModule.tensorDifferential`. A closed count functional of
degree $`0` then gives the Leibniz rule
$`\delta_0 (a \star b) = \delta_1 a \star b + (-1)^i a \star \delta_2 b` on completed combinations,
with the $`(-1)^i` of the tensor differential
({forward (full := TauCeti.NovikovModule.kernelMap_kernelProduct_eq_add_of_functionalBoundary_eq_zero)}`NovikovModule.kernelMap_kernelProduct_eq_add_of_functionalBoundary_eq_zero`).
For the exchange of inputs, a degree $`-1` functional whose boundary is the readout of $`n` minus
the readout of the exchanged kernel $`n'` with the Koszul sign $`(-1)^{d_1 p_1 d_2 p_2}` gives the
commutativity kernel identity consumed by
{name (scope := "TauCeti.RingTheory.NovikovModule.Commutativity")}`TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`
({forward (full := TauCeti.NovikovModule.sub_negOnePow_mul_eq_kernelComp_add_kernelComp_of_functionalBoundary)}`NovikovModule.sub_negOnePow_mul_eq_kernelComp_add_kernelComp_of_functionalBoundary`).

For associativity, the source is the triple tensor product $`(C_1 \otimes C_2) \otimes C_3` with its
Koszul differential. A degree $`-1` functional whose boundary is the readout of the composite kernel
of $`(a \star b) \star' c` minus the readout of that of $`a \star''' (b \star'' c)` gives the
associativity kernel identity consumed by
{name (scope := "TauCeti.RingTheory.NovikovModule.Associativity")}`TauCeti.NovikovModule.kernelProduct_kernelProduct_sub_kernelProduct_kernelProduct_of_mem_gradeBy`
({forward (full := TauCeti.NovikovModule.finsum_sub_finsum_eq_kernelComp_add_kernelComp_of_functionalBoundary)}`NovikovModule.finsum_sub_finsum_eq_kernelComp_add_kernelComp_of_functionalBoundary`).

The functional identities themselves are hypotheses: they are the boundary theorems for oriented
one-dimensional moduli spaces, which are not constructed here.

## Main definitions

* {forward}`TauCeti.NovikovModule.signTwist`: the twist of a functional by the signs
  $`(-1)^{e(q, p_0)}`.
* {forward}`TauCeti.NovikovModule.kernelReadout`: the graded identification of functional and
  operator kernels, a sign twist.
* {forward}`TauCeti.NovikovModule.functionalBoundary`: a functional kernel composed with the Koszul
  total differential of $`X \otimes C_0^\vee`.

## Main results

* {forward}`TauCeti.NovikovModule.functionalBoundary_kernelReadout`: the readout intertwines the Hom
  differential of operators with the boundary of functionals.
* {forward}`TauCeti.NovikovModule.kernelMap_kernelProduct_eq_add_of_functionalBoundary_eq_zero`: the
  Leibniz rule from a closed product functional.
* {forward}`TauCeti.NovikovModule.sub_negOnePow_mul_eq_kernelComp_add_kernelComp_of_functionalBoundary`:
  the commutativity homotopy identity from an exchange functional.
* {forward}`TauCeti.NovikovModule.finsum_sub_finsum_eq_kernelComp_add_kernelComp_of_functionalBoundary`:
  the associativity homotopy identity from a functional of the four-punctured sphere family.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and its orientations.
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, EMS (2008), Sections 11 and 12,
  on orientation lines and the signs of operations read off from them.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

variable {R S S₀ : Type*} [CommRing R]

section SignTwist

variable (e : S → S₀ → ℤ)

/-- The *sign twist* of a functional {lean}`ψ` on $`X \otimes C_0^\vee` by exponents {lean}`e`: the
functional $`(-1)^{e(q, p_0)} \psi(q, p_0)`. The operator readout
({forward}`TauCeti.NovikovModule.kernelReadout`) and the regradings of functionals from the raw to
the cochain grading
({name (scope := "TauCeti.RingTheory.NovikovModule.Regrade")}`TauCeti.NovikovModule.regradeProductFunctional`,
{name (scope := "TauCeti.RingTheory.NovikovModule.Regrade")}`TauCeti.NovikovModule.regradeTripleFunctional`)
are sign twists. -/
def signTwist (ψ : S → S₀ → R) (q : S) (p₀ : S₀) : R :=
  negOnePowCast R (e q p₀) * ψ q p₀

/-- A value of a sign twist. -/
theorem signTwist_apply (ψ : S → S₀ → R) (q : S) (p₀ : S₀) :
    signTwist e ψ q p₀ = negOnePowCast R (e q p₀) * ψ q p₀ :=
  (rfl)

/-- A sign twist is an involution. -/
@[simp]
theorem signTwist_signTwist (ψ : S → S₀ → R) : signTwist e (signTwist e ψ) = ψ := by
  funext q p₀
  rw [signTwist_apply, signTwist_apply, ← mul_assoc, negOnePowCast_mul_self, one_mul]

/-- A sign twist is injective. -/
theorem signTwist_injective : Injective (signTwist (R := R) e) :=
  LeftInverse.injective (g := signTwist e) (signTwist_signTwist e)

/-- Two functionals have equal sign twists exactly when they are equal. -/
@[simp]
theorem signTwist_inj {ψ ψ' : S → S₀ → R} : signTwist e ψ = signTwist e ψ' ↔ ψ = ψ' :=
  (signTwist_injective e).eq_iff

/-- The sign twist of the zero functional is zero. -/
@[simp]
theorem signTwist_zero : signTwist (R := R) e 0 = 0 := by
  funext q p₀
  simp [signTwist_apply]

/-- A sign twist is additive. -/
@[simp]
theorem signTwist_add (ψ ψ' : S → S₀ → R) :
    signTwist e (ψ + ψ') = signTwist e ψ + signTwist e ψ' := by
  funext q p₀
  simp [signTwist_apply, mul_add]

/-- A sign twist commutes with negation. -/
@[simp]
theorem signTwist_neg (ψ : S → S₀ → R) : signTwist e (-ψ) = -signTwist e ψ := by
  funext q p₀
  simp [signTwist_apply]

/-- A sign twist commutes with subtraction. -/
@[simp]
theorem signTwist_sub (ψ ψ' : S → S₀ → R) :
    signTwist e (ψ - ψ') = signTwist e ψ - signTwist e ψ' := by
  funext q p₀
  simp [signTwist_apply, mul_sub]

/-- A sign twist commutes with scalar multiplication. -/
@[simp]
theorem signTwist_smul (c : R) (ψ : S → S₀ → R) : signTwist e (c • ψ) = c • signTwist e ψ := by
  funext q p₀
  simp only [signTwist_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SignTwist

section Readout

/-- The *operator readout* of a functional kernel {lean}`φ` on $`X \otimes C_0^\vee`, for the degree
function {lean}`d₀` on the output generators: the operator kernel $`(-1)^{d_0 q} \varphi(x, q)`.
This is a coefficientwise sign involution, with the sign of the graded bidual map
$`p \mapsto (f \mapsto (-1)^{|p| |f|} f(p))`; when $`C_0` is free of finite rank in each degree it
induces the identification
$`\operatorname{Hom}(X \otimes C_0^\vee, R) \cong \operatorname{Hom}(X, C_0)`. It is the sign twist
by $`d_0 q`, so the API of {name}`TauCeti.NovikovModule.signTwist` (involution, injectivity,
linearity) applies to it; in particular the same formula converts operator kernels to functionals
({name}`NovikovModule.signTwist_signTwist`). -/
abbrev kernelReadout (d₀ : S₀ → ℤ) (φ : S → S₀ → R) : S → S₀ → R :=
  signTwist (fun _ q => d₀ q) φ

/-- A coefficient of the readout of a functional kernel. -/
theorem kernelReadout_apply (d₀ : S₀ → ℤ) (φ : S → S₀ → R) (x : S) (q : S₀) :
    kernelReadout d₀ φ x q = negOnePowCast R (d₀ q) * φ x q :=
  (rfl)

/-- The readout commutes with multiplication by a pointwise factor $`c(x, q)`. -/
theorem kernelReadout_mul_left (d₀ : S₀ → ℤ) (c φ : S → S₀ → R) :
    kernelReadout d₀ (c * φ) = c * kernelReadout d₀ φ := by
  funext x q
  simp only [kernelReadout_apply, Pi.mul_apply]
  ring

/-- Two kernels have equal readouts at a pair of generators exactly when they agree there. -/
@[simp]
theorem kernelReadout_apply_eq_kernelReadout_apply_iff {d₀ : S₀ → ℤ} {φ ψ : S → S₀ → R} {x : S}
    {q : S₀} : kernelReadout d₀ φ x q = kernelReadout d₀ ψ x q ↔ φ x q = ψ x q := by
  refine ⟨fun h => ?_, fun h => by rw [kernelReadout_apply, kernelReadout_apply, h]⟩
  simpa [kernelReadout_apply, ← mul_assoc] using congrArg (negOnePowCast R (d₀ q) * ·) h

end Readout

section Boundary

/-- The *boundary of a functional kernel* {lean}`ψ` on $`X \otimes C_0^\vee`: its value at
$`x \otimes q^\vee` after composing with the Koszul total differential
$`\delta \otimes 1 + (-1)^{|x|} 1 \otimes \delta_0^\vee`, where
$`\delta_0^\vee f = -(-1)^{|f|} f \circ \delta_0` and $`q^\vee` has degree $`-d_0 q`. Explicitly it
is $`\sum \delta(x, x') \psi(x', q) - (-1)^{d x + d_0 q} \sum \psi(x, p) \delta_0(p, q)`. -/
def functionalBoundary (d : S → ℤ) (d₀ : S₀ → ℤ) (δ : S → S → R) (δ₀ : S₀ → S₀ → R)
    (ψ : S → S₀ → R) (x : S) (q : S₀) : R :=
  kernelComp δ ψ x q - negOnePowCast R (d x + d₀ q) * kernelComp ψ δ₀ x q

/-- A value of the boundary of a functional kernel. -/
theorem functionalBoundary_apply (d : S → ℤ) (d₀ : S₀ → ℤ) (δ : S → S → R) (δ₀ : S₀ → S₀ → R)
    (ψ : S → S₀ → R) (x : S) (q : S₀) :
    functionalBoundary d d₀ δ δ₀ ψ x q =
      kernelComp δ ψ x q - negOnePowCast R (d x + d₀ q) * kernelComp ψ δ₀ x q :=
  (rfl)

variable {d : S → ℤ} {d₀ : S₀ → ℤ} {δ : S → S → R} {δ₀ : S₀ → S₀ → R} {j : ℤ}

/-- *The readout intertwines the differentials.* Let {lean}`t` be an operator kernel of degree
{lean}`j`, so $`t(x, p) \ne 0` only if $`d_0 p = d x + j`. Then the boundary of its readout is
$`(-1)^{j + 1}` times the readout of its Hom differential
$`D t = \delta_0 \circ t - (-1)^j t \circ \delta`, with kernel
$`\sum t(x, p) \delta_0(p, q) - (-1)^j \sum \delta(x, x') t(x', q)`. No degree condition on
{lean}`δ` or {lean}`δ₀` is needed. -/
theorem functionalBoundary_kernelReadout {t : S → S₀ → R}
    (ht : ∀ x p, t x p ≠ 0 → d₀ p = d x + j) (x : S) (q : S₀) :
    functionalBoundary d d₀ δ δ₀ (kernelReadout d₀ t) x q =
      negOnePowCast R (j + 1) * kernelReadout d₀
        (fun x q => kernelComp t δ₀ x q - negOnePowCast R j * kernelComp δ t x q) x q := by
  -- The input breakings carry the sign of the fixed output `q`.
  have h₁ : kernelComp δ (kernelReadout d₀ t) x q =
      negOnePowCast R (d₀ q) * kernelComp δ t x q := by
    exact kernelComp_eq_mul_kernelComp (isLeftRegular_negOnePowCast _)
      fun x' => by rw [kernelReadout_apply]; ring
  -- At the output breakings, `t` is supported in degree `d x + j`.
  have h₂ : kernelComp (kernelReadout d₀ t) δ₀ x q =
      negOnePowCast R (d x + j) * kernelComp t δ₀ x q := by
    refine kernelComp_eq_mul_kernelComp
      (isLeftRegular_negOnePowCast _) fun p => ?_
    by_cases hp : t x p = 0
    · simp [kernelReadout_apply, hp]
    · rw [kernelReadout_apply, ht x p hp, mul_assoc]
  rw [functionalBoundary_apply, kernelReadout_apply, h₁, h₂]
  simp only [negOnePowCast_add, negOnePowCast_one]
  linear_combination
    (-(negOnePowCast R (d₀ q) * negOnePowCast R j * kernelComp t δ₀ x q)) *
      negOnePowCast_mul_self (R := R) (d x) +
    (-(negOnePowCast R (d₀ q) * kernelComp δ t x q)) * negOnePowCast_mul_self (R := R) j

/-- *Closed functionals are chain maps.* For an operator kernel {lean}`t` of degree $`0`, the
readout of {lean}`t` is annihilated by the total differential at $`x \otimes q^\vee` exactly when
the composite kernels $`\sum t(x, p) \delta_0(p, q)` and $`\sum \delta(x, x') t(x', q)` agree there.
For all {lean}`x` and {lean}`q` this says that the operator $`T` of {lean}`t` satisfies
$`\delta_0 \circ T = T \circ \delta`. -/
theorem functionalBoundary_kernelReadout_eq_zero_iff {t : S → S₀ → R}
    (ht : ∀ x p, t x p ≠ 0 → d₀ p = d x) (x : S) (q : S₀) :
    functionalBoundary d d₀ δ δ₀ (kernelReadout d₀ t) x q = 0 ↔
      kernelComp t δ₀ x q = kernelComp δ t x q := by
  have ht' : ∀ x p, t x p ≠ 0 → d₀ p = d x + 0 := fun x p hp => by rw [add_zero, ht x p hp]
  rw [functionalBoundary_kernelReadout ht']
  simp only [kernelReadout_apply, zero_add, negOnePowCast_one, negOnePowCast_zero, one_mul,
    neg_one_mul, neg_eq_zero]
  refine ⟨fun h => sub_eq_zero.1 ?_, fun h => by rw [h, sub_self, mul_zero]⟩
  simpa [← mul_assoc] using congrArg (negOnePowCast R (d₀ q) * ·) h

/-- *Functionals with prescribed boundary are chain homotopies.* For an operator kernel {lean}`k` of
degree $`-1`, the boundary of the readout of {lean}`k` at $`x \otimes q^\vee` is the readout of
{lean}`s` exactly when $`\sum k(x, p) \delta_0(p, q) + \sum \delta(x, x') k(x', q) = s(x, q)`. For
all {lean}`x` and {lean}`q` this says that the operator $`K` of {lean}`k` satisfies
$`\delta_0 \circ K + K \circ \delta = S`. A homotopy between operators $`T` and $`T'` is the case
$`s = t - t'`, whose readout is the readout of $`t` minus the readout of $`t'`. -/
theorem functionalBoundary_kernelReadout_eq_kernelReadout_iff {k s : S → S₀ → R}
    (hk : ∀ x p, k x p ≠ 0 → d₀ p = d x - 1) (x : S) (q : S₀) :
    functionalBoundary d d₀ δ δ₀ (kernelReadout d₀ k) x q = kernelReadout d₀ s x q ↔
      kernelComp k δ₀ x q + kernelComp δ k x q = s x q := by
  have hk' : ∀ x p, k x p ≠ 0 → d₀ p = d x + -1 := fun x p hp => by
    rw [hk x p hp, sub_eq_add_neg]
  rw [functionalBoundary_kernelReadout hk', neg_add_cancel, negOnePowCast_zero, one_mul,
    kernelReadout_apply_eq_kernelReadout_apply_iff]
  simp only [negOnePowCast_neg, negOnePowCast_one, neg_one_mul, sub_neg_eq_add]

end Boundary

section Product

variable {S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂]
  {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ} {C C₁ C₂ C₀ : ℝ} {n : S₁ → S₂ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  {δ₀ : S₀ → S₀ → R} (hδ₀ : ∀ p q, δ₀ p q ≠ 0 → F₀ q ≤ F₀ p + C₀)
  (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)
  {d₁ : S₁ → ℤ} {d₂ : S₂ → ℤ} {d₀ : S₀ → ℤ}

include hn hδ₁fin hδ₂fin in
/-- *The Leibniz kernel identity from a closed product functional.* Let the product kernel {lean}`n`
have cochain degree $`0`. If the readout of {lean}`n`, a functional on
$`C_1 \otimes C_2 \otimes C_0^\vee`, is annihilated by the total differential built from the Koszul
tensor differential of $`C_1 \otimes C_2`, then {lean}`n` obeys the Leibniz identity between kernels
$`\sum n(p_1, p_2, p) \delta_0(p, p_0) = \sum \delta_1(p_1, p) n(p, p_2, p_0) + (-1)^{d_1 p_1} \sum \delta_2(p_2, p) n(p_1, p, p_0)`
of {name}`TauCeti.NovikovModule.kernelMap_kernelProduct_eq_add`. -/
theorem kernelComp_eq_add_of_functionalBoundary_eq_zero
    (hdeg : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → d₀ p₀ = d₁ p₁ + d₂ p₂)
    {p₁ : S₁} {p₂ : S₂} {p₀ : S₀}
    (hφ : functionalBoundary (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) d₀
      (tensorDifferential d₁ δ₁ δ₂) δ₀ (kernelReadout d₀ fun q => n q.1 q.2) (p₁, p₂) p₀ = 0) :
    kernelComp (n p₁) δ₀ p₂ p₀ =
      kernelComp δ₁ (fun p => n p p₂) p₁ p₀ +
        negOnePowCast R (d₁ p₁) * kernelComp δ₂ (n p₁) p₂ p₀ := by
  have hc := (functionalBoundary_kernelReadout_eq_zero_iff
    (fun q p₀ h => hdeg q.1 q.2 p₀ h) (p₁, p₂) p₀).1 hφ
  -- Only finitely many intermediate generators contribute, by the potential bounds.
  have h₁ : (support fun q₁ => δ₁ p₁ q₁ * n q₁ p₂ p₀).Finite :=
    finite_support_mul (κ := fun q₁ => n q₁ p₂ p₀) (T := F₀ p₀ - F₂ p₂ - C)
      (fun q₁ hq₁ => by linarith [hn q₁ p₂ p₀ hq₁]) ⟨δ₁ p₁, hδ₁fin p₁⟩
  have h₂ : (support fun q₂ => δ₂ p₂ q₂ * n p₁ q₂ p₀).Finite :=
    finite_support_mul (κ := fun q₂ => n p₁ q₂ p₀) (T := F₀ p₀ - F₁ p₁ - C)
      (fun q₂ hq₂ => by linarith [hn p₁ q₂ p₀ hq₂]) ⟨δ₂ p₂, hδ₂fin p₂⟩
  have h := hc.trans (kernelComp_tensorDifferential (fun q => n q.1 q.2) p₁ p₂ p₀ h₁ h₂)
  rw [negOnePowCast_eq_intCast]
  simpa only [kernelComp_apply] using h

include hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin in
/-- *The Leibniz rule from a closed product functional.* If the product kernel {lean}`n` has cochain
degree $`0` and its readout is annihilated by the total differential of
$`C_1 \otimes C_2 \otimes C_0^\vee`, as the boundary count of one-dimensional product moduli spaces
asserts, then for a completed combination {lean}`a` of degree {lean}`i` and any completed
combination {lean}`b`, $`\delta_0 (a \star b) = \delta_1 a \star b + (-1)^i a \star \delta_2 b`. -/
theorem kernelMap_kernelProduct_eq_add_of_functionalBoundary_eq_zero
    (hdeg : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → d₀ p₀ = d₁ p₁ + d₂ p₂)
    (hφ : ∀ q p₀, functionalBoundary (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) d₀
      (tensorDifferential d₁ δ₁ δ₂) δ₀ (kernelReadout d₀ fun q => n q.1 q.2) q p₀ = 0)
    {i : ℤ} {a : NovikovModule R F₁} (ha : a ∈ gradeBy R F₁ d₁ i) (b : NovikovModule R F₂) :
    kernelMap hδ₀ hδ₀fin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ₁ hδ₁fin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ₂ hδ₂fin b) :=
  kernelMap_kernelProduct_eq_add hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin
    (fun _ _ _ => kernelComp_eq_add_of_functionalBoundary_eq_zero hn hδ₁fin hδ₂fin hdeg (hφ _ _))
    ha b

/-- *The commutativity homotopy from an exchange functional.* Let {lean}`n` and {lean}`n'` be
product kernels on $`S_1 \times S_2` and $`S_2 \times S_1`, and let {lean}`k` be a kernel of degree
$`-1` out of $`C_1 \otimes C_2`. If the boundary of the readout of {lean}`k` is the readout of
{lean}`n` minus the readout of the exchanged kernel $`(-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, \cdot)`
with its Koszul sign, then {lean}`k` is a kernel homotopy
$`n(p_1, p_2, p_0) - (-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, p_0) = \sum k(q, p) \delta_0(p, p_0) + \sum \delta\otimes(q, q') k(q', p_0)`
at $`q = (p_1, p_2)`, where $`\delta\otimes` is the tensor differential
{lean}`tensorDifferential d₁ δ₁ δ₂`, as consumed by
{name (scope := "TauCeti.RingTheory.NovikovModule.Commutativity")}`TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`.
-/
theorem sub_negOnePow_mul_eq_kernelComp_add_kernelComp_of_functionalBoundary
    {n' : S₂ → S₁ → S₀ → R} {k : S₁ × S₂ → S₀ → R}
    (hk : ∀ q p₀, k q p₀ ≠ 0 → d₀ p₀ = d₁ q.1 + d₂ q.2 - 1)
    {q : S₁ × S₂} {p₀ : S₀}
    (hψ : functionalBoundary (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) d₀
      (tensorDifferential d₁ δ₁ δ₂) δ₀ (kernelReadout d₀ k) q p₀ =
        kernelReadout d₀ (fun q => n q.1 q.2) q p₀ -
          ((d₁ q.1 * d₂ q.2).negOnePow : R) * kernelReadout d₀ (fun q => n' q.2 q.1) q p₀) :
    n q.1 q.2 p₀ - ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ =
      kernelComp k δ₀ q p₀ + kernelComp (tensorDifferential d₁ δ₁ δ₂) k q p₀ := by
  refine ((functionalBoundary_kernelReadout_eq_kernelReadout_iff
    (s := (fun q => n q.1 q.2) -
      (fun q _ => ((d₁ q.1 * d₂ q.2).negOnePow : R)) * fun q => n' q.2 q.1)
    hk q p₀).1 ?_).symm
  rw [hψ]
  simp only [signTwist_sub, kernelReadout_mul_left]
  rfl

end Product

section Associativity

variable {S₁ S₂ S₃ S₁₂ S₂₃ : Type*} [DecidableEq S₁] [DecidableEq S₂] [DecidableEq S₃]
  {d₁ : S₁ → ℤ} {d₂ : S₂ → ℤ} {d₃ : S₃ → ℤ} {d₀ : S₀ → ℤ}
  {δ₁ : S₁ → S₁ → R} {δ₂ : S₂ → S₂ → R} {δ₃ : S₃ → S₃ → R} {δ₀ : S₀ → S₀ → R}

/-- *The associativity homotopy from a functional of the four-punctured sphere family.* Let
{lean}`n`, {lean}`n'` be the product kernels of $`(a \star b) \star' c` and {lean}`m`, {lean}`m'`
those of $`a \star''' (b \star'' c)`, and let {lean}`k` be a kernel of degree $`-1` out of
$`C_1 \otimes C_2 \otimes C_3`. If the boundary of the readout of {lean}`k`, for the Koszul tensor
differential $`\delta\otimes` of $`(C_1 \otimes C_2) \otimes C_3`, is the readout of the composite
kernel $`\sum_t n(p_1, p_2, t) n'(t, p_3, \cdot)` minus the readout of
$`\sum_u m(p_2, p_3, u) m'(p_1, u, \cdot)`, then {lean}`k` is a kernel homotopy

$`\sum_t n(p_1, p_2, t) n'(t, p_3, p_0) - \sum_u m(p_2, p_3, u) m'(p_1, u, p_0) = \sum k(q, p) \delta_0(p, p_0) + \sum \delta\otimes(q, q') k(q', p_0)`

at $`q = ((p_1, p_2), p_3)`, as consumed by
{name (scope := "TauCeti.RingTheory.NovikovModule.Associativity")}`TauCeti.NovikovModule.kernelProduct_kernelProduct_sub_kernelProduct_kernelProduct_of_mem_gradeBy`.
For the pair-of-pants product the hypothesis is the count of the boundary of the one-dimensional
moduli spaces of the associativity family, whose two parameter ends are the two broken compositions.
-/
theorem finsum_sub_finsum_eq_kernelComp_add_kernelComp_of_functionalBoundary
    {n : S₁ → S₂ → S₁₂ → R} {n' : S₁₂ → S₃ → S₀ → R} {m : S₂ → S₃ → S₂₃ → R}
    {m' : S₁ → S₂₃ → S₀ → R} {k : (S₁ × S₂) × S₃ → S₀ → R}
    (hk : ∀ q p₀, k q p₀ ≠ 0 → d₀ p₀ = d₁ q.1.1 + d₂ q.1.2 + d₃ q.2 - 1)
    {q : (S₁ × S₂) × S₃} {p₀ : S₀}
    (hψ : functionalBoundary (fun q : (S₁ × S₂) × S₃ => d₁ q.1.1 + d₂ q.1.2 + d₃ q.2) d₀
      (tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) (tensorDifferential d₁ δ₁ δ₂) δ₃)
      δ₀ (kernelReadout d₀ k) q p₀ =
        kernelReadout d₀ (fun q p₀ => ∑ᶠ t, n q.1.1 q.1.2 t * n' t q.2 p₀) q p₀ -
          kernelReadout d₀ (fun q p₀ => ∑ᶠ u, m q.1.2 q.2 u * m' q.1.1 u p₀) q p₀) :
    ∑ᶠ t, n q.1.1 q.1.2 t * n' t q.2 p₀ - ∑ᶠ u, m q.1.2 q.2 u * m' q.1.1 u p₀ =
      kernelComp k δ₀ q p₀ +
        kernelComp (tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2)
          (tensorDifferential d₁ δ₁ δ₂) δ₃) k q p₀ :=
  ((functionalBoundary_kernelReadout_eq_kernelReadout_iff
    (s := fun q p₀ => ∑ᶠ t, n q.1.1 q.1.2 t * n' t q.2 p₀ - ∑ᶠ u, m q.1.2 q.2 u * m' q.1.1 u p₀)
    hk q p₀).1 (by rw [hψ]; simp only [kernelReadout_apply, mul_sub])).symm

end Associativity

end NovikovModule

end TauCeti
