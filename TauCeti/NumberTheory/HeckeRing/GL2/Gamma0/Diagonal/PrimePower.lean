/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Elem

import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal generators of the $`\Gamma_0(N)` Hecke ring

This file builds the two generating classes of the Hecke ring $`R(\Gamma_0(N), \Delta_0(N))` on top
of the general diagonal element {forward_lean (ns := HeckeRing.GL2)}`diagElemGamma0` from
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Elem`, together with the family the
Diamond–Shurman recurrence assembles.

The two generators specialise that element:
{forward_lean (ns := HeckeRing.GL2)}`heckeTGeneratorGamma0 p` at {forward_lean}`![1, p]` and
{forward_lean (ns := HeckeRing.GL2)}`heckeTScalarGamma0 p` at {forward_lean}`![p, p]`. The iterated
family {forward (full := HeckeRing.GL2.heckeTGeneratorRecGamma0)}`heckeTGeneratorRecGamma0` at $`p`
and $`r` satisfies $`T_0 = 1`, $`T_1 = T_p` and

$`T_{r+2} = T_p \cdot T_{r+1} - (p \cdot S_p) \cdot T_r`,

which when $`p` shares a factor with the level degenerates to $`T_r = T_p^r`, the scalar term
having vanished.

Every declaration here is stated for an arbitrary natural $`p`, and the names say so: they follow
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Basic")}`HeckeRing.GL2.heckeTDiag`,
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Basic")}`HeckeRing.GL2.heckeTScalar` and
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Basic")}`HeckeRing.GL2.heckeT` at level one
({Lean.Doc.module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Basic`), none of which asks
{name}`Nat.Prime` either. The elements _are_ the
classical $`T_p` and $`T_{p^r}` of $`\Gamma_0(N)` exactly when $`p` is prime — that is the intended
reading, and the recurrence is chosen to match it — but nothing below assumes it, so nothing below
is named for it.

The composite element assembled over a prime factorisation is not built here; this file
supplies the generators it needs, and the per-prime product formula they satisfy.

## Main definitions

* {forward}`HeckeRing.GL2.heckeTGeneratorGamma0`: the generator
  $`\Gamma_0(N)\cdot\operatorname{diag}(1, p)\cdot\Gamma_0(N)`.
* {forward}`HeckeRing.GL2.heckeTScalarGamma0`: the scalar generator
  $`\Gamma_0(N)\cdot\operatorname{diag}(p, p)\cdot\Gamma_0(N)`, or $`0`.
* {forward}`HeckeRing.GL2.heckeTGeneratorRecGamma0`: the family the recurrence generates.

## Main results

* {forward}`HeckeRing.GL2.heckeTGeneratorRecGamma0_succ_succ`: the recurrence, as a rewriting rule.
* {forward}`HeckeRing.GL2.heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime`: when $`p`
  shares a factor with the level, the recurrence degenerates to a power of the generator.
* {forward}`HeckeRing.GL2.heckeTGeneratorRecGamma0_mul`: *Shimura, Theorem 3.24(3)* at level
  $`\Gamma_0(N)`, the per-prime product formula
  $`T_{p^r} \cdot T_{p^s} = \sum_{i \le r} p^i \cdot S_p^i \cdot T_{p^{r+s-2i}}` for $`r \le s`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.3.
* Diamond–Shurman, _A first course in modular forms_, §5.3 — the prime-power recurrence
  $`T_{p^{r+1}} = T_p T_{p^r} - p^{k-1}\langle p\rangle T_{p^{r-1}}` this file's
  {forward (full := HeckeRing.GL2.heckeTGeneratorRecGamma0)}`heckeTGeneratorRecGamma0` transcribes
  to the ring.
* Ported from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck,
  [LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean][Gamma0RingDn], declarations
  heckeRingDp (the source's diagonal generator), heckeRingSpp (the source's scalar generator), the
  source's non-coprime lemma for the scalar generator, heckeRingDppow (the source's iterated
  family), the source's zero case of the iterated family, the source's one case of the iterated
  family, the source's recurrence lemma, the source's non-coprime power lemma and the source's
  product formula. Four hypotheses of the source are dropped here: the generator no longer asks
  $`0 < p`, and none of the scalar generator, the iterated family and the product formula asks
  {forward_lean}`Nat.Prime p` — none is needed to define the elements, to prove the recurrence, or
  to derive the product formula from it, and carrying them would force every consumer to supply a
  primality proof for a statement that does not use it. The names follow this namespace's
  {lit}`heckeT*` family rather than the source's {lit}`heckeRing*`, and drop the source's
  $`p`/“prime” vocabulary along with the hypothesis it stood for.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[Gamma0RingDn]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean
-/

public section

open Matrix Matrix.SpecialLinearGroup HeckeRing.GLn CongruenceSubgroup

open scoped Pointwise MatrixGroups HeckeCosetModule

namespace HeckeRing.GL2

variable (N : ℕ)

/-- The diagonal generator of the $`\Gamma_0(N)` Hecke ring: for $`0 < p` the class of
$`\Gamma_0(N)\cdot\operatorname{diag}(1, p)\cdot\Gamma_0(N)`, including when {lean}`p` shares a
factor with the level, and $`0` at $`p = 0`. At a prime {lean}`p` this is the classical $`T_p`.

No coprimality is asked of {lean}`p`: the head entry of {lean}`![1, p]` is $`1`, which is coprime to
every level, so only positivity can send this to the junk branch, and it does exactly at $`p = 0`
({forward}`heckeTGeneratorGamma0_zero`). No consumer needs $`0 < p` as a hypothesis, so it is not
imposed on the definition. -/
noncomputable def heckeTGeneratorGamma0 (p : ℕ) : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ :=
  diagElemGamma0 N ![1, p]

/-- The scalar generator of the $`\Gamma_0(N)` Hecke ring: the class of
$`\Gamma_0(N)\cdot\operatorname{diag}(p, p)\cdot\Gamma_0(N)` when $`0 < p` and {lean}`p` is coprime
to the level, and $`0` otherwise. Both halves of the guard bite: {lean}`heckeTScalarGamma0 1 0` is
$`0` even though $`0` is coprime to the level $`1`.

Unlike {name}`heckeTGeneratorGamma0` the coprimality here has content, because the head entry of
{lean}`![p, p]` is {lean}`p`. For $`0 < p` sharing a factor with {lean}`N` the vanishing is a
membership fact — $`\operatorname{diag}(p, p) \notin \Delta_0(N)` — and mirrors
$`\langle p\rangle = 0`. At $`p = 0` it is instead a junk-value convention:
{lean}`natDiagGL 2 ![0, 0]` is the identity and so _does_ lie in $`\Delta_0(N)`, but the positivity
guard sends the element to $`0` at every level, coprime or not. -/
noncomputable def heckeTScalarGamma0 (p : ℕ) : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ :=
  diagElemGamma0 N ![p, p]

/-- The diagonal generator as a {name}`single`. The guard has two halves: coprimality is discharged
outright by {name}`Nat.coprime_one_left`, since the head entry of {lean}`![1, p]` is $`1`, and the
supplied $`0 < p` discharges positivity — so past that hypothesis this is the class of the double
coset. Named {forward}`HeckeRing.GL2.heckeTGeneratorGamma0_eq_single` rather than
{forward}`HeckeRing.GL2.heckeTGeneratorGamma0_def` because it states the two-level unfolding, not
the definition; {forward}`heckeTGeneratorGamma0_def` below is the actual defining equation. -/
lemma heckeTGeneratorGamma0_eq_single {p : ℕ} (hp : 0 < p) :
    heckeTGeneratorGamma0 N p =
      HeckeCosetModule.single ℤ
        (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) 1 :=
  diagElemGamma0_of_pos_of_coprime N (by intro i; fin_cases i <;> simp [hp])
    (Nat.coprime_one_left N)

/-- *The defining equation of the diagonal generator*: it _is_ {name}`diagElemGamma0` at
{lean}`![1, p]`. Both generator bodies are sealed, so without this the API of {name}`diagElemGamma0`
({name}`diagElemGamma0_of_pos_of_coprime`, {name}`diagElemGamma0_of_not_coprime`,
{name}`diagElemGamma0_of_not_pos` and the like) is unreachable for them. -/
lemma heckeTGeneratorGamma0_def (p : ℕ) :
    heckeTGeneratorGamma0 N p = diagElemGamma0 N ![1, p] := (rfl)

/-- *The defining equation of the scalar generator*, the companion of
{name}`heckeTGeneratorGamma0_def`. -/
lemma heckeTScalarGamma0_def (p : ℕ) :
    heckeTScalarGamma0 N p = diagElemGamma0 N ![p, p] := (rfl)

/-- The scalar generator in the coprime branch, where it is nonzero. -/
lemma heckeTScalarGamma0_of_coprime {p : ℕ} (hp : 0 < p) (hpN : Nat.Coprime p N) :
    heckeTScalarGamma0 N p =
      HeckeCosetModule.single ℤ (diagCosetGamma0 N ![p, p] fun _ ↦ hpN) 1 :=
  diagElemGamma0_of_pos_of_coprime N (by intro i; fin_cases i <;> simpa using hp) hpN

/-- The scalar generator vanishes when {lean}`p` shares a factor with the level. This is the case
that lets the recurrence below be stated without splitting on whether {lean}`p` divides {lean}`N`.
-/
@[simp]
theorem heckeTScalarGamma0_of_not_coprime {p : ℕ} (hpN : ¬ Nat.Coprime p N) :
    heckeTScalarGamma0 N p = 0 :=
  diagElemGamma0_of_not_coprime N hpN

/-- At $`p = 1` the scalar generator is the identity: $`\operatorname{diag}(1, 1)` is the identity
matrix. -/
@[simp]
theorem heckeTScalarGamma0_one : heckeTScalarGamma0 N 1 = 1 :=
  diagElemGamma0_one_one N

/-- At $`p = 0` the generator vanishes: {lean}`![1, 0]` is not everywhere positive. -/
@[simp]
theorem heckeTGeneratorGamma0_zero : heckeTGeneratorGamma0 N 0 = 0 :=
  diagElemGamma0_of_not_pos N fun h ↦ absurd (h 1) (by simp)

/-- At $`p = 0` the scalar generator vanishes too, for the same reason and at every level. The
two generators agreeing here is what the shared positivity guard buys: before it, this one
vanished only because $`0` is not coprime to $`N > 1`, and so had no unconditional normal
form. -/
@[simp]
theorem heckeTScalarGamma0_zero : heckeTScalarGamma0 N 0 = 0 :=
  diagElemGamma0_of_not_pos N fun h ↦ absurd (h 0) (by simp)

/-- At $`p = 1` the generator is the identity for the other reason: $`\operatorname{diag}(1, 1)`
_is_ the identity matrix, so this is {name}`diagElemGamma0_one` rather than the degeneracy case
above. -/
@[simp]
theorem heckeTGeneratorGamma0_one : heckeTGeneratorGamma0 N 1 = 1 :=
  diagElemGamma0_one_one N

-- `[NeZero N]` enters only here: the recurrence multiplies in the Hecke ring, and the
-- `IsHeckeTriple` instance behind `*` needs it. Everything above builds `single`, `0` and `1`
-- only, so it is deliberately not carried by those declarations.
variable [NeZero N]

/-- The family generated from {name}`heckeTGeneratorGamma0` by the Diamond–Shurman recurrence
$`T_0 = 1`, $`T_1 = T_p` and $`T_{r+2} = T_p \cdot T_{r+1} - (p \cdot S_p) \cdot T_r`.

The recurrence is chosen so that at a prime {lean}`p` the $`r`-th term is the classical $`T_{p^r}`,
but it is defined for every natural {lean}`p` and nothing here assumes primality. -/
noncomputable def heckeTGeneratorRecGamma0 (p : ℕ) : ℕ → 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ
  | 0 => 1
  | 1 => heckeTGeneratorGamma0 N p
  | r + 2 =>
    heckeTGeneratorGamma0 N p * heckeTGeneratorRecGamma0 p (r + 1) -
      ((p : ℤ) • heckeTScalarGamma0 N p) * heckeTGeneratorRecGamma0 p r

-- `heckeTGeneratorRecGamma0` is given by pattern matching, so its three defining equations are
-- compiler-generated equation lemmas; `rw [heckeTGeneratorRecGamma0]` is what applies them.
-- That is a different mechanism from the `_def` lemmas above, which are `(rfl)` against a
-- non-recursive sealed body — sealing is not what rules `rfl` out here.
/-- The empty product: $`T_0 = 1`. -/
@[simp]
theorem heckeTGeneratorRecGamma0_zero (p : ℕ) : heckeTGeneratorRecGamma0 N p 0 = 1 := by
  rw [heckeTGeneratorRecGamma0]

/-- The first term is the generator itself: $`T_1 = T_p`. -/
@[simp]
theorem heckeTGeneratorRecGamma0_one (p : ℕ) :
    heckeTGeneratorRecGamma0 N p 1 = heckeTGeneratorGamma0 N p := by
  rw [heckeTGeneratorRecGamma0]

/-- The $`r + 2` case of the recurrence, as a rewriting rule. Not a {tactic}`simp` lemma: the
right-hand side mentions {name}`heckeTGeneratorRecGamma0` at two smaller arguments, so it is a
recursion to unfold deliberately rather than a normal form to rewrite towards. -/
theorem heckeTGeneratorRecGamma0_succ_succ (p r : ℕ) :
    heckeTGeneratorRecGamma0 N p (r + 2) = heckeTGeneratorGamma0 N p *
      heckeTGeneratorRecGamma0 N p (r + 1) -
        ((p : ℤ) • heckeTScalarGamma0 N p) * heckeTGeneratorRecGamma0 N p r := by
  rw [heckeTGeneratorRecGamma0]

/-- When {lean}`p` shares a factor with the level the scalar term vanishes and the recurrence
degenerates to a power of the generator: $`T_r = T_p^r`.

{attr}`@[simp]` because this is the normal form once the coprimality hypothesis is in context: it
is conditional, so it fires only where {lean}`¬ Nat.Coprime p N` can be discharged, and leaves the
unconditional {name}`heckeTGeneratorRecGamma0_zero` and {name}`heckeTGeneratorRecGamma0_one`
normal forms alone elsewhere. -/
@[simp]
theorem heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime {p : ℕ}
    (hpN : ¬ Nat.Coprime p N) (r : ℕ) :
    heckeTGeneratorRecGamma0 N p r = heckeTGeneratorGamma0 N p ^ r := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more r _ih0 ih1 =>
    simp [heckeTGeneratorRecGamma0_succ_succ, heckeTScalarGamma0_of_not_coprime N hpN, ih1,
      ← pow_succ']

/-! ## The product formula

{forward}`heckeTGeneratorRecGamma0` is a two-term linear recurrence with $`D = T_p` and
$`S = p \cdot S_p`, so a product of two of its terms is an instance of
{name}`TauCeti.linearRec₂_mul_eq_sum_pow_mul`. That is the route
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Recurrence")}`HeckeRing.GL2.heckeT_prime_pow_mul`
already takes at level one
({Lean.Doc.module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Recurrence`); the only input
beyond the recurrence is that $`D` and $`S` commute. -/

/-- $`T_p` commutes with the scalar $`p \cdot S_p`.

The $`\Gamma_0(N)` Hecke ring is commutative: {name}`atkinLehnerAntiInvolution` fixes every double
coset ({name}`atkinLehnerAntiInvolution_onHeckeCoset_eq_self`), which is what
{name}`HeckeCosetModule.mul_comm_of_antiInvolution` asks for. An integer multiple of a commuting
element still commutes. -/
private lemma commute_heckeTGeneratorGamma0_smul_heckeTScalarGamma0 (p : ℕ) :
    Commute (heckeTGeneratorGamma0 N p) ((p : ℤ) • heckeTScalarGamma0 N p) :=
  Commute.smul_right (HeckeCosetModule.mul_comm_of_antiInvolution ℤ
    (atkinLehnerAntiInvolution N) (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N) _ _) _

/-- *Shimura, Theorem 3.24(3)* at level $`\Gamma_0(N)` — the per-prime product formula:
$`T_{p^r} \cdot T_{p^s} = \sum_{i \le r} p^i \cdot S_p^i \cdot T_{p^{r+s-2i}}` for $`r \le s`, so
that no product of two $`T`-values survives on the right.

No primality is asked of {lean}`p`, for the same reason the recurrence does not ask it. When
{lean}`p` shares a factor with the level $`S_p = 0`, every summand but $`i = 0` drops and the
identity degenerates to $`T_p^r \cdot T_p^s = T_p^{r+s}`. -/
theorem heckeTGeneratorRecGamma0_mul (p : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    heckeTGeneratorRecGamma0 N p r * heckeTGeneratorRecGamma0 N p s =
      ∑ i ∈ Finset.range (r + 1), (p : ℤ) ^ i • (heckeTScalarGamma0 N p ^ i *
        heckeTGeneratorRecGamma0 N p (r + s - 2 * i)) := by
  rw [TauCeti.linearRec₂_mul_eq_sum_pow_mul (heckeTGeneratorRecGamma0_zero N p)
    (heckeTGeneratorRecGamma0_one N p)
    (commute_heckeTGeneratorGamma0_smul_heckeTScalarGamma0 N p)
    (heckeTGeneratorRecGamma0_succ_succ N p) hrs]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_pow, smul_mul_assoc]

end HeckeRing.GL2
