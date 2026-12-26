/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Localization.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The denominator ideal of an element of an algebra

For $`x` in an $`R`-algebra $`K`, the denominator ideal {forward}`Algebra.denIdeal` of $`K` and $`x`
is the colon ideal $`(R : x) = \{r : R \mid r \bullet x \in R\}` — the $`r` that clear the
denominator of $`x`. When $`K` is a localization of a nontrivial ring $`R` it is nonzero
({forward}`Algebra.denIdeal_ne_bot`), because any expression of $`x` as a fraction exhibits a
denominator in it.

This is general commutative algebra. Over a Dedekind domain it is used to show that every ideal
of a ring of $`S`-integers is extended from the base, and to find common denominators coprime to a
given ideal; it also describes the points of a field not lying in a local subring.

Split out of material adapted from Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/SIntegers.lean][SIntegers] at commit [66889eada51a][EllipticCurves-66889ea],
Apache 2.0, by Michael Stoll).

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[SIntegers]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SIntegers.lean
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

variable {R : Type*} [CommSemiring R]

section Semiring

variable (K : Type*) [Semiring K] [Algebra R K]

/-- The denominator ideal of $`x : K`: the colon ideal
$`(R : x) = \{r : R \mid r \bullet x \in R\}`.

It is an opaque {lit}`def` rather than an {lit}`abbrev` so that {tactic}`simp` cannot rewrite
through it with {name}`Submodule.mem_colon_singleton` before
{forward (full := Algebra.mem_denIdeal_iff)}`mem_denIdeal_iff` fires; membership is accessed through
that lemma throughout, and the colon-ideal description through
{forward (full := Algebra.denIdeal_def)}`denIdeal_def`. -/
def Algebra.denIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

/-- The defining equality of {name}`Algebra.denIdeal`, exported because the definition is opaque:
consumers reaching for colon-ideal operations rewrite with this, while
{forward (full := Algebra.mem_denIdeal_iff)}`mem_denIdeal_iff` remains the membership normal form.
Not a {tactic}`simp` lemma — rewriting with it would undo
{forward (full := Algebra.mem_denIdeal_iff)}`mem_denIdeal_iff`. -/
lemma Algebra.denIdeal_def (x : K) :
    Algebra.denIdeal K x = (1 : Submodule R K).colon {x} :=
  (rfl)

/-- Membership in the denominator ideal: {lean}`r` clears {lean}`x` into the image of {lean}`R`, in
the sense that $`r \cdot x` is the image of some $`s : R`. -/
@[simp] lemma Algebra.mem_denIdeal_iff {x : K} {r : R} :
    r ∈ Algebra.denIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Algebra.denIdeal, Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

/-- Every scalar clears the denominator of zero. -/
@[simp] lemma Algebra.denIdeal_zero : Algebra.denIdeal (R := R) K (0 : K) = ⊤ := by
  rw [Algebra.denIdeal_def, Submodule.colon_singleton_zero]

end Semiring

/-- For a fraction with nonzero denominator in a faithful algebra over a semifield, its
 denominator ideal consists of the scalars whose product with the numerator lies in $`(d)`. -/
lemma Algebra.denIdeal_div_eq_colon {K : Type*} [Semifield K] [Algebra R K] [FaithfulSMul R K]
    (a : R) {d : R} (hd : d ≠ 0) :
    Algebra.denIdeal K (algebraMap R K a / algebraMap R K d) = (Ideal.span {d}).colon {a} := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hdk : algebraMap R K d ≠ 0 := (hinj.ne hd).trans_eq (map_zero _)
  ext r
  simp only [Algebra.mem_denIdeal_iff, Submodule.mem_colon_singleton, smul_eq_mul,
    Ideal.mem_span_singleton']
  refine exists_congr fun s ↦ ?_
  rw [← mul_div_assoc, div_eq_iff hdk]
  simp [← map_mul, hinj.eq_iff, eq_comm]

section CommSemiring

variable (K : Type*) [CommSemiring K] [Algebra R K]

/-- The denominator ideal of an element of a localization of a nontrivial ring is nonzero: a
denominator witnessing the element as a fraction lies in it. (When $`0 \in M` the localization is
trivial and the denominator ideal is all of {lean}`R`.) -/
lemma Algebra.denIdeal_ne_bot [Nontrivial R] (M : Submonoid R) [IsLocalization M K] (x : K) :
    Algebra.denIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M x
  intro h0
  have hb : (b : R) ∈ Algebra.denIdeal K x :=
    (Algebra.mem_denIdeal_iff K).2 ⟨a, by rw [mul_comm, hab]⟩
  rw [h0, Ideal.mem_bot] at hb
  have := IsLocalization.uniqueOfZeroMem (M := M) (S := K) (hb ▸ b.property)
  have h1 : (1 : R) ∈ Algebra.denIdeal K x :=
    (Algebra.mem_denIdeal_iff K).2 ⟨0, Subsingleton.elim _ _⟩
  simp [h0] at h1

end CommSemiring

end
