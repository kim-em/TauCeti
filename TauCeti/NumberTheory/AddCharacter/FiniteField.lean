/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.NumberTheory.AddCharacter.LiftTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical additive character of a finite field

Let $`F` be a finite field of characteristic $`p`. Its canonical additive character is
$`\psi_F(x) = e(\operatorname{Tr}(x) / p)`, where $`e(t) = \exp(2 \pi i t)` and
$`\operatorname{Tr} : F \to \mathbb{F}_p` is the trace to the prime field. It is the additive
character against which Gauss, Jacobi and Kloosterman sums over $`F` are normally formed, and over a
prime field {forward_lean}`ZMod p` it is Mathlib's {name}`ZMod.stdAddChar`.

The character {forward}`TauCeti.FiniteField.stdAddChar` applied to $`F` is defined intrinsically
from $`F`, with $`p = \operatorname{ringChar}(F)` and Mathlib's {name}`ZMod.algebra` structure, as
Mathlib's trace character {name}`AddChar.traceChar` at the root of unity $`\exp(2 \pi i / p)`. Its
value at $`x` is computed in terms of any {forward_lean}`ZMod p`-algebra structure on $`F` (all of
them coincide), so that consumers which fix such a structure, for instance to take traces, can use
it directly.

Every additive character of $`F` with complex values is a shift of $`\psi_F`: as $`\psi_F` is
primitive, the map sending $`a` to the shift {name}`AddChar.mulShift` of $`\psi_F` by $`a` is an
isomorphism of $`F` onto its character group ({name}`AddChar.IsPrimitive.mulShiftAddEquiv` applied
to {forward}`TauCeti.FiniteField.isPrimitive_stdAddChar`), and the nontrivial characters are the
shifts by the nonzero elements ({name}`AddChar.IsPrimitive.mulShift_eq_one_iff`). In particular
Gauss sums against any nontrivial additive character reduce to Gauss sums against $`\psi_F`
({name (scope := "Mathlib.NumberTheory.GaussSum")}`gaussSum_mulShift_eq`). The general facts about
complex characters of a finite group apply to $`\psi_F` as they stand: its values have norm one
({name}`AddChar.norm_apply`), its value at $`-x` is the conjugate of its value at $`x`
({name}`AddChar.map_neg_eq_conj`), and its sums over the multiples $`x a` are the orthogonality
relations {name}`AddChar.sum_mulShift`.

## Main definitions

* {forward}`TauCeti.FiniteField.stdAddChar` applied to $`F`: the canonical additive character
  $`x \mapsto e(\operatorname{Tr}(x) / p)` of a finite field $`F`.

## Main results

* {forward}`TauCeti.FiniteField.stdAddChar_eq_traceChar`: {forward}`TauCeti.FiniteField.stdAddChar`
  applied to $`F` is Mathlib's trace character at $`\exp(2 \pi i / p)`, for any
  {forward_lean}`ZMod p`-algebra structure on $`F`.
* {forward}`TauCeti.FiniteField.stdAddChar_apply`: $`\psi_F(x) =` {name}`ZMod.stdAddChar`
  $`(\operatorname{Tr}(x))`.
* {forward}`TauCeti.FiniteField.stdAddChar_apply_eq_exp`:
  $`\psi_F(x) = \exp(2 \pi i \operatorname{val}(\operatorname{Tr}(x)) / p)`.
* {forward}`TauCeti.FiniteField.stdAddChar_apply_eq_one_iff`: the kernel of $`\psi_F` is the kernel
  of the trace.
* {forward}`TauCeti.FiniteField.isPrimitive_stdAddChar`: $`\psi_F` is primitive.
* {forward}`TauCeti.FiniteField.stdAddChar_zmod`: over {forward_lean}`ZMod p`, $`\psi_F` is
  {name}`ZMod.stdAddChar`.
* {forward}`TauCeti.FiniteField.liftTrace_stdAddChar`: for an extension $`E/F` of finite fields, the
  lift $`\psi_F \circ \operatorname{Tr}_{E/F}` of $`\psi_F` is $`\psi_E`, by the transitivity of the
  trace.
* {forward}`TauCeti.FiniteField.existsUnique_ne_zero_mulShift_stdAddChar_eq`: every nontrivial
  complex additive character of $`F` is $`\psi_F` shifted by $`u` ({name}`AddChar.mulShift`) for
  exactly one $`u \ne 0`.

## References

* R. Lidl and H. Niederreiter, _Finite Fields_, Chapter 5, §1 (the canonical additive
  character).
-/

public section

open Complex

namespace TauCeti.FiniteField

variable (F : Type*) [Field F] [Finite F]

/-- The *canonical additive character* of a finite field {lean}`F` of characteristic $`p`:
$`x \mapsto e(\operatorname{Tr}(x) / p)`, where $`\operatorname{Tr} : F \to \mathbb{F}_p` is the
trace to the prime field and $`e(t) = \exp(2 \pi i t)`. It is Mathlib's trace character
{name}`AddChar.traceChar` at the root of unity $`\exp(2 \pi i / p)`. -/
noncomputable def stdAddChar : AddChar F ℂ :=
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  AddChar.traceChar F (isPrimitiveRoot_exp (ringChar F) (Fact.out : (ringChar F).Prime).ne_zero)

variable {F}

/-- The canonical additive character of {lean}`F` is the trace character of {lean}`F` at
$`\exp(2 \pi i / p)`, read through any {lean}`ZMod p`-algebra structure on {lean}`F`. -/
theorem stdAddChar_eq_traceChar {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] :
    stdAddChar F =
      AddChar.traceChar F (isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero) := by
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  -- Replace `p` by `ringChar F`, and the algebra structure by the one in the definition.
  obtain rfl : ringChar F = p := ringChar.eq F p
  obtain rfl : ‹Algebra (ZMod (ringChar F)) F› = ZMod.algebra F (ringChar F) :=
    Subsingleton.elim _ _
  rfl

/-- The value formula $`\psi_F(x) = \exp(2 \pi i \operatorname{val}(\operatorname{Tr}(x)) / p)` for
the canonical additive character of a finite field {lean}`F` of characteristic {lean}`p`, with the
trace read in $`\{0, \ldots, p - 1\}`. -/
theorem stdAddChar_apply_eq_exp {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (x : F) :
    stdAddChar F x = exp (2 * Real.pi * I * (Algebra.trace (ZMod p) F x).val / p) := by
  rw [stdAddChar_eq_traceChar (p := p), AddChar.traceChar_apply, ← exp_natCast_mul]
  congr 1
  ring

/-- The canonical additive character of {lean}`F` is {name}`ZMod.stdAddChar` composed with the trace
{lean}`F → ZMod p`. -/
theorem stdAddChar_apply {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (x : F) :
    stdAddChar F x = ZMod.stdAddChar (Algebra.trace (ZMod p) F x) := by
  rw [stdAddChar_apply_eq_exp (p := p), ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- The kernel of the canonical additive character of {lean}`F` is the kernel of the trace to the
prime field. -/
theorem stdAddChar_apply_eq_one_iff {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {x : F} :
    stdAddChar F x = 1 ↔ Algebra.trace (ZMod p) F x = 0 := by
  rw [stdAddChar_eq_traceChar (p := p), AddChar.traceChar_apply_eq_one_iff]

variable (F)

/-- The canonical additive character of a finite field is nontrivial. -/
theorem stdAddChar_ne_one : stdAddChar F ≠ 1 := by
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [stdAddChar_eq_traceChar (p := ringChar F)]
  exact AddChar.traceChar_ne_one _

/-- The canonical additive character of a finite field is primitive. -/
theorem isPrimitive_stdAddChar : (stdAddChar F).IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one (stdAddChar_ne_one F)

/-- Over the prime field {lean}`ZMod p`, the canonical additive character is
{name}`ZMod.stdAddChar`, the trace of {lean}`ZMod p` over itself being the identity. -/
@[simp]
theorem stdAddChar_zmod (p : ℕ) [Fact p.Prime] : stdAddChar (ZMod p) = ZMod.stdAddChar := by
  ext x
  rw [stdAddChar_apply (p := p), Algebra.trace_self_apply]

/-- For an extension $`E/F` of finite fields, the lift $`\psi_F \circ \operatorname{Tr}_{E/F}` of
the canonical additive character of {lean}`F` is the canonical additive character of {lean}`E`: the
trace of {lean}`E` to the prime field factors through the trace of {lean}`E` to {lean}`F`. -/
@[simp]
theorem liftTrace_stdAddChar (E : Type*) [Field E] [Finite E] [Algebra F E] :
    (stdAddChar F).liftTrace E = stdAddChar E := by
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have : CharP E (ringChar F) := charP_of_injective_algebraMap (algebraMap F E).injective _
  let : Algebra (ZMod (ringChar F)) E := ZMod.algebra E (ringChar F)
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  -- Any two ring homomorphisms out of `ZMod p` agree, so the prime field, `F` and `E` form a tower.
  have : IsScalarTower (ZMod (ringChar F)) F E :=
    .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Module.Finite F E := .of_finite
  ext x
  rw [AddChar.liftTrace_apply, stdAddChar_apply (p := ringChar F),
    stdAddChar_apply (p := ringChar F), Algebra.trace_trace]

variable {F}

/-- Every nontrivial complex additive character of a finite field {lean}`F` is the shift $`\psi_F`
shifted by $`u` ({name}`AddChar.mulShift`) of the canonical one by exactly one nonzero $`u`. -/
theorem existsUnique_ne_zero_mulShift_stdAddChar_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃! u : F, u ≠ 0 ∧ (stdAddChar F).mulShift u = ψ := by
  obtain ⟨u, hu, huniq⟩ := (isPrimitive_stdAddChar F).existsUnique_mulShift_eq ψ
  refine ⟨u, ⟨?_, hu⟩, fun v hv ↦ huniq v hv.2⟩
  rintro rfl
  exact hψ (hu ▸ AddChar.mulShift_zero _)

end TauCeti.FiniteField
