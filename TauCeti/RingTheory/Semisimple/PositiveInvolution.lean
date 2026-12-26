/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import TauCeti.RingTheory.CentralIdempotent
public import TauCeti.RingTheory.Semisimple.Star.Isotypic
public import TauCeti.RingTheory.Semisimple.Trace.Reduced

import Mathlib.Algebra.Star.Center
import TauCeti.RingTheory.Semisimple.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive involutions

Let $`B` be a finite-dimensional semisimple $`\mathbb{Q}`-algebra. An _involution_ of $`B` is an
additive map $`x \mapsto x^*` with $`(x y)^* = y^* x^*` and $`x\cdot\cdot = x`; it is automatically
$`\mathbb{Q}`-linear. It is _positive_ if $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*) > 0` for every
nonzero $`x \in B`, where $`\operatorname{Trd}_{B/\mathbb{Q}}` is the reduced trace
{name}`TauCeti.Algebra.semisimpleReducedTrace` applied to ℚ and $`B`: the sum over the simple
factors $`B_i` of $`B`, with centres $`F_i`, of $`\operatorname{Tr}_{F_i/\mathbb{Q}}` composed with
the reduced trace of $`B_i` over $`F_i`. The Rosati involution of a polarized abelian variety is
positive, and a semisimple $`\mathbb{Q}`-algebra with a positive involution is the starting point of
PEL data.

The definition makes sense for any $`\mathbb{Q}`-algebra; it is the classical notion when $`B` is
finite-dimensional and semisimple.

## Main definitions

* {forward}`TauCeti.PositiveInvolution` of $`B`: a {name}`StarRing` structure on the
  $`\mathbb{Q}`-algebra $`B` with $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*) > 0` for $`x \ne 0`.
* {forward}`TauCeti.PositiveInvolution.ofStarRing`: a {name}`StarRing` structure satisfying the
  positivity inequality is a positive involution; this is the constructor, and
  {forward}`TauCeti.PositiveInvolution.toStarRing` recovers the {name}`StarRing` structure.

## Main results

* {forward}`TauCeti.PositiveInvolution.semisimpleReducedTrace_mul_star_pos`: the defining inequality
  $`\operatorname{Trd}(x x^*) > 0`.
* {forward}`TauCeti.PositiveInvolution.semisimpleReducedTrace_star_mul_pos`: also
  $`\operatorname{Trd}(x^* x) > 0` for $`x \ne 0`.
* {forward}`TauCeti.PositiveInvolution.semisimpleReducedTrace_mul_star_eq_zero`,
  {forward}`TauCeti.PositiveInvolution.semisimpleReducedTrace_star_mul_eq_zero`:
  $`\operatorname{Trd}(x x^*)` and $`\operatorname{Trd}(x^* x)` vanish only at $`x = 0`.
* {forward}`TauCeti.PositiveInvolution.isProperStar`: a positive involution is proper.
* {forward}`TauCeti.PositiveInvolution.center_stable`: a positive involution preserves the centre.
* {forward}`TauCeti.PositiveInvolution.centralIdempotent_fixed`: it fixes every central idempotent.
* {forward}`TauCeti.forall_pos_semisimpleReducedTrace_mul_star_iff_forall_pos_trace`: on a
  finite-dimensional algebra over an ordered field $`F`, an involution has
  $`\operatorname{Trd}_{B/F}(x x^*) > 0` for all $`x \ne 0` exactly when it has
  $`\operatorname{Tr}_{B/F}(L_{x x^*}) > 0` for all $`x \ne 0`; the regular trace is a positive
  multiple of $`\operatorname{Trd}` on each simple factor.
* {forward}`TauCeti.PositiveInvolution.iff_trace_pos`: the case $`F = \mathbb{Q}`, so an involution
  of a finite-dimensional $`\mathbb{Q}`-algebra is positive for the reduced trace
  $`\operatorname{Trd}_{B/\mathbb{Q}}` exactly when it is positive for the regular trace
  $`\operatorname{Tr}_{B/\mathbb{Q}}(L_x)`.
* {forward}`TauCeti.PositiveInvolution.trace_mulLeft_mul_star_pos`:
  $`\operatorname{Tr}_{B/\mathbb{Q}}(L_{x x^*}) > 0` for $`x \ne 0`;
  {forward}`TauCeti.PositiveInvolution.ofTracePos` is the converse constructor, and
  {forward}`TauCeti.PositiveInvolution.toStarRing_ofTracePos` says its involution is the given
  {name}`StarRing` structure.

## Implementation notes

A positive involution bundles its {name}`StarRing` structure, so Mathlib's {name}`star` API applies
to it under {tactic}`letI := P.toStarRing`. For instance {name}`star_rat_smul` says that the
involution is $`\mathbb{Q}`-linear, and {name}`starAddEquiv` and
$`\operatorname{starLinearEquiv}(\mathbb{Q})` are the involution as an equivalence.

## References

* J. S. Milne, _Introduction to Shimura varieties_, Proposition 8.10 and Definition 8.11.
* K.-W. Lan, _Arithmetic compactifications of PEL-type Shimura varieties_, §1.2.1.
* R. Kottwitz, _Points on some Shimura varieties over finite fields_, §5.
-/

public section

namespace TauCeti

section TracePos

variable {F R : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Ring R] [Algebra F R]
  [FiniteDimensional F R] [StarRing R]

/-- *Positivity for the reduced trace is positivity for the regular trace.* On a finite-dimensional
algebra over an ordered field {lean}`F`, an involution has $`\operatorname{Trd}_{R/F}(x x^*) > 0`
for every $`x \ne 0` exactly when it has $`\operatorname{Tr}_{R/F}(L_{x x^*}) > 0` for every
$`x \ne 0`: either condition makes the involution proper, hence {lean}`R` semisimple and $`x x^*`
split along the simple factors, and on a simple factor the two traces have the same sign. -/
theorem forall_pos_semisimpleReducedTrace_mul_star_iff_forall_pos_trace :
    (∀ x : R, x ≠ 0 → 0 < Algebra.semisimpleReducedTrace F R (x * star x)) ↔
      ∀ x : R, x ≠ 0 → 0 < LinearMap.trace F R (LinearMap.mulLeft F (x * star x)) := by
  -- The regular trace `a ↦ Tr_{R/F}(L_a)`, as an additive map.
  let τ := ((LinearMap.trace F R).comp (Algebra.lmul F R).toLinearMap).toAddMonoidHom
  have hτ (a : R) : τ a = LinearMap.trace F R (LinearMap.mulLeft F a) := by
    simp only [τ, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.coe_lmul_eq_mul]
    -- `LinearMap.mul F R a` is left multiplication by `a`.
    exact congrArg _ (LinearMap.ext fun b ↦ (LinearMap.mul_apply' a b).trans
      (LinearMap.mulLeft_apply F a b).symm)
  let Trd := (Algebra.semisimpleReducedTrace F R).toAddMonoidHom
  -- A finite-dimensional algebra with a proper involution is semisimple.
  have hss (_ : IsProperStar R) : IsSemisimpleRing R :=
    have := IsArtinianRing.of_finite F R
    isSemisimpleRing_of_isProperStar R
  have hsign [IsSemisimpleRing R] (c : Ideal R) (hc : c ∈ isotypicComponents R R) (y : R)
      (hy : y ∈ c) : 0 < τ (y * star y) ↔ 0 < Trd (y * star y) := by
    have := isTwoSided_of_mem_isotypicComponents hc
    exact Algebra.trace_mulLeft_pos_iff_semisimpleReducedTrace_pos hc
      (Ideal.mul_mem_right (star y) c hy)
  simp only [← hτ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := hss (isProperStar_of_forall_pos_mul_star Trd h)
    exact forall_pos_mul_star_of_isotypicComponents Trd τ h fun c hc y hy ↦ (hsign c hc y hy).mpr
  · have := hss (isProperStar_of_forall_pos_mul_star τ h)
    exact forall_pos_mul_star_of_isotypicComponents τ Trd h fun c hc y hy ↦ (hsign c hc y hy).mp

end TracePos

variable (B : Type*) [Ring B] [Algebra ℚ B]

/-- A *positive involution* of a $`\mathbb{Q}`-algebra {lean}`B`: a {name}`StarRing` structure
$`x \mapsto x^*` on {lean}`B` (so $`(x y)^* = y^* x^*` and $`x\cdot\cdot = x`) such that the reduced
trace $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*)` is positive for every nonzero $`x`. For {lean}`B`
finite-dimensional and semisimple this is the positivity of the involution in the sense of PEL data.
-/
structure PositiveInvolution where
  /-- *A {name}`StarRing` structure satisfying the positivity inequality is a positive involution.*
-/
  ofStarRing ::
  /-- The involution $`x \mapsto x^*`, as a {name}`StarRing` structure on {lean}`B`. -/
  [toStarRing : StarRing B]
  /-- *Positivity*: $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*) > 0` for every nonzero {lean}`x`. -/
  semisimpleReducedTrace_mul_star_pos (x : B) (hx : x ≠ 0) :
    0 < Algebra.semisimpleReducedTrace ℚ B (x * star x)

namespace PositiveInvolution

variable {B}

/-- Two positive involutions with the same underlying map are equal. -/
@[ext]
theorem ext {P Q : PositiveInvolution B}
    (h : ∀ x, P.toStarRing.star x = Q.toStarRing.star x) : P = Q := by
  obtain @⟨@⟨@⟨@⟨⟨p⟩, _⟩, _⟩, _⟩, _⟩ := P
  obtain @⟨@⟨@⟨@⟨⟨q⟩, _⟩, _⟩, _⟩, _⟩ := Q
  obtain rfl : p = q := funext h
  rfl

variable (P : PositiveInvolution B)

/-- *Positivity of {lean}`x* x`.* For a positive involution, also
$`\operatorname{Trd}_{B/\mathbb{Q}}(x^* x) > 0` for every nonzero {lean}`x`. -/
theorem semisimpleReducedTrace_star_mul_pos {x : B} (hx : x ≠ 0) :
    letI := P.toStarRing
    0 < Algebra.semisimpleReducedTrace ℚ B (star x * x) := by
  let := P.toStarRing
  simpa using P.semisimpleReducedTrace_mul_star_pos (star x) (star_ne_zero.2 hx)

/-- $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*) \ge 0` for every {lean}`x`. -/
theorem semisimpleReducedTrace_mul_star_nonneg (x : B) :
    letI := P.toStarRing
    0 ≤ Algebra.semisimpleReducedTrace ℚ B (x * star x) := by
  let := P.toStarRing
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · exact (P.semisimpleReducedTrace_mul_star_pos x hx).le

/-- $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*) = 0` only for $`x = 0`. -/
@[simp]
theorem semisimpleReducedTrace_mul_star_eq_zero {x : B} :
    letI := P.toStarRing
    Algebra.semisimpleReducedTrace ℚ B (x * star x) = 0 ↔ x = 0 := by
  let := P.toStarRing
  exact ⟨fun h ↦ by_contra fun hx ↦ (P.semisimpleReducedTrace_mul_star_pos x hx).ne' h,
    fun h ↦ by simp [h]⟩

/-- $`\operatorname{Trd}_{B/\mathbb{Q}}(x^* x) \ge 0` for every {lean}`x`. -/
theorem semisimpleReducedTrace_star_mul_nonneg (x : B) :
    letI := P.toStarRing
    0 ≤ Algebra.semisimpleReducedTrace ℚ B (star x * x) := by
  let := P.toStarRing
  simpa using P.semisimpleReducedTrace_mul_star_nonneg (star x)

/-- $`\operatorname{Trd}_{B/\mathbb{Q}}(x^* x) = 0` only for $`x = 0`. -/
@[simp]
theorem semisimpleReducedTrace_star_mul_eq_zero {x : B} :
    letI := P.toStarRing
    Algebra.semisimpleReducedTrace ℚ B (star x * x) = 0 ↔ x = 0 := by
  let := P.toStarRing
  simpa using P.semisimpleReducedTrace_mul_star_eq_zero (x := star x)

/-- *A positive involution is proper*: {forward_lean}`x* x = 0` only for $`x = 0`. -/
theorem isProperStar :
    letI := P.toStarRing
    IsProperStar B := by
  let := P.toStarRing
  exact isProperStar_of_forall_pos_mul_star (Algebra.semisimpleReducedTrace ℚ B).toAddMonoidHom
    P.semisimpleReducedTrace_mul_star_pos

/-- *A positive involution preserves the centre.* -/
theorem center_stable {z : B} (hz : z ∈ Subalgebra.center ℚ B) :
    letI := P.toStarRing
    star z ∈ Subalgebra.center ℚ B := by
  let := P.toStarRing
  exact Set.star_mem_center hz

/-- *A positive involution fixes every central idempotent.* -/
theorem centralIdempotent_fixed {e : B} (he : e ∈ centralIdempotents B) :
    letI := P.toStarRing
    star e = e := by
  let := P.toStarRing
  have := P.isProperStar
  exact star_eq_self_of_mem_centralIdempotents he

section Trace

variable [FiniteDimensional ℚ B]

/-- *Positivity for the reduced trace is positivity for the regular trace.* On a finite-dimensional
$`\mathbb{Q}`-algebra, an involution has $`\operatorname{Trd}_{B/\mathbb{Q}}(x x^*) > 0` for every
$`x \ne 0` exactly when it has $`\operatorname{Tr}_{B/\mathbb{Q}}(L_{x x^*}) > 0` for every
$`x \ne 0`: either condition makes the involution proper, hence {lean}`B` semisimple, so $`x x^*`
splits along the simple factors, and on a simple factor $`c` the regular trace is $`d_c > 0` times
the reduced trace. This is the case $`F = \mathbb{Q}` of
{name}`TauCeti.forall_pos_semisimpleReducedTrace_mul_star_iff_forall_pos_trace`. -/
theorem iff_trace_pos [StarRing B] :
    (∀ x : B, x ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (x * star x)) ↔
      ∀ x : B, x ≠ 0 → 0 < LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (x * star x)) :=
  forall_pos_semisimpleReducedTrace_mul_star_iff_forall_pos_trace

/-- *Positivity for the regular trace*: a positive involution has
$`\operatorname{Tr}_{B/\mathbb{Q}}(L_{x x^*}) > 0` for every nonzero {lean}`x`. -/
theorem trace_mulLeft_mul_star_pos {x : B} (hx : x ≠ 0) :
    letI := P.toStarRing
    0 < LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (x * star x)) := by
  let := P.toStarRing
  exact iff_trace_pos.mp P.semisimpleReducedTrace_mul_star_pos x hx

/-- A {name}`StarRing` structure on a finite-dimensional $`\mathbb{Q}`-algebra with
$`\operatorname{Tr}_{B/\mathbb{Q}}(L_{x x^*}) > 0` for every nonzero $`x` is a positive involution.
-/
def ofTracePos [StarRing B]
    (h : ∀ x : B, x ≠ 0 → 0 < LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (x * star x))) :
    PositiveInvolution B :=
  ofStarRing (iff_trace_pos.mpr h)

/-- The involution of {name}`ofTracePos` is the given {name}`StarRing` structure. -/
@[simp]
theorem toStarRing_ofTracePos [inst : StarRing B]
    (h : ∀ x : B, x ≠ 0 → 0 < LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (x * star x))) :
    (ofTracePos h).toStarRing = inst := by
  unfold ofTracePos
  rfl

end Trace

end PositiveInvolution

end TauCeti
