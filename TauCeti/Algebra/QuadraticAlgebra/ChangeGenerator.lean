/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of generator and the comparison with discriminant zero

Mathlib's {name}`QuadraticAlgebra.changeGenerator` applied to $`a`, $`b`, $`u`, $`k` is the
$`R`-algebra map {forward_lean}`QuadraticAlgebra R a' b' → QuadraticAlgebra R a b` sending $`\omega`
to $`u \cdot \omega + k`. This file proves that every such map commutes with conjugation, preserves
norms and traces, and commutes with the coefficientwise maps $`\operatorname{mapRingHom}(f)`. None
of these needs $`u` to be regular.

It then specializes to $`u = 2`, $`k = -b`. For {forward_lean}`B = QuadraticAlgebra R a b` of
discriminant $`d = b^2 + 4a`, the element $`2\omega - b` of $`B` squares to $`d`, so
$`\omega \mapsto 2\omega - b` defines an $`R`-algebra map
$`\operatorname{QuadraticAlgebra}(R, d, 0) \to B` ({forward}`QuadraticAlgebra.algHomOfDiscrZero`).
When $`2` is invertible it is the inverse of Mathlib's {name}`QuadraticAlgebra.algEquivDiscrZero`;
in general it sends $`x + y\omega` to $`(x - by) + 2y\omega`, so it is injective exactly when $`2`
is regular, bijective exactly when $`2` is a unit, and its image is
$`\{x + y\omega \mid 2 \mid y\}`.

The source parameter $`e` of {forward_lean}`QuadraticAlgebra R d e` carries a hypothesis $`e = 0`
rather than being the literal $`0`, so that the map can be formed after a change of coefficients,
where the reduced parameter $`f(0)` is not syntactically $`0`.

## Main definitions

* {forward}`QuadraticAlgebra.algHomOfDiscrZero`: the algebra map
  $`\operatorname{QuadraticAlgebra}(R, \operatorname{discr}(a, b), 0) \to B` sending $`\omega` to
  $`2\omega - b`.

## Main results

* {forward}`QuadraticAlgebra.star_changeGenerator`,
  {forward (full := QuadraticAlgebra.norm_changeGenerator)}`norm_changeGenerator`,
  {forward (full := QuadraticAlgebra.trace_changeGenerator)}`trace_changeGenerator`,
  {forward (full := QuadraticAlgebra.mapRingHom_changeGenerator)}`mapRingHom_changeGenerator`:
  compatibility of every change of generator with conjugation, norm, trace and coefficients.
* {forward}`QuadraticAlgebra.mem_range_algHomOfDiscrZero_iff`: the image of
  {forward (full := QuadraticAlgebra.algHomOfDiscrZero)}`algHomOfDiscrZero` is
  $`\{z \mid 2 \mid \operatorname{im}(z)\}`.
* {forward}`QuadraticAlgebra.injective_algHomOfDiscrZero_iff`,
  {forward (full := QuadraticAlgebra.bijective_algHomOfDiscrZero_iff)}`bijective_algHomOfDiscrZero_iff`:
  injectivity and bijectivity in terms of $`2`.
-/

public section

namespace QuadraticAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]

section changeGenerator

variable {a b u k a' b' : R} (ha : a' = u ^ 2 * a - u * b * k - k ^ 2) (hb : b' = u * b + 2 * k)
include ha hb

/-- A change of generator commutes with conjugation. -/
theorem star_changeGenerator (z : QuadraticAlgebra R a' b') :
    changeGenerator a b u k ha hb (star z) = star (changeGenerator a b u k ha hb z) := by
  subst hb
  ext <;> simp
  ring

/-- A change of generator preserves norms. -/
theorem norm_changeGenerator (z : QuadraticAlgebra R a' b') :
    norm (changeGenerator a b u k ha hb z) = norm z := by
  subst ha hb
  simp [norm_def]
  ring

/-- A change of generator preserves traces. -/
theorem trace_changeGenerator (z : QuadraticAlgebra R a' b') :
    trace (changeGenerator a b u k ha hb z) = trace z := by
  subst hb
  simp [trace_def]
  ring

/-- *Compatibility with a change of coefficients.* For a ring map {lean}`f : R →+* S`, a change of
generator commutes with the coefficientwise maps {lean}`mapRingHom f`. -/
theorem mapRingHom_changeGenerator (f : R →+* S) (z : QuadraticAlgebra R a' b') :
    mapRingHom f a b (changeGenerator a b u k ha hb z) =
      changeGenerator (f a) (f b) (f u) (f k) (by simp [ha]) (by simp [hb, map_ofNat])
        (mapRingHom f a' b' z) := by
  ext <;> simp

end changeGenerator

section DiscrZero

variable {a b d e : R}

variable (a b) in
/-- *The comparison with discriminant zero.* For $`d = \operatorname{discr}(a, b) = b^2 + 4a` and
$`e = 0`, the {lean}`R`-algebra map {lean}`QuadraticAlgebra R d e → QuadraticAlgebra R a b` sending
$`\omega` to $`2\omega - b`, the change of generator with $`u = 2` and $`k = -b`. It runs opposite
to Mathlib's {name}`algEquivDiscrZero`. -/
def algHomOfDiscrZero (hd : d = discr a b) (he : e = 0) :
    QuadraticAlgebra R d e →ₐ[R] QuadraticAlgebra R a b :=
  changeGenerator a b 2 (-b) (by rw [hd, discr_def]; ring) (by rw [he]; ring)

@[simp]
theorem re_algHomOfDiscrZero (hd : d = discr a b) (he : e = 0) (z : QuadraticAlgebra R d e) :
    (algHomOfDiscrZero a b hd he z).re = z.re - b * z.im := by
  simp [algHomOfDiscrZero]
  ring

@[simp]
theorem im_algHomOfDiscrZero (hd : d = discr a b) (he : e = 0) (z : QuadraticAlgebra R d e) :
    (algHomOfDiscrZero a b hd he z).im = 2 * z.im := by
  simp [algHomOfDiscrZero, mul_comm]

/-- {name}`algHomOfDiscrZero` sends $`\omega` to $`2\omega - b`, whose square is {lean}`discr a b`.
-/
@[simp]
theorem algHomOfDiscrZero_omega (hd : d = discr a b) (he : e = 0) :
    algHomOfDiscrZero a b hd he ω = ⟨-b, 2⟩ := by
  ext <;> simp

/-- When $`2` is invertible, {name}`algHomOfDiscrZero` is the inverse of Mathlib's
{name}`algEquivDiscrZero`. -/
theorem algHomOfDiscrZero_eq_algEquivDiscrZero_symm [Invertible (2 : R)] :
    algHomOfDiscrZero a b rfl rfl = ((algEquivDiscrZero a b).symm : _ →ₐ[R] _) :=
  algHom_ext (by ext <;> simp)

/-- {name}`algHomOfDiscrZero` is injective exactly when $`2` is regular in {lean}`R`. -/
theorem injective_algHomOfDiscrZero_iff (hd : d = discr a b) (he : e = 0) :
    Function.Injective (algHomOfDiscrZero a b hd he) ↔ IsRegular (2 : R) := by
  rw [← isRegular_im_omega_iff_injective, im_algHomOfDiscrZero, im_omega, mul_one]

/-- {name}`algHomOfDiscrZero` is bijective exactly when $`2` is a unit in {lean}`R`. -/
theorem bijective_algHomOfDiscrZero_iff (hd : d = discr a b) (he : e = 0) :
    Function.Bijective (algHomOfDiscrZero a b hd he) ↔ IsUnit (2 : R) := by
  rw [← isUnit_im_omega_iff_bijective, im_algHomOfDiscrZero, im_omega, mul_one]

/-- *The image of the comparison.* An element of {lean}`QuadraticAlgebra R a b` lies in the image
of {name}`algHomOfDiscrZero` exactly when $`2` divides its $`\omega`-coordinate. -/
theorem mem_range_algHomOfDiscrZero_iff (hd : d = discr a b) (he : e = 0)
    {z : QuadraticAlgebra R a b} :
    z ∈ (algHomOfDiscrZero a b hd he).range ↔ 2 ∣ z.im := by
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨⟨z.re + b * y, y⟩, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.im, im_algHomOfDiscrZero hd he w⟩
  · ext <;> simp [hy]

/-- {name}`algHomOfDiscrZero` commutes with conjugation. -/
theorem star_algHomOfDiscrZero (hd : d = discr a b) (he : e = 0) (z : QuadraticAlgebra R d e) :
    algHomOfDiscrZero a b hd he (star z) = star (algHomOfDiscrZero a b hd he z) :=
  star_changeGenerator _ _ z

/-- {name}`algHomOfDiscrZero` preserves norms. -/
theorem norm_algHomOfDiscrZero (hd : d = discr a b) (he : e = 0) (z : QuadraticAlgebra R d e) :
    norm (algHomOfDiscrZero a b hd he z) = norm z :=
  norm_changeGenerator _ _ z

/-- {name}`algHomOfDiscrZero` preserves traces. -/
theorem trace_algHomOfDiscrZero (hd : d = discr a b) (he : e = 0) (z : QuadraticAlgebra R d e) :
    trace (algHomOfDiscrZero a b hd he z) = trace z :=
  trace_changeGenerator _ _ z

/-- For a ring map {lean}`f : R →+* S`, {name}`algHomOfDiscrZero` commutes with the coefficientwise
maps {lean}`mapRingHom f`. -/
theorem mapRingHom_algHomOfDiscrZero (f : R →+* S) (hd : d = discr a b) (he : e = 0)
    (z : QuadraticAlgebra R d e) :
    mapRingHom f a b (algHomOfDiscrZero a b hd he z) =
      algHomOfDiscrZero (f a) (f b) (by rw [hd, map_discr]) (by rw [he, map_zero])
        (mapRingHom f d e z) := by
  simp only [algHomOfDiscrZero, mapRingHom_changeGenerator, map_ofNat, map_neg]

end DiscrZero

end QuadraticAlgebra
