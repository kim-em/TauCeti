/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient of $`X \to R` by one vector with a unit coordinate

Let $`R` be a ring, $`X` a type with a distinguished point $`x_0`, and $`w : X \to R` a vector with
$`w x_0 = 1`. Every $`u : X \to R` decomposes uniquely as $`u x_0 \cdot w` plus a vector vanishing
at $`x_0`, which gives a change of coordinates on the product module $`X \to R`: the new coordinates
of $`u` are $`u(x) - u(x_0) \cdot w(x)` for $`x \ne x_0` together with $`u x_0`. (For finite $`X`
this is the change of basis replacing the coordinate vector at $`x_0` by $`w`.) The resulting linear
isomorphism

$`\operatorname{piSplitAt}(x_0, w, hw)`, an $`R`-linear equivalence
$`(X \to R) \simeq (\{x \mid x \neq x_0\} \to R) \times R`

sends $`c \cdot w` to $`(0, c)`. Composing with reduction modulo an element $`q` in the second
factor gives a surjective linear map onto $`(\{x \mid x \neq x_0\} \to R) \times R/(q)` whose kernel
is exactly the span of the single vector $`q \cdot w`, hence the identification

$`(X \to R)/\operatorname{span}\{q \cdot w\} \simeq (\{x \mid x \neq x_0\} \to R) \times R/(q)` (an
$`R`-linear isomorphism).

Every vector $`v` with a coordinate $`v x_0` dividing all the other coordinates has the shape
$`v = v x_0 \cdot w` with $`w x_0 = 1`
({forward (full := TauCeti.exists_eq_smul_of_forall_dvd)}`exists_eq_smul_of_forall_dvd`); over a
valuation ring every vector on a finite nonempty index type has such a coordinate. This is the
linear algebra behind the structure of the abelianization of a one-relator pro-$`p` group: the
relator contributes the single vector $`v = q \cdot w` to $`\mathbb{Z}_p^n`, and the quotient is
$`\mathbb{Z}_p^{n-1} \times \mathbb{Z}_p/q`.

## Main definitions

* {forward}`TauCeti.LinearEquiv.piSplitAt`: the change of coordinates
  $`(X \to R) \simeq (\{x \mid x \neq x_0\} \to R) \times R` (an $`R`-linear equivalence) replacing
  the coordinate at $`x_0` by the coordinate along $`w`.
* {forward}`TauCeti.LinearMap.piSplitAtQuot`: the composite with reduction modulo $`q` in the second
  factor.
* {forward}`TauCeti.LinearEquiv.piQuotSpanSmul`: the induced $`R`-linear isomorphism
  $`(X \to R)/\operatorname{span}\{q \cdot w\} \simeq_{R} (\{x \mid x \neq x_0\} \to R) \times R/(q)`.

## Main results

* {forward}`TauCeti.LinearMap.ker_piSplitAtQuot`,
  {forward}`TauCeti.LinearMap.piSplitAtQuot_surjective`: the kernel of the reduction is the span of
  $`q \cdot w`, and it is surjective.
* {forward}`TauCeti.exists_eq_smul_of_forall_dvd`: a vector with a coordinate dividing all the
  others is a multiple of a vector with a $`1` at that coordinate.
-/

public section

namespace TauCeti

/-- A vector with a coordinate {lean}`v x₀` dividing every coordinate is $`v x_0 \cdot w` for a
vector $`w` with $`w x_0 = 1`. -/
theorem exists_eq_smul_of_forall_dvd {R X : Type*} [Monoid R] {v : X → R} {x₀ : X}
    (h : ∀ x, v x₀ ∣ v x) : ∃ w : X → R, w x₀ = 1 ∧ v = v x₀ • w := by
  classical
  choose c hc using h
  refine ⟨Function.update c x₀ 1, Function.update_self x₀ 1 c, funext fun x ↦ ?_⟩
  rcases eq_or_ne x x₀ with rfl | hx
  · simp
  · simp [Function.update_of_ne hx, hc x]

variable {R : Type*} [Ring R] {X : Type*}

namespace LinearEquiv

variable (x₀ : X) (w : X → R) (hw : w x₀ = 1)

open Classical in
/-- *The change of coordinates on $`X \to R` replacing the coordinate at {lean}`x₀` by the
coordinate along {lean}`w`.* For {lean}`w x₀ = 1`, every $`u : X \to R` decomposes uniquely as
$`u x_0 \cdot w` plus a vector vanishing at {lean}`x₀`; the new coordinates of $`u` are
$`u(x) - u(x_0) \cdot w(x)` at $`x \ne x_0` and $`u x_0` along {lean}`w`. For finite {lean}`X` this
is the change of basis from the coordinate vectors to {lean}`w` together with the coordinate vectors
at $`x \ne x_0`. -/
noncomputable def piSplitAt : (X → R) ≃ₗ[R] ({x // x ≠ x₀} → R) × R where
  toFun u := (fun x ↦ u x - u x₀ * w x, u x₀)
  invFun a x := (if h : x = x₀ then 0 else a.1 ⟨x, h⟩) + a.2 * w x
  map_add' u v := by ext <;> simp [add_mul, sub_add_sub_comm]
  map_smul' c u := by ext <;> simp [mul_sub, mul_assoc]
  left_inv u := funext fun x ↦ by by_cases h : x = x₀ <;> simp [h, hw]
  right_inv a := Prod.ext (funext fun x ↦ by simp [x.property, hw]) (by simp [hw])

@[simp]
theorem piSplitAt_apply (u : X → R) :
    piSplitAt x₀ w hw u = (fun x : {x // x ≠ x₀} ↦ u x - u x₀ * w x, u x₀) :=
  (rfl)

@[simp]
theorem piSplitAt_symm_apply [DecidableEq X] (a : ({x // x ≠ x₀} → R) × R) (x : X) :
    (piSplitAt x₀ w hw).symm a x = (if h : x = x₀ then 0 else a.1 ⟨x, h⟩) + a.2 * w x := by
  by_cases h : x = x₀ <;> simp [piSplitAt, h]

/-- The change of coordinates sends a multiple of {lean}`w` to the corresponding multiple in the
second factor. -/
theorem piSplitAt_smul (c : R) : piSplitAt x₀ w hw (c • w) = (0, c) := by
  ext x <;> simp [hw]

/-- The change of coordinates fixes the coordinate vectors at $`x \ne x_0`. -/
theorem piSplitAt_single_of_ne [DecidableEq X] {x : X} (hx : x ≠ x₀) :
    piSplitAt x₀ w hw (Pi.single x 1) = (Pi.single ⟨x, hx⟩ 1, 0) := by
  ext y
  · simp [Pi.single_apply, Subtype.ext_iff, hx.symm]
  · simp [hx.symm]

/-- The change of coordinates sends the coordinate vector at {lean}`x₀` to $`(-w, 1)`: it is
{lean}`w` minus the vector $`w - e_{x_0}` supported away from {lean}`x₀`. -/
theorem piSplitAt_single_self [DecidableEq X] :
    piSplitAt x₀ w hw (Pi.single x₀ 1) = (fun x : {x // x ≠ x₀} ↦ -w x, 1) := by
  ext y
  · simp [Pi.single_eq_of_ne y.property]
  · simp

end LinearEquiv

namespace LinearMap

variable (x₀ : X) (w : X → R) (hw : w x₀ = 1) (q : R)

/-- The change of coordinates {name}`LinearEquiv.piSplitAt` followed by reduction modulo {lean}`q`
on the coordinate along {lean}`w`. Its kernel is the span of $`q \cdot w`
({forward}`ker_piSplitAtQuot`), and it is surjective ({forward}`piSplitAtQuot_surjective`). -/
noncomputable def piSplitAtQuot : (X → R) →ₗ[R] ({x // x ≠ x₀} → R) × (R ⧸ Ideal.span {q}) :=
  (LinearMap.id.prodMap (Ideal.span {q}).mkQ) ∘ₗ (LinearEquiv.piSplitAt x₀ w hw).toLinearMap

@[simp]
theorem piSplitAtQuot_apply (u : X → R) :
    piSplitAtQuot x₀ w hw q u =
      (fun x : {x // x ≠ x₀} ↦ u x - u x₀ * w x,
        (Submodule.Quotient.mk (u x₀) : R ⧸ Ideal.span {q})) :=
  (rfl)

/-- The reduction composed with the inverse change of coordinates is reduction modulo {lean}`q` on
the second coordinate. -/
theorem piSplitAtQuot_piSplitAt_symm (a : {x // x ≠ x₀} → R) (b : R) :
    piSplitAtQuot x₀ w hw q ((LinearEquiv.piSplitAt x₀ w hw).symm (a, b)) =
      (a, Submodule.Quotient.mk b) := by
  simp [piSplitAtQuot]

/-- The change of coordinates followed by reduction modulo {lean}`q` is surjective. -/
theorem piSplitAtQuot_surjective : Function.Surjective (piSplitAtQuot x₀ w hw q) := by
  rintro ⟨a, b⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact ⟨(LinearEquiv.piSplitAt x₀ w hw).symm (a, c), piSplitAtQuot_piSplitAt_symm x₀ w hw q a c⟩

/-- The reduction fixes the coordinate vectors at $`x \ne x_0`. -/
theorem piSplitAtQuot_single_of_ne [DecidableEq X] {x : X} (hx : x ≠ x₀) :
    piSplitAtQuot x₀ w hw q (Pi.single x 1) = (Pi.single ⟨x, hx⟩ 1, 0) := by
  simp [piSplitAtQuot, LinearEquiv.piSplitAt_single_of_ne x₀ w hw hx]

/-- The reduction sends the coordinate vector at {lean}`x₀` to $`(-w, 1)`. -/
theorem piSplitAtQuot_single_self [DecidableEq X] :
    piSplitAtQuot x₀ w hw q (Pi.single x₀ 1) =
      (fun x : {x // x ≠ x₀} ↦ -w x, Submodule.Quotient.mk 1) := by
  simp [piSplitAtQuot, LinearEquiv.piSplitAt_single_self x₀ w hw]

/-- *The kernel of the reduction is the span of $`q \cdot w`.* -/
theorem ker_piSplitAtQuot : LinearMap.ker (piSplitAtQuot x₀ w hw q) = Submodule.span R {q • w} := by
  ext u
  simp only [LinearMap.mem_ker, piSplitAtQuot_apply, Prod.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton', Submodule.mem_span_singleton,
    funext_iff, Pi.zero_apply, sub_eq_zero, Subtype.forall, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h, a, ha⟩
    refine ⟨a, fun x ↦ ?_⟩
    rcases eq_or_ne x x₀ with rfl | hx
    · simp [hw, ha]
    · rw [h x hx, ← ha, mul_assoc]
  · rintro ⟨a, ha⟩
    simp [← ha, hw, mul_assoc]

end LinearMap

namespace LinearEquiv

variable (x₀ : X) (w : X → R) (hw : w x₀ = 1) (q : R)

/-- *The quotient of $`X \to R` by one vector.* For {lean}`w x₀ = 1`, the quotient of $`X \to R` by
the span of $`q \cdot w` is $`(\{x \mid x \neq x_0\} \to R) \times R/(q)`, through the change of
coordinates {name}`LinearEquiv.piSplitAt`. -/
noncomputable def piQuotSpanSmul :
    ((X → R) ⧸ Submodule.span R {q • w}) ≃ₗ[R] ({x // x ≠ x₀} → R) × (R ⧸ Ideal.span {q}) :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.ker_piSplitAtQuot x₀ w hw q).symm).trans
    ((LinearMap.piSplitAtQuot x₀ w hw q).quotKerEquivOfSurjective
      (LinearMap.piSplitAtQuot_surjective x₀ w hw q))

@[simp]
theorem piQuotSpanSmul_mk (u : X → R) :
    piQuotSpanSmul x₀ w hw q (Submodule.Quotient.mk u) = LinearMap.piSplitAtQuot x₀ w hw q u := by
  simp [piQuotSpanSmul]

/-- The inverse of {name}`piQuotSpanSmul` sends the class of $`(a, b)` to the class of the vector
with coordinates {lean}`a` away from {lean}`x₀` and {lean}`b` along {lean}`w`, that is of
{lean}`(piSplitAt x₀ w hw).symm (a, b)`. -/
@[simp]
theorem piQuotSpanSmul_symm_mk (a : {x // x ≠ x₀} → R) (b : R) :
    (piQuotSpanSmul x₀ w hw q).symm (a, Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ((piSplitAt x₀ w hw).symm (a, b)) := by
  rw [LinearEquiv.symm_apply_eq, piQuotSpanSmul_mk, LinearMap.piSplitAtQuot_piSplitAt_symm]

end LinearEquiv

end TauCeti
