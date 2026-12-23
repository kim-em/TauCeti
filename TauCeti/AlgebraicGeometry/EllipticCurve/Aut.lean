/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import Mathlib.Algebra.Polynomial.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of an elliptic curve

Let $`E` be an elliptic curve over a field $`K`. Over a field, isomorphisms of Weierstrass curves
are exactly the admissible changes of variables {name}`WeierstrassCurve.VariableChange` over $`K`,
acting via $`\cdot`; the automorphisms of $`E` are therefore the $`C` in
{name (full := WeierstrassCurve.VariableChange)}`VariableChange` $`K` with $`C \cdot E = E`. This
file proves the classical fact (Silverman, _The Arithmetic of Elliptic Curves_, III.10) that if
$`j(E) \notin \{0, 1728\}` then the only automorphisms of $`E` are $`\pm1`, uniformly in the
characteristic, and that in general the automorphism group is finite, over any integral domain.

## Main definitions and statements

* {forward}`WeierstrassCurve.eq_one_or_eq_negVariableChange_of_smul_eq`: if
  $`j(E) \notin \{0, 1728\}` then any $`C` in
  {name (full := WeierstrassCurve.VariableChange)}`VariableChange` $`K` with $`C \cdot E = E` equals
  $`1` or $`\operatorname{negVariableChange}(E)`.
* {forward}`WeierstrassCurve.eq_one_or_eq_negVariableChange_map`: the same dichotomy for the image
  of $`E` under any injective ring map, with the $`j`-hypotheses still read on $`E` itself.
* {forward}`WeierstrassCurve.autGroup` $`E`: the automorphism group of $`E`, as the stabiliser of
  $`E` under the action of {name (full := WeierstrassCurve.VariableChange)}`VariableChange` $`K`. It
  is an {kw}`abbrev`, so Mathlib's {name}`MulAction.stabilizer` API applies to it unchanged.
* {forward}`WeierstrassCurve.autGroupMulEquiv`: for $`j(E) \notin \{0, 1728\}`, the isomorphism
  $`\operatorname{autGroup}(E) \simeq_{*} \operatorname{Multiplicative}(\operatorname{ZMod}(2))`,
  obtained from Mathlib's {name}`zmodMulEquivOfGenerator` with
  $`\operatorname{negVariableChange}(E)` as the generator.
* {forward}`WeierstrassCurve.finite_autGroup`: the automorphism group of an elliptic curve over an
  integral domain is finite, in every characteristic.

## Implementation notes

The proof is broken into pieces. $`j \notin \{0, 1728\}` is equivalent to $`c_4 \ne 0` and
$`c_6 \ne 0` ({name (full := WeierstrassCurve.j_eq_zero_iff)}`j_eq_zero_iff` and
{name (full := WeierstrassCurve.j_eq_1728_iff)}`j_eq_1728_iff`). From the transformation laws of
$`c_4` and $`c_6` one gets $`u^2 = 1` ({forward}`WeierstrassCurve.u_eq_one_or_eq_neg_one`), which
reduces everything to the case $`u = 1`. There $`r = 0` follows from the transformation laws of
$`b_4`, $`b_6`, $`b_8` ({forward}`WeierstrassCurve.r_eq_zero_of_u_eq_one`), and then $`s`, $`t` are
read off from those of $`a_1`, $`a_2`, $`a_3`, $`a_4`
({forward}`WeierstrassCurve.eq_one_or_eq_negVariableChange_of_u_eq_one`, where the
{name (full := WeierstrassCurve.negVariableChange)}`negVariableChange` value can occur only in
characteristic $`2`).

Finiteness in general does not classify the automorphisms. The discriminant forces $`u^{12} = 1`.
The transformation laws of $`b_8` and $`b_6` are a quartic and a cubic equation for $`r`, with
leading coefficients $`3` and $`4`, which do not both vanish; those of $`a_2` and $`a_6` are monic
quadratic equations for $`s` and $`t`. So each coordinate of $`C` ranges over a finite set.

The classification of twists quantifies over this group: for $`j \notin \{0, 1728\}` the pointed
twists of $`E` are exactly the quadratic twists because this group is $`\{\pm 1\}`.

The $`j \notin \{0, 1728\}` classification is adapted from the FLT project
([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT),
[FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Aut.lean](https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396/FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Aut.lean)
at commit [bc2fe8ff7396](https://github.com/ImperialCollegeLondon/FLT/commit/bc2fe8ff7396), FLT PR
#1088, Apache 2.0). That file's own header credits Michael Stoll and Claude as authors, and it has
not been touched in FLT since
[bc2fe8ff7396](https://github.com/ImperialCollegeLondon/FLT/commit/bc2fe8ff7396), so that commit and
the later commit
[d18b563029f3](https://github.com/ImperialCollegeLondon/FLT/commit/d18b563029f3) (a Mathlib bump)
agree on it verbatim. Following this repository's
convention for adapted material, the upstream authorship is credited here rather than in the
copyright header.
-/

public section

namespace WeierstrassCurve

section Field

variable {K : Type*} [Field K] (E : WeierstrassCurve K)

/-! ### $`\operatorname{Aut}(E) = \{\pm 1\}` for $`j \notin \{0, 1728\}`

Throughout, $`C \cdot E = E` is an automorphism of $`E`; the nonvanishing of {name}`c₄` and
{name}`c₆` encodes $`j \notin \{0, 1728\}`. -/

/-- An automorphism {lean}`C` of {lean}`E` with {lean}`C.u = 1` has no $`x`-translation:
{lean}`C.r = 0`. This follows from the transformation laws of {name}`b₄`, {name}`b₆`, {name}`b₈`
together with $`c_6 \ne 0`. -/
private lemma r_eq_zero_of_u_eq_one (hc6 : E.c₆ ≠ 0) {C : VariableChange K} (hu : C.u = 1)
    (hCE : C • E = E) : C.r = 0 := by
  rw [c₆] at hc6
  have eb4 := congrArg b₄ hCE
  have eb6 := congrArg b₆ hCE
  have eb8 := congrArg b₈ hCE
  simp only [variableChange_b₄, hu, inv_one, Units.val_one, one_pow, one_mul,
    variableChange_b₆, variableChange_b₈] at eb4 eb6 eb8
  grobner

/-- An automorphism {lean}`C` of {lean}`E` with {lean}`C.u = 1` is either the identity or
{lean}`negVariableChange E`. After {name}`r_eq_zero_of_u_eq_one`, the {name}`a₁` and {name}`a₃` laws
give $`2s = 2t = 0`; in characteristic $`\ne 2` this forces $`s = t = 0`, and in characteristic $`2`
the {name}`a₂`, {name}`a₄` laws pin $`(s, t)` down to either $`(0, 0)` or $`(-a_1, -a_3)`. -/
private lemma eq_one_or_eq_negVariableChange_of_u_eq_one (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0)
    {C : VariableChange K} (hu : C.u = 1) (hCE : C • E = E) :
    C = 1 ∨ C = E.negVariableChange := by
  have hr : C.r = 0 := E.r_eq_zero_of_u_eq_one hc6 hu hCE
  obtain ⟨e1, e2, e3, e4, -⟩ := WeierstrassCurve.ext_iff.mp hCE
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, hu,
    inv_one, Units.val_one, one_pow, one_mul] at e1 e2 e3 e4
  rcases eq_or_ne (2 : K) 0 with h2 | h2
  · -- characteristic `2`: `a₁ ≠ 0` (else `c₄ = a₁⁴ = 0`); the `a₂`, `a₄` laws force `(s, t)` to
    -- be `(0, 0)` or `(-a₁, -a₃)`, the latter being `negVariableChange` since `-1 = 1`.
    have ha1 : E.a₁ ≠ 0 := by rw [c₄, b₂, b₄] at hc4; grobner
    have hq2 : C.s * (E.a₁ + C.s) = 0 := by linear_combination -e2 + 3 * hr
    have hq4 : C.s * E.a₃ + C.t * E.a₁ = 0 := by
      linear_combination -e4 + (2 * E.a₂ - C.s * E.a₁ + 3 * C.r) * hr - C.s * C.t * h2
    rcases (mul_eq_zero.mp hq2).imp id eq_neg_of_add_eq_zero_right with hs | hs
    · have ht : C.t = 0 := by grobner
      exact .inl (VariableChange.ext hu hr hs ht)
    · have ht : C.t = -E.a₃ := by grobner
      have hu1neg : (1 : Kˣ) = -1 := by ext; push_cast; linear_combination h2
      exact .inr (VariableChange.ext (by simpa using hu.trans hu1neg) (by simpa using hr)
        (by simpa using hs) (by simpa using ht))
  · -- characteristic `≠ 2`: `2s = 2t = 0`, so `s = t = 0` and `C = 1`.
    have hs : C.s = 0 := by grobner
    have ht : C.t = 0 := by grobner
    exact .inl (VariableChange.ext hu hr hs ht)

/-- The $`u`-coefficient of an automorphism {lean}`C` of {lean}`E` (with $`c_4, c_6 \ne 0`)
satisfies $`u^2 = 1`: the {name}`c₄` and {name}`c₆` laws give $`u^4 = u^6 = 1`. -/
private lemma u_eq_one_or_eq_neg_one (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) {C : VariableChange K}
    (hCE : C • E = E) : C.u = 1 ∨ C.u = -1 := by
  have hu4 : (C.u : K) ^ 4 = 1 := by
    have h := congrArg c₄ hCE
    rwa [variableChange_c₄, Units.val_inv_eq_inv_val, mul_eq_right₀ hc4, inv_pow, inv_eq_one] at h
  have hu6 : (C.u : K) ^ 6 = 1 := by
    have h := congrArg c₆ hCE
    rwa [variableChange_c₆, Units.val_inv_eq_inv_val, mul_eq_right₀ hc6, inv_pow, inv_eq_one] at h
  have hu2 : (C.u : K) * (C.u : K) = 1 := by linear_combination hu6 - (C.u : K) ^ 2 * hu4
  exact (mul_self_eq_one_iff.mp hu2).imp Units.val_eq_one.mp Units.val_eq_neg_one.mp

/-- If $`c_4 \ne 0` and $`c_6 \ne 0` then the only admissible changes of variables fixing {lean}`E`
are $`1` and {lean}`negVariableChange E`. This is the form of $`\operatorname{Aut}(E) = \{\pm 1\}`
phrased via $`c_4, c_6` (equivalent to $`j \notin \{0, 1728\}` for an elliptic curve, see
{forward}`eq_one_or_eq_negVariableChange_of_smul_eq`). -/
private theorem eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq_field
    (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) {C : VariableChange K} (hC : C • E = E) :
    C = 1 ∨ C = E.negVariableChange := by
  rcases E.u_eq_one_or_eq_neg_one hc4 hc6 hC with hu | hu
  · exact E.eq_one_or_eq_negVariableChange_of_u_eq_one hc4 hc6 hu hC
  · -- Reduce `u = -1` to `u = 1` by composing with the involution `negVariableChange E`.
    have hDu : (E.negVariableChange * C).u = 1 := by
      simp [VariableChange.mul_def, hu]
    have hDE : (E.negVariableChange * C) • E = E := by
      rw [mul_smul, hC, negVariableChange_smul_self]
    have hCeq : C = E.negVariableChange * (E.negVariableChange * C) := by
      rw [← mul_assoc, negVariableChange_mul_self, one_mul]
    rcases E.eq_one_or_eq_negVariableChange_of_u_eq_one hc4 hc6 hDu hDE with h | h
    · right; rw [hCeq, h, mul_one]
    · left; rw [hCeq, h, negVariableChange_mul_self]

end Field

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] (E : WeierstrassCurve A)

/-- If $`c_4 \ne 0` and $`c_6 \ne 0` then the only admissible changes of variables fixing {lean}`E`
are $`1` and {lean}`negVariableChange E`.

The classification is a statement about an integral domain, not a field: the argument is
cancellation and zero-product reasoning throughout. It is obtained here from the field case by base
change to the fraction field, where every hypothesis and conclusion transfers along the injection —
{name}`c₄`, {name}`c₆` by {name}`map_c₄`/{name}`map_c₆`, the fixing equation by
{name (scope := "Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange")}`WeierstrassCurve.VariableChange.map_variableChange`,
and the conclusion back down by {name}`VariableChange.map_injective`. -/
theorem eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq
    (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) {C : VariableChange A} (hC : C • E = E) :
    C = 1 ∨ C = E.negVariableChange := by
  set φ := algebraMap A (FractionRing A)
  have hinj : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hC' : (C.map φ) • (E.map φ) = E.map φ := by
    rw [map_variableChange, hC]
  have h4 : (E.map φ).c₄ ≠ 0 := by rw [map_c₄]; exact fun h ↦ hc4 (hinj (by simpa using h))
  have h6 : (E.map φ).c₆ ≠ 0 := by rw [map_c₆]; exact fun h ↦ hc6 (hinj (by simpa using h))
  rcases (E.map φ).eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq_field
    h4 h6 hC' with h | h
  · -- `VariableChange.mapHom` is a monoid hom, so it carries `1` to `1`.
    have hone : (1 : VariableChange A).map φ = 1 := map_one (VariableChange.mapHom φ)
    exact .inl (VariableChange.map_injective hinj (by simpa only [hone] using h))
  · refine .inr (VariableChange.map_injective hinj ?_)
    rwa [negVariableChange_map] at h

/-- If $`j(E) \notin \{0, 1728\}` then the only admissible changes of variables fixing {lean}`E` are
$`1` and {lean}`negVariableChange E`; that is, $`\operatorname{Aut}(E) = \{\pm 1\}`. -/
theorem eq_one_or_eq_negVariableChange_of_smul_eq [E.IsElliptic] (hj₀ : E.j ≠ 0)
    (hj₁₇₂₈ : E.j ≠ 1728) {C : VariableChange A} (hC : C • E = E) :
    C = 1 ∨ C = E.negVariableChange :=
  E.eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq
    (E.j_eq_zero_iff.not.mp hj₀) (E.j_eq_1728_iff.not.mp hj₁₇₂₈) hC

omit [IsDomain A] in
variable {B : Type*} [CommRing B] [IsDomain B] in
/-- *$`\operatorname{Aut}` of {lean}`E.map f` is $`\{\pm 1\}` when $`j(E) \notin \{0, 1728\}`*: the
dichotomy survives any injective change of base ring. The hypotheses stay on {lean}`E` over the
source ring, since {name}`j` of the image is the image of {name}`j` ({name}`map_j`), so an injective
{lean}`f` carries both away from $`0` and from $`1728`. Only the target has to be a domain; the
source needs no more than a commutative ring. Applies to a base change through
{lean}`∀ [Algebra A B], E.baseChange B = E.map (algebraMap A B)`. -/
theorem eq_one_or_eq_negVariableChange_map [E.IsElliptic] {f : A →+* B}
    (hf : Function.Injective f) (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728)
    {D : VariableChange B} (hD : D • E.map f = E.map f) :
    D = 1 ∨ D = (E.map f).negVariableChange := by
  have hj : (E.map f).j = f E.j := E.map_j f
  refine (E.map f).eq_one_or_eq_negVariableChange_of_smul_eq ?_ ?_ hD
  · rw [hj]; exact fun h ↦ hj₀ (hf (by rw [h, map_zero]))
  · rw [hj]; exact fun h ↦ hj₁₇₂₈ (hf (by rw [h, map_ofNat]))

/-! ### The automorphism group -/

section AutGroup

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

open MulAction in
/-- The automorphism group of a Weierstrass curve {lean}`W`: the admissible changes of variables
fixing {lean}`W`, i.e. the stabiliser of {lean}`W` under the action of {lean}`VariableChange R`.
This is an {kw}`abbrev` rather than a {lit}`def` so that Mathlib's {name}`MulAction.stabilizer` API
applies to it unchanged — in particular the {tactic}`simp` lemma
{name}`MulAction.mem_stabilizer_iff`, which is the membership normal form
{lean}`∀ C : VariableChange R, C ∈ W.autGroup ↔ C • W = W`. -/
abbrev autGroup : Subgroup (VariableChange R) := stabilizer (VariableChange R) W

end AutGroup

/-! ### Finiteness of the automorphism group -/

open Polynomial in
/-- The values of $`r` in a change of variables fixing a curve with invariants {name}`b₂`,
{name}`b₄`, {name}`b₆`, {name}`b₈` lie in a finite set: they solve both the {name}`b₈`-equation, a
quartic with leading coefficient $`3`, and the {name}`b₆`-equation, a cubic with leading coefficient
$`4`, and $`3` and $`4` cannot both vanish. -/
private theorem finite_setOf_r (b₂ b₄ b₆ c d : A) :
    {r : A | 3 * r ^ 4 + b₂ * r ^ 3 + 3 * b₄ * r ^ 2 + 3 * b₆ * r + c = 0 ∧
      4 * r ^ 3 + b₂ * r ^ 2 + 2 * b₄ * r + d = 0}.Finite := by
  by_cases h3 : (3 : A) = 0
  · have h4 : (4 : A) ≠ 0 := fun h4 ↦ one_ne_zero (α := A) (by linear_combination h4 - h3)
    have hp : (C 4 * X ^ 3 + C b₂ * X ^ 2 + C (2 * b₄) * X ^ 1 + C d : A[X]) ≠ 0 := fun h ↦
      h4 (by simpa [coeff_C_mul_X_pow, coeff_C, -map_mul] using
        congrArg (fun p : A[X] ↦ p.coeff 3) h)
    exact (finite_setOfPred_isRoot hp).subset fun r hr ↦ by simpa using hr.2
  · have hp : (C 3 * X ^ 4 + C b₂ * X ^ 3 + C (3 * b₄) * X ^ 2 + C (3 * b₆) * X ^ 1 + C c :
        A[X]) ≠ 0 := fun h ↦
      h3 (by simpa [coeff_C_mul_X_pow, coeff_C, -map_mul] using
        congrArg (fun p : A[X] ↦ p.coeff 4) h)
    exact (finite_setOfPred_isRoot hp).subset fun r hr ↦ by simpa using hr.1

/-- *The automorphism group of an elliptic curve is finite*, over any integral domain and in
every characteristic. -/
instance finite_autGroup [E.IsElliptic] : Finite E.autGroup := by
  set V : Set A := {v | v ^ 12 = 1}
  set R : Set A := ⋃ v ∈ V, {r | 3 * r ^ 4 + E.b₂ * r ^ 3 + 3 * E.b₄ * r ^ 2 + 3 * E.b₆ * r +
    (E.b₈ - v ^ 4 * E.b₈) = 0 ∧ 4 * r ^ 3 + E.b₂ * r ^ 2 + 2 * E.b₄ * r + (E.b₆ - v ^ 6 * E.b₆) = 0}
  set S : Set A := ⋃ v ∈ V, ⋃ r ∈ R, {s | s ^ 2 + E.a₁ * s + (v ^ 10 * E.a₂ - E.a₂ - 3 * r) = 0}
  set T : Set A := ⋃ v ∈ V, ⋃ r ∈ R, {t | t ^ 2 + (E.a₃ + r * E.a₁) * t +
    (v ^ 6 * E.a₆ - E.a₆ - r * E.a₄ - r ^ 2 * E.a₂ - r ^ 3) = 0}
  -- a monic quadratic has finitely many roots
  have quad (a b : A) : {x : A | x ^ 2 + a * x + b = 0}.Finite := by
    have hp : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b :
        Polynomial A) ≠ 0 := fun h ↦ by simpa using congrArg (fun p : Polynomial A ↦ p.coeff 2) h
    exact (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx ↦ by simpa using hx
  have hV : V.Finite := (Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 12) (1 : A))).subset
      fun v (hv : v ^ 12 = 1) ↦ by simpa [sub_eq_zero] using hv
  have hR : R.Finite := hV.biUnion fun v _ ↦ finite_setOf_r _ _ _ _ _
  have hS : S.Finite := hV.biUnion fun v _ ↦ hR.biUnion fun r _ ↦ quad _ _
  have hT : T.Finite := hV.biUnion fun v _ ↦ hR.biUnion fun r _ ↦ quad _ _
  let f : E.autGroup → A × A × A × A := fun C ↦ ((C.val.u⁻¹ : Aˣ), C.val.r, C.val.s, C.val.t)
  have hf : Function.Injective f := fun C D h ↦ by
    simp only [f, Prod.mk.injEq] at h
    exact Subtype.ext (VariableChange.ext (inv_injective (Units.ext h.1)) h.2.1 h.2.2.1 h.2.2.2)
  suffices hrange : Set.range f ⊆ V ×ˢ R ×ˢ S ×ˢ T by
    have := ((hV.prod (hR.prod (hS.prod hT))).subset hrange).to_subtype
    exact Finite.of_injective_finite_range hf
  -- read the coordinates of `C • E = E` off the transformation laws
  rintro _ ⟨⟨C, hC⟩, rfl⟩
  rw [MulAction.mem_stabilizer_iff] at hC
  set v : A := ((C.u⁻¹ : Aˣ) : A)
  have hΔ := congrArg WeierstrassCurve.Δ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  have hb₆ := congrArg WeierstrassCurve.b₆ hC
  have hb₈ := congrArg WeierstrassCurve.b₈ hC
  simp only [variableChange_Δ, variableChange_a₂, variableChange_a₆, variableChange_b₆,
    variableChange_b₈] at hΔ h₂ h₆ hb₆ hb₈
  have hv : v ^ 12 = 1 :=
    (mul_left_eq_self₀.mp hΔ).resolve_right E.isUnit_Δ.ne_zero
  have hr : C.r ∈ R := Set.mem_biUnion hv
    ⟨by linear_combination v ^ 4 * hb₈ - (E.b₈ + 3 * C.r * E.b₆ + 3 * C.r ^ 2 * E.b₄ +
        C.r ^ 3 * E.b₂ + 3 * C.r ^ 4) * hv,
      by linear_combination v ^ 6 * hb₆ - (E.b₆ + 2 * C.r * E.b₄ + C.r ^ 2 * E.b₂ +
        4 * C.r ^ 3) * hv⟩
  have hs : C.s ^ 2 + E.a₁ * C.s + (v ^ 10 * E.a₂ - E.a₂ - 3 * C.r) = 0 := by
    linear_combination (-v ^ 10) * h₂ + (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2) * hv
  have ht : C.t ^ 2 + (E.a₃ + C.r * E.a₁) * C.t +
      (v ^ 6 * E.a₆ - E.a₆ - C.r * E.a₄ - C.r ^ 2 * E.a₂ - C.r ^ 3) = 0 := by
    linear_combination (-v ^ 6) * h₆ + (E.a₆ + C.r * E.a₄ + C.r ^ 2 * E.a₂ + C.r ^ 3 - C.t * E.a₃ -
      C.t ^ 2 - C.r * C.t * E.a₁) * hv
  exact ⟨hv, hr, Set.mem_biUnion hv (Set.mem_biUnion hr hs),
    Set.mem_biUnion hv (Set.mem_biUnion hr ht)⟩

/-- *$`\operatorname{Aut}(E) \cong \mathbb{Z}/2` for $`j(E) \notin \{0, 1728\}`.* The automorphism
group of {lean}`E` is $`\{\pm 1\}`, so it is isomorphic to {lean}`Multiplicative (ZMod 2)`: it has
exactly two elements — $`1` and {lean}`negVariableChange E`
({name}`eq_one_or_eq_negVariableChange_of_smul_eq`), distinct by {name}`negVariableChange_ne_one`.
The isomorphism sends {lean}`negVariableChange E` to {lean}`Multiplicative.ofAdd 1`
({forward}`autGroupMulEquiv_apply_negVariableChange`), its inverse sending
{lean}`Multiplicative.ofAdd 1` back ({forward}`autGroupMulEquiv_symm_apply_ofAdd_one`). -/
noncomputable def autGroupMulEquiv [E.IsElliptic] (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728) :
    E.autGroup ≃* Multiplicative (ZMod 2) :=
  let g : E.autGroup := ⟨E.negVariableChange, E.negVariableChange_smul_self⟩
  have hg : g ≠ 1 := fun h ↦ E.negVariableChange_ne_one (congrArg Subtype.val h)
  have key : ∀ C : E.autGroup, C = 1 ∨ C = g := fun C ↦
    (E.eq_one_or_eq_negVariableChange_of_smul_eq hj₀ hj₁₇₂₈ C.property).imp Subtype.ext Subtype.ext
  (zmodMulEquivOfGenerator (g := g) (fun x ↦ by rcases key x with h | h <;> subst h <;> simp)
    ((Nat.card_eq_two_iff' 1).mpr ⟨g, hg, fun y hy ↦ (key y).resolve_left hy⟩)).symm

variable [E.IsElliptic] (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728)

/-- The inverse of {name}`autGroupMulEquiv` sends {lean}`Multiplicative.ofAdd 1` to the negation
automorphism: it is {name}`zmodMulEquivOfGenerator` for that generator. -/
@[simp] lemma autGroupMulEquiv_symm_apply_ofAdd_one :
    (E.autGroupMulEquiv hj₀ hj₁₇₂₈).symm (Multiplicative.ofAdd 1)
      = ⟨E.negVariableChange, E.negVariableChange_smul_self⟩ := by
  simp only [autGroupMulEquiv, MulEquiv.symm_symm, zmodMulEquivOfGenerator_apply_ofAdd_one]

/-- {name}`autGroupMulEquiv` sends the negation automorphism to {lean}`Multiplicative.ofAdd 1`. -/
@[simp] lemma autGroupMulEquiv_apply_negVariableChange :
    E.autGroupMulEquiv hj₀ hj₁₇₂₈ ⟨E.negVariableChange, E.negVariableChange_smul_self⟩
      = Multiplicative.ofAdd 1 := by
  rw [← autGroupMulEquiv_symm_apply_ofAdd_one E hj₀ hj₁₇₂₈, MulEquiv.apply_symm_apply]

end Domain

end WeierstrassCurve

end
