/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.FreeAbelianCharacter
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.Residue
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating a function on a divisor

For a function $`f` and a divisor $`D` whose support avoids the zeros and poles of $`f`, the
classical quantity

$`f(D) = \prod_{P \in \operatorname{supp} D} N_{F_P/k}(f(P))^{\operatorname{coeff}(D, P)}`

is what Weil reciprocity $`f(\operatorname{div}(g)) = g(\operatorname{div}(f))` compares. This file
defines it. The local factors $`N_{F_P/k}(f(P))` are {name}`TauCeti.Place.normResidueOrOne`, built
in {module}`TauCeti.FieldTheory.FunctionField.Place.Residue`.

The construction is total on $`F^x` — every nonzero function, at every divisor — and classical where
both the admissibility and the finiteness conditions below hold: at a place whose residue field is
module-finite over $`k`. {name}`TauCeti.Place.finiteDimensional_residueField` supplies that at every
place of an algebraic function field; absent it, {name}`Algebra.norm` is the junk value $`1` and the
factor drops out silently, which is the convention {name}`TauCeti.Place.degree` already follows
(junk $`0` under the same hypothesis). No result below is stated only in the classical regime — the
divisor and function laws are formal and hold for every $`F`.

## Main definitions

* {forward}`TauCeti.Divisor.eval`: $`f(D)`, as a unit of $`k`.
* {forward}`TauCeti.Divisor.IsUnitAtSupport`: the admissibility condition — $`f` is a unit at every
  place of $`D`. This is exactly disjointness of $`D` from the divisor of $`f`
  ({forward (full := TauCeti.Divisor.isUnitAtSupport_iff_disjoint)}`isUnitAtSupport_iff_disjoint`).

## Main results

* {forward}`TauCeti.Divisor.eval_add`, {forward (full := TauCeti.Divisor.eval_neg)}`eval_neg`,
  {forward (full := TauCeti.Divisor.eval_sub)}`eval_sub`,
  {forward (full := TauCeti.Divisor.eval_zero)}`eval_zero`: $`f(-)` is a homomorphism from the
  additive group of divisors to $`k^x`, unconditionally.
* {forward}`TauCeti.Divisor.eval_eq_prod_normResidue`: on an admissible divisor, the textbook
  product formula.
* {forward}`TauCeti.Divisor.eval_eq_finprod`: $`f(D)` as a product over all places.
* {forward}`TauCeti.Divisor.eval_one`, {forward (full := TauCeti.Divisor.eval_inv)}`eval_inv`,
  {forward (full := TauCeti.Divisor.eval_mul)}`eval_mul` and
  {forward (full := TauCeti.Divisor.eval_div)}`eval_div`: the group laws in the _function_ variable.
  The bundled homomorphism supplies the divisor variable; these supply the other one, and the two
  together are the bilinearity Weil reciprocity is stated against. Note the asymmetry:
  {forward (full := TauCeti.Divisor.eval_one)}`eval_one` and
  {forward (full := TauCeti.Divisor.eval_inv)}`eval_inv` need no hypothesis, while
  {forward (full := TauCeti.Divisor.eval_mul)}`eval_mul` and
  {forward (full := TauCeti.Divisor.eval_div)}`eval_div` need admissibility for both arguments.
* Admissibility is a subgroup condition in _each_ variable, which is what makes those laws usable
  together: {forward (full := TauCeti.Divisor.isUnitAtSupport_one)}`isUnitAtSupport_one`,
  {forward (full := TauCeti.Divisor.IsUnitAtSupport.mul)}`IsUnitAtSupport.mul`,
  {forward (full := TauCeti.Divisor.isUnitAtSupport_inv_iff)}`isUnitAtSupport_inv_iff` and
  {forward (full := TauCeti.Divisor.IsUnitAtSupport.div)}`IsUnitAtSupport.div` in the function, and
  {forward (full := TauCeti.Divisor.isUnitAtSupport_zero)}`isUnitAtSupport_zero`,
  {forward (full := TauCeti.Divisor.IsUnitAtSupport.add)}`IsUnitAtSupport.add`,
  {forward (full := TauCeti.Divisor.isUnitAtSupport_neg_iff)}`isUnitAtSupport_neg_iff` and
  {forward (full := TauCeti.Divisor.IsUnitAtSupport.sub)}`IsUnitAtSupport.sub` in the divisor. The
  divisor side is what moving a divisor within its class to obtain disjoint support needs.

## Implementation notes

Three choices are load-bearing, and each rules out an alternative that does not work.

*Functions are taken in $`F^x`, not $`F`.* The admissibility condition is
$`\operatorname{ord}_P(f) = 0`, and $`\operatorname{ord}_P(0) = 0` by the junk-value convention on
$`\operatorname{ord}`; so over $`F` the condition would declare $`f = 0` admissible at every place.
Taking $`f : F^x` excludes that, and it matches {name}`TauCeti.Divisor.principal`, which is already
stated for $`F^x`.

*Values are taken in $`k^x`, not $`k`, and the neutral value is $`1`, not $`0`.* The coefficient of
a place is an integer, so the local factor is raised to a possibly negative power, and the divisor
law has to survive that. With $`0` as the neutral value in $`k` it does not: at a place where $`f`
is not a unit,
$`\operatorname{eval}(\operatorname{single}(P, 1)) \cdot \operatorname{eval}(\operatorname{single}(P, -1))`
would be $`0` while $`\operatorname{eval}(0) = 1`. In $`k^x` every
{forward (full := TauCeti.Divisor.IsUnitAtSupport.zpow)}`zpow` identity holds unconditionally and
the law is automatic.

*The definition is total, with admissibility carried by the theorems.* Admissibility depends on the
divisor, so a definition that demanded it could not be a homomorphism on the divisor group: it would
be one on the subgroup of divisors admissible for that particular $`f` — a domain that shrinks with
each $`f`, which {forward (full := TauCeti.Divisor.IsUnitAtSupport.zero)}`IsUnitAtSupport.zero`,
{forward (full := TauCeti.Divisor.IsUnitAtSupport.add)}`IsUnitAtSupport.add`,
{forward (full := TauCeti.Divisor.isUnitAtSupport_neg_iff)}`isUnitAtSupport_neg_iff` and
{forward (full := TauCeti.Divisor.IsUnitAtSupport.sub)}`IsUnitAtSupport.sub` below describe. Instead
{name (full := TauCeti.Place.normResidueOrOne)}`Place.normResidueOrOne` is total,
{forward (full := TauCeti.Divisor.eval)}`eval` is a homomorphism on the whole group, and
{forward (full := TauCeti.Divisor.eval_eq_prod_normResidue)}`eval_eq_prod_normResidue` recovers the
textbook formula wherever admissibility holds.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.8 — evaluation of a
  function on a divisor of disjoint support is the prerequisite of the divisor construction of the
  Weil pairing given there (III.8.1).
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

-- Multiplicativity comes from `TauCeti.freeAbelianCharEquiv`: a divisor is a finitely supported
-- integer combination of places, so a homomorphism out of it into a commutative group is exactly
-- a choice of value at each place.
/-- *Evaluation of a function on divisors*, as a homomorphism from the divisor group written
multiplicatively. Being a homomorphism outright is what makes {forward}`eval_zero`,
{forward}`eval_add`, {forward}`eval_neg` and {forward}`eval_sub` hypothesis-free. The
classical-regime caveat on {forward}`TauCeti.Divisor.eval` applies here unchanged. -/
private noncomputable def evalHom (f : Fˣ) : Multiplicative (Divisor k F) →* kˣ :=
  (freeAbelianCharEquiv (σ := Place k F) (M := kˣ)).symm fun P ↦ P.normResidueOrOne f

/-- *The value $`f(D)` of a function on a divisor.*

Two conditions separate this from the classical quantity, and both have to hold. {lean}`f` must be a
unit at every place of {lean}`D` ({forward}`TauCeti.Divisor.IsUnitAtSupport`): the local factor is
total, so at a zero or pole of {lean}`f` it is $`1` rather than a norm, and that factor silently
disappears. And every residue field involved must be module-finite over {lean}`k`, or
{name}`Algebra.norm` degenerates to $`1` for the same reason
({name}`Algebra.norm_eq_one_of_not_module_finite`).
{name}`TauCeti.Place.finiteDimensional_residueField` supplies the second at every place of an
algebraic function field, so in the intended setting only admissibility is a real hypothesis — but
it is one. See {name}`TauCeti.Place.normResidue` for the full statement of the finiteness
convention, which is the one {name}`TauCeti.Place.degree` already follows. -/
noncomputable def eval (D : Divisor k F) (f : Fˣ) : kˣ :=
  evalHom f (Multiplicative.ofAdd D)

-- Deliberately **not** `@[simp]`, for the reason recorded on
-- `WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight`: tagging a defining equation makes
-- `eval` disappear on sight, which puts `eval_zero`, `eval_neg` and `eval_single` out of
-- simp-normal form and makes them redundant. The `#lint` environment linter reports exactly
-- those three if this carries `@[simp]`.
/-- $`f(D)` is the product over the support of the local factors, each raised to its coefficient. -/
theorem eval_eq_finsuppProd (D : Divisor k F) (f : Fˣ) :
    eval D f = D.prod fun P n ↦ P.normResidueOrOne f ^ n := by
  simp only [eval, evalHom, freeAbelianCharEquiv_symm_apply_ofAdd]

/-- Only the places of {lean}`D` contribute a factor different from $`1` to $`f(D)`. -/
theorem mulSupport_normResidueOrOne_zpow_coeff_subset (D : Divisor k F) (f : Fˣ) :
    Function.mulSupport (fun P : Place k F ↦ P.normResidueOrOne f ^ D.coeff P) ⊆ D.support :=
  fun P hP ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hP (by simp [WeilDivisor.coeff_eq_apply, h])

/-- $`f(D)` is the product over all places of the local factors, each raised to its coefficient;
only the places of {lean}`D` contribute ({name}`mulSupport_normResidueOrOne_zpow_coeff_subset`). -/
theorem eval_eq_finprod (D : Divisor k F) (f : Fˣ) :
    eval D f = ∏ᶠ P : Place k F, P.normResidueOrOne f ^ D.coeff P := by
  rw [eval_eq_finsuppProd,
    finprod_eq_prod_of_mulSupport_subset _ (mulSupport_normResidueOrOne_zpow_coeff_subset D f)]
  rfl

/-- $`f(0) = 1`: the empty product. -/
@[simp]
theorem eval_zero (f : Fˣ) : eval (0 : Divisor k F) f = 1 :=
  map_one (evalHom f)

/-- $`f(D + E) = f(D) \cdot f(E)`: adding divisors multiplies values. -/
@[simp]
theorem eval_add (D E : Divisor k F) (f : Fˣ) : eval (D + E) f = eval D f * eval E f :=
  map_mul (evalHom f) _ _

/-- $`f(-D) = f(D)^{-1}`: negating a divisor inverts the value. -/
@[simp]
theorem eval_neg (D : Divisor k F) (f : Fˣ) : eval (-D) f = (eval D f)⁻¹ :=
  map_inv (evalHom f) _

/-- $`f(D - E) = f(D) / f(E)`. -/
@[simp]
theorem eval_sub (D E : Divisor k F) (f : Fˣ) : eval (D - E) f = eval D f / eval E f :=
  map_div (evalHom f) _ _

/-- Raising the function to a power raises the value to that power: $`f^n (D) = f(D)^n`. Like
{forward}`eval_inv`, and unlike {forward}`eval_mul`, this needs no admissibility hypothesis. -/
@[simp]
theorem eval_zpow (D : Divisor k F) (f : Fˣ) (n : ℤ) : eval D (f ^ n) = eval D f ^ n := by
  rw [eval_eq_finsuppProd, eval_eq_finsuppProd, Finsupp.prod, Finsupp.prod,
    ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun P _ ↦ by
    rw [Place.normResidueOrOne_zpow, ← zpow_mul, ← zpow_mul, mul_comm]

/-- Scaling a divisor raises the value to that power: $`f(n \cdot D) = f(D)^n`. This is what the
$`N(P) - N(O)` divisors of the Weil pairing are evaluated through. -/
@[simp]
theorem eval_zsmul (n : ℤ) (D : Divisor k F) (f : Fˣ) : eval (n • D) f = eval D f ^ n := by
  rw [eval, eval, ofAdd_zsmul, map_zpow]

/-- On a single place with multiplicity, $`f(n\cdot P)` is the local factor raised to {lean}`n`. -/
@[simp]
theorem eval_single (P : Place k F) (n : ℤ) (f : Fˣ) :
    eval (Finsupp.single P n : Divisor k F) f = P.normResidueOrOne f ^ n := by
  simp [eval_eq_finsuppProd]

/-- On the point divisor of a place, $`f(P)` is the local factor at {lean}`P`. -/
@[simp]
theorem eval_ofPoint (P : Place k F) (f : Fˣ) :
    eval (WeilDivisor.ofPoint P : Divisor k F) f = P.normResidueOrOne f := by
  rw [← one_zsmul (WeilDivisor.ofPoint P), ← WeilDivisor.single_eq_zsmul_ofPoint, eval_single,
    zpow_one]

/-- *{lean}`f` is a unit at every place of {lean}`D`* — the condition under which no local factor is
replaced by $`1`, and the one Weil reciprocity is stated against. It is what makes $`f(D)` a product
of genuine norms; those norms are the classical ones under the separate finiteness condition
recorded on {name}`TauCeti.Divisor.eval`. -/
def IsUnitAtSupport (D : Divisor k F) (f : Fˣ) : Prop :=
  ∀ P ∈ D.support, P.ord (f : F) = 0

/-- {lean}`IsUnitAtSupport D f` is exactly the pointwise condition $`\operatorname{ord}_P(f) = 0` at
every place of {lean}`D`, in both directions. -/
@[simp]
theorem isUnitAtSupport_iff {D : Divisor k F} {f : Fˣ} :
    IsUnitAtSupport D f ↔ ∀ P ∈ D.support, P.ord (f : F) = 0 := Iff.rfl

/-- On an admissible divisor, $`f(D)` is the product $`\prod N(f(P))^{n_P}` of local norms. This is
the textbook formula when the residue fields are module-finite over {lean}`k`, which
{name}`TauCeti.Place.finiteDimensional_residueField` gives for an algebraic function field; without
that the factors are {name}`Algebra.norm`'s junk value and the identity still holds, but of the
formal product rather than of the classical one. -/
-- The product is indexed by `D.support` as a subtype because `normResidue` takes the place's
-- membership in the support as an argument.
theorem eval_eq_prod_normResidue {D : Divisor k F} {f : Fˣ} (h : IsUnitAtSupport D f) :
    eval D f
      = ∏ P : D.support, P.val.normResidue f (isUnitAtSupport_iff.1 h P.val P.property)
          ^ WeilDivisor.coeff D P.val := by
  -- the right-hand side depends on the membership proof, so it cannot be matched against a
  -- `Finset` product directly; convert the left-hand side to the subtype product instead.
  calc eval D f = D.prod fun P n ↦ P.normResidueOrOne f ^ n := eval_eq_finsuppProd D f
    _ = ∏ P ∈ D.support, P.normResidueOrOne f ^ WeilDivisor.coeff D P := by
        simp only [Finsupp.prod, WeilDivisor.coeff]
    _ = ∏ P : D.support, P.val.normResidueOrOne f ^ WeilDivisor.coeff D P.val :=
        (Finset.prod_coe_sort _ _).symm
    _ = ∏ P : D.support, P.val.normResidue f (isUnitAtSupport_iff.1 h P.val P.property)
          ^ WeilDivisor.coeff D P.val :=
        Finset.prod_congr rfl fun P _ ↦ by
          rw [Place.normResidueOrOne_of_ord_eq_zero (isUnitAtSupport_iff.1 h P.val P.property)]

/-- Every function is admissible for the zero divisor, which has empty support. -/
theorem isUnitAtSupport_zero (f : Fˣ) : IsUnitAtSupport (0 : Divisor k F) f := by
  simp

/-- Admissibility is closed under sums of divisors:
$`\operatorname{supp}(D + E) \subseteq \operatorname{supp} D \cup \operatorname{supp} E`. -/
theorem IsUnitAtSupport.add {D E : Divisor k F} {f : Fˣ} (hD : IsUnitAtSupport D f)
    (hE : IsUnitAtSupport E f) : IsUnitAtSupport (D + E) f := fun P hP ↦ by
  -- `classical` only supplies the `DecidableEq (Place k F)` that `Finsupp.support_add`'s union
  -- mentions; the statement above is unaffected by it.
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add hP) with h | h
  · exact hD P h
  · exact hE P h

/-- Admissibility is _invariant_ under negating the divisor, not merely closed under it:
{lean}`(-D).support = D.support`. -/
theorem isUnitAtSupport_neg_iff {D : Divisor k F} {f : Fˣ} :
    IsUnitAtSupport (-D) f ↔ IsUnitAtSupport D f := by
  simp only [isUnitAtSupport_iff, Finsupp.support_neg]

/-- Admissibility is closed under differences of divisors. -/
theorem IsUnitAtSupport.sub {D E : Divisor k F} {f : Fˣ} (hD : IsUnitAtSupport D f)
    (hE : IsUnitAtSupport E f) : IsUnitAtSupport (D - E) f := by
  rw [sub_eq_add_neg]
  exact hD.add (isUnitAtSupport_neg_iff.2 hE)

-- None of the four "invariance" closure lemmas — this one, `isUnitAtSupport_inv_iff`,
-- `isUnitAtSupport_zero` and `isUnitAtSupport_neg_iff` — is `@[simp]`, and that is checked rather
-- than assumed: with `isUnitAtSupport_iff` tagged, `simp` proves them outright, and the
-- environment linter reports them as redundant simp lemmas if they carry the attribute. They are
-- kept as named lemmas because they are the closure facts a term-mode proof reaches for.
/-- $`1` is admissible for every divisor. -/
theorem isUnitAtSupport_one (D : Divisor k F) : IsUnitAtSupport D (1 : Fˣ) :=
  fun _ _ ↦ by simp

/-- Admissibility is closed under products of functions. -/
theorem IsUnitAtSupport.mul {D : Divisor k F} {f g : Fˣ} (hf : IsUnitAtSupport D f)
    (hg : IsUnitAtSupport D g) : IsUnitAtSupport D (f * g) :=
  fun P hP ↦ Place.ord_mul_eq_zero (hf P hP) (hg P hP)

/-- Admissibility is closed under scaling the divisor: $`n \cdot D` has no places {lean}`D` does
not. -/
theorem IsUnitAtSupport.zsmul {D : Divisor k F} {f : Fˣ} (hf : IsUnitAtSupport D f) (n : ℤ) :
    IsUnitAtSupport (n • D) f := fun P hP ↦ hf P (Finsupp.support_smul hP)

-- Not `@[simp]`, for the reason recorded above `isUnitAtSupport_one`.
/-- Admissibility is _invariant_ under inversion, not merely closed under it:
$`\operatorname{ord}_P f^{-1}` vanishes exactly when $`\operatorname{ord}_P f` does. -/
theorem isUnitAtSupport_inv_iff {D : Divisor k F} {f : Fˣ} :
    IsUnitAtSupport D f⁻¹ ↔ IsUnitAtSupport D f := by
  simp only [isUnitAtSupport_iff, Units.val_inv_eq_inv_val, Place.ord_inv, neg_eq_zero]

/-- Admissibility is closed under integer powers of the function. -/
theorem IsUnitAtSupport.zpow {D : Divisor k F} {f : Fˣ} (hf : IsUnitAtSupport D f) (n : ℤ) :
    IsUnitAtSupport D (f ^ n) := fun P hP ↦ Place.ord_zpow_eq_zero (hf P hP) n

/-- Admissibility is closed under quotients of functions. -/
theorem IsUnitAtSupport.div {D : Divisor k F} {f g : Fˣ} (hf : IsUnitAtSupport D f)
    (hg : IsUnitAtSupport D g) : IsUnitAtSupport D (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul (isUnitAtSupport_inv_iff.2 hg)

-- Neither `eval_mul` nor `eval_div` is `@[simp]`, unlike the eight local laws in
-- `Place/Residue.lean` that have the same shape. The difference is the hypothesis: those assume
-- `P.ord f = 0`, already a simp normal form, while `IsUnitAtSupport D f` is itself rewritten by
-- the `@[simp]` `isUnitAtSupport_iff`. Tagging these two therefore makes lemmas that can never
-- fire, and `#lint` says so outright — "Left-hand side does not simplify, when using the simp
-- lemma on itself … The simp lemma may be invalid because hypothesis hf simplifies".
/-- *$`f(D)` is multiplicative in the function*, on a divisor admissible for both factors:
$`(f g)(D) = f(D) \cdot g(D)`. This is the half of the divisor/function bilinearity that the bundled
homomorphism behind {name}`eval` does not give for free: it is a homomorphism in {lean}`D`, and this
is the statement in {lean}`f`.

Both hypotheses are needed. At a place where {lean}`f` and {lean}`g` have opposite nonzero orders
their product is a unit while neither factor is, so the left side sees a genuine norm there and the
right side sees $`1` twice. -/
theorem eval_mul {D : Divisor k F} {f g : Fˣ} (hf : IsUnitAtSupport D f)
    (hg : IsUnitAtSupport D g) : eval D (f * g) = eval D f * eval D g := by
  simp only [eval_eq_finsuppProd, Finsupp.prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  rw [Place.normResidueOrOne_mul (hf P hP) (hg P hP), mul_zpow]

/-- $`f(D)` at the constant function $`1`, needing no hypothesis. -/
@[simp]
theorem eval_one (D : Divisor k F) : eval D (1 : Fˣ) = 1 := by
  simp [eval_eq_finsuppProd]

/-- *$`f(D)` inverts with no hypothesis*, unlike {name}`eval_mul`: admissibility is invariant under
inversion ({name}`isUnitAtSupport_inv_iff`), and off the admissible places both sides are $`1`. -/
@[simp]
theorem eval_inv (D : Divisor k F) (f : Fˣ) : eval D f⁻¹ = (eval D f)⁻¹ := by
  simp only [eval_eq_finsuppProd, Finsupp.prod, Place.normResidueOrOne_inv, inv_zpow,
    Finset.prod_inv_distrib]

/-- *$`f(D)` respects quotients of functions*, on a divisor admissible for both. Like
{name}`eval_mul` and unlike {name}`eval_inv`, this needs both hypotheses: $`f / g` can be admissible
where neither {lean}`f` nor {lean}`g` is. -/
theorem eval_div {D : Divisor k F} {f g : Fˣ} (hf : IsUnitAtSupport D f)
    (hg : IsUnitAtSupport D g) : eval D (f / g) = eval D f / eval D g := by
  rw [div_eq_mul_inv, eval_mul hf (isUnitAtSupport_inv_iff.2 hg), eval_inv, div_eq_mul_inv]

/-- *Admissibility is disjointness from the divisor of {lean}`f`.* This is the form the
Weil-reciprocity statement uses, where the two divisors are the principal divisors of the two
functions. -/
theorem isUnitAtSupport_iff_disjoint (hF : IsFunctionField k F) (D : Divisor k F) (f : Fˣ) :
    IsUnitAtSupport D f ↔ Disjoint D.support (principal hF f).support := by
  simp only [isUnitAtSupport_iff, Finset.disjoint_left, mem_support_principal_iff hF]
  exact ⟨fun h P hP => not_not_intro (h P hP), fun h P hP => not_not.1 (h hP)⟩

end Divisor

end TauCeti
