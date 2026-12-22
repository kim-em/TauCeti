/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant form on the weights of a Killing Lie algebra

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field $`K` of
characteristic zero and let $`H` be a splitting Cartan subalgebra. The Killing form restricts to a
non-degenerate form on $`H`, which Mathlib packages as the $`K`-linear equivalence
{name}`LieAlgebra.IsKilling.cartanEquivDual` from $`H` to its dual {name}`Module.Dual`
$`\operatorname{Dual}_K H`. Transporting the form along that equivalence puts a symmetric
non-degenerate bilinear form $`\langle\cdot,\cdot\rangle` on the space of weights
$`\operatorname{Dual}_K H`. This file builds that form as {forward}`TauCeti.invForm` and proves
the two facts that make it the right object: it is invariant under the reflections of the root
system ({forward}`TauCeti.rootInvariantForm`), and it is normalised against the coroots by

```
⟨λ, α^∨⟩ ⟨α, α⟩ = 2 ⟨λ, α⟩,
```

that is, $`\alpha^\vee` is the weight $`2\alpha / \langle\alpha, \alpha\rangle`
({forward}`TauCeti.invForm_coroot`).

That normalisation is what makes the form usable. The Cartan integers of
{name}`LieAlgebra.IsKilling.rootSystem` are the numbers $`\lambda(\alpha^\vee)`, whereas the Casimir
scalar and the Weyl character and dimension formulas are written with $`\langle\cdot,\cdot\rangle`;
the identity above is the dictionary between the two, and it is what makes an expression such as
$`\langle\lambda + \rho, \lambda + \rho\rangle - \langle\rho, \rho\rangle` agree with the coroot
pairings. So the form has to be fixed, with this normalisation proved, before any of that can be
stated.

## Main definitions

* {forward}`TauCeti.invForm`: the symmetric bilinear form $`\langle\cdot,\cdot\rangle` on
  $`\operatorname{Dual}_K H` induced by the Killing form through
  {name}`LieAlgebra.IsKilling.cartanEquivDual`.
* {forward}`TauCeti.rootInvariantForm`: {forward (full := TauCeti.invForm)}`invForm` packaged as an
  invariant form on the root system {name}`LieAlgebra.IsKilling.rootSystem` of $`H`, which makes
  Mathlib's {name}`RootPairing.InvariantForm` API available for it.
* {forward}`TauCeti.killingExtend`: a weight, extended to a linear form on $`L` by pairing with the
  vector that represents it under the Killing form.

## Main results

* {forward}`TauCeti.invForm_isSymm` and {forward}`TauCeti.invForm_nondegenerate`: the form is
  symmetric and non-degenerate.
* {forward}`TauCeti.invForm_apply_apply_eq_traceForm`: the form is the transport of the Killing
  form.
* {forward}`TauCeti.invForm_self_sub_invForm_self`:
  $`\langle a, a\rangle - \langle b, b\rangle = \langle a + b, a - b\rangle`.
* {forward}`TauCeti.invForm_cartanEquivDual_right` and
  {forward}`TauCeti.invForm_cartanEquivDual_left`: pairing a weight against one of the shape
  $`\operatorname{cartanEquivDual}(H, x)` evaluates the other weight at $`x`.
* {forward}`TauCeti.invForm_self_eq_zero_iff`: a weight has length zero exactly when it is the zero
  weight, so a root has non-zero length.
* {forward}`TauCeti.cartanEquivDual_coroot`: the coroot $`\alpha^\vee` is the weight
  $`2\alpha / \langle\alpha, \alpha\rangle`, read through
  {name (full := LieAlgebra.IsKilling.cartanEquivDual)}`cartanEquivDual`.
* {forward}`TauCeti.invForm_coroot` and {forward}`TauCeti.invForm_coroot_weight`: the normalisation
  $`\langle\lambda, \alpha^\vee\rangle \langle\alpha, \alpha\rangle = 2 \langle\lambda, \alpha\rangle`.
* {forward}`TauCeti.invForm_weylGroup_smul_left`: the Weyl invariance of the form, in the shape
  $`\langle w\lambda, \mu\rangle = \langle\lambda, w^{-1}\mu\rangle`.
* {forward}`TauCeti.weylGroupCorootRep_cartanEquivDual_symm` and
  {forward}`TauCeti.cartanEquivDual_coweightEquiv`: the Killing duality is Weyl-equivariant, the
  Weyl group acting on $`H` through the coroot representation
  ({name (full := RootPairing.Equiv.coweightEquiv)}`coweightEquiv`).
* {forward}`TauCeti.traceForm_coroot_self_mul_invForm_self_eq_four`:
  $`\langle\alpha^\vee, \alpha^\vee\rangle \langle\alpha, \alpha\rangle = 4`, so a long root has a
  short coroot.
* {forward}`TauCeti.killingExtend_apply_cartan` and {forward}`TauCeti.killingExtend_apply_eq_zero`:
  the extension of a weight is the weight itself on $`H` and vanishes on every root space of a
  nonzero weight, so it sees the zero-weight component of a vector and nothing else.
* {forward}`TauCeti.cartanEquivDual_apply_apply_eq_killingForm`: on $`H`,
  {name (full := LieAlgebra.IsKilling.cartanEquivDual)}`cartanEquivDual` is the Killing form of
  $`L`.

The compatibility with {name}`LieAlgebra.IsKilling.rootSystem_pairing_apply` — that a Cartan integer
is $`2 \langle\alpha, \beta\rangle / \langle\beta, \beta\rangle` — and the orthogonality criterion
and reflection invariance of the form are not restated here: {forward}`TauCeti.rootInvariantForm`
makes them {name}`RootPairing.InvariantForm.two_mul_apply_root_root`,
{name}`RootPairing.InvariantForm.apply_root_root_zero_iff` and
{name}`RootPairing.InvariantForm.apply_reflection_reflection`.

## Implementation notes

{forward (full := TauCeti.invForm)}`invForm` is bundled as a {name}`LinearMap.BilinForm`, so that
$`\operatorname{invForm}(a, b)` still reads as the value of the form at a pair of weights while the
bilinearity is available as data; the latter is what {name}`RootPairing.InvariantForm` asks for.

The definition is Mathlib's transport combinator {name}`LinearMap.BilinForm.congr` applied to
{name (full := LieAlgebra.IsKilling.cartanEquivDual)}`cartanEquivDual`, and
{forward}`TauCeti.invForm_apply_apply_eq_traceForm` is the resulting bridge back to the restricted
Killing form. The unfolding lemma {forward}`TauCeti.invForm_apply_apply` reads the form as a dual
pairing instead, because Mathlib's {name}`LieAlgebra.IsKilling.coroot` is defined that way: keeping
the two on the same side of the equivalence is what makes {forward}`TauCeti.cartanEquivDual_coroot`,
and with it the normalisation, a computation rather than a transport argument.

The simp-normal form keeps {forward (full := TauCeti.invForm)}`invForm` folded:
{forward}`TauCeti.invForm_apply_apply` is not a {tactic}`simp` lemma, and it is the eliminators
{forward}`TauCeti.invForm_cartanEquivDual_left` and {forward}`TauCeti.invForm_cartanEquivDual_right`
that carry {attr}`@[simp]`. That way {tactic}`simp` normalises towards the form rather than away
from it, and the {name}`RootPairing.InvariantForm` lemmas that {forward}`TauCeti.rootInvariantForm`
buys can still fire.

Only from {forward}`TauCeti.invForm_self_eq_zero_iff` on do the results need the root-theory
instances {name}`CharZero` $`K` and
{name (full := LieModule.IsTriangularizable)}`IsTriangularizable` ($`K`, $`H`, $`L`), so the general
theory of the form is stated first without them. The split is by typeclass, not by root-ness:
{forward}`TauCeti.invForm_coroot_weight` still takes an arbitrary weight.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §8.2-8.5.
-/

public section

namespace TauCeti

open LieAlgebra LieAlgebra.IsKilling LieModule Module

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-! ## The form -/

/-- The symmetric bilinear form $`\langle\cdot,\cdot\rangle` on the space of weights
{lean}`Module.Dual K H` induced by the Killing form of {lean}`L` through
{name}`LieAlgebra.IsKilling.cartanEquivDual`.

This is the form in which the Casimir scalar and the Weyl character and dimension formulas are
written; {forward}`TauCeti.invForm_coroot` is its normalisation against the coroots. -/
noncomputable def invForm : LinearMap.BilinForm K (Module.Dual K H) :=
  LinearMap.BilinForm.congr (cartanEquivDual H) (traceForm K H L)

/-- The form is the transport of the restricted Killing form along {name}`cartanEquivDual`. -/
theorem invForm_apply_apply_eq_traceForm (a b : Module.Dual K H) :
    invForm a b =
      traceForm K H L ((cartanEquivDual H).symm a) ((cartanEquivDual H).symm b) :=
  LinearMap.BilinForm.congr_apply _ _ a b

/-- The form read as a dual pairing: {name}`cartanEquivDual` is the Killing form, so the transport
of that form pairs {lean}`a` with the vector representing {lean}`b`. -/
theorem invForm_apply_apply (a b : Module.Dual K H) :
    invForm a b = a ((cartanEquivDual H).symm b) :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_cartan_nondegenerate K L H) a _

/-- Pairing a weight against one of the shape {lean}`cartanEquivDual H x` is evaluation at
{lean}`x`. This is the shape of the transport used most often, because it mentions no inverse
equivalence. -/
@[simp]
theorem invForm_cartanEquivDual_right (a : Module.Dual K H) (x : H) :
    invForm a (cartanEquivDual H x) = a x := by
  rw [invForm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The form is symmetric, inheriting the symmetry of the Killing form. -/
theorem invForm_isSymm : (invForm (H := H)).IsSymm := by
  constructor
  intro a b
  rw [invForm_apply_apply_eq_traceForm, invForm_apply_apply_eq_traceForm]
  exact ((traceForm_isSymm K H L).eq _ _).symm

/-- *A difference of squared lengths* factors as
$`\langle a, a\rangle - \langle b, b\rangle = \langle a + b, a - b\rangle`, by the symmetry of the
form. -/
theorem invForm_self_sub_invForm_self (a b : Module.Dual K H) :
    invForm a a - invForm b b = invForm (a + b) (a - b) := by
  simp only [map_add, map_sub, LinearMap.add_apply]
  rw [(invForm_isSymm (H := H)).eq b a]
  ring

/-- Pairing a weight of the shape {lean}`cartanEquivDual H x` on the left evaluates the other weight
at {lean}`x`; the left-hand companion of {name}`TauCeti.invForm_cartanEquivDual_right`. -/
@[simp]
theorem invForm_cartanEquivDual_left (x : H) (a : Module.Dual K H) :
    invForm (cartanEquivDual H x) a = a x := by
  rw [(invForm_isSymm (H := H)).eq, invForm_cartanEquivDual_right]

/-- The form is non-degenerate, inheriting the non-degeneracy of the Killing form on {lean}`H`. -/
theorem invForm_nondegenerate : (invForm (H := H)).Nondegenerate :=
  (traceForm_cartan_nondegenerate K L H).congr (cartanEquivDual H)

/-- *The coroot as a weight*: $`\alpha^\vee = 2\alpha / \langle\alpha, \alpha\rangle`, read through
{name}`cartanEquivDual`. This says that {name}`LieAlgebra.IsKilling.coroot` is the coroot _of the
invariant form_, and every compatibility below is a consequence of it.

No hypothesis on {lean}`α` is needed: at a zero weight both sides vanish. -/
theorem cartanEquivDual_coroot (α : Weight K H L) :
    cartanEquivDual H (coroot α) =
      (2 * (invForm (α : Module.Dual K H) α)⁻¹) • (α : Module.Dual K H) := by
  ext x
  simpa [invForm_apply_apply, Weight.toLinear_apply, mul_assoc, traceForm_apply_apply,
    Module.End.mul_eq_comp] using traceForm_coroot α x

/-! ## A weight, extended to the Lie algebra -/

/-- *A weight, extended to a linear form on {lean}`L`* by pairing with the vector that represents it
under the Killing form. It agrees with the weight on {lean}`H`
({forward}`TauCeti.killingExtend_apply_cartan`) and vanishes on every root space of a nonzero weight
({forward}`TauCeti.killingExtend_apply_eq_zero`), so it sees the zero-weight component of a vector
and nothing else. -/
noncomputable def killingExtend (lam : Module.Dual K H) : L →ₗ[K] K :=
  killingForm K L (((cartanEquivDual H).symm lam : H) : L)

/-- The defining formula of the extension: pairing with the vector that represents the weight. -/
theorem killingExtend_apply (lam : Module.Dual K H) (x : L) :
    killingExtend lam x = killingForm K L (((cartanEquivDual H).symm lam : H) : L) x := (rfl)

/-- On the Cartan subalgebra the extension is the weight itself. -/
@[simp]
theorem killingExtend_apply_cartan (lam : Module.Dual K H) (x : H) :
    killingExtend lam (x : L) = lam x := by
  have hres : killingForm K L (((cartanEquivDual H).symm lam : H) : L) (x : L) =
      traceForm K H L ((cartanEquivDual H).symm lam) x := by
    rw [← LieAlgebra.restrict_killingForm (R := K) (L := L) H,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
  rw [killingExtend_apply, hres]
  conv_rhs => rw [← (cartanEquivDual H).apply_symm_apply lam]
  rw [cartanEquivDual_apply_apply, traceForm_apply_apply, Module.End.mul_eq_comp]

/-- On {lean}`H`, the duality {name}`cartanEquivDual` is the Killing form of {lean}`L`:
{lean}`cartanEquivDual H x` is the linear form $`y \mapsto \kappa(x, y)` on {lean}`H`. -/
theorem cartanEquivDual_apply_apply_eq_killingForm (x y : H) :
    cartanEquivDual H x y = killingForm K L x y := by
  rw [← killingExtend_apply_cartan, killingExtend_apply, LinearEquiv.symm_apply_apply]

/-- The extension of a weight vanishes on the root space of a nonzero weight, the Cartan
subalgebra being the zero root space. -/
theorem killingExtend_apply_eq_zero [LieModule.IsTriangularizable K H L] (lam : Module.Dual K H)
    {χ : Weight K H L} (hχ : χ.IsNonZero) {x : L} (hx : x ∈ rootSpace H (χ : H → K)) :
    killingExtend lam x = 0 := by
  refine LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H
    (α := (0 : H → K)) ?_ hx (by simpa using hχ)
  rw [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule]
  exact ((cartanEquivDual H).symm lam).property

/-! ## Roots and coroots -/

variable [CharZero K] [LieModule.IsTriangularizable K H L]

/-- A weight has length zero for the form exactly when it is the zero weight; in particular a
root has non-zero length. -/
@[simp]
theorem invForm_self_eq_zero_iff {α : Weight K H L} :
    invForm (α : Module.Dual K H) α = 0 ↔ α.IsZero := by
  refine ⟨fun h ↦ ?_, fun hα ↦ ?_⟩
  · by_contra hα
    rw [invForm_apply_apply, Weight.toLinear_apply] at h
    exact root_apply_cartanEquivDual_symm_ne_zero hα h
  · rw [Weight.coe_toLinear_eq_zero_iff.mpr hα, map_zero]

/-- *The normalisation of the invariant form against the coroots*:
$`\langle\lambda, \alpha^\vee\rangle \langle\alpha, \alpha\rangle = 2 \langle\lambda, \alpha\rangle`,
that is, $`\alpha^\vee` is the weight $`2\alpha / \langle\alpha, \alpha\rangle`.

Like {name}`TauCeti.cartanEquivDual_coroot`, this needs no hypothesis on {lean}`α`: at a zero weight
both sides vanish. -/
theorem invForm_coroot_weight (lam : Module.Dual K H) (α : Weight K H L) :
    lam (coroot α) * invForm (α : Module.Dual K H) α = 2 * invForm lam α := by
  by_cases hα : α.IsZero
  · rw [coroot_eq_zero_iff.mpr hα, Weight.coe_toLinear_eq_zero_iff.mpr hα]
    simp
  · have hc := invForm_self_eq_zero_iff.not.mpr hα
    have h : invForm lam (cartanEquivDual H (coroot α)) = lam (coroot α) :=
      invForm_cartanEquivDual_right _ _
    rw [cartanEquivDual_coroot, map_smul, smul_eq_mul] at h
    rw [← h]
    field_simp

/-- *The normalisation of the invariant form against the coroots*, indexed by the roots of
{name}`LieAlgebra.IsKilling.rootSystem`:
$`\langle\lambda, \alpha^\vee\rangle \langle\alpha, \alpha\rangle = 2 \langle\lambda, \alpha\rangle`.
-/
theorem invForm_coroot (lam : Module.Dual K H) (i : H.root) :
    lam ((rootSystem H).coroot i) *
        invForm ((rootSystem H).root i) ((rootSystem H).root i) =
      2 * invForm lam ((rootSystem H).root i) :=
  invForm_coroot_weight lam i.val

/-! ## The invariant form of the root system -/

/-- {name}`TauCeti.invForm` as an invariant form on {lean}`LieAlgebra.IsKilling.rootSystem H`. -/
noncomputable def rootInvariantForm : (rootSystem H).InvariantForm where
  form := invForm
  symm := LinearMap.BilinForm.isSymm_iff.mp invForm_isSymm
  ne_zero i := by
    simpa only [rootSystem_root_apply] using
      invForm_self_eq_zero_iff.not.mpr (H.isNonZero_coe_root i)
  isOrthogonal_reflection i := by
    intro a b
    have ha := invForm_coroot_weight a i.val
    have hb := invForm_coroot_weight b i.val
    rw [RootPairing.reflection_apply, RootPairing.reflection_apply]
    simp only [LinearMap.flip_apply, rootSystem_toLinearMap_apply,
      rootSystem_coroot_apply, rootSystem_root_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rw [(invForm_isSymm (H := H)).eq (i.val : Module.Dual K H) b]
    linear_combination (b (coroot i.val) / 2) * ha + (a (coroot i.val) / 2) * hb

@[simp]
theorem rootInvariantForm_form : (rootInvariantForm (H := H)).form = invForm := (rfl)

/-- *The Weyl invariance of the form*, with the Weyl group element moved to the other side:
$`\langle w\lambda, \mu\rangle = \langle\lambda, w^{-1}\mu\rangle`. -/
theorem invForm_weylGroup_smul_left (w : (rootSystem H).weylGroup) (lam mu : Module.Dual K H) :
    invForm (w • lam) mu = invForm lam (w⁻¹ • mu) := by
  rw [← rootInvariantForm_form, ← (rootInvariantForm (H := H)).apply_weylGroup_smul (rootSystem H)
    w lam (w⁻¹ • mu), smul_inv_smul]

/-- *The Killing duality is Weyl-equivariant.* The opposite of a Weyl group element {lean}`w`,
acting on {lean}`H` through the coroot representation {name}`RootPairing.weylGroupCorootRep`, sends
the vector $`t_\lambda` representing a weight $`\lambda` under the Killing form to
$`t_{w^{-1}\lambda}`. -/
theorem weylGroupCorootRep_cartanEquivDual_symm (w : (rootSystem H).weylGroup)
    (lam : Module.Dual K H) :
    (rootSystem H).weylGroupCorootRep (Subgroup.equivOp _ w) ((cartanEquivDual H).symm lam) =
      (cartanEquivDual H).symm (w⁻¹ • lam) := by
  refine sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff K (V := H) _).mp fun nu ↦ ?_
  rw [map_sub, sub_eq_zero, ← invForm_apply_apply, ← invForm_weylGroup_smul_left,
    invForm_apply_apply, RootPairing.weylGroupCorootRep,
    Representation.ofDistribMulAction_apply_apply]
  -- the goal is `nu (w • t_λ) = (w • nu) t_λ`: Mathlib acts on weights through `weightEquiv` and
  -- on coweights, here `H`, through `coweightEquiv`, and the evaluation pairing of `rootSystem H`
  -- makes this their transposition law
  exact (RootPairing.Equiv.toLinearMap_weightEquiv (w : (rootSystem H).Aut) nu _).symm

/-- Under {name}`LieAlgebra.IsKilling.cartanEquivDual`, the coweight action of {lean}`w` on
{lean}`H` corresponds to the linear action of $`w^{-1}` on $`H^*`. -/
theorem cartanEquivDual_coweightEquiv (w : (rootSystem H).weylGroup) (h : H) :
    cartanEquivDual H ((w : (rootSystem H).Aut).coweightEquiv h) =
      w⁻¹ • cartanEquivDual H h := by
  have hrep := weylGroupCorootRep_cartanEquivDual_symm w (cartanEquivDual H h)
  rw [LinearEquiv.symm_apply_apply, RootPairing.weylGroupCorootRep_equivOp_apply] at hrep
  simpa only [LinearEquiv.apply_symm_apply] using congrArg (cartanEquivDual H) hrep

/-- *The length of a coroot*:
$`\langle\alpha^\vee, \alpha^\vee\rangle \langle\alpha, \alpha\rangle = 4`, so a long root has a
short coroot.

The length $`\langle\alpha^\vee, \alpha^\vee\rangle` of the coroot is spelled as the Killing form of
$`\alpha^\vee` with itself rather than as
{lean}`invForm (cartanEquivDual H (coroot α)) (cartanEquivDual H (coroot α))`: the eliminator
{name}`TauCeti.invForm_cartanEquivDual_right` is a {tactic}`simp` lemma, so the latter shape does
not survive a {tactic}`simp` call. -/
theorem traceForm_coroot_self_mul_invForm_self_eq_four {α : Weight K H L} (hα : α.IsNonZero) :
    traceForm K H L (coroot α) (coroot α) * invForm (α : Module.Dual K H) α = 4 := by
  have hi := invForm_self_eq_zero_iff.not.mpr hα
  have h : traceForm K H L (coroot α) (coroot α) =
      invForm (cartanEquivDual H (coroot α)) (cartanEquivDual H (coroot α)) := by
    rw [invForm_cartanEquivDual_right, cartanEquivDual_apply_apply, traceForm_apply_apply,
      Module.End.mul_eq_comp]
  rw [h, cartanEquivDual_coroot]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

end TauCeti
