/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The Heisenberg group of a symplectic space over a field

For a bilinear form $`\omega` on a vector space $`V` over a field $`k`, the *Heisenberg group*
$`H(V)` = {forward_lean (ns := LinearMap.BilinForm)}`Heisenberg ω` is the central extension of $`V`
by $`k` with factor set $`(v, w) \mapsto \omega(v, w) / 2`
({forward}`LinearMap.BilinForm.heisenbergFactorSet`). Its elements are pairs $`(t, v)`, coefficient
first, multiplied by

$`(t, v) \cdot (s, w) = (t + s + \omega(v, w) / 2, v + w)`.

This is the extension $`E_{\omega/2}` of the bilinear map $`\omega / 2` of
{module}`TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear`, with the scalar $`1 / 2` taken in
the field $`k`; no second cocycle is constructed. The definition makes sense for every $`\omega` and
every field, but it is the Heisenberg group only for an alternating $`\omega` in characteristic
different from $`2`: in characteristic $`2` the scalar $`1 / 2` takes the junk value $`0`, and the
extension is the abelian group $`k \times V`. For alternating $`\omega` and $`2 \ne 0` in $`k`, the
commutator of $`(t, v)` and $`(s, w)` is $`(\omega(v, w), 0)`, and the centre is the copy
$`\{(t, 0)\}` of $`k` exactly when $`\omega` is left-separating, in particular when $`\omega` is
nondegenerate.

The isometry group $`\operatorname{Sp}(V)` = {name}`LinearMap.isometryGroup` $`\omega` acts on
$`H(V)` by group automorphisms $`g \cdot (t, v) = (t, g v)` fixing the elements $`(t, 0)`
({forward}`LinearMap.BilinForm.heisenbergAction`), which form the centre under the hypotheses above.
Every isometry of $`\omega` is an isometry of $`\omega / 2`, so this is the action
{name}`LinearMap.BilinForm.isometryGroupToMulAut` of the isometry group of $`\omega / 2`, restricted
to that of $`\omega`; when $`2 \ne 0` the two isometry groups coincide
({name}`LinearMap.isometryGroup_smul`). This action is the one from which the Weil representation
and the semidirect product $`H(V) \rtimes \operatorname{Sp}(V)` are built.

## Main definitions

* {forward_lean (ns := LinearMap.BilinForm)}`heisenbergFactorSet ω`: the factor
  set $`(v, w) \mapsto \omega(v, w) / 2`.
* {forward_lean (ns := LinearMap.BilinForm)}`Heisenberg ω`: the extension it defines, the Heisenberg
  group $`H(V)`.
* {forward_lean (ns := LinearMap.BilinForm)}`heisenbergEquivHalfForm ω`: for $`2` invertible,
  $`H(V)` is the extension of $`\tfrac12 \omega`, with $`\tfrac12` the chosen inverse of $`2`, used
  by the half-form models.
* {forward_lean (ns := LinearMap.BilinForm)}`heisenbergAction ω`: the action
  $`g \cdot (t, v) = (t, g v)` of the isometry group of $`\omega` on $`H(V)`.
* {forward_lean (ns := LinearMap.BilinForm)}`heisenbergSubgroup ω A`: the subgroup $`H(A)` of
  elements $`(t, a)` with $`a` in a subspace $`A`.
* {forward}`LinearMap.BilinForm.heisenbergIsotropicChar`: for $`A` isotropic, the character
  $`(t, a) \mapsto \psi(t)` of $`H(A)`; the induced models of $`H(V)` are built from it.

## Main results

* {forward}`LinearMap.BilinForm.Heisenberg.toAdd_mul_left`: the coefficient of
  $`(t, v) \cdot (s, w)` is $`t + s + \omega(v, w) / 2`.
* {forward}`LinearMap.BilinForm.IsAlt.heisenberg_inv`: for alternating $`\omega`,
  $`(t, v)^{-1} = (-t, -v)`.
* {forward}`LinearMap.BilinForm.IsAlt.heisenberg_commutatorElement_eq_inl`: for alternating
  $`\omega` and $`2 \ne 0`, the commutator of $`(t, v)` and $`(s, w)` is $`(\omega(v, w), 0)`.
* {forward}`LinearMap.BilinForm.IsAlt.heisenberg_center_eq_range_iff`: for alternating $`\omega` and
  $`2 \ne 0`, the centre is $`\{(t, 0)\}` exactly when $`\omega` is left-separating.
* {forward}`LinearMap.BilinForm.heisenbergAction_apply`,
  {forward}`LinearMap.BilinForm.heisenbergAction_inl`: the action is $`(t, v) \mapsto (t, g v)` and
  fixes the elements $`(t, 0)`.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite
  field*, J. Lie Theory 12 (2002), 15–30, §2.
* J. Fintzen, _Types for tame p-adic groups_, Ann. of Math. 193 (2021), proof of Lemma 7.10.
* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic* (2025), arXiv:2501.18553, Example 3.1.6.
-/

public section

open Multiplicative TauCeti
open scoped commutatorElement

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open LinearMap.BilinMap (bilinearFactorSet)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The factor set $`(v, w) \mapsto \omega(v, w) / 2` of {lean}`V` with values in {lean}`k`, for the
trivial action: the factor set {name}`LinearMap.BilinMap.bilinearFactorSet` of the bilinear form
$`\omega / 2`. Its extension is the Heisenberg group {lean}`LinearMap.BilinForm.Heisenberg ω`. It is
reducible, so the API of {name}`LinearMap.BilinMap.bilinearFactorSet` and of its extension applies
to it unchanged. -/
abbrev heisenbergFactorSet (ω : BilinForm k V) : FactorSet (Multiplicative V) (Multiplicative k) :=
  ((2 : k)⁻¹ • ω).bilinearFactorSet

/-- The value of the Heisenberg factor set at $`(v, w)` is $`\omega(v, w) / 2`. -/
theorem heisenbergFactorSet_apply (ω : BilinForm k V) (v w : Multiplicative V) :
    ω.heisenbergFactorSet (v, w) = ofAdd (ω v.toAdd w.toAdd / 2) := by
  simp [div_eq_inv_mul]

/-- *The Heisenberg group* $`H(V)` of a bilinear form {lean}`ω` on a vector space {lean}`V` over a
field {lean}`k`: the extension of {lean}`V` by {lean}`k` with factor set
$`(v, w) \mapsto \omega(v, w) / 2`. Its elements are pairs $`(t, v)`, coefficient first, with
$`(t, v) \cdot (s, w) = (t + s + \omega(v, w) / 2, v + w)`. For alternating {lean}`ω` in
characteristic different from $`2` this is the Heisenberg group of the symplectic space
$`(V, \omega)`; in characteristic $`2` the division by $`2` takes the junk value $`0` and the group
is abelian. -/
abbrev Heisenberg (ω : BilinForm k V) : Type _ :=
  ω.heisenbergFactorSet.Extension

namespace Heisenberg

variable {ω : BilinForm k V}

/-- *The group law of $`H(V)`*: the coefficient of $`(t, v) \cdot (s, w)` is
$`t + s + \omega(v, w) / 2`. Its space coordinate is $`v + w`
({name}`TauCeti.FactorSet.Extension.mul_right`). -/
theorem toAdd_mul_left (p q : ω.Heisenberg) :
    (p * q).left.toAdd = p.left.toAdd + q.left.toAdd + ω p.right.toAdd q.right.toAdd / 2 := by
  simp [div_eq_inv_mul]

end Heisenberg

/-- With $`2` invertible, the Heisenberg group $`H(V)` is the extension of
{lean}`⅟(2 : k) • ω`, the form in which half-form models such as
{name (scope := "TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic")}`LinearMap.schroedinger`
are stated; the coordinates $`(t, v)` are unchanged. The two factor sets differ only in writing
$`1 / 2` as $`2^{-1}` or as the chosen inverse of $`2`. -/
def heisenbergEquivHalfForm [Invertible (2 : k)] (ω : BilinForm k V) :
    ω.Heisenberg ≃* (⅟(2 : k) • ω).bilinearFactorSet.Extension where
  toFun p := ⟨p.left, p.right⟩
  invFun p := ⟨p.left, p.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by ext <;> simp [invOf_eq_inv]

@[simp]
theorem heisenbergEquivHalfForm_apply [Invertible (2 : k)] (ω : BilinForm k V)
    (p : ω.Heisenberg) : ω.heisenbergEquivHalfForm p = ⟨p.left, p.right⟩ :=
  (rfl)

@[simp]
theorem heisenbergEquivHalfForm_symm_apply [Invertible (2 : k)] (ω : BilinForm k V)
    (p : (⅟(2 : k) • ω).bilinearFactorSet.Extension) :
    ω.heisenbergEquivHalfForm.symm p = ⟨p.left, p.right⟩ :=
  (rfl)

namespace IsAlt

variable {ω : BilinForm k V}

/-- *The inverse in $`H(V)`*: for alternating {lean}`ω`, the inverse of $`(t, v)` is $`(-t, -v)`,
since $`\omega(v, v) = 0`. -/
theorem heisenberg_inv (hω : ω.IsAlt) (p : ω.Heisenberg) :
    p⁻¹ = ⟨ofAdd (-p.left.toAdd), ofAdd (-p.right.toAdd)⟩ := by
  simp [HeisenbergGroup.Bilinear.bilinearExtension_inv, hω.self_eq_zero]

/-- *The commutator in $`H(V)`*: for alternating {lean}`ω` and $`2 \ne 0` in {lean}`k`, the
commutator $`p q p^{-1} q^{-1}` of $`(t, v)` and $`(s, w)` is the central element
$`(\omega(v, w), 0)`. -/
theorem heisenberg_commutatorElement_eq_inl (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (p q : ω.Heisenberg) :
    ⁅p, q⁆ = FactorSet.inl ω.heisenbergFactorSet (ofAdd (ω p.right.toAdd q.right.toAdd)) := by
  -- `halfForm_commutatorElement_eq_inl` is stated for `⅟2 • ω`, while `H(V)` uses `2⁻¹ • ω`.
  -- The types of `p` and `q` mention `2⁻¹`, so revert them before rewriting it to `⅟2`.
  let := invertibleOfNonzero h2
  revert p q
  unfold Heisenberg heisenbergFactorSet
  rw [← invOf_eq_inv]
  intro p q
  exact LinearMap.IsAlt.halfForm_commutatorElement_eq_inl hω p q

/-- *The centre of $`H(V)`*: for alternating {lean}`ω` and $`2 \ne 0` in {lean}`k`, the centre of
the Heisenberg group is the subgroup $`\{(t, 0)\}` exactly when {lean}`ω` is left-separating, in
particular when {lean}`ω` is nondegenerate. -/
theorem heisenberg_center_eq_range_iff (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0) :
    Subgroup.center ω.Heisenberg = (FactorSet.inl ω.heisenbergFactorSet).range ↔
      ω.SeparatingLeft := by
  -- As above, rewrite the `2⁻¹ • ω` of `H(V)` to the `⅟2 • ω` of `halfForm_center_eq_range_iff`.
  let := invertibleOfNonzero h2
  unfold Heisenberg heisenbergFactorSet
  rw [← invOf_eq_inv]
  exact LinearMap.IsAlt.halfForm_center_eq_range_iff hω

end IsAlt

/-- *The isometry action on the Heisenberg group*: the isometry group $`\operatorname{Sp}(V)` of
{lean}`ω` acts on $`H(V)` by group automorphisms, $`g \cdot (t, v) = (t, g v)`. Each isometry of
{lean}`ω` preserves $`\omega / 2`, so this is {name}`LinearMap.BilinForm.isometryGroupToMulAut` for
$`\omega / 2`, restricted along the inclusion of isometry groups (an equality when $`2 \ne 0`,
{name}`LinearMap.isometryGroup_smul`). -/
def heisenbergAction (ω : BilinForm k V) : isometryGroup ω →* MulAut ω.Heisenberg :=
  (isometryGroupToMulAut ((2 : k)⁻¹ • ω)).comp
    (Subgroup.inclusion (LinearMap.isometryGroup_le_isometryGroup_smul ω (2 : k)⁻¹))

@[simp]
theorem heisenbergAction_apply (ω : BilinForm k V) (g : isometryGroup ω) (p : ω.Heisenberg) :
    ω.heisenbergAction g p = ⟨p.left, ofAdd ((g : V ≃ₗ[k] V) p.right.toAdd)⟩ :=
  isometryGroupToMulAut_apply _ _ p

/-- Every isometry fixes the central elements $`(t, 0)` of $`H(V)`. -/
theorem heisenbergAction_inl (ω : BilinForm k V) (g : isometryGroup ω) (t : Multiplicative k) :
    ω.heisenbergAction g (FactorSet.inl _ t) = FactorSet.inl _ t :=
  isometryGroupToMulAut_inl _ _ t

/-- *The isometry action on $`H(V)` is faithful*: an isometry is determined by its action on the
elements $`(0, v)`. -/
theorem heisenbergAction_injective (ω : BilinForm k V) : Function.Injective ω.heisenbergAction :=
  (isometryGroupToMulAut_injective _).comp (Subgroup.inclusion_injective _)

/-- *The subgroup of $`H(V)` over a subspace*: for a subspace {lean}`A` of {lean}`V`, the elements
$`(t, a)` of $`H(V)` with $`a \in A`, the inverse image of {lean}`A` under the projection
$`(t, v) \mapsto v`. -/
def heisenbergSubgroup (ω : BilinForm k V) (A : Submodule k V) : Subgroup ω.Heisenberg :=
  (AddSubgroup.toSubgroup A.toAddSubgroup).comap (FactorSet.rightHom _)

@[simp]
theorem mem_heisenbergSubgroup {ω : BilinForm k V} {A : Submodule k V} {p : ω.Heisenberg} :
    p ∈ ω.heisenbergSubgroup A ↔ p.right.toAdd ∈ A := by
  simp [heisenbergSubgroup]

/-- *The character of $`H(A)` for an isotropic {lean}`A`*: if {lean}`ω` vanishes on {lean}`A`, the
elements $`(t, a)` with $`a \in A` multiply by $`(t, a) \cdot (s, a') = (t + s, a + a')`, so
$`(t, a) \mapsto \psi(t)` is a character of {lean}`ω.heisenbergSubgroup A` for every additive
character {lean}`ψ` of {lean}`k`. -/
def heisenbergIsotropicChar {K : Type*} [Monoid K] (ω : BilinForm k V) (ψ : AddChar k K)
    {A : Submodule k V} (hA : A ≤ ω.orthogonal A) : ω.heisenbergSubgroup A →* Kˣ where
  toFun p := ψ.toMonoidHom.toHomUnits (p : ω.Heisenberg).left
  map_one' := by simp
  map_mul' p q := by
    have hpq : ω (p : ω.Heisenberg).right.toAdd (q : ω.Heisenberg).right.toAdd = 0 :=
      hA (mem_heisenbergSubgroup.1 q.property) _ (mem_heisenbergSubgroup.1 p.property)
    ext
    simp [hpq]

/-- The character of $`H(A)` takes the value $`\psi(t)` at $`(t, a)`. -/
@[simp]
theorem heisenbergIsotropicChar_apply {K : Type*} [Monoid K] (ω : BilinForm k V)
    (ψ : AddChar k K) {A : Submodule k V} (hA : A ≤ ω.orthogonal A)
    (p : ω.heisenbergSubgroup A) :
    (ω.heisenbergIsotropicChar ψ hA p : K) = ψ (p : ω.Heisenberg).left.toAdd :=
  (rfl)

end LinearMap.BilinForm
