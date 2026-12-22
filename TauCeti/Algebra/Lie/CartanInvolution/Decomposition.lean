/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.FixedSubmodule
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan decomposition of a Lie algebra automorphism

Let $`\theta` be an automorphism of a Lie algebra $`L`. Its fixed vectors form the Lie subalgebra
$`\mathfrak{k}` = {name}`LieHom.fixedSubalgebra` of {name}`LieEquiv.toLieHom` applied to $`\theta`,
and its $`-1`-eigenspace is the submodule $`\mathfrak{p}` = {forward}`LieEquiv.cartanP` of
$`\theta`. These satisfy $`[\mathfrak{k}, \mathfrak{p}] \subseteq \mathfrak{p}` and
$`[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{k}`, and they are orthogonal for the Killing form
whenever scaling by $`2` is regular on the base ring. When $`\theta` is involutive and $`2` is a
unit, $`L = \mathfrak{k} \oplus \mathfrak{p}`: this is the Cartan decomposition when $`\theta` is a
Cartan involution. Even without an assumption on scaling by $`2`, an involutive $`\theta` with
$`\mathfrak{p} = 0` is the identity.

The _twisted Killing form_ $`B_{\theta}(x, y) = -B(x, \theta y)` is invariant under every
intertwining automorphism (in particular every automorphism commuting with $`\theta` and $`\theta`
itself), and it is symmetric when $`\theta` is involutive. For every $`x`, the $`B_{\theta}`-adjoint
of $`\operatorname{ad}(x)` is $`-\operatorname{ad}(\theta^{-1}(x))`; in particular, for
$`x \in \mathfrak{k}` the operator $`\operatorname{ad}(x)` is skew-adjoint for $`B_{\theta}`, and
for $`x \in \mathfrak{p}` it is self-adjoint.

## Main definitions

* {forward}`LieEquiv.cartanP`: the $`-1`-eigenspace $`\mathfrak{p}` of a Lie algebra automorphism.
* {forward}`LieEquiv.twistedKillingForm`: the bilinear form $`B_{\theta}(x, y) = -B(x, \theta y)`.

## Main results

* {forward}`LieEquiv.disjoint_fixedSubalgebra_cartanP`: $`\mathfrak{k} \cap \mathfrak{p} = 0` for
  any automorphism when $`2` is a unit.
* {forward}`LieEquiv.add_apply_mem_fixedSubalgebra`, {forward}`LieEquiv.sub_apply_mem_cartanP`: for
  an involution, $`x + \theta x \in \mathfrak{k}` and $`x - \theta x \in \mathfrak{p}`.
* {forward}`LieEquiv.cartanP_refl`, {forward}`LieEquiv.map_cartanP`: the $`-1`-eigenspace of the
  identity and transport along intertwining Lie equivalences.
* {forward}`LieEquiv.eq_refl_of_cartanP_eq_bot`: an involutive automorphism with zero
  $`-1`-eigenspace is the identity.
* {forward}`LieEquiv.isCompl_fixedSubalgebra_cartanP`: $`L = \mathfrak{k} \oplus \mathfrak{p}` for
  an involution when $`2` is a unit.
* {forward}`LieEquiv.lie_mem_cartanP`, {forward}`LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP`:
  the bracket relations $`[\mathfrak{k}, \mathfrak{p}] \subseteq \mathfrak{p}` and
  $`[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{k}`.
* {forward}`LieEquiv.isLieAbelian_of_le_cartanP`: a Lie subalgebra of $`\mathfrak{p}` is abelian
  when $`2` is a unit.
* {forward}`LieEquiv.killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP`:
  $`B(\mathfrak{k}, \mathfrak{p}) = 0`.
* {forward}`LieEquiv.twistedKillingForm_map_map_of_intertwine`,
  {forward}`LieEquiv.twistedKillingForm_map_map_of_commute`: $`B_{\theta}` is preserved by
  intertwining equivalences and automorphisms commuting with $`\theta`.
* {forward}`LieEquiv.isSymm_twistedKillingForm`: $`B_{\theta}` is symmetric when $`\theta` is
  involutive.
* {forward}`LieEquiv.isAdjointPair_twistedKillingForm_ad`,
  {forward}`LieEquiv.twistedKillingForm_lie_apply`: the $`B_{\theta}`-adjoint of
  $`\operatorname{ad}(x)` is $`-\operatorname{ad}(\theta^{-1}(x))` (and
  $`\operatorname{ad}(-\theta(x))` when $`\theta` is involutive).
* {forward}`LieEquiv.ad_mem_skewAdjointSubmodule_twistedKillingForm`,
  {forward}`LieEquiv.ad_mem_selfAdjointSubmodule_twistedKillingForm`: $`\operatorname{ad}(x)` is
  $`B_{\theta}`-skew-adjoint for $`x \in \mathfrak{k}` and $`B_{\theta}`-self-adjoint for
  $`x \in \mathfrak{p}`.
* {forward}`LieEquiv.cartanP_conj`: the $`-1`-eigenspace of $`e \circ \theta \circ e^{-1}` is the
  image under $`e` of that of $`\theta`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §2.
* S. Helgason, _Differential Geometry, Lie Groups, and Symmetric Spaces_, Chapter III, §7.
-/

public section

open LieAlgebra LieModule

namespace LieEquiv

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] (θ : L ≃ₗ⁅R⁆ L)

/-! ### The eigenspaces $`\mathfrak{k}` and $`\mathfrak{p}` -/

/-- The $`-1`-eigenspace $`\mathfrak{p}` = {lean}`{x : L | θ x = -x}` of a Lie algebra automorphism
{lean}`θ`. When {lean}`θ` is a Cartan involution, $`L = \mathfrak{k} \oplus \mathfrak{p}` with
$`\mathfrak{k}` = {name}`LieHom.fixedSubalgebra` of {name}`LieEquiv.toLieHom` applied to $`\theta`
is the Cartan decomposition. -/
def cartanP : Submodule R L :=
  Module.End.eigenspace (θ.toLinearEquiv : Module.End R L) (-1)

variable {θ}

@[simp]
theorem mem_cartanP {x : L} : x ∈ θ.cartanP ↔ θ x = -x := by
  simp [cartanP]

variable (θ) in
/-- $`\mathfrak{p}` is the $`-1`-eigenspace of {lean}`θ`, viewed as a linear endomorphism of
{lean}`L`. -/
theorem cartanP_eq_eigenspace :
    θ.cartanP = Module.End.eigenspace (θ.toLinearEquiv : Module.End R L) (-1) :=
  (rfl)

/-- The $`-1`-eigenspace of the identity automorphism is {lean}`(⊥ : Submodule R L)` when scaling by
$`2` is injective. -/
@[simp]
theorem cartanP_refl (h2 : IsSMulRegular L (2 : R)) :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).cartanP = ⊥ := by
  ext x
  simp only [mem_cartanP, refl_apply, Submodule.mem_bot]
  exact ⟨fun hx ↦ h2.eq_zero_of_eq_neg hx, fun hx ↦ by simp [hx]⟩

/-- An intertwining Lie equivalence maps {lean}`θ.cartanP` onto {lean}`θ'.cartanP`. -/
theorem map_cartanP (e : L ≃ₗ⁅R⁆ L') {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'}
    (h : ∀ x, θ' (e x) = e (θ x)) :
    θ.cartanP.map (e : L →ₗ[R] L') = θ'.cartanP := by
  rw [cartanP_eq_eigenspace, cartanP_eq_eigenspace,
    TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv)
      (f := (θ.toLinearEquiv : Module.End R L)) (g := (θ'.toLinearEquiv : Module.End R L'))
      (fun x ↦ (h x).symm) (-1)]
  exact Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective _

variable (θ) in
/-- An automorphism and its inverse have the same $`-1`-eigenspace. -/
@[simp]
theorem cartanP_symm : θ.symm.cartanP = θ.cartanP := by
  ext x
  rw [mem_cartanP, mem_cartanP, θ.symm_apply_eq, map_neg, ← neg_eq_iff_eq_neg, eq_comm]

variable (θ) in
/-- $`\mathfrak{k} \cap \mathfrak{p} = 0` for any automorphism {lean}`θ`, when $`2` is a unit. -/
theorem disjoint_fixedSubalgebra_cartanP (h2 : IsUnit (2 : R)) :
    Disjoint θ.toLieHom.fixedSubalgebra.toSubmodule θ.cartanP := by
  refine Submodule.disjoint_def.mpr fun x hk hp ↦ ?_
  have hk' : θ x = x := by simpa using hk
  rw [mem_cartanP, hk', eq_neg_iff_add_eq_zero, ← two_smul R] at hp
  exact h2.smul_eq_zero.mp hp

/-- For an involution, $`x + \theta x \in \mathfrak{k}`. -/
theorem add_apply_mem_fixedSubalgebra (hθ : Function.Involutive θ) (x : L) :
    x + θ x ∈ θ.toLieHom.fixedSubalgebra := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom, map_add, hθ x, add_comm]

/-- For an involution, $`x - \theta x \in \mathfrak{p}`. -/
theorem sub_apply_mem_cartanP (hθ : Function.Involutive θ) (x : L) : x - θ x ∈ θ.cartanP := by
  rw [mem_cartanP, map_sub, hθ x, neg_sub]

/-- An involutive Lie algebra automorphism {lean}`θ` with zero $`-1`-eigenspace is the identity. -/
theorem eq_refl_of_cartanP_eq_bot (hθ : Function.Involutive θ) (h : θ.cartanP = ⊥) :
    θ = LieEquiv.refl := by
  ext x
  have hx : x - θ x ∈ θ.cartanP := sub_apply_mem_cartanP hθ x
  rw [h, Submodule.mem_bot, sub_eq_zero] at hx
  exact hx.symm

variable (θ) in
/-- For an involution of a Lie algebra over a ring in which $`2` is a unit, the fixed subalgebra
$`\mathfrak{k}` and the $`-1`-eigenspace $`\mathfrak{p}` are complementary:
$`L = \mathfrak{k} \oplus \mathfrak{p}`. -/
theorem isCompl_fixedSubalgebra_cartanP (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ) :
    IsCompl θ.toLieHom.fixedSubalgebra.toSubmodule θ.cartanP := by
  have := TauCeti.isCompl_eigenspace_one_neg_one h2
    (T := (θ.toLinearEquiv : Module.End R L)) hθ
  rw [Module.End.eigenspace_one_eq_fixedSubmodule] at this
  rw [LieHom.fixedSubalgebra_toSubmodule]
  exact this

/-- $`[\mathfrak{k}, \mathfrak{p}] \subseteq \mathfrak{p}`. -/
theorem lie_mem_cartanP {x y : L} (hx : x ∈ θ.toLieHom.fixedSubalgebra) (hy : y ∈ θ.cartanP) :
    ⁅x, y⁆ ∈ θ.cartanP := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [mem_cartanP] at hy ⊢
  rw [map_lie, hx, hy, lie_neg]

/-- $`[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{k}`. -/
theorem lie_mem_fixedSubalgebra_of_mem_cartanP {x y : L} (hx : x ∈ θ.cartanP)
    (hy : y ∈ θ.cartanP) : ⁅x, y⁆ ∈ θ.toLieHom.fixedSubalgebra := by
  rw [mem_cartanP] at hx hy
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom, map_lie, hx, hy, neg_lie, lie_neg, neg_neg]

/-- A Lie subalgebra contained in $`\mathfrak{p}` is abelian when $`2` is a unit:
$`[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{k}` and $`\mathfrak{k} \cap \mathfrak{p} = 0`. -/
theorem isLieAbelian_of_le_cartanP (h2 : IsUnit (2 : R)) {𝔞 : LieSubalgebra R L}
    (h𝔞 : 𝔞.toSubmodule ≤ θ.cartanP) : IsLieAbelian 𝔞 := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  exact Submodule.disjoint_def.mp (θ.disjoint_fixedSubalgebra_cartanP h2) _
    (lie_mem_fixedSubalgebra_of_mem_cartanP (h𝔞 x.property) (h𝔞 y.property))
    (h𝔞 (⁅x, y⁆ : 𝔞).property)

/-- $`\mathfrak{k}` and $`\mathfrak{p}` are orthogonal for the Killing form, over a base ring
without additive torsion. -/
theorem killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP [IsAddTorsionFree R]
    {x y : L} (hx : x ∈ θ.toLieHom.fixedSubalgebra) (hy : y ∈ θ.cartanP) :
    killingForm R L x y = 0 := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [mem_cartanP] at hy
  refine self_eq_neg.mp ?_
  conv_lhs => rw [← killingForm_of_equiv_apply θ, hx, hy, map_neg]

/-! ### The twisted Killing form -/

variable (θ) in
/-- The twisted Killing form $`B_{\theta}(x, y) = -B(x, \theta y)` of a Lie algebra automorphism
{lean}`θ`, where $`B` is the Killing form. When {lean}`θ` is a Cartan involution it is an inner
product. -/
noncomputable def twistedKillingForm : LinearMap.BilinForm R L :=
  -(killingForm R L).compl₂ (θ.toLinearEquiv : L →ₗ[R] L)

@[simp]
theorem twistedKillingForm_apply (x y : L) :
    θ.twistedKillingForm x y = -killingForm R L x (θ y) := by
  simp [twistedKillingForm]

/-- The twisted Killing form of the identity automorphism is minus the Killing form. -/
@[simp]
theorem twistedKillingForm_refl :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).twistedKillingForm = -killingForm R L := by
  ext x y
  simp

/-- An intertwining Lie equivalence is an isometry between the corresponding twisted Killing
forms. -/
theorem twistedKillingForm_map_map_of_intertwine (e : L ≃ₗ⁅R⁆ L')
    {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'} (h : ∀ x, θ' (e x) = e (θ x)) (x y : L) :
    θ'.twistedKillingForm (e x) (e y) = θ.twistedKillingForm x y := by
  simp only [twistedKillingForm_apply, h, killingForm_of_equiv_apply]

/-- The twisted Killing form is invariant under every automorphism commuting with {lean}`θ`. -/
theorem twistedKillingForm_map_map_of_commute {φ : L ≃ₗ⁅R⁆ L} (hφ : ∀ x, θ (φ x) = φ (θ x))
    (x y : L) :
    θ.twistedKillingForm (φ x) (φ y) = θ.twistedKillingForm x y :=
  twistedKillingForm_map_map_of_intertwine φ hφ x y

/-- {lean}`θ` is orthogonal for its twisted Killing form. -/
theorem twistedKillingForm_map_map (x y : L) :
    θ.twistedKillingForm (θ x) (θ y) = θ.twistedKillingForm x y :=
  twistedKillingForm_map_map_of_commute (fun _ ↦ rfl) x y

/-- On $`\mathfrak{k}` in the right argument, $`B_{\theta}(x, y) = -B(x, y)`. -/
theorem twistedKillingForm_apply_of_mem_fixedSubalgebra_right (θ : L ≃ₗ⁅R⁆ L) {x y : L}
    (hy : y ∈ θ.toLieHom.fixedSubalgebra) :
    θ.twistedKillingForm x y = -killingForm R L x y := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hy
  simp [hy]

/-- On $`\mathfrak{p}` in the right argument, $`B_{\theta}(x, y) = B(x, y)`. -/
theorem twistedKillingForm_apply_of_mem_cartanP_right (θ : L ≃ₗ⁅R⁆ L) {x y : L}
    (hy : y ∈ θ.cartanP) :
    θ.twistedKillingForm x y = killingForm R L x y := by
  rw [mem_cartanP] at hy
  simp [hy]

/-- The twisted Killing form of an involution is symmetric. -/
theorem isSymm_twistedKillingForm (hθ : Function.Involutive θ) : θ.twistedKillingForm.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  rw [twistedKillingForm_apply, twistedKillingForm_apply,
    ← killingForm_of_equiv_apply θ y, hθ, traceForm_comm]

/-- For any Lie algebra automorphism {lean}`θ`, the $`B_{\theta}`-adjoint of {forward_lean}`ad x` is
$`-\operatorname{ad}(\theta^{-1}(x))`. -/
theorem isAdjointPair_twistedKillingForm_ad (θ : L ≃ₗ⁅R⁆ L) (x : L) :
    LinearMap.IsAdjointPair θ.twistedKillingForm θ.twistedKillingForm (ad R L x)
      (-ad R L (θ.symm x)) := by
  intro y z
  simp only [twistedKillingForm_apply, ad_apply, Pi.neg_apply, map_neg, neg_neg,
    LieEquiv.map_lie, apply_symm_apply, traceForm_apply_lie_apply']

/-- For an involution {lean}`θ`, the adjoint of {forward_lean}`ad z` for the twisted Killing form is
{lean}`ad R L (-θ z)`: $`B_{\theta}([z, x], y) = B_{\theta}(x, [-\theta(z), y])`. -/
theorem twistedKillingForm_lie_apply (hθ : Function.Involutive θ) (z x y : L) :
    θ.twistedKillingForm ⁅z, x⁆ y = θ.twistedKillingForm x ⁅-θ z, y⁆ := by
  simp only [twistedKillingForm_apply, map_lie, map_neg, hθ z, neg_lie,
    traceForm_apply_lie_apply', neg_neg]

/-- For $`x \in \mathfrak{k}`, {forward_lean}`ad x` is skew-adjoint for the twisted Killing form. -/
theorem ad_mem_skewAdjointSubmodule_twistedKillingForm {x : L}
    (hx : x ∈ θ.toLieHom.fixedSubalgebra) :
    ad R L x ∈ θ.twistedKillingForm.skewAdjointSubmodule := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [LinearMap.mem_skewAdjointSubmodule, LinearMap.IsSkewAdjoint]
  have hsymm : θ.symm x = x := θ.symm_apply_eq.mpr hx.symm
  simpa [hsymm] using θ.isAdjointPair_twistedKillingForm_ad x

/-- For $`x \in \mathfrak{p}`, {forward_lean}`ad x` is self-adjoint for the twisted Killing form. -/
theorem ad_mem_selfAdjointSubmodule_twistedKillingForm {x : L} (hx : x ∈ θ.cartanP) :
    ad R L x ∈ θ.twistedKillingForm.selfAdjointSubmodule := by
  rw [mem_cartanP] at hx
  rw [LinearMap.mem_selfAdjointSubmodule, LinearMap.IsSelfAdjoint]
  have hsymm : θ.symm x = -x := θ.symm_apply_eq.mpr (by rw [map_neg, hx, neg_neg])
  simpa [hsymm] using θ.isAdjointPair_twistedKillingForm_ad x

/-! ### Transport along an isomorphism -/

section Conj

variable {L' : Type*} [LieRing L'] [LieAlgebra R L']

variable {e : L ≃ₗ⁅R⁆ L'}

/-- The $`-1`-eigenspace of $`e \circ \theta \circ e^{-1}` is the image under {lean}`e` of that of
{lean}`θ`. -/
@[simp]
theorem cartanP_conj :
    (e.conj θ).cartanP = θ.cartanP.map (e.toLinearEquiv : L →ₗ[R] L') :=
  (map_cartanP e fun x ↦ by simp).symm

end Conj

end LieEquiv
