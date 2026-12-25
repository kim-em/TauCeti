/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Diamond operators and nebentypus in half-integral weight

Let $`\theta(z) = \operatorname{jacobiTheta}(2 \cdot z)` and
$`j(\gamma, z) = \theta(\gamma z) / \theta(z)`. For $`g \in \operatorname{SL}(2, \mathbb{Z})` the
weight-$`k + 1/2` slash operator is $`(f \mid g)(z) = f(g z) / j(g, z)^{2k+1}`
({forward}`TauCeti.HalfIntegralForm.thetaSlash`); it is a right action because $`j` is a cocycle. A
form on $`\Gamma` is fixed by every $`\gamma \in \Gamma`, and the functions fixed by $`\gamma` are
exactly those satisfying the transformation law for $`\gamma`. For $`g \in \Gamma_0(4)` the
multiplier satisfies $`|j(g, z)|^2 = |c z + d|`, so slashing by $`g` preserves the cusp condition,
and it carries forms on $`\Gamma` to forms on any $`\Gamma'` with $`g \Gamma' g^{-1} \le \Gamma`
({forward}`TauCeti.HalfIntegralForm.translate`).

Let $`4 \mid N`. Since $`\Gamma_1(N)` is normal in $`\Gamma_0(N) \le \Gamma_0(4)` with quotient
{forward_lean}`(ZMod N)ˣ` through the lower-right entry, slashing by any $`g \in \Gamma_0(N)` with
lower-right entry $`d` is a well-defined linear endomorphism $`\langle d\rangle` of the forms of
weight $`k + 1/2` on $`\Gamma_1(N)`, the diamond operator, and $`d \mapsto \langle d\rangle` is a
monoid homomorphism. For a Dirichlet character $`\chi` modulo $`N`, the space $`M_{k+1/2}(N, \chi)`
is the simultaneous $`\chi`-eigenspace of the diamond operators
({forward}`TauCeti.HalfIntegralForm.charSpace`), and membership in it is Shimura's transformation
law $`f(\gamma z) = \chi(d) j(\gamma, z)^{2k+1} f(z)` for all
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)`. These spaces decompose the
forms on $`\Gamma_1(N)` as an internal direct sum. Since $`-1 \in \Gamma_0(N)` acts trivially on
$`\mathbb{H}` with $`j(-1, z) = 1`, the space is $`0` for an odd character, and $`\theta^{2k+1}` has
trivial character.

## Main definitions

* {forward_lean}`TauCeti.HalfIntegralForm.thetaSlash k g f`: the slash operator
  $`f(g z) / j(g, z)^{2k+1}`.
* {forward}`TauCeti.HalfIntegralForm.translate`: slashing by $`g \in \Gamma_0(4)`, a linear map from
  forms on $`\Gamma` to forms on any $`\Gamma'` with $`g \Gamma' g^{-1} \le \Gamma`.
* {forward}`TauCeti.HalfIntegralForm.diamondOp`, {forward}`TauCeti.HalfIntegralForm.diamondOpHom`:
  the diamond operator $`\langle d\rangle` for $`d \in (\operatorname{ZMod} N)^\times` on forms of
  weight $`k + 1/2` on $`\Gamma_1(N)`, $`4 \mid N`.
* {forward}`TauCeti.HalfIntegralForm.charSpace`: the nebentypus space $`M_{k+1/2}(N, \chi)`.

## Main results

* {forward}`TauCeti.HalfIntegralForm.thetaSlash_mul`,
  {forward}`TauCeti.HalfIntegralForm.thetaSlash_eq_self_iff`: the slash operator is a right action,
  and its fixed points are the functions satisfying the multiplied-out transformation law.
* {forward}`TauCeti.HalfIntegralForm.BoundedAtCusps.thetaSlash`: slashing by $`g \in \Gamma_0(4)`
  preserves the cusp condition.
* {forward}`TauCeti.HalfIntegralForm.coe_diamondOp`: $`\langle d\rangle` is slashing by any
  $`g \in \Gamma_0(N)` with lower-right entry $`d` modulo $`N`.
* {forward}`TauCeti.HalfIntegralForm.mem_charSpace_iff_nebentypus`: the nebentypus transformation
  law.
* {forward}`TauCeti.HalfIntegralForm.isInternal_charSpace`: the forms on $`\Gamma_1(N)` are the
  internal direct sum of the spaces $`M_{k+1/2}(N, \chi)`.
* {forward}`TauCeti.HalfIntegralForm.iSup_inf_charSpace_of_invariant`: a diamond-invariant submodule
  is the supremum of its intersections with the spaces $`M_{k+1/2}(N, \chi)`.
* {forward}`TauCeti.HalfIntegralForm.charSpace_eq_bot_of_odd`: $`M_{k+1/2}(N, \chi) = 0` for odd
  $`\chi`.
* {forward}`TauCeti.HalfIntegralForm.thetaPow_mem_charSpace_one`:
  $`\theta^{2k+1} \in M_{k+1/2}(N, 1)`.

The construction of the diamond operators and nebentypus spaces follows the integral-weight
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.diamondOp`,
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.diamondOpHom` and
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.modFormCharSpace` in
{module -checked}`TauCeti.NumberTheory.ModularForms.DiamondOperators`.

## References

* G. Shimura, _On modular forms of half integral weight_, Ann. of Math. *97* (1973), §1.
* N. Koblitz, _Introduction to Elliptic Curves and Modular Forms_, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §§1–3.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)}

/-! ### The slash operator in half-integral weight -/

/-- *The slash operator of weight $`k + 1/2`*: $`(f \mid g)(z) = f(g z) / j(g, z)^{2k+1}` for
$`g \in \operatorname{SL}(2, \mathbb{Z})`, where $`j(g, z) = \theta(g z) / \theta(z)` is the theta
automorphy factor {name}`TauCeti.thetaAutomorphy`. -/
noncomputable def thetaSlash (k : ℕ) (g : SL(2, ℤ)) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ f (g • z) / thetaAutomorphy g z ^ (2 * k + 1)

/-- The values of {name}`TauCeti.HalfIntegralForm.thetaSlash`. -/
theorem thetaSlash_apply (k : ℕ) (g : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    thetaSlash k g f z = f (g • z) / thetaAutomorphy g z ^ (2 * k + 1) :=
  (rfl)

/-- The slash operator is additive. -/
@[simp]
theorem thetaSlash_add (g : SL(2, ℤ)) (f₁ f₂ : ℍ → ℂ) :
    thetaSlash k g (f₁ + f₂) = thetaSlash k g f₁ + thetaSlash k g f₂ := by
  ext z
  simp [thetaSlash_apply, add_div]

/-- The slash operator commutes with scalar multiplication. -/
@[simp]
theorem thetaSlash_smul (g : SL(2, ℤ)) (c : ℂ) (f : ℍ → ℂ) :
    thetaSlash k g (c • f) = c • thetaSlash k g f := by
  ext z
  simp [thetaSlash_apply, mul_div_assoc]

/-- The slash of the zero function is zero. -/
@[simp]
theorem thetaSlash_zero (g : SL(2, ℤ)) : thetaSlash k g (0 : ℍ → ℂ) = 0 := by
  ext z
  simp [thetaSlash_apply]

/-- Slashing by the identity matrix is the identity. -/
@[simp]
theorem thetaSlash_one (f : ℍ → ℂ) : thetaSlash k 1 f = f := by
  ext z
  simp [thetaSlash_apply]

/-- *The slash operator is a right action*: $`f \mid (g h) = (f \mid g) \mid h`, by the cocycle law
$`j(g h, z) = j(g, h z) j(h, z)`. -/
theorem thetaSlash_mul (g h : SL(2, ℤ)) (f : ℍ → ℂ) :
    thetaSlash k (g * h) f = thetaSlash k h (thetaSlash k g f) := by
  ext z
  simp only [thetaSlash_apply, mul_smul, thetaAutomorphy_mul, mul_pow, div_div]

/-- *Fixed points of the slash operator.* A function is fixed by slashing with {lean}`g` exactly
when it satisfies the multiplied-out transformation law
$`f(g z) \theta(z)^{2k+1} = \theta(g z)^{2k+1} f(z)`. -/
theorem thetaSlash_eq_self_iff {g : SL(2, ℤ)} {f : ℍ → ℂ} :
    thetaSlash k g f = f ↔ ∀ z : ℍ, f (g • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
      jacobiTheta (2 * ((g • z : ℍ) : ℂ)) ^ (2 * k + 1) * f z := by
  simp only [funext_iff, thetaSlash_apply,
    div_eq_iff (pow_ne_zero _ (thetaAutomorphy_ne_zero g _)), jacobiTheta_two_mul_smul g, mul_pow]
  refine forall_congr' fun z ↦ ?_
  rw [← mul_left_inj' (pow_ne_zero (2 * k + 1) (jacobiTheta_two_mul_ne_zero z))]
  constructor <;> intro h <;> linear_combination h

/-- A form on {lean}`Γ` is fixed by slashing with every $`\gamma \in \Gamma`. -/
theorem thetaSlash_eq_self (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    thetaSlash k γ f = f :=
  thetaSlash_eq_self_iff.mpr (f.law hγ)

/-- Slashing a form on {lean}`Γ` depends only on the coset $`\Gamma g`: if
$`g_1 g_2^{-1} \in \Gamma` then $`f \mid g_1 = f \mid g_2`. -/
theorem thetaSlash_eq_of_mul_inv_mem (f : HalfIntegralForm k Γ) {g₁ g₂ : SL(2, ℤ)}
    (h : g₁ * g₂⁻¹ ∈ Γ) : thetaSlash k g₁ f = thetaSlash k g₂ f := by
  rw [show g₁ = g₁ * g₂⁻¹ * g₂ by group, thetaSlash_mul, thetaSlash_eq_self f h]

/-- Slashing preserves holomorphy, since $`j(g, \cdot)` is holomorphic and has no zero on
$`\mathbb{H}`. -/
theorem _root_.MDifferentiable.thetaSlash {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (g : SL(2, ℤ)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaSlash k g f) :=
  (hf.comp (UpperHalfPlane.mdifferentiable_smul
      (by simp : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val))).div
    ((mdifferentiable_thetaAutomorphy g).pow _) fun z ↦ pow_ne_zero _ (thetaAutomorphy_ne_zero g z)

/-- *Cusp quotients of a slash.* For $`g \in \Gamma_0(4)`, the cusp quotient of $`f \mid g` at
$`A \in \operatorname{SL}(2, \mathbb{Z})` is that of {lean}`f` at $`g A`, because
$`|j(g, z)|^2 = |c z + d|` and $`c z + d` is a cocycle. -/
theorem norm_thetaSlash_smul_div {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4) (f : ℍ → ℂ) (A : SL(2, ℤ))
    (z : ℍ) :
    ‖thetaSlash k g f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) =
      ‖f ((g * A) • z)‖ / ‖denom (g * A : SL(2, ℤ)) z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
  -- `|j(g, w)|^{2k+1} = |c w + d|^{(2k+1)/2}`, from `|j(g, w)|² = |c w + d|`
  have hj : ‖thetaAutomorphy g (A • z)‖ ^ (2 * k + 1) =
      ‖denom g (A • z : ℍ)‖ ^ ((2 * k + 1 : ℝ) / 2) := by
    rw [ModularGroup.denom_apply, ← norm_thetaAutomorphy_sq_of_mem_Gamma0 hg,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hcoc : denom (g * A : SL(2, ℤ)) z = denom g (A • z : ℍ) * denom A z :=
    Matrix.SpecialLinearGroup.denom_mapGL_mul g A z
  rw [thetaSlash_apply, norm_div, norm_pow, hj, hcoc, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), div_div, mul_smul]

/-- *Slashing by $`g \in \Gamma_0(4)` preserves the cusp condition*: the cusp quotient of
$`f \mid g` at $`A \in \operatorname{SL}(2, \mathbb{Z})` is that of {lean}`f` at $`g A`
({name}`TauCeti.HalfIntegralForm.norm_thetaSlash_smul_div`). -/
theorem BoundedAtCusps.thetaSlash {f : ℍ → ℂ} (hf : BoundedAtCusps k f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 4) : BoundedAtCusps k (thetaSlash k g f) := boundedAtCusps_iff.mpr fun A ↦ by
  simpa only [norm_thetaSlash_smul_div hg] using boundedAtCusps_iff.mp hf (g * A)

/-! ### Translation of forms -/

/-- *Translation by $`g \in \Gamma_0(4)`*: if $`g \Gamma' g^{-1} \le \Gamma`, slashing by {lean}`g`
carries forms of weight $`k + 1/2` on {lean}`Γ` to forms on {lean}`Γ'`, linearly. -/
noncomputable def translate {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4)
    (hΓ : ∀ δ ∈ Γ', g * δ * g⁻¹ ∈ Γ) : HalfIntegralForm k Γ →ₗ[ℂ] HalfIntegralForm k Γ' where
  toFun f :=
    { toFun := thetaSlash k g f
      holo' := f.holo.thetaSlash g
      law' := fun δ hδ ↦ thetaSlash_eq_self_iff.mp <| by
        rw [← thetaSlash_mul, thetaSlash_eq_of_mul_inv_mem f (hΓ δ hδ)]
      bdd' := f.bdd.thetaSlash hg }
  map_add' f₁ f₂ := DFunLike.coe_injective (thetaSlash_add g f₁ f₂)
  map_smul' c f := DFunLike.coe_injective (thetaSlash_smul g c f)

/-- The underlying function of a translate is the slash. -/
@[simp]
theorem coe_translate {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4) (hΓ : ∀ δ ∈ Γ', g * δ * g⁻¹ ∈ Γ)
    (f : HalfIntegralForm k Γ) : ⇑(translate hg hΓ f) = thetaSlash k g f :=
  (rfl)

/-! ### Diamond operators -/

variable {N : ℕ}

/-- *The diamond operator* $`\langle d\rangle` on forms of weight $`k + 1/2` on $`\Gamma_1(N)`, for
$`4 \mid N` and $`d \in (\operatorname{ZMod} N)^\times`: slashing by any $`g \in \Gamma_0(N)` with
lower-right entry {lean}`d` modulo {lean}`N` ({forward}`TauCeti.HalfIntegralForm.coe_diamondOp`). -/
noncomputable def diamondOp (hN : 4 ∣ N) (k : ℕ) (d : (ZMod N)ˣ) :
    HalfIntegralForm k (Gamma1 N) →ₗ[ℂ] HalfIntegralForm k (Gamma1 N) :=
  translate (Gamma0_le_Gamma0_of_dvd hN (Gamma0Map_toHomUnits_surjective d).choose.property)
    (Gamma0_normalizes_Gamma1 (Gamma0Map_toHomUnits_surjective d).choose)

/-- *Evaluation of the diamond operator*: for every $`g \in \Gamma_0(N)` with lower-right entry
{lean}`d` modulo {lean}`N`, $`\langle d\rangle f = f \mid g`. -/
theorem coe_diamondOp (hN : 4 ∣ N) {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d) (f : HalfIntegralForm k (Gamma1 N)) :
    ⇑(diamondOp hN k d f) = thetaSlash k g f := by
  rw [diamondOp, coe_translate]
  exact thetaSlash_eq_of_mul_inv_mem f (mul_inv_mem_Gamma1_of_Gamma0Map_eq _ g
    (congrArg Units.val ((Gamma0Map_toHomUnits_surjective d).choose_spec.trans hg.symm)))

/-- The diamond operator $`\langle1\rangle` is the identity. -/
@[simp]
theorem diamondOp_one (hN : 4 ∣ N) : diamondOp hN k 1 = LinearMap.id := by
  ext f : 1
  exact DFunLike.coe_injective ((coe_diamondOp hN 1 (map_one _) f).trans (by simp))

/-- *Diamond operators compose*:
$`\langle d_1 d_2\rangle = \langle d_1\rangle \circ \langle d_2\rangle`. -/
theorem diamondOp_mul (hN : 4 ∣ N) (d₁ d₂ : (ZMod N)ˣ) :
    diamondOp hN k (d₁ * d₂) = (diamondOp hN k d₁).comp (diamondOp hN k d₂) := by
  obtain ⟨g₁, hg₁⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₁
  obtain ⟨g₂, hg₂⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₂
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_diamondOp hN (g₂ * g₁) (by rw [map_mul, hg₁, hg₂, mul_comm]), LinearMap.comp_apply,
    coe_diamondOp hN g₁ hg₁, coe_diamondOp hN g₂ hg₂, Subgroup.coe_mul, thetaSlash_mul]

/-- The diamond operators as a monoid homomorphism from {lean}`(ZMod N)ˣ` to
{lean}`Module.End ℂ (HalfIntegralForm k (Gamma1 N))`. -/
noncomputable def diamondOpHom (hN : 4 ∣ N) (k : ℕ) :
    (ZMod N)ˣ →* Module.End ℂ (HalfIntegralForm k (Gamma1 N)) where
  toFun := diamondOp hN k
  map_one' := diamondOp_one hN
  map_mul' := diamondOp_mul hN

/-- The values of {name}`TauCeti.HalfIntegralForm.diamondOpHom`. -/
@[simp]
theorem diamondOpHom_apply (hN : 4 ∣ N) (d : (ZMod N)ˣ) :
    diamondOpHom hN k d = diamondOp hN k d :=
  (rfl)

/-! ### The nebentypus spaces -/

/-- *The nebentypus space* $`M_{k+1/2}(N, \chi)` for $`4 \mid N` and a Dirichlet character {lean}`χ`
modulo {lean}`N`: the forms of weight $`k + 1/2` on $`\Gamma_1(N)` on which every diamond operator
$`\langle d\rangle` acts by $`\chi(d)`. -/
noncomputable def charSpace (hN : 4 ∣ N) (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Submodule ℂ (HalfIntegralForm k (Gamma1 N)) :=
  ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpHom hN k d) (χ d)

/-- {name}`TauCeti.HalfIntegralForm.charSpace` is the joint eigenspace of the diamond operators. -/
theorem charSpace_def (hN : 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    charSpace hN k χ = ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpHom hN k d) (χ d) :=
  (rfl)

/-- Membership in $`M_{k+1/2}(N, \chi)`: $`\langle d\rangle f = \chi(d) f` for every
$`d \in (\operatorname{ZMod} N)^\times`. -/
@[simp]
theorem mem_charSpace_iff (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} :
    f ∈ charSpace hN k χ ↔ ∀ d : (ZMod N)ˣ, diamondOp hN k d f = χ d • f := by
  simp [charSpace, Submodule.mem_iInf]

/-- Diamond operators act by $`\chi(d)` on $`M_{k+1/2}(N, \chi)`. -/
theorem diamondOp_apply_of_mem_charSpace (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ) (d : (ZMod N)ˣ) :
    diamondOp hN k d f = χ d • f :=
  (mem_charSpace_iff hN).mp hf d

/-- *The nebentypus transformation law.* A form of weight $`k + 1/2` on $`\Gamma_1(N)` lies in
$`M_{k+1/2}(N, \chi)` exactly when $`f(\gamma z) = \chi(d) j(\gamma, z)^{2k+1} f(z)` for every
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)` and $`z \in \mathbb{H}`. -/
theorem mem_charSpace_iff_nebentypus (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} :
    f ∈ charSpace hN k χ ↔ ∀ γ ∈ Gamma0 N, ∀ z : ℍ,
      f (γ • z) = χ (γ 1 1) * thetaAutomorphy γ z ^ (2 * k + 1) * f z := by
  have hslash (g : Gamma0 N) : diamondOp hN k ((Gamma0Map N).toHomUnits g) f =
      χ ((Gamma0Map N).toHomUnits g) • f ↔ ∀ z : ℍ, f ((g : SL(2, ℤ)) • z) =
        χ ((g : SL(2, ℤ)) 1 1) * thetaAutomorphy g z ^ (2 * k + 1) * f z := by
    rw [← DFunLike.coe_fn_eq, coe_diamondOp hN g rfl, funext_iff]
    refine forall_congr' fun z ↦ ?_
    simp only [thetaSlash_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    rw [div_eq_iff (pow_ne_zero _ (thetaAutomorphy_ne_zero _ z))]
    constructor <;> intro h <;> rw [h] <;> ring
  rw [mem_charSpace_iff]
  refine ⟨fun h γ hγ ↦ (hslash ⟨γ, hγ⟩).mp (h _), fun h d ↦ ?_⟩
  obtain ⟨g, rfl⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  exact (hslash g).mpr (h g g.property)

/-- *A nonzero form determines its nebentypus*: two Dirichlet characters modulo {lean}`N` whose
spaces share a nonzero form are equal. -/
theorem eq_of_mem_charSpace_of_ne_zero (hN : 4 ∣ N) {χ χ' : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ)
    (hf' : f ∈ charSpace hN k χ') (h0 : f ≠ 0) : χ = χ' :=
  MulChar.ext fun d ↦ smul_left_injective ℂ h0 <|
    (diamondOp_apply_of_mem_charSpace hN hf d).symm.trans
      (diamondOp_apply_of_mem_charSpace hN hf' d)

/-- *Odd characters give the zero space*: $`M_{k+1/2}(N, \chi) = 0` when $`\chi(-1) = -1`, because
$`-1 \in \Gamma_0(N)` fixes every point of $`\mathbb{H}` and $`j(-1, z) = 1`. -/
theorem charSpace_eq_bot_of_odd (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) :
    charSpace hN k χ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ext fun z ↦ ?_
  have h := (mem_charSpace_iff_nebentypus hN).mp hf (-1) (by simp [Gamma0_mem]) z
  rw [ModularGroup.SL_neg_smul, one_smul, thetaAutomorphy_neg, thetaAutomorphy_one] at h
  have h1 : ((-1 : SL(2, ℤ)) 1 1 : ZMod N) = -1 := by simp
  rw [h1, hχ] at h
  rw [zero_apply]
  linear_combination h / 2

/-- *$`\theta^{2k+1}` has trivial character*: it lies in $`M_{k+1/2}(N, 1)` for every {lean}`N` with
$`4 \mid N`. -/
theorem thetaPow_mem_charSpace_one (hN : 4 ∣ N) :
    (thetaPow k : HalfIntegralForm k (Gamma1 N)) ∈ charSpace hN k 1 := by
  refine (mem_charSpace_iff hN).mpr fun d ↦ ?_
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  refine DFunLike.coe_injective ?_
  have hθ : ⇑(thetaPow k : HalfIntegralForm k (Gamma1 N)) = ⇑(thetaPow k : HalfIntegralForm k ⊤) :=
    funext fun z ↦ by simp
  rw [coe_diamondOp hN g hg, MulChar.one_apply_coe, one_smul, hθ]
  exact thetaSlash_eq_self _ (Subgroup.mem_top _)

/-! ### The character decomposition -/

/-- *Character decomposition of a diamond-invariant submodule*: a submodule {lean}`p` of the forms
of weight $`k + 1/2` on $`\Gamma_1(N)` that is stable under every diamond operator is the supremum
of its intersections with the nebentypus spaces, by simultaneous diagonalisation of the diamond
operators of the finite abelian group {lean}`(ZMod N)ˣ`. -/
theorem iSup_inf_charSpace_of_invariant (hN : 4 ∣ N)
    (p : Submodule ℂ (HalfIntegralForm k (Gamma1 N)))
    (hp : ∀ d : (ZMod N)ˣ, ∀ f ∈ p, diamondOpHom hN k d f ∈ p) :
    ⨆ χ : DirichletCharacter ℂ N, p ⊓ charSpace hN k χ = p := by
  have : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero (Monoid.exponent (ZMod N)ˣ : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  refine (MulChar.equivToUnitHom.iSup_congr fun χ ↦ ?_).trans
    (iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup (ρ := diamondOpHom hN k)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) p hp)
  simp only [charSpace_def, MulChar.coe_equivToUnitHom]

/-- *The nebentypus spaces span*: every form of weight $`k + 1/2` on $`\Gamma_1(N)` is a sum of
forms with characters. -/
theorem iSup_charSpace_eq_top (hN : 4 ∣ N) :
    ⨆ χ : DirichletCharacter ℂ N, charSpace hN k χ = ⊤ := by
  simpa only [top_inf_eq] using
    iSup_inf_charSpace_of_invariant (k := k) hN ⊤ fun _ _ _ ↦ Submodule.mem_top

/-- *The nebentypus spaces are independent.* -/
theorem iSupIndep_charSpace (hN : 4 ∣ N) : iSupIndep (charSpace (k := k) hN) := by
  have h := (iSupIndep_iInf_eigenspace_unitHom (ρ := diamondOpHom hN k)).comp
    MulChar.equivToUnitHom.injective
  have e : charSpace (k := k) hN = fun χ ↦ ⨅ d, (diamondOpHom hN k d).eigenspace (χ d) :=
    funext fun χ ↦ charSpace_def hN χ
  rw [e]
  simpa only [Function.comp_def, MulChar.coe_equivToUnitHom] using h

/-- *The character decomposition* $`M_{k+1/2}(\Gamma_1(N)) = \bigoplus_\chi M_{k+1/2}(N, \chi)`, an
internal direct sum over the Dirichlet characters modulo {lean}`N`. -/
theorem isInternal_charSpace (hN : 4 ∣ N) [DecidableEq (DirichletCharacter ℂ N)] :
    DirectSum.IsInternal (charSpace (k := k) hN) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_charSpace hN)
    (iSup_charSpace_eq_top hN)

end HalfIntegralForm

end TauCeti
