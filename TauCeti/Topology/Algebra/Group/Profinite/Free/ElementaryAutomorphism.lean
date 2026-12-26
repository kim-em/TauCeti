/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Free.Abelianization
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.Topology.Algebra.ContinuousMonoidHom.ScaleCoord
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary automorphisms of a free pro-$`p` group and the exponent vector of a relator

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a type
$`X`. This file studies the two kinds of elementary automorphisms of $`F` that act on the exponent
vector {name}`TauCeti.freeProP.exponentSum` in $`\mathbb{Z}_p^X` through elementary matrices,
computes that action, and uses them, for $`X` finite, to normalise the exponent vector of an
arbitrary element of $`F`:

* {forward_lean}`TauCeti.freeProP.congr σ`, for a bijection $`\sigma` of the generating type,
  permutes the generators; it permutes the coordinates of the exponent vector.
* {forward}`TauCeti.freeProP.transvection` applied to x₀, x, hx and a, for $`x \ne x_0` and a
  $`p`-adic exponent $`a`, sends the generator at $`x_0` to $`x_0 \cdot x^a` and fixes the other
  generators; its inverse is the transvection with exponent $`-a`, and it adds $`a` times the
  coordinate at $`x_0` to the coordinate at $`x` of the exponent vector.
* {forward}`TauCeti.freeProP.dilation` applied to x₀ and u, for a unit $`u` of $`\mathbb{Z}_p`,
  raises the generator at $`x_0` to its $`p`-adic power $`u` and fixes the other generators; its
  inverse is the dilation by $`u^{-1}`, and it multiplies the coordinate at $`x_0` of the exponent
  vector by $`u`.

It also defines the composite {forward}`TauCeti.freeProP.symplecticTransvection` applied to hn3 and
c of two transvections of the free pro-$`p` group on $`n \ge 4` generators, $`x_2 \mapsto x_2 x_4^c`
and $`x_3 \mapsto x_3 x_1^{-c}`, which fixes the other generators; this is the change of basis of
Labute's classification of the dyadic Demushkin groups of even rank, where it preserves the class of
the relator modulo $`\lambda_2`.

The normalisation is the elimination step of Labute's classification of Demushkin groups: if the
exponent vector of $`r \in F` is $`q \cdot w` with $`w x_0 = 1`, then some automorphism $`e` of $`F`
has $`\operatorname{exponentSum}(e(r)) = q(e_{x_0})`, that is $`e r \in x_0^q \cdot [F, F]` by
{name}`TauCeti.freeProP.toAdd_exponentSum_eq_single_iff`
({forward}`TauCeti.freeProP.exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_eq_smul`).
Since $`\mathbb{Z}_p` is a valuation ring, some coordinate of the exponent vector divides all the
others, so every $`r` admits such a normalisation, with the pivot coordinate placed at any
prescribed generator
({forward}`TauCeti.freeProP.exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_forall_dvd`,
{forward}`TauCeti.freeProP.exists_continuousMulEquiv_toAdd_exponentSum_eq_single`). For a
one-relator pro-$`p` group $`\langle X \mid r\rangle` this is the statement that, after a change of
basis of $`F`, the relator is $`x_0^q` times an element of the closed commutator subgroup, where
$`q` generates the ideal of $`\mathbb{Z}_p` spanned by the exponent sums of $`r`; the abelianization
of the group is then $`\mathbb{Z}_p^{X \setminus \{x_0\}} \times \mathbb{Z}_p / q \mathbb{Z}_p`, so
$`q` is the coordinate whose $`p`-adic valuation the one-relator abelianization structure theorem
reads off.

## Main definitions

* {forward}`TauCeti.freeProP.transvection`: the automorphism $`x_0 \mapsto x_0 \cdot x^a` of
  {forward_lean (ns := TauCeti.freeProP)}`freeProP p X`.
* {forward}`TauCeti.freeProP.dilation`: the automorphism $`x_0 \mapsto x_0^u` of
  {forward_lean (ns := TauCeti.freeProP)}`freeProP p X`, for a unit $`u`.
* {forward}`TauCeti.freeProP.symplecticTransvection`: the automorphism $`x_2 \mapsto x_2 x_4^c`,
  $`x_3 \mapsto x_3 x_1^{-c}` of {forward_lean (ns := TauCeti.freeProP)}`freeProP p (Fin n)`, for
  $`n \ge 4`.

## Main results

* {forward}`TauCeti.freeProP.transvection_symm`, {forward}`TauCeti.freeProP.transvection_zero`,
  {forward}`TauCeti.freeProP.transvection_add`: the transvections at fixed $`x_0, x` form a
  one-parameter group of automorphisms.
* {forward}`TauCeti.freeProP.dilation_symm`, {forward}`TauCeti.freeProP.dilation_one`,
  {forward}`TauCeti.freeProP.dilation_mul`: the dilations at a fixed generator form a group of
  automorphisms indexed by $`\mathbb{Z}_p^x`.
* {forward}`TauCeti.freeProP.toAdd_exponentSum_congr`,
  {forward}`TauCeti.freeProP.toAdd_exponentSum_transvection`,
  {forward}`TauCeti.freeProP.toAdd_exponentSum_dilation`: the exponent vectors of the images under
  the three elementary automorphisms.
* {forward}`TauCeti.freeProP.symplecticTransvection_freeProPGen_one`,
  {forward}`TauCeti.freeProP.symplecticTransvection_freeProPGen_two`,
  {forward}`TauCeti.freeProP.symplecticTransvection_freeProPGen_of_ne`: the values of the symplectic
  transvection pair on the generators.
* {forward}`TauCeti.freeProP.exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_eq_smul`: if
  the exponent vector of $`r` is $`q \cdot w` with $`w x_0 = 1`, an automorphism of
  {forward_lean (ns := TauCeti.freeProP)}`freeProP p X` carries $`r` to an element with exponent
  vector $`q e_{x_0}`.
* {forward}`TauCeti.freeProP.exists_continuousMulEquiv_toAdd_exponentSum_eq_single`: every element
  of {forward_lean (ns := TauCeti.freeProP)}`freeProP p X`, for $`X` finite, is carried by an
  automorphism to an element whose exponent vector is supported at a prescribed generator, with
  value a coordinate of the original exponent vector dividing all the others.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132.
* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 3.3.
-/

public section

namespace TauCeti

open Multiplicative

universe u

variable {p : ℕ} [Fact p.Prime] {X Y : Type u}

namespace freeProP

/-! ### Permuting the generators -/

/-- *Permuting the generators permutes the exponent vector*: the exponent vector of
{lean}`congr σ y` is the exponent vector of {lean}`y` composed with $`\sigma^{-1}`. -/
@[simp]
theorem toAdd_exponentSum_congr (σ : X ≃ Y) (y : freeProP p X) :
    (exponentSum p Y (congr σ y)).toAdd = (exponentSum p X y).toAdd ∘ σ.symm := by
  classical
  -- Both sides are continuous homomorphisms of `y`; compare them on the generators.
  let Ψ : Multiplicative (X → ℤ_[p]) →ₜ* Multiplicative (Y → ℤ_[p]) :=
    { toFun u := ofAdd (u.toAdd ∘ σ.symm)
      map_one' := by simp
      map_mul' u v := by rw [toAdd_mul, ← ofAdd_add]; rfl
      continuous_toFun := continuous_ofAdd.comp
        (continuous_pi fun y ↦ (continuous_apply (σ.symm y)).comp continuous_toAdd) }
  have hΨ : ∀ u, Ψ u = ofAdd (u.toAdd ∘ σ.symm) := fun u ↦ rfl
  have h : (exponentSum p Y).comp (congr (p := p) σ).toContinuousMonoidHom =
      Ψ.comp (exponentSum p X) := hom_ext fun x ↦ by
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom,
      congr_of, exponentSum_of]
    rw [hΨ, toAdd_ofAdd]
    refine congrArg ofAdd (funext fun y ↦ ?_)
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  have := DFunLike.congr_fun h y
  simpa [hΨ] using congrArg Multiplicative.toAdd this

/-! ### Transvections -/

section Transvection

open scoped Classical in
/-- The lifts of the families $`x_0 \mapsto x_0 \cdot x^a` compose by adding the exponents: the
composition law behind {forward}`TauCeti.freeProP.transvection`. -/
private theorem lift_update_mul_padicPow_comp {x₀ x : X} (hx : x ≠ x₀) (a b : ℤ_[p]) :
    (lift (isProP_freeProP p X)
        (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) b))).comp
      (lift (isProP_freeProP p X)
        (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) a))) =
      lift (isProP_freeProP p X)
        (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) (a + b))) :=
  hom_ext fun x' ↦ by
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, lift_of]
    by_cases hx' : x' = x₀
    · subst hx'
      have h := (isProP_freeProP p X).map_padicPow (isProP_freeProP p X)
        (lift (isProP_freeProP p X)
          (Function.update of x' (of x' * (isProP_freeProP p X).padicPow (of x) b)) :
            freeProP p X →* freeProP p X)
        (lift _ _).continuous (of x) a
      rw [MonoidHom.coe_ofClass] at h
      rw [Function.update_self, Function.update_self, map_mul, lift_of, Function.update_self, h,
        lift_of, Function.update_of_ne hx, mul_assoc, ← (isProP_freeProP p X).padicPow_add,
        add_comm]
    · rw [Function.update_of_ne hx', Function.update_of_ne hx', lift_of, Function.update_of_ne hx']

open scoped Classical in
/-- The lift of the family $`x_0 \mapsto x_0 \cdot x^0` is the identity. -/
private theorem lift_update_mul_padicPow_zero (x₀ x : X) :
    lift (isProP_freeProP p X)
        (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) 0)) =
      ContinuousMonoidHom.id (freeProP p X) :=
  hom_ext fun x' ↦ by
    rw [lift_of, (isProP_freeProP p X).padicPow_zero, mul_one, Function.update_eq_self]
    rfl

open scoped Classical in
/-- *The transvection $`x_0 \mapsto x_0 \cdot x^a`* of the free pro-{lean}`p` group on {lean}`X`,
for generators $`x \ne x_0` and a {lean}`p`-adic exponent {lean}`a`: the continuous automorphism
sending the generator at {lean}`x₀` to $`x_0 \cdot x^a` and fixing every other generator. Its
inverse is the transvection with exponent $`-a` ({forward}`TauCeti.freeProP.transvection_symm`). On
the exponent vectors in $`\mathbb{Z}_p^X` it is the elementary matrix adding {lean}`a` times the
coordinate at {lean}`x₀` to the coordinate at {lean}`x`
({forward}`TauCeti.freeProP.toAdd_exponentSum_transvection`). -/
noncomputable def transvection (x₀ x : X) (hx : x ≠ x₀) (a : ℤ_[p]) :
    freeProP p X ≃ₜ* freeProP p X where
  toFun := lift (isProP_freeProP p X)
    (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) a))
  invFun := lift (isProP_freeProP p X)
    (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) (-a)))
  left_inv y := by
    have h := lift_update_mul_padicPow_comp hx a (-a)
    rw [add_neg_cancel, lift_update_mul_padicPow_zero] at h
    simpa using DFunLike.congr_fun h y
  right_inv y := by
    have h := lift_update_mul_padicPow_comp hx (-a) a
    rw [neg_add_cancel, lift_update_mul_padicPow_zero] at h
    simpa using DFunLike.congr_fun h y
  map_mul' := map_mul _
  continuous_toFun := (lift _ _).continuous
  continuous_invFun := (lift _ _).continuous

variable {x₀ x : X} (hx : x ≠ x₀) (a : ℤ_[p])

/-- The transvection $`x_0 \mapsto x_0 \cdot x^a` is the lift of the family sending {lean}`x₀` to
$`x_0 \cdot x^a` and every other generator to itself. -/
theorem coe_transvection [DecidableEq X] :
    ⇑(transvection x₀ x hx a) = ⇑(lift (isProP_freeProP p X)
      (Function.update of x₀ (of x₀ * (isProP_freeProP p X).padicPow (of x) a))) := by
  -- `transvection` is built with the classical instance; identify the two `DecidableEq X`.
  obtain rfl := Subsingleton.elim ‹DecidableEq X› (Classical.decEq X)
  rfl

/-- The transvection $`x_0 \mapsto x_0 \cdot x^a` sends the generator at {lean}`x₀` to
$`x_0 \cdot x^a`. -/
@[simp]
theorem transvection_of_self :
    transvection x₀ x hx a (of x₀) = of x₀ * (isProP_freeProP p X).padicPow (of x) a := by
  classical
  rw [coe_transvection, lift_of, Function.update_self]

/-- The transvection $`x_0 \mapsto x_0 \cdot x^a` fixes the generators other than {lean}`x₀`. -/
@[simp]
theorem transvection_of_of_ne {x' : X} (hx' : x' ≠ x₀) :
    transvection x₀ x hx a (of x') = of x' := by
  classical
  rw [coe_transvection, lift_of, Function.update_of_ne hx']

/-- The inverse of the transvection $`x_0 \mapsto x_0 \cdot x^a` is the transvection
$`x_0 \mapsto x_0 \cdot x^{-a}`. -/
@[simp]
theorem transvection_symm : (transvection x₀ x hx a).symm = transvection x₀ x hx (-a) :=
  ContinuousMulEquiv.ext fun _ ↦ rfl

/-- The transvection with exponent $`0` is the identity. -/
@[simp]
theorem transvection_zero : transvection x₀ x hx 0 = ContinuousMulEquiv.refl (freeProP p X) :=
  ContinuousMulEquiv.ext fun y ↦ DFunLike.congr_fun (lift_update_mul_padicPow_zero x₀ x) y

/-- *Transvections at fixed $`x_0, x` compose by adding the exponents.* -/
theorem transvection_add (b : ℤ_[p]) :
    transvection x₀ x hx (a + b) = (transvection x₀ x hx a).trans (transvection x₀ x hx b) :=
  ContinuousMulEquiv.ext fun y ↦ (DFunLike.congr_fun (lift_update_mul_padicPow_comp hx a b) y).symm

/-- *The exponent vector under a transvection.* The transvection $`x_0 \mapsto x_0 \cdot x^a` adds
{lean}`a` times the coordinate at {lean}`x₀` to the coordinate at {lean}`x` of the exponent vector,
and leaves the other coordinates unchanged. -/
@[simp]
theorem toAdd_exponentSum_transvection [DecidableEq X] (y : freeProP p X) :
    (exponentSum p X (transvection x₀ x hx a y)).toAdd =
      (exponentSum p X y).toAdd + Pi.single x (a * (exponentSum p X y).toAdd x₀) := by
  -- Both sides are continuous homomorphisms of `y`; compare them on the generators.
  let Ψ : Multiplicative (X → ℤ_[p]) →ₜ* Multiplicative (X → ℤ_[p]) :=
    { toFun u := ofAdd (u.toAdd + Pi.single x (a * u.toAdd x₀))
      map_one' := by simp
      map_mul' u v := by
        rw [toAdd_mul, ← ofAdd_add]
        congr 1
        simp only [Pi.add_apply, mul_add, Pi.single_add]
        abel
      continuous_toFun := by
        have h₁ : Continuous fun u : Multiplicative (X → ℤ_[p]) ↦ a * u.toAdd x₀ :=
          continuous_const.mul ((continuous_apply x₀).comp continuous_toAdd)
        have h₂ : Continuous fun u : Multiplicative (X → ℤ_[p]) ↦
            (Pi.single x (a * u.toAdd x₀) : X → ℤ_[p]) :=
          (continuous_single x).comp h₁
        exact continuous_ofAdd.comp (continuous_toAdd.add h₂) }
  have hΨ : ∀ u, Ψ u = ofAdd (u.toAdd + Pi.single x (a * u.toAdd x₀)) := fun u ↦ rfl
  have h : (exponentSum p X).comp (transvection x₀ x hx a).toContinuousMonoidHom =
      Ψ.comp (exponentSum p X) := hom_ext fun x' ↦ by
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom,
      exponentSum_of]
    rw [hΨ, toAdd_ofAdd]
    by_cases hx' : x' = x₀
    · subst hx'
      rw [transvection_of_self, map_mul, exponentSum_padicPow_of, exponentSum_of, ← ofAdd_add,
        Pi.single_eq_same, mul_one]
    · rw [transvection_of_of_ne hx a hx', exponentSum_of, Pi.single_eq_of_ne' hx', mul_zero,
        Pi.single_zero, add_zero]
  have := DFunLike.congr_fun h y
  simpa [hΨ] using congrArg Multiplicative.toAdd this

end Transvection

/-! ### Dilations -/

section Dilation

open scoped Classical in
/-- The lifts of the families $`x_0 \mapsto x_0^a` compose by multiplying the exponents: the
composition law behind {forward}`TauCeti.freeProP.dilation`. -/
private theorem lift_update_padicPow_comp (x₀ : X) (a b : ℤ_[p]) :
    (lift (isProP_freeProP p X)
        (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) b))).comp
      (lift (isProP_freeProP p X)
        (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) a))) =
      lift (isProP_freeProP p X)
        (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) (a * b))) :=
  hom_ext fun x' ↦ by
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, lift_of]
    by_cases hx' : x' = x₀
    · subst hx'
      have h := (isProP_freeProP p X).map_padicPow (isProP_freeProP p X)
        (lift (isProP_freeProP p X)
          (Function.update of x' ((isProP_freeProP p X).padicPow (of x') b)) :
            freeProP p X →* freeProP p X)
        (lift _ _).continuous (of x') a
      rw [MonoidHom.coe_ofClass] at h
      rw [Function.update_self, Function.update_self, h, lift_of, Function.update_self,
        ← (isProP_freeProP p X).padicPow_mul, mul_comm]
    · rw [Function.update_of_ne hx', Function.update_of_ne hx', lift_of, Function.update_of_ne hx']

open scoped Classical in
/-- The lift of the family $`x_0 \mapsto x_0^1` is the identity. -/
private theorem lift_update_padicPow_one (x₀ : X) :
    lift (isProP_freeProP p X)
        (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) 1)) =
      ContinuousMonoidHom.id (freeProP p X) :=
  hom_ext fun x' ↦ by
    rw [lift_of, (isProP_freeProP p X).padicPow_one, Function.update_eq_self]
    rfl

open scoped Classical in
/-- *The dilation $`x_0 \mapsto x_0^u`* of the free pro-{lean}`p` group on {lean}`X`, for a
generator {lean}`x₀` and a unit {lean}`u` of $`\mathbb{Z}_p`: the continuous automorphism raising
the generator at {lean}`x₀` to its {lean}`p`-adic power {lean}`u` and fixing every other generator.
Its inverse is the dilation by $`u^{-1}` ({forward}`TauCeti.freeProP.dilation_symm`). On the
exponent vectors in $`\mathbb{Z}_p^X` it is the diagonal matrix multiplying the coordinate at
{lean}`x₀` by {lean}`u` ({forward}`TauCeti.freeProP.toAdd_exponentSum_dilation`). -/
noncomputable def dilation (x₀ : X) (u : ℤ_[p]ˣ) : freeProP p X ≃ₜ* freeProP p X where
  toFun := lift (isProP_freeProP p X)
    (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) u))
  invFun := lift (isProP_freeProP p X)
    (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) ↑u⁻¹))
  left_inv y := by
    have h := lift_update_padicPow_comp x₀ (u : ℤ_[p]) ↑u⁻¹
    rw [Units.mul_inv, lift_update_padicPow_one] at h
    simpa using DFunLike.congr_fun h y
  right_inv y := by
    have h := lift_update_padicPow_comp x₀ (↑u⁻¹ : ℤ_[p]) u
    rw [Units.inv_mul, lift_update_padicPow_one] at h
    simpa using DFunLike.congr_fun h y
  map_mul' := map_mul _
  continuous_toFun := (lift _ _).continuous
  continuous_invFun := (lift _ _).continuous

variable (x₀ : X) (u : ℤ_[p]ˣ)

/-- The dilation $`x_0 \mapsto x_0^u` is the lift of the family sending {lean}`x₀` to $`x_0^u` and
every other generator to itself. -/
private theorem coe_dilation [DecidableEq X] :
    ⇑(dilation x₀ u) = ⇑(lift (isProP_freeProP p X)
      (Function.update of x₀ ((isProP_freeProP p X).padicPow (of x₀) u))) := by
  -- `dilation` is built with the classical instance; identify the two `DecidableEq X`.
  obtain rfl := Subsingleton.elim ‹DecidableEq X› (Classical.decEq X)
  rfl

/-- The dilation $`x_0 \mapsto x_0^u` sends the generator at {lean}`x₀` to $`x_0^u`. -/
@[simp]
theorem dilation_of_self :
    dilation x₀ u (of x₀) = (isProP_freeProP p X).padicPow (of x₀) u := by
  classical
  rw [coe_dilation, lift_of, Function.update_self]

/-- The dilation $`x_0 \mapsto x_0^u` fixes the generators other than {lean}`x₀`. -/
@[simp]
theorem dilation_of_of_ne {x' : X} (hx' : x' ≠ x₀) : dilation x₀ u (of x') = of x' := by
  classical
  rw [coe_dilation, lift_of, Function.update_of_ne hx']

/-- The inverse of the dilation $`x_0 \mapsto x_0^u` is the dilation $`x_0 \mapsto x_0^{u^{-1}}`. -/
@[simp]
theorem dilation_symm : (dilation x₀ u).symm = dilation x₀ u⁻¹ :=
  ContinuousMulEquiv.ext fun _ ↦ rfl

/-- The dilation by the unit $`1` is the identity. -/
@[simp]
theorem dilation_one : dilation x₀ 1 = ContinuousMulEquiv.refl (freeProP p X) :=
  ContinuousMulEquiv.ext fun y ↦ DFunLike.congr_fun (lift_update_padicPow_one x₀) y

/-- *Dilations at a fixed generator compose by multiplying the units.* -/
theorem dilation_mul (v : ℤ_[p]ˣ) :
    dilation x₀ (u * v) = (dilation x₀ u).trans (dilation x₀ v) :=
  ContinuousMulEquiv.ext fun y ↦ by
    have h := DFunLike.congr_fun (lift_update_padicPow_comp x₀ (u : ℤ_[p]) v) y
    rw [← Units.val_mul] at h
    exact h.symm

/-- *The exponent vector under a dilation.* The dilation $`x_0 \mapsto x_0^u` multiplies the
coordinate at {lean}`x₀` of the exponent vector by {lean}`u` and leaves the other coordinates
unchanged. -/
@[simp]
theorem toAdd_exponentSum_dilation [DecidableEq X] (y : freeProP p X) :
    (exponentSum p X (dilation x₀ u y)).toAdd =
      Function.update (exponentSum p X y).toAdd x₀ (u * (exponentSum p X y).toAdd x₀) := by
  have h : (exponentSum p X).comp (dilation x₀ u).toContinuousMonoidHom =
      (ContinuousMonoidHom.scaleCoord x₀ (u : ℤ_[p])).comp (exponentSum p X) :=
    hom_ext fun x ↦ by
      simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom,
        exponentSum_of]
      by_cases hx : x = x₀
      · subst hx
        rw [dilation_of_self, exponentSum_padicPow_of]
        apply Multiplicative.toAdd.injective
        funext k
        by_cases hk : k = x <;> simp [ContinuousMonoidHom.toAdd_scaleCoord_apply, hk]
      · rw [dilation_of_of_ne x₀ u hx, exponentSum_of]
        apply Multiplicative.toAdd.injective
        funext k
        by_cases hk : k = x₀ <;> by_cases hk' : k = x <;>
          simp [ContinuousMonoidHom.toAdd_scaleCoord_apply, hk, hk', hx, Ne.symm hx]
  have h' := congrArg Multiplicative.toAdd (DFunLike.congr_fun h y)
  simpa only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom,
    ContinuousMonoidHom.toAdd_scaleCoord] using h'

end Dilation

/-! ### The symplectic transvection pair -/

section SymplecticTransvection

variable {n : ℕ} (hn3 : 3 < n) (c : ℤ_[p])

/-- *The symplectic transvection pair* $`x_2 \mapsto x_2 x_4^c`, $`x_3 \mapsto x_3 x_1^{-c}` of the
free pro-{lean}`p` group on $`n \ge 4` generators, for a {lean}`p`-adic exponent {lean}`c`: the
composite of the transvection at $`x_2` along $`x_4` with exponent {lean}`c` and the transvection at
$`x_3` along $`x_1` with exponent $`-c` ({name}`TauCeti.freeProP.transvection`); it fixes the other
generators. It is the change of basis of Labute's classification of the dyadic Demushkin groups of
even rank: it preserves the class in $`gr_1(F)` of the normal-form words
$`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.UnitsPlusMinus")}`TauCeti.freeProP.gradedMap_symplecticTransvection_gradedMk_demushkinWordNeTwo`).
-/
noncomputable def symplecticTransvection : freeProP p (Fin n) ≃ₜ* freeProP p (Fin n) :=
  (transvection (⟨1, by omega⟩ : Fin n) ⟨3, hn3⟩ (Fin.ne_of_val_ne (by norm_num)) c).trans
    (transvection (⟨2, by omega⟩ : Fin n) ⟨0, by omega⟩ (Fin.ne_of_val_ne (by norm_num)) (-c))

/-- The defining equation of {name}`TauCeti.freeProP.symplecticTransvection`. -/
theorem symplecticTransvection_def :
    symplecticTransvection hn3 c =
      (transvection (⟨1, by omega⟩ : Fin n) ⟨3, hn3⟩ (Fin.ne_of_val_ne (by norm_num)) c).trans
        (transvection (⟨2, by omega⟩ : Fin n) ⟨0, by omega⟩ (Fin.ne_of_val_ne (by norm_num))
          (-c)) :=
  (rfl)

/-- The symplectic transvection pair fixes the generators other than $`x_2` and $`x_3`. -/
theorem symplecticTransvection_freeProPGen_of_ne (m : ℕ) (hm₁ : m ≠ 1) (hm₂ : m ≠ 2) :
    symplecticTransvection hn3 c (freeProPGen p n m) = freeProPGen p n m := by
  by_cases hm : m < n
  · rw [freeProPGen_of_lt p hm, symplecticTransvection_def, ContinuousMulEquiv.trans_apply,
      transvection_of_of_ne _ _ (Fin.ne_of_val_ne hm₁),
      transvection_of_of_ne _ _ (Fin.ne_of_val_ne hm₂)]
  · rw [freeProPGen_eq_one_of_le p (not_lt.1 hm), map_one]

/-- The symplectic transvection pair sends $`x_2` to $`x_2 x_4^c`. -/
theorem symplecticTransvection_freeProPGen_one :
    symplecticTransvection hn3 c (freeProPGen p n 1) =
      freeProPGen p n 1 * (isProP_freeProP p (Fin n)).padicPow (freeProPGen p n 3) c := by
  rw [freeProPGen_of_lt p (by omega : 1 < n), freeProPGen_of_lt p hn3, symplecticTransvection_def,
    ContinuousMulEquiv.trans_apply, transvection_of_self, map_mul,
    transvection_of_of_ne _ _ (Fin.ne_of_val_ne (by norm_num))]
  congr 1
  set T₂ := transvection (⟨2, by omega⟩ : Fin n) ⟨0, by omega⟩ (Fin.ne_of_val_ne (by norm_num))
    (-c) with hT₂
  have e : T₂ ((isProP_freeProP p (Fin n)).padicPow (of ⟨3, hn3⟩) c) =
      (isProP_freeProP p (Fin n)).padicPow (T₂ (of ⟨3, hn3⟩)) c :=
    (isProP_freeProP p (Fin n)).map_padicPow (isProP_freeProP p (Fin n))
      T₂.toContinuousMonoidHom.toMonoidHom
      (by exact T₂.toContinuousMonoidHom.continuous) (of ⟨3, hn3⟩) c
  rw [e, hT₂, transvection_of_of_ne _ _ (Fin.ne_of_val_ne (by norm_num))]

/-- The symplectic transvection pair sends $`x_3` to $`x_3 x_1^{-c}`. -/
theorem symplecticTransvection_freeProPGen_two :
    symplecticTransvection hn3 c (freeProPGen p n 2) =
      freeProPGen p n 2 * (isProP_freeProP p (Fin n)).padicPow (freeProPGen p n 0) (-c) := by
  rw [freeProPGen_of_lt p (by omega : 2 < n), freeProPGen_of_lt p (by omega : 0 < n),
    symplecticTransvection_def, ContinuousMulEquiv.trans_apply,
    transvection_of_of_ne _ _ (Fin.ne_of_val_ne (by norm_num)), transvection_of_self]

end SymplecticTransvection

/-! ### Normalising the exponent vector -/

section Normalisation

variable [Finite X] [DecidableEq X]

/-- *Normalising the exponent vector of a relator.* If the exponent vector of
$`r \in \operatorname{freeProP}(p, X)` is $`q \cdot w` with {lean}`w x₀ = 1`, then an automorphism
of {lean}`freeProP p X` carries {lean}`r` to an element with exponent vector $`q e_{x_0}`, that is
to $`x_0^q` times an element of the closed commutator subgroup
({name}`TauCeti.freeProP.toAdd_exponentSum_eq_single_iff`). -/
theorem exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_eq_smul {r : freeProP p X} {x₀ : X}
    {w : X → ℤ_[p]} {q : ℤ_[p]} (hw : w x₀ = 1) (hr : (exponentSum p X r).toAdd = q • w) :
    ∃ e : freeProP p X ≃ₜ* freeProP p X, (exponentSum p X (e r)).toAdd = Pi.single x₀ q := by
  cases nonempty_fintype X
  -- The automorphism is the composite of the transvections `x₀ ↦ x₀ · x ^ (-w x)` over the
  -- generators `x ≠ x₀`. Kill the coordinates in a finite set `s` of generators other than `x₀`,
  -- one transvection at a time; the coordinate at `x₀` stays `q`.
  suffices h : ∀ s : Finset X, x₀ ∉ s → ∃ e : freeProP p X ≃ₜ* freeProP p X,
      ∀ x, (exponentSum p X (e r)).toAdd x = if x ∈ s then 0 else q * w x by
    obtain ⟨e, he⟩ := h (Finset.univ.erase x₀) (Finset.notMem_erase x₀ _)
    refine ⟨e, funext fun x ↦ ?_⟩
    rw [he x, Pi.single_apply]
    by_cases hx : x = x₀
    · subst hx
      simp [hw]
    · simp [hx]
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨ContinuousMulEquiv.refl _, fun x ↦ by simp [hr]⟩
  | insert x s hxs ih =>
    intro hx₀
    have hxx₀ : x ≠ x₀ := fun h ↦ hx₀ (h ▸ Finset.mem_insert_self x s)
    have hx₀s : x₀ ∉ s := fun h ↦ hx₀ (Finset.mem_insert_of_mem h)
    obtain ⟨e, he⟩ := ih hx₀s
    refine ⟨e.trans (transvection x₀ x hxx₀ (-w x)), fun x' ↦ ?_⟩
    rw [ContinuousMulEquiv.trans_apply, toAdd_exponentSum_transvection, Pi.add_apply, he x',
      he x₀, ite_eq_right hx₀s, hw, mul_one, Pi.single_apply]
    by_cases hx' : x' = x
    · subst hx'
      simp [hxs, mul_comm]
    · simp [hx', Finset.mem_insert]

/-- *Normalising the exponent vector, pivot form.* If the coordinate at {lean}`x₁` of the exponent
vector $`v` of $`r \in \operatorname{freeProP}(p, X)` divides every coordinate, then for every
generator {lean}`x₀` an automorphism of {lean}`freeProP p X` carries {lean}`r` to an element with
exponent vector $`v x_1 \cdot e_{x_0}`. -/
theorem exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_forall_dvd {r : freeProP p X}
    {x₁ : X} (hx₁ : ∀ x, (exponentSum p X r).toAdd x₁ ∣ (exponentSum p X r).toAdd x) (x₀ : X) :
    ∃ e : freeProP p X ≃ₜ* freeProP p X,
      (exponentSum p X (e r)).toAdd = Pi.single x₀ ((exponentSum p X r).toAdd x₁) := by
  obtain ⟨w, hw, hv⟩ := exists_eq_smul_of_forall_dvd hx₁
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_eq_smul hw hv
  -- Move the pivot from `x₁` to `x₀` by the transposition of the two generators.
  refine ⟨e.trans (congr (Equiv.swap x₁ x₀)), funext fun x ↦ ?_⟩
  rw [ContinuousMulEquiv.trans_apply, toAdd_exponentSum_congr, Function.comp_apply, he,
    Equiv.symm_swap]
  simp only [Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- *Every element of a free pro-{lean}`p` group of finite rank has a normalisable exponent vector.*
For $`r \in \operatorname{freeProP}(p, X)` and a generator {lean}`x₀`, some coordinate $`v x_1` of
the exponent vector $`v` of {lean}`r` divides all the others, and an automorphism of
{lean}`freeProP p X` carries {lean}`r` to an element with exponent vector $`v x_1 \cdot e_{x_0}`,
that is to $`x_0^{v x_1}` times an element of the closed commutator subgroup. The coordinate
$`v x_1` generates the ideal of $`\mathbb{Z}_p` spanned by the exponent sums of {lean}`r`, so it is
determined up to a unit of $`\mathbb{Z}_p`. -/
theorem exists_continuousMulEquiv_toAdd_exponentSum_eq_single (r : freeProP p X) (x₀ : X) :
    ∃ (x₁ : X) (e : freeProP p X ≃ₜ* freeProP p X),
      (∀ x, (exponentSum p X r).toAdd x₁ ∣ (exponentSum p X r).toAdd x) ∧
        (exponentSum p X (e r)).toAdd = Pi.single x₀ ((exponentSum p X r).toAdd x₁) := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x₁, hx₁⟩ := PreValuationRing.exists_forall_dvd (exponentSum p X r).toAdd
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_toAdd_exponentSum_eq_single_of_forall_dvd hx₁ x₀
  exact ⟨x₁, e, hx₁, he⟩

end Normalisation

end freeProP

end TauCeti
