/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Torus.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Weyl.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.Sl2.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl element normalises the split torus

Let $`U_{\mathbb{Z}} = \operatorname{kostantForm}(e, h)` act on a rational vector space $`V` through
$`\rho` and preserve an additive subgroup $`M \le V`, presented in a weight basis, and let $`e_i`,
$`e_j` be distinguished root vectors whose images span, together with the distinguished Cartan
vector $`h(c)`, an $`sl_2` triple. Two parts of the pinning data are the split torus $`t(s)` of
{module}`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Torus.Basic`, which acts on a
weight vector of weight $`\mu` by the character value $`\mu(s)`, and the Weyl element
$`n = x_i(1) x_j(-1) x_i(1)` of
{module}`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Weyl.Basic`, which
interchanges the root subgroups of $`\alpha` and $`-\alpha`. This file proves the pinning relation
between them: $`n` normalises the torus, and conjugation by it is the reflection $`s_{\alpha}`.

The mechanism is the coreflection formula for the Weyl element,
{name}`TauCeti.inv_weylUnit_conj_of_lie_eq_smul`, which says that an operator acting on the raising
and lowering elements by the opposite scalars $`c` and $`-c` is conjugated to $`y - c \cdot H`.
Applied to the designated Cartan operators $`\rho(h_j)`, with $`\alpha` the weight of $`e_i`, it
gives

```
n⁻¹ ρ(hⱼ) n = ρ(hⱼ) - αⱼ ρ(h c),
```

so $`n` carries a weight vector of weight $`\mu` to one of weight
$`s_{\alpha} \mu = \mu - \mu(c) \alpha`. That is the reflection acting on the weight lattice of the
admissible lattice $`M`, realised by an element of the Chevalley group. Since a torus point acts on
a weight vector by its character, the conjugate $`n t(s) n^{-1}` acts on a weight vector of weight
$`\mu` by $`(s_{\alpha} \mu)(s)`, which is the value at $`\mu` of the character of the reflected
point

```
s_α(s) = s · α(s)⁻¹ at the coordinate c, and s elsewhere.
```

Nothing about the ring of points enters: the identities hold over every commutative ring, in
particular in characteristics two and three, because the whole content is the rational
Lie-algebra identity above transported through the integral divided powers.

The reflection of points is an involution, $`\alpha(\alpha^\vee) = 2` being forced by the $`sl_2`
triple, so the conjugation statement upgrades from an inclusion to the equality of subgroups
{forward}`TauCeti.UniversalEnvelopingAlgebra.map_kostantTorusPoints_range_conj_kostantWeylGL`.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.IsCartanWeightVector.weylUnit` and
  {forward}`TauCeti.UniversalEnvelopingAlgebra.IsCartanWeightVector.inv_weylUnit`: the Weyl element
  and its inverse reflect the weight of a weight vector.
* {name}`TauCeti.torusCharacter_weylReflectTorusPoint`: the reflected point computes the reflected
  character.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantWeylPoints_conj_kostantTorusPoints` and
  {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantWeylGL_conj_kostantTorusPoints`: conjugating a
  torus point by the Weyl element gives the reflected torus point.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.map_kostantTorusPoints_range_conj_kostantWeylGL`: the
  Weyl element normalises the split torus.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §§6.4 and 7.2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §§26--27.
* R. Steinberg, _Lectures on Chevalley Groups_, §3.
-/

public section

open TensorProduct

namespace TauCeti

universe u v w

variable {κ : Type*}

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

-- Match tensor products to the `ℤ`-algebra instance stored by `CommAlgCat` objects.
attribute [local instance high] Algebra.toModule

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type w}
variable {V : Type v} [AddCommGroup V] [Module ℚ V]

variable (e : ι → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)

variable {i j : ι} {c : κ} {α : κ → ℤ}
variable (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
variable (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
variable (hT : IsSl2Triple (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h c)))
  (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)))
  (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
variable (hα : ∀ j', ⁅h j', e i⁆ = (α j' : ℚ) • e i)
variable (hαneg : ∀ j', ⁅h j', e j⁆ = -((α j' : ℚ) • e j))

include hT in
/-- *A root takes the value two at its own coroot.* The Cartan index {lean}`c` of the $`sl_2` triple
is the coroot of the weight {lean}`α` of the raising element, so the weight of $`e_i` at {lean}`h c`
is two.

This is not an extra normalisation: it is forced by the triple relation $`[h, e] = 2 e`, together
with $`e \ne 0`, which the triple also forces since $`[e, f] = h` is nonzero. -/
theorem rootWeight_apply_coroot_eq_two
    (hαc : ⁅h c, e i⁆ = (α c : ℚ) • e i) : α c = 2 := by
  have hαc' : (α c : ℚ) = 2 := hT.eq_two_of_lie_h_e_eq_smul
    (lie_map_ι_eq_smul ρ hαc)
  exact_mod_cast hαc'

/-! ## The Weyl element reflects weights -/

/-- Transport a Cartan weight vector through a unit whose inverse conjugation reflects every
designated Cartan operator. -/
private theorem IsCartanWeightVector.unit_of_conj {μ : κ → ℤ} {v : V}
    (hv : IsCartanWeightVector h ρ μ v) (n : (Module.End ℚ V)ˣ)
    (hconj : ∀ j', (((n⁻¹ : (Module.End ℚ V)ˣ) : Module.End ℚ V) *
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j')) *
        (n : Module.End ℚ V)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j')) -
        (α j' : ℚ) • ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h c))) :
    IsCartanWeightVector h ρ (μ - μ c • α) ((n : Module.End ℚ V) v) := by
  apply (isCartanWeightVector_iff (h := h) (ρ := ρ)).2
  intro j'
  have hcancel : ∀ z : V, (n : Module.End ℚ V)
      (((n⁻¹ : (Module.End ℚ V)ˣ) : Module.End ℚ V) z) = z := fun z => by
    rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_apply_eq_self]
  have happ := congrArg (fun f : Module.End ℚ V => f v) (hconj j')
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply] at happ
  have hv' := (isCartanWeightVector_iff (h := h) (ρ := ρ)).1 hv
  rw [hv' j', hv' c] at happ
  have hgoal : ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j'))
      ((n : Module.End ℚ V) v) =
      (n : Module.End ℚ V) ((μ j' : ℚ) • v - (α j' : ℚ) • ((μ c : ℚ) • v)) := by
    rw [← happ, hcancel]
  rw [hgoal]
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  module

/-- The lowering root vector has the negated root weight after applying the representation. -/
private theorem lie_rho_h_rho_e_j
    (hαneg : ∀ j', ⁅h j', e j⁆ = -((α j' : ℚ) • e j)) (j' : κ) :
    ⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j')),
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))⁆ =
      -((α j' : ℚ) • ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))) := by
  simpa only [neg_smul] using
    (lie_map_ι_eq_smul ρ (a := -(α j' : ℚ)) (by simpa only [neg_smul] using hαneg j'))

include hT hα hαneg in
/-- *The Weyl element reflects weights.* A weight vector of weight {lean}`μ` is carried by the Weyl
element of the root pair $`(e_i, e_j)` to a weight vector of the reflected weight
$`s_{\alpha} \mu = \mu - \mu(c) \alpha`, where {lean}`α` is the weight of $`e_i` and {lean}`c` is
the Cartan index of the coroot.

The proof is the coreflection formula {name}`TauCeti.inv_weylUnit_conj_of_lie_eq_smul` applied to
each designated Cartan operator; no property of {lean}`μ` beyond being a weight is used. -/
theorem IsCartanWeightVector.weylUnit {μ : κ → ℤ} {v : V}
    (hv : IsCartanWeightVector h ρ μ v) :
    IsCartanWeightVector h ρ (μ - μ c • α)
      (((TauCeti.weylUnit hi hj : (Module.End ℚ V)ˣ) : Module.End ℚ V) v) := by
  apply IsCartanWeightVector.unit_of_conj (h := h) (ρ := ρ) hv (TauCeti.weylUnit hi hj)
  intro j'
  exact inv_weylUnit_conj_of_lie_eq_smul hT hi hj
    (lie_map_ι_eq_smul ρ (hα j')) (lie_rho_h_rho_e_j e h ρ hαneg j')

include hT hα hαneg in
/-- *The inverse Weyl element reflects weights.* The coreflection is an involution on the
designated Cartan operators, so conjugating by $`n^{-1}` reflects a weight exactly as conjugating by
$`n` does. -/
theorem IsCartanWeightVector.inv_weylUnit {μ : κ → ℤ} {v : V}
    (hv : IsCartanWeightVector h ρ μ v) :
    IsCartanWeightVector h ρ (μ - μ c • α)
      ((((TauCeti.weylUnit hi hj)⁻¹ : (Module.End ℚ V)ˣ) : Module.End ℚ V) v) := by
  apply IsCartanWeightVector.unit_of_conj (h := h) (ρ := ρ) hv (TauCeti.weylUnit hi hj)⁻¹
  intro j'
  simpa only [inv_inv] using weylUnit_conj_of_lie_eq_smul hT hi hj
    (lie_map_ι_eq_smul ρ (hα j')) (lie_rho_h_rho_e_j e h ρ hαneg j')

include hM hT hα hαneg in
/-- The integral Weyl element of the lattice reflects the weight of a weight vector of the
lattice. -/
theorem IsCartanWeightVector.kostantWeylRestrict {μ : κ → ℤ} {v : M}
    (hv : IsCartanWeightVector h ρ μ (v : V)) :
    IsCartanWeightVector h ρ (μ - μ c • α)
      ((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
        e h ρ M hM hi hj v : M) : V) := by
  rw [coe_kostantWeylRestrict_apply, Module.End.smul_def]
  exact IsCartanWeightVector.weylUnit e h ρ hi hj hT hα hαneg hv

include hM hT hα hαneg in
/-- The inverse of the integral Weyl element reflects the weight of a weight vector of the
lattice. -/
theorem IsCartanWeightVector.kostantWeylRestrict_symm {μ : κ → ℤ} {v : M}
    (hv : IsCartanWeightVector h ρ μ (v : V)) :
    IsCartanWeightVector h ρ (μ - μ c • α)
      (((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
        e h ρ M hM hi hj).symm v : M) : V) := by
  rw [coe_kostantWeylRestrict_symm_apply, Module.End.smul_def]
  exact IsCartanWeightVector.inv_weylUnit e h ρ hi hj hT hα hαneg hv

/-! ## Conjugation of the torus -/

section Conjugation

variable {η : Type*} (b : Module.Basis η ℤ M) (wt : η → κ → ℤ)
variable [Fintype κ] [DecidableEq κ]
variable {A : Type*} [CommRing A] [Algebra ℤ A]

include hM hT hα hαneg in
/-- *The Weyl element conjugates a torus point to the reflected torus point.* Over every
commutative ring of points,

```
n t(s) n⁻¹ = t(s_α s),
```

with $`s_{\alpha} s` the reflected point of {name}`TauCeti.weylReflectTorusPoint`. Both sides are
diagonal on the weight basis: $`n^{-1}` moves a basis vector of weight $`\mu` into the space of
weight $`s_{\alpha} \mu`, where $`t(s)` scales by $`(s_{\alpha} \mu)(s)`, and $`n` moves it back. -/
theorem kostantWeylPoints_conj_kostantTorusPoints
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V)) (s : κ → Aˣ) :
    (kostantWeylPoints e h ρ M hM hi hj A).toLinearMap * (kostantTorusPoints M b wt A s).val *
        (kostantWeylPoints e h ρ M hM hi hj A).symm.toLinearMap =
      (kostantTorusPoints M b wt A (weylReflectTorusPoint α c s)).val := by
  refine Module.Basis.ext (b.baseChange A) fun x => ?_
  have hrefl : IsCartanWeightVector h ρ (wt x - wt x c • α)
      (((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
        e h ρ M hM hi hj).symm (b x) : M) : V) :=
    IsCartanWeightVector.kostantWeylRestrict_symm e h ρ M hM hi hj hT hα hαneg (hwt x)
  have h1 : (kostantWeylPoints e h ρ M hM hi hj A).symm.toLinearMap
      ((1 : A) ⊗ₜ[ℤ] (b x : M)) =
      (1 : A) ⊗ₜ[ℤ] ((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
        e h ρ M hM hi hj).symm (b x)) := by
    rw [LinearEquiv.coe_toLinearMap, kostantWeylPoints_symm_apply_tmul]
  have h2 : (kostantTorusPoints M b wt A s).val
      ((1 : A) ⊗ₜ[ℤ] ((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
        e h ρ M hM hi hj).symm (b x))) =
      ((torusCharacter s (wt x - wt x c • α) : A) * 1) ⊗ₜ[ℤ]
        ((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
          e h ρ M hM hi hj).symm (b x)) :=
    kostantTorusPoints_tmul_of_isCartanWeightVector h ρ M b wt hwt hrefl s 1
  have h3 : (kostantWeylPoints e h ρ M hM hi hj A).toLinearMap
      (((torusCharacter s (wt x - wt x c • α) : A) * 1) ⊗ₜ[ℤ]
        ((_root_.TauCeti.UniversalEnvelopingAlgebra.kostantWeylRestrict
          e h ρ M hM hi hj).symm (b x))) =
      ((torusCharacter s (wt x - wt x c • α) : A) * 1) ⊗ₜ[ℤ] (b x : M) := by
    rw [LinearEquiv.coe_toLinearMap, kostantWeylPoints_apply_tmul, LinearEquiv.apply_symm_apply]
  rw [Module.Basis.baseChange_apply, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, h3,
    kostantTorusPoints_tmul_basis, torusCharacter_weylReflectTorusPoint]

include hM hT hα hαneg in
/-- *The Weyl element conjugates a torus point to the reflected torus point*, in the general
linear group of the points of the lattice. -/
theorem kostantWeylGL_conj_kostantTorusPoints
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V)) (s : κ → Aˣ) :
    kostantWeylGL e h ρ M hM hi hj A * kostantTorusPoints M b wt A s *
        (kostantWeylGL e h ρ M hM hi hj A)⁻¹ =
      kostantTorusPoints M b wt A (weylReflectTorusPoint α c s) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, kostantWeylGL_val, kostantWeylGL_inv_val]
  exact kostantWeylPoints_conj_kostantTorusPoints e h ρ M hM hi hj hT hα hαneg b wt hwt s

omit [DecidableEq κ] in
include hM hT hα hαneg in
/-- *The Weyl element normalises the split torus.* Conjugation by it permutes the torus points by
the reflection $`s_{\alpha}`, which is an involution, so it carries the group of torus points onto
itself. -/
theorem map_kostantTorusPoints_range_conj_kostantWeylGL
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V)) :
    Subgroup.map (MulAut.conj (kostantWeylGL e h ρ M hM hi hj A)).toMonoidHom
        (kostantTorusPoints M b wt A).range =
      (kostantTorusPoints M b wt A).range := by
  classical
  have hαc : α c = 2 := rootWeight_apply_coroot_eq_two e h ρ hT (hα c)
  have hconj : ∀ s : κ → Aˣ, kostantWeylGL e h ρ M hM hi hj A * kostantTorusPoints M b wt A s *
      (kostantWeylGL e h ρ M hM hi hj A)⁻¹ =
        kostantTorusPoints M b wt A (weylReflectTorusPoint α c s) := fun s =>
    kostantWeylGL_conj_kostantTorusPoints e h ρ M hM hi hj hT hα hαneg b wt hwt s
  ext y
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨z, ⟨s, rfl⟩, rfl⟩
    exact ⟨weylReflectTorusPoint α c s, (hconj s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨kostantTorusPoints M b wt A (weylReflectTorusPoint α c s),
      ⟨weylReflectTorusPoint α c s, rfl⟩, ?_⟩
    rw [hconj, weylReflectTorusPoint_weylReflectTorusPoint α hαc]

end Conjugation

end UniversalEnvelopingAlgebra

end TauCeti
