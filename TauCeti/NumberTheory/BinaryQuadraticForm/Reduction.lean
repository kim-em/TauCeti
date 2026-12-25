/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Modular
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root
public import TauCeti.NumberTheory.HurwitzClassNumber
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.Modular.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hurwitz class number counts classes of forms

For $`D \ne 0` the Hurwitz class number {forward_lean}`TauCeti.hurwitzClassNumber D` is _defined_ as
a weighted count of the reduced forms of discriminant $`-D`. This file proves that it is the
weighted count of the $`\operatorname{SL}(2, \mathbb{Z})`-classes of positive definite integral
binary quadratic forms of discriminant $`-D`, each class weighted by $`2 / |\operatorname{Stab}|`,
where $`\operatorname{Stab}` is the stabiliser in $`\operatorname{SL}(2, \mathbb{Z})` of any form in
the class: $`-1` acts trivially on forms, so $`|\operatorname{Stab}| / 2` is the order of the
stabiliser in $`\operatorname{PSL}(2, \mathbb{Z})`, and the weight is $`1/2` on the classes of
multiples of $`x^2 + y^2`, $`1/3` on those of multiples of $`x^2 + x y + y^2`, and $`1` on all
others.

The reduction theory is transported to the upper half-plane by the root map
{name}`TauCeti.BinaryQuadraticForm.root`, which sends $`f = a x^2 + b x y + c y^2` to the root
$`\tau = (-b + i \sqrt{D}) / (2 a)` of $`a \tau^2 + b \tau + c`, and which is injective and
$`\operatorname{SL}(2, \mathbb{Z})`-equivariant. Since $`re \tau = -b / (2 a)` and
$`|\tau|^2 = c / a`, the conditions defining a reduced form say exactly that $`\tau` lies in the
part of the fundamental domain $`\mathcal{D}` left of its boundary identifications: the points of
$`\mathcal{D}` with $`re \tau < 1/2` which, on the unit circle, have $`re \tau \le 0`. Every orbit
of $`\operatorname{SL}(2, \mathbb{Z})` on $`\mathbb{H}` meets that region in exactly one point
({name}`TauCeti.ModularGroup.exists_smul_mem_fd_left` and
{name}`TauCeti.ModularGroup.orbit_mk_injOn_fd_left`), so every class of forms contains exactly one
reduced form. The stabiliser of a form is that of its root, and for a reduced form $`f` the root
$`\tau` lies in $`\mathcal{D}`: the stabiliser has order $`4` when $`\tau = i`, that is for the
forms $`\langle a, 0, a\rangle`, order $`6` when $`\tau = \rho`, that is for the forms
$`\langle a, a, a\rangle`, and order $`2` otherwise, the corner $`\rho + 1` of $`\mathcal{D}` having
real part $`1/2`. So $`2 / |\operatorname{Stab}|` is the weight {name}`TauCeti.reducedFormWeight` of
the reduced form in the class.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.isReducedForm_iff_root_mem`: a positive definite form is
  reduced exactly when its root lies in $`\mathcal{D}`, has real part $`< 1/2`, and has real part
  $`\le 0` if it lies on the unit circle.
* {forward}`TauCeti.BinaryQuadraticForm.root_eq_I_iff` and
  {forward}`TauCeti.BinaryQuadraticForm.root_eq_ρ_iff`: the forms with root $`i` are the
  $`\langle a, 0, a\rangle`, those with root $`\rho` the $`\langle a, a, a\rangle`.
* {forward}`TauCeti.BinaryQuadraticForm.reducedFormWeight_eq_two_div_card_stabilizer`: the weight of
  a reduced form is $`2 / |\operatorname{Stab}|`.
* {forward}`TauCeti.BinaryQuadraticForm.exists_smul_isReducedForm` and
  {forward}`TauCeti.BinaryQuadraticForm.orbit_mk_injOn_isReducedForm`: every class of positive
  definite forms of discriminant $`-D` contains exactly one reduced form (Cohen, §5.3).
* {forward}`TauCeti.BinaryQuadraticForm.orbit_mk_reducedForms_bijective`: so the reduced forms of
  discriminant $`-D` are in bijection with the classes, and there are finitely many classes
  ({forward}`TauCeti.BinaryQuadraticForm.finite_orbitRel_quotient_posDef`), as many as reduced forms
  ({forward}`TauCeti.BinaryQuadraticForm.nat_card_orbitRel_quotient_posDef`).
* {forward}`TauCeti.hurwitzClassNumber_eq_finsum`: for $`D \ne 0`, $`H(D)` is the sum over the
  classes of $`2 / |\operatorname{Stab}|`.

## References

* H. Cohen, _A Course in Computational Algebraic Number Theory_, Graduate Texts in Mathematics
  138, Springer, 1993, §5.3.
* D. Zagier, _Zetafunktionen und quadratische Körper_, Springer, 1981, §8.
* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327.
-/

public section

open MulAction UpperHalfPlane
open scoped MatrixGroups Modular

namespace TauCeti

namespace BinaryQuadraticForm

variable {D : ℕ} [NeZero D]

/-- The root $`\tau` of a positive definite form $`a x^2 + b x y + c y^2` has $`|re \tau| \le 1/2`
exactly when $`|b| \le a`, as $`re \tau = -b / (2 a)`. -/
theorem abs_re_root_le_half_iff (f : posDef D) : |(root f).re| ≤ 1 / 2 ↔ |f.val.b| ≤ f.val.a := by
  have ha : (0 : ℝ) < 2 * f.val.a := by have := (mem_posDef.1 f.property).2; positivity
  rw [re_root, abs_div, abs_neg, abs_of_pos ha, div_le_iff₀ ha, one_div_mul_eq_div,
    mul_div_cancel_left₀ _ two_ne_zero]
  norm_cast

/-- The root $`\tau` of a positive definite form $`a x^2 + b x y + c y^2` has $`re \tau < 1/2`
exactly when $`-a < b`. -/
theorem re_root_lt_half_iff (f : posDef D) : (root f).re < 1 / 2 ↔ -f.val.a < f.val.b := by
  have ha : (0 : ℝ) < 2 * f.val.a := by have := (mem_posDef.1 f.property).2; positivity
  rw [re_root, div_lt_iff₀ ha, one_div_mul_eq_div, mul_div_cancel_left₀ _ two_ne_zero, neg_lt]
  norm_cast

/-- The root $`\tau` of a positive definite form $`a x^2 + b x y + c y^2` has $`re \tau \le 0`
exactly when $`0 \le b`. -/
theorem re_root_nonpos_iff (f : posDef D) : (root f).re ≤ 0 ↔ 0 ≤ f.val.b := by
  have ha : (0 : ℝ) < 2 * f.val.a := by have := (mem_posDef.1 f.property).2; positivity
  rw [re_root, div_le_iff₀ ha, zero_mul, neg_nonpos]
  norm_cast

/-- The root $`\tau` of a positive definite form $`a x^2 + b x y + c y^2` has $`|\tau|^2 \ge 1`
exactly when $`a \le c`, as $`|\tau|^2 = c / a`. -/
theorem one_le_normSq_root_iff (f : posDef D) : 1 ≤ Complex.normSq (root f) ↔ f.val.a ≤ f.val.c
    := by
  have ha : (0 : ℝ) < f.val.a := mod_cast (mem_posDef.1 f.property).2
  rw [normSq_root, one_le_div ha]
  norm_cast

/-- The root $`\tau` of a positive definite form $`a x^2 + b x y + c y^2` lies on the unit circle
exactly when $`a = c`. -/
theorem norm_root_eq_one_iff (f : posDef D) : ‖(root f : ℂ)‖ = 1 ↔ f.val.a = f.val.c := by
  have ha : (0 : ℝ) < f.val.a := mod_cast (mem_posDef.1 f.property).2
  rw [Complex.norm_def, Real.sqrt_eq_one, normSq_root, div_eq_one_iff_eq ha.ne', eq_comm]
  norm_cast

/-- *A form is reduced exactly when its root is in the left part of $`\mathcal{D}`*: the root
$`\tau = (-b + i \sqrt{D}) / (2 a)` of a positive definite form $`a x^2 + b x y + c y^2` lies in
$`\mathcal{D}`, has $`re \tau < 1/2`, and has $`re \tau \le 0` if $`|\tau| = 1`. This is the region
of {name}`TauCeti.ModularGroup.orbit_mk_injOn_fd_left` and
{name}`TauCeti.ModularGroup.exists_smul_mem_fd_left`: $`|b| \le a` is $`|re \tau| \le 1/2`,
$`a \le c` is $`|\tau| \ge 1`, and the sign conditions of a reduced form rule out the right vertical
edge and the part of the unit arc right of $`i`. -/
theorem isReducedForm_iff_root_mem (f : posDef D) :
    IsReducedForm f.val ↔
      root f ∈ 𝒟 ∧ (root f).re < 1 / 2 ∧ (‖(root f : ℂ)‖ = 1 → (root f).re ≤ 0) := by
  simp only [isReducedForm_iff, ModularGroup.fd, Set.mem_ofPred_eq, one_le_normSq_root_iff,
    abs_re_root_le_half_iff, re_root_lt_half_iff, norm_root_eq_one_iff, re_root_nonpos_iff]
  grind [(mem_posDef.1 f.property).2]

/-- The root of a positive definite form is $`i` exactly for the multiples $`\langle a, 0, a\rangle`
of $`x^2 + y^2`. -/
@[simp]
theorem root_eq_I_iff (f : posDef D) :
    root f = UpperHalfPlane.I ↔ f.val.b = 0 ∧ f.val.a = f.val.c := by
  -- `a i² + b i + c = b i + (c - a)`
  rw [eq_comm, eq_root_iff]
  convert ofReal_mul_add_eq_zero_iff UpperHalfPlane.I (m := f.val.b) (n := f.val.c - f.val.a)
    using 1
  · push_cast [coe_I, Complex.I_sq]
    ring_nf
  · norm_cast
    omega

/-- The root of a positive definite form is $`\rho = (-1 + i \sqrt{3}) / 2` exactly for the
multiples $`\langle a, a, a\rangle` of $`x^2 + x y + y^2`. -/
@[simp]
theorem root_eq_ρ_iff (f : posDef D) : root f = ρ ↔ f.val.a = f.val.b ∧ f.val.b = f.val.c := by
  -- `a ρ² + b ρ + c = (b - a) (ρ + 1) + (c - b)`, as `ρ² = -ρ - 1`
  rw [eq_comm, eq_root_iff]
  convert ofReal_mul_add_eq_zero_iff ((1 : ℝ) +ᵥ ρ) (m := f.val.b - f.val.a) (n
      := f.val.c - f.val.b)
    using 1
  · push_cast [coe_vadd_one_ρ, ρ_sq]
    ring_nf
  · norm_cast
    omega

/-- *The weight of a reduced form is $`2 / |\operatorname{Stab}|`*, for its stabiliser in
$`\operatorname{SL}(2, \mathbb{Z})`: $`1/2` for the forms $`\langle a, 0, a\rangle`, whose root is
$`i` and whose stabiliser has order $`4`, $`1/3` for the forms $`\langle a, a, a\rangle`, whose root
is {name}`ρ` and whose stabiliser has order $`6`, and $`1` for every other reduced form, whose
stabiliser is $`\pm1`. -/
theorem reducedFormWeight_eq_two_div_card_stabilizer (f : posDef D) (hf : IsReducedForm f.val) :
    reducedFormWeight f.val = 2 / Nat.card (stabilizer SL(2, ℤ) f) := by
  obtain ⟨hfd, hre, -⟩ := (isReducedForm_iff_root_mem f).1 hf
  rw [← stabilizer_root, reducedFormWeight]
  split_ifs with hI hρ
  · rw [(root_eq_I_iff f).2 hI, ModularGroup.card_stabilizer_I]
    norm_num
  · rw [(root_eq_ρ_iff f).2 hρ, ModularGroup.card_stabilizer_ρ]
    norm_num
  · rw [ModularGroup.card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ _ ?_ ?_]
    · norm_num
    · rwa [Ne, ModularGroup.orbit_mk_eq_I_iff hfd, root_eq_I_iff]
    · rw [Ne, ModularGroup.orbit_mk_eq_ρ_iff hfd, root_eq_ρ_iff, not_or]
      -- the corner `ρ + 1` has real part `1/2`
      exact ⟨hρ, fun h ↦ by norm_num [h] at hre⟩

/-- A reduced form of discriminant $`-D` is positive definite. -/
theorem mem_posDef_of_mem_reducedForms {f : BinaryQuadraticForm ℤ} (hf : f ∈ reducedForms D) :
    f ∈ posDef D := by
  obtain ⟨hd, hr⟩ := (mem_reducedForms (NeZero.ne D)).1 hf
  exact mem_posDef.2 ⟨hd, pos_of_nonneg_of_discrim_lt_zero ((abs_nonneg _).trans hr.1) <|
    (discrim_def f).symm.trans_lt <| by simp [hd, NeZero.pos]⟩

/-- *Every class contains a reduced form*: for each positive definite form {lean}`f` there is
$`\gamma \in \operatorname{SL}(2, \mathbb{Z})` with $`\gamma \cdot f` reduced. -/
theorem exists_smul_isReducedForm (f : posDef D) : ∃ γ : SL(2, ℤ), IsReducedForm (γ • f).val :=
  -- move the root of `f` into the left part of `𝒟`, and use that `root` is equivariant
  (ModularGroup.exists_smul_mem_fd_left (root f)).imp fun γ hγ ↦
    (isReducedForm_iff_root_mem _).2 <| by rwa [root_smul]

/-- *Every class contains at most one reduced form*: two reduced forms in the same
$`\operatorname{SL}(2, \mathbb{Z})`-class are equal. -/
theorem orbit_mk_injOn_isReducedForm :
    Set.InjOn (fun f : posDef D ↦ (Quotient.mk'' f : orbitRel.Quotient SL(2, ℤ) (posDef D)))
      {f | IsReducedForm f.val} := by
  intro f hf g hg h
  obtain ⟨γ, rfl⟩ := Quotient.exact' h
  -- the roots lie in the left part of `𝒟` and, as `root` is equivariant, in one orbit
  exact root_injective <| ModularGroup.orbit_mk_injOn_fd_left ((isReducedForm_iff_root_mem _).1 hf)
    ((isReducedForm_iff_root_mem _).1 hg) <| Quotient.sound' ⟨γ, (root_smul γ g).symm⟩

/-- *The reduced forms of discriminant $`-D` represent the classes*: sending a reduced form to its
$`\operatorname{SL}(2, \mathbb{Z})`-class is a bijection from {lean}`reducedForms D` onto the
classes of positive definite forms of discriminant $`-D` (Cohen, §5.3). -/
theorem orbit_mk_reducedForms_bijective :
    Function.Bijective fun f : reducedForms D ↦
      (Quotient.mk'' ⟨f, mem_posDef_of_mem_reducedForms f.property⟩ :
        orbitRel.Quotient SL(2, ℤ) (posDef D)) := by
  have hr (f : reducedForms D) : IsReducedForm f.val := ((mem_reducedForms
      (NeZero.ne D)).1 f.property).2
  -- `by exact` defers the two memberships until `h` has fixed the forms: checked first, they make
  -- the unifier solve for the forms inside `IsReducedForm`, which is slow
  refine ⟨fun f g h ↦ Subtype.ext <| Subtype.mk.inj <|
    orbit_mk_injOn_isReducedForm (by exact hr f) (by exact hr g) h, Quotient.ind fun f ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_smul_isReducedForm f
  exact ⟨⟨(γ • f).val, (mem_reducedForms (NeZero.ne D)).2 ⟨(mem_posDef.1 (γ • f).property).1, hγ⟩⟩,
    Quotient.sound' ⟨γ, rfl⟩⟩

/-- There are finitely many $`\operatorname{SL}(2, \mathbb{Z})`-classes of positive definite forms
of discriminant $`-D`. -/
instance finite_orbitRel_quotient_posDef : Finite (orbitRel.Quotient SL(2, ℤ) (posDef D)) :=
  -- the finitely many reduced forms represent them all
  .of_surjective _ orbit_mk_reducedForms_bijective.2

/-- *The number of classes of positive definite forms* of discriminant $`-D` is the number of
reduced forms of discriminant $`-D`. -/
theorem nat_card_orbitRel_quotient_posDef :
    Nat.card (orbitRel.Quotient SL(2, ℤ) (posDef D)) = (reducedForms D).card :=
  (Nat.card_eq_of_bijective _ orbit_mk_reducedForms_bijective).symm.trans
    (Nat.card_eq_finsetCard _)

end BinaryQuadraticForm

open BinaryQuadraticForm

/-- *The Hurwitz class number counts classes of forms*: for $`D \ne 0`, $`H(D)` is the number of
$`\operatorname{SL}(2, \mathbb{Z})`-classes of positive definite integral binary quadratic forms of
discriminant $`-D`, each class counted with weight $`2 / |\operatorname{Stab}|` for the stabiliser
in $`\operatorname{SL}(2, \mathbb{Z})` of any of its forms. That weight is $`1/2` on the classes of
multiples of $`x^2 + y^2`, $`1/3` on those of multiples of $`x^2 + x y + y^2`, and $`1` on all
others. The sum is finite ({name}`TauCeti.BinaryQuadraticForm.finite_orbitRel_quotient_posDef`). -/
theorem hurwitzClassNumber_eq_finsum (D : ℕ) [NeZero D] :
    hurwitzClassNumber D =
      ∑ᶠ q : orbitRel.Quotient SL(2, ℤ) (posDef D), 2 / (cardStabilizerOnOrbit q : ℚ) := by
  rw [hurwitzClassNumber_of_ne_zero (NeZero.ne D), ← Finset.sum_coe_sort,
    ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective _ orbit_mk_reducedForms_bijective fun f ↦ ?_
  rw [cardStabilizerOnOrbit_mk]
  exact reducedFormWeight_eq_two_div_card_stabilizer ⟨f, mem_posDef_of_mem_reducedForms f.property⟩
    ((mem_reducedForms (NeZero.ne D)).1 f.property).2

end TauCeti
