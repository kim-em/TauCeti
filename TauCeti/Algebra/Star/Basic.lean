/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Center
public import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import scripts.DocRoles

set_option doc.verso true

/-!
# Involution-closed absorption, proper-star annihilators, scalar commutation, and star-linearity

In any magma $`A` with an antimultiplicative involution ({name}`StarMul` on $`A`), a subset closed
under {name}`star` ({name}`StarMemClass` for $`S` in $`A`) that absorbs multiplication by ambient
elements on the left also absorbs multiplication on the right via
$`x \cdot a = \operatorname{star}(\operatorname{star}(a) \cdot \operatorname{star}(x))`, and the
double commutant of such a subset is again closed under {name}`star`. Similarly, in a star module
over $`R` with {name}`StarMul` on $`A` and {name}`IsScalarTower` for $`R`, $`A`, $`A`, applying
{name}`star` shows that scalars commute with left multiplication
($`x \cdot (c \cdot y) = c \cdot (x \cdot y)`), so {name}`SMulCommClass` for $`R`, $`A`, $`A` is
automatic.

In a star ring whose star is proper ({name}`IsProperStar`: {forward_lean}`star x * x = 0` forces
$`x = 0`), such as a C⋆-algebra, an element killed by every two-sided multiplication
$`\operatorname{star}(d) \cdot X \cdot c` vanishes. This is how entrywise identities are read off
from sesquilinear forms with coefficients in the ring, for instance for matrices over a C⋆-algebra.
Properness itself follows from a positive functional: an involution with $`t(x x^*) > 0` for every
$`x \ne 0`, for an additive $`t`, is proper.

In particular, a ring with proper star has zero left and right annihilators. These are recorded as
the instances $`\operatorname{FaithfulSMul}(R^{\mathrm{mop}}, R)` and
$`\operatorname{FaithfulSMul}(R, R)` for the actions of $`R` on itself by right and left
multiplication, which is how nondegeneracy enters the theory of double centralizers.

A star-linear (conjugate-linear) equivalence from $`V` to $`W` over $`S` (a {name}`LinearEquiv`
along {name}`starRingEnd`) is linear over any scalars $`R` acting on $`S` with trivial star
({forward}`LinearEquiv.restrictScalarsₛₗ`). For example, a conjugate-linear equivalence of complex
vector spaces is real-linear. When $`2` is invertible in such scalars, the skew-adjoint part
$`\operatorname{skewAdjointPart}(R, x)` of a skew-adjoint element $`x` is $`x` itself.

## Main results

* {forward}`StarMemClass.mul_mem_right_of_mul_mem_left`: left absorption implies right absorption on
  star-closed subsets.
* {forward}`TauCeti.image_star_range_mul_left`, {forward}`TauCeti.image_star_range_mul_right`,
  {forward}`IsSelfAdjoint.image_star_range_mul_left`,
  {forward}`IsSelfAdjoint.image_star_range_mul_right`: {name}`star` maps the left-multiplication
  range $`h \cdot A` onto $`A \cdot \operatorname{star}(h)` (and vice versa), swapping $`h \cdot A`
  and $`A \cdot h` when $`h` is self-adjoint.
* {forward}`StarMemClass.star_mem_centralizer_centralizer`: the double commutant of a star-closed
  subset is star-closed.
* {forward}`TauCeti.star_zero_of_starMul`: a multiplicative involution fixes the absorbing zero, by
  {name}`map_zero` for {name}`starMulEquiv`.
* {forward}`TauCeti.exists_left_identity_iff` and {forward}`TauCeti.exists_right_identity_iff`: in a
  magma with an antimultiplicative involution, a left (respectively, right) identity exists if and
  only if a two-sided identity exists.
* {forward}`TauCeti.isProperStar_of_forall_pos_mul_star`: an involution with a positive functional
  $`t(x x^*) > 0` is proper.
* {forward}`TauCeti.eq_zero_of_forall_star_mul_mul_eq_zero`: if {forward_lean}`star d * X * c = 0`
  for all $`c` and $`d`, then $`X = 0`.
* {forward}`TauCeti.faithfulSMul_mulOpposite_of_isProperStar`: if $`c \cdot x = c \cdot y` for all
  $`c`, then $`x = y`.
* {forward}`TauCeti.faithfulSMul_of_isProperStar`: if $`x \cdot c = y \cdot c` for all $`c`, then
  $`x = y`.
* {forward}`TauCeti.star_algebraMap`: the involution of a star module over a ring with trivial
  involution fixes the image of {name}`algebraMap`.
* {forward}`TauCeti.mul_smul_comm_of_starModule`: in a star module with a multiplicative star and a
  scalar tower, scalars commute with left multiplication, so no {name}`SMulCommClass` assumption is
  needed there.
* {forward}`TauCeti.ringInverse_add_star_ringInverse_add_mul_eq_zero_of_add_star_add_eq_zero`: in a
  commutative ring with involution, {forward_lean}`b + star b + c = 0` implies
  $`b^{-1} + \operatorname{star}(b^{-1}) + b^{-1} \operatorname{star}(b^{-1}) c = 0` for $`b^{-1}` =
  {name}`Ring.inverse` $`b`, also when $`b` is not a unit.
* {forward}`TauCeti.star_eq_div_of_star_mul_self_eq`: in a division ring with involution,
  $`\operatorname{star}(z) \cdot z = a` implies $`\operatorname{star}(z) = a / z`, also at $`z = 0`.
* {forward}`skewAdjoint.coe_skewAdjointPart_apply`: the skew-adjoint part of a skew-adjoint element
  is the element itself.
* {forward}`LinearEquiv.restrictScalarsₛₗ`: a star-linear equivalence over $`S` is $`R`-linear when
  $`R` acts on $`S` with trivial star.
* {forward}`Units.star_inv_mul_eq_of_star_mul_mul_eq`: for a unit $`x` of a monoid with an
  antimultiplicative involution, $`x^* A x = B` implies $`(x^{-1})^* B = A x`.
* {forward}`Units.star_mul_inv_mul_eq_of_star_mul_mul_eq`: if $`x^* A x = D` and $`y^* B y = D` for
  units $`x` and $`y`, then $`(x y^{-1})^* A (x y^{-1}) = B`.
* {forward}`Units.star_neg`: in a star ring, {forward_lean}`star (-u) = -star u` for a unit $`u`; in
  particular {name}`star` fixes the unit $`-1`.
* {forward}`RingEquiv.toRingHom_starRingAut`: the ring map underlying {name}`starRingAut` is
  $`\operatorname{starRingEnd}(R)`.
* {forward}`RingHom.star_comp_right`: conjugating a ring homomorphism into a star ring commutes with
  precomposition.
-/

public section

/-- A subset closed under the involution and under left multiplication by ambient elements is also
closed under right multiplication, via {lean}`x * a = star (star a * star x)`. -/
theorem StarMemClass.mul_mem_right_of_mul_mem_left {S A : Type*} [Mul A] [StarMul A]
    [SetLike S A] [StarMemClass S A] {s : S}
    (hmul : ∀ a : A, ∀ x ∈ s, a * x ∈ s) (a : A) {x : A} (hx : x ∈ s) : x * a ∈ s := by
  simpa only [star_mul, star_star] using star_mem (hmul (star a) (star x) (star_mem hx))

/-- In a magma with an antimultiplicative involution, {name}`star` maps $`h \cdot A` onto
$`A \cdot \operatorname{star}(h)`. -/
theorem TauCeti.image_star_range_mul_left {A : Type*} [Mul A] [StarMul A] (h : A) :
    star '' Set.range (fun a : A => h * a) = Set.range (fun a : A => a * star h) := by
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨star a, (star_mul h a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨h * star a, ⟨star a, rfl⟩, by rw [star_mul, star_star]⟩

/-- In a magma with an antimultiplicative involution, {name}`star` maps $`A \cdot h` onto
$`\operatorname{star}(h) \cdot A`. -/
theorem TauCeti.image_star_range_mul_right {A : Type*} [Mul A] [StarMul A] (h : A) :
    star '' Set.range (fun a : A => a * h) = Set.range (fun a : A => star h * a) := by
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨star a, (star_mul a h).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨star a * h, ⟨star a, rfl⟩, by rw [star_mul, star_star]⟩

/-- For a self-adjoint element {lean}`h`, {name}`star` maps $`h \cdot A` onto $`A \cdot h`. -/
theorem IsSelfAdjoint.image_star_range_mul_left {A : Type*} [Mul A] [StarMul A] {h : A}
    (hh : IsSelfAdjoint h) :
    star '' Set.range (fun a : A => h * a) = Set.range (fun a : A => a * h) := by
  simpa only [hh.star_eq] using TauCeti.image_star_range_mul_left h

/-- For a self-adjoint element {lean}`h`, {name}`star` maps $`A \cdot h` onto $`h \cdot A`. -/
theorem IsSelfAdjoint.image_star_range_mul_right {A : Type*} [Mul A] [StarMul A] {h : A}
    (hh : IsSelfAdjoint h) :
    star '' Set.range (fun a : A => a * h) = Set.range (fun a : A => h * a) := by
  simpa only [hh.star_eq] using TauCeti.image_star_range_mul_right h

/-- The double commutant $`s''` of a subset closed under the involution is closed under the
involution. -/
theorem StarMemClass.star_mem_centralizer_centralizer {S A : Type*} [Mul A] [StarMul A]
    [SetLike S A] [StarMemClass S A] (s : S) {x : A}
    (hx : x ∈ (s : Set A).centralizer.centralizer) :
    star x ∈ (s : Set A).centralizer.centralizer :=
  Set.star_mem_centralizer' (fun _ ha => Set.star_mem_centralizer' (fun _ => star_mem) ha) hx

namespace TauCeti

/-- A multiplicative involution fixes the absorbing zero without an additive star assumption. -/
@[simp]
theorem star_zero_of_starMul {A : Type*} [MulZeroClass A] [StarMul A] : star (0 : A) = 0 := by
  apply MulOpposite.op_injective
  simpa only [starMulEquiv_apply, MulOpposite.op_zero] using
    map_zero (starMulEquiv : A ≃* Aᵐᵒᵖ)

/-- In a magma with an antimultiplicative involution, a left identity exists if and only if a
two-sided identity exists. -/
theorem exists_left_identity_iff {A : Type*} [Mul A] [StarMul A] :
    (∃ e : A, ∀ b : A, e * b = b) ↔ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b := by
  refine ⟨?_, fun ⟨e, he⟩ ↦ ⟨e, fun b ↦ (he b).1⟩⟩
  rintro ⟨e, hleft⟩
  have hright (b : A) : b * star e = b := by
    simpa only [star_mul, star_star] using congrArg star (hleft (star b))
  have heStar : e = star e := (hright e).symm.trans (hleft (star e))
  exact ⟨e, fun b ↦ ⟨hleft b, heStar ▸ hright b⟩⟩

/-- In a magma with an antimultiplicative involution, a right identity exists if and only if a
two-sided identity exists. -/
theorem exists_right_identity_iff {A : Type*} [Mul A] [StarMul A] :
    (∃ e : A, ∀ b : A, b * e = b) ↔ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨e, fun b ↦ (he b).2⟩⟩
  obtain ⟨e', he'⟩ := (exists_left_identity_iff (A := Aᵐᵒᵖ)).mp
    ⟨MulOpposite.op e, fun b ↦ MulOpposite.unop_injective (by simpa using he b.unop)⟩
  exact ⟨e'.unop, fun b ↦
    ⟨by simpa using congrArg MulOpposite.unop (he' (MulOpposite.op b)).2,
      by simpa using congrArg MulOpposite.unop (he' (MulOpposite.op b)).1⟩⟩

/-- An involution with $`t(x x^*) > 0` for every $`x \ne 0`, for some additive map {lean}`t` to a
preorder, is proper. -/
theorem isProperStar_of_forall_pos_mul_star {R M : Type*} [NonUnitalSemiring R] [StarRing R]
    [AddMonoid M] [Preorder M] (t : R →+ M) (h : ∀ x : R, x ≠ 0 → 0 < t (x * star x)) :
    IsProperStar R where
  eq_zero_of_star_mul_self_eq_zero {x} hx := by
    by_contra hx0
    have := h (star x) (star_ne_zero.mpr hx0)
    rw [star_star, hx, map_zero] at this
    exact lt_irrefl _ this

variable {R : Type*} [NonUnitalSemiring R] [StarRing R] [IsProperStar R]

/-- In a star ring with proper star, an element annihilated by every two-sided multiplication
vanishes. -/
theorem eq_zero_of_forall_star_mul_mul_eq_zero {X : R} (h : ∀ c d : R, star d * X * c = 0) :
    X = 0 := by
  have h' : star (X * star X) * (X * star X) = 0 := by
    simpa [star_mul, mul_assoc] using h (star X) (X * star X)
  exact mul_star_self_eq_zero.mp (star_mul_self_eq_zero.mp h')

section Ring

variable {R : Type*} [NonUnitalRing R]

/-- In a ring with proper star, an element $`x` with $`c \cdot x = 0` for every $`c` vanishes:
the action of $`R^{mop}` on {lean}`R` by right multiplication is faithful. -/
instance faithfulSMul_mulOpposite_of_isProperStar [Star R] [IsProperStar R] :
    FaithfulSMul Rᵐᵒᵖ R where
  eq_of_smul_eq_smul {x y} h := MulOpposite.unop_injective <| sub_eq_zero.mp <|
    star_mul_self_eq_zero.mp <| by
      simpa [mul_sub, sub_eq_zero, MulOpposite.smul_eq_mul_unop] using h (star (x.unop - y.unop))

/-- In a ring with proper involutive star, an element $`x` with $`x \cdot c = 0` for every $`c`
vanishes: the action of {lean}`R` on itself by left multiplication is faithful. -/
instance faithfulSMul_of_isProperStar [InvolutiveStar R] [IsProperStar R] :
    FaithfulSMul R R where
  eq_of_smul_eq_smul {x y} h := by
    have h' : star (star (x - y)) * star (x - y) = 0 := by
      simpa [sub_mul, sub_eq_zero] using h (star (x - y))
    have hs : star (x - y) = 0 := star_mul_self_eq_zero.mp h'
    exact sub_eq_zero.mp (star_mul_self_eq_zero.mp (by rw [hs, zero_mul]))

end Ring

end TauCeti

namespace TauCeti

variable {R A : Type*} [Star R] [Mul A] [StarMul A] [SMul R A] [StarModule R A]
  [IsScalarTower R A A]

/-- *Scalars commute with left multiplication in a star module.* If {lean}`A` has a multiplicative
star ({lean}`StarMul A`) and is a star module over {lean}`R` with {lean}`IsScalarTower R A A`, then
$`x \cdot (c \cdot y) = c \cdot (x \cdot y)`. In particular {lean}`SMulCommClass R A A` is
automatic. -/
theorem mul_smul_comm_of_starModule (c : R) (x y : A) : x * (c • y) = c • (x * y) := by
  -- apply `star`, which turns the goal into the identity `(star c • star y) * star x =
  -- star c • (star y * star x)`, an instance of `IsScalarTower R A A`
  apply star_injective
  rw [star_mul, star_smul, smul_mul_assoc, star_smul, star_mul]

end TauCeti

namespace TauCeti

/-- The involution fixes the image of a ring with trivial involution. -/
@[simp]
theorem star_algebraMap {F E : Type*} [CommSemiring F] [StarMul F] [TrivialStar F] [Semiring E]
    [StarMul E] [Algebra F E] [StarModule F E] (r : F) :
    star (algebraMap F E r) = algebraMap F E r := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]

/-- Admissibility for the scalar equation {lean}`a + star a + a * star a * d = 0` is preserved by
conjugating the parameter. -/
theorem add_star_add_mul_eq_zero_star {R : Type*} [CommSemiring R] [StarRing R]
    {a d : R} (ha : a + star a + a * star a * d = 0) :
    star a + star (star a) + star a * star (star a) * d = 0 := by
  rw [star_star, add_comm (star a), mul_comm (star a), ha]

/-- Two parameters admissible for a star-fixed scalar {lean}`d` compose to the admissible parameter
$`a + b + a \cdot b \cdot d`. -/
theorem add_star_add_mul_eq_zero_add_add_mul {R : Type*} [CommSemiring R] [StarRing R]
    {a b d : R} (hd : star d = d) (ha : a + star a + a * star a * d = 0)
    (hb : b + star b + b * star b * d = 0) :
    let c := a + b + a * b * d
    c + star c + c * star c * d = 0 := by
  dsimp only
  simp only [star_add, star_mul, hd]
  calc
    _ = (1 + (b + star b) * d + b * star b * d ^ 2) *
        (a + star a + a * star a * d) + (b + star b + b * star b * d) := by ring
    _ = 0 := by rw [ha, hb, mul_zero, add_zero]

/-- The reflection parameter $`-(2 / d)` is admissible for every star-fixed scalar {lean}`d`,
including $`d = 0` and characteristic two. -/
theorem neg_two_div_add_star_add_mul_eq_zero {K : Type*} [Field K] [StarRing K]
    {d : K} (hd : star d = d) :
    let a := -(2 / d)
    a + star a + a * star a * d = 0 := by
  dsimp only
  simp only [star_neg, star_div₀, star_ofNat, hd]
  by_cases h : d = 0
  · simp [h]
  · simp only [div_eq_mul_inv]
    calc
      _ = (4 * (d⁻¹ * d) - 4) * d⁻¹ := by ring
      _ = 0 := by rw [inv_mul_cancel₀ h]; ring

/-- *Inverting a solution of {lean}`b + star b + c = 0`.* In a commutative ring with involution, if
{lean}`b + star b + c = 0`, then
$`b^{-1} + \operatorname{star}(b^{-1}) + b^{-1} \cdot \operatorname{star}(b^{-1}) \cdot c = 0` for
the inverse $`b^{-1}` = {name}`Ring.inverse` $`b`; this also holds when {lean}`b` is not a unit,
where {lean}`Ring.inverse b = 0`. For $`c = \langle v, v\rangle` the value of a Hermitian form, it
says that $`b^{-1}` is an admissible parameter for a unitary transvection along $`v`. -/
theorem ringInverse_add_star_ringInverse_add_mul_eq_zero_of_add_star_add_eq_zero {R : Type*}
    [CommRing R] [StarRing R] {b c : R} (h : b + star b + c = 0) :
    Ring.inverse b + star (Ring.inverse b) + Ring.inverse b * star (Ring.inverse b) * c = 0 := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [Ring.inverse_unit, ← Units.coe_star_inv]
    rw [← Units.coe_star] at h
    linear_combination (↑u⁻¹ * ↑(star u)⁻¹ : R) * h - (↑(star u)⁻¹ : R) * u.inv_mul -
      (↑u⁻¹ : R) * (star u).inv_mul
  · simp [Ring.inverse_non_unit b hb]

/-- In a division ring with involution, if {lean}`star z * z = a`, then {lean}`star z = a / z`; this
also holds at $`z = 0`, where $`a / z = 0`. -/
theorem star_eq_div_of_star_mul_self_eq {K : Type*} [DivisionRing K] [StarRing K] {z a : K}
    (h : star z * z = a) : star z = a / z := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [star_zero, div_zero]
  · rw [eq_div_iff h0, h]

end TauCeti

/-- If $`2` is invertible in a ring of scalars, the skew-adjoint part of a skew-adjoint element is
the element itself: the skew-adjoint analogue of {name}`IsSelfAdjoint.coe_selfAdjointPart_apply`. -/
theorem skewAdjoint.coe_skewAdjointPart_apply (R : Type*) {A : Type*} [Semiring R] [StarMul R]
    [TrivialStar R] [Invertible (2 : R)] [AddCommGroup A] [Module R A] [StarAddMonoid A]
    [StarModule R A] {x : A} (hx : x ∈ skewAdjoint A) : (skewAdjointPart R x : A) = x :=
  congrArg Subtype.val (LinearMap.congr_fun (skewAdjointPart_comp_subtype_skewAdjoint R) ⟨x, hx⟩)

namespace LinearEquiv

variable (R : Type*) {S V W : Type*} [Semiring R] [Star R] [TrivialStar R] [CommSemiring S]
  [StarRing S] [SMul R S] [StarModule R S] [AddCommMonoid V] [Module R V] [Module S V]
  [IsScalarTower R S V] [AddCommMonoid W] [Module R W] [Module S W] [IsScalarTower R S W]

/-- A star-linear (conjugate-linear) equivalence over {lean}`S` is linear over any scalars {lean}`R`
with trivial star that act on {lean}`S`, {lean}`V` and {lean}`W` through scalar towers $`R \to S`:
the star of {lean}`S` fixes the images $`r \cdot 1` of these scalars. For example, a
conjugate-linear equivalence of complex vector spaces is real-linear. -/
def restrictScalarsₛₗ (f : V ≃ₗ⋆[S] W) : V ≃ₗ[R] W where
  toFun := f
  invFun := f.symm
  map_add' := map_add f
  -- `r • x = (r • 1 : S) • x`, and the star of `S` fixes `r • 1`.
  map_smul' r x := by simpa [starRingEnd_apply] using f.map_smulₛₗ (r • (1 : S)) x
  left_inv := f.left_inv
  right_inv := f.right_inv

@[simp]
theorem coe_restrictScalarsₛₗ (f : V ≃ₗ⋆[S] W) : ⇑(f.restrictScalarsₛₗ R) = f :=
  (rfl)

@[simp]
theorem restrictScalarsₛₗ_symm (f : V ≃ₗ⋆[S] W) :
    (f.restrictScalarsₛₗ R).symm = f.symm.restrictScalarsₛₗ R :=
  (rfl)

end LinearEquiv

namespace Units

/-- An equation $`x^* A x = B` for a unit {lean}`x` of a monoid with an antimultiplicative
involution gives $`(x^{-1})^* B = A x`, by multiplying by $`(x^{-1})^*` on the left. For matrices
this turns a frame equation $`x^* J x = B` into $`(x^{-1})^* B = J x`. -/
theorem star_inv_mul_eq_of_star_mul_mul_eq {R : Type*} [Monoid R] [StarMul R] {x : Rˣ}
    {A B : R} (h : star (x : R) * A * x = B) : star (↑x⁻¹ : R) * B = A * x := by
  simp [← h, ← mul_assoc, ← star_mul]

/-- If $`x^* A x = D` and $`y^* B y = D` for units {lean}`x` and {lean}`y` of a monoid with an
antimultiplicative involution, then $`(x y^{-1})^* A (x y^{-1}) = B`. For matrices, two frames
carrying {lean}`A` and {lean}`B` to the same {lean}`D` give a congruence from {lean}`A` to
{lean}`B`. -/
theorem star_mul_inv_mul_eq_of_star_mul_mul_eq {R : Type*} [Monoid R] [StarMul R] {x y : Rˣ}
    {A B D : R} (hx : star (x : R) * A * x = D) (hy : star (y : R) * B * y = D) :
    star (↑(x * y⁻¹) : R) * A * ↑(x * y⁻¹) = B := by
  calc _ = star (↑y⁻¹ : R) * (star ↑x * A * ↑x) * ↑y⁻¹ := by
        simp only [Units.val_mul, star_mul, mul_assoc]
    _ = B := by rw [hx, star_inv_mul_eq_of_star_mul_mul_eq hy, Units.mul_inv_cancel_right]

variable {R : Type*} [Ring R] [StarRing R]

/-- The star of the negation of a unit of a star ring is the negation of its star. -/
@[simp]
theorem star_neg (u : Rˣ) : star (-u) = -star u :=
  Units.ext (_root_.star_neg (u : R))

end Units

namespace RingEquiv

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- The ring map underlying the star ring automorphism {name}`starRingAut` is {lean}`starRingEnd R`.
-/
@[simp]
theorem toRingHom_starRingAut : ((starRingAut : R ≃+* R) : R →+* R) = starRingEnd R :=
  rfl

end RingEquiv

namespace RingHom

variable {R S T : Type*} [CommSemiring R] [StarRing R] [NonAssocSemiring S] [NonAssocSemiring T]

/-- Conjugating a ring homomorphism precomposed with {lean}`f` is precomposing its conjugate with
{lean}`f`: $`\operatorname{conj} \circ (\psi \circ f) = (\operatorname{conj} \circ \psi) \circ f`.
-/
theorem star_comp_right (ψ : S →+* R) (f : T →+* S) : star (ψ.comp f) = (star ψ).comp f :=
  (rfl)

end RingHom
