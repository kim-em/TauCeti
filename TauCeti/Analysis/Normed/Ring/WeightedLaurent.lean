/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The free Banach ring on a unit of prescribed norm

Let $`A` be a seminormed commutative ring and $`r > 0`. The weighted sum norm
$`\|\sum_n a_n T^n\| = \sum_n \|a_n\| r^n` on the Laurent polynomials $`A[T;T^{-1}]` is a ring
seminorm ({forward}`TauCeti.laurentSumSeminorm`), because the weight $`n \mapsto r^n` is
multiplicative on $`\mathbb{Z}`. The completion $`A((T))_r`, which is
{forward}`TauCeti.WeightedLaurentCompletion` of $`A` and $`r`, for this norm is a complete normed
commutative ring in which the Laurent polynomials are dense. Its structure map
{forward}`TauCeti.WeightedLaurentCompletion.C`, $`A \to A((T))_r`, preserves norms, so it embeds
$`A` isometrically when $`A` is normed;
{forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` is a unit, and the monomial $`a T^n` has
norm $`\|a\| r^n`. For $`r = 1/2` this is the ring
$`A((T))_{1/2}` that Scholze uses to make every Banach ring analytic up to an arc-cover: for
$`r < 1`, {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` is a topologically nilpotent
unit.

When $`\|1\| \le 1` in $`A`, the ring $`A((T))_r` is the free complete normed ring over $`A` on a
unit {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` with $`\|T\| \le r` and
$`\|T^{-1}\| \le r^{-1}`: a contractive ring map $`g : A \to B` to a complete normed commutative
ring and a unit $`u` of $`B` with $`\|u\| \le r` and $`\|u^{-1}\| \le r^{-1}` extend uniquely to a
continuous ring map {forward}`TauCeti.WeightedLaurentCompletion.lift` applied to $`g` and $`u`
sending {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` to $`u`, and that map is
contractive. The two bounds on $`u` are needed: every contractive ring map out of $`A((T))_r` sends
{forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` to such a unit when $`\|1\| \le 1` in
$`A`. Unlike the supremum of the $`\|a_n\| r^n`, the sum norm is submultiplicative over archimedean
$`A` as well; for $`A = \mathbb{C}` and $`r = 1/2`, the element $`1 + 2T` has supremum norm $`1`
while its square $`1 + 4T + 4T^2` has supremum norm $`2`.

## Main definitions

* {forward}`TauCeti.laurentSumSeminorm` of $`A` and $`r`: the ring seminorm
  $`\sum_n a_n T^n \mapsto \sum_n \|a_n\| r^n` on $`A[T;T^{-1}]`.
* {forward}`TauCeti.WeightedLaurentPolynomial` of $`A` and $`r`: the Laurent polynomials with this
  seminorm, and {forward}`TauCeti.WeightedLaurentPolynomial.ofLaurent` the identification with
  $`A[T;T^{-1}]`.
* {forward}`TauCeti.WeightedLaurentCompletion` of $`A` and $`r`: the completion $`A((T))_r`, and
  {forward}`TauCeti.WeightedLaurentCompletion.ofLaurentPolynomial` the dense ring map from
  $`A[T;T^{-1}]`.
* {forward}`TauCeti.WeightedLaurentCompletion.C` and {forward}`TauCeti.WeightedLaurentCompletion.T`:
  the structure map and the unit {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T`;
  {forward (full := TauCeti.WeightedLaurentCompletion.C)}`C` is the {name}`algebraMap` of the
  $`A`-algebra $`A((T))_r` ({forward}`TauCeti.WeightedLaurentCompletion.algebraMap_eq`).
* {forward}`TauCeti.WeightedLaurentCompletion.lift`: the universal contractive ring map out of
  $`A((T))_r`.
* {forward}`TauCeti.WeightedLaurentCompletion.map`: the functoriality in contractive maps
  $`A \to B`.

## Main results

* {forward}`TauCeti.WeightedLaurentCompletion.norm_C_mul_T_zpow`: $`\|a T^n\| = \|a\| r^n`; in
  particular {forward (full := TauCeti.WeightedLaurentCompletion.C)}`C` is an isometry
  ({forward}`TauCeti.WeightedLaurentCompletion.norm_C`).
* {forward}`TauCeti.WeightedLaurentCompletion.norm_T` and
  {forward}`TauCeti.WeightedLaurentCompletion.norm_T_inv`: if $`\|1\| = 1` in $`A`, then
  $`\|T\| = r` and $`\|T^{-1}\| = r^{-1}`.
* {forward}`TauCeti.WeightedLaurentCompletion.isTopologicallyNilpotent_T`: for $`r < 1` the unit
  {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` is topologically nilpotent.
* {forward}`TauCeti.WeightedLaurentCompletion.ringHom_ext`: continuous ring maps out of $`A((T))_r`
  agreeing on $`A` and on {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T` are equal.
* {forward}`TauCeti.WeightedLaurentCompletion.lift_C`,
  {forward}`TauCeti.WeightedLaurentCompletion.lift_T`,
  {forward}`TauCeti.WeightedLaurentCompletion.norm_lift_le` and
  {forward}`TauCeti.WeightedLaurentCompletion.eq_lift`: the universal property;
  {forward}`TauCeti.WeightedLaurentCompletion.lift_T_zpow` and
  {forward}`TauCeti.WeightedLaurentCompletion.lift_T_inv` evaluate
  {forward (full := TauCeti.WeightedLaurentCompletion.lift)}`lift` on $`T^n` and $`T^{-1}`.
* {forward}`TauCeti.WeightedLaurentCompletion.norm_apply_T_le`,
  {forward}`TauCeti.WeightedLaurentCompletion.norm_apply_T_inv_le` and
  {forward}`TauCeti.WeightedLaurentCompletion.norm_apply_T_zpow_le`: conversely, if $`\|1\| \le 1`
  in $`A`, a contractive ring map sends {forward (full := TauCeti.WeightedLaurentCompletion.T)}`T`
  to a unit $`u` with $`\|u\| \le r` and $`\|u^{-1}\| \le r^{-1}`, and more generally $`T^n` to an
  element of norm at most $`r^n`.
* {forward}`TauCeti.WeightedLaurentCompletion.map_id`,
  {forward}`TauCeti.WeightedLaurentCompletion.map_comp` and
  {forward}`TauCeti.WeightedLaurentCompletion.map_eq_lift`: functoriality, and its description
  through the universal property.
* {forward}`TauCeti.WeightedLaurentCompletion.isBounded_C`,
  {forward}`TauCeti.WeightedLaurentCompletion.isBounded_map`: the structure map and the
  functoriality maps are bounded ring maps.

## References

* P. Scholze, _Berkovich motives_, preprint, 2024, Example 3.4,
  {url}`https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf`.
-/

public section

open scoped LaurentPolynomial
open Filter Topology UniformSpace

namespace TauCeti

section Seminorm

variable (A : Type*) [SeminormedCommRing A] (r : ℝ) [Fact (0 < r)]

/-- The weighted sum $`\sum_n \|a_n\| r^n` of the norms of the coefficients of a Laurent polynomial.
-/
private noncomputable def sumNorm (f : A[T;T⁻¹]) : ℝ :=
  ∑ n ∈ f.coeff.support, ‖f.coeff n‖ * r ^ n

variable {A r}

omit [Fact (0 < r)] in
private theorem sumNorm_eq_sum_of_support_subset (f : A[T;T⁻¹]) {s : Finset ℤ}
    (hs : f.coeff.support ⊆ s) : sumNorm A r f = ∑ n ∈ s, ‖f.coeff n‖ * r ^ n :=
  Finset.sum_subset hs fun n _ hn ↦ by rw [Finsupp.notMem_support_iff.1 hn, norm_zero, zero_mul]

omit [Fact (0 < r)] in
private theorem sumNorm_single (n : ℤ) (a : A) :
    sumNorm A r (AddMonoidAlgebra.single n a) = ‖a‖ * r ^ n := by
  classical
  rw [sumNorm_eq_sum_of_support_subset (AddMonoidAlgebra.single n a) (s := {n})
    (by rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset),
    Finset.sum_singleton,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private theorem sumNorm_add_le (f g : A[T;T⁻¹]) :
    sumNorm A r (f + g) ≤ sumNorm A r f + sumNorm A r g := by
  classical
  rw [sumNorm_eq_sum_of_support_subset (f + g) Finsupp.support_add,
    sumNorm_eq_sum_of_support_subset f Finset.subset_union_left,
    sumNorm_eq_sum_of_support_subset g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_pos Fact.out n).le

private theorem sumNorm_mul_le (f g : A[T;T⁻¹]) :
    sumNorm A r (f * g) ≤ sumNorm A r f * sumNorm A r g := by
  have h0 : sumNorm A r 0 ≤ 0 := by simp [sumNorm]
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum]
  conv_rhs => rw [sumNorm, sumNorm, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive _ h0 sumNorm_add_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (Finset.le_sum_of_subadditive _ h0 sumNorm_add_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
  rw [sumNorm_single, zpow_add₀ (Fact.out : 0 < r).ne', mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (mul_pos (zpow_pos Fact.out m) (zpow_pos Fact.out n)).le

variable (A r)

/-- *The weighted sum seminorm* $`\sum_n a_n T^n \mapsto \sum_n \|a_n\| r^n` on the Laurent
polynomials over a seminormed commutative ring, for a radius $`r > 0`. It is submultiplicative
because $`r^n` is multiplicative in $`n \in \mathbb{Z}`. -/
noncomputable def laurentSumSeminorm : RingSeminorm A[T;T⁻¹] where
  toFun := sumNorm A r
  map_zero' := by simp [sumNorm]
  add_le' := sumNorm_add_le
  neg' f := by simp [sumNorm]
  mul_le' := sumNorm_mul_le

variable {A r}

/-- The defining formula of {name}`TauCeti.laurentSumSeminorm`. -/
theorem laurentSumSeminorm_apply (f : A[T;T⁻¹]) :
    laurentSumSeminorm A r f = ∑ n ∈ f.coeff.support, ‖f.coeff n‖ * r ^ n :=
  (rfl)

/-- The weighted sum seminorm is the weighted sum over any finite set containing the support. -/
theorem laurentSumSeminorm_eq_sum_of_support_subset (f : A[T;T⁻¹]) {s : Finset ℤ}
    (hs : f.coeff.support ⊆ s) : laurentSumSeminorm A r f = ∑ n ∈ s, ‖f.coeff n‖ * r ^ n :=
  sumNorm_eq_sum_of_support_subset f hs

/-- The monomial $`a T^n` has weighted sum seminorm $`\|a\| r^n`. -/
@[simp]
theorem laurentSumSeminorm_C_mul_T (a : A) (n : ℤ) :
    laurentSumSeminorm A r (LaurentPolynomial.C a * LaurentPolynomial.T n) = ‖a‖ * r ^ n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact sumNorm_single n a

/-- A constant has weighted sum seminorm equal to its norm. -/
@[simp]
theorem laurentSumSeminorm_C (a : A) : laurentSumSeminorm A r (LaurentPolynomial.C a) = ‖a‖ := by
  simpa using laurentSumSeminorm_C_mul_T (r := r) a 0

/-- An additive map out of {lean}`A[T;T⁻¹]` that is bounded by $`\|a\| r^n` on each monomial
$`a T^n` is bounded by the weighted sum seminorm. -/
theorem norm_le_laurentSumSeminorm {E F : Type*} [SeminormedAddCommGroup E]
    [FunLike F A[T;T⁻¹] E] [AddMonoidHomClass F A[T;T⁻¹] E] (φ : F)
    (hφ : ∀ (a : A) (n : ℤ), ‖φ (LaurentPolynomial.C a * LaurentPolynomial.T n)‖ ≤ ‖a‖ * r ^ n)
    (f : A[T;T⁻¹]) : ‖φ f‖ ≤ laurentSumSeminorm A r f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum, laurentSumSeminorm_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [LaurentPolynomial.single_eq_C_mul_T]
  exact hφ _ n

/-- *Evaluation is bounded by the weighted sum seminorm.* If $`g : A \to B` is contractive and
{lean}`u` is a unit of {lean}`B` with $`\|u\| \le r` and $`\|u^{-1}\| \le r^{-1}`, evaluating a
Laurent polynomial along {lean}`g` at {lean}`u` does not increase the weighted sum seminorm. -/
theorem norm_eval₂_le_laurentSumSeminorm {B : Type*} [SeminormedCommRing B] {g : A →+* B}
    (hg : ∀ a, ‖g a‖ ≤ ‖a‖) {u : Bˣ} (hu : ‖(u : B)‖ ≤ r) (hu' : ‖((u⁻¹ : Bˣ) : B)‖ ≤ r⁻¹)
    (f : A[T;T⁻¹]) : ‖LaurentPolynomial.eval₂ g u f‖ ≤ laurentSumSeminorm A r f := by
  refine norm_le_laurentSumSeminorm _ (fun a n ↦ ?_) f
  rw [LaurentPolynomial.eval₂_C_mul_T]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hg a
  · exact (norm_mul_le _ _).trans (mul_le_mul (hg a) (Units.norm_zpow_le hu hu' hn)
      (norm_nonneg _) (norm_nonneg a))

/-- A contractive ring map $`g : A \to B` induces a map of Laurent polynomials that does not
increase the weighted sum seminorm. -/
theorem laurentSumSeminorm_mapRingHom_le {B : Type*} [SeminormedCommRing B] {g : A →+* B}
    (hg : ∀ a, ‖g a‖ ≤ ‖a‖) (f : A[T;T⁻¹]) :
    laurentSumSeminorm B r (AddMonoidAlgebra.mapRingHom ℤ g f) ≤ laurentSumSeminorm A r f := by
  have hs : (AddMonoidAlgebra.mapRingHom ℤ g f).coeff.support ⊆ f.coeff.support := fun n hn ↦ by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom] at hn
    exact Finsupp.mem_support_iff.2 fun h ↦ hn (by rw [h, map_zero])
  rw [laurentSumSeminorm_eq_sum_of_support_subset _ hs, laurentSumSeminorm_apply]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact mul_le_mul_of_nonneg_right (hg _) (zpow_pos Fact.out n).le

end Seminorm

section Polynomial

/-- The Laurent polynomials over {lean}`A` equipped with the weighted sum norm
$`\|\sum_n a_n T^n\| = \sum_n \|a_n\| r^n` ({name}`TauCeti.laurentSumSeminorm`), a seminormed
commutative ring for $`r > 0`. Its completion is {forward}`TauCeti.WeightedLaurentCompletion` of
$`A` and $`r`. -/
@[ext]
structure WeightedLaurentPolynomial (A : Type*) [SeminormedCommRing A] (r : ℝ) where
  /-- Regard a Laurent polynomial as an element of {lean}`TauCeti.WeightedLaurentPolynomial A r`. -/
  ofLaurent ::
  /-- The underlying Laurent polynomial. -/
  toLaurent : A[T;T⁻¹]

namespace WeightedLaurentPolynomial

variable (A : Type*) [SeminormedCommRing A] (r : ℝ)

/-- The ring structure of the Laurent polynomials. -/
noncomputable instance : CommRing (WeightedLaurentPolynomial A r) :=
  Equiv.commRing { toFun := toLaurent, invFun := ofLaurent }

/-- The ring isomorphism between {lean}`TauCeti.WeightedLaurentPolynomial A r` and the Laurent
polynomials. -/
noncomputable def equiv : WeightedLaurentPolynomial A r ≃+* A[T;T⁻¹] where
  toFun := toLaurent
  invFun := ofLaurent
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The weighted sum seminorm $`\|\sum_n a_n T^n\| = \sum_n \|a_n\| r^n`, for $`r > 0`. -/
noncomputable instance [Fact (0 < r)] : SeminormedCommRing (WeightedLaurentPolynomial A r) :=
  letI := (laurentSumSeminorm A r).toSeminormedRing
  { SeminormedRing.induced (WeightedLaurentPolynomial A r) A[T;T⁻¹] (equiv A r) with
    mul_comm := mul_comm }

/-- The {lean}`A`-algebra structure of the Laurent polynomials. -/
noncomputable instance : Algebra A (WeightedLaurentPolynomial A r) :=
  Equiv.algebra A { toFun := toLaurent, invFun := ofLaurent }

/-- Scalar multiplication by $`a : A` is multiplication by the constant $`a`, hence uniformly
continuous for the weighted sum norm. -/
instance [Fact (0 < r)] : UniformContinuousConstSMul A (WeightedLaurentPolynomial A r) :=
  ⟨fun a ↦ by
    simp only [Algebra.smul_def]
    exact uniformContinuous_const_smul (algebraMap A (WeightedLaurentPolynomial A r) a)⟩

variable {A r}

/-- {name}`toLaurent` is a left inverse of {name}`ofLaurent`. -/
@[simp]
theorem toLaurent_ofLaurent (f : A[T;T⁻¹]) :
    (ofLaurent f : WeightedLaurentPolynomial A r).toLaurent = f :=
  rfl

/-- {name}`ofLaurent` is a left inverse of {name}`toLaurent`. -/
@[simp]
theorem ofLaurent_toLaurent (x : WeightedLaurentPolynomial A r) : ofLaurent x.toLaurent = x :=
  rfl

/-- {name}`toLaurent` preserves $`0`. -/
@[simp]
theorem toLaurent_zero : (0 : WeightedLaurentPolynomial A r).toLaurent = 0 :=
  rfl

/-- {name}`toLaurent` preserves $`1`. -/
@[simp]
theorem toLaurent_one : (1 : WeightedLaurentPolynomial A r).toLaurent = 1 :=
  rfl

/-- {name}`toLaurent` preserves addition. -/
@[simp]
theorem toLaurent_add (x y : WeightedLaurentPolynomial A r) :
    (x + y).toLaurent = x.toLaurent + y.toLaurent :=
  rfl

/-- {name}`toLaurent` preserves multiplication. -/
@[simp]
theorem toLaurent_mul (x y : WeightedLaurentPolynomial A r) :
    (x * y).toLaurent = x.toLaurent * y.toLaurent :=
  rfl

/-- {name}`toLaurent` preserves negation. -/
@[simp]
theorem toLaurent_neg (x : WeightedLaurentPolynomial A r) : (-x).toLaurent = -x.toLaurent :=
  rfl

/-- {name}`toLaurent` preserves subtraction. -/
@[simp]
theorem toLaurent_sub (x y : WeightedLaurentPolynomial A r) :
    (x - y).toLaurent = x.toLaurent - y.toLaurent :=
  rfl

/-- {name}`ofLaurent` preserves $`0`. -/
@[simp]
theorem ofLaurent_zero : (ofLaurent 0 : WeightedLaurentPolynomial A r) = 0 :=
  rfl

/-- {name}`ofLaurent` preserves $`1`. -/
@[simp]
theorem ofLaurent_one : (ofLaurent 1 : WeightedLaurentPolynomial A r) = 1 :=
  rfl

/-- {name}`ofLaurent` preserves addition. -/
@[simp]
theorem ofLaurent_add (f g : A[T;T⁻¹]) :
    (ofLaurent (f + g) : WeightedLaurentPolynomial A r) = ofLaurent f + ofLaurent g :=
  rfl

/-- {name}`ofLaurent` preserves multiplication. -/
@[simp]
theorem ofLaurent_mul (f g : A[T;T⁻¹]) :
    (ofLaurent (f * g) : WeightedLaurentPolynomial A r) = ofLaurent f * ofLaurent g :=
  rfl

/-- {name}`ofLaurent` preserves negation. -/
@[simp]
theorem ofLaurent_neg (f : A[T;T⁻¹]) :
    (ofLaurent (-f) : WeightedLaurentPolynomial A r) = -ofLaurent f :=
  rfl

/-- {name}`ofLaurent` preserves subtraction. -/
@[simp]
theorem ofLaurent_sub (f g : A[T;T⁻¹]) :
    (ofLaurent (f - g) : WeightedLaurentPolynomial A r) = ofLaurent f - ofLaurent g :=
  rfl

/-- The algebra map of the Laurent polynomials is the constant polynomial map. -/
@[simp]
theorem toLaurent_algebraMap (a : A) :
    (algebraMap A (WeightedLaurentPolynomial A r) a).toLaurent = LaurentPolynomial.C a :=
  rfl

/-- {name}`TauCeti.WeightedLaurentPolynomial.equiv` is the underlying Laurent polynomial. -/
@[simp]
theorem equiv_apply (x : WeightedLaurentPolynomial A r) : equiv A r x = x.toLaurent :=
  (rfl)

/-- The inverse of {name}`TauCeti.WeightedLaurentPolynomial.equiv` is {name}`ofLaurent`. -/
@[simp]
theorem equiv_symm_apply (f : A[T;T⁻¹]) :
    (equiv A r).symm f = (ofLaurent f : WeightedLaurentPolynomial A r) :=
  (rfl)

/-- The norm of {lean}`TauCeti.WeightedLaurentPolynomial A r` is the weighted sum seminorm of the
underlying Laurent polynomial. -/
theorem norm_def [Fact (0 < r)] (x : WeightedLaurentPolynomial A r) :
    ‖x‖ = laurentSumSeminorm A r x.toLaurent :=
  (rfl)

/-- The norm of {lean}`TauCeti.WeightedLaurentPolynomial A r` is the weighted sum seminorm. -/
@[simp]
theorem norm_ofLaurent [Fact (0 < r)] (f : A[T;T⁻¹]) :
    ‖(ofLaurent f : WeightedLaurentPolynomial A r)‖ = laurentSumSeminorm A r f :=
  (rfl)

end WeightedLaurentPolynomial

end Polynomial

/-- *The ring $`A((T))_r`*: the completion of the Laurent polynomials over a seminormed commutative
ring {lean}`A` for the weighted sum norm $`\|\sum_n a_n T^n\| = \sum_n \|a_n\| r^n`, with $`r > 0`.
It is a complete normed commutative ring; Scholze's ring $`A((T))_{1/2}` is the case $`r = 1/2`. -/
abbrev WeightedLaurentCompletion (A : Type*) [SeminormedCommRing A] (r : ℝ) [Fact (0 < r)] :
    Type _ :=
  Completion (WeightedLaurentPolynomial A r)

namespace WeightedLaurentCompletion

open WeightedLaurentPolynomial

variable {A : Type*} [SeminormedCommRing A] {r : ℝ} [Fact (0 < r)]

/-- The ring map from the Laurent polynomials to $`A((T))_r`; its range is dense
({forward}`TauCeti.WeightedLaurentCompletion.denseRange_ofLaurentPolynomial`). -/
noncomputable def ofLaurentPolynomial : A[T;T⁻¹] →+* WeightedLaurentCompletion A r :=
  Completion.coeRingHom.comp (equiv A r).symm.toRingHom

private theorem ofLaurentPolynomial_apply (f : A[T;T⁻¹]) :
    (ofLaurentPolynomial f : WeightedLaurentCompletion A r) =
      ((ofLaurent f : WeightedLaurentPolynomial A r) :
        Completion (WeightedLaurentPolynomial A r)) :=
  (rfl)

/-- The norm of a Laurent polynomial in $`A((T))_r` is its weighted sum seminorm. -/
@[simp]
theorem norm_ofLaurentPolynomial (f : A[T;T⁻¹]) :
    ‖(ofLaurentPolynomial f : WeightedLaurentCompletion A r)‖ = laurentSumSeminorm A r f := by
  rw [ofLaurentPolynomial_apply, Completion.norm_coe, norm_ofLaurent]

/-- The Laurent polynomials are dense in $`A((T))_r`. -/
theorem denseRange_ofLaurentPolynomial :
    DenseRange (ofLaurentPolynomial : A[T;T⁻¹] → WeightedLaurentCompletion A r) :=
  Completion.denseRange_coe.comp (equiv A r).symm.surjective.denseRange
    (Completion.continuous_coe _)

variable (A r)

/-- The structure map $`A \to A((T))_r`, sending $`a` to the constant series $`a`. -/
noncomputable def C : A →+* WeightedLaurentCompletion A r :=
  ofLaurentPolynomial.comp LaurentPolynomial.C

/-- The unit {name}`T` of $`A((T))_r`, the image of the Laurent variable. -/
noncomputable def T : (WeightedLaurentCompletion A r)ˣ :=
  Units.map (ofLaurentPolynomial : A[T;T⁻¹] →+* WeightedLaurentCompletion A r)
    (LaurentPolynomial.genericUnit A)

variable {A r}

/-- {name}`TauCeti.WeightedLaurentCompletion.C` is the algebra map of the {lean}`A`-algebra
$`A((T))_r`. -/
@[simp]
theorem algebraMap_eq : algebraMap A (WeightedLaurentCompletion A r) = C A r :=
  (rfl)

/-- Constant Laurent polynomials map to the image of {name}`TauCeti.WeightedLaurentCompletion.C`. -/
@[simp]
theorem ofLaurentPolynomial_C (a : A) :
    ofLaurentPolynomial (LaurentPolynomial.C a) = C A r a :=
  (rfl)

/-- The Laurent monomial $`T^n` maps to the {lean}`n`-th power of the unit {name}`T` of $`A((T))_r`.
-/
@[simp]
theorem ofLaurentPolynomial_T (n : ℤ) :
    ofLaurentPolynomial (LaurentPolynomial.T n) =
      ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) := by
  rw [T, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass,
    LaurentPolynomial.genericUnit_zpow_val]

private theorem ofLaurentPolynomial_T_one :
    ofLaurentPolynomial (LaurentPolynomial.T 1) =
      ((T A r : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) := by
  simp

/-- *The norm of a monomial*: $`\|a T^n\| = \|a\| r^n` in $`A((T))_r`. -/
@[simp]
theorem norm_C_mul_T_zpow (a : A) (n : ℤ) :
    ‖C A r a * ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r)‖ =
      ‖a‖ * r ^ n := by
  rw [← ofLaurentPolynomial_C, ← ofLaurentPolynomial_T, ← map_mul, norm_ofLaurentPolynomial,
    laurentSumSeminorm_C_mul_T]

/-- The structure map $`A \to A((T))_r` is an isometry. -/
@[simp]
theorem norm_C (a : A) : ‖C A r a‖ = ‖a‖ := by
  simpa using norm_C_mul_T_zpow (r := r) a 0

variable (A r) in
/-- The structure map $`A \to A((T))_r` is bounded; it is even an isometry
({name}`TauCeti.WeightedLaurentCompletion.norm_C`). -/
theorem isBounded_C : (C A r).IsBounded :=
  ⟨1, one_pos, fun a ↦ by simp⟩

/-- The powers of {name}`T` have norm $`\|T^n\| = \|1\| r^n`. -/
@[simp]
theorem norm_T_zpow (n : ℤ) :
    ‖((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r)‖ =
      ‖(1 : A)‖ * r ^ n := by
  simpa using norm_C_mul_T_zpow (r := r) (1 : A) n

/-- If $`\|1\| = 1` in {lean}`A`, then $`\|T\| = r`. -/
@[simp]
theorem norm_T [NormOneClass A] : ‖((T A r : (WeightedLaurentCompletion A r)ˣ) :
    WeightedLaurentCompletion A r)‖ = r := by
  simpa using norm_T_zpow (A := A) (r := r) 1

/-- If $`\|1\| = 1` in {lean}`A`, then $`\|T^{-1}\| = r^{-1}`. -/
@[simp]
theorem norm_T_inv [NormOneClass A] : ‖(((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) :
    WeightedLaurentCompletion A r)‖ = r⁻¹ := by
  simpa using norm_T_zpow (A := A) (r := r) (-1)

/-- For $`r < 1` the unit {name}`T` of $`A((T))_r` is topologically nilpotent:
$`\|T^n\| = \|1\| r^n \to 0`. -/
theorem isTopologicallyNilpotent_T (hr : r < 1) :
    IsTopologicallyNilpotent ((T A r : (WeightedLaurentCompletion A r)ˣ) :
      WeightedLaurentCompletion A r) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Fact.out : 0 < r).le hr).const_mul
    ‖(1 : A)‖
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  have hn := norm_T_zpow (A := A) (r := r) n
  rw [zpow_natCast, zpow_natCast] at hn
  rw [← Units.val_pow_eq_pow_val, hn]

/-- *Uniqueness.* Two continuous ring maps out of $`A((T))_r` into a Hausdorff ring that agree on
{lean}`A` and on {name}`T` are equal, since the Laurent polynomials are dense. -/
theorem ringHom_ext {B : Type*} [Ring B] [TopologicalSpace B] [T2Space B]
    {φ ψ : WeightedLaurentCompletion A r →+* B} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hC : φ.comp (C A r) = ψ.comp (C A r)) (hT : φ (T A r) = ψ (T A r)) : φ = ψ := by
  have hTn (n : ℤ) :
      φ ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ψ ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) := by
    have hu : Units.map (φ : WeightedLaurentCompletion A r →* B) (T A r) =
        Units.map (ψ : WeightedLaurentCompletion A r →* B) (T A r) := Units.ext hT
    have h := congrArg (fun v : Bˣ ↦ ((v ^ n : Bˣ) : B)) hu
    simp only [← map_zpow, Units.coe_map] at h
    exact h
  have hpoly : φ.comp ofLaurentPolynomial = ψ.comp ofLaurentPolynomial := by
    refine AddMonoidAlgebra.ringHom_ext (fun a ↦ ?_) (fun n ↦ ?_)
    · simpa [LaurentPolynomial.single_eq_C] using RingHom.congr_fun hC a
    · simpa [LaurentPolynomial.single_eq_C_mul_T] using hTn n
  ext x
  exact congrFun (denseRange_ofLaurentPolynomial.equalizer hφ hψ
    (congrArg DFunLike.coe hpoly)) x

section Lift

variable {B : Type*} [NormedCommRing B] [CompleteSpace B] (g : A →+* B) (u : Bˣ)
  (hg : ∀ a, ‖g a‖ ≤ ‖a‖) (hu : ‖(u : B)‖ ≤ r) (hu' : ‖((u⁻¹ : Bˣ) : B)‖ ≤ r⁻¹)

/-- Evaluation of Laurent polynomials along {lean}`g` at {lean}`u`, on
{name}`TauCeti.WeightedLaurentPolynomial`. -/
private noncomputable def evalPoly : WeightedLaurentPolynomial A r →+* B :=
  (LaurentPolynomial.eval₂ g u).comp (equiv A r).toRingHom

include hg hu hu'

omit [CompleteSpace B] in
private theorem continuous_evalPoly : Continuous (evalPoly (r := r) g u) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul, norm_def]
    exact norm_eval₂_le_laurentSumSeminorm hg hu hu' _

/-- *The universal property of $`A((T))_r`.* A contractive ring map $`g : A \to B` into a complete
normed commutative ring and a unit {lean}`u` of {lean}`B` with $`\|u\| \le r` and
$`\|u^{-1}\| \le r^{-1}` induce the ring map $`A((T))_r \to B` sending $`\sum_n a_n T^n` to
$`\sum_n g(a_n) u^n`.
-/
noncomputable def lift : WeightedLaurentCompletion A r →+* B :=
  Completion.extensionHom (evalPoly g u) (continuous_evalPoly g u hg hu hu')

/-- On Laurent polynomials, {name}`TauCeti.WeightedLaurentCompletion.lift` is evaluation along
{lean}`g` at {lean}`u`. -/
@[simp]
theorem lift_ofLaurentPolynomial (f : A[T;T⁻¹]) :
    lift g u hg hu hu' (ofLaurentPolynomial f) = LaurentPolynomial.eval₂ g u f :=
  Completion.extensionHom_coe _ _ (ofLaurent f)

/-- {name}`TauCeti.WeightedLaurentCompletion.lift` is continuous. -/
theorem continuous_lift : Continuous (lift g u hg hu hu') :=
  -- `lift` is `Completion.extensionHom`, whose underlying function is `Completion.extension`.
  Completion.continuous_extension

/-- {name}`TauCeti.WeightedLaurentCompletion.lift` restricts to {lean}`g` on {lean}`A`. -/
@[simp]
theorem lift_C (a : A) : lift g u hg hu hu' (C A r a) = g a := by
  rw [← ofLaurentPolynomial_C, lift_ofLaurentPolynomial, LaurentPolynomial.eval₂_C]

/-- {name}`TauCeti.WeightedLaurentCompletion.lift` sends {name}`T` to {lean}`u`. -/
@[simp]
theorem lift_T : lift g u hg hu hu' (T A r) = u := by
  rw [← ofLaurentPolynomial_T_one, lift_ofLaurentPolynomial, LaurentPolynomial.eval₂_T]
  simp

/-- {name}`TauCeti.WeightedLaurentCompletion.lift` sends $`T^n` to $`u^n`. -/
@[simp]
theorem lift_T_zpow (n : ℤ) :
    lift g u hg hu hu'
        ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ((u ^ n : Bˣ) : B) := by
  rw [← ofLaurentPolynomial_T, lift_ofLaurentPolynomial, LaurentPolynomial.eval₂_T]

/-- {name}`TauCeti.WeightedLaurentCompletion.lift` sends $`T^{-1}` to $`u^{-1}`. -/
@[simp]
theorem lift_T_inv :
    lift g u hg hu hu'
        (((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ((u⁻¹ : Bˣ) : B) := by
  simpa using lift_T_zpow g u hg hu hu' (-1)

/-- {name}`TauCeti.WeightedLaurentCompletion.lift` is contractive. -/
theorem norm_lift_le (x : WeightedLaurentCompletion A r) : ‖lift g u hg hu hu' x‖ ≤ ‖x‖ := by
  refine denseRange_ofLaurentPolynomial.induction_on x
    (isClosed_le (continuous_lift g u hg hu hu').norm continuous_norm) fun f ↦ ?_
  rw [lift_ofLaurentPolynomial, norm_ofLaurentPolynomial]
  exact norm_eval₂_le_laurentSumSeminorm hg hu hu' f

/-- *Uniqueness in the universal property.* A continuous ring map $`A((T))_r \to B` that restricts
to {lean}`g` on {lean}`A` and sends {name}`T` to {lean}`u` is
{forward}`TauCeti.WeightedLaurentCompletion.lift` applied to $`g` and $`u`. -/
theorem eq_lift {φ : WeightedLaurentCompletion A r →+* B} (hφ : Continuous φ)
    (hC : ∀ a, φ (C A r a) = g a) (hT : φ (T A r) = u) : φ = lift g u hg hu hu' :=
  ringHom_ext hφ (continuous_lift g u hg hu hu') (RingHom.ext fun a ↦ by simp [hC])
    (by rw [hT, lift_T])

end Lift

/-- *Bounds on the images of the powers of {name}`T`.* If $`\|1\| \le 1` in {lean}`A`, every
contractive ring map out of $`A((T))_r` sends $`T^n` to an element of norm at most $`r^n`. -/
theorem norm_apply_T_zpow_le {B : Type*} [SeminormedRing B]
    (φ : WeightedLaurentCompletion A r →+* B) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (h1 : ‖(1 : A)‖ ≤ 1) (n : ℤ) :
    ‖φ ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r)‖ ≤ r ^ n :=
  (hφ _).trans ((norm_T_zpow n).trans_le
    (mul_le_of_le_one_left (zpow_pos (Fact.out : 0 < r) n).le h1))

/-- *Bounds on the image of {name}`T`.* If $`\|1\| \le 1` in {lean}`A`, every contractive ring map
out of $`A((T))_r` sends {name}`T` to an element of norm at most {lean}`r`. -/
theorem norm_apply_T_le {B : Type*} [SeminormedRing B] (φ : WeightedLaurentCompletion A r →+* B)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (h1 : ‖(1 : A)‖ ≤ 1) : ‖φ (T A r)‖ ≤ r := by
  simpa using norm_apply_T_zpow_le φ hφ h1 1

/-- *Bounds on the image of $`T^{-1}`.* If $`\|1\| \le 1` in {lean}`A`, every contractive ring map
out of $`A((T))_r` sends $`T^{-1}` to an element of norm at most $`r^{-1}`. -/
theorem norm_apply_T_inv_le {B : Type*} [SeminormedRing B] (φ : WeightedLaurentCompletion A r →+* B)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (h1 : ‖(1 : A)‖ ≤ 1) : ‖φ ↑(T A r)⁻¹‖ ≤ r⁻¹ := by
  simpa using norm_apply_T_zpow_le φ hφ h1 (-1)

section Map

variable {B : Type*} [SeminormedCommRing B] (g : A →+* B) (hg : ∀ a, ‖g a‖ ≤ ‖a‖)

/-- The map of Laurent polynomials induced by {lean}`g`. -/
private noncomputable def mapPoly :
    WeightedLaurentPolynomial A r →+* WeightedLaurentPolynomial B r :=
  (equiv B r).symm.toRingHom.comp ((AddMonoidAlgebra.mapRingHom ℤ g).comp (equiv A r).toRingHom)

include hg

private theorem continuous_mapPoly : Continuous (mapPoly (r := r) g) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul, norm_def, norm_def]
    exact laurentSumSeminorm_mapRingHom_le hg _

/-- *Functoriality of $`A((T))_r`.* A contractive ring map $`g : A \to B` induces the ring map
$`A((T))_r \to B((T))_r`, $`\sum_n a_n T^n \mapsto \sum_n g(a_n) T^n`. -/
noncomputable def map : WeightedLaurentCompletion A r →+* WeightedLaurentCompletion B r :=
  Completion.mapRingHom (mapPoly g) (continuous_mapPoly g hg)

/-- On Laurent polynomials, {name}`TauCeti.WeightedLaurentCompletion.map` maps the coefficients. -/
@[simp]
theorem map_ofLaurentPolynomial (f : A[T;T⁻¹]) :
    map g hg (ofLaurentPolynomial f) =
      (ofLaurentPolynomial (AddMonoidAlgebra.mapRingHom ℤ g f) : WeightedLaurentCompletion B r) :=
  Completion.mapRingHom_coe _ (ofLaurent f)

/-- {name}`TauCeti.WeightedLaurentCompletion.map` is continuous. -/
theorem continuous_map : Continuous (map (r := r) g hg) :=
  Completion.continuous_map.congr fun _ ↦ (Completion.mapRingHom_apply _ _).symm

/-- {name}`TauCeti.WeightedLaurentCompletion.map` restricts to {lean}`g` on {lean}`A`. -/
@[simp]
theorem map_C (a : A) : map g hg (C A r a) = C B r (g a) := by
  rw [← ofLaurentPolynomial_C, map_ofLaurentPolynomial, LaurentPolynomial.mapRingHom_C,
    ofLaurentPolynomial_C]

/-- {name}`TauCeti.WeightedLaurentCompletion.map` fixes {name}`T`. -/
@[simp]
theorem map_T : map g hg (T A r) = (T B r : WeightedLaurentCompletion B r) := by
  rw [← ofLaurentPolynomial_T_one, map_ofLaurentPolynomial, LaurentPolynomial.mapRingHom_T,
    ofLaurentPolynomial_T_one]

/-- {name}`TauCeti.WeightedLaurentCompletion.map` fixes the powers of {name}`T`. -/
@[simp]
theorem map_T_zpow (n : ℤ) :
    map g hg ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ((T B r ^ n : (WeightedLaurentCompletion B r)ˣ) : WeightedLaurentCompletion B r) := by
  rw [← ofLaurentPolynomial_T, map_ofLaurentPolynomial, LaurentPolynomial.mapRingHom_T,
    ofLaurentPolynomial_T]

/-- {name}`TauCeti.WeightedLaurentCompletion.map` fixes $`T^{-1}`. -/
@[simp]
theorem map_T_inv :
    map g hg (((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      (((T B r)⁻¹ : (WeightedLaurentCompletion B r)ˣ) : WeightedLaurentCompletion B r) := by
  simpa using map_T_zpow g hg (-1)

/-- {name}`TauCeti.WeightedLaurentCompletion.map` is contractive. -/
theorem norm_map_le (x : WeightedLaurentCompletion A r) : ‖map g hg x‖ ≤ ‖x‖ := by
  refine denseRange_ofLaurentPolynomial.induction_on x
    (isClosed_le (continuous_map g hg).norm continuous_norm) fun f ↦ ?_
  rw [map_ofLaurentPolynomial, norm_ofLaurentPolynomial, norm_ofLaurentPolynomial]
  exact laurentSumSeminorm_mapRingHom_le hg f

/-- The map $`A((T))_r \to B((T))_r` induced by a contractive ring map $`A \to B` is bounded; it is
even contractive ({name}`TauCeti.WeightedLaurentCompletion.norm_map_le`). -/
theorem isBounded_map : (map (r := r) g hg).IsBounded :=
  ⟨1, one_pos, fun x ↦ by simpa using norm_map_le g hg x⟩

omit hg in
/-- The identity of {lean}`A` induces the identity of $`A((T))_r`. -/
@[simp]
theorem map_id : map (RingHom.id A) (fun _ ↦ le_rfl) = RingHom.id (WeightedLaurentCompletion A r) :=
  ringHom_ext (continuous_map _ _) continuous_id (RingHom.ext fun a ↦ by simp) (by simp)

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp {B' : Type*} [SeminormedCommRing B'] (h : B →+* B') (hh : ∀ b, ‖h b‖ ≤ ‖b‖) :
    map (h.comp g) (fun a ↦ (hh _).trans (hg a)) =
      (map h hh).comp (map (r := r) g hg) :=
  ringHom_ext (continuous_map _ _) ((continuous_map h hh).comp (continuous_map g hg))
    (RingHom.ext fun a ↦ by simp) (by simp)

/-- If $`\|1\| \le 1` in {lean}`B`, the map induced by {lean}`g` is the map of the universal
property for the unit {name}`T` of $`B((T))_r`. -/
theorem map_eq_lift (h1 : ‖(1 : B)‖ ≤ 1) :
    map g hg = lift ((C B r).comp g) (T B r) (fun a ↦ by simpa using hg a)
      (by simpa using norm_apply_T_le (RingHom.id _) (fun _ ↦ le_rfl) h1)
      (by simpa using norm_apply_T_inv_le (RingHom.id _) (fun _ ↦ le_rfl) h1) :=
  eq_lift _ _ _ _ _ (continuous_map g hg) (fun a ↦ by simp) (by simp)

end Map

end WeightedLaurentCompletion

end TauCeti
