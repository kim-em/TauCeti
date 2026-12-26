/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Group.Pi.Units
import TauCeti.Algebra.Ring.Idempotent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear combinations of orthogonal idempotents

For a family of orthogonal idempotents $`e`, multiplying a combination $`\sum_i a(i) \cdot e(i)` by
$`e(j)` extracts the coefficient $`a(j)`. If the family is moreover complete and the ring is
commutative, powers of such a combination are computed coefficientwise. This is how powers are taken
of an element with a known decomposition along idempotents, such as a locally constant function on a
disconnected spectrum.

In an algebra $`A` over a commutative semiring $`R`, a complete orthogonal family $`e` maps the
algebra of $`R`-valued functions on its index type into $`A`: the map
$`f \mapsto \sum_i f(i) \cdot e(i)` is a unital algebra homomorphism
({forward}`CompleteOrthogonalIdempotents.linearCombinationAlgHom`). For an operator with a finite
spectral decomposition $`T = \sum_i c(i) \cdot e(i)` this is the functional calculus on its finitely
many spectral values, and it computes polynomials in $`T` coefficientwise. Conversely, every
$`R`-algebra map out of $`\iota \to R` arises in this way from its values on the standard basis
vectors, so such maps are the same as complete orthogonal families of idempotents
({forward}`TauCeti.algHomPiEquivCompleteOrthogonalIdempotents`). For example, a point of a finite
constant group scheme over an algebra $`A` is such a family of $`A`. Grouping the members of the
family along the fibres of a map, or multiplying two commuting families pairwise, again gives
complete orthogonal families; the latter puts two commuting decompositions over a common refinement.

## Main results

* {forward}`OrthogonalIdempotents.sum_mul_mul`:
  $`\left(\sum_i a(i) \cdot e(i)\right) \cdot e(j) = a(j) \cdot e(j)`.
* {forward}`OrthogonalIdempotents.smul_sum_smul`:
  $`e(i) \cdot \sum_j e(j) \cdot m(j) = e(i) \cdot m(i)` in a module.
* {forward}`CompleteOrthogonalIdempotents.sum_sub_mul`:
  $`\sum_i (a(i) - c) \cdot e(i) = \sum_i a(i) \cdot e(i) - c`.
* {forward}`CompleteOrthogonalIdempotents.sum_mul_pow`:
  $`\left(\sum_i a(i) \cdot e(i)\right)^n = \sum_i a(i)^n \cdot e(i)`.
* {forward}`CompleteOrthogonalIdempotents.sum_fiberwise`: the sums $`\sum_{i,\, g(i) = k} e(i)` over
  the fibres of $`g` form a complete orthogonal family.
* {forward}`CompleteOrthogonalIdempotents.sum_fiberwise_of_maps_to`: the same, indexed by any finite
  set $`t` containing the values of $`g`.
* {forward}`OrthogonalIdempotents.sum_mul_sum_eq_zero_iff`:
  $`\left(\sum_{i \in s} e(i)\right) \cdot \left(\sum_{j \in t} f(j)\right) = 0` exactly when
  $`e(i) \cdot f(j) = 0` for all $`i \in s` and $`j \in t`.
* {forward}`CompleteOrthogonalIdempotents.mul_of_commute`: the products $`e(i) \cdot f(j)` of two
  commuting complete orthogonal families form a complete orthogonal family.
* {forward}`TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul`: if $`\sum_i e(i) = 1` and
  $`\sum_j f(j) = 1`, two combinations of $`e` and of $`f` are simultaneously combinations of the
  products $`e(i) \cdot f(j)`.
* {forward}`CompleteOrthogonalIdempotents.linearCombinationAlgHom`: the algebra homomorphism
  from $`\iota \to R` to $`A` over $`R`, $`f \mapsto \sum_i f(i) \cdot e(i)`.
* {forward}`TauCeti.algHomPiEquivCompleteOrthogonalIdempotents`: the equivalence between algebra
  maps from $`\iota \to R` to $`A` over $`R` and complete orthogonal families of idempotents of
  $`A`, with its simp lemmas and naturality in $`A`.
* {forward}`CompleteOrthogonalIdempotents.aeval_sum_smul`:
  $`p\left(\sum_i c(i) \cdot e(i)\right) = \sum_i p(c(i)) \cdot e(i)`.
* {forward}`CompleteOrthogonalIdempotents.isUnit_sum_smul`: $`\sum_i c(i) \cdot e(i)` is a unit when
  $`c(i)` is a unit whenever $`e i \ne 0`.
* {forward}`CompleteOrthogonalIdempotents.isUnit_sum_smul_iff`: over a field,
  $`\sum_i c(i) \cdot e(i)` is a unit exactly when $`c i \ne 0` whenever $`e i \ne 0`.
-/

public section

open Polynomial

namespace OrthogonalIdempotents

variable {R ι κ : Type*} [Semiring R] [Fintype ι] {e : ι → R}

/-- Multiplying a combination {lean}`∑ i, a i * e i` of orthogonal idempotents by {lean}`e j`
extracts the coefficient {lean}`a j`. -/
theorem sum_mul_mul (he : OrthogonalIdempotents e) (a : ι → R) (j : ι) :
    (∑ i, a i * e i) * e j = a j * e j := by
  classical
  simp [Finset.sum_mul, mul_assoc, he.mul_eq]

/-- Multiplying a combination {lean}`∑ j, e j • m j` of elements of a module with orthogonal
idempotent coefficients by {lean}`e i` gives {lean}`e i • m i`. -/
theorem smul_sum_smul {M : Type*} [AddCommMonoid M] [Module R M] (he : OrthogonalIdempotents e)
    (m : ι → M) (i : ι) : e i • ∑ j, e j • m j = e i • m i := by
  rw [Finset.smul_sum, Finset.sum_eq_single i, smul_smul, (he.idem i).eq]
  · intro j _ hj
    rw [smul_smul, he.ortho hj.symm, zero_smul]
  · simp

/-- Summing an orthogonal family of idempotents over the fibres of a map {lean}`g` gives an
orthogonal family of idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : OrthogonalIdempotents e) (g : ι → κ) :
    OrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  idem _ := he.isIdempotentElem_sum
  ortho k l hkl := by
    dsimp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ he.ortho ?_
    rintro rfl
    exact hkl ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2)

omit [Fintype ι] in
/-- Right multiplication form of {name}`OrthogonalIdempotents.mul_sum_of_mem`. -/
theorem sum_mul_of_mem (he : OrthogonalIdempotents e) {i : ι} {s : Finset ι} (h : i ∈ s) :
    (∑ j ∈ s, e j) * e i = e i := by
  classical
  simp [Finset.sum_mul, he.mul_eq, h]

omit [Fintype ι] in
/-- For two families of orthogonal idempotents, a product of partial sums {lean}`∑ i ∈ s, e i` and
{lean}`∑ j ∈ t, f j` vanishes exactly when every product $`e(i) \cdot f(j)` with $`i \in s` and
$`j \in t` does. -/
theorem sum_mul_sum_eq_zero_iff {f : κ → R} (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) {s : Finset ι} {t : Finset κ} :
    (∑ i ∈ s, e i) * (∑ j ∈ t, f j) = 0 ↔ ∀ i ∈ s, ∀ j ∈ t, e i * f j = 0 := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ ?_⟩
  · calc e i * f j = e i * ((∑ i ∈ s, e i) * (∑ j ∈ t, f j)) * f j := by
          rw [mul_assoc, mul_assoc, hf.sum_mul_of_mem hj, ← mul_assoc, he.mul_sum_of_mem hi]
      _ = 0 := by simp [h]
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ h i hi j hj

omit [Fintype ι] in
/-- The pairwise products $`e(i) \cdot f(j)` of two families of orthogonal idempotents which commute
with each other form a family of orthogonal idempotents indexed by pairs. -/
theorem mul_of_commute {f : κ → R} (he : OrthogonalIdempotents e) (hf : OrthogonalIdempotents f)
    (hef : ∀ i j, Commute (e i) (f j)) :
    OrthogonalIdempotents fun x : ι × κ ↦ e x.1 * f x.2 where
  idem x := (he.idem x.1).mul_of_commute (hef x.1 x.2) (hf.idem x.2)
  ortho x y hxy := by
    dsimp only
    rw [(hef y.1 x.2).symm.mul_mul_mul_comm]
    by_cases h₁ : x.1 = y.1
    · rw [hf.ortho fun h₂ ↦ hxy (Prod.ext h₁ h₂), mul_zero]
    · rw [he.ortho h₁, zero_mul]

end OrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

section Semiring

variable {R ι κ : Type*} [Semiring R] [Fintype ι] [Fintype κ] {e : ι → R} {f : κ → R}

/-- Summing a complete orthogonal family of idempotents over the fibres of a map {lean}`g` into a
finite type gives a complete orthogonal family of idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : CompleteOrthogonalIdempotents e) (g : ι → κ) :
    CompleteOrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  __ := he.toOrthogonalIdempotents.sum_fiberwise g
  complete := by rw [Finset.sum_fiberwise, he.complete]

omit [Fintype κ] in
/-- Summing a complete orthogonal family of idempotents over the fibres of a map {lean}`g` which
takes values in a finite set {lean}`t` gives a complete orthogonal family of idempotents indexed by
{lean}`t`. -/
theorem sum_fiberwise_of_maps_to [DecidableEq κ] (he : CompleteOrthogonalIdempotents e)
    {g : ι → κ} {t : Finset κ} (h : ∀ i, g i ∈ t) :
    CompleteOrthogonalIdempotents fun k : t ↦ ∑ i with g i = k, e i where
  __ := (he.toOrthogonalIdempotents.sum_fiberwise g).embedding (.subtype _)
  complete := by
    rw [Finset.sum_coe_sort t fun k ↦ ∑ i with g i = k, e i,
      Finset.sum_fiberwise_of_maps_to fun i _ ↦ h i, he.complete]

/-- The pairwise products $`e(i) \cdot f(j)` of two complete orthogonal families of idempotents
which commute with each other form a complete orthogonal family of idempotents indexed by pairs. -/
theorem mul_of_commute (he : CompleteOrthogonalIdempotents e)
    (hf : CompleteOrthogonalIdempotents f) (hef : ∀ i j, Commute (e i) (f j)) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ e x.1 * f x.2 where
  __ := he.toOrthogonalIdempotents.mul_of_commute hf.toOrthogonalIdempotents hef
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hf.complete, mul_one, he.complete]

end Semiring

/-- Shifting every coefficient of a combination of a complete family of orthogonal idempotents by
{lean}`c` shifts the combination by {lean}`c`: {lean}`∑ i, (a i - c) * e i = ∑ i, a i * e i - c`. -/
theorem sum_sub_mul {R ι : Type*} [Ring R] [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (a : ι → R) (c : R) :
    ∑ i, (a i - c) * e i = ∑ i, a i * e i - c := by
  simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, he.complete]

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {e : ι → R}

/-- Powers of a combination of a complete family of orthogonal idempotents are computed
coefficientwise: {lean}`(∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i`. At $`n = 0` this is
completeness. -/
theorem sum_mul_pow (he : CompleteOrthogonalIdempotents e) (a : ι → R) (n : ℕ) :
    (∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i := by
  induction n with
  | zero => simp [he.complete]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, mul_comm (e j), he.toOrthogonalIdempotents.sum_mul_mul, ← mul_assoc, ← pow_succ]

section Algebra

variable {A κ : Type*} [Semiring A] [Algebra R A] [Fintype κ] {P : ι → A} {Q : κ → A}

/-- *Simultaneous diagonalization.* If {lean}`∑ i, P i = 1` and {lean}`∑ j, Q j = 1`, two
combinations of {lean}`P` and of {lean}`Q` are combinations of the products $`P(i) \cdot Q(j)`:
$`\sum_i c(i) \cdot P(i) + \sum_j d(j) \cdot Q(j) = \sum_{(i, j)} (c(i) + d(j)) \cdot (P(i) \cdot Q(j))`.
For two commuting complete orthogonal families of idempotents these products form a complete
orthogonal family ({name}`CompleteOrthogonalIdempotents.mul_of_commute`). -/
theorem _root_.TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul (hP : ∑ i, P i = 1)
    (hQ : ∑ j, Q j = 1) (c : ι → R) (d : κ → R) :
    ∑ i, c i • P i + ∑ j, d j • Q j = ∑ x : ι × κ, (c x.1 + d x.2) • (P x.1 * Q x.2) := by
  simp_rw [add_smul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Fintype.sum_prod_type, ← Finset.smul_sum, ← Finset.mul_sum, hQ, mul_one]
  · simp_rw [Fintype.sum_prod_type_right, ← Finset.smul_sum, ← Finset.sum_mul, hP, one_mul]

/-- A complete orthogonal family of idempotents {lean}`P` of an {lean}`R`-algebra {lean}`A` gives
the unital algebra homomorphism {lean}`fun f : ι → R => ∑ i, f i • P i` from the algebra of
{lean}`R`-valued functions on its index type. -/
noncomputable def linearCombinationAlgHom (hP : CompleteOrthogonalIdempotents P) :
    (ι → R) →ₐ[R] A :=
  AlgHom.ofLinearMap (Fintype.linearCombination R P)
    (by simp [Fintype.linearCombination_apply, hP.complete]) fun f g ↦ by
      classical
      simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, hP.mul_eq, smul_smul,
        mul_comm (g _)]

@[simp]
theorem linearCombinationAlgHom_apply (hP : CompleteOrthogonalIdempotents P) (f : ι → R) :
    hP.linearCombinationAlgHom f = ∑ i, f i • P i :=
  (rfl)

variable (R ι A) [DecidableEq ι] in
/-- Algebra maps {lean}`(ι → R) →ₐ[R] A` out of a finite product of copies of {lean}`R` correspond
to complete orthogonal families of idempotents of {lean}`A`. The family of $`f` is
{lean}`fun (f : (ι → R) →ₐ[R] A) (i : ι) => f (Pi.single i 1)` (at $`f`), and the inverse is
{name}`CompleteOrthogonalIdempotents.linearCombinationAlgHom`. -/
noncomputable def _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents :
    ((ι → R) →ₐ[R] A) ≃ {e : ι → A // CompleteOrthogonalIdempotents e} where
  toFun f := ⟨fun i => f (Pi.single i 1),
    (CompleteOrthogonalIdempotents.single fun _ : ι => R).map f.toRingHom⟩
  invFun e := e.property.linearCombinationAlgHom
  left_inv f := AlgHom.ext fun a => by
    have h (i : ι) : (Pi.single i 1 : ι → R) = fun j ↦ if i = j then 1 else 0 :=
      funext fun j ↦ by simp [Pi.single_apply, eq_comm]
    simpa [linearCombinationAlgHom_apply, h] using
      (LinearMap.pi_apply_eq_sum_univ f.toLinearMap a).symm
  right_inv e := by
    refine Subtype.ext (funext fun i => ?_)
    simp [linearCombinationAlgHom_apply, Pi.single_apply]

/-- The idempotent of
{name (full := TauCeti.algHomPiEquivCompleteOrthogonalIdempotents)}`algHomPiEquivCompleteOrthogonalIdempotents`
at {lean}`i` is the image of {lean}`(Pi.single i 1 : ι → R)`. -/
@[simp]
theorem _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents_apply_coe [DecidableEq ι]
    (f : (ι → R) →ₐ[R] A) (i : ι) :
    (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι A f).val i = f (Pi.single i 1) :=
  (rfl)

/-- The inverse of
{name (full := TauCeti.algHomPiEquivCompleteOrthogonalIdempotents)}`algHomPiEquivCompleteOrthogonalIdempotents`
is {name}`linearCombinationAlgHom`. -/
@[simp]
theorem _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents_symm_apply [DecidableEq ι]
    (e : {e : ι → A // CompleteOrthogonalIdempotents e}) :
    (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι A).symm e =
      e.property.linearCombinationAlgHom :=
  (rfl)

/-- Naturality of
{name (full := TauCeti.algHomPiEquivCompleteOrthogonalIdempotents)}`algHomPiEquivCompleteOrthogonalIdempotents`:
composing with an algebra map {lean}`g : A →ₐ[R] B` applies {lean}`g` to each idempotent. -/
theorem _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents_comp_coe [DecidableEq ι]
    {B : Type*} [Semiring B] [Algebra R B] (g : A →ₐ[R] B) (f : (ι → R) →ₐ[R] A) :
    (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι B (g.comp f)).val =
      g ∘ (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι A f).val :=
  funext fun i => by simp

theorem toLinearMap_linearCombinationAlgHom (hP : CompleteOrthogonalIdempotents P) :
    hP.linearCombinationAlgHom.toLinearMap = Fintype.linearCombination R P :=
  (rfl)

/-- Polynomials act coefficientwise on a combination of a complete orthogonal family of
idempotents: $`p\left(\sum_i c(i) \cdot P(i)\right) = \sum_i p(c(i)) \cdot P(i)`. -/
theorem aeval_sum_smul (hP : CompleteOrthogonalIdempotents P) (c : ι → R) (p : R[X]) :
    aeval (∑ i, c i • P i) p = ∑ i, p.eval (c i) • P i := by
  rw [← hP.linearCombinationAlgHom_apply, aeval_algHom_apply, linearCombinationAlgHom_apply]
  simp

/-- A combination {lean}`∑ i, c i • P i` of a complete orthogonal family of idempotents is a unit
when the coefficient of every nonzero member of the family is a unit. -/
theorem isUnit_sum_smul (hP : CompleteOrthogonalIdempotents P) {c : ι → R}
    (hc : ∀ i, P i ≠ 0 → IsUnit (c i)) : IsUnit (∑ i, c i • P i) := by
  classical
  -- Replacing the coefficients of the zero members by `1` does not change the combination.
  have h : ∑ i, c i • P i = hP.linearCombinationAlgHom fun i ↦ if P i = 0 then 1 else c i := by
    refine (hP.linearCombinationAlgHom_apply _).trans (Finset.sum_congr rfl fun i _ ↦ ?_) |>.symm
    split_ifs with hi <;> simp [hi]
  rw [h]
  refine (Pi.isUnit_iff.2 fun i ↦ ?_).map _
  split_ifs with hi
  exacts [isUnit_one, hc i hi]

end Algebra

end CompleteOrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

variable {𝕜 A ι : Type*} [Semifield 𝕜] [Semiring A] [Algebra 𝕜 A] [Fintype ι] {P : ι → A}

/-- Over a field, a combination {lean}`∑ i, c i • P i` of a complete orthogonal family of
idempotents is a unit exactly when the coefficient of every nonzero member of the family is nonzero.
-/
theorem isUnit_sum_smul_iff (hP : CompleteOrthogonalIdempotents P) {c : ι → 𝕜} :
    IsUnit (∑ i, c i • P i) ↔ ∀ i, P i ≠ 0 → c i ≠ 0 := by
  refine ⟨fun h i hi hci ↦ hi ?_, fun h ↦ hP.isUnit_sum_smul fun i hi ↦ (h i hi).isUnit⟩
  rw [← h.mul_right_eq_zero, TauCeti.sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one
    (fun _ _ _ _ hab ↦ hP.ortho hab) hP.complete c (Finset.mem_univ i), hci, zero_smul]

end CompleteOrthogonalIdempotents
