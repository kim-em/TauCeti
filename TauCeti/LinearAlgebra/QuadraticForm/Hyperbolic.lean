/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic plane

The hyperbolic plane over a commutative ring in which two is invertible is the diagonal quadratic
form $`\langle1, -1\rangle`. It is nondegenerate, represents every scalar, and is isometric to the
$`xy`-form {name}`QuadraticForm.dualProd`. Over a field in which two is invertible (that is, of
characteristic not two), every plane $`\langle a, -a\rangle` with $`a \ne 0` is isometric to it.

The main result is the hyperbolic splitting theorem: over a field of characteristic not two, every
finite-dimensional nondegenerate isotropic quadratic form splits as the orthogonal sum of a
hyperbolic plane and another nondegenerate form. It is the inductive step of Witt decomposition:
iterating it splits off hyperbolic planes until the remaining part is anisotropic. The companion
statement that such a form is universal is
{name}`QuadraticMap.represents_of_nondegenerate_of_not_anisotropic`, which needs no finiteness
hypothesis and is proved directly in {module}`TauCeti.LinearAlgebra.QuadraticForm.Representation`.

## Main definitions

* {forward}`TauCeti.hyperbolicPlane`: the diagonal form $`\langle1, -1\rangle`, over a commutative
  ring in which two is invertible.
* {forward}`TauCeti.hyperbolicClass`: the isometry class of the hyperbolic plane.

## Main results

* {forward}`TauCeti.represents_hyperbolicPlane`: the hyperbolic plane represents every scalar.
* {forward}`TauCeti.equivalent_hyperbolicPlane_dualProd`: the hyperbolic plane is isometric to the
  $`xy`-form {name}`QuadraticForm.dualProd`.
* {forward}`TauCeti.equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare`: a binary diagonal
  form whose discriminant differs from that of the hyperbolic plane by a square is hyperbolic.
* {forward}`TauCeti.equivalent_weightedSumSquares_self_neg_hyperbolicPlane`: in characteristic not
  two, every $`\langle a, -a\rangle`, for $`a \ne 0`, is hyperbolic.
* {forward}`QuadraticForm.equivalent_restrict_span_pair_hyperbolicPlane`: two isotropic vectors with
  polar pairing one span a hyperbolic plane.
* {forward}`QuadraticForm.linearIndependent_pair_of_polar_eq_one`,
  {forward}`QuadraticForm.span_pair_eq_top_of_polar_eq_one`: in every characteristic, such a pair is
  linearly independent, and spans a two-dimensional space.
* {forward}`QuadraticForm.apply_smul_add_smul_of_polar_eq_one`,
  {forward}`QuadraticForm.polar_smul_add_smul_of_polar_eq_one`: in the basis of such a pair, the
  form reads $`xy` and its polar form $`xy' + yx'`.
* {forward}`QuadraticMap.eq_sum_polar_smul_add_polar_smul`: in any characteristic, a hyperbolic
  basis of the polar form gives coordinates by pairing against the opposite half of the basis.
* {forward}`QuadraticForm.equivalent_binaryQuadraticForm_zero_of_polar_eq_one`: in every
  characteristic, a plane containing such a pair is isometric to the $`xy`-plane
  {name}`TauCeti.binaryQuadraticForm` over $`K` with coefficients $`0, 0`.
* {forward}`QuadraticForm.equivalent_hyperbolicPlane_prod_restrict_orthogonal`,
  {forward}`QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal_span_pair`: such a pair
  splits a finite-dimensional form as the orthogonal sum of its hyperbolic plane and the orthogonal
  complement, which is regular when the form is.
* {forward}`QuadraticForm.isCompl_span_pair_orthogonal_of_polar_eq_one`,
  {forward}`QuadraticForm.equivalent_binaryQuadraticForm_zero_prod_restrict_orthogonal`: in every
  characteristic, the span of such a pair is complementary to its polar orthogonal complement, and
  splits $`Q` as the $`xy`-plane plus that complement.
* {forward}`QuadraticForm.finrank_orthogonal_span_pair_add_two`: the orthogonal complement of such a
  hyperbolic plane has codimension two.
* {forward}`TauCeti.exists_hyperbolicPlane_prod_equivalent`: in characteristic not two, every
  finite-dimensional nondegenerate isotropic form splits off a hyperbolic plane.
* {forward}`TauCeti.formClass_hyperbolicPlane`: the regular-form class of the hyperbolic plane is
  {forward}`TauCeti.hyperbolicClass`.
* {forward}`TauCeti.RegularFormClass.mk_binary_eq_hyperbolicClass_iff`: the plane
  $`\langle a, b\rangle` is hyperbolic exactly when $`-ab` is a square.
* {forward}`TauCeti.RegularFormClass.mk_rankOne_add_mk_rankOne_neg`:
  $`\langle a\rangle \bot \langle-a\rangle` is the hyperbolic plane.

## References

* T. Y. Lam, _Introduction to Quadratic Forms over Fields_ (2005), Chapter I, §3.
-/

public section

open QuadraticMap QuadraticForm

namespace TauCeti

universe u v

section CommRing

variable {R : Type u} [CommRing R]

/-- The hyperbolic plane $`\langle1, -1\rangle` over a commutative ring in which two is invertible.

The invertibility hypothesis is not used by the formula; it confines the definition to the setting
where the diagonal form $`\langle1, -1\rangle` is the hyperbolic plane. In characteristic two it is
$`\langle1, 1\rangle`, whose polar form vanishes identically. -/
def hyperbolicPlane (R : Type u) [CommRing R] [_i2 : Invertible (2 : R)] :
    QuadraticForm R (Fin 2 → R) :=
  weightedSumSquares R ![(1 : R), -1]

/-- Evaluation of the hyperbolic plane in its diagonal coordinates. -/
@[simp]
theorem hyperbolicPlane_apply [Invertible (2 : R)] (x : Fin 2 → R) :
    hyperbolicPlane R x = x 0 ^ 2 - x 1 ^ 2 := by
  simp [hyperbolicPlane, weightedSumSquares_apply, Fin.sum_univ_two, pow_two]
  ring

/-- The polar form of the hyperbolic plane in its diagonal coordinates. -/
@[simp]
theorem polar_hyperbolicPlane [Invertible (2 : R)] (x y : Fin 2 → R) :
    polar (hyperbolicPlane R) x y = 2 * (x 0 * y 0 - x 1 * y 1) := by
  simp only [QuadraticMap.polar, hyperbolicPlane_apply, Pi.add_apply]
  ring

/-- The hyperbolic plane is nondegenerate when two is invertible. -/
theorem nondegenerate_hyperbolicPlane [Invertible (2 : R)] :
    (hyperbolicPlane R).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [QuadraticMap.mem_radical_iff'] at hx
  have hxQ := hx.1
  rw [hyperbolicPlane_apply] at hxQ
  have h0 : x 0 = 0 := by
    have h := hx.2 ![1, 0]
    simp only [hyperbolicPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply] at h
    apply (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp
    linear_combination h - hxQ
  have h1 : x 1 = 0 := by
    have h := hx.2 ![0, 1]
    simp only [hyperbolicPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply] at h
    apply (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp
    linear_combination hxQ - h
  ext i
  fin_cases i <;> simp [h0, h1]

/-- When two is invertible, the hyperbolic plane represents every scalar. -/
theorem represents_hyperbolicPlane [Invertible (2 : R)] (a : R) :
    (hyperbolicPlane R).Represents a := by
  rw [represents_iff, Set.mem_range]
  refine ⟨![(a + 1) * ⅟(2 : R), (a - 1) * ⅟(2 : R)], ?_⟩
  rw [hyperbolicPlane_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    ((a + 1) * ⅟(2 : R)) ^ 2 - ((a - 1) * ⅟(2 : R)) ^ 2 =
        a * ((2 : R) * ⅟(2 : R)) ^ 2 := by ring
    _ = a := by rw [mul_invOf_self, one_pow, mul_one]

/-- When two is invertible, the hyperbolic plane is isometric to the $`xy`-form
{lean}`QuadraticForm.dualProd R R`, whose value at $`(f, z)` is $`f(z)`. -/
theorem equivalent_hyperbolicPlane_dualProd [Invertible (2 : R)] :
    (hyperbolicPlane R).Equivalent (QuadraticForm.dualProd R R) := by
  -- The isometry is Mathlib's `QuadraticForm.toDualProd` for the square form `QuadraticMap.sq`,
  -- which is bijective in this rank-one case.
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  -- `toDualProd` sends `(a, b)` to the dual vector `(a + b) * ·` paired with `a - b`.
  have happ (p : R × R) :
      QuadraticForm.toDualProd (QuadraticMap.sq : QuadraticForm R R) p =
        (LinearMap.mul R R (p.1 + p.2), p.1 - p.2) := by
    refine Prod.ext (LinearMap.ext fun y ↦ ?_) rfl
    simp only [QuadraticForm.toDualProd_apply, associated_sq, map_add, LinearMap.add_apply,
      LinearMap.mul_apply_apply]
  have hbij : Function.Bijective
      (QuadraticForm.toDualProd (QuadraticMap.sq : QuadraticForm R R)) := by
    refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
    · rw [happ, happ, Prod.mk.injEq] at hpq
      have hadd : p.1 + p.2 = q.1 + q.2 := by
        have h := congrArg (fun f : Module.Dual R R ↦ f 1) hpq.1
        simpa using h
      refine Prod.ext ?_ ?_
      · linear_combination ⅟(2 : R) * hadd + ⅟(2 : R) * hpq.2 - (p.1 - q.1) * h2
      · linear_combination ⅟(2 : R) * hadd - ⅟(2 : R) * hpq.2 - (p.2 - q.2) * h2
    · refine ⟨((q.1 1 + q.2) * ⅟(2 : R), (q.1 1 - q.2) * ⅟(2 : R)), ?_⟩
      rw [happ]
      refine Prod.ext (LinearMap.ext fun y ↦ ?_) (by linear_combination q.2 * h2)
      rw [LinearMap.mul_apply_apply, ← Dual.apply_one_mul_eq q.1 y]
      linear_combination (y * q.1 1) * h2
  have hprod : (hyperbolicPlane R).Equivalent
      ((QuadraticMap.sq : QuadraticForm R R).prod (-QuadraticMap.sq)) :=
    ⟨{ toLinearEquiv := LinearEquiv.finTwoArrow R R
       map_app' x := by
         simp [hyperbolicPlane_apply, pow_two, sub_eq_add_neg] }⟩
  exact hprod.trans
    ⟨{ toLinearEquiv := LinearEquiv.ofBijective _ hbij
       map_app' p := (QuadraticForm.toDualProd (QuadraticMap.sq : QuadraticForm R R)).map_app p }⟩

end CommRing

variable {K : Type u} [Field K]

/-- Over a field in which two is invertible, a binary diagonal form whose discriminant differs
from that of the hyperbolic plane by a square is isometric to the hyperbolic plane. -/
theorem equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare [Invertible (2 : K)]
    {a b : Kˣ} (hdisc : IsSquare (a * b * ((1 : Kˣ) * (-1)))) :
    (weightedSumSquares K ![(a : K), (b : K)]).Equivalent (hyperbolicPlane K) := by
  have hsource : a ∈ unitValueSet (weightedSumSquares K ![(a : K), (b : K)]) :=
    mem_unitValueSet_binary_left a b
  have htarget : a ∈ unitValueSet (hyperbolicPlane K) := by
    rw [mem_unitValueSet]
    exact represents_hyperbolicPlane (a : K)
  exact equivalent_binary_of_isSquare_of_mem_unitValueSet
    (a := a) (b := b) (c := 1) (d := -1) (e := a) hdisc hsource htarget

/-- Over a field in which two is invertible, every diagonal plane $`\langle a, -a\rangle` with
{lean}`a` a unit is isometric to the hyperbolic plane. -/
theorem equivalent_weightedSumSquares_self_neg_hyperbolicPlane [Invertible (2 : K)] (a : Kˣ) :
    (weightedSumSquares K ![(a : K), -(a : K)]).Equivalent (hyperbolicPlane K) := by
  have hdisc : IsSquare (a * (-a) * ((1 : Kˣ) * (-1))) := by
    refine ⟨a, ?_⟩
    simp
  exact equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare
    (a := a) (b := -a) hdisc

/-! ### The hyperbolic class -/

section HyperbolicClass

variable [Invertible (2 : K)]

/-- The diagonal presentation $`\langle1, -1\rangle` presents the hyperbolic plane. -/
@[simp]
theorem presentedForm_one_neg_one :
    presentedForm (⟨2, ![1, -1]⟩ : RegularFormPresentation K) = hyperbolicPlane K := by
  ext x
  rw [presentedForm_apply, hyperbolicPlane_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_neg, one_mul,
    neg_mul]
  ring

/-- The isometry class of the hyperbolic plane $`\langle1, -1\rangle`.

As with {name}`TauCeti.hyperbolicPlane`, the invertibility hypothesis is not used by the formula; it
confines the definition to characteristic not two, where $`\langle1, -1\rangle` is the hyperbolic
plane. -/
public def hyperbolicClass (K : Type u) [Field K] [_i2 : Invertible (2 : K)] :
    RegularFormClass K :=
  Quotient.mk (regularFormSetoid K) ⟨2, ![1, -1]⟩

/-- The defining presentation of the hyperbolic class. -/
theorem hyperbolicClass_def :
    hyperbolicClass K = Quotient.mk (regularFormSetoid K) ⟨2, ![1, -1]⟩ := (rfl)

/-- The hyperbolic class has rank two. -/
@[simp]
theorem rank_hyperbolicClass : RegularFormClass.rank (hyperbolicClass K) = 2 := by
  rw [hyperbolicClass_def, RegularFormClass.rank_mk]

/-- The sum of {lean}`m` hyperbolic classes has rank $`2 \cdot m`. -/
theorem rank_nsmul_hyperbolicClass (m : ℕ) :
    RegularFormClass.rank (m • hyperbolicClass K) = 2 * m := by
  rw [RegularFormClass.rank_nsmul, rank_hyperbolicClass, mul_comm]

/-- The class of the hyperbolic plane, as a form, is the hyperbolic class. -/
@[simp]
theorem formClass_hyperbolicPlane :
    formClass (hyperbolicPlane K) nondegenerate_hyperbolicPlane = hyperbolicClass K := by
  rw [hyperbolicClass_def]
  refine formClass_mk _ _ _ ?_
  rw [presentedForm_one_neg_one]
  exact QuadraticMap.Equivalent.refl _

/-- *Hyperbolicity of a diagonal plane.* The class of $`\langle a, b\rangle` is the hyperbolic class
exactly when $`-ab` is a square. -/
@[simp]
theorem RegularFormClass.mk_binary_eq_hyperbolicClass_iff (a b : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩ = hyperbolicClass K ↔ IsSquare (-(a * b)) := by
  have hdisc : IsSquare (a * b * ((1 : Kˣ) * (-1))) ↔ IsSquare (-(a * b)) := by simp
  rw [hyperbolicClass_def, RegularFormClass.mk_eq_mk_iff, presentedForm_one_neg_one,
    presentedForm_two, ← hdisc]
  refine ⟨fun h ↦ ((equivalent_binary_iff a b 1 (-1)).mp (h.trans ?_)).1,
    equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare⟩
  exact (equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare ⟨1, by simp⟩).symm

/-- The orthogonal sum of the lines $`\langle a\rangle` and $`\langle-a\rangle` is the hyperbolic
plane. -/
theorem RegularFormClass.mk_rankOne_add_mk_rankOne_neg (a : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ +
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => -a⟩ = hyperbolicClass K := by
  rw [← (RegularFormClass.mk_binary_eq_hyperbolicClass_iff a (-a)).mpr ⟨a, by simp⟩]
  refine Eq.trans ?_ (RegularFormClass.mk_succ_eq_mk_rankOne_add ![a, -a]).symm
  congr 3
  funext i
  simp

end HyperbolicClass

variable {V : Type v} [AddCommGroup V] [Module K V]

private def hyperbolicPairMap (x y : V) : K × K →ₗ[K] V where
  toFun p := (p.1 + p.2) • x + (p.1 - p.2) • y
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    module
  map_smul' a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    module

private theorem hyperbolicPairMap_injective [Invertible (2 : K)]
    (Q : QuadraticForm K V) {x y : V} (hxQ : Q x = 0) (hyQ : Q y = 0)
    (hxy : polar Q x y = 1) : Function.Injective (hyperbolicPairMap (K := K) x y) := by
  intro p q hpq
  have hpqzero : hyperbolicPairMap (K := K) x y (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hsub : (p - q).1 - (p - q).2 = 0 := by
    have := congrArg (polar Q x) hpqzero
    simpa [hyperbolicPairMap, polar_add_right, polar_smul_right, polar_self, hxQ, hxy] using this
  have hadd : (p - q).1 + (p - q).2 = 0 := by
    have := congrArg (fun z ↦ polar Q z y) hpqzero
    simpa [hyperbolicPairMap, polar_add_left, polar_smul_left, polar_self, hyQ, hxy,
      polar_comm] using this
  have hpq' : p - q = 0 := by
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
    · apply (mul_left_cancel₀ (isUnit_of_invertible (2 : K)).ne_zero)
      linear_combination hadd + hsub
    · apply (mul_left_cancel₀ (isUnit_of_invertible (2 : K)).ne_zero)
      linear_combination hadd - hsub
  exact sub_eq_zero.mp hpq'

private noncomputable def hyperbolicPairIsometryEquiv [Invertible (2 : K)]
    (Q : QuadraticForm K V) (x y : V) (hxQ : Q x = 0) (hyQ : Q y = 0)
    (hxy : polar Q x y = 1) :
    (hyperbolicPlane K).IsometryEquiv
      (Q.restrict (LinearMap.range (hyperbolicPairMap (K := K) x y))) where
  toLinearEquiv := (LinearEquiv.finTwoArrow K K).trans
    (LinearEquiv.ofInjective (hyperbolicPairMap (K := K) x y)
      (hyperbolicPairMap_injective Q hxQ hyQ hxy))
  map_app' v := by
    -- Expose the range equivalence so the quadratic-form calculation sees its underlying map.
    change Q ((v 0 + v 1) • x + (v 0 - v 1) • y) = hyperbolicPlane K v
    rw [QuadraticMap.map_add Q]
    simp only [hyperbolicPlane_apply, Q.map_smul, hxQ, hyQ, polar_smul_left,
      polar_smul_right, hxy, smul_eq_mul, mul_zero, add_zero, mul_one]
    ring

private theorem range_hyperbolicPairMap [Invertible (2 : K)] (x y : V) :
    LinearMap.range (hyperbolicPairMap (K := K) x y) = Submodule.span K {x, y} := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    exact Submodule.mem_span_pair.mpr ⟨p.1 + p.2, p.1 - p.2, rfl⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨⟨(⅟2, ⅟2), ?_⟩, ⟨(⅟2, -⅟2), ?_⟩⟩ <;>
      simp only [hyperbolicPairMap, LinearMap.coe_mk, AddHom.coe_mk, sub_self, sub_neg_eq_add,
        add_neg_cancel, invOf_two_add_invOf_two, zero_smul, one_smul, add_zero, zero_add]

/-- Two isotropic vectors $`x, y` with {lean}`polar Q x y = 1` span a hyperbolic plane. -/
theorem _root_.QuadraticForm.equivalent_restrict_span_pair_hyperbolicPlane [Invertible (2 : K)]
    (Q : QuadraticForm K V) {x y : V} (hxQ : Q x = 0) (hyQ : Q y = 0) (hxy : polar Q x y = 1) :
    (Q.restrict (Submodule.span K {x, y})).Equivalent (hyperbolicPlane K) := by
  rw [← range_hyperbolicPairMap]
  exact ⟨(hyperbolicPairIsometryEquiv Q x y hxQ hyQ hxy).symm⟩

/-- *A hyperbolic pair is linearly independent*: isotropic vectors $`e, f` with
{lean}`polar Q e f = 1` are linearly independent, over any commutative ring. -/
theorem _root_.QuadraticForm.linearIndependent_pair_of_polar_eq_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {e f : M} (he : Q e = 0)
    (hf : Q f = 0) (hef : polar Q e f = 1) : LinearIndependent R ![e, f] :=
  LinearIndependent.pair_iff.mpr fun s t hst ↦
    ⟨by simpa [polar_comm Q f e, hf, hef] using congrArg (polar Q f) hst,
      by simpa [he, hef] using congrArg (polar Q e) hst⟩

/-- In the basis of a hyperbolic pair $`e, f`, the form reads {lean}`Q (x • e + y • f) = x * y`,
over any commutative ring. -/
theorem _root_.QuadraticForm.apply_smul_add_smul_of_polar_eq_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {e f : M} (he : Q e = 0)
    (hf : Q f = 0) (hef : polar Q e f = 1) (x y : R) :
    Q (x • e + y • f) = x * y := by
  simp [QuadraticMap.map_add, QuadraticMap.map_smul, polar_smul_left, polar_smul_right, he, hf,
    hef, mul_comm y x]

/-- In the basis of a hyperbolic pair $`e, f`, the polar form reads
$`\operatorname{polar}(Q, x(e) + y(f), x'(e) + y'(f)) = x(y') + y(x')`, over any commutative ring.
-/
theorem _root_.QuadraticForm.polar_smul_add_smul_of_polar_eq_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {e f : M} (he : Q e = 0)
    (hf : Q f = 0) (hef : polar Q e f = 1) (x y x' y' : R) :
    polar Q (x • e + y • f) (x' • e + y' • f) = x * y' + y * x' := by
  simp [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, polar_self,
    polar_comm Q f e, he, hf, hef]
  ring

/-- In a finite-dimensional space, a full set of hyperbolic pairs for the polar form
gives coordinates by pairing against the opposite half. This works in any characteristic.
In characteristic two the vectors need not be isotropic for {lean}`Q`. -/
theorem _root_.QuadraticMap.eq_sum_polar_smul_add_polar_smul {ι : Type*}
    [Fintype ι] [DecidableEq ι] [FiniteDimensional K V] {Q : QuadraticForm K V} {x y : ι → V}
    (hxy : ∀ i j, polar Q (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, polar Q (x i) (x j) = 0) (hyy : ∀ i j, polar Q (y i) (y j) = 0)
    (hn : Module.finrank K V = 2 * Fintype.card ι) (u : V) :
    u = ∑ i, (polar Q u (y i) • x i + polar Q u (x i) • y i) := by
  have h := LinearMap.eq_sum_apply_smul (B := Q.polarBilin) (v := Sum.elim x y)
    (w := Sum.elim y x) (fun a b ↦ by
      rw [polarBilin_apply_apply]
      rcases a with i | i <;> rcases b with j | j
      · simp [hxy]
      · simp [hxx]
      · simp [hyy]
      · rw [Sum.elim_inr, Sum.elim_inr, polar_comm, hxy]
        simp [eq_comm])
    (by simp [hn, two_mul]) u
  simp only [polarBilin_apply_apply] at h
  rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h

/-- *A hyperbolic pair spans a plane*: on a two-dimensional space, isotropic vectors $`e, f`
with {lean}`polar Q e f = 1` span the whole space, in every characteristic. -/
theorem _root_.QuadraticForm.span_pair_eq_top_of_polar_eq_one {Q : QuadraticForm K V}
    (hV : Module.finrank K V = 2) {e f : V} (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) : Submodule.span K {e, f} = ⊤ := by
  rw [← Matrix.range_cons_cons_empty e f ![]]
  exact LinearIndependent.span_eq_top_of_card_eq_finrank
    (QuadraticForm.linearIndependent_pair_of_polar_eq_one he hf hef) (by simp [hV])

/-- *The hyperbolic pairs of a plane.* On a two-dimensional space containing a hyperbolic pair
$`e, f`, in every characteristic, every hyperbolic pair $`e', f'` (isotropic vectors with
{lean}`polar Q e' f' = 1`) is $`a e, a^{-1} f` or $`a f, a^{-1} e` for a unit $`a`: the only
isotropic lines are those of {lean}`e` and of {lean}`f`. -/
theorem _root_.QuadraticForm.exists_eq_smul_of_polar_eq_one {Q : QuadraticForm K V}
    (hV : Module.finrank K V = 2) {e f e' f' : V} (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (he' : Q e' = 0) (hf' : Q f' = 0) (hef' : polar Q e' f' = 1) :
    ∃ a : Kˣ, (e' = (a : K) • e ∧ f' = ((a⁻¹ : Kˣ) : K) • f) ∨
      (e' = (a : K) • f ∧ f' = ((a⁻¹ : Kˣ) : K) • e) := by
  have hspan := QuadraticForm.span_pair_eq_top_of_polar_eq_one hV he hf hef
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top (x := e'))
  obtain ⟨x', y', rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top (x := f'))
  rw [QuadraticForm.apply_smul_add_smul_of_polar_eq_one he hf hef] at he' hf'
  rw [QuadraticForm.polar_smul_add_smul_of_polar_eq_one he hf hef] at hef'
  rcases mul_eq_zero.mp he' with rfl | rfl
  · -- `e'` is on the line of `f`, so `f'` is on the line of `e`.
    have hy : y ≠ 0 := by rintro rfl; simp at hef'
    have hx' : x' ≠ 0 := by rintro rfl; simp at hef'
    obtain rfl : y' = 0 := (mul_eq_zero.mp hf').resolve_left hx'
    refine ⟨Units.mk0 y hy, .inr ⟨by simp, ?_⟩⟩
    simp only [zero_add, mul_zero] at hef'
    simp [eq_inv_of_mul_eq_one_right hef']
  · -- `e'` is on the line of `e`, so `f'` is on the line of `f`.
    have hx : x ≠ 0 := by rintro rfl; simp at hef'
    have hy' : y' ≠ 0 := by rintro rfl; simp at hef'
    obtain rfl : x' = 0 := (mul_eq_zero.mp hf').resolve_right hy'
    refine ⟨Units.mk0 x hx, .inl ⟨by simp, ?_⟩⟩
    simp only [zero_mul, add_zero] at hef'
    simp [eq_inv_of_mul_eq_one_right hef']

/-- A plane containing a hyperbolic pair $`w, f` (isotropic vectors with polar pairing one) is
isometric to the $`xy`-plane $`(K^2, xy)`: in the basis $`w, f` the form reads $`xy`. Unlike
{name}`QuadraticForm.equivalent_restrict_span_pair_hyperbolicPlane`, this holds in every
characteristic. -/
theorem _root_.QuadraticForm.equivalent_binaryQuadraticForm_zero_of_polar_eq_one
    (Q : QuadraticForm K V) (hV : Module.finrank K V = 2) {w f : V} (hw : Q w = 0)
    (hf : Q f = 0) (hwf : polar Q w f = 1) :
    Q.Equivalent (binaryQuadraticForm K 0 0) := by
  have hli : LinearIndependent K ![w, f] :=
    QuadraticForm.linearIndependent_pair_of_polar_eq_one hw hf hwf
  have hb : Q.basisRepr (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])) =
      binaryQuadraticForm K 0 0 := QuadraticMap.ext fun c ↦ by
    simp [basisRepr_apply, Fin.sum_univ_two, QuadraticMap.map_add, QuadraticMap.map_smul,
      polar_smul_left, polar_smul_right, hw, hf, hwf, binaryQuadraticForm_apply, mul_comm]
  exact ⟨hb ▸ Q.isometryEquivBasisRepr _⟩

/-- Two isotropic vectors $`x, y` with {lean}`polar Q x y = 1` split {lean}`Q` as the orthogonal sum
of the hyperbolic plane they span and its orthogonal complement. -/
theorem _root_.QuadraticForm.equivalent_hyperbolicPlane_prod_restrict_orthogonal
    [Invertible (2 : K)] (Q : QuadraticForm K V) {x y : V}
    (hxQ : Q x = 0) (hyQ : Q y = 0) (hxy : polar Q x y = 1) :
    Q.Equivalent ((hyperbolicPlane K).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {x, y})))) := by
  set W := Submodule.span K {x, y}
  have : FiniteDimensional K W :=
    FiniteDimensional.span_of_finite K ((Set.finite_singleton y).insert x)
  obtain ⟨eH⟩ := Q.equivalent_restrict_span_pair_hyperbolicPlane hxQ hyQ hxy
  have hcomp : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) :=
    (eH.symm.nondegenerate_iff.mp nondegenerate_hyperbolicPlane).isCompl_orthogonal
  exact QuadraticMap.Equivalent.trans
    ⟨(QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q W hcomp).symm⟩
    (QuadraticMap.Equivalent.prod ⟨eH⟩ (QuadraticMap.Equivalent.refl _))

/-- The span of a hyperbolic pair $`e, f` (isotropic vectors with {lean}`polar Q e f = 1`) is
complementary to its polar orthogonal complement, in every characteristic and with no hypothesis on
{lean}`Q`. The component of $`u` in the span is
$`\operatorname{polar}(Q, u, f) \cdot e + \operatorname{polar}(Q, u, e) \cdot f`. -/
theorem _root_.QuadraticForm.isCompl_span_pair_orthogonal_of_polar_eq_one {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {e f : M} (he : Q e = 0)
    (hf : Q f = 0) (hef : polar Q e f = 1) :
    IsCompl (Submodule.span R {e, f})
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f})) := by
  have hfe : polar Q f e = 1 := by rw [polar_comm, hef]
  refine ⟨disjoint_iff_inf_le.2 fun v ⟨hv, hv'⟩ ↦ ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun u _ ↦ ?_)⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    obtain ⟨h₁, h₂⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.1 hv'
    simp only [polarBilin_apply_apply, polar_add_right, polar_smul_right, polar_self, he, hf, hef,
      hfe, smul_eq_mul, smul_zero, mul_zero, mul_one, zero_add, add_zero] at h₁ h₂
    simp [h₁, h₂]
  · refine Submodule.mem_sup.2 ⟨polar Q u f • e + polar Q u e • f,
      Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, u - (polar Q u f • e + polar Q u e • f),
      LinearMap.BilinForm.mem_orthogonal_span_pair_iff.2 ⟨?_, ?_⟩, add_sub_cancel _ _⟩ <;>
    simp [polar_sub_right, polar_add_right, polar_smul_right, polar_self, he, hf, hef, hfe,
      polar_comm Q u]

/-- A hyperbolic pair $`e, f` splits {lean}`Q` as the orthogonal sum of the hyperbolic plane
$`[0, 0]`, spanned by {lean}`e` and {lean}`f`, and the polar orthogonal complement of their span.
Unlike {name}`QuadraticForm.equivalent_hyperbolicPlane_prod_restrict_orthogonal`, this holds in
every characteristic and with no hypothesis on {lean}`Q`. -/
theorem _root_.QuadraticForm.equivalent_binaryQuadraticForm_zero_prod_restrict_orthogonal
    {Q : QuadraticForm K V} {e f : V} (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1) :
    Q.Equivalent ((binaryQuadraticForm K 0 0).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {e, f})))) := by
  set W := Submodule.span K {e, f}
  have hli := QuadraticForm.linearIndependent_pair_of_polar_eq_one he hf hef
  have hW : Module.finrank K W = 2 := by
    rw [show W = Submodule.span K (Set.range ![e, f]) by
      rw [Matrix.range_cons_cons_empty], finrank_span_eq_card hli, Fintype.card_fin]
  have hH : (Q.restrict W).Equivalent (binaryQuadraticForm K 0 0) :=
    QuadraticForm.equivalent_binaryQuadraticForm_zero_of_polar_eq_one (Q.restrict W) hW
      (w := ⟨e, Submodule.subset_span (by simp)⟩) (f := ⟨f, Submodule.subset_span (by simp)⟩)
      he hf hef
  exact QuadraticMap.Equivalent.trans
    ⟨(QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q W
      (QuadraticForm.isCompl_span_pair_orthogonal_of_polar_eq_one he hf hef)).symm⟩
    (hH.prod (QuadraticMap.Equivalent.refl _))

/-- The orthogonal complement of the hyperbolic plane spanned by isotropic vectors $`x, y` with
{lean}`polar Q x y = 1` has codimension two. -/
theorem _root_.QuadraticForm.finrank_orthogonal_span_pair_add_two [Invertible (2 : K)]
    [FiniteDimensional K V] (Q : QuadraticForm K V) {x y : V}
    (hxQ : Q x = 0) (hyQ : Q y = 0) (hxy : polar Q x y = 1) :
    Module.finrank K
        (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {x, y})) + 2 =
      Module.finrank K V := by
  obtain ⟨e⟩ := Q.equivalent_hyperbolicPlane_prod_restrict_orthogonal hxQ hyQ hxy
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, add_comm]

/-- In a regular quadratic space, the orthogonal complement of the hyperbolic
plane spanned by isotropic vectors $`x, y` with {lean}`polar Q x y = 1` is regular. -/
theorem _root_.QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal_span_pair
    [Invertible (2 : K)] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    {x y : V} (hxQ : Q x = 0) (hyQ : Q y = 0) (hxy : polar Q x y = 1) :
    (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {x, y}))).Nondegenerate := by
  have : FiniteDimensional K (Submodule.span K {x, y}) :=
    FiniteDimensional.span_of_finite K ((Set.finite_singleton y).insert x)
  obtain ⟨eH⟩ := Q.equivalent_restrict_span_pair_hyperbolicPlane hxQ hyQ hxy
  exact hQ.nondegenerate_restrict_orthogonal
    (eH.symm.nondegenerate_iff.mp nondegenerate_hyperbolicPlane)

/-- Over a field in which two is invertible, every finite-dimensional nondegenerate isotropic
quadratic form splits as the orthogonal sum of a hyperbolic plane and a nondegenerate diagonal
form. -/
theorem exists_hyperbolicPlane_prod_equivalent [FiniteDimensional K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hiso : ¬Q.Anisotropic) :
    ∃ p : RegularFormPresentation K,
      Q.Equivalent ((hyperbolicPlane K).prod (presentedForm p)) := by
  obtain ⟨x, y, -, hxQ, hyQ, hxy⟩ :=
    exists_isotropic_pair_of_radical_eq_bot hQ.radical_eq_bot hiso
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent _
    (hQ.nondegenerate_restrict_orthogonal_span_pair hxQ hyQ hxy)
  exact ⟨p, (Q.equivalent_hyperbolicPlane_prod_restrict_orthogonal hxQ hyQ hxy).trans
    (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hp)⟩

end TauCeti
