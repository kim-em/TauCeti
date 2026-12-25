/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
public import TauCeti.LinearAlgebra.TensorProduct.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The generator dictionary of the dimension-raising equivalence

Mathlib's {name}`CliffordAlgebra.equivEven` identifies a Clifford algebra $`C\ell(M, Q)` with the
even subalgebra of $`C\ell(M \times R, Q')`, where $`Q' =` {name}`CliffordAlgebra.EquivEven.Q'` $`Q`
sends $`(m, r)` to $`Q m - r^2`. The new direction is spanned by $`e_0 =`
{name}`CliffordAlgebra.EquivEven.e0` $`Q`, with $`e_0^2 = -1`, and the vector $`m` is sent to
$`e_0 v(m)`, where $`v(m) = \iota Q' (m, 0)` ({name}`CliffordAlgebra.toEven_ι`). For the
negative-metric convention $`Q = -g` of spin geometry the form $`Q'` is again negative definite,
$`Q' (m, r) = -(g(m, m) + r^2)`, so this is the identification $`C\ell_n \cong C\ell^0_{n+1}` used
to compare odd-dimensional Clifford modules with even-dimensional ones.

This file writes that identification in terms of the Clifford algebra homomorphism
{name}`CliffordAlgebra.map` ({name}`QuadraticMap.Isometry.inl` $`Q`), from $`C\ell(M, Q)` to
$`C\ell(M \times R, Q')`, induced by the inclusion $`M \to M \times R`, which sends $`\iota Q m` to
$`v(m)`. An even element $`x^0` is sent to its own image $`x^0`, and an odd element $`x^1` to
$`e_0 x^1`, so a general element $`x^0 + x^1` is sent to $`x^0 + e_0 x^1`. The grade involution
of $`C\ell(M, Q)` corresponds to conjugation by the unit $`e_0`, whose inverse is $`-e_0`. In
particular the volume element $`e_1 \cdots e_n` of an odd number of vectors is sent to
$`e_0 e_1 \cdots e_n = -(e_1 \cdots e_n e_0)`, minus the volume element of the list
$`e_1, \ldots, e_n, e_0`. After complexification and the normalization
$`\omega_{\mathbb{C}} = i^{\mathcal{l}+1} e_1 \cdots e_n` for $`n = 2\mathcal{l} + 1`, this sign is
what makes the odd-dimensional volume element correspond to minus the chirality element of
$`M \times R` in that order.

The last part of the file sets up that complexification for a real inner product space $`V`. On the
$`L^2` product $`V \oplus \mathbb{R} =` {name}`WithLp` $`2\ (V \times \mathbb{R})`, a form $`Q_1`
agreeing with $`Q'` has polar form $`((m, r), (m', r')) \mapsto B_Q(m, m') - r r'`, and appending
the new unit vector $`e_0` to a $`Q`-orthogonal orthonormal basis of $`V` gives a $`Q_1`-orthogonal
basis of $`V \oplus \mathbb{R}`. The quadratic isometry
{forward}`CliffordAlgebra.EquivEven.complexProdIsometryEquiv` between
$`\mathbb{C} \otimes (V \oplus \mathbb{R})` with $`{Q_1}_{\mathbb{C}}` and
$`(\mathbb{C} \otimes V) \times \mathbb{C}` with $`Q'(Q_{\mathbb{C}})` identifies the target of
$`\operatorname{toEven}(Q_{\mathbb{C}})` with the complexified Clifford algebra of
$`V \oplus \mathbb{R}`, and the resulting map
$`\psi : C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}}) \to C\ell(\mathbb{C} \otimes (V \oplus \mathbb{R}), {Q_1}_{\mathbb{C}})`
sends $`c(v)` to $`c(e_0) c(v)`.

## Main definitions

* {forward}`CliffordAlgebra.EquivEven.complexProdIsometryEquiv`: the quadratic isometry
  $`\mathbb{C} \otimes (V \oplus \mathbb{R}) \simeq (\mathbb{C} \otimes V) \times \mathbb{C}` from
  $`{Q_1}_{\mathbb{C}}` to $`Q'(Q_{\mathbb{C}})`.

## Main results

* {forward}`CliffordAlgebra.EquivEven.e0_mul_map_inl`: $`e_0` conjugates the image of $`C\ell(M, Q)`
  by the grade involution.
* {forward}`CliffordAlgebra.coe_toEven_of_mem_even`: an even element is sent to its image under the
  inclusion.
* {forward}`CliffordAlgebra.coe_toEven_of_mem_odd`: an odd element $`x` is sent to $`e_0 x`.
* {forward}`CliffordAlgebra.coe_toEven_involute`: the grade involution becomes conjugation by
  $`e_0`.
* {forward}`CliffordAlgebra.coe_toEven_prod_map_ι_of_even_length` and
  {forward}`CliffordAlgebra.coe_toEven_prod_map_ι_of_odd_length`: an even ordered product of vectors
  is sent to the same product, and an odd one to minus the product with $`e_0` appended.
* {forward}`CliffordAlgebra.EquivEven.associated_apply_eq_associated_sub_mul`: the polar form of
  $`Q_1` on $`V \oplus \mathbb{R}`.
* {forward}`CliffordAlgebra.EquivEven.isOrthoᵢ_associated_prod_singleton`: appending $`e_0` to a
  $`Q`-orthogonal basis of $`V` gives a $`Q_1`-orthogonal basis of $`V \oplus \mathbb{R}`.
* {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_ι`: $`\psi(c(v)) = c(e_0) c(v)`.
* {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_prod_of_odd_length` and
  {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_prod_eq_neg_mul_of_odd_length`: $`\psi`
  on an odd ordered product of real vectors.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §3.
-/

public section

namespace CliffordAlgebra

open EquivEven

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

namespace EquivEven

/-- Left multiplication by $`e_0` twice is negation, since $`e_0^2 = -1`. -/
@[simp]
theorem e0_mul_e0_mul (y : CliffordAlgebra (Q' Q)) : e0 Q * (e0 Q * y) = -y := by
  rw [← mul_assoc, e0_mul_e0, neg_one_mul]

/-- The inclusion $`M \to M \times R` sends the generator {lean}`ι Q m` to $`v(m)`. -/
theorem map_inl_ι (m : M) :
    map (QuadraticMap.Isometry.inl Q (-QuadraticMap.sq)) (ι Q m) = v Q m := by
  rw [map_apply_ι, QuadraticMap.Isometry.inl_apply, v, LinearMap.comp_apply, LinearMap.inl_apply]

/-- The inclusion $`M \to M \times R` sends the ordered product $`\iota m_1 \cdots \iota m_n` to
$`v(m_1) \cdots v(m_n)`. -/
theorem map_inl_prod_map_ι (l : List M) :
    map (QuadraticMap.Isometry.inl Q (-QuadraticMap.sq)) (l.map (ι Q)).prod =
      (l.map (v Q)).prod := by
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_inl_ι]

/-- *$`e_0` conjugates the image of $`C\ell(M, Q)` by the grade involution*: for every {lean}`x`,
$`e_0 x = \hat{x} e_0` in $`C\ell(M \times R, Q')`, where $`\hat{x} = \operatorname{involute}(x)`.
-/
theorem e0_mul_map_inl (x : CliffordAlgebra Q) :
    e0 Q * map (QuadraticMap.Isometry.inl Q (-QuadraticMap.sq)) x =
      map (QuadraticMap.Isometry.inl Q (-QuadraticMap.sq)) (involute x) * e0 Q := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι m => rw [involute_ι, map_neg, map_inl_ι, neg_mul, neg_v_mul_e0]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul, ← mul_assoc, hx]
    simp only [mul_assoc, hy]

end EquivEven

/-- *An even element is sent to its own image*: for {lean}`x` in the even part of $`C\ell(M, Q)`,
the dimension-raising equivalence sends {lean}`x` to its image under the inclusion
$`M \to M \times R`.
-/
theorem coe_toEven_of_mem_even {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    (toEven Q x : CliffordAlgebra (Q' Q)) =
      map (QuadraticMap.Isometry.inl Q (-QuadraticMap.sq)) x := by
  induction x, hx using even_induction with
  | algebraMap r => simp
  | add x y _ _ ihx ihy => simp only [map_add, Subalgebra.coe_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    simp only [map_mul, Subalgebra.coe_mul, toEven_ι, ih, map_inl_ι]
    rw [← mul_assoc (e0 Q * v Q m₁), e0_mul_v_mul_e0]

/-- *An odd element {lean}`x` is sent to $`e_0 x`*: for {lean}`x` in the odd part of $`C\ell(M, Q)`,
the dimension-raising equivalence sends {lean}`x` to $`e_0` times its image under the inclusion
$`M \to M \times R`. -/
theorem coe_toEven_of_mem_odd {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    (toEven Q x : CliffordAlgebra (Q' Q)) =
      e0 Q * map (QuadraticMap.Isometry.inl Q (-QuadraticMap.sq)) x := by
  induction x, hx using odd_induction with
  | ι m => rw [toEven_ι, map_inl_ι]
  | add x y _ _ ihx ihy => simp only [map_add, Subalgebra.coe_add, mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have h := e0_mul_map_inl (ι Q m₁ * ι Q m₂)
    simp only [map_mul, involute_ι, neg_mul_neg, map_inl_ι] at h
    simp only [map_mul, Subalgebra.coe_mul, toEven_ι, ih, map_inl_ι]
    rw [← mul_assoc (e0 Q * v Q m₁), e0_mul_v_mul_e0, ← mul_assoc (e0 Q), h]
    simp only [mul_assoc]

/-- *The grade involution becomes conjugation by $`e_0`*: since $`e_0^{-1} = -e_0`, the
dimension-raising equivalence sends $`\hat{x} = \operatorname{involute}(x)` to
$`e_0 x e_0^{-1} = -(e_0 x e_0)`. -/
theorem coe_toEven_involute (x : CliffordAlgebra Q) :
    (toEven Q (involute x) : CliffordAlgebra (Q' Q)) =
      -(e0 Q * toEven Q x * e0 Q) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes r (e0 Q), mul_assoc]
  | ι m => simp [toEven_ι, ← neg_e0_mul_v]
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy, mul_add, add_mul, neg_add]
  | mul x y hx hy => simp [hx, hy, mul_assoc]

/-- *An even ordered product of vectors is sent to the same product in $`C\ell(M \times R, Q')`.* -/
theorem coe_toEven_prod_map_ι_of_even_length {l : List M} (hl : Even l.length) :
    (toEven Q (l.map (ι Q)).prod : CliffordAlgebra (Q' Q)) = (l.map (v Q)).prod := by
  rw [coe_toEven_of_mem_even (prod_map_ι_mem_evenOdd_zero_of_even_length hl), map_inl_prod_map_ι]

/-- *An odd ordered product of vectors is sent to minus the product with $`e_0` appended*: for
$`l = [m_1, \ldots, m_n]` with $`n` odd, the image of $`\iota m_1 \cdots \iota m_n` is
$`e_0 v(m_1) \cdots v(m_n) = -(v(m_1) \cdots v(m_n) e_0)`. For an orthogonal basis this is the
volume element of {lean}`M` going to minus the volume element of $`M \times R` in the order that
puts $`e_0` last. -/
theorem coe_toEven_prod_map_ι_of_odd_length {l : List M} (hl : Odd l.length) :
    (toEven Q (l.map (ι Q)).prod : CliffordAlgebra (Q' Q)) = -((l.map (v Q)).prod * e0 Q) := by
  have hodd := prod_map_ι_mem_evenOdd_one_of_odd_length (Q := Q) hl
  rw [coe_toEven_of_mem_odd hodd, e0_mul_map_inl, involute_eq_of_mem_odd hodd, map_neg,
    neg_mul, map_inl_prod_map_ι]

end CliffordAlgebra

/-! ### Complexifying $`V \oplus \mathbb{R}` -/

noncomputable section

open scoped TensorProduct

namespace CliffordAlgebra.EquivEven

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {Q₁ : QuadraticForm ℝ (WithLp 2 (V × ℝ))}

/-- For the negative-metric convention $`Q(v) = -\|v\|^2`, the form {lean}`Q' Q` on the $`L^2`
product $`V \oplus \mathbb{R}` is again $`x \mapsto -\|x\|^2`, so $`Q_1(x) = -\|x\|^2` satisfies the
hypothesis $`Q_1(x) = Q'(Q)(\operatorname{ofLp}(x))` of the results below. -/
theorem Q'_ofLp_eq_neg_norm_sq (hQ : ∀ v, Q v = -‖v‖ ^ 2) (x : WithLp 2 (V × ℝ)) :
    Q' Q (WithLp.ofLp x) = -‖x‖ ^ 2 := by
  simp only [Q'_apply, hQ, WithLp.prod_norm_sq_eq_of_L2, WithLp.ofLp_fst, WithLp.ofLp_snd,
    Real.norm_eq_abs, sq_abs]
  ring

variable (hQ₁ : ∀ x, Q₁ x = Q' Q (WithLp.ofLp x))
include hQ₁

/-- *The polar form on $`V \oplus \mathbb{R}`*: the polar form of $`Q_1 (m, r) = Q m - r^2` is
$`((m, r), (m', r')) \mapsto B_Q(m, m') - r r'`. -/
theorem associated_apply_eq_associated_sub_mul (x y : WithLp 2 (V × ℝ)) :
    QuadraticMap.associated Q₁ x y =
      QuadraticMap.associated Q (WithLp.ofLp x).1 (WithLp.ofLp y).1 -
        (WithLp.ofLp x).2 * (WithLp.ofLp y).2 := by
  have hcomp : Q₁ = (Q' Q).comp (WithLp.linearEquiv 2 ℝ (V × ℝ)).toLinearMap :=
    QuadraticMap.ext fun x ↦ by
      rw [hQ₁, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv]
  rw [hcomp, QuadraticMap.associated_comp, QuadraticMap.associated_prod]
  simp [sub_eq_add_neg]

/-- *Appending $`e_0` to an orthogonal basis*: appending $`e_0 = (0, 1)` to a {lean}`Q`-orthogonal
orthonormal basis of {lean}`V` gives a {lean}`Q₁`-orthogonal basis of $`V \oplus \mathbb{R}`, in any
indexing. -/
theorem isOrthoᵢ_associated_prod_singleton {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis)
    {κ : Type*} [Fintype κ] (e : ι ⊕ Fin 1 ≃ κ) :
    (QuadraticMap.associated Q₁).IsOrthoᵢ
      ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex e).toBasis := by
  rw [LinearMap.isOrthoᵢ_def] at hQb ⊢
  intro i j hij
  have hij' : e.symm i ≠ e.symm j := e.symm.injective.ne hij
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply,
    associated_apply_eq_associated_sub_mul hQ₁]
  generalize e.symm i = p, e.symm j = q at hij'
  rcases p with p | p <;> rcases q with q | q
  · simpa using hQb p q (Sum.inl.inj_iff.not.1 hij')
  · simp
  · simp
  · exact absurd (congrArg Sum.inr (Subsingleton.elim p q)) hij'

/-- *The complexification of $`V \oplus \mathbb{R}`*: when {lean}`Q₁` is the form
$`Q_1 (m, r) = Q m - r^2` on the $`L^2` product $`V \oplus \mathbb{R}`, the map
$`z \otimes (m, r) \mapsto (z \otimes m, r z)` is a quadratic isometry from
$`\mathbb{C} \otimes (V \oplus \mathbb{R})` with $`{Q_1}_{\mathbb{C}}` onto
$`(\mathbb{C} \otimes V) \times \mathbb{C}` with $`Q'(Q_{\mathbb{C}})`, the form Mathlib's
{name}`CliffordAlgebra.toEven` uses for $`Q_{\mathbb{C}}`. The underlying linear equivalence is
{name}`TensorProduct.prodRightRid` after the base change of {name}`WithLp.linearEquiv`. -/
def complexProdIsometryEquiv : (Q₁.baseChange ℂ).IsometryEquiv (Q' (Q.baseChange ℂ)) :=
  let e := (WithLp.linearEquiv 2 ℝ (V × ℝ)).baseChange ℝ ℂ _ _ ≪≫ₗ
    TensorProduct.prodRightRid ℝ ℂ ℂ V
  { toLinearEquiv := e
    map_app' := by
      have h : (Q' (Q.baseChange ℂ)).comp e.toLinearMap = Q₁.baseChange ℂ := by
        ext x
        simp [e, hQ₁, Algebra.smul_def]
      exact fun x ↦ congr($h x) }

@[simp]
theorem complexProdIsometryEquiv_tmul (z : ℂ) (x : WithLp 2 (V × ℝ)) :
    complexProdIsometryEquiv hQ₁ (z ⊗ₜ x) = (z ⊗ₜ (WithLp.ofLp x).1, (WithLp.ofLp x).2 • z) := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  simp [complexProdIsometryEquiv]

/-- The Clifford algebra equivalence induced by {name}`complexProdIsometryEquiv` sends
$`v(z \otimes m)`, the generator of $`(z \otimes m, 0)`, to the generator of $`z \otimes (m, 0)`.
This is not a {tactic}`simp` lemma, because {tactic}`simp` rewrites
$`\operatorname{equivOfIsometry}(e, x)` to $`\operatorname{map}(e, x)` by
{name}`equivOfIsometry_apply`. -/
theorem equivOfIsometry_v (z : ℂ) (m : V) :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm (v (Q.baseChange ℂ) (z ⊗ₜ m)) =
      ι (Q₁.baseChange ℂ) (z ⊗ₜ WithLp.toLp 2 (m, 0)) := by
  rw [v, LinearMap.comp_apply, LinearMap.inl_apply, equivOfIsometry_apply, map_apply_ι]
  exact congrArg _ ((QuadraticMap.IsometryEquiv.symm_apply_eq _).2 (by simp))

/-- The Clifford algebra equivalence induced by {name}`complexProdIsometryEquiv` sends $`e_0`, the
generator of $`(0, 1)`, to the generator of $`1 \otimes (0, 1)`. Like
{name}`CliffordAlgebra.EquivEven.equivOfIsometry_v`, this is not a {tactic}`simp` lemma. -/
theorem equivOfIsometry_e0 :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm (e0 (Q.baseChange ℂ)) =
      ι (Q₁.baseChange ℂ) (1 ⊗ₜ WithLp.toLp 2 (0, 1)) := by
  rw [e0, equivOfIsometry_apply, map_apply_ι]
  exact congrArg _ ((QuadraticMap.IsometryEquiv.symm_apply_eq _).2 (by simp))

/-- *The complexified dimension-raising map on generators*:
$`\psi(c(z \otimes m)) = c(e_0) c(z \otimes m)`, where $`e_0 = 1 \otimes (0, 1)` and {lean}`m` is
included in $`V \oplus \mathbb{R}` as $`(m, 0)`. -/
theorem equivOfIsometry_toEven_ι (z : ℂ) (m : V) :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm
        (toEven (Q.baseChange ℂ) (ι (Q.baseChange ℂ) (z ⊗ₜ m))) =
      ι (Q₁.baseChange ℂ) (1 ⊗ₜ WithLp.toLp 2 (0, 1)) *
        ι (Q₁.baseChange ℂ) (z ⊗ₜ WithLp.toLp 2 (m, 0)) := by
  rw [toEven_ι, map_mul, equivOfIsometry_e0, equivOfIsometry_v]

/-- *The complexified dimension-raising map on an odd product of real vectors*:
$`\psi(c(m_1) \cdots c(m_n)) = c(e_0) c(m_1) \cdots c(m_n)` for $`n` odd. -/
theorem equivOfIsometry_toEven_prod_of_odd_length {l : List V} (hl : Odd l.length) :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm
        (toEven (Q.baseChange ℂ) ((l.map fun m ↦ ι (Q.baseChange ℂ) (1 ⊗ₜ m)).prod)) =
      ι (Q₁.baseChange ℂ) (1 ⊗ₜ WithLp.toLp 2 (0, 1)) *
        (l.map fun m ↦ ι (Q₁.baseChange ℂ) (1 ⊗ₜ WithLp.toLp 2 (m, 0))).prod := by
  have h := coe_toEven_of_mem_odd (prod_map_ι_mem_evenOdd_one_of_odd_length
    (Q := Q.baseChange ℂ) (l := l.map ((1 : ℂ) ⊗ₜ ·)) (by simpa using hl))
  rw [map_inl_prod_map_ι] at h
  simp only [List.map_map, Function.comp_def] at h
  rw [h, map_mul, equivOfIsometry_e0, map_list_prod, List.map_map]
  simp only [Function.comp_def, equivOfIsometry_v]

/-- *The same product with $`c(e_0)` moved to the end*:
$`\psi(c(m_1) \cdots c(m_n)) = -c(m_1) \cdots c(m_n) c(e_0)` for $`n` odd. -/
theorem equivOfIsometry_toEven_prod_eq_neg_mul_of_odd_length {l : List V} (hl : Odd l.length) :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm
        (toEven (Q.baseChange ℂ) ((l.map fun m ↦ ι (Q.baseChange ℂ) (1 ⊗ₜ m)).prod)) =
      -((l.map fun m ↦ ι (Q₁.baseChange ℂ) (1 ⊗ₜ WithLp.toLp 2 (m, 0))).prod *
        ι (Q₁.baseChange ℂ) (1 ⊗ₜ WithLp.toLp 2 (0, 1))) := by
  have h := coe_toEven_prod_map_ι_of_odd_length (Q := Q.baseChange ℂ)
    (l := l.map ((1 : ℂ) ⊗ₜ ·)) (by simpa using hl)
  simp only [List.map_map, Function.comp_def] at h
  rw [h, map_neg, map_mul, equivOfIsometry_e0, map_list_prod, List.map_map]
  simp only [Function.comp_def, equivOfIsometry_v]

end CliffordAlgebra.EquivEven

end
