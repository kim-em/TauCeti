/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Complexification
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dual
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Oriented
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized complex volume element of an oriented Euclidean space

Let $`V` be an oriented real inner product space of dimension $`n` and $`Q` a quadratic form on
$`V`. For the geometric convention $`Q(v) = -\|v\|^2`, so that
$`c(v) c(w) + c(w) c(v) = -2 \langle v, w \rangle`, the *normalized complex volume element* is

  $`\Gamma = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)`

in the complexified Clifford algebra $`C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})`, for any
positively oriented orthonormal basis $`e`. It is defined without a frame, as
$`i^{\lfloor (n + 1) / 2 \rfloor}` times the image of the real volume element
{name}`CliffordAlgebra.volumeElement` of $`Q` and $`o`, so the frame formula
{forward}`CliffordAlgebra.complexVolume_eq` is its independence under orientation-preserving
orthonormal changes of frame, and reversing the orientation changes its sign.

In even dimension $`n = 2\mathcal{l}` this is $`\Gamma = i^{\mathcal{l}} c(e_1) \cdots c(e_{2l})`,
the chirality operator: it anticommutes with every vector, so its $`\pm1` eigenspaces in a Clifford
module are exchanged by Clifford multiplication, and conjugation by $`\Gamma` is the grade
involution. In odd dimension $`n = 2\mathcal{l} + 1` it is
$`\omega_{\mathbb{C}} = i^{\mathcal{l} + 1} c(e_1) \cdots c(e_n)`, a central element whose $`\pm1`
eigenspaces separate the two irreducible Clifford modules. The power of $`i` is chosen so that
$`\Gamma` squares to $`1` and is fixed by the conjugate-linear Clifford involution
{name}`CliffordAlgebra.conjStar`, so that it acts as a self-adjoint involution in every
$`*`-representation. The complex-linear Clifford conjugation {name}`star` instead multiplies it by
$`(-1)^{\lfloor (n + 1) / 2 \rfloor}`. In rank zero, $`\Gamma` is $`1` for the positive orientation
and $`-1` for the negative one.

## Main definitions

* {forward}`CliffordAlgebra.complexVolume` of $`Q` and $`o`: the normalized complex volume element
  $`\Gamma` of $`C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})`.

## Main results

* {forward}`CliffordAlgebra.complexVolume_eq`:
  $`\Gamma = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)` for every positively oriented
  orthonormal basis $`e` that is orthogonal for $`Q`, and
  {forward}`CliffordAlgebra.complexVolume_eq_prod_pairs`: in dimension $`2\mathcal{l}` it groups as
  $`\Gamma = i^{\mathcal{l}} (c(e_1) c(e_2)) \cdots (c(e_2\mathcal{l}_{-1}) c(e_2\mathcal{l}))`,
  while {forward}`CliffordAlgebra.complexVolume_eq_prod_pairs_mul`: in dimension $`2\mathcal{l} + 1`
  it groups as
  $`\omega_{\mathbb{C}} = i^{\mathcal{l} + 1} (c(e_1) c(e_2)) \cdots (c(e_2\mathcal{l}_{-1}) c(e_2\mathcal{l})) c(e_2\mathcal{l}_{+1})`.
* {forward}`CliffordAlgebra.ofBaseChangeAux_volumeElement`: conversely, the real volume element is
  $`(-i)^{\lfloor (n + 1) / 2 \rfloor} \Gamma`.
* {forward}`CliffordAlgebra.complexVolume_neg_orientation`: reversing the orientation negates
  $`\Gamma`, and {forward}`CliffordAlgebra.complexVolume_positiveOrientation`: in rank zero,
  $`\Gamma = 1`.
* {forward}`CliffordAlgebra.map_complexVolume`: the complexification of an isometry of quadratic
  forms that also preserves the norms carries $`\Gamma` to $`\Gamma` for the transported
  orientation.
* {forward}`CliffordAlgebra.complexVolume_mul_self`: $`\Gamma^2 = 1` for $`Q(v) = -\|v\|^2`, while
  {forward}`CliffordAlgebra.complexVolume_mul_self_of_forall_eq_zero`: $`\Gamma^2 = 0` for the zero
  form in positive dimension.
* {forward}`CliffordAlgebra.complexVolume_smul_complexVolume_smul`,
  {forward}`CliffordAlgebra.lsmul_complexVolume_involutive`: $`\Gamma` acts as an involution on
  every module, {forward}`CliffordAlgebra.map_complexVolume_mul_self`,
  {forward}`CliffordAlgebra.map_complexVolume_pow_of_even`, and
  {forward}`AlgHom.involutive_complexVolume`: in every representation.
* {forward}`CliffordAlgebra.conjStar_complexVolume`: $`\Gamma` is fixed by the conjugate-linear
  Clifford involution, while {forward}`CliffordAlgebra.star_complexVolume` computes the
  complex-linear Clifford conjugation
  $`\operatorname{star}(\Gamma) = (-1)^{\lfloor (n + 1) / 2 \rfloor} \Gamma`; in dimension
  $`2\mathcal{l}` this is $`(-1)^{\mathcal{l}} \Gamma`.
* {forward}`CliffordAlgebra.complexVolume_mul_eq_involute_mul`: in even dimension,
  $`\Gamma(x) = \operatorname{involute}(x, \Gamma)`; hence $`\Gamma` anticommutes with odd elements
  ({forward}`CliffordAlgebra.complexVolume_mul_of_mem_odd`), in particular with vectors
  ({forward}`CliffordAlgebra.complexVolume_mul_ι_of_even`), also in every representation
  ({forward}`CliffordAlgebra.map_complexVolume_mul_map_ι`). For $`Q(v) = -\|v\|^2`, conjugation by
  $`\Gamma` is the grade involution
  ({forward}`CliffordAlgebra.complexVolume_mul_mul_complexVolume`).
* {forward}`CliffordAlgebra.complexVolume_mem_center`: in odd dimension, $`\Gamma` is central.
* {forward}`CliffordAlgebra.commute_complexVolume_of_mem_even`: in every dimension, $`\Gamma`
  commutes with even elements.

Only $`\Gamma^2 = 1` and the statements built on it assume $`Q(v) = -\|v\|^2`; the zero-form square
assumes $`Q = 0`, and the others hold for every $`Q`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5.
* L. Nicolaescu, _Lectures on the Geometry of Manifolds_, the chapter on Clifford modules.
-/

public section

noncomputable section

open Module
open scoped TensorProduct ComplexConjugate

namespace CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)]

variable (Q : QuadraticForm ℝ V) (o : Orientation ℝ V (Fin n))

/-- The normalized complex volume element
$`\Gamma = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)` of the complexified Clifford
algebra of an oriented real inner product space of dimension {lean}`n`, for any positively oriented
orthonormal basis $`e` that is orthogonal for {lean}`Q`
({forward}`CliffordAlgebra.complexVolume_eq`). It is fixed by {name}`CliffordAlgebra.conjStar`; in
even dimension it anticommutes with every vector, and in odd dimension it is central. For
$`Q(v) = -\|v\|^2` it squares to $`1`, so in even dimension it is the chirality operator. -/
def complexVolume : CliffordAlgebra (Q.baseChange ℂ) :=
  Complex.I ^ ((n + 1) / 2) • ofBaseChangeAux ℂ Q (volumeElement Q o)

/-- Unfolding lemma for {name}`CliffordAlgebra.complexVolume`. -/
theorem complexVolume_def :
    complexVolume Q o = Complex.I ^ ((n + 1) / 2) • ofBaseChangeAux ℂ Q (volumeElement Q o) :=
  (rfl)

variable {Q}

/-- The real volume element is $`(-i)^{\lfloor (n + 1) / 2 \rfloor} \Gamma` in the complexified
Clifford algebra; in dimension two it is $`-i \Gamma`. -/
theorem ofBaseChangeAux_volumeElement :
    ofBaseChangeAux ℂ Q (volumeElement Q o) = (-Complex.I) ^ ((n + 1) / 2) • complexVolume Q o := by
  rw [complexVolume_def, smul_smul, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow,
    one_smul]

/-- Reversing the orientation negates the normalized complex volume element. -/
@[simp]
theorem complexVolume_neg_orientation : complexVolume Q (-o) = -complexVolume Q o := by
  simp [complexVolume_def]

/-- *Frame independence of $`\Gamma`*:
$`\Gamma = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)` for every positively oriented
orthonormal basis $`e` that is orthogonal for {lean}`Q`, for instance for $`Q(v) = -\|v\|^2`
({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis")}`OrthonormalBasis.isOrthoᵢ_associated`).
-/
theorem complexVolume_eq (b : OrthonormalBasis (Fin n) ℝ V) (hb : b.toBasis.orientation = o)
    (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis) :
    complexVolume Q o = Complex.I ^ ((n + 1) / 2) •
      (((List.finRange n).map b).map fun v ↦ ι (Q.baseChange ℂ) (1 ⊗ₜ v)).prod := by
  simp [complexVolume_def, volumeElement_eq o b hb hQb, map_list_prod, Function.comp_def]

/-- *$`\Gamma` as a product of adjacent pairs*: in dimension $`2\mathcal{l}`,
$`\Gamma = i^{\mathcal{l}} (c(e_1) c(e_2)) \cdots (c(e_2\mathcal{l}_{-1}) c(e_2\mathcal{l}))` for
every positively oriented orthonormal basis $`e` that is orthogonal for {lean}`Q`. -/
theorem complexVolume_eq_prod_pairs {ℓ : ℕ} [Fact (finrank ℝ V = 2 * ℓ)]
    {o : Orientation ℝ V (Fin (2 * ℓ))} (b : OrthonormalBasis (Fin (2 * ℓ)) ℝ V)
    (hb : b.toBasis.orientation = o) (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis) :
    complexVolume Q o = Complex.I ^ ℓ • (List.ofFn fun k : Fin ℓ ↦
      ι (Q.baseChange ℂ) (1 ⊗ₜ b ⟨2 * k, by omega⟩) *
        ι (Q.baseChange ℂ) (1 ⊗ₜ b ⟨2 * k + 1, by omega⟩)).prod := by
  rw [complexVolume_eq o b hb hQb, List.map_map, ← List.ofFn_eq_map, List.ofFn_mul',
    List.prod_flatten, List.map_ofFn, show (2 * ℓ + 1) / 2 = ℓ by omega]
  simp [List.ofFn_succ, Function.comp_def]

/-- *$`\omega_{\mathbb{C}}` as a product of adjacent pairs and a last vector*: in dimension
$`2\mathcal{l} + 1`,
$`\omega_{\mathbb{C}} = i^{\mathcal{l} + 1} (c(e_1) c(e_2)) \cdots (c(e_2\mathcal{l}_{-1}) c(e_2\mathcal{l})) c(e_2\mathcal{l}_{+1})`
for every positively oriented orthonormal basis $`e` that is orthogonal for {lean}`Q`. -/
theorem complexVolume_eq_prod_pairs_mul {ℓ : ℕ} [Fact (finrank ℝ V = 2 * ℓ + 1)]
    {o : Orientation ℝ V (Fin (2 * ℓ + 1))} (b : OrthonormalBasis (Fin (2 * ℓ + 1)) ℝ V)
    (hb : b.toBasis.orientation = o) (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis) :
    complexVolume Q o = Complex.I ^ (ℓ + 1) • ((List.ofFn fun k : Fin ℓ ↦
      ι (Q.baseChange ℂ) (1 ⊗ₜ b ⟨2 * k, by omega⟩) *
        ι (Q.baseChange ℂ) (1 ⊗ₜ b ⟨2 * k + 1, by omega⟩)).prod *
      ι (Q.baseChange ℂ) (1 ⊗ₜ b (Fin.last (2 * ℓ)))) := by
  rw [complexVolume_eq o b hb hQb, List.finRange_succ_last,
    show (2 * ℓ + 1 + 1) / 2 = ℓ + 1 by omega]
  simp [List.prod_append, ← List.ofFn_eq_map, List.ofFn_mul', List.prod_flatten, List.ofFn_succ,
    Function.comp_def]

/-- *The normalized complex volume element in rank zero*: for the positive orientation of a
zero-dimensional space, $`\Gamma = 1`. By {name}`CliffordAlgebra.complexVolume_neg_orientation`, the
negative orientation gives $`\Gamma = -1`. -/
@[simp]
theorem complexVolume_positiveOrientation [Fact (finrank ℝ V = 0)] :
    complexVolume Q (positiveOrientation : Orientation ℝ V (Fin 0)) = 1 := by
  rw [complexVolume_eq _ ((stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out))
    (Basis.orientation_isEmpty _) fun i ↦ i.elim0]
  simp

section Naturality

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [Fact (finrank ℝ V' = n)] {Q' : QuadraticForm ℝ V'}

/-- *Naturality of $`\Gamma`*: the complexification of an isometric equivalence {lean}`e` of the
quadratic forms that also preserves the norms carries $`\Gamma` for {lean}`o` to $`\Gamma` for the
transported orientation. In particular an orientation-preserving isometry of {lean}`V` fixing
{lean}`Q` fixes $`\Gamma`, while an orientation-reversing one negates it
({name}`CliffordAlgebra.complexVolume_neg_orientation`). -/
theorem map_complexVolume (e : Q.IsometryEquiv Q') (he : ∀ v, ‖e v‖ = ‖v‖) :
    map (e.toIsometry.baseChange ℂ) (complexVolume Q o) =
      complexVolume Q' (o.map (Fin n) e.toLinearEquiv) := by
  rw [complexVolume_def, complexVolume_def, map_smul, ← QuadraticMap.Isometry.ofBaseChangeAux_map,
    map_volumeElement o e he]

end Naturality

/-- The grade involution multiplies $`\Gamma` by $`(-1)^n`. -/
@[simp]
theorem involute_complexVolume :
    involute (complexVolume Q o) = (-1 : ℂ) ^ n • complexVolume Q o := by
  rw [complexVolume_def, map_smul, ← ofBaseChangeAux_involute, involute_volumeElement, map_smul,
    smul_comm]
  norm_cast

/-- Reversal multiplies $`\Gamma` by $`(-1)^{\lfloor n / 2 \rfloor}`. -/
@[simp]
theorem reverse_complexVolume :
    reverse (complexVolume Q o) = (-1 : ℂ) ^ (n / 2) • complexVolume Q o := by
  rw [complexVolume_def, map_smul, ← ofBaseChangeAux_reverse, reverse_volumeElement, map_smul,
    smul_comm]
  norm_cast

/-- Complex-linear Clifford conjugation multiplies $`\Gamma` by
$`(-1)^{\lfloor (n + 1) / 2 \rfloor}`; in dimension $`2\mathcal{l}` this is
$`\operatorname{star}(\Gamma) = (-1)^{\ell} \Gamma`. -/
@[simp]
theorem star_complexVolume :
    star (complexVolume Q o) = (-1 : ℂ) ^ ((n + 1) / 2) • complexVolume Q o := by
  rw [complexVolume_def, star_smul, ← ofBaseChangeAux_star, star_volumeElement, map_smul,
    smul_comm]
  norm_cast

/-- Complex conjugation of the coefficients multiplies $`\Gamma` by
$`(-1)^{\lfloor (n + 1) / 2 \rfloor}`. -/
@[simp]
theorem complexConj_complexVolume :
    complexConj Q (complexVolume Q o) = (-1 : ℂ) ^ ((n + 1) / 2) • complexVolume Q o := by
  rw [complexVolume_def, complexConj_smul, complexConj_ofBaseChangeAux, map_pow, Complex.conj_I,
    neg_pow, mul_smul]

/-- *$`\Gamma` is self-adjoint*: it is fixed by the conjugate-linear Clifford involution
{name}`CliffordAlgebra.conjStar`, so it acts self-adjointly in every $`*`-representation. -/
@[simp]
theorem conjStar_complexVolume : conjStar Q (complexVolume Q o) = complexVolume Q o := by
  simp [conjStar_apply, smul_smul, ← mul_pow]

/-- A relation $`\operatorname{vol} \cdot c(v) = s \cdot (c(v) \cdot \operatorname{vol})` between
the real volume element and every real vector passes to $`\Gamma` and every complex vector. -/
private theorem complexVolume_mul_ι_of_forall {s : ℂ}
    (h : ∀ v : V, ofBaseChangeAux ℂ Q (volumeElement Q o) * ι (Q.baseChange ℂ) (1 ⊗ₜ v) =
      s • (ι (Q.baseChange ℂ) (1 ⊗ₜ v) * ofBaseChangeAux ℂ Q (volumeElement Q o)))
    (w : ℂ ⊗[ℝ] V) :
    complexVolume Q o * ι (Q.baseChange ℂ) w = s • (ι (Q.baseChange ℂ) w * complexVolume Q o) := by
  induction w using TensorProduct.inductionOn with
  | tmul z v =>
    have hz : z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, complexVolume_def, smul_mul_smul_comm, smul_mul_smul_comm, h,
      smul_comm _ s, mul_comm z]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy, smul_add]

/-- *In even dimension $`\Gamma` anticommutes with every vector*: $`\Gamma c(w) = -c(w) \Gamma`. -/
theorem complexVolume_mul_ι_of_even (hn : Even n) (w : ℂ ⊗[ℝ] V) :
    complexVolume Q o * ι (Q.baseChange ℂ) w =
      -(ι (Q.baseChange ℂ) w * complexVolume Q o) := by
  rw [← neg_one_smul ℂ (_ * complexVolume Q o)]
  refine complexVolume_mul_ι_of_forall o (fun v ↦ ?_) w
  rw [neg_one_smul, ← ofBaseChangeAux_ι, ← map_mul, volumeElement_mul_ι_of_even o hn, map_neg,
    map_mul]

/-- *In even dimension $`\Gamma` anticommutes with Clifford multiplication* in every representation
{lean}`f`: $`f(\Gamma) f(c(w)) = -f(c(w)) f(\Gamma)`. -/
theorem map_complexVolume_mul_map_ι {F B : Type*} [Ring B]
    [FunLike F (CliffordAlgebra (Q.baseChange ℂ)) B]
    [RingHomClass F (CliffordAlgebra (Q.baseChange ℂ)) B]
    (hn : Even n) (f : F) (w : ℂ ⊗[ℝ] V) :
    f (complexVolume Q o) * f (ι (Q.baseChange ℂ) w) =
      -(f (ι (Q.baseChange ℂ) w) * f (complexVolume Q o)) := by
  rw [← map_mul, ← map_mul, complexVolume_mul_ι_of_even o hn, map_neg]

/-- *In even dimension $`\Gamma` intertwines the grade involution*:
$`\Gamma(x) = \operatorname{involute}(x, \Gamma)`. -/
theorem complexVolume_mul_eq_involute_mul (hn : Even n) (x : CliffordAlgebra (Q.baseChange ℂ)) :
    complexVolume Q o * x = involute x * complexVolume Q o := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι w => rw [complexVolume_mul_ι_of_even o hn, involute_ι, neg_mul]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, map_mul, mul_assoc]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_mul]

/-- In even dimension $`\Gamma` anticommutes with every odd element. -/
theorem complexVolume_mul_of_mem_odd (hn : Even n) {x : CliffordAlgebra (Q.baseChange ℂ)}
    (hx : x ∈ evenOdd (Q.baseChange ℂ) 1) : complexVolume Q o * x = -(x * complexVolume Q o) := by
  rw [complexVolume_mul_eq_involute_mul o hn, involute_eq_of_mem_odd hx, neg_mul]

/-- In odd dimension $`\Gamma` commutes with every vector. -/
theorem complexVolume_mul_ι_of_odd (hn : Odd n) (w : ℂ ⊗[ℝ] V) :
    complexVolume Q o * ι (Q.baseChange ℂ) w = ι (Q.baseChange ℂ) w * complexVolume Q o := by
  rw [← one_smul ℂ (_ * complexVolume Q o)]
  refine complexVolume_mul_ι_of_forall o (fun v ↦ ?_) w
  rw [one_smul, ← ofBaseChangeAux_ι, ← map_mul, volumeElement_mul_ι_of_odd o hn, map_mul]

/-- *In odd dimension $`\Gamma` is central.* -/
theorem complexVolume_mem_center (hn : Odd n) :
    complexVolume Q o ∈ Subalgebra.center ℂ (CliffordAlgebra (Q.baseChange ℂ)) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι w => exact (complexVolume_mul_ι_of_odd o hn w).symm
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

/-- $`\Gamma` commutes with every even element, in every dimension: in even dimension $`\Gamma`
intertwines the grade involution, and in odd dimension $`\Gamma` is central. -/
theorem commute_complexVolume_of_mem_even {x : CliffordAlgebra (Q.baseChange ℂ)}
    (hx : x ∈ evenOdd (Q.baseChange ℂ) 0) : Commute (complexVolume Q o) x := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [Commute, SemiconjBy, complexVolume_mul_eq_involute_mul o hn, involute_eq_of_mem_even hx]
  · exact ((Subalgebra.mem_center_iff.mp (complexVolume_mem_center o hn) x).symm)

/-- For the zero quadratic form $`\Gamma` squares to zero in positive dimension, in contrast to
{forward}`CliffordAlgebra.complexVolume_mul_self`. -/
theorem complexVolume_mul_self_of_forall_eq_zero (hn : n ≠ 0) (hQ : ∀ v, Q v = 0) :
    complexVolume Q o * complexVolume Q o = 0 := by
  rw [complexVolume_def, smul_mul_smul_comm, ← map_mul,
    volumeElement_mul_self_of_forall_eq_zero o hn hQ, map_zero, smul_zero]

section Form

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- *$`\Gamma` is an involution*: $`\Gamma^2 = 1`. -/
@[simp]
theorem complexVolume_mul_self : complexVolume Q o * complexVolume Q o = 1 := by
  rw [complexVolume_def, smul_mul_smul_comm, ← map_mul, volumeElement_mul_self o hQ, ← mul_pow,
    Complex.I_mul_I]
  simp [Algebra.smul_def, ← pow_add, ← two_mul]

/-- *$`\Gamma` is an involution in every representation* {lean}`f`: $`f(\Gamma) f(\Gamma) = 1`. -/
theorem map_complexVolume_mul_self {F B : Type*} [MulOneClass B]
    [FunLike F (CliffordAlgebra (Q.baseChange ℂ)) B]
    [MonoidHomClass F (CliffordAlgebra (Q.baseChange ℂ)) B] (f : F) :
    f (complexVolume Q o) * f (complexVolume Q o) = 1 := by
  rw [← map_mul, complexVolume_mul_self o hQ, map_one]

/-- *Even powers of $`\Gamma` are $`1` in every representation* {lean}`f`: $`f(\Gamma)^k = 1` for
even {lean}`k`. -/
theorem map_complexVolume_pow_of_even {F B : Type*} [Monoid B]
    [FunLike F (CliffordAlgebra (Q.baseChange ℂ)) B]
    [MonoidHomClass F (CliffordAlgebra (Q.baseChange ℂ)) B] (f : F) {k : ℕ} (hk : Even k) :
    f (complexVolume Q o) ^ k = 1 := by
  obtain ⟨j, rfl⟩ := hk
  rw [← two_mul, pow_mul, sq, map_complexVolume_mul_self o hQ f, one_pow]

/-- *$`\Gamma` acts as an involution* on every module: $`\Gamma \cdot \Gamma \cdot \psi = \psi`. -/
theorem complexVolume_smul_complexVolume_smul {M : Type*}
    [MulAction (CliffordAlgebra (Q.baseChange ℂ)) M] (ψ : M) :
    complexVolume Q o • complexVolume Q o • ψ = ψ := by
  rw [← mul_smul, complexVolume_mul_self o hQ, one_smul]

/-- Multiplication by $`\Gamma` is an involution of every module. -/
theorem lsmul_complexVolume_involutive {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (CliffordAlgebra (Q.baseChange ℂ)) M]
    [IsScalarTower ℂ (CliffordAlgebra (Q.baseChange ℂ)) M] :
    Function.Involutive (Algebra.lsmul ℂ ℂ M (complexVolume Q o)) :=
  complexVolume_smul_complexVolume_smul o hQ

/-- *In even dimension, conjugation by $`\Gamma` is the grade involution*:
$`\Gamma(x, \Gamma) = \operatorname{involute}(x)`. -/
theorem complexVolume_mul_mul_complexVolume (hn : Even n) (x : CliffordAlgebra (Q.baseChange ℂ)) :
    complexVolume Q o * x * complexVolume Q o = involute x := by
  rw [complexVolume_mul_eq_involute_mul o hn, mul_assoc, complexVolume_mul_self o hQ, mul_one]

end Form

end CliffordAlgebra

namespace AlgHom

open CliffordAlgebra Module.End

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {Q : QuadraticForm ℝ V} {S : Type*} [AddCommGroup S]
  [Module ℂ S] (ρ : CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ S)
  (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- For $`Q(v) = -\|v\|^2`, the element $`\Gamma` acts as an involution in every representation. -/
theorem involutive_complexVolume : Function.Involutive (ρ (complexVolume Q o)) := fun s ↦ by
  rw [← mul_apply_eq_comp, map_complexVolume_mul_self o hQ ρ, one_apply_eq_self]

end AlgHom
