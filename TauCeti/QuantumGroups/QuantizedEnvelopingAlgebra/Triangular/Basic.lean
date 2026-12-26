/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.WithoutSerre

import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The triangular decomposition of the quantized enveloping algebra without Serre relations

Let $`D` be a symmetrizable Cartan datum, $`q \ne 0` an element of a field $`K`, and
$`U'` = {name}`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre` of $`D` and $`q`, the algebra with
generators $`E_i`, $`F_i`, $`K_y` subject only to the torus and mixed relations. Let
$`T = K\langle\theta_i : i \in \iota\rangle` be the free algebra on the simple generators. This file
proves that the triangular map

  $`T \otimes K[Y] \otimes T \to U'`,  $`x \otimes e_w \otimes z \mapsto x(F) K_w z(E)`

is a linear isomorphism: as a vector space, $`U'` is the tensor product of the free algebra in the
$`F_i`, the group algebra of the full torus, and the free algebra in the $`E_i`.

The inverse is the orbit map $`u \mapsto u \cdot (1 \otimes e_0 \otimes 1)` of a representation of
$`U'` on $`V = T \otimes K[Y] \otimes T`. Writing {forward_lean}`sᵧ` for the diagonal scaling
$`\theta_j \mapsto q^{-\langle\alpha_j, y\rangle} \theta_j` of $`T`, and $`L_i`, $`R_i` for the left
and right skew derivatives for the bicharacter $`\operatorname{cartanBraiding}(D, q)`:

* $`F_j (x \otimes e_w \otimes z) = \theta_j x \otimes e_w \otimes z`;
* $`K_y (x \otimes e_w \otimes z) = s_y x \otimes e_{y + w} \otimes z`;
* $`E_i (x \otimes e_w \otimes z) = (s_i L_i x \otimes e_{d_i h_i + w} \otimes z - R_i x \otimes e_{-d_i h_i + w} \otimes z) / (q_i - q_i^{-1}) + q^{-\langle \alpha_i, w \rangle} x \otimes e_w \otimes \theta_i z`,
  with $`s_i = s_{d_ih_i}`.

These formulas are forced by the commutator formula
$`[E_i, x(F)] = (K_i L_i(x)(F) - R_i(x)(F) K_i^{-1}) / (q_i - q_i^{-1})`
({name}`TauCeti.lift_mul_sub_mul_lift`), which also shows that the triangular map intertwines this
action with left multiplication on $`U'`. Hence the triangular map composed with the orbit map is
the identity of $`U'`, and evaluating on $`x \otimes e_w \otimes z` shows that the orbit map
composed with the triangular map is the identity of $`V`.

At $`q = 0` the relation $`K_y E_i K_{-y} = q^{\langle \alpha_i, y \rangle} E_i` forces $`E_i = 0`,
so the hypothesis $`q \ne 0` is needed.

## Main definitions

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre.triangularRep`: the representation of
  $`U'` on $`T \otimes K[Y] \otimes T`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre.triangularEquiv`: the triangular map as
  a linear equivalence $`T \otimes K[Y] \otimes T \simeq_{K} U'`.

## Main results

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre.triangularMap_bijective`: the triangular
  map $`T \otimes K[Y] \otimes T \to U'` is bijective for $`q \ne 0`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre.torusAlgHom_injective`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre.negativeAlgHom_injective)}`negativeAlgHom_injective`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre.positiveAlgHom_injective)}`positiveAlgHom_injective`:
  the three factors embed into $`U'` (the torus for every $`q`).

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Proposition 4.14 and Lemma 4.15.
-/

public section

noncomputable section

namespace TauCeti

open TensorProduct
open FreeAlgebra (diagScale diagScale_ι diagScale_diagScale)

namespace QuantizedEnvelopingAlgebra

namespace WithoutSerre

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

/-! ### The module $`T \otimes K[Y] \otimes T` -/

/-- The module $`T \otimes K[Y] \otimes T` on which $`U'` acts, for the free algebra $`T` on the
simple generators. -/
abbrev TriangularModule (K ι Y : Type*) [CommSemiring K] : Type _ :=
  FreeAlgebra K ι ⊗[K] (AddMonoidAlgebra K Y ⊗[K] FreeAlgebra K ι)

/-- The diagonal operator $`e_w \mapsto q^{-\langle\alpha_i, w\rangle} e_w` of $`K[Y]`, by which
$`E_i` moves past $`K_w`. -/
def torusTwist (i : ι) : AddMonoidAlgebra K Y →ₗ[K] AddMonoidAlgebra K Y :=
  Finsupp.linearCombination K
      (fun w => q ^ (-D.pairing (D.root i) w) • AddMonoidAlgebra.single w (1 : K)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
theorem torusTwist_single (i : ι) (w : Y) (c : K) :
    torusTwist D q i (AddMonoidAlgebra.single w c) =
      q ^ (-D.pairing (D.root i) w) • AddMonoidAlgebra.single w c := by
  simp [torusTwist, mul_comm]

/-- The operator $`K_y (x \otimes e_w \otimes z) = s_y x \otimes e_{y + w} \otimes z`. -/
def triangularK (y : Y) : Module.End K (TriangularModule K ι Y) :=
  TensorProduct.map (diagScale (torusScale D q y)).toLinearMap
    ((LinearMap.mulLeft K (AddMonoidAlgebra.single y (1 : K))).rTensor _)

omit [AddCommGroup Y] in
/-- The operator $`F_j (x \otimes e_w \otimes z) = \theta_j x \otimes e_w \otimes z`. -/
def triangularF (j : ι) : Module.End K (TriangularModule K ι Y) :=
  (LinearMap.mulLeft K (FreeAlgebra.ι K j)).rTensor _

@[simp]
theorem triangularK_tmul (y w : Y) (x z : FreeAlgebra K ι) :
    triangularK D q y (x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z)) =
      diagScale (torusScale D q y) x ⊗ₜ (AddMonoidAlgebra.single (y + w) 1 ⊗ₜ z) := by
  simp [triangularK, AddMonoidAlgebra.single_mul_single]

omit [AddCommGroup Y] in
@[simp]
theorem triangularF_tmul (j : ι) (w : Y) (x z : FreeAlgebra K ι) :
    (triangularF j : Module.End K (TriangularModule K ι Y))
        (x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z)) =
      (FreeAlgebra.ι K j * x) ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z) := by
  simp [triangularF]

/-! ### The defining relations on $`T \otimes K[Y] \otimes T` -/

/-- $`K_0 = 1` on $`T \otimes K[Y] \otimes T`. -/
@[simp]
theorem triangularK_zero : triangularK D q 0 = (1 : Module.End K (TriangularModule K ι Y)) := by
  refine AddMonoidAlgebra.ext_threefold' fun x w z => ?_
  simp

variable {q} in
/-- $`K_y K_z = K_{y + z}` on $`T \otimes K[Y] \otimes T`. -/
theorem triangularK_mul_triangularK (hq : q ≠ 0) (y z : Y) :
    triangularK D q y * triangularK D q z =
      (triangularK D q (y + z) : Module.End K (TriangularModule K ι Y)) := by
  refine AddMonoidAlgebra.ext_threefold' fun x w v => ?_
  simp [torusScale_add D hq, add_assoc]

variable {q} in
private theorem diagScale_torusScale_conj (hq : q ≠ 0) (y : Y) (c : ι → K)
    (x : FreeAlgebra K ι) :
    diagScale (torusScale D q y) (diagScale c (diagScale (torusScale D q (-y)) x)) =
      diagScale c x := by
  rw [diagScale_diagScale, diagScale_diagScale, mul_right_comm,
    ← torusScale_add D hq, add_neg_cancel, torusScale_zero, one_mul]

variable {q} in
private theorem diagScale_torusScale_neg (hq : q ≠ 0) (y : Y) (x : FreeAlgebra K ι) :
    diagScale (torusScale D q y) (diagScale (torusScale D q (-y)) x) = x := by
  simpa using diagScale_torusScale_conj D hq y 1 x

variable {q} in
/-- $`K_y F_j K_{-y} = q^{-\langle\alpha_j, y\rangle} F_j` on $`T \otimes K[Y] \otimes T`. -/
theorem triangularK_mul_triangularF_mul_triangularK_neg (hq : q ≠ 0) (y : Y) (j : ι) :
    triangularK D q y * triangularF j * triangularK D q (-y) =
      q ^ (-D.pairing (D.root j) y) •
        (triangularF j : Module.End K (TriangularModule K ι Y)) := by
  refine AddMonoidAlgebra.ext_threefold' fun x w z => ?_
  simp [diagScale_torusScale_neg D hq, smul_tmul']

section Representation

variable [DecidableEq ι]

/-- The operator
$`E_i (x \otimes e_w \otimes z) = (s_i L_i x \otimes e_{d_i h_i + w} \otimes z - R_i x \otimes e_{-d_i h_i + w} \otimes z) / (q_i - q_i^{-1}) + q^{-\langle \alpha_i, w \rangle} x \otimes e_w \otimes \theta_i z`.
-/
def triangularE (i : ι) : Module.End K (TriangularModule K ι Y) :=
  (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
      (TensorProduct.map
          ((diagScale (torusScale D q (D.simpleTorus i))).toLinearMap ∘ₗ
            (freeRemove (cartanBraiding D q) i).toLinearMap)
          ((LinearMap.mulLeft K (AddMonoidAlgebra.single (D.simpleTorus i) (1 : K))).rTensor _) -
        TensorProduct.map (freeRemoveRight (cartanBraiding D q) i)
          ((LinearMap.mulLeft K (AddMonoidAlgebra.single (-D.simpleTorus i) (1 : K))).rTensor _)) +
    (TensorProduct.map (torusTwist D q i) (LinearMap.mulLeft K (FreeAlgebra.ι K i))).lTensor _

theorem triangularE_tmul (i : ι) (w : Y) (x z : FreeAlgebra K ι) :
    triangularE D q i (x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z)) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
          (diagScale (torusScale D q (D.simpleTorus i)) (freeRemove (cartanBraiding D q) i x) ⊗ₜ
              (AddMonoidAlgebra.single (D.simpleTorus i + w) 1 ⊗ₜ z) -
            freeRemoveRight (cartanBraiding D q) i x ⊗ₜ
              (AddMonoidAlgebra.single (-D.simpleTorus i + w) 1 ⊗ₜ z)) +
        q ^ (-D.pairing (D.root i) w) •
          x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ (FreeAlgebra.ι K i * z)) := by
  simp only [triangularE, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    map_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AddMonoidAlgebra.single_mul_single, mul_one,
    torusTwist_single, AlgHom.toLinearMap_apply, SigmaDerivation.coe_toLinearMap]
  rw [← smul_tmul', tmul_smul]

variable {q}

/-- $`K_y E_i K_{-y} = q^{\langle \alpha_i, y \rangle} E_i` on $`T \otimes K[Y] \otimes T`: the skew
derivatives lower the degree by $`\alpha_i`, and $`E_i` multiplies the positive factor by
$`\theta_i`. -/
theorem triangularK_mul_triangularE_mul_triangularK_neg (hq : q ≠ 0) (y : Y) (i : ι) :
    triangularK D q y * triangularE D q i * triangularK D q (-y) =
      q ^ D.pairing (D.root i) y •
        (triangularE D q i : Module.End K (TriangularModule K ι Y)) := by
  refine AddMonoidAlgebra.ext_threefold' fun x w z => ?_
  have hw (a : Y) : y + (a + (-y + w)) = a + w := by abel
  have hq' (a b : ℤ) : q ^ (-(-a + b)) = q ^ a * q ^ (-b) := by
    rw [neg_add, neg_neg, zpow_add₀ hq]
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, triangularK_tmul, triangularE_tmul,
    map_add, map_sub, map_smul, ← smul_tmul', freeRemove_diagScale,
    freeRemoveRight_diagScale, diagScale_torusScale_conj D hq,
    diagScale_torusScale_neg D hq, torusScale_apply, map_neg, neg_neg, hw, hq',
    add_neg_cancel_left, smul_add, smul_sub, smul_smul]
  module

/-- The mixed relation $`E_i F_j - F_j E_i = \delta_{ij} (K_i - K_i^{-1}) / (q_i - q_i^{-1})` on
$`T \otimes K[Y] \otimes T`, from the skew Leibniz rules
$`L_i(\theta_j x) = \delta_{ij} x + \chi(i, j) \theta_j L_i x` and
$`R_i(\theta_j x) = \theta_j R_i x + \delta_{ij} (\chi(i) \cdot x)`. -/
theorem triangularE_mul_triangularF_sub_triangularF_mul_triangularE (i j : ι) :
    triangularE D q i * triangularF j - triangularF j * triangularE D q i =
      if i = j then
        (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
          (triangularK D q (D.simpleTorus i) - triangularK D q (-D.simpleTorus i))
      else (0 : Module.End K (TriangularModule K ι Y)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · refine AddMonoidAlgebra.ext_threefold' fun x w z => ?_
    simp [triangularE_tmul, zero_pow (D.symmetrizer_pos i).ne']
  have hχ : cartanBraiding D q i j * torusScale D q (D.simpleTorus i) j = 1 := by
    rw [← Pi.mul_apply _ _ j, cartanBraiding_mul_torusScale_simpleTorus D hq, Pi.one_apply]
  have hs : diagScale (cartanBraiding D q i) =
      diagScale (torusScale D q (-D.simpleTorus i)) := by
    rw [torusScale_neg_simpleTorus]
  refine AddMonoidAlgebra.ext_threefold' fun x w z => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, triangularF_tmul, triangularE_tmul,
    freeRemove_ι_mul, freeRemoveRight_mul, freeRemoveRight_ι, map_add, map_mul, diagScale_ι,
    hs, map_smul, map_sub, add_tmul, smul_add, smul_sub, smul_mul_assoc, smul_smul, hχ, one_smul]
  split_ifs with hij
  · subst hij
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, triangularK_tmul, one_mul, smul_sub]
    module
  · simp only [map_zero, zero_tmul, zero_mul, LinearMap.zero_apply, add_zero, zero_add,
      smul_zero]
    module

/-! ### The representation of $`U'` on $`T \otimes K[Y] \otimes T` -/

/-- The operators $`E_i`, $`F_j`, $`K_y` on $`T \otimes K[Y] \otimes T` satisfy the torus and mixed
relations, for $`q \ne 0`. -/
def triangularTuple (hq : q ≠ 0) :
    GeneratorTuple D q (Module.End K (TriangularModule K ι Y)) where
  e := triangularE D q
  f := triangularF
  k := triangularK D q
  k_zero := triangularK_zero D q
  k_mul_k := triangularK_mul_triangularK D hq
  conjugate_e := triangularK_mul_triangularE_mul_triangularK_neg D hq
  conjugate_f := triangularK_mul_triangularF_mul_triangularK_neg D hq
  commutator_self i := by
    simp [triangularE_mul_triangularF_sub_triangularF_mul_triangularE D]
  commutator_ne hij := by
    simp [triangularE_mul_triangularF_sub_triangularF_mul_triangularE D, hij]

/-- For $`q \ne 0`, the representation of $`U'` on $`T \otimes K[Y] \otimes T` in which $`F_j`
multiplies the negative factor by $`\theta_j`, $`K_y` shifts the torus and scales, and $`E_i` acts
by the skew derivatives on the negative factor and by $`\theta_i` on the positive factor. -/
def triangularRep (hq : q ≠ 0) : WithoutSerre D q →ₐ[K] Module.End K (TriangularModule K ι Y) :=
  lift (triangularTuple D hq)

@[simp] theorem triangularRep_e (hq : q ≠ 0) (i : ι) :
    triangularRep D hq (e D q i) = triangularE D q i := lift_e _ i
@[simp] theorem triangularRep_f (hq : q ≠ 0) (j : ι) :
    triangularRep D hq (f D q j) = triangularF j := lift_f _ j
@[simp] theorem triangularRep_k (hq : q ≠ 0) (y : Y) :
    triangularRep D hq (k D q y) = triangularK D q y := lift_k _ y

/-- A word {lean}`x` in the $`F_j` acts by left multiplication on the negative factor. -/
theorem triangularRep_negativeAlgHom (hq : q ≠ 0) (x x' : FreeAlgebra K ι)
    (t : AddMonoidAlgebra K Y ⊗[K] FreeAlgebra K ι) :
    triangularRep D hq (negativeAlgHom D q x) (x' ⊗ₜ t) = (x * x') ⊗ₜ t := by
  induction x using FreeAlgebra.induction generalizing x' with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  | grade1 j => simp [triangularF]
  | mul x y hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, hy, hx, mul_assoc]
  | add x y hx hy => simp [hx, hy, add_mul, add_tmul]

/-- A word {lean}`z` in the $`E_i` acts on the vectors $`1 \otimes e_0 \otimes z'` by left
multiplication on the positive factor. -/
theorem triangularRep_positiveAlgHom (hq : q ≠ 0) (z z' : FreeAlgebra K ι) :
    triangularRep D hq (positiveAlgHom D q z) (1 ⊗ₜ (AddMonoidAlgebra.single 0 1 ⊗ₜ z')) =
      1 ⊗ₜ (AddMonoidAlgebra.single 0 1 ⊗ₜ (z * z')) := by
  induction z using FreeAlgebra.induction generalizing z' with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, tmul_smul]
  | grade1 i => simp [triangularE_tmul]
  | mul x y hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, hy, hx, mul_assoc]
  | add x y hx hy => simp [hx, hy, add_mul, tmul_add]

/-- The orbit map $`u \mapsto u \cdot (1 \otimes e_0 \otimes 1)` inverts the triangular map on
$`x \otimes e_w \otimes z`. -/
theorem triangularRep_triangularMap (hq : q ≠ 0) (x : FreeAlgebra K ι) (w : Y)
    (z : FreeAlgebra K ι) :
    triangularRep D hq (triangularMap D q (x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z)))
        (1 ⊗ₜ (AddMonoidAlgebra.single 0 1 ⊗ₜ 1)) =
      x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z) := by
  simp [mul_apply_eq_comp, triangularRep_positiveAlgHom, triangularRep_negativeAlgHom]

end Representation

/-! ### Moving $`K_y` past words in the $`F_j` -/

/-- $`K_y x(F) = (s_y x)(F) K_y`. -/
theorem k_mul_negativeAlgHom (y : Y) (x : FreeAlgebra K ι) :
    k D q y * negativeAlgHom D q x =
      negativeAlgHom D q (diagScale (torusScale D q y) x) * k D q y := by
  rw [negativeAlgHom_def]
  exact mul_lift_eq_lift_diagScale_mul (torusScale D q y)
    (fun j => by rw [k_mul_f, torusScale_apply]) x

/-! ### Moving $`K_y` past words in the $`E_i` -/

/-- $`z(E) K_y = K_y (s_y z)(E)`. -/
theorem positiveAlgHom_mul_k (y : Y) (z : FreeAlgebra K ι) :
    positiveAlgHom D q z * k D q y =
      k D q y * positiveAlgHom D q (diagScale (torusScale D q y) z) := by
  rw [positiveAlgHom_def]
  exact lift_mul_eq_mul_lift_diagScale (torusScale D q y)
    (fun i => by rw [e_mul_k, torusScale_apply]) z

/-! ### The triangular map intertwines the representation with left multiplication -/

variable {D q}

/-- The triangular map intertwines $`F_j`, $`K_y` and $`E_i` on $`T \otimes K[Y] \otimes T` with
left multiplication on $`U'`, on the vectors $`x \otimes e_w \otimes z`. -/
private theorem triangularMap_triangularRep_generator_tmul [DecidableEq ι] (hq : q ≠ 0)
    (g : Generator ι Y) (x : FreeAlgebra K ι) (w : Y) (z : FreeAlgebra K ι) :
    triangularMap D q (triangularRep D hq (mkAlgHom D q (FreeAlgebra.ι K g))
        (x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z))) =
      mkAlgHom D q (FreeAlgebra.ι K g) *
        triangularMap D q (x ⊗ₜ (AddMonoidAlgebra.single w 1 ⊗ₜ z)) := by
  rcases g with i | j | y
  · have hc := e_mul_negativeAlgHom_sub_negativeAlgHom_mul_e D q i x
    rw [sub_eq_iff_eq_add] at hc
    have h2 : e D q i * (k D q w * positiveAlgHom D q z) =
        q ^ (-D.pairing (D.root i) w) • (k D q w * (e D q i * positiveAlgHom D q z)) := by
      rw [← mul_assoc, e_mul_k, smul_mul_assoc, mul_assoc]
    simp only [mkAlgHom_ι_e, triangularRep_e, triangularE_tmul, map_add, map_sub, map_smul,
      triangularMap_tmul, torusAlgHom_single, one_smul, map_mul, positiveAlgHom_ι]
    rw [← mul_assoc (e D q i), hc, k_mul_negativeAlgHom]
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, k_mul_k_assoc]
  · simp [mul_assoc]
  · simp only [mkAlgHom_ι_k, triangularRep_k, triangularK_tmul, triangularMap_tmul,
      torusAlgHom_single, one_smul]
    rw [← mul_assoc (k D q y), k_mul_negativeAlgHom, mul_assoc, k_mul_k_assoc]

/-- The triangular map intertwines each generator's action on $`T \otimes K[Y] \otimes T` with left
multiplication on $`U'`. -/
private theorem triangularMap_triangularRep_generator [DecidableEq ι] (hq : q ≠ 0)
    (g : Generator ι Y) (v : TriangularModule K ι Y) :
    triangularMap D q (triangularRep D hq (mkAlgHom D q (FreeAlgebra.ι K g)) v) =
      mkAlgHom D q (FreeAlgebra.ι K g) * triangularMap D q v :=
  LinearMap.congr_fun (AddMonoidAlgebra.ext_threefold'
    (φ := triangularMap D q ∘ₗ triangularRep D hq (mkAlgHom D q (FreeAlgebra.ι K g)))
    (ψ := LinearMap.mulLeft K (mkAlgHom D q (FreeAlgebra.ι K g)) ∘ₗ triangularMap D q)
    (triangularMap_triangularRep_generator_tmul hq g)) v

/-- The triangular map intertwines the representation of $`U'` on $`T \otimes K[Y] \otimes T` with
left multiplication. -/
theorem triangularMap_triangularRep [DecidableEq ι] (hq : q ≠ 0) (u : WithoutSerre D q)
    (v : TriangularModule K ι Y) :
    triangularMap D q (triangularRep D hq u v) = u * triangularMap D q v := by
  induction u using WithoutSerre.induction generalizing v with
  | algebraMap' c => simp [Algebra.algebraMap_eq_smul_one]
  | e i => simpa using triangularMap_triangularRep_generator hq (.e i) v
  | f j => simpa using triangularMap_triangularRep_generator hq (.f j) v
  | k y => simpa using triangularMap_triangularRep_generator hq (.k y) v
  | add a b ha hb => simp [ha, hb, add_mul]
  | mul a b ha hb => rw [map_mul, mul_apply_eq_comp, ha, hb, mul_assoc]

/-! ### The triangular decomposition -/

/-- *Triangular decomposition of $`U'`.* For $`q \ne 0`, the multiplication map
$`T \otimes K[Y] \otimes T \to U'`, $`x \otimes e_w \otimes z \mapsto x(F) K_w z(E)`, is bijective.
-/
theorem triangularMap_bijective (hq : q ≠ 0) : Function.Bijective (triangularMap D q) := by
  classical
  let v₀ : TriangularModule K ι Y := 1 ⊗ₜ (AddMonoidAlgebra.single 0 1 ⊗ₜ 1)
  have hleft : ∀ v, triangularRep D hq (triangularMap D q v) v₀ = v := by
    refine LinearMap.congr_fun (AddMonoidAlgebra.ext_threefold' (φ := LinearMap.applyₗ v₀ ∘ₗ
      (triangularRep D hq).toLinearMap ∘ₗ triangularMap D q) (ψ := LinearMap.id) fun x w z => ?_)
    simpa [v₀] using triangularRep_triangularMap D hq x w z
  refine ⟨Function.LeftInverse.injective (g := fun u => triangularRep D hq u v₀) hleft,
     fun u => ⟨triangularRep D hq u v₀, ?_⟩⟩
  rw [triangularMap_triangularRep, triangularMap_tmul]
  simp

/-- The triangular decomposition $`T \otimes K[Y] \otimes T \simeq_{K} U'` for $`q \ne 0`, given by
$`x \otimes e_w \otimes z \mapsto x(F) K_w z(E)`. -/
def triangularEquiv (hq : q ≠ 0) : TriangularModule K ι Y ≃ₗ[K] WithoutSerre D q :=
  LinearEquiv.ofBijective (triangularMap D q) (triangularMap_bijective hq)

@[simp]
theorem triangularEquiv_apply (hq : q ≠ 0) (v : TriangularModule K ι Y) :
    triangularEquiv hq v = triangularMap D q v := (rfl)

/-- The inverse of the triangular decomposition is the orbit map
$`u \mapsto u \cdot (1 \otimes e_0 \otimes 1)`. -/
@[simp]
theorem triangularEquiv_symm_apply [DecidableEq ι] (hq : q ≠ 0) (u : WithoutSerre D q) :
    (triangularEquiv hq).symm u =
      triangularRep D hq u (1 ⊗ₜ (AddMonoidAlgebra.single 0 1 ⊗ₜ 1)) := by
  rw [LinearEquiv.symm_apply_eq, triangularEquiv_apply, triangularMap_triangularRep,
    triangularMap_tmul]
  simp

/-- The toral generators of $`U'` span a copy of the group algebra: $`K[Y] \to U'`,
$`e_y \mapsto K_y`, is injective. -/
theorem torusAlgHom_injective : Function.Injective (torusAlgHom D q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact (lift_torusZeroTuple_leftInverse (K := K) D).injective
  let π : TriangularModule K ι Y →ₗ[K] AddMonoidAlgebra K Y :=
    (TensorProduct.lid K _).toLinearMap ∘ₗ TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap
      ((TensorProduct.rid K _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
        FreeAlgebra.algebraMapInv.toLinearMap)
  have key (a : AddMonoidAlgebra K Y) : torusAlgHom D q a = triangularMap D q (1 ⊗ₜ (a ⊗ₜ 1)) := by
    simp
  intro a b h
  rw [key, key] at h
  simpa [π] using congrArg π ((triangularMap_bijective hq).1 h)

/-- For $`q \ne 0`, the $`F_i` generate a copy of the free algebra: $`T \to U'`,
$`\theta_i \mapsto F_i`, is injective. -/
theorem negativeAlgHom_injective (hq : q ≠ 0) : Function.Injective (negativeAlgHom D q) := by
  let π : TriangularModule K ι Y →ₗ[K] FreeAlgebra K ι :=
    (TensorProduct.rid K _).toLinearMap ∘ₗ
      LinearMap.lTensor _ ((TensorProduct.lid K K).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.counit : AddMonoidAlgebra K Y →ₗ[K] K)
          FreeAlgebra.algebraMapInv.toLinearMap)
  have key (x : FreeAlgebra K ι) : negativeAlgHom D q x = triangularMap D q (x ⊗ₜ (1 ⊗ₜ 1)) := by
    simp
  intro x x' h
  rw [key, key] at h
  simpa [π, AddMonoidAlgebra.one_def, AddMonoidAlgebra.counit_single] using
    congrArg π ((triangularMap_bijective hq).1 h)

/-- For $`q \ne 0`, the $`E_i` generate a copy of the free algebra: $`T \to U'`,
$`\theta_i \mapsto E_i`, is injective. -/
theorem positiveAlgHom_injective (hq : q ≠ 0) : Function.Injective (positiveAlgHom D q) := by
  let π : TriangularModule K ι Y →ₗ[K] FreeAlgebra K ι :=
    (TensorProduct.lid K _).toLinearMap ∘ₗ TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap
      ((TensorProduct.lid K _).toLinearMap ∘ₗ
        LinearMap.rTensor _ (Coalgebra.counit : AddMonoidAlgebra K Y →ₗ[K] K))
  have key (z : FreeAlgebra K ι) : positiveAlgHom D q z = triangularMap D q (1 ⊗ₜ (1 ⊗ₜ z)) := by
    simp
  intro z z' h
  rw [key, key] at h
  simpa [π, AddMonoidAlgebra.one_def, AddMonoidAlgebra.counit_single] using
    congrArg π ((triangularMap_bijective hq).1 h)

end WithoutSerre

end QuantizedEnvelopingAlgebra

end TauCeti
