/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Hecke.Reverse
import TauCeti.GroupTheory.Coxeter.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# The bar involution of an Iwahori–Hecke algebra

Let $`\sigma`, a ring endomorphism from $`R` to $`R`, be a ring endomorphism of a commutative ring
with $`\sigma c = -c`. Over $`\mathbb{Z}[v, v^{-1}]` with $`c = v - v^{-1}` the motivating example
is $`\sigma v = v^{-1}`. The inverses $`T i^{-1} = T i - c` of the generators of the
Hecke algebra {name}`CoxeterMatrix.HeckeAlgebra` of $`M` with parameter $`c`
satisfy the quadratic relation with parameter $`\sigma c = -c`, and the braid relations, since the
two sides of a braid relation are inverted to the two sides of the reversed braid relation. Hence
there is a ring endomorphism {forward}`CoxeterMatrix.HeckeAlgebra.bar` of the Hecke algebra which is
$`\sigma`-semilinear and sends each $`T(i)` to $`T i^{-1}`. It is an involution when $`\sigma` is,
and for a Coxeter system $`cs` with Coxeter matrix $`M` it sends $`T_w` to $`T_{w^{-1}}^{-1}`.

Over $`\mathbb{Z}[v, v^{-1}]` this is the bar involution of Kazhdan and Lusztig. Its square being
the identity is the source of the inversion formula for the R-polynomials.

## Main definitions

* {forward}`CoxeterMatrix.HeckeAlgebra.bar`: the $`\sigma`-semilinear ring endomorphism with
  $`\operatorname{bar}(T(i)) = T(i) - c`.

## Main results

* {forward}`CoxeterMatrix.HeckeAlgebra.bar_T`, {forward}`CoxeterMatrix.HeckeAlgebra.bar_algebraMap`
  and {forward}`CoxeterMatrix.HeckeAlgebra.bar_smul`: the bar map on generators and scalars.
* {forward}`CoxeterMatrix.HeckeAlgebra.bar_bar`: it is an involution when $`\sigma` is.
* {forward}`CoxeterMatrix.HeckeAlgebra.bar_Tw`: it sends $`T_w` to the inverse of $`T_{w^{-1}}`.

## References

* D. Kazhdan and G. Lusztig, _Representations of Coxeter groups and Hecke algebras_,
  Invent. Math. 53 (1979), 165–184, §1.
* The construction through an algebra map into the Hecke algebra with scalars acting through
  $`\sigma` follows
  {name (scope := "TauCeti.Algebra.QuantumTorus.Bar")}`TauCeti.QuantumTorus.barHom`.
-/

public section

open CoxeterSystem

namespace CoxeterMatrix.HeckeAlgebra

variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommRing R] {c : R}

/-- The inverses of the generators along a word multiply to the inverse of the product of the
generators along the reversed word. -/
private theorem prod_map_inv_unitT (l : List B) :
    (l.map fun i ↦ ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val).prod =
      ↑((l.reverse.map (unitT M c)).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map, List.map_reverse, List.reverse_reverse,
    ← Units.coeHom_apply, map_list_prod, List.map_map]
  simp only [Function.comp_def, Units.coeHom_apply]

/-- The inverses of the generators satisfy the braid relations. -/
private theorem prod_map_inv_unitT_braidWord (i j : B) :
    ((braidWord M i j).map fun k ↦ ((unitT M c k)⁻¹ : (M.HeckeAlgebra c)ˣ).val).prod =
      ((braidWord M j i).map fun k ↦ ((unitT M c k)⁻¹ : (M.HeckeAlgebra c)ˣ).val).prod := by
  rw [prod_map_inv_unitT, prod_map_inv_unitT]
  congr 2
  exact Units.ext <| by
    rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_list_prod, map_list_prod]
    simpa [Function.comp_def, val_unitT] using prod_map_T_reverse_braidWord M c i j

/-- The inverse of a generator satisfies the quadratic relation with parameter $`-c`. -/
private theorem inv_unitT_mul_self (i : B) :
    ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val * ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val =
      algebraMap R _ (-c) * ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val + 1 := by
  nth_rw 1 [val_inv_unitT]
  rw [sub_mul, ← val_unitT, Units.mul_inv, map_neg, neg_mul]
  abel

variable (σ : R →+* R)

/-- The algebra structure on the Hecke algebra in which a scalar $`r` acts as $`\sigma r`. -/
private noncomputable abbrev barAlgebra : Algebra R (M.HeckeAlgebra c) :=
  Algebra.compHom (M.HeckeAlgebra c) σ

variable {σ} (hc : σ c = -c)

/-- The bar map as an algebra map into the Hecke algebra with scalars acting through {lean}`σ`. -/
private noncomputable def barAlgHom :
    @AlgHom R (M.HeckeAlgebra c) (M.HeckeAlgebra c) _ _ _ _ (barAlgebra σ) :=
  @lift B M R _ c (M.HeckeAlgebra c) _ (barAlgebra σ)
    (fun i ↦ ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val)
    (fun i ↦ by
      rw [Algebra.compHom_smul_def, hc, Algebra.smul_def]
      exact inv_unitT_mul_self i)
    prod_map_inv_unitT_braidWord

variable (σ) in
/-- *The bar map* of the Hecke algebra {lean}`M.HeckeAlgebra c`, for a ring endomorphism {lean}`σ`
of the scalars with {lean}`σ c = -c`: the {lean}`σ`-semilinear ring endomorphism sending each
generator $`T(i)` to its inverse $`T(i) - c`. It is an involution when {lean}`σ` is
({forward}`bar_bar`). Over $`\mathbb{Z}[v, v^{-1}]` with $`c = v - v^{-1}` and $`\sigma v = v^{-1}`
it is the bar involution of Kazhdan and Lusztig. -/
noncomputable def bar : M.HeckeAlgebra c →+* M.HeckeAlgebra c :=
  @AlgHom.toRingHom _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom hc)

/-- The bar map sends each generator $`T(i)` to its inverse $`T(i) - c`. -/
@[simp]
theorem bar_T (i : B) : bar σ hc (T M c i) = T M c i - algebraMap R _ c := by
  unfold bar barAlgHom
  exact (@lift_T B M R _ c (M.HeckeAlgebra c) _ (barAlgebra σ) _ _ _ i).trans (val_inv_unitT M c i)

/-- The bar map acts on scalars through {lean}`σ`. -/
@[simp]
theorem bar_algebraMap (r : R) :
    bar σ hc (algebraMap R (M.HeckeAlgebra c) r) = algebraMap R _ (σ r) :=
  @AlgHom.commutes _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom hc) r

/-- The bar map is {lean}`σ`-semilinear. -/
@[simp]
theorem bar_smul (r : R) (x : M.HeckeAlgebra c) : bar σ hc (r • x) = σ r • bar σ hc x :=
  @AlgHom.map_smul' _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom hc) r x

/-- The bar map is an involution when {lean}`σ` is. -/
@[simp]
theorem bar_bar (hσ : Function.Involutive σ) (x : M.HeckeAlgebra c) :
    bar σ hc (bar σ hc x) = x := by
  let F : M.HeckeAlgebra c →ₐ[R] M.HeckeAlgebra c :=
    { (bar σ hc).comp (bar σ hc) with
      commutes' := fun r ↦ by simp [hσ r] }
  have hF : F = AlgHom.id R _ := hom_ext fun i ↦ by
    simp [F, hc]
  exact AlgHom.congr_fun hF x

/-- The bar map sends $`T_w` to the inverse of $`T_{w^{-1}}`: along a reduced expression
$`w = s i_1 \cdots s i_k` it sends $`T_w = T i_1 \cdots T i_k` to $`T i_1^{-1} \cdots T i_k^{-1}`.
-/
theorem bar_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    bar σ hc (Tw c cs w) = Ring.inverse (Tw c cs w⁻¹) := by
  induction w using cs.induction_on_rightDescent with
  | one => simp [Tw_one]
  | step w i hi ih =>
    have hws : ¬cs.IsRightDescent (w * cs.simple i) i :=
      cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    rw [inverse_Tw_inv_of_isRightDescent hi, ← ih, ← bar_T hc, ← map_mul,
      Tw_mul_T_of_not_isRightDescent hws, cs.simple_mul_simple_cancel_right]

end CoxeterMatrix.HeckeAlgebra
