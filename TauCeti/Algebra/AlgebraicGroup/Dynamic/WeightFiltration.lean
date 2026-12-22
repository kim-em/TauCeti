/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Dynamic subgroups and the weight filtration of a representation

Let $`l : \mathbb{G}_m \to G` be a cocharacter of an affine group $`G = \operatorname{Spec} H` and
$`V` a representation of $`G`, a right $`H`-comodule with coaction
$`v \mapsto \sum v_0 \otimes v_1`. Restricting along $`l` grades $`V` by the weight spaces $`V_n`,
on which $`l(t)` acts by $`t^n`; write $`p_n` for the projection onto $`V_n`.

For a point $`g` of $`G` and a vector $`v` of weight $`n`, the conjugate $`l(t) g l(t)^{-1}` sends
$`v` to $`\sum_m t^{m - n} p_m(g v)`. Reading off the coefficient of $`t^j` for the universal point
gives the identity $`\sum v_0 \otimes c_j(v_1) = \sum p_{n+j}(v_0) \otimes v_1`, where $`c_j(h)` is
the $`j`-th coefficient of the universal conjugation $`H \to H[T, T^{-1}]`, the linear map
{name}`TauCeti.Cocharacter.conjugationCoeff`
({forward}`BialgHom.lTensor_conjugationCoeff_coact_of_mem_weightSpace`).

The dynamic parabolic $`P(l)` is cut out by the coefficients $`c_j` with $`j < 0`, and the dynamic
unipotent subgroup $`U(l)` by these together with $`c_0 - \varepsilon`. Hence:

* $`P(l)` preserves the filtration of $`V` by the submodules $`\bigoplus_{m \ge n} V_m`: for $`v` of
  weight $`n` and $`m < n`, the weight $`m` component of $`g v` vanishes for $`g` in $`P(l)`
  ({forward}`BialgHom.map_convolutionAction_coact_eq_zero_of_lt`).
* $`U(l)` acts trivially on the graded pieces of this filtration: for $`v` of weight $`n`, the
  weight $`n` component of $`g v` is $`v` for $`g` in $`U(l)`
  ({forward}`BialgHom.map_convolutionAction_coact_eq_tmul_one`).
* $`U(l)` fixes the vectors of highest weight: if $`v` has weight $`n` and no weight of $`V` is
  above $`n`, then $`g v = v` for $`g` in $`U(l)`
  ({forward}`BialgHom.lTensor_coact_eq_tmul_one_of_forall_weightSpace_eq_bot`).

A subgroup of $`P(l)` or of $`U(l)` is represented by a linear map $`q` out of $`H` vanishing on the
defining ideal of $`P(l)` or of $`U(l)`, such as the quotient map by a larger Hopf ideal. For an
arbitrary linear map $`q`, {forward}`BialgHom.map_convolutionAction_coact_of_mem_weightSpace` is the
identity $`\sum p_{n+j}(v_0) \otimes q(v_1) = \sum v_0 \otimes q(c_j(v_1))`.

The weight spaces are those of {name}`TauCeti.DiagonalizableGroup.weightSpace` for $`l` composed
with the identification of the Laurent polynomials with the group algebra of
{lean}`Multiplicative ℤ`, and the projection onto the weight space of weight $`n` is the convolution
action of the $`n`-th coefficient functional pulled back along $`l`.

There is no hypothesis on the base ring, on $`G` or on $`V`.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed. (2003), Part II, §1.19.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct LaurentPolynomial

namespace BialgHom

variable {R H V : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- *The generic point of a cocharacter acts on a weight vector by a power of the parameter.* The
point $`l(T)` with values in $`A[T, T^{-1}]` multiplies a vector of weight {lean}`n` by $`T^n`. -/
theorem endOfPoint_genericPoint_tmul_of_mem_weightSpace (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommRing A] [Algebra R A] (a : LaurentPolynomial A) {n : ℤ} {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n)) :
    Comodule.endOfPoint V (genericPoint A l).ofConv (a ⊗ₜ[R] v) =
      (a * LaurentPolynomial.T n) ⊗ₜ[R] v := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  let f : MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] LaurentPolynomial A :=
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R A)).comp e.symm.toAlgEquiv.toAlgHom
  have hp : f.comp (e.toBialgHom.comp l).toAlgHom = (genericPoint A l).ofConv := by
    rw [genericPoint_ofConv]
    ext a : 1
    simp [f]
  have ht : f (MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : R)) =
      LaurentPolynomial.T n := by
    simp [f, e, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single, LaurentPolynomial.T,
      -LaurentPolynomial.single_eq_C_mul_T]
  have ha := endOfPoint_tmul_of_mem_weightSpace V (e.toBialgHom.comp l) f a hv
  rwa [hp, ht] at ha

/-- *The coefficients of the action of the generic point.* For a vector {lean}`v`, the coefficient
of $`T^j` in $`l(T) \cdot (a T^k \otimes v)` is $`a \otimes p(v)`, with $`p` the projection onto the
weight space of weight $`j - k`. -/
theorem rTensor_coeff_endOfPoint_genericPoint_tmul (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommRing A] [Algebra R A] (a : A) (k j : ℤ) (v : V) :
    (FunLike.evalLinearMap R (ℤ →₀ A) j ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap).rTensor V
        (Comodule.endOfPoint V (genericPoint A l).ofConv
          ((LaurentPolynomial.C a * LaurentPolynomial.T k) ⊗ₜ[R] v)) =
      a ⊗ₜ[R] Comodule.convolutionAction
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R (Multiplicative ℤ)
            (Multiplicative.ofAdd (j - k))))) v := by
  set π := ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
  have hv : v ∈ ⨆ x, weightSpace V π x := by
    let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
    rw [(isInternal_weightSpace V π).submodule_iSup_eq_top]
    trivial
  induction hv using Submodule.iSup_induction' with
  | mem x v hv =>
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, Multiplicative.ofAdd m = x := ⟨x.toAdd, rfl⟩
    rw [endOfPoint_genericPoint_tmul_of_mem_weightSpace l _ hv, LinearMap.rTensor_tmul,
      mul_assoc, ← LaurentPolynomial.T_add]
    by_cases hm : j - k = m
    · subst hm
      rw [convolutionAction_convPrecomp_monoidCoeff_of_mem hv]
      simp
    · rw [convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne
        (fun h ↦ hm (Multiplicative.ofAdd.injective h)) hv, TensorProduct.tmul_zero]
      have hkm : j ≠ k + m := fun h ↦ hm (by omega)
      simp [hkm]
  | zero => simp
  | add v w _ _ hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]

/-- *The conjugate of a point by the generic point, on a weight vector.* On a vector {lean}`v` of
weight {lean}`n`, the point $`l(T) g l(T)^{-1}` acts as $`l(T) g` on $`T^{-n} v`. -/
theorem endOfPoint_conjugate_one_tmul_of_mem_weightSpace (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : ℤ} {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n)) :
    Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v) =
      Comodule.endOfPoint V (genericPoint A l).ofConv
        (Comodule.endOfPoint V (constPoint A g).ofConv (LaurentPolynomial.T (-n) ⊗ₜ[R] v)) := by
  -- The inverse of the generic point multiplies `v` by `T⁻ⁿ`.
  have hinv : Comodule.endOfPoint V (genericPoint A l)⁻¹.ofConv (1 ⊗ₜ[R] v) =
      LaurentPolynomial.T (-n) ⊗ₜ[R] v := by
    have h := congrArg (Comodule.endOfPoint V (genericPoint A l)⁻¹.ofConv)
      (endOfPoint_genericPoint_tmul_of_mem_weightSpace l (LaurentPolynomial.T (-n)) hv)
    rw [← LinearMap.comp_apply, Comodule.endOfPoint_inv_comp, LinearMap.id_apply,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero] at h
    exact h.symm
  rw [conjugate_apply, Comodule.endOfPoint_convMul, Comodule.endOfPoint_convMul,
    LinearMap.comp_apply, LinearMap.comp_apply, hinv]

/-- *Conjugation by a cocharacter and the weight grading.* Let {lean}`v` be a vector of weight
{lean}`n` for the cocharacter {lean}`l`, with coaction $`\sum v_0 \otimes v_1`. For every {lean}`j`,
applying the {lean}`j`-th coefficient of universal conjugation to the coefficients $`v_1` is the
same as projecting the vectors $`v_0` onto the weight space of weight $`n + j`:
$`\sum v_0 \otimes c_j(v_1) = \sum p_{n+j}(v_0) \otimes v_1`.

On points: the coefficient of $`t^j` in $`l(t) g l(t)^{-1} \cdot v` is the component of $`g \cdot v`
of weight $`n + j`. -/
theorem lTensor_conjugationCoeff_coact_of_mem_weightSpace (l : H →ₐc[R] LaurentPolynomial R)
    {n : ℤ} {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n)) (j : ℤ) :
    (conjugationCoeff l j).lTensor V (Comodule.coact v) =
      LinearMap.rTensor H (Comodule.convolutionAction
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R (Multiplicative ℤ)
            (Multiplicative.ofAdd (n + j)))))) (Comodule.coact v) := by
  set c : LaurentPolynomial H →ₗ[R] H :=
    FunLike.evalLinearMap R (ℤ →₀ H) j ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hc (p : LaurentPolynomial H) : c p = p.coeff j := by simp [c]
  -- The universal point `g`; its image among the points over `H[T, T⁻¹]` is `h ↦ C h`.
  set g : WithConv (H →ₐ[R] H) := toConv (AlgHom.id R H) with hg
  have hk (h : H) : (constPoint H g).ofConv h = LaurentPolynomial.C h := by
    simp [hg, constPoint_apply, ← LaurentPolynomial.C_eq_algebraMap]
  -- The coefficient of `Tʲ` in the action of the universal conjugate.
  have hl (s : V ⊗[R] H) : c.rTensor V (TensorProduct.comm R V (LaurentPolynomial H)
      ((conjugate H l g).ofConv.toLinearMap.lTensor V s)) =
        TensorProduct.comm R V H ((conjugationCoeff l j).lTensor V s) := by
    induction s with
    | tmul w h => simp [hc, coeff_conjugate, hg, -conjugate_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- The coefficient of `Tʲ` in the action of `l(T)` after `T⁻ⁿ` times the universal point.
  have hr (s : V ⊗[R] H) : c.rTensor V (Comodule.endOfPoint V (genericPoint H l).ofConv
      ((LaurentPolynomial.T (-n) : LaurentPolynomial H) •
        TensorProduct.comm R V (LaurentPolynomial H)
          ((constPoint H g).ofConv.toLinearMap.lTensor V s))) =
      TensorProduct.comm R V H (LinearMap.rTensor H (Comodule.convolutionAction
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R (Multiplicative ℤ)
            (Multiplicative.ofAdd (n + j)))))) s) := by
    induction s with
    | tmul w h =>
      have hT : (LaurentPolynomial.T (-n) : LaurentPolynomial H) •
          ((constPoint H g).ofConv h ⊗ₜ[R] w) =
            (LaurentPolynomial.C h * LaurentPolynomial.T (-n)) ⊗ₜ[R] w := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hk]
      simp [hT, rTensor_coeff_endOfPoint_genericPoint_tmul, c, add_comm,
        -Comodule.endOfPoint_tmul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  have h := endOfPoint_conjugate_one_tmul_of_mem_weightSpace l g hv
  rw [Comodule.endOfPoint_tmul V (conjugate H l g).ofConv, one_smul,
    Comodule.endOfPoint_tmul V (constPoint H g).ofConv] at h
  apply (TensorProduct.comm R V H).injective
  rw [← hl, ← hr, h]

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- *Conjugation by a cocharacter and the weight grading*, after a linear map {lean}`q` on the
coefficients: for a vector {lean}`v` of weight {lean}`n` with coaction $`\sum v_0 \otimes v_1`,
$`\sum p_{n+j}(v_0) \otimes q(v_1) = \sum v_0 \otimes q(c_j(v_1))`. -/
theorem map_convolutionAction_coact_of_mem_weightSpace (l : H →ₐc[R] LaurentPolynomial R)
    (q : H →ₗ[R] N) {n : ℤ} {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n)) (j : ℤ) :
    TensorProduct.map (Comodule.convolutionAction
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R (Multiplicative ℤ)
            (Multiplicative.ofAdd (n + j)))))) q (Comodule.coact v) =
      (q ∘ₗ conjugationCoeff l j).lTensor V (Comodule.coact v) := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
    ← lTensor_conjugationCoeff_coact_of_mem_weightSpace l hv, ← LinearMap.lTensor_comp_apply]

/-- *The dynamic parabolic preserves the weight filtration.* Let {lean}`v` be a vector of weight
{lean}`n` for the cocharacter {lean}`l` and {lean}`q` a linear map vanishing on the defining ideal
of the dynamic parabolic $`P(l)`, such as the restriction of functions to a subgroup of $`P(l)`. For
$`m < n`, projecting the coaction $`\sum v_0 \otimes v_1` of {lean}`v` onto the weight space of
weight {lean}`m` and applying {lean}`q` gives zero: the points of $`P(l)` map {lean}`v` into the sum
of the weight spaces of weights at least {lean}`n`. -/
theorem map_convolutionAction_coact_eq_zero_of_lt (l : H →ₐc[R] LaurentPolynomial R)
    {q : H →ₗ[R] N} (hq : ∀ h ∈ parabolicDefiningHopfIdeal l, q h = 0) {m n : ℤ} (hmn : m < n)
    {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n)) :
    TensorProduct.map (Comodule.convolutionAction
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R (Multiplicative ℤ)
            (Multiplicative.ofAdd m))))) q (Comodule.coact v) = 0 := by
  have hq' : q ∘ₗ conjugationCoeff l (m - n) = 0 := LinearMap.ext fun h ↦ by
    simpa using hq _ (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l h (sub_neg.mpr hmn))
  have h := map_convolutionAction_coact_of_mem_weightSpace l q hv (m - n)
  rwa [add_sub_cancel, hq', LinearMap.lTensor_zero, LinearMap.zero_apply] at h

/-- *The limit of a point of the dynamic unipotent subgroup acts trivially.* Let {lean}`q` be a
linear map vanishing on the defining ideal of the dynamic unipotent subgroup $`U(l)`, such as the
restriction of functions to a subgroup of $`U(l)`. Applying {lean}`q` after the constant coefficient
of universal conjugation to the coaction $`\sum v_0 \otimes v_1` of any vector {lean}`v` gives
$`v \otimes q(1)`: the limit of $`l(t) g l(t)^{-1}` at $`t = 0` is the identity for $`g` in $`U(l)`.
-/
theorem lTensor_comp_conjugationCoeff_zero_coact (l : H →ₐc[R] LaurentPolynomial R)
    {q : H →ₗ[R] N} (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) (v : V) :
    (q ∘ₗ conjugationCoeff l 0).lTensor V (Comodule.coact v) = v ⊗ₜ[R] q 1 := by
  have hq' : q ∘ₗ conjugationCoeff l 0 = q ∘ₗ Algebra.linearMap R H ∘ₗ Coalgebra.counit := by
    ext h
    -- The difference `c₀(h) - ε(h)` lies in the defining ideal of `U(l)`, where `q` vanishes.
    have h₀ : q ((conjugationAlgHom l h).coeff 0 - algebraMap R H (Coalgebra.counit h) +
        algebraMap R H (Coalgebra.counit h)) = q (algebraMap R H (Coalgebra.counit h)) := by
      rw [map_add, hq _ (coeff_conjugationAlgHom_sub_counit_mem_unipotentDefiningHopfIdeal l h),
        zero_add]
    simpa using h₀
  rw [hq', LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply,
    Comodule.lTensor_counit_coact, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one]

/-- *The dynamic unipotent subgroup acts trivially on the graded pieces of the weight filtration.*
Let {lean}`v` be a vector of weight {lean}`n` for the cocharacter {lean}`l` and {lean}`q` a linear
map vanishing on the defining ideal of the dynamic unipotent subgroup $`U(l)`, such as the
restriction of functions to a subgroup of $`U(l)`. Projecting the coaction $`\sum v_0 \otimes v_1`
of {lean}`v` onto the weight space of weight {lean}`n` and applying {lean}`q` gives
$`v \otimes q(1)`: for a point $`g` of $`U(l)`, the component of weight {lean}`n` of $`g \cdot v` is
{lean}`v`. -/
theorem map_convolutionAction_coact_eq_tmul_one (l : H →ₐc[R] LaurentPolynomial R)
    {q : H →ₗ[R] N} (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) {n : ℤ} {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n)) :
    TensorProduct.map (Comodule.convolutionAction
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R (Multiplicative ℤ)
            (Multiplicative.ofAdd n))))) q (Comodule.coact v) = v ⊗ₜ[R] q 1 := by
  have h := map_convolutionAction_coact_of_mem_weightSpace l q hv 0
  rwa [add_zero, lTensor_comp_conjugationCoeff_zero_coact l hq] at h

/-- *The dynamic unipotent subgroup fixes the vectors of highest weight.* Let {lean}`v` be a vector
of weight {lean}`n` for the cocharacter {lean}`l`, where the weight spaces of all weights above
{lean}`n` are zero, and let {lean}`q` be a linear map vanishing on the defining ideal of the dynamic
unipotent subgroup $`U(l)`, such as the restriction of functions to a subgroup of $`U(l)`. Applying
{lean}`q` to the coaction $`\sum v_0 \otimes v_1` of {lean}`v` gives $`v \otimes q(1)`: the points
of $`U(l)` fix {lean}`v`. -/
theorem lTensor_coact_eq_tmul_one_of_forall_weightSpace_eq_bot
    (l : H →ₐc[R] LaurentPolynomial R) {q : H →ₗ[R] N}
    (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) {n : ℤ} {v : V}
    (hv : v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n))
    (htop : ∀ m, n < m → weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd m) = ⊥) :
    q.lTensor V (Comodule.coact v) = v ⊗ₜ[R] q 1 := by
  -- Compare the components of every weight `m` of the two sides.
  refine eq_of_forall_rTensor_convolutionAction_eq
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom fun x ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, Multiplicative.ofAdd m = x := ⟨x.toAdd, rfl⟩
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.rTensor_tmul]
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · -- Below the weight of `v`: the dynamic parabolic preserves the weight filtration.
    rw [map_convolutionAction_coact_eq_zero_of_lt l
        (fun h hh ↦ hq h (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l hh)) hmn hv,
      convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne
        (fun h ↦ hmn.ne (Multiplicative.ofAdd.injective h)) hv, TensorProduct.zero_tmul]
  · -- At the weight of `v`: the dynamic unipotent subgroup acts trivially on the graded piece.
    rw [map_convolutionAction_coact_eq_tmul_one l hq hv,
      convolutionAction_convPrecomp_monoidCoeff_of_mem hv]
  · -- Above the weight of `v`: the weight space is zero, so the projection onto it vanishes.
    have h₀ := range_convolutionAction_convPrecomp_monoidCoeff V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd m)
    rw [htop m hmn, LinearMap.range_eq_bot] at h₀
    rw [h₀, TensorProduct.map_zero_left, LinearMap.zero_apply, LinearMap.zero_apply,
      TensorProduct.zero_tmul]

end BialgHom
