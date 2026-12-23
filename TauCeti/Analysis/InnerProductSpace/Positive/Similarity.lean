/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Real powers read through a non-isometric isomorphism

Let $`T`, a continuous $`\mathbb{C}`-linear equivalence from $`H` to $`K`, be an isomorphism of
complex Hilbert spaces that need not preserve the inner products, such as the reading of a fibre of
a Hermitian vector bundle in a frame that is not orthonormal. For a positive operator $`a` on $`H`,
the operator $`T a T^{-1}` on $`K` is in general not self-adjoint, so the real powers of $`a` cannot
be read off by applying the continuous functional calculus of $`K` to $`T a T^{-1}`. They can be
read off through the Gram operator $`G = (T^{-1})^\dagger T^{-1} : K \to K` of the inverse, which
represents the inner product of $`H` transported to $`K` and is strictly positive
({forward}`ContinuousLinearEquiv.gram`, {forward}`ContinuousLinearEquiv.isStrictlyPositive_gram`):

$`T a^z T^{-1} = G^{-1/2} (G^{1/2} (T a T^{-1}) G^{-1/2})^z G^{1/2}`

for every operator $`a` on $`H` and every real $`z`
({forward}`ContinuousLinearEquiv.comp_rpow_comp_symm`). Indeed $`U = G^{1/2} T : H \to K` is
unitary: $`G^{1/2}` is the modulus $`|T^{-1}|` of the inverse, so $`U` is the adjoint of the polar
factor of $`T^{-1}` ({forward}`ContinuousLinearEquiv.adjoint_polarFactor_symm`), the inverse of its
polar isometry ({name}`ContinuousLinearMap.polarIsometry`). Then
$`G^{1/2} (T a T^{-1}) G^{-1/2} = U a U^{-1}` is $`a` read through $`U`
({forward}`ContinuousLinearEquiv.exists_linearIsometryEquiv_conjStarAlgEquiv_apply`), which commutes
with real powers ({name}`StarAlgHomClass.map_rpow`). In particular the operator inside the power is
strictly positive when $`a` is
({forward}`ContinuousLinearEquiv.isStrictlyPositive_rpow_mul_comp_mul_rpow`). When $`T` depends
smoothly on a parameter, so do $`G` and its powers, and this expresses the smooth dependence of the
powers of a smooth family of positive operators read in a smooth family of frames.

The same orthonormal frames $`G^{1/2} T`
({forward}`ContinuousLinearEquiv.exists_linearIsometryEquiv_apply_eq`) read the polar factor
$`\operatorname{pol}(a)` of an operator $`a : H \to H'` between two such Hilbert spaces through
isomorphisms $`T`, a continuous $`\mathbb{C}`-linear equivalence from $`H` to $`K`, and $`T'`, a
continuous $`\mathbb{C}`-linear equivalence from $`H'` to $`K'`, with
$`G' = (T'^{-1})^\dagger T'^{-1}`:

$`T' \operatorname{pol}(a) T^{-1} = G'^{-1/2} \operatorname{pol}(G'^{1/2} (T' a T^{-1}) G^{-1/2}) G^{1/2}`

({forward}`ContinuousLinearEquiv.comp_polarFactor_comp_symm`), since the polar factor commutes with
unitaries.
-/

public section

open scoped NNReal

namespace ContinuousLinearEquiv

open ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (T : H ≃L[ℂ] K)

/-- The *Gram operator* $`T^\dagger T` of an isomorphism {lean}`T : H ≃L[ℂ] K` of Hilbert spaces:
the operator on {lean}`H` representing the inner product of {lean}`K` pulled back by {lean}`T`,
$`\langle u, T^\dagger T u' \rangle = \langle T u, T u' \rangle`
({forward}`ContinuousLinearEquiv.inner_gram_apply`). The Gram operator
$`(T^{-1})^\dagger T^{-1}` of the inverse {lean}`T.symm` represents
the inner product of {lean}`H` transported to {lean}`K`. -/
noncomputable def gram : H →L[ℂ] H :=
  adjoint (T : H →L[ℂ] K) ∘L (T : H →L[ℂ] K)

/-- The Gram operator is $`T^\dagger T`. -/
theorem gram_def : T.gram = adjoint (T : H →L[ℂ] K) ∘L (T : H →L[ℂ] K) := by
  rfl

/-- The Gram operator represents the inner product of {lean}`K` pulled back to {lean}`H` by
{lean}`T`. -/
theorem inner_gram_apply (u u' : H) : inner ℂ u (T.gram u') = inner ℂ (T u) (T u') := by
  rw [gram_def, comp_apply, adjoint_inner_right, coe_coe]

/-- The Gram operator of an isomorphism of Hilbert spaces is strictly positive. -/
theorem isStrictlyPositive_gram : IsStrictlyPositive T.gram :=
  isStrictlyPositive_adjoint_comp_self_of_isInvertible isInvertible_equiv

/-- The adjoint of the polar factor of $`T^{-1}` is $`G^{1 / 2} T`, where
$`G = (T^{-1})^\dagger T^{-1}` is the Gram operator of the inverse: $`G^{1 / 2}` is the modulus
$`|T^{-1}|`, which is $`V^\dagger T^{-1}` for the polar factor $`V` of $`T^{-1}`. -/
theorem adjoint_polarFactor_symm :
    adjoint (T.symm : K →L[ℂ] H).polarFactor =
      (T.symm.gram ^ (1 / 2 : ℝ)) ∘L (T : H →L[ℂ] K) := by
  rw [gram_def, ← CFC.sqrt_eq_rpow, ← modulus_eq_sqrt, ← adjoint_polarFactor_comp, comp_assoc]
  ext u
  simp

/-- *$`G^{1 / 2} T` is unitary.* For an isomorphism {lean}`T : H ≃L[ℂ] K` of Hilbert spaces, with
$`G = (T^{-1})^\dagger T^{-1}` the Gram operator of the inverse, there is a unitary $`U` (a linear
isometry equivalence from $`H` to $`K`) with $`U u = G^{1 / 2} (T u)` and
$`U^{-1} w = T^{-1} (G^{-1 / 2} w)`: the inverse of the polar isometry of $`T^{-1}`, which is
$`G^{1 / 2} T` by {name}`ContinuousLinearEquiv.adjoint_polarFactor_symm`. It is the orthonormal
frame obtained from the frame {lean}`T`. -/
theorem exists_linearIsometryEquiv_apply_eq :
    ∃ U : H ≃ₗᵢ[ℂ] K, (∀ u, U u = (T.symm.gram ^ (1 / 2 : ℝ)) (T u)) ∧
      ∀ w, U.symm w = T.symm ((T.symm.gram ^ (-(1 / 2) : ℝ)) w) := by
  -- The polar factor `V` of `T⁻¹` is a coisometry, `V V† = 1`, so it is a unitary `W : K ≃ H`.
  have hV : ∀ u, (T.symm : K →L[ℂ] H).polarIsometry T.symm.injective
      (adjoint (T.symm : K →L[ℂ] H).polarFactor u) = u := fun u ↦
    (congrFun (coe_polarIsometry _ T.symm.injective) _).trans
      congr($(polarFactor_comp_adjoint_polarFactor_of_denseRange T.symm.surjective.denseRange) u)
  set W := LinearIsometryEquiv.ofSurjective
    ((T.symm : K →L[ℂ] H).polarIsometry T.symm.injective) fun u ↦ ⟨_, hV u⟩
  have hW : ∀ u, W.symm u = (T.symm.gram ^ (1 / 2 : ℝ)) (T u) := fun u ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, ← coe_coe T, ← comp_apply, ← adjoint_polarFactor_symm]
    exact (hV u).symm
  refine ⟨W.symm, hW, fun w ↦ ?_⟩
  rw [LinearIsometryEquiv.symm_symm, ← W.eq_symm_apply, hW, apply_symm_apply]
  exact congr($(CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) T.symm.isStrictlyPositive_gram) w).symm

/-- *Operators read through the orthonormal frame.* For an isomorphism {lean}`T : H ≃L[ℂ] K` of
Hilbert spaces, with $`G = (T^{-1})^\dagger T^{-1}` the Gram operator of the inverse, there is a
unitary $`U` (a linear isometry equivalence from $`H` to $`K`) such that reading an operator $`b` on
{lean}`H` through $`U` is conjugating its reading through {lean}`T` by $`G^{1 / 2}`:
$`U b U^{-1} = G^{1 / 2} (T b T^{-1}) G^{-1 / 2}`. -/
theorem exists_linearIsometryEquiv_conjStarAlgEquiv_apply :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ b : H →L[ℂ] H, U.conjStarAlgEquiv b =
      T.symm.gram ^ (1 / 2 : ℝ) * ((T : H →L[ℂ] K) ∘L b ∘L (T.symm : K →L[ℂ] H)) *
        T.symm.gram ^ (-(1 / 2) : ℝ) := by
  obtain ⟨U, hU, hUs⟩ := T.exists_linearIsometryEquiv_apply_eq
  refine ⟨U, fun b ↦ ?_⟩
  ext w
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hU, hUs]

/-- *Real powers read through an isomorphism.* For an isomorphism {lean}`T : H ≃L[ℂ] K` of Hilbert
spaces, with $`G = (T^{-1})^\dagger T^{-1}` the Gram operator of the inverse, the real powers of
every operator {lean}`a` on {lean}`H` read through {lean}`T` are
$`T a^z T^{-1} = G^{-1/2} (G^{1/2} (T a T^{-1}) G^{-1/2})^z G^{1/2}`. -/
theorem comp_rpow_comp_symm (a : H →L[ℂ] H) (z : ℝ) :
    (T : H →L[ℂ] K) ∘L (a ^ z) ∘L (T.symm : K →L[ℂ] H) =
      T.symm.gram ^ (-(1 / 2) : ℝ) *
        (T.symm.gram ^ (1 / 2 : ℝ) * ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) *
          T.symm.gram ^ (-(1 / 2) : ℝ)) ^ z * T.symm.gram ^ (1 / 2 : ℝ) := by
  have hg := T.symm.isStrictlyPositive_gram
  obtain ⟨U, hU⟩ := T.exists_linearIsometryEquiv_conjStarAlgEquiv_apply
  rw [← hU, ← StarAlgHomClass.map_rpow U.conjStarAlgEquiv U.conjStarAlgEquiv.injective, hU,
    ← mul_assoc, ← mul_assoc, CFC.rpow_neg_mul_rpow _ hg, one_mul, mul_assoc,
    CFC.rpow_neg_mul_rpow _ hg, mul_one]

/-- For a strictly positive operator {lean}`a` on {lean}`H` and an isomorphism
{lean}`T : H ≃L[ℂ] K`, with $`G = (T^{-1})^\dagger T^{-1}` the Gram operator of the inverse, the
operator $`G^{1/2} (T a T^{-1}) G^{-1/2}` on {lean}`K` is strictly positive: it is {lean}`a` read in
the orthonormal frame $`G^{1/2} T`. -/
theorem isStrictlyPositive_rpow_mul_comp_mul_rpow {a : H →L[ℂ] H} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive (T.symm.gram ^ (1 / 2 : ℝ) *
      ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) * T.symm.gram ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨U, hU⟩ := T.exists_linearIsometryEquiv_conjStarAlgEquiv_apply
  rw [← hU]
  exact (StarAlgHomClass.isStrictlyPositive_map_iff U.conjStarAlgEquiv
    U.conjStarAlgEquiv.injective).mpr ha

/-- *The polar factor read through isomorphisms.* For isomorphisms {lean}`T : H ≃L[ℂ] K` and
{lean}`T' : H' ≃L[ℂ] K'` of Hilbert spaces, with $`G = (T^{-1})^\dagger T^{-1}` and
$`G' = (T'^{-1})^\dagger T'^{-1}` the Gram operators of the inverses, the polar factor of every
operator $`a : H \to H'` read through {lean}`T` and {lean}`T'` is
$`T' U(a) T^{-1} = G'^{-1/2} U(G'^{1/2} (T' a T^{-1}) G^{-1/2}) G^{1/2}`, where $`U(b)` is the polar
factor of $`b`: the operator inside is {lean}`a` read in the orthonormal frames $`G^{1/2} T` and
$`G'^{1/2} T'`, and the polar factor commutes with unitaries
({name}`ContinuousLinearMap.polarFactor_conj`). -/
theorem comp_polarFactor_comp_symm {H' K' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (T' : H' ≃L[ℂ] K') (a : H →L[ℂ] H') :
    (T' : H' →L[ℂ] K') ∘L a.polarFactor ∘L (T.symm : K →L[ℂ] H) =
      (T'.symm.gram ^ (-(1 / 2) : ℝ)) ∘L
        ((T'.symm.gram ^ (1 / 2 : ℝ)) ∘L ((T' : H' →L[ℂ] K') ∘L a ∘L (T.symm : K →L[ℂ] H)) ∘L
          (T.symm.gram ^ (-(1 / 2) : ℝ))).polarFactor ∘L (T.symm.gram ^ (1 / 2 : ℝ)) := by
  obtain ⟨U, -, hUs⟩ := T.exists_linearIsometryEquiv_apply_eq
  obtain ⟨U', hU', -⟩ := T'.exists_linearIsometryEquiv_apply_eq
  -- The operator inside the polar factor is `a` read through the unitaries `U` and `U'`.
  have hconj : (T'.symm.gram ^ (1 / 2 : ℝ)) ∘L ((T' : H' →L[ℂ] K') ∘L a ∘L
      (T.symm : K →L[ℂ] H)) ∘L (T.symm.gram ^ (-(1 / 2) : ℝ)) =
      (U' : H' →L[ℂ] K') ∘L a ∘L (U.symm : K →L[ℂ] H) := by
    ext w
    simp [hU', hUs]
  rw [hconj, polarFactor_conj]
  -- The powers `G ^ (-1/2)` and `G ^ (1/2)` of the strictly positive Gram operators cancel.
  have hK : ∀ y, (T.symm.gram ^ (-(1 / 2) : ℝ)) ((T.symm.gram ^ (1 / 2 : ℝ)) y) = y := fun y ↦
    by simpa using congr($(CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) T.symm.isStrictlyPositive_gram) y)
  have hK' : ∀ y, (T'.symm.gram ^ (-(1 / 2) : ℝ)) ((T'.symm.gram ^ (1 / 2 : ℝ)) y) = y := fun y ↦
    by simpa using congr($(CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) T'.symm.isStrictlyPositive_gram) y)
  ext w
  simp only [comp_apply, LinearIsometryEquiv.coe_coe'', hU', hUs, hK, hK']
  simp

end ContinuousLinearEquiv
