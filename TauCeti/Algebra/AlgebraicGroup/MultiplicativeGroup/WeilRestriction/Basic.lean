/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.RingTheory.WeilRestriction.Smooth
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil restriction of the multiplicative group

Let $`B` be a commutative $`A`-algebra that is finitely generated and projective as an $`A`-module.
The Weil restriction $`\operatorname{Res}_{B/A} \mathbb{G}_m` of the multiplicative group of $`B` is
the affine group over $`A` with coordinate Hopf algebra
$`\operatorname{WeilRestriction}(A, B, B[T;T^{-1}])`. Its points over a commutative $`A`-algebra
$`T` are the units of $`B \otimes_{A} T`
({forward}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`), naturally in $`T`. The unit
attached to a point is the value at $`T` of the point of $`\mathbb{G}_m` over $`B \otimes_{A} T`
that it classifies. When $`U` is a commutative $`A`-bialgebra, the unit of $`B \otimes_{A} U`
classifying a bialgebra map from $`\operatorname{WeilRestriction}(A, B, B[T;T^{-1}])` to $`U` over
$`A` is group-like over $`B`
({forward}`TauCeti.Algebra.WeilRestriction.isGroupLikeElem_multiplicativeGroupPoints_toConv`).

The group $`\operatorname{Res}_{B/A} \mathbb{G}_m` is commutative, and it is smooth over $`A`: the
corresponding instances {name}`TauCeti.Algebra.WeilRestriction.instIsCocomm` and
{name}`TauCeti.Algebra.WeilRestriction.instSmooth` apply because $`B[T;T^{-1}]` is cocommutative and
smooth over $`B` ({name}`LaurentPolynomial.instSmooth`).

For a nontrivial finite purely inseparable field extension $`K/k`, the group
$`\operatorname{Res}_{K/k} \mathbb{G}_m` is the standard example of a commutative pseudo-reductive
group which is not reductive; neither of these two properties is proved in this file.

## Main declarations

* {forward}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`: the group isomorphism
  $`(\operatorname{Res}_{B/A} \mathbb{G}_m)(T) \simeq_{*} (B \otimes_{A} T)^\times`.
* {forward}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_apply` and
  {forward}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_symm_apply`: the unit attached
  to a point is the value of the classified point of $`\mathbb{G}_m` at the coordinate $`T`, and the
  point attached to a unit classifies evaluation at that unit.
* {forward}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_naturality`: the isomorphism
  is natural in $`T`.
* {forward}`TauCeti.Algebra.WeilRestriction.isGroupLikeElem_multiplicativeGroupPoints_toConv`: the
  unit of $`B \otimes_{A} U` classifying a bialgebra map from
  $`\operatorname{WeilRestriction}(A, B, B[T;T^{-1}])` to $`U` over $`A` is group-like over $`B`.
* {forward}`TauCeti.Algebra.WeilRestriction.sum_tmul_universalCoefficient_T`: in a finite basis $`b`
  of $`B`, the universal point is $`\sum_i b_i \otimes c_i`, where the $`c_i` are the universal
  coefficients of $`T`.

## References

* F. Bruhat, J. Tits, _Groupes réductifs sur un corps local. II_, Publ. Math. IHÉS 60 (1984),
  §1.5.
* J. S. Milne, _Algebraic Groups_ (2017), §2.i.
* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, 2nd ed. (2015), §1.1.
-/

public section

open WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]
variable (T : Type*) [CommRing T] [Algebra A T]

/-- *The points of the Weil restriction of $`\mathbb{G}_m` are units.* For every commutative
{lean}`A`-algebra {lean}`T`, the points of $`\operatorname{Res}_{B/A} \mathbb{G}_m` over {lean}`T`
form a group isomorphic to the unit group of $`B \otimes_{A} T`. -/
noncomputable def multiplicativeGroupPoints :
    WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T) ≃* (B ⊗[A] T)ˣ :=
  (pointsMulEquiv A B B[T;T⁻¹] T).trans MultiplicativeGroup.pointsMulEquiv

variable {A B T}

/-- The unit attached to a point of $`\operatorname{Res}_{B/A} \mathbb{G}_m` is the value at the
coordinate {lean}`T` of the point of $`\mathbb{G}_m` over $`B \otimes_{A} T` that it classifies. -/
@[simp]
theorem multiplicativeGroupPoints_apply (f : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T)) :
    (multiplicativeGroupPoints A B T f : B ⊗[A] T) =
      homEquiv A B B[T;T⁻¹] T f.ofConv (LaurentPolynomial.T 1) := by
  simp [multiplicativeGroupPoints]

variable (A B) in
/-- *The coordinates of the universal point.* The universal point of
$`\operatorname{Res}_{B/A} \mathbb{G}_m`, a unit of
$`B \otimes_{A} \operatorname{Res}_{B/A} \mathbb{G}_m`, is $`\sum_i b_i \otimes c_i` for a finite
basis {lean}`b` of {lean}`B`, where $`c_i` is the universal coefficient of the coordinate $`T` of
$`\mathbb{G}_m` extracted by the $`i`-th coordinate functional of {lean}`b`. -/
theorem sum_tmul_universalCoefficient_T {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) :
    ∑ i, b i ⊗ₜ[A] universalCoefficient (b.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹]) =
      (multiplicativeGroupPoints A B _ (toConv (AlgHom.id A (WeilRestriction A B B[T;T⁻¹]))) :
        B ⊗[A] WeilRestriction A B B[T;T⁻¹]) := by
  rw [b.sum_tmul_universalCoefficient, multiplicativeGroupPoints_apply, ofConv_toConv,
    homEquiv_apply, AlgHom.comp_apply]
  simp

/-- The point of $`\operatorname{Res}_{B/A} \mathbb{G}_m` attached to a unit {lean}`u` of
$`B \otimes_{A} T` is the one classifying evaluation of Laurent polynomials at {lean}`u`. -/
@[simp]
theorem multiplicativeGroupPoints_symm_apply (u : (B ⊗[A] T)ˣ) :
    ((multiplicativeGroupPoints A B T).symm u).ofConv =
      (homEquiv A B B[T;T⁻¹] T).symm (laurentEval u) := by
  simp [multiplicativeGroupPoints]

/-- Naturality of {name}`WeilRestriction.multiplicativeGroupPoints` in the {lean}`A`-algebra
{lean}`T`: post-composing with {lean}`h : T →ₐ[A] T'` corresponds to applying $`B \otimes_{A} h` to
units. -/
theorem multiplicativeGroupPoints_naturality {T' : Type*} [CommRing T'] [Algebra A T']
    (h : T →ₐ[A] T') (f : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T)) :
    multiplicativeGroupPoints A B T' (toConv (h.comp f.ofConv)) =
      Units.map (Algebra.TensorProduct.lTensor (S := B) B h : B ⊗[A] T →* B ⊗[A] T')
        (multiplicativeGroupPoints A B T f) := by
  simp only [multiplicativeGroupPoints, MulEquiv.trans_apply, pointsMulEquiv_naturality,
    ← MultiplicativeGroup.pointsMulEquiv_mapValue, AlgHom.mapValue_apply]

/-- The unit of $`B \otimes_{A} U` classifying a bialgebra map
{lean}`WeilRestriction A B B[T;T⁻¹] →ₐc[A] U` is group-like over {lean}`B`. -/
theorem isGroupLikeElem_multiplicativeGroupPoints_toConv
    {U : Type*} [CommRing U] [Bialgebra A U] (φ : WeilRestriction A B B[T;T⁻¹] →ₐc[A] U) :
    IsGroupLikeElem B
      (multiplicativeGroupPoints A B U (toConv (φ : WeilRestriction A B B[T;T⁻¹] →ₐ[A] U)) :
        B ⊗[A] U) := by
  let v := multiplicativeGroupPoints A B U (toConv (φ : WeilRestriction A B B[T;T⁻¹] →ₐ[A] U))
  refine ⟨?_, ?_⟩
  · -- Compatibility with the counit gives `(B ⊗ ε)(v) = 1` in `B ⊗[A] A ≃ B`.
    have hc := congrArg (fun w : (B ⊗[A] A)ˣ ↦ Algebra.TensorProduct.rid A B B (w : B ⊗[A] A))
      (multiplicativeGroupPoints_naturality (Bialgebra.counitAlgHom A U)
        (toConv (φ : WeilRestriction A B B[T;T⁻¹] →ₐ[A] U)))
    rw [ofConv_toConv, BialgHom.counitAlgHom_comp φ,
      ← TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom, toConv_ofConv, map_one, Units.val_one,
      map_one, Units.coe_map, MonoidHom.coe_ofClass] at hc
    have hrid (z : B ⊗[A] U) :
        Algebra.TensorProduct.rid A B B
            (Algebra.TensorProduct.lTensor (S := B) B (Bialgebra.counitAlgHom A U) z) =
          Coalgebra.counit (R := B) z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b u => simp [Algebra.smul_def, mul_comm]
    exact (hrid v).symm.trans hc.symm
  · -- Compatibility with comultiplication splits `(B ⊗ Δ)(v)` into the two tensor inclusions.
    let e := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv A B U U
    have hd := multiplicativeGroupPoints_naturality (Bialgebra.comulAlgHom A U)
      (toConv (φ : WeilRestriction A B B[T;T⁻¹] →ₐ[A] U))
    have hmul :
        toConv ((Bialgebra.comulAlgHom A U).comp (φ : WeilRestriction A B B[T;T⁻¹] →ₐ[A] U)) =
          toConv ((Algebra.TensorProduct.includeLeft : U →ₐ[A] U ⊗[A] U).comp φ) *
            toConv ((Algebra.TensorProduct.includeRight : U →ₐ[A] U ⊗[A] U).comp φ) := by
      simpa only [← TauCeti.Bialgebra.comulPoint_eq_include_mul, BialgHom.mapDomain_apply,
        ofConv_toConv] using
        map_mul (BialgHom.mapDomain (A := U ⊗[A] U) φ)
          (toConv (Algebra.TensorProduct.includeLeft : U →ₐ[A] U ⊗[A] U))
          (toConv (Algebra.TensorProduct.includeRight : U →ₐ[A] U ⊗[A] U))
    rw [ofConv_toConv, hmul, map_mul, multiplicativeGroupPoints_naturality,
      multiplicativeGroupPoints_naturality] at hd
    have hde := congrArg (fun w : (B ⊗[A] (U ⊗[A] U))ˣ ↦ e (w : B ⊗[A] (U ⊗[A] U))) hd.symm
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, map_mul] at hde
    have hleft (z : B ⊗[A] U) :
        e (Algebra.TensorProduct.lTensor (S := B) B
            (Algebra.TensorProduct.includeLeft : U →ₐ[A] U ⊗[A] U) z) = z ⊗ₜ[B] 1 := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul b u => simp [e, Algebra.TensorProduct.one_def]
    have hright (z : B ⊗[A] U) :
        e (Algebra.TensorProduct.lTensor (S := B) B
            (Algebra.TensorProduct.includeRight : U →ₐ[A] U ⊗[A] U) z) = 1 ⊗ₜ[B] z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul b u =>
        apply e.symm.injective
        simp [e, Algebra.TensorProduct.one_def]
    have hlTensor (z : B ⊗[A] U) :
        TensorProduct.AlgebraTensorModule.distribBaseChange A B U U
            (Algebra.TensorProduct.map (AlgHom.id A B) (Bialgebra.comulAlgHom A U) z) =
          e (Algebra.TensorProduct.lTensor (S := B) B (Bialgebra.comulAlgHom A U) z) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b u =>
        simp [e, ← AlgEquiv.coe_toLinearEquiv,
          TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_toLinearEquiv]
    rw [← Bialgebra.comulAlgHom_apply, TensorProduct.comulAlgHom_baseChange, hlTensor, hde,
      hleft, hright, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end TauCeti.Algebra.WeilRestriction
