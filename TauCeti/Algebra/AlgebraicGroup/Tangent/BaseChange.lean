/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import Mathlib.RingTheory.Bialgebra.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the cotangent space at the identity

For a commutative bialgebra $`A` over $`R`, the cotangent space at the identity $`\omega = I / I^2`,
with $`I = \ker \varepsilon` the augmentation ideal, is the conormal module $`e^* \Omega^1` of the
affine monoid $`\operatorname{Spec} A` along its identity section $`e`; for a Hopf algebra it is the
module of invariant differentials of the affine group $`\operatorname{Spec} A`. This file proves
that its formation commutes with *every* base change $`R \to S`: the canonical map
$`S \otimes_{R} (I / I^2) \to I_S / I_S^2`, where $`I_S` is the augmentation ideal of
$`S \otimes_{R} A`, is an isomorphism of $`S`-modules.

No flatness or finiteness is needed. Mathlib's
{name (scope := "Mathlib.RingTheory.Ideal.CotangentBaseChange")}`Ideal.tensorCotangentEquiv` gives
the comparison for the base change of an arbitrary ideal only when $`S` is flat over $`R`. For an
augmentation ideal the counit splits $`A = R \oplus I`, and the inverse map is the base change of
the universal displacement $`a \mapsto [a - \varepsilon a]`
({name}`TauCeti.Bialgebra.cotangentMap`), which satisfies the Leibniz rule for the action through
the counit and therefore kills $`I_S^2`.

For the coordinate Hopf algebra of a finite locally free group scheme $`H` over
$`\operatorname{Spec} R`, this is the base change isomorphism
$`\omega_H \otimes O_{S'} \cong \omega_{H_{S'}}` for the conormal module $`\omega_H = e^* \Omega^1`,
along an arbitrary affine $`S' = \operatorname{Spec} S \to \operatorname{Spec} R`, including the
reduction maps $`O_C \to O_C / p^n` used for truncated levels of p-divisible groups.

## Main declarations

* {forward}`TauCeti.Bialgebra.cotangentSpaceBaseChangeEquiv`: the $`S`-linear equivalence
  $`S \otimes_{R} \operatorname{CotangentSpace}_R(A) \simeq_{S} \operatorname{CotangentSpace}_S(S \otimes_{R} A)`.
* {forward}`TauCeti.Bialgebra.cotangentSpaceBaseChangeEquiv_tmul_cotangentMap`: the equivalence
  sends $`s \otimes [a - \varepsilon a]` to $`s \cdot [1 \otimes a - \varepsilon a]`.
* {forward}`TauCeti.Bialgebra.cotangentSpaceBaseChangeEquiv_symm_cotangentMap`: its inverse sends
  the class of $`w \in S \otimes_{R} A` to the base change of the universal displacement applied to
  $`w`.
* {forward}`TauCeti.Bialgebra.cotangentSpaceBaseChangeEquiv_baseChange_cotangentSpaceMap`:
  naturality in bialgebra morphisms $`A \to A'`.
* {forward}`TauCeti.Bialgebra.baseChange_cotangentMap_mul`: the base change of the universal
  displacement satisfies the Leibniz rule for the action through the counit of $`S \otimes_{R} A`.

## References

* L. Fargues, _La filtration canonique des points de torsion des groupes p-divisibles_,
  Ann. Sci. ÉNS 44 (2011), §2.1.1.
-/

public section

namespace TauCeti

open _root_.Coalgebra TensorProduct

namespace Bialgebra

variable (R S A : Type*) [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Bialgebra R A]

/-- The augmentation ideal after arbitrary scalar extension is the extension of the original
augmentation ideal. The counit is split, so scalar flatness is unnecessary. -/
theorem augmentationIdeal_baseChange :
    AugmentationIdeal S (S ⊗[R] A) =
      (AugmentationIdeal R A).map
        (Algebra.TensorProduct.includeRightRingHom : A →+* S ⊗[R] A) := by
  rw [AugmentationIdeal, AugmentationIdeal, ← Algebra.TensorProduct.lTensor_ker
    (_root_.Bialgebra.counitAlgHom R A) _root_.Bialgebra.counit_surjective]
  have h :
      (Algebra.TensorProduct.map (AlgHom.id S S) (_root_.Bialgebra.counitAlgHom R A)).toRingHom =
        (Algebra.TensorProduct.map (AlgHom.id R S)
          (_root_.Bialgebra.counitAlgHom R A)).toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext <;> apply RingHom.ext <;> intro x <;> simp
  rw [_root_.Bialgebra.TensorProduct.counitAlgHom_def, AlgHom.comp_toRingHom,
    AlgEquiv.toAlgHom_toRingHom, ← AlgEquiv.toRingEquiv_toRingHom, RingHom.ker_equiv_comp]
  exact congrArg RingHom.ker h

/-- The base change of the universal displacement satisfies the Leibniz rule for the action of
$`S \otimes_{R} A` on {lean}`S ⊗[R] CotangentSpace R A` through the counit. -/
theorem baseChange_cotangentMap_mul (x y : S ⊗[R] A) :
    (cotangentMap R A).baseChange S (x * y) =
      counit (R := S) x • (cotangentMap R A).baseChange S y +
        counit (R := S) y • (cotangentMap R A).baseChange S x := by
  induction x with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', add_smul, smul_add]; abel
  | tmul s a =>
    induction y with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_smul, smul_add]; abel
    | tmul t b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
        cotangentMap_mul, TensorProduct.counit_tmul, CommSemiring.counit_apply, tmul_add,
        ← smul_tmul, smul_tmul', smul_eq_mul, Algebra.smul_def]
      ac_rfl

/-- The inverse of the base change comparison: the base change of the universal displacement,
restricted to the augmentation ideal of $`S \otimes_{R} A`, kills products and so descends to the
cotangent space. -/
private noncomputable def cotangentSpaceBaseChangeInv :
    CotangentSpace S (S ⊗[R] A) →ₗ[S] S ⊗[R] CotangentSpace R A :=
  Ideal.Cotangent.lift
    (((cotangentMap R A).baseChange S).comp
      ((AugmentationIdeal S (S ⊗[R] A)).subtype.restrictScalars S))
    fun x y => by
      have hx : counit (R := S) (x : S ⊗[R] A) = 0 := by
        simpa using RingHom.mem_ker.mp x.prop
      have hy : counit (R := S) (y : S ⊗[R] A) = 0 := by
        simpa using RingHom.mem_ker.mp y.prop
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
        MulMemClass.coe_mul, baseChange_cotangentMap_mul, hx, hy, zero_smul, add_zero]

private lemma cotangentSpaceBaseChangeInv_toCotangent (x : AugmentationIdeal S (S ⊗[R] A)) :
    cotangentSpaceBaseChangeInv R S A ((AugmentationIdeal S (S ⊗[R] A)).toCotangent x) =
      (cotangentMap R A).baseChange S x :=
  Ideal.Cotangent.lift_toCotangent _ _ x

private lemma cotangentSpaceBaseChangeInv_cotangentMap (w : S ⊗[R] A) :
    cotangentSpaceBaseChangeInv R S A (cotangentMap S (S ⊗[R] A) w) =
      (cotangentMap R A).baseChange S w := by
  rw [cotangentMap_apply, cotangentSpaceBaseChangeInv_toCotangent]
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

/-- The {lean}`R`-linear comparison {lean}`CotangentSpace R A → CotangentSpace S (S ⊗[R] A)` induced
by $`a \mapsto 1 \otimes a`, which sends the augmentation ideal of {lean}`A` into that of
$`S \otimes_{R} A`. -/
private noncomputable def cotangentSpaceToBaseChange :
    CotangentSpace R A →ₗ[R] CotangentSpace S (S ⊗[R] A) :=
  Ideal.mapCotangent _ _ (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) fun a ha ↦ by
    have ha : counit (R := R) a = 0 := by simpa using RingHom.mem_ker.mp ha
    simp [RingHom.mem_ker, ha]

private lemma cotangentSpaceToBaseChange_cotangentMap (a : A) :
    cotangentSpaceToBaseChange R S A (cotangentMap R A a) =
      cotangentMap S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] a) := by
  rw [cotangentMap_apply, cotangentMap_apply, cotangentSpaceToBaseChange,
    Ideal.mapCotangent_toCotangent]
  congr 1
  ext
  simp only [map_sub, AlgHom.commutes, Algebra.TensorProduct.includeRight_apply,
    TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, mul_one,
    ← IsScalarTower.algebraMap_apply]

/-- The forward comparison applied to the base change of the universal displacement of {lean}`w` is
the universal displacement of {lean}`w` in $`S \otimes_{R} A`. -/
private lemma liftBaseChange_baseChange_cotangentMap (w : S ⊗[R] A) :
    (cotangentSpaceToBaseChange R S A).liftBaseChange S ((cotangentMap R A).baseChange S w) =
      cotangentMap S (S ⊗[R] A) w := by
  induction w with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul s a =>
    rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
      cotangentSpaceToBaseChange_cotangentMap, ← LinearMap.map_smul, smul_tmul', smul_eq_mul,
      mul_one]

/-- *Base change of the cotangent space at the identity.* For a commutative bialgebra {lean}`A` over
{lean}`R` and any commutative {lean}`R`-algebra {lean}`S`, the cotangent space at the identity of
$`S \otimes_{R} A` over {lean}`S` is the base change of that of {lean}`A`. On generators,
$`s \otimes [a - \varepsilon a]` corresponds to $`s \cdot [1 \otimes a - \varepsilon a]`
({forward}`TauCeti.Bialgebra.cotangentSpaceBaseChangeEquiv_tmul_cotangentMap`). Unlike
{name (scope := "Mathlib.RingTheory.Ideal.CotangentBaseChange")}`Ideal.tensorCotangentEquiv`, no
flatness of {lean}`S` over {lean}`R` is needed. -/
noncomputable def cotangentSpaceBaseChangeEquiv :
    S ⊗[R] CotangentSpace R A ≃ₗ[S] CotangentSpace S (S ⊗[R] A) :=
  LinearEquiv.ofLinearMap ((cotangentSpaceToBaseChange R S A).liftBaseChange S)
    (cotangentSpaceBaseChangeInv R S A)
    (by
      ext c
      obtain ⟨x, rfl⟩ := (AugmentationIdeal S (S ⊗[R] A)).toCotangent_surjective c
      simp [cotangentSpaceBaseChangeInv_toCotangent, liftBaseChange_baseChange_cotangentMap,
        cotangentMap_augmentation])
    (by
      refine AlgebraTensorModule.ext fun s c => ?_
      obtain ⟨a, rfl⟩ := cotangentMap_surjective R A c
      simp [cotangentSpaceToBaseChange_cotangentMap, cotangentSpaceBaseChangeInv_cotangentMap,
        smul_tmul'])

/-- The base change comparison sends $`s \otimes [a - \varepsilon a]` to
$`s \cdot [1 \otimes a - \varepsilon a]`. -/
@[simp]
theorem cotangentSpaceBaseChangeEquiv_tmul_cotangentMap (s : S) (a : A) :
    cotangentSpaceBaseChangeEquiv R S A (s ⊗ₜ cotangentMap R A a) =
      s • cotangentMap S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] a) := by
  rw [cotangentSpaceBaseChangeEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.liftBaseChange_tmul,
    cotangentSpaceToBaseChange_cotangentMap]

/-- The inverse of the base change comparison sends the class of $`w \in S \otimes_{R} A` to the
base change of the universal displacement applied to {lean}`w`. This characterizes the comparison,
since the classes of elements of $`S \otimes_{R} A` exhaust its cotangent space. -/
@[simp]
theorem cotangentSpaceBaseChangeEquiv_symm_cotangentMap (w : S ⊗[R] A) :
    (cotangentSpaceBaseChangeEquiv R S A).symm (cotangentMap S (S ⊗[R] A) w) =
      (cotangentMap R A).baseChange S w := by
  rw [LinearEquiv.symm_apply_eq, cotangentSpaceBaseChangeEquiv, LinearEquiv.coe_ofLinearMap,
    liftBaseChange_baseChange_cotangentMap]

/-- The base change comparison sends the base change of the universal displacement to the
universal displacement of $`S \otimes_{R} A`. -/
@[simp]
theorem cotangentSpaceBaseChangeEquiv_baseChange_cotangentMap (w : S ⊗[R] A) :
    cotangentSpaceBaseChangeEquiv R S A ((cotangentMap R A).baseChange S w) =
      cotangentMap S (S ⊗[R] A) w := by
  rw [← cotangentSpaceBaseChangeEquiv_symm_cotangentMap, LinearEquiv.apply_symm_apply]

section Map

variable {R S A} {A' : Type*} [CommRing A'] [Bialgebra R A']

/-- *Naturality of the base change comparison.* For a bialgebra morphism $`\varphi : A \to A'`, the
base change of the cotangent map of {lean}`φ` corresponds to the cotangent map of the base-changed
morphism $`S \otimes_{R} A \to S \otimes_{R} A'`. -/
theorem cotangentSpaceBaseChangeEquiv_baseChange_cotangentSpaceMap (φ : A →ₐc[R] A')
    (z : S ⊗[R] CotangentSpace R A) :
    cotangentSpaceBaseChangeEquiv R S A' ((cotangentSpaceMap φ).baseChange S z) =
      cotangentSpaceMap (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) φ)
        (cotangentSpaceBaseChangeEquiv R S A z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul s c =>
    obtain ⟨a, rfl⟩ := cotangentMap_surjective R A c
    simp [_root_.Bialgebra.TensorProduct.map_tmul]

end Map

end Bialgebra

end TauCeti
