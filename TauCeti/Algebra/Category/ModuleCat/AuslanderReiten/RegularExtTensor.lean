/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ExtTransposeTensor
public import TauCeti.Algebra.Category.ModuleCat.Ext.LeftRegular
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}^1` as a tensor product with $`\operatorname{Ext}^1` into the regular module

Let $`X` be a left module over a $`k`-algebra $`A` with a projective resolution
$`0 \to P_1 \to P_0 \to X \to 0` by finitely generated projective modules. Then the comparison
$`\operatorname{Ext}^1_A(X, A) \otimes_A M \to \operatorname{Ext}^1_A(X, M)`,
$`e \otimes m \mapsto (a \mapsto a \cdot m)_* e`, of {name}`TauCeti.regularExtTensorHom` is
bijective for every left $`A`-module $`M` ({forward}`TauCeti.regularExtTensorHom_one_bijective`), so
that $`\operatorname{Ext}^1_A(X, M) \simeq \operatorname{Ext}^1_A(X, A) \otimes_A M` naturally in
$`M` ({forward}`TauCeti.regularExtTensorEquivExt`). Here $`A` acts on the right of
$`\operatorname{Ext}^1_A(X, A)` through right multiplication on $`A`
({name}`ModuleCat.LeftRegularExt.leftRegularExtModule`). The proof compares both sides with the
tensor product of $`M` with the Auslander--Reiten transpose of the resolution
({name}`TauCeti.transposeTensorEquivExt`). For $`X = D A` over a hereditary Artin algebra
this describes the inverse Auslander--Reiten translate as tensoring with
$`\operatorname{Ext}^1_A(D A, A)`.

## References

* J. Grant, _The Nakayama automorphism of a self-injective preprojective algebra_,
  https://arxiv.org/abs/1906.11817, Section 2.3 and Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u v

open scoped ModuleCat.LeftRegularExt

namespace TauCeti

open scoped ModuleCat.Algebra MulOpposite

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable {k : Type*} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

section Resolution

variable {S : ShortComplex (ModuleCat.{max u v} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]

/- The comparison with the transpose is evaluated at a module `N` kept as a variable. For the
lifted regular module `ModuleCat.of A (ULift A)` the carrier reduces to `ULift A`, on which instance
search finds the `k`-action of `ULift` instead of the action through `A` that
`TauCeti.transposeTensorEquivExt` uses, so the regular module only ever enters by substitution. -/

/-- The transpose of $`P_1 \to P_0` maps to $`\operatorname{Ext}^1_A(X, N)` by
$`t \mapsto \Phi(t \otimes n)`, for the comparison $`\Phi` of
{name}`TauCeti.transposeTensorEquivExt`. -/
private def transposeToExt (N : ModuleCat.{max u v} A) (n : N) :
    AuslanderReitenTranspose S.f.hom →ₗ[k] Ext S.X₃ N 1 :=
  (transposeTensorEquivExt k hS N).toLinearMap ∘ₗ (BalancedTensorProduct.mk k A).flip n

private theorem transposeToExt_apply (N : ModuleCat.{max u v} A) (n : N)
    (t : AuslanderReitenTranspose S.f.hom) :
    transposeToExt (k := k) hS N n t =
      transposeTensorEquivExt k hS N (BalancedTensorProduct.tmul k A t n) := by
  simp [transposeToExt]

private theorem transposeToExt_op_smul (N : ModuleCat.{max u v} A) (n : N) (a : A)
    (t : AuslanderReitenTranspose S.f.hom) :
    transposeToExt (k := k) hS N n (MulOpposite.op a • t) =
      transposeToExt (k := k) hS N (a • n) t := by
  rw [transposeToExt_apply, transposeToExt_apply, BalancedTensorProduct.balance]

private theorem transposeToExt_comp_mk₀ {N N' : ModuleCat.{max u v} A} (g : N ⟶ N') (n : N)
    (t : AuslanderReitenTranspose S.f.hom) :
    (transposeToExt (k := k) hS N n t).comp (Ext.mk₀ g) (add_zero 1) =
      transposeToExt (k := k) hS N' (g n) t := by
  rw [transposeToExt_apply, transposeToExt_apply, ← transposeTensorEquivExt_lTensor,
    BalancedTensorProduct.lTensor_tmul]

private theorem transposeToExt_surjective (N : ModuleCat.{max u v} A) (n : N)
    (hn : ∀ x : N, ∃ a : A, a • n = x) :
    Function.Surjective (transposeToExt (k := k) hS N n) := by
  intro x
  obtain ⟨z, rfl⟩ := (transposeTensorEquivExt k hS N).surjective x
  induction z using BalancedTensorProduct.induction_on with
  | ht t r =>
    obtain ⟨a, rfl⟩ := hn r
    exact ⟨MulOpposite.op a • t, by rw [transposeToExt_op_smul, transposeToExt_apply]⟩
  | ha x y hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨t', ht'⟩ := hy
    exact ⟨t + t', by rw [map_add, ht, ht', map_add]⟩

private theorem transposeToRegularExt_smul (a : A) (t : AuslanderReitenTranspose S.f.hom) :
    transposeToExt (k := k) hS (ModuleCat.of A (ULift.{v} A)) (ULift.up 1)
        (MulOpposite.op a • t) =
      MulOpposite.op a •
        transposeToExt (k := k) hS (ModuleCat.of A (ULift.{v} A)) (ULift.up 1) t := by
  rw [Ext.leftRegular_smul_eq_comp_mk₀, transposeToExt_comp_mk₀, transposeToExt_op_smul]
  congr 2
  exact ULift.ext (by simp)

/-- Tensoring $`t \mapsto \Phi(t \otimes 1)` with {lean}`M`. -/
private def transposeTensorToRegularExtTensor (M : ModuleCat.{max u v} A) :
    BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M →ₗ[k]
      BalancedTensorProduct k A (Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) M :=
  BalancedTensorProduct.map (transposeToExt hS (ModuleCat.of A (ULift.{v} A)) (ULift.up 1))
    LinearMap.id (transposeToRegularExt_smul hS) (fun _ _ ↦ rfl)

private theorem transposeTensorToRegularExtTensor_surjective (M : ModuleCat.{max u v} A) :
    Function.Surjective (transposeTensorToRegularExtTensor (k := k) hS M) := by
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht e m =>
    obtain ⟨t, ht⟩ := transposeToExt_surjective (k := k) hS (ModuleCat.of A (ULift.{v} A))
      (ULift.up 1) (fun x ↦ ⟨x.down, ULift.ext (mul_one x.down)⟩) e
    exact ⟨BalancedTensorProduct.tmul k A t m, by
      rw [transposeTensorToRegularExtTensor, BalancedTensorProduct.map_tmul, LinearMap.id_apply,
        ht]⟩
  | ha x y hx hy =>
    obtain ⟨w, hw⟩ := hx
    obtain ⟨w', hw'⟩ := hy
    exact ⟨w + w', by rw [map_add, hw, hw']⟩

/-- Through $`t \mapsto \Phi(t \otimes 1)`, the comparison {name}`TauCeti.regularExtTensorHom`
becomes the comparison {name}`TauCeti.transposeTensorEquivExt` with the transpose. -/
private theorem regularExtTensorHom_transposeTensorToRegularExtTensor (M : ModuleCat.{max u v} A)
    (z : BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M) :
    regularExtTensorHom k S.X₃ M 1 (transposeTensorToRegularExtTensor (k := k) hS M z) =
      transposeTensorEquivExt k hS M z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht t m =>
    rw [transposeTensorToRegularExtTensor, BalancedTensorProduct.map_tmul, LinearMap.id_apply,
      regularExtTensorHom_tmul, transposeToExt_comp_mk₀, transposeToExt_apply]
    congr 2
    simp
  | ha x y hx hy => simp only [map_add, hx, hy]

include hS in
/-- *$`\operatorname{Ext}^1` into the regular module computes every $`\operatorname{Ext}^1`.* If
$`X` has a projective resolution $`0 \to P_1 \to P_0 \to X \to 0` with $`P_0` and $`P_1` finitely
generated, the comparison
$`\operatorname{Ext}^1_A(X, A) \otimes_A M \to \operatorname{Ext}^1_A(X, M)` of
{name}`TauCeti.regularExtTensorHom` is bijective for every left module {lean}`M`. -/
theorem regularExtTensorHom_one_bijective (M : ModuleCat.{max u v} A) :
    Function.Bijective (regularExtTensorHom k S.X₃ M 1) := by
  refine ⟨fun z z' hzz' ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := transposeTensorToRegularExtTensor_surjective hS M z
    obtain ⟨w', rfl⟩ := transposeTensorToRegularExtTensor_surjective hS M z'
    rw [regularExtTensorHom_transposeTensorToRegularExtTensor,
      regularExtTensorHom_transposeTensorToRegularExtTensor] at hzz'
    rw [(transposeTensorEquivExt k hS M).injective hzz']
  · obtain ⟨w, rfl⟩ := (transposeTensorEquivExt k hS M).surjective y
    exact ⟨_, regularExtTensorHom_transposeTensorToRegularExtTensor hS M w⟩

variable (k) in
/-- *$`\operatorname{Ext}^1_A(X, -)` is tensoring with $`\operatorname{Ext}^1_A(X, A)`.* If $`X` has
a projective resolution $`0 \to P_1 \to P_0 \to X \to 0` with $`P_0` and $`P_1` finitely generated,
then for every left module {lean}`M` the class of $`e \otimes m` in
$`\operatorname{Ext}^1_A(X, A) \otimes_A M` corresponds to the pushforward of $`e` along
$`a \mapsto a \cdot m` ({forward}`TauCeti.regularExtTensorEquivExt_apply`). This is natural in
{lean}`M` ({name}`TauCeti.regularExtTensorHom_lTensor`). -/
def regularExtTensorEquivExt (M : ModuleCat.{max u v} A) :
    BalancedTensorProduct k A (Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) M ≃ₗ[k] Ext S.X₃ M 1 :=
  LinearEquiv.ofBijective (regularExtTensorHom k S.X₃ M 1) (regularExtTensorHom_one_bijective hS M)

/-- The equivalence {name}`TauCeti.regularExtTensorEquivExt` is the comparison
{name}`TauCeti.regularExtTensorHom`. -/
@[simp]
theorem regularExtTensorEquivExt_apply (M : ModuleCat.{max u v} A)
    (z : BalancedTensorProduct k A (Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) M) :
    regularExtTensorEquivExt k hS M z = regularExtTensorHom k S.X₃ M 1 z :=
  (rfl)

end Resolution

end TauCeti
