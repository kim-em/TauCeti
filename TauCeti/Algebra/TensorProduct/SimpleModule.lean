/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.RingTheory.Semisimple.IsotypicTensor
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-dimensional simple modules over a tensor product of algebras

Let $`A` and $`B` be algebras over an algebraically closed field $`k`. A finite-dimensional simple
module $`M` over $`A \otimes_{k} B` is an exterior tensor product $`V \otimes_{k} W` of a
finite-dimensional simple $`A`-module $`V` and a finite-dimensional simple $`B`-module $`W`
({forward}`TauCeti.exists_tensorProduct_equiv_of_isSimpleModule`). This is the finite-dimensional
step of Flath's factorization of irreducible admissible representations of a restricted tensor
product (Flath, Theorem 1 and its proof). The factors are unique up to isomorphism
({forward}`TauCeti.nonempty_linearEquiv_of_tensorPairAction_equiv`).

The existence proof restricts $`M` to the commuting actions of the two factors
({name}`TauCeti.Algebra.TensorProduct.moduleLeft` and
{name (full := TauCeti.Algebra.TensorProduct.moduleRight)}`moduleRight`). A simple $`A`-submodule
$`V` exists by finite-dimensionality, and its isotypic component is stable under $`B`, so it is all
of $`M`. Evaluation identifies $`V \otimes_{k} \operatorname{Hom}_{A}(V, M)` with $`M`
({name}`TauCeti.isotypicTensorEquiv`, which uses Schur's lemma and density over the algebraically
closed field $`k`). The multiplicity space $`W = \operatorname{Hom}_{A}(V, M)` carries the action of
$`B` on the target, evaluation intertwines the action of $`A \otimes_{k} B` on $`M` with
{name}`TauCeti.BialgebraModule.tensorPairAction`, and a dimension count shows that $`W` is simple
({name}`TauCeti.isotypicComponent_eq_top_of_commuting` and
{name}`TauCeti.isSimpleModule_linearMap_of_commuting`).

For uniqueness, when $`W` is free over $`k` the restriction of $`V \otimes_{k} W` to $`A` is a
direct sum of copies of $`V` (choose a basis of $`W`), and Schur's lemma identifies $`V` with $`V'`
as soon as such sums are isomorphic ({name}`LinearEquiv.nonempty_linearEquiv_of_finsupp`). This half
needs neither finiteness nor algebraic closedness, only that the four factors are free over $`k`.

Algebraic closedness cannot be dropped from the existence statement:
$`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C} \cong \mathbb{C} \times \mathbb{C}` has the simple
module $`\mathbb{C}` of real dimension $`2`, while a tensor product of two simple
$`\mathbb{C}`-modules over $`\mathbb{R}` has real dimension $`4`.

## Main results

* {forward}`Submodule.eq_bot_or_eq_top_of_tmul_smul_mem`: a subspace of a simple
  $`A \otimes_{k} B`-module stable under both factors is $`\bot` or $`\top`.
* {forward}`TauCeti.exists_tensorProduct_equiv_of_isSimpleModule`: *a finite-dimensional simple
  $`A \otimes_{k} B`-module is $`V \otimes_{k} W`* for finite-dimensional simple modules $`V` over
  $`A` and $`W` over $`B`.
* {forward}`TauCeti.nonempty_linearEquiv_of_tensorPairAction_equiv`: *the factors are unique*: an
  isomorphism $`V \otimes_{k} W \cong V' \otimes_{k} W'` of $`A \otimes_{k} B`-modules between
  exterior tensor products of simple modules that are free over the commutative semiring $`k` gives
  $`V \cong V'` over $`A` and $`W \cong W'` over $`B`.

## References

* D. Flath, _Decomposition of representations into tensor products_, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183,
  Theorem 1.
-/

public section

open Module TensorProduct

namespace TauCeti

universe u

section TensorModule

variable {k A B M : Type*} [CommSemiring k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module (A ⊗[k] B) M]

/-- *A subspace stable under both factors.* In a simple $`A \otimes_{k} B`-module, a
{lean}`k`-subspace stable under the actions of $`a \otimes 1` and of $`1 \otimes b` is $`\bot` or
$`\top`: these elements generate $`A \otimes_{k} B` as a ring. -/
theorem _root_.Submodule.eq_bot_or_eq_top_of_tmul_smul_mem [IsSimpleModule (A ⊗[k] B) M]
    (p : Submodule k M)
    (hA : ∀ (a : A), ∀ m ∈ p, (a ⊗ₜ[k] (1 : B)) • m ∈ p)
    (hB : ∀ (b : B), ∀ m ∈ p, ((1 : A) ⊗ₜ[k] b) • m ∈ p) : p = ⊥ ∨ p = ⊤ := by
  let q : Submodule (A ⊗[k] B) M :=
    { p.toAddSubmonoid with
      smul_mem' := fun t m hm ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          have h : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
            simp only [_root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [h, mul_smul]
          exact hA a _ (hB b m hm)
        | add t u ht hu => rw [add_smul]; exact p.add_mem ht hu }
  refine (eq_bot_or_eq_top q).imp (fun h ↦ ?_) (fun h ↦ ?_)
  · refine eq_bot_iff.mpr fun m hm ↦ ?_
    have hm' : m ∈ q := hm
    rw [h, Submodule.mem_bot] at hm'
    exact (Submodule.mem_bot _).mpr hm'
  · refine eq_top_iff.mpr fun m _ ↦ ?_
    have hm' : m ∈ q := h ▸ Submodule.mem_top
    exact hm'

end TensorModule

variable {k A B : Type*} {M : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [Module k M]


variable (k A B M) [Module (A ⊗[k] B) M]

/-- *Flath's finite-dimensional factorization* (existence of the factors). A finite-dimensional
simple module {lean}`M` over $`A \otimes_{k} B`, for algebras {lean}`A` and {lean}`B` over an
algebraically closed field {lean}`k`, is the exterior tensor product $`V \otimes_{k} W` of a
finite-dimensional simple {lean}`A`-module $`V` and a finite-dimensional simple {lean}`B`-module
$`W`: some {lean}`k`-linear isomorphism $`V \otimes_{k} W \simeq M` intertwines the action
{name}`TauCeti.BialgebraModule.tensorPairAction` with the action on {lean}`M`.

The factors are $`V`, a simple {lean}`A`-submodule of {lean}`M`, and its multiplicity space
$`\operatorname{Hom}_{A}(V, M)`, on which {lean}`B` acts through {lean}`M`. -/
theorem exists_tensorProduct_equiv_of_isSimpleModule [IsScalarTower k (A ⊗[k] B) M] [IsAlgClosed k]
    [FiniteDimensional k M] [IsSimpleModule (A ⊗[k] B) M] :
    ∃ (V W : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module A V)
      (_ : IsScalarTower k A V) (_ : AddCommGroup W) (_ : Module k W) (_ : Module B W)
      (_ : IsScalarTower k B W), IsSimpleModule A V ∧ IsSimpleModule B W ∧
      FiniteDimensional k V ∧ FiniteDimensional k W ∧
      ∃ e : V ⊗[k] W ≃ₗ[k] M,
        ∀ (t : A ⊗[k] B) x, e (BialgebraModule.tensorPairAction k V W t x) = t • e x := by
  let _ := Algebra.TensorProduct.moduleLeft (k := k) (A := A) (B := B) M
  let _ := Algebra.TensorProduct.moduleRight (k := k) (A := A) (B := B) M
  have := Algebra.TensorProduct.moduleSMulCommClass (k := k) (A := A) (B := B) M
  have := Algebra.TensorProduct.moduleLeftIsScalarTower (k := k) (A := A) (B := B) M
  have := Algebra.TensorProduct.moduleRightIsScalarTower (k := k) (A := A) (B := B) M
  have : Nontrivial M := IsSimpleModule.nontrivial (A ⊗[k] B) M
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  -- A simple `A`-submodule `V` of `M`; its isotypic component is everything.
  obtain ⟨V, hV⟩ := IsAtomic.exists_atom (Submodule A M)
  have : IsSimpleModule A V := isSimpleModule_iff_isAtom.mpr hV
  have : FiniteDimensional k V :=
    Module.Finite.of_injective (V.subtype.restrictScalars k) Subtype.val_injective
  -- No `k`-subspace other than `⊥` and `⊤` is stable under both restricted actions.
  have hM : ∀ p : Submodule k M, (∀ (a : A), ∀ m ∈ p, a • m ∈ p) →
      (∀ (b : B), ∀ m ∈ p, b • m ∈ p) → p = ⊥ ∨ p = ⊤ := fun p hA hB ↦
    p.eq_bot_or_eq_top_of_tmul_smul_mem (A := A) (B := B)
      (fun a m hm ↦ by rw [← Algebra.TensorProduct.smul_moduleLeft]; exact hA a m hm)
      (fun b m hm ↦ by rw [← Algebra.TensorProduct.smul_moduleRight]; exact hB b m hm)
  have htop := isotypicComponent_eq_top_of_commuting (k := k) (B := B) hM V
  let E := (isotypicTensorEquiv k htop).restrictScalars k
  have hE : ∀ x, E x = isotypicEval k x := isotypicTensorEquiv_apply k htop
  refine ⟨V, V →ₗ[A] M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isSimpleModule_linearMap_of_commuting hM htop, inferInstance,
    .of_injective (LinearMap.restrictScalarsₗ k A V M k) (LinearMap.restrictScalars_injective _),
    E, fun t x ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add, LinearMap.add_apply, map_add, ht, hu, add_smul]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
    | tmul v f =>
      rw [BialgebraModule.tensorPairAction_tmul, hE, hE, isotypicEval_tmul, isotypicEval_tmul,
        LinearMap.smul_apply, map_smul]
      have h : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        simp only [_root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h, mul_smul, ← Algebra.TensorProduct.smul_moduleRight,
        ← Algebra.TensorProduct.smul_moduleLeft]
      exact (smul_comm a b (f v)).symm

section Uniqueness

variable {k A V V' : Type*} [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup V'] [Module k V'] [Module A V'] [IsScalarTower k A V']

/-- *Cancelling a free right tensor factor from a simple module.* If
$`V \otimes_{k} W \cong V' \otimes_{k} W'` as {lean}`A`-modules, with {lean}`A` acting on the left
factors, {lean}`V` and {lean}`V'` simple, {lean}`W` and {lean}`W'` free over {lean}`k` and {lean}`W`
nonzero, then $`V \cong V'`. -/
theorem _root_.LinearEquiv.nonempty_linearEquiv_of_tensorProduct {W W' : Type*}
    [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] [IsSimpleModule A V]
    [IsSimpleModule A V'] [Module.Free k W] [Module.Free k W'] [Nontrivial W]
    (e : V ⊗[k] W ≃ₗ[A] V' ⊗[k] W') :
    Nonempty (V ≃ₗ[A] V') := by
  -- Choosing bases writes both sides as direct sums of copies of `V` and `V'`.
  let b := Module.Free.chooseBasis k W
  let b' := Module.Free.chooseBasis k W'
  have : Nonempty (Module.Free.ChooseBasisIndex k W) := b.index_nonempty
  let f := AlgebraTensorModule.congr (.refl A V) b.repr ≪≫ₗ finsuppScalarRight k A V _
  let f' := AlgebraTensorModule.congr (.refl A V') b'.repr ≪≫ₗ finsuppScalarRight k A V' _
  exact (f.symm ≪≫ₗ e ≪≫ₗ f').nonempty_linearEquiv_of_finsupp

/-- *Uniqueness of the factors of an exterior tensor product of simple modules.* Over a commutative
semiring {lean}`k`, if $`V \otimes_{k} W` and $`V' \otimes_{k} W'` are isomorphic as
$`A \otimes_{k} B`-modules ({name}`TauCeti.BialgebraModule.tensorPairAction`), where {lean}`V`,
{lean}`V'` are simple {lean}`A`-modules and {lean}`W`, {lean}`W'` are simple {lean}`B`-modules, all
four free over {lean}`k`, then $`V \cong V'` and $`W \cong W'`. Together with
{name}`TauCeti.exists_tensorProduct_equiv_of_isSimpleModule`, this shows that over an algebraically
closed field a finite-dimensional simple $`A \otimes_{k} B`-module determines its factors up to
isomorphism. -/
theorem nonempty_linearEquiv_of_tensorPairAction_equiv {B W W' : Type*} [Ring B] [Algebra k B]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] [Module B W]
    [IsScalarTower k B W] [Module B W'] [IsScalarTower k B W']
    [IsSimpleModule A V] [IsSimpleModule A V'] [IsSimpleModule B W] [IsSimpleModule B W']
    [Module.Free k V] [Module.Free k V'] [Module.Free k W] [Module.Free k W']
    (e : V ⊗[k] W ≃ₗ[k] V' ⊗[k] W')
    (he : ∀ (t : A ⊗[k] B) x, e (BialgebraModule.tensorPairAction k V W t x) =
      BialgebraModule.tensorPairAction k V' W' t (e x)) :
    Nonempty (V ≃ₗ[A] V') ∧ Nonempty (W ≃ₗ[B] W') := by
  have : Nontrivial W := IsSimpleModule.nontrivial B W
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  let eA : V ⊗[k] W ≃ₗ[A] V' ⊗[k] W' :=
    { e with
      map_smul' := fun a x ↦ by
        have h := he (a ⊗ₜ[k] (1 : B)) x
        rwa [BialgebraModule.tensorPairAction_tmul_one,
          BialgebraModule.tensorPairAction_tmul_one] at h }
  let c := (TensorProduct.comm k V W).symm ≪≫ₗ e ≪≫ₗ TensorProduct.comm k V' W'
  let eB : W ⊗[k] V ≃ₗ[B] W' ⊗[k] V' :=
    { c with
      map_smul' := fun b x ↦ by
        obtain ⟨y, rfl⟩ := (TensorProduct.comm k V W).surjective x
        have h := congrArg (TensorProduct.comm k V' W') (he ((1 : A) ⊗ₜ[k] b) y)
        rw [BialgebraModule.comm_tensorPairAction_one_tmul (A := A)] at h
        rw [← BialgebraModule.comm_tensorPairAction_one_tmul (A := A) (M := V)]
        simpa only [c, LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, RingHom.id_apply,
          LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using h }
  exact ⟨eA.nonempty_linearEquiv_of_tensorProduct,
    eB.nonempty_linearEquiv_of_tensorProduct⟩

end Uniqueness

end TauCeti
