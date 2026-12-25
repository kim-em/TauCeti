/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.Pi.Blocks

import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Exact.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensoring a finitely presented module with an arbitrary product

For an $`R`-module $`N` and a family of $`R`-modules $`(M(i))`, Mathlib's comparison map
{name}`TensorProduct.piRightHom`
$`: N \otimes_{R} (\forall i, M(i)) \to \forall i, N \otimes_{R} M(i)`,
$`n \otimes m \mapsto (n \otimes m i)_i`, is an isomorphism when the index type is finite
({name}`TensorProduct.piRight`). This file shows that it is an isomorphism for an _arbitrary_ index
type as soon as $`N` is finitely presented.

The comparison map is natural in $`N` ({forward}`TensorProduct.piRightHom_comp_rTensor`). For
$`N = R^n` both sides are $`n`-fold products of the factors, and a finite presentation
$`R^m \to R^n \to N \to 0` stays right exact after tensoring with the product and after taking the
product of the tensored sequences, so the five lemma gives the general case. Finite presentation
cannot be weakened to finite generation in general; this is why Chase's theorem, that arbitrary
products of flat modules are flat, holds over coherent rings, where finitely generated ideals are
finitely presented.

For an $`R`-algebra $`N` and a finite index type, the identification
{name}`TensorProduct.piScalarRight`, a linear equivalence
$`N \otimes_R (\iota \to R) \simeq (\iota \to N)`, sends $`1 \otimes x` to the coordinatewise image
$`\operatorname{algebraMap}(R, N) \circ x` ({forward}`TensorProduct.piScalarRight_one_tmul`).
Transporting the base change of a linear equivalence $`(\iota \to R) \simeq (\kappa \to R)` along it
gives its scalar extension $`(\iota \to A) \simeq (\kappa \to A)`
({forward}`LinearEquiv.extendScalarsPi`), which acts on vectors with coordinates in $`R` as the
original equivalence and is compatible with identities, composition and inverses.

## Main definitions

* {forward}`LinearEquiv.extendScalarsPi`: the scalar extension of a linear equivalence between
  coordinate spaces.
* {forward}`Module.Basis.tensorPiEquiv`: for a basis $`e` of an $`A`-module $`W`, the identification
  $`A \otimes_{R} (\iota \to R) \simeq W` of the base change of the coordinate space with $`W`.

## Main results

* {forward}`TensorProduct.piRightHom_comp_rTensor`: naturality of {name}`TensorProduct.piRightHom`
  in the left factor.
* {forward}`TensorProduct.piRightHom_bijective_of_finitePresentation`: tensoring with a finitely
  presented module commutes with arbitrary products.
* {forward}`TensorProduct.piLeft_tmul`: the image of a pure tensor under
  {name}`TensorProduct.piLeft`.
* {forward}`TensorProduct.equivPiOfBijective`: an isomorphism $`R \simeq \forall i, M(i)`,
  $`r \mapsto (r \cdot b i)_i`, onto a finite product splits every $`R`-module $`N` as
  $`\forall i, M(i) \otimes_{R} N`, via $`n \mapsto (b i \otimes n)_i`.
* {forward}`TensorProduct.piRightHom_injective`: tensoring with a projective module maps injectively
  into an arbitrary product of tensor products.
* {forward}`TensorProduct.piScalarRight_one_tmul`: $`1 \otimes x` corresponds to
  $`\operatorname{algebraMap}(R, N) \circ x`.
* {forward}`TensorProduct.piScalarRightHom_bijective`: for $`N` finite and free,
  $`N \otimes_{R} (\iota \to R) \to (\iota \to N)` is bijective for every index type $`\iota`, with
  inverse given by splitting coordinates along a basis
  ({forward}`TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord`).
* {forward}`LinearEquiv.extendScalarsPi_apply_algebraMap_comp`: the scalar extension of $`e` carries
  $`\operatorname{algebraMap}(R, A) \circ v` to $`\operatorname{algebraMap}(R, A) \circ e(v)`.
* {forward}`LinearEquiv.extendScalarsPi_refl`, {forward}`LinearEquiv.extendScalarsPi_trans`,
  {forward}`LinearEquiv.extendScalarsPi_symm`: functoriality of the scalar extension.
* {forward}`TensorProduct.piScalarRight_tmul_eq_smul`: for a commutative $`R`-algebra $`A`, the
  identification $`A \otimes_{R} (\iota \to R) \simeq (\iota \to A)` sends $`a \otimes v` to
  $`a \cdot (\operatorname{algebraMap}(R, A) \circ v)`.
* {forward}`TensorProduct.piScalarRight_symm_algebraMap_comp`: conversely,
  $`\operatorname{algebraMap}(R, N) \circ v` corresponds to the pure tensor $`1 \otimes v`.
* {forward}`TensorProduct.piScalarRight_rTensor`:
  {forward_lean (ns := TensorProduct)}`piScalarRight` is natural in the module.
* {forward}`TensorProduct.one_tmul_single_ne_zero`: the basis vector $`1 \otimes e_i` of
  $`A \otimes_{R} (\iota \to R)` is nonzero over a nontrivial $`A`.
* {forward}`TensorProduct.piRight_comp_baseChange_ofBlocks`: under {name}`TensorProduct.piRight`,
  the base change of a map between finite products assembled from blocks
  ({name}`LinearMap.ofBlocks`) is assembled from the base-changed blocks.

## References

* S. U. Chase, _Direct products of modules_, Trans. Amer. Math. Soc. 97 (1960), §2.
-/

public section

open scoped TensorProduct

namespace TensorProduct

section ScalarExtension

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (ι : Type*) [Fintype ι]
  [DecidableEq ι] {N : Type*} [Semiring N] [Algebra R N] [Module S N] [IsScalarTower R S N]

/-- The identification $`N \otimes_{R} (\iota \to R) \simeq (\iota \to N)` sends $`1 \otimes x` to
{lean}`x` read in $`\iota \to N`. This is the forward direction of Mathlib's
{name}`TensorProduct.piScalarRight_symm_algebraMap`. -/
theorem piScalarRight_one_tmul (x : ι → R) :
    piScalarRight R S N ι (1 ⊗ₜ x) = algebraMap R N ∘ x := by
  ext i
  simp [piScalarRight_apply, piScalarRightHom_tmul, Algebra.algebraMap_eq_smul_one]

end ScalarExtension

section FiniteFree

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  {N : Type*} [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] {ι : Type*}

/-- Over a finite basis {lean}`b` of {lean}`N`, a vector $`F : \iota \to N` is the image under
{name}`piScalarRightHom` of {lean}`∑ k, b k ⊗ₜ[R] (b.coord k ∘ F)`: splitting each coordinate of
{lean}`F` along {lean}`b` and reassembling recovers {lean}`F`. -/
theorem piScalarRightHom_sum_tmul_compLeft_coord {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R N) (F : ι → N) :
    piScalarRightHom R S N ι (∑ k, b k ⊗ₜ[R] LinearMap.compLeft (b.coord k) ι F) = F := by
  ext j
  simp only [map_sum, piScalarRightHom_tmul, Finset.sum_apply, LinearMap.compLeft_apply,
    Function.comp_apply, Module.Basis.coord_apply]
  exact b.sum_repr (F j)

variable (R S N ι) in
/-- *Tensoring with a finite free module commutes with arbitrary powers of the scalars*: for
{lean}`N` finite and free over {lean}`R`, $`N \otimes_{R} (\iota \to R) \to (\iota \to N)` is
bijective for every index type {lean}`ι`, finite or not. The inverse splits each coordinate along a
finite basis of {lean}`N` ({name}`TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord`). -/
theorem piScalarRightHom_bijective [Module.Free R N] [Module.Finite R N] :
    Function.Bijective (piScalarRightHom R S N ι) := by
  let b := Module.Free.chooseBasis R N
  refine ⟨Function.LeftInverse.injective (g := fun F ↦
      ∑ k, b k ⊗ₜ[R] LinearMap.compLeft (b.coord k) ι F) fun z ↦ ?_,
    Function.RightInverse.surjective (piScalarRightHom_sum_tmul_compLeft_coord b)⟩
  induction z using TensorProduct.inductionOn with
  | tmul n f =>
    -- The `k`-th coordinate vector of `f • n` is `b.coord k n • f`.
    have h (k) : LinearMap.compLeft (b.coord k) ι (piScalarRightHom R S N ι (n ⊗ₜ f)) =
        b.coord k n • f := by
      ext j
      simp [mul_comm]
    simp_rw [h, ← smul_tmul, ← sum_tmul, Module.Basis.coord_apply, b.sum_repr]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, tmul_add, Finset.sum_add_distrib, h₁, h₂]

end FiniteFree

variable {R : Type*} {ι : Type*} {M : ι → Type*}

section CommSemiring

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- The distributivity {lean}`(∀ i, M i) ⊗[R] N ≃ ∀ i, M i ⊗[R] N` sends $`x \otimes n` to
$`(x i \otimes n)_i`. -/
theorem piLeft_tmul [Fintype ι] [DecidableEq ι] (x : ∀ i, M i) (n : N) :
    piLeft R N M (x ⊗ₜ n) = fun i ↦ x i ⊗ₜ n :=
  rfl

variable (N) in
/-- If $`r \mapsto (r \cdot b i)_i` is a bijection from {lean}`R` onto the finite product
{lean}`∀ i, M i` (for instance {forward_lean}`R → ∀ i, Bᵢ` with $`b(i) = 1` for a decomposition of
{lean}`R` as a finite product of rings $`B_i`), then every {lean}`R`-module {lean}`N` splits as
{lean}`∀ i, M i ⊗[R] N`, via $`n \mapsto (b i \otimes n)_i`
({forward}`TensorProduct.equivPiOfBijective_apply`). It is the composite of
$`N \simeq R \otimes_{R} N`, the isomorphism {lean}`R ≃ ∀ i, M i` and {name}`TensorProduct.piLeft`.
-/
noncomputable def equivPiOfBijective [Finite ι] (b : ∀ i, M i)
    (hb : Function.Bijective fun (r : R) i ↦ r • b i) : N ≃ₗ[R] ∀ i, M i ⊗[R] N :=
  letI := Fintype.ofFinite ι
  open scoped Classical in
  (TensorProduct.lid R N).symm ≪≫ₗ
    (LinearEquiv.ofBijective (LinearMap.pi fun i ↦ LinearMap.toSpanSingleton R (M i) (b i))
      (by
        have h : (fun (r : R) i ↦ r • b i) =
            ⇑(LinearMap.pi fun i ↦ LinearMap.toSpanSingleton R (M i) (b i)) :=
          funext fun r ↦ funext fun i ↦ (LinearMap.toSpanSingleton_apply R (M i) (b i) r).symm
        exact h ▸ hb)).rTensor N ≪≫ₗ
    piLeft R N M

/-- Each component of {name}`TensorProduct.equivPiOfBijective` sends {lean}`n` to
{lean}`b i ⊗ₜ[R] n`. -/
@[simp]
theorem equivPiOfBijective_apply [Finite ι] (b : ∀ i, M i)
    (hb : Function.Bijective fun (r : R) i ↦ r • b i) (n : N) (i : ι) :
    equivPiOfBijective N b hb n i = b i ⊗ₜ n := by
  let := Fintype.ofFinite ι
  classical
  rw [equivPiOfBijective, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.lid_symm_apply, LinearEquiv.rTensor_tmul, piLeft_tmul,
    LinearEquiv.ofBijective_apply]
  simp only [LinearMap.pi_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- The comparison map {lean}`N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i` is natural in {lean}`N`. -/
theorem piRightHom_comp_rTensor (f : N →ₗ[R] N') :
    piRightHom R R N' M ∘ₗ f.rTensor (∀ i, M i) =
      LinearMap.piMap (fun i ↦ f.rTensor (M i)) ∘ₗ piRightHom R R N M :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- Restricting scalars of {lean}`TensorProduct.piRightHom R S N M` to {lean}`R` recovers
{lean}`TensorProduct.piRightHom R R N M`. -/
@[simp]
theorem restrictScalars_piRightHom (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] :
    (piRightHom R S N M).restrictScalars R = piRightHom R R N M :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- For an arbitrary index type {lean}`ι` and a projective {lean}`R`-module {lean}`N`, the
comparison map {lean}`TensorProduct.piRightHom R S N M : N ⊗[R] (∀ i, M i) →ₗ[S] ∀ i, N ⊗[R] M i` is
injective. -/
theorem piRightHom_injective (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] [Module.Projective R N] :
    Function.Injective (piRightHom R S N M) := by
  rw [← LinearMap.coe_restrictScalars R, restrictScalars_piRightHom]
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R N›
  have hfree : Function.Injective (piRightHom R R (N →₀ R) M) := by
    classical
    intro y z h
    apply (TensorProduct.finsuppScalarLeft R (∀ i, M i) N).injective
    ext k i
    have hproj (w : (N →₀ R) ⊗[R] (∀ i, M i)) :
        TensorProduct.finsuppScalarLeft R (∀ i, M i) N w k i =
          TensorProduct.finsuppScalarLeft R (M i) N (piRightHom R R (N →₀ R) M w i) k := by
      induction w using TensorProduct.inductionOn with
      | tmul f v => simp
      | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
    rw [hproj y, hproj z, h]
  have hs_inj : Function.Injective (s.rTensor (∀ i, M i)) :=
    Function.LeftInverse.injective (g := (Finsupp.linearCombination R id).rTensor (∀ i, M i))
      fun x ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hs, LinearMap.rTensor_id,
          LinearMap.id_apply]
  refine Function.Injective.of_comp (f := LinearMap.piMap fun i ↦ s.rTensor (M i)) ?_
  rw [← LinearMap.coe_comp, ← piRightHom_comp_rTensor s, LinearMap.coe_comp]
  exact hfree.comp hs_inj

/-- Tensoring a map into a product and then comparing with the product of tensor products
tensors each of its coordinate maps. -/
@[simp]
theorem piRightHom_lTensor_pi (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (f : ∀ i, N' →ₗ[R] M i) (x : N ⊗[R] N') :
    piRightHom R S N M ((LinearMap.pi f).lTensor N x) = fun i ↦ (f i).lTensor N x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp [hx, hy, Pi.add_def]

/-- Evaluating {name}`TensorProduct.piRightHom` at coordinate {lean}`i` is {name}`LinearMap.lTensor`
of the {lean}`i`-th coordinate projection {lean}`(LinearMap.proj i : (∀ i, M i) →ₗ[R] M i)`. -/
theorem piRightHom_apply_eq_lTensor_proj (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (x : N ⊗[R] (∀ i, M i)) (i : ι) :
    piRightHom R S N M x i = (LinearMap.proj i).lTensor N x := by
  simpa only [LinearMap.pi_proj, LinearMap.lTensor_id, LinearMap.id_apply] using
    congrFun (piRightHom_lTensor_pi S (fun j ↦ LinearMap.proj (R := R) (φ := M) j) x) i

/-- Composing {lean}`TensorProduct.piRight R S N M` with {lean}`(LinearMap.pi f).lTensor N` yields
{lean}`LinearMap.pi fun i ↦ (f i).lTensor N`. -/
theorem piRight_comp_lTensor_pi (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] [Fintype ι] [DecidableEq ι] (f : ∀ i, N' →ₗ[R] M i) :
    (piRight R S N M : N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i) ∘
        ((LinearMap.pi f).lTensor N) = LinearMap.pi fun i ↦ (f i).lTensor N :=
  funext fun x ↦ funext fun i ↦ by
    simpa only [Function.comp_apply, piRight_apply, LinearMap.pi_apply] using
      congrFun (piRightHom_lTensor_pi S f x) i

/-- For a finite family {lean}`f : ∀ i, N' →ₗ[R] M i`, {lean}`LinearMap.pi fun i ↦ (f i).lTensor N`
is injective if and only if {lean}`(LinearMap.pi f).lTensor N` is injective. -/
theorem pi_lTensor_injective_iff [Finite ι] (f : ∀ i, N' →ₗ[R] M i) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).lTensor N) ↔
      Function.Injective ((LinearMap.pi f).lTensor N) := by
  classical
  let := Fintype.ofFinite ι
  rw [← piRight_comp_lTensor_pi R f, (piRight R R N M).injective.of_comp_iff]

/-- For a finite family, a tensor over a product equals a pure tensor exactly when the
corresponding coordinate equations hold. -/
theorem lTensor_pi_eq_tmul_iff [Finite ι] (f : ∀ i, N' →ₗ[R] M i)
    (x : N ⊗[R] N') (n : N) (z : ∀ i, M i) :
    (LinearMap.pi f).lTensor N x = n ⊗ₜ[R] z ↔ ∀ i, (f i).lTensor N x = n ⊗ₜ[R] z i := by
  classical
  let := Fintype.ofFinite ι
  rw [← (piRight R R N M).injective.eq_iff]
  simp only [piRight_apply, piRightHom_lTensor_pi, piRightHom_tmul, funext_iff]

end CommSemiring

section PiScalarRight

variable {A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- Read on $`\iota \to A`, the pure tensor $`a \otimes v` is {lean}`a` times the vector {lean}`v`
with coordinates mapped into {lean}`A`. -/
theorem piScalarRight_tmul_eq_smul (a : A) (v : ι → R) :
    piScalarRight R A A ι (a ⊗ₜ v) = a • (algebraMap R A ∘ v) := by
  ext i
  simp [_root_.Algebra.smul_def, mul_comm]

/-- A vector with coordinates mapped from {lean}`R` corresponds to the pure tensor $`1 \otimes v`.
This is Mathlib's {name}`TensorProduct.piScalarRight_symm_algebraMap` with the vector written as a
composite, the form in which it can be rewritten with. -/
theorem piScalarRight_symm_algebraMap_comp {S N : Type*} [CommSemiring S] [Algebra R S]
    [Semiring N] [Algebra R N] [Module S N] [IsScalarTower R S N] (v : ι → R) :
    (piScalarRight R S N ι).symm (algebraMap R N ∘ v) = 1 ⊗ₜ v :=
  piScalarRight_symm_algebraMap R S ι v

/-- {name}`TensorProduct.piScalarRight` is natural in the module: a linear map $`\varphi : N \to N'`
acting on the left factor of $`N \otimes (\iota \to R)` acts coordinatewise on $`\iota \to N`. The
scalar ring {lean}`S` of the right-hand side does not occur on the left, so it is explicit. -/
theorem piScalarRight_rTensor (S : Type*) {S' N N' : Type*} [CommSemiring S] [Algebra R S]
    [CommSemiring S'] [Algebra R S'] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid N'] [Module R N'] [Module S' N'] [IsScalarTower R S' N']
    (φ : N →ₗ[R] N') (x : N ⊗[R] (ι → R)) :
    piScalarRight R S' N' ι (LinearMap.rTensor (ι → R) φ x) = φ ∘ piScalarRight R S N ι x := by
  induction x using TensorProduct.inductionOn with
  | tmul a f => ext i; simp
  | add x y hx hy => ext i; simp only [map_add, hx, hy, Pi.add_apply, Function.comp_apply]

omit [Fintype ι] in
/-- The basis vector $`1 \otimes e_i` of $`A \otimes_{R} (\iota \to R)` is nonzero over a nontrivial
{lean}`A`. -/
theorem one_tmul_single_ne_zero [Nontrivial A] (i : ι) :
    (1 : A) ⊗ₜ[R] (Pi.single i 1 : ι → R) ≠ 0 := by
  intro h
  simpa using congr_arg (fun w ↦ piScalarRightHom R A A ι w i) h

end PiScalarRight

section OfBlocks

variable (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] {κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : κ → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]

/-- *Base change of a map assembled from blocks.* For a map {lean}`LinearMap.ofBlocks f` between
finite products assembled from blocks $`f i j : M i \to N j`, the isomorphisms
{name}`TensorProduct.piRight` of {lean}`A ⊗[R] Π i, M i` with {lean}`Π i, A ⊗[R] M i` carry the base
change of the map to the map assembled from the base-changed blocks
{lean}`fun i j ↦ (f i j).baseChange A`. -/
theorem piRight_comp_baseChange_ofBlocks (f : ∀ i j, M i →ₗ[R] N j) :
    (piRight R A A N).toLinearMap ∘ₗ (LinearMap.ofBlocks f).baseChange A =
      LinearMap.ofBlocks (fun i j ↦ (f i j).baseChange A) ∘ₗ (piRight R A A M).toLinearMap := by
  ext a x j
  simp [LinearMap.ofBlocks_apply, tmul_sum]

end OfBlocks

section CommRing

variable [CommRing R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

variable (R M) in
/-- Tensoring with a finite free module commutes with arbitrary products: both sides of the
comparison map are {lean}`κ`-fold products of the factors. -/
private theorem piRightHom_bijective_of_finite_free (κ : Type*) [Finite κ] :
    Function.Bijective (piRightHom R R (κ → R) M) := by
  classical
  have := Fintype.ofFinite κ
  let e₁ : (κ → R) ⊗[R] (∀ i, M i) ≃ₗ[R] κ → ∀ i, M i :=
    TensorProduct.comm R _ _ ≪≫ₗ piScalarRight R R (∀ i, M i) κ
  let e₂ : (∀ i, (κ → R) ⊗[R] M i) ≃ₗ[R] ∀ i, κ → M i :=
    LinearEquiv.piCongrRight fun i ↦ TensorProduct.comm R _ _ ≪≫ₗ piScalarRight R R (M i) κ
  let e₃ : (κ → ∀ i, M i) ≃ₗ[R] ∀ i, κ → M i :=
    { Equiv.piComm fun (_ : κ) i ↦ M i with
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h : e₂.toLinearMap ∘ₗ piRightHom R R (κ → R) M = (e₁ ≪≫ₗ e₃).toLinearMap :=
    TensorProduct.ext' fun x m ↦ by
      ext i k
      simp [e₁, e₂, e₃, Equiv.piComm, Function.swap]
  rw [← e₂.bijective.of_comp_iff', ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, h]
  exact LinearEquiv.bijective _

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- *Tensoring with a finitely presented module commutes with arbitrary products*: for {lean}`N`
finitely presented, {lean}`N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i` is bijective for every index type,
finite or not. -/
theorem piRightHom_bijective_of_finitePresentation (S : Type*) [CommSemiring S] [Algebra R S]
    [Module S N] [IsScalarTower R S N] [Module.FinitePresentation R N] :
    Function.Bijective (piRightHom R S N M) := by
  -- `piRightHom` is `S`-linear only for bookkeeping: as a function it is the `R`-linear one.
  rw [← LinearMap.coe_restrictScalars R, restrictScalars_piRightHom]
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R N
  -- Five lemma on the presentation `R ^ m → R ^ n → N → 0`, tensored with the product (top row)
  -- and tensored with each factor before taking the product (bottom row).
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (g.rTensor (∀ i, M i)) (f.rTensor (∀ i, M i))
    (LinearMap.piMap fun i ↦ g.rTensor (M i)) (LinearMap.piMap fun i ↦ f.rTensor (M i))
    (piRightHom R R (Fin m → R) M) (piRightHom R R (Fin n → R) M) (piRightHom R R N M)
    (piRightHom_comp_rTensor g).symm (piRightHom_comp_rTensor f).symm
    (rTensor_exact _ hfg hf) (Function.Exact.piMap fun i ↦ rTensor_exact (M i) hfg hf)
    (piRightHom_bijective_of_finite_free R M (Fin m)).surjective
    (piRightHom_bijective_of_finite_free R M (Fin n))
    (LinearMap.rTensor_surjective _ hf)
    (Function.Surjective.piMap fun i ↦ LinearMap.rTensor_surjective (M i) hf)

end CommRing

end TensorProduct

namespace LinearEquiv

open TensorProduct

variable {R : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- The scalar extension of a linear equivalence $`e : (\iota \to R) \simeq (\kappa \to R)` to an
{lean}`R`-algebra {lean}`A`: the base change
$`A \otimes_{R} (\iota \to R) \simeq A \otimes_{R} (\kappa \to R)` of {lean}`e`, transported to
coordinates along {name}`TensorProduct.piScalarRight`. It carries
$`\operatorname{algebraMap}(R, A) \circ v` to $`\operatorname{algebraMap}(R, A) \circ e(v)`
({forward}`LinearEquiv.extendScalarsPi_apply_algebraMap_comp`). -/
noncomputable def extendScalarsPi (e : (ι → R) ≃ₗ[R] (κ → R)) : (ι → A) ≃ₗ[A] (κ → A) :=
  (piScalarRight R A A ι).symm ≪≫ₗ e.baseChange R A _ _ ≪≫ₗ piScalarRight R A A κ

/-- The scalar extension of {lean}`e` acts on vectors with coordinates in {lean}`R` as {lean}`e`. -/
@[simp]
theorem extendScalarsPi_apply_algebraMap_comp (e : (ι → R) ≃ₗ[R] (κ → R)) (v : ι → R) :
    e.extendScalarsPi A (algebraMap R A ∘ v) = algebraMap R A ∘ e v := by
  rw [extendScalarsPi, trans_apply, trans_apply, ← piScalarRight_one_tmul R A ι,
    symm_apply_apply, baseChange_tmul, piScalarRight_one_tmul]

/-- The scalar extension of the identity is the identity. -/
@[simp]
theorem extendScalarsPi_refl : (refl R (ι → R)).extendScalarsPi A = refl A (ι → A) := by
  ext x : 1
  simp only [extendScalarsPi, trans_apply, refl_apply]
  rw [← one_eq_refl, baseChange_one, one_eq_refl, refl_apply, apply_symm_apply]

/-- The scalar extension of a composite is the composite of the scalar extensions. -/
theorem extendScalarsPi_trans (e : (ι → R) ≃ₗ[R] (κ → R)) (f : (κ → R) ≃ₗ[R] (μ → R)) :
    (e.trans f).extendScalarsPi A = (e.extendScalarsPi A).trans (f.extendScalarsPi A) := by
  ext x : 1
  simp only [extendScalarsPi, baseChange_trans, trans_apply, symm_apply_apply]

/-- The scalar extension of the inverse is the inverse of the scalar extension. -/
theorem extendScalarsPi_symm (e : (ι → R) ≃ₗ[R] (κ → R)) :
    e.symm.extendScalarsPi A = (e.extendScalarsPi A).symm := by
  ext x : 1
  simp only [extendScalarsPi, baseChange_symm, trans_apply, symm_trans_apply, symm_symm]

end LinearEquiv

namespace Module.Basis

variable (R : Type*) {A W ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid W] [Module A W] [Fintype ι] [DecidableEq ι]

/-- For a basis {lean}`e` of an {lean}`A`-module {lean}`W` and an {lean}`R`-algebra {lean}`A`, the
identification $`A \otimes_{R} (\iota \to R) \simeq W` of the base change of $`\iota \to R` with
{lean}`W`, sending $`a \otimes x` to
$`a \cdot \sum_i \operatorname{algebraMap}(R, A)(x(i)) \cdot e(i)`. -/
noncomputable def tensorPiEquiv (e : Basis ι A W) : A ⊗[R] (ι → R) ≃ₗ[A] W :=
  (TensorProduct.piScalarRight R A A ι).trans e.equivFun.symm

/-- The pure tensor $`a \otimes x` corresponds to {lean}`a • ∑ i, algebraMap R A (x i) • e i`. -/
@[simp]
theorem tensorPiEquiv_tmul (e : Basis ι A W) (a : A) (x : ι → R) :
    e.tensorPiEquiv R (a ⊗ₜ x) = a • ∑ i, algebraMap R A (x i) • e i := by
  simp [tensorPiEquiv, Finset.smul_sum, smul_smul, Algebra.smul_def, mul_comm]

/-- The inverse of {lean}`e.tensorPiEquiv R` takes a vector to its coordinates in {lean}`e`, read in
$`A \otimes_{R} (\iota \to R)`. -/
@[simp]
theorem tensorPiEquiv_symm_apply (e : Basis ι A W) (v : W) :
    (e.tensorPiEquiv R).symm v = (TensorProduct.piScalarRight R A A ι).symm (e.repr v) := by
  simp [tensorPiEquiv]

end Module.Basis
