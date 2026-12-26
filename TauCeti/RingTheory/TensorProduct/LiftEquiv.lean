/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition and basis bijectivity through the base change adjunction

For an $`R`-algebra $`A`, an $`R`-algebra $`S` and an $`S`-algebra map $`q \colon S \to T`,
{name}`AlgHom.liftEquiv` identifies $`R`-algebra maps $`A \to S` and $`A \to T` with $`S`-algebra
maps out of $`S \otimes_{R} A`, compatibly with composition by $`q`. We record the left-inverse
identity {forward}`AlgHom.liftEquiv_comp_includeRight` (composing
$`\operatorname{liftEquiv}(R, S, A, B)(f)` with {name}`Algebra.TensorProduct.includeRight` recovers
$`f`) and show that composing with $`q` is bijective on $`R`-algebra maps out of $`A` if and only if
it is bijective on $`S`-algebra maps out of $`S \otimes_{R} A`
({forward}`AlgHom.restrictScalars_comp_bijective_iff`). This reduces lifting problems for algebras
over an arbitrary base $`R` to lifting problems over $`S` itself.

{forward}`AlgHom.liftEquiv_rTensor_apply` describes evaluation after mapping the left tensor factor
and postcomposing the evaluation map compatibly. The adjunction is natural in the algebra $`A`: for
an $`R`-algebra map $`f` from $`A'` to $`A`, the extension of $`g \circ f` is the extension of $`g`
composed with $`S \otimes_{R} f` ({forward}`AlgHom.liftEquiv_comp_map`).

When an $`R`-algebra map $`\varphi \colon A \to B` into an $`S`-algebra $`B` carries an
$`R`-basis of $`A` to an $`S`-basis of $`B`, the induced $`S`-algebra multiplication map
$`\operatorname{liftEquiv}(R, S, A, B)(\varphi)` is bijective
({forward}`AlgHom.liftEquiv_bijective_of_basis`). When every element of $`S \otimes_{R} A` is a
pure tensor $`1 \otimes a`, $`\operatorname{liftEquiv}(R, S, A, B)(\varphi)` is surjective exactly
when $`\varphi` is ({forward}`AlgHom.liftEquiv_surjective_iff`), and injective exactly when
$`\ker \varphi` lies in the kernel of $`a \mapsto 1 \otimes a`
({forward}`AlgHom.liftEquiv_injective_iff`). This happens
when $`R \to S` is surjective; if moreover $`\varphi` is surjective and $`\ker \varphi` is generated
by the image of $`\ker (R \to S)`, the map is bijective
({forward}`AlgHom.liftEquiv_bijective_of_ker_le_map`): $`B` is the quotient of $`A` that
$`S \otimes_{R} A` is.

For Mathlib's {name}`Algebra.TensorProduct.liftEquivRight`, the same adjunction with a commutative
ring as target, extensions commute with base change along an $`R`-algebra map $`\rho : A \to B`
({forward}`AlgHom.liftEquivRight_comp_map`), and extensions
$`A \otimes_{R} M \to A \otimes_{R} N \to A \otimes_{R} M` compose to the identity once they do so
on $`M` ({forward}`AlgHom.liftEquivRight_comp_liftEquivRight_eq_id`).
-/

public section

open scoped TensorProduct

namespace AlgHom

/-- Composing {lean}`f.liftEquiv R S A B` with {name}`Algebra.TensorProduct.includeRight` recovers
{lean}`f`. -/
@[simp]
theorem liftEquiv_comp_includeRight {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (f : A →ₐ[R] B) :
    ((f.liftEquiv R S A B).restrictScalars R).comp Algebra.TensorProduct.includeRight = f :=
  (AlgHom.liftEquiv R S A B).left_inv f

/-- Tensor evaluation commutes with mapping the left factor by {lean}`g` and postcomposing by
{lean}`q` when {lean}`q` acts on the scalars through {lean}`g`. -/
theorem liftEquiv_rTensor_apply {R S U A T V : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring U] [Semiring A] [Semiring T] [Semiring V]
    [Algebra R S] [Algebra R U] [Algebra R A] [Algebra R T] [Algebra R V]
    [Algebra S T] [Algebra U V] [IsScalarTower R S T] [IsScalarTower R U V]
    (f : A →ₐ[R] T) (g : S →ₐ[R] U) (q : T →ₐ[R] V)
    (h : ∀ s, q (algebraMap S T s) = algebraMap U V (g s)) (x : S ⊗[R] A) :
    liftEquiv R U A V (q.comp f) (Algebra.TensorProduct.rTensor A g x) =
      q (liftEquiv R S A T f x) := by
  have he : ((liftEquiv R U A V (q.comp f)).restrictScalars R).comp
        (Algebra.TensorProduct.rTensor A g) =
      q.comp ((liftEquiv R S A T f).restrictScalars R) :=
    Algebra.TensorProduct.ext' fun s a ↦ by simp [Algebra.smul_def, h]
  exact DFunLike.congr_fun he x

/-- The base change adjunction is natural in the algebra: for {lean}`f : A' →ₐ[R] A`, extending
{lean}`g.comp f` to $`S \otimes_{R} A'` is extending {lean}`g` to $`S \otimes_{R} A` and
precomposing with $`S \otimes_{R} f`. -/
theorem liftEquiv_comp_map {R S A A' B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A'] [Semiring B] [Algebra R B]
    [Algebra S B] [IsScalarTower R S B] (g : A →ₐ[R] B) (f : A' →ₐ[R] A) :
    (g.liftEquiv R S A B).comp (Algebra.TensorProduct.map (AlgHom.id S S) f) =
      (g.comp f).liftEquiv R S A' B :=
  Algebra.TensorProduct.ext' fun s a ↦ by simp

section Comp

variable (R : Type*) {S T : Type*} (A : Type*) [CommSemiring R] [CommSemiring S] [Semiring T]
  [Semiring A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R A]

/-- Composing with an {lean}`S`-algebra map {lean}`q : S →ₐ[S] T` is bijective on {lean}`R`-algebra
maps out of {lean}`A` if and only if it is bijective on {lean}`S`-algebra maps out of the base
change $`S \otimes_{R} A`. -/
theorem restrictScalars_comp_bijective_iff (q : S →ₐ[S] T) :
    Function.Bijective ((q.restrictScalars R).comp : (A →ₐ[R] S) → A →ₐ[R] T) ↔
      Function.Bijective (q.comp : (S ⊗[R] A →ₐ[S] S) → S ⊗[R] A →ₐ[S] T) := by
  have hcomp : ((q.restrictScalars R).comp : (A →ₐ[R] S) → A →ₐ[R] T) =
      (liftEquiv R S A T).symm ∘ q.comp ∘ liftEquiv R S A S := by
    ext f a
    simp
  rw [hcomp, (liftEquiv R S A T).symm.bijective.of_comp_iff',
    Function.Bijective.of_comp_iff _ (liftEquiv R S A S).bijective]

end Comp

/-- If {lean}`φ : A →ₐ[R] B` maps an {lean}`R`-basis of {lean}`A` to an {lean}`S`-basis of
{lean}`B`, the induced {lean}`S`-algebra multiplication map
{lean}`liftEquiv R S A B φ : S ⊗[R] A →ₐ[S] B` is bijective. -/
theorem liftEquiv_bijective_of_basis {R S A B ι : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (φ : A →ₐ[R] B) (b : Module.Basis ι R A) (b' : Module.Basis ι S B)
    (hb : ∀ i, b' i = φ (b i)) :
    Function.Bijective (liftEquiv R S A B φ) := by
  let e := (b.baseChange S).equiv b' (Equiv.refl ι)
  have he : (liftEquiv R S A B φ).toLinearMap = e.toLinearMap :=
    (b.baseChange S).ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, (b.baseChange S).equiv_apply]
      simp [liftEquiv_tmul, hb]
  exact (liftEquiv R S A B φ).coe_toLinearMap ▸ he ▸ e.bijective

section IncludeRightSurjective

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring B]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- If every element of $`S \otimes_{R} A` is a pure tensor $`1 \otimes a`, then
{lean}`liftEquiv R S A B φ` is surjective exactly when {lean}`φ` is. -/
theorem liftEquiv_surjective_iff [Semiring A] [Algebra R A] (φ : A →ₐ[R] B)
    (hinc : Function.Surjective (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)) :
    Function.Surjective (liftEquiv R S A B φ) ↔ Function.Surjective φ := by
  -- `φ` factors as `liftEquiv R S A B φ` after the surjection `a ↦ 1 ⊗ a`.
  conv_rhs => rw [← liftEquiv_comp_includeRight (S := S) φ]
  exact (hinc.of_comp_iff _).symm

/-- If every element of $`S \otimes_{R} A` is a pure tensor $`1 \otimes a`, then
{lean}`liftEquiv R S A B φ` is injective exactly when $`\ker \varphi` is contained in the kernel of
$`a \mapsto 1 \otimes a`. -/
theorem liftEquiv_injective_iff [Ring A] [Algebra R A] (φ : A →ₐ[R] B)
    (hinc : Function.Surjective (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)) :
    Function.Injective (liftEquiv R S A B φ) ↔
      RingHom.ker (φ : A →+* B) ≤
        RingHom.ker (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A) :
          A →+* S ⊗[R] A) := by
  have hφ (a : A) : liftEquiv R S A B φ (1 ⊗ₜ a) = φ a := by rw [liftEquiv_tmul, one_smul]
  refine ⟨fun h a ha ↦ ?_, fun h z z' hz ↦ ?_⟩
  · rw [RingHom.mem_ker, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    exact h (by rw [hφ, map_zero]; exact RingHom.mem_ker.mp ha)
  · obtain ⟨a, rfl⟩ := hinc z
    obtain ⟨a', rfl⟩ := hinc z'
    simp only [Algebra.TensorProduct.includeRight_apply, hφ] at hz
    exact (RingHom.sub_mem_ker_iff_eq _).mp
      (h ((RingHom.sub_mem_ker_iff_eq (φ : A →+* B)).mpr hz))

/-- Let $`R \to S` be surjective with kernel $`I`, and let {lean}`φ : A →ₐ[R] B` be surjective with
kernel contained in (hence equal to) the ideal generated by the image of $`I`. Then
{lean}`liftEquiv R S A B φ : S ⊗[R] A →ₐ[S] B`, sending $`s \otimes a` to $`s \cdot \varphi a`, is
bijective: {lean}`B` is the base change of {lean}`A` along $`R \to S`. -/
theorem liftEquiv_bijective_of_ker_le_map [Ring A] [Algebra R A] (φ : A →ₐ[R] B)
    (hS : Function.Surjective (algebraMap R S)) (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : A →+* B) ≤ (RingHom.ker (algebraMap R S)).map (algebraMap R A)) :
    Function.Bijective (liftEquiv R S A B φ) := by
  -- `a ↦ 1 ⊗ a` is onto and kills the image of the kernel of `R → S`.
  have hinc := Algebra.TensorProduct.includeRight_surjective (R := R) (S := S) A hS
  have hle : (RingHom.ker (algebraMap R S)).map (algebraMap R A) ≤
      RingHom.ker (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A) :
        A →+* S ⊗[R] A) :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      simp [RingHom.mem_ker.mp hr, Algebra.TensorProduct.algebraMap_apply]
  exact ⟨(liftEquiv_injective_iff φ hinc).mpr (hker.trans hle),
    (liftEquiv_surjective_iff φ hinc).mpr hφ⟩

end IncludeRightSurjective

section LiftEquivRight

open Algebra.TensorProduct (includeRight liftEquivRight map)

variable {R A N : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [CommSemiring N]
  [Algebra R N]

/-- {name}`liftEquivRight` commutes with base change along an {lean}`R`-algebra map
$`\rho : A \to B`: extending $`\rho \otimes id \circ \varphi` to $`B \otimes_{R} M` and precomposing
with $`\rho \otimes id` is $`\rho \otimes id` after the extension of {lean}`φ` to
$`A \otimes_{R} M`. -/
theorem liftEquivRight_comp_map {B M : Type*} [CommRing B] [Algebra R B] [Semiring M]
    [Algebra R M] (ρ : A →ₐ[R] B) (φ : M →ₐ[R] A ⊗[R] N) :
    ((liftEquivRight R B M _ ((map ρ (AlgHom.id R N)).comp φ)).restrictScalars R).comp
        (map ρ (AlgHom.id R M)) =
      (map ρ (AlgHom.id R N)).comp ((liftEquivRight R A M _ φ).restrictScalars R) := by
  ext <;> simp

/-- If the extension of $`\psi : N \to A \otimes_{R} M` to $`A \otimes_{R} N` sends $`\varphi m` to
$`1 \otimes m` for every $`m`, then the extensions of {lean}`φ` and {lean}`ψ` compose to the
identity of $`A \otimes_{R} M`. -/
theorem liftEquivRight_comp_liftEquivRight_eq_id {M : Type*} [CommSemiring M] [Algebra R M]
    (φ : M →ₐ[R] A ⊗[R] N) (ψ : N →ₐ[R] A ⊗[R] M)
    (h : ((liftEquivRight R A N _ ψ).restrictScalars R).comp φ = includeRight) :
    (liftEquivRight R A N _ ψ).comp (liftEquivRight R A M _ φ) = AlgHom.id A _ := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun x ↦ ?_)
  simpa [← Algebra.TensorProduct.one_def] using congr($h x)

end LiftEquivRight

end AlgHom
