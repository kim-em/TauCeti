/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.PositivePart
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# The indecomposables commute with extension of scalars

Let $`A = \bigoplus_{p} A^p` be a $`\mathbb{Z}`-graded $`R`-algebra and $`S` a commutative
$`R`-algebra, and grade $`S \otimes_{R} A` by the extensions of scalars $`S \otimes_{R} A^p` of the
homogeneous components (Mathlib's {name}`GradedAlgebra.baseChange`). The positive part and the
decomposables of $`S \otimes_{R} A` are the extensions of scalars of those of $`A`, and the
indecomposables $`Q(A) = A^+ / A^+ \cdot A^+` commute with extension of scalars:
$`s \otimes [a] \mapsto [s \otimes a]` is an $`S`-linear equivalence
$`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)`, which restricts to equivalences
$`S \otimes_{R} Q^p(A) \simeq Q^p(S \otimes_{R} A)` of the homogeneous components and is natural in
linear maps inducing maps on indecomposables.

No flatness of $`S` is needed, unlike for Mathlib's comparison
{name (scope := "Mathlib.RingTheory.Ideal.CotangentBaseChange")}`Ideal.tensorCotangentHom` of the
cotangent spaces of an ideal of a commutative ring: $`A^+` is a direct summand of $`A`, and the
inverse equivalence is induced by the $`R`-linear map {forward}`TauCeti.Indecomposables.proj`
$`: A \to Q(A)` that is the class map on $`A^+` and kills the homogeneous components of degree
$`\le 0`.

For the rational cohomology algebra of a compact Lie group, of a compact dual symmetric space or of
an arithmetic group, this identifies the real and complex degree-$`p` indecomposables, on which
Borel compares invariant forms, with the extensions of scalars of the rational ones, so that their
determinant lines carry rational structures.

## Main definitions

* {forward}`TauCeti.Indecomposables.baseChangeEquiv`: the equivalence
  $`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)` of $`S`-modules.
* {forward}`TauCeti.Indecomposables.homogeneousBaseChangeEquiv`: its restriction
  $`S \otimes_{R} Q^p(A) \simeq Q^p(S \otimes_{R} A)` of $`S`-modules to the degree-$`p`
  indecomposables.

## Main results

* {forward}`TauCeti.positivePart_baseChange`,
  {forward}`TauCeti.positivePart_mul_positivePart_baseChange`: the positive part and the
  decomposables of $`S \otimes_{R} A` are the extensions of scalars of those of $`A`.
* {forward}`TauCeti.Indecomposables.map_baseChange_homogeneousSubmodule`: the equivalence carries
  the extension of scalars of $`Q^p(A)` onto $`Q^p(S \otimes_{R} A)`.
* {forward}`TauCeti.map_baseChange_positivePart_le`,
  {forward}`TauCeti.map_baseChange_positivePart_mul_positivePart_le`: the extension of scalars of a
  linear map inducing a map on indecomposables induces one too.
* {forward}`TauCeti.Indecomposables.baseChangeEquiv_comp_baseChange_map`: the equivalence is natural
  in linear maps inducing maps on indecomposables.

## References

* A. Borel, _Cohomologie de SLₙ et valeurs de fonctions zêta aux points entiers_, Ann. Scuola
  Norm. Sup. Pisa 4 (1977), §1.3, for the rational structure on the indecomposables of a real
  cohomology algebra.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- The positive part of $`S \otimes_{R} A` is the extension of scalars of the positive part of
{lean}`A`. -/
theorem positivePart_baseChange :
    positivePart (fun p => (𝒜 p).baseChange S) = (positivePart 𝒜).baseChange S :=
  le_antisymm (positivePart_le_iff.2 fun _ hp =>
      Submodule.baseChange_mono S fun _ => mem_positivePart_of_mem hp)
    (Submodule.baseChange_le_iff_le_comap.2 <| positivePart_le_iff.2 fun _ hp _ ha =>
      mem_positivePart_of_mem hp (Submodule.tmul_mem_baseChange_of_mem _ ha))

/-- The decomposables of $`S \otimes_{R} A` are the extension of scalars of the decomposables of
{lean}`A`. -/
theorem positivePart_mul_positivePart_baseChange :
    positivePart (fun p => (𝒜 p).baseChange S) * positivePart (fun p => (𝒜 p).baseChange S) =
      (positivePart 𝒜 * positivePart 𝒜).baseChange S := by
  rw [Submodule.baseChange_mul, positivePart_baseChange]

variable {𝒜 S}

/-- A tensor $`s \otimes a` with $`a \in A^+` lies in the positive part of $`S \otimes_{R} A`. -/
theorem tmul_mem_positivePart_baseChange (s : S) {a : A} (ha : a ∈ positivePart 𝒜) :
    s ⊗ₜ[R] a ∈ positivePart (fun p => (𝒜 p).baseChange S) :=
  positivePart_baseChange 𝒜 S ▸ Submodule.tmul_mem_baseChange_of_mem s ha

variable {B : Type*} [Semiring B] [Algebra R B] {ℬ : ℤ → Submodule R B} {f : A →ₗ[R] B}

/-- If $`f : A \to B` carries $`A^+` into $`B^+`, then its extension of scalars carries
$`(S \otimes_{R} A)^+` into $`(S \otimes_{R} B)^+`. -/
theorem map_baseChange_positivePart_le (hf : (positivePart 𝒜).map f ≤ positivePart ℬ) :
    (positivePart fun p => (𝒜 p).baseChange S).map (f.baseChange S) ≤
      positivePart fun p => (ℬ p).baseChange S := by
  rw [positivePart_baseChange, positivePart_baseChange, ← Submodule.baseChange_map]
  exact Submodule.baseChange_mono S hf

/-- If $`f : A \to B` carries $`A^+ \cdot A^+` into $`B^+ \cdot B^+`, then its extension of scalars
carries the decomposables of $`S \otimes_{R} A` into those of $`S \otimes_{R} B`. -/
theorem map_baseChange_positivePart_mul_positivePart_le
    (hf' : (positivePart 𝒜 * positivePart 𝒜).map f ≤ positivePart ℬ * positivePart ℬ) :
    (positivePart (fun p => (𝒜 p).baseChange S) * positivePart fun p => (𝒜 p).baseChange S).map
        (f.baseChange S) ≤
      positivePart (fun p => (ℬ p).baseChange S) * positivePart fun p => (ℬ p).baseChange S := by
  rw [positivePart_mul_positivePart_baseChange, positivePart_mul_positivePart_baseChange,
    ← Submodule.baseChange_map]
  exact Submodule.baseChange_mono S hf'

end Semiring

namespace Indecomposables

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜]

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The {lean}`R`-linear map $`Q(A) \to Q(S \otimes_{R} A)`, $`[a] \mapsto [1 \otimes a]`. -/
private def toBaseChange :
    Indecomposables 𝒜 →ₗ[R] Indecomposables (fun p => (𝒜 p).baseChange S) :=
  lift ((proj (fun p => (𝒜 p).baseChange S)).restrictScalars R ∘ₗ
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toLinearMap) fun a ha b hb => by
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeRight_apply]
    exact proj_eq_zero (positivePart_mul_positivePart_baseChange 𝒜 S ▸
      Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mul_mem_mul ha hb))

private theorem toBaseChange_mk (a : positivePart 𝒜) :
    toBaseChange S (mk 𝒜 a) =
      mk _ ⟨(1 : S) ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange 1 a.property⟩ := by
  rw [toBaseChange, lift_mk]
  exact proj_coe (𝒜 := fun p => (𝒜 p).baseChange S)
    ⟨_, tmul_mem_positivePart_baseChange 1 a.property⟩

omit [GradedAlgebra 𝒜] in
private theorem smul_mk_one_tmul (s : S) (a : positivePart 𝒜) :
    s • mk (fun p => (𝒜 p).baseChange S)
        ⟨(1 : S) ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange 1 a.property⟩ =
      mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩ := by
  rw [← map_smul]
  congr 1
  ext
  simp [smul_tmul']

/-- The {lean}`S`-linear map $`Q(S \otimes_{R} A) \to S \otimes_{R} Q(A)` induced by the extended
class map. -/
private def ofBaseChange :
    Indecomposables (fun p => (𝒜 p).baseChange S) →ₗ[S] S ⊗[R] Indecomposables 𝒜 :=
  lift ((proj 𝒜).baseChange S) fun a ha b hb => by
    have h : (positivePart 𝒜 * positivePart 𝒜).baseChange S ≤
        LinearMap.ker ((proj 𝒜).baseChange S) :=
      Submodule.baseChange_le_iff_le_comap.2 fun x hx => by simp [proj_eq_zero hx]
    exact LinearMap.mem_ker.1
      (h (positivePart_mul_positivePart_baseChange 𝒜 S ▸ Submodule.mul_mem_mul ha hb))

private theorem ofBaseChange_mk (s : S) (a : positivePart 𝒜) :
    ofBaseChange S (mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩) =
      s ⊗ₜ[R] mk 𝒜 a := by
  simp [ofBaseChange]

/-- The surjection $`S \otimes_{R} A^+ \to (S \otimes_{R} A)^+`, $`s \otimes a \mapsto s \otimes a`.
-/
private def tensorPositivePart :
    S ⊗[R] positivePart 𝒜 →ₗ[S] positivePart (fun p => (𝒜 p).baseChange S) :=
  (LinearEquiv.ofEq _ _ (positivePart_baseChange 𝒜 S).symm).toLinearMap ∘ₗ
    (positivePart 𝒜).toBaseChange S

omit [GradedAlgebra 𝒜] in
private theorem tensorPositivePart_surjective :
    Function.Surjective (tensorPositivePart (𝒜 := 𝒜) S) := by
  rw [tensorPositivePart, LinearMap.coe_comp]
  exact (LinearEquiv.surjective _).comp (Submodule.toBaseChange_surjective _ _)

omit [GradedAlgebra 𝒜] in
private theorem tensorPositivePart_tmul (s : S) (a : positivePart 𝒜) :
    tensorPositivePart S (s ⊗ₜ[R] a) =
      ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩ := by
  ext
  simp [tensorPositivePart, Submodule.coe_toBaseChange_tmul]

/-- *The indecomposables commute with extension of scalars*: for a $`\mathbb{Z}`-graded
{lean}`R`-algebra {lean}`A` and a commutative {lean}`R`-algebra {lean}`S`, the map
$`s \otimes [a] \mapsto [s \otimes a]` is an {lean}`S`-linear equivalence
$`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)`, where $`S \otimes_{R} A` is graded by the
$`S \otimes_{R} A^p`. -/
def baseChangeEquiv :
    S ⊗[R] Indecomposables 𝒜 ≃ₗ[S] Indecomposables (fun p => (𝒜 p).baseChange S) :=
  LinearEquiv.ofLinearMap ((toBaseChange S).liftBaseChange S) (ofBaseChange S)
    (hom_ext fun x => by
      obtain ⟨y, rfl⟩ := tensorPositivePart_surjective S x
      induction y with
      | tmul s a =>
        simp [tensorPositivePart_tmul, ofBaseChange_mk, toBaseChange_mk, smul_mk_one_tmul]
      | add y z hy hz => simp only [map_add, hy, hz])
    (TensorProduct.AlgebraTensorModule.ext fun s q => by
      obtain ⟨a, rfl⟩ := mk_surjective q
      simp [toBaseChange_mk, ofBaseChange_mk, smul_tmul'])

/-- The equivalence $`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)` sends $`s \otimes [a]` to
$`[s \otimes a]`. -/
@[simp]
theorem baseChangeEquiv_tmul_mk (s : S) (a : positivePart 𝒜) :
    baseChangeEquiv S (s ⊗ₜ[R] mk 𝒜 a) =
      mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩ := by
  simp [baseChangeEquiv, toBaseChange_mk, smul_mk_one_tmul]

/-- The inverse of $`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)` sends $`[s \otimes a]` to
$`s \otimes [a]`. -/
@[simp]
theorem baseChangeEquiv_symm_mk_tmul (s : S) (a : positivePart 𝒜) :
    (baseChangeEquiv S).symm
        (mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩) =
      s ⊗ₜ[R] mk 𝒜 a := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul_mk]

section Map

variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {f : A →ₗ[R] B}

/-- *Naturality* of $`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)`: it intertwines the extension of
scalars of the map $`Q(f)` induced by $`f : A \to B` with the map induced by the extension of
scalars of {lean}`f`. -/
theorem baseChangeEquiv_comp_baseChange_map (hf : (positivePart 𝒜).map f ≤ positivePart ℬ)
    (hf' : (positivePart 𝒜 * positivePart 𝒜).map f ≤ positivePart ℬ * positivePart ℬ) :
    (baseChangeEquiv S).toLinearMap ∘ₗ (map f hf hf').baseChange S =
      map (f.baseChange S) (map_baseChange_positivePart_le hf)
          (map_baseChange_positivePart_mul_positivePart_le hf') ∘ₗ
        (baseChangeEquiv S).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s q => ?_
  obtain ⟨a, rfl⟩ := mk_surjective q
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, map_mk, LinearEquiv.coe_toLinearMap,
    baseChangeEquiv_tmul_mk]

end Map

/-- The equivalence $`S \otimes_{R} Q(A) \simeq Q(S \otimes_{R} A)` carries the extension of scalars
of the degree-{lean}`p` indecomposables of {lean}`A` onto the degree-{lean}`p` indecomposables of
$`S \otimes_{R} A`. -/
theorem map_baseChange_homogeneousSubmodule (p : ℤ) :
    ((homogeneousSubmodule 𝒜 p).baseChange S).map (baseChangeEquiv S).toLinearMap =
      homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p := by
  have h : DirectSum.IsInternal fun q =>
      ((homogeneousSubmodule 𝒜 q).baseChange S).map (baseChangeEquiv S).toLinearMap :=
    (DirectSum.IsInternal.baseChange (homogeneousSubmodule 𝒜)
      (isInternal_homogeneousSubmodule (𝒜 := 𝒜))).map_linearEquiv _
  let := h.chooseDecomposition
  let := (isInternal_homogeneousSubmodule (𝒜 := fun p => (𝒜 p).baseChange S)).chooseDecomposition
  -- Both families are internal direct sum decompositions of `Q(S ⊗[R] A)`, so it suffices that
  -- the first is contained in the second.
  refine congrFun (DirectSum.Decomposition.eq_of_subset (fun q =>
    ((homogeneousSubmodule 𝒜 q).baseChange S).map (baseChangeEquiv S).toLinearMap)
    (homogeneousSubmodule (fun p => (𝒜 p).baseChange S)) fun q => ?_) p
  refine Submodule.map_le_iff_le_comap.2 (Submodule.baseChange_le_iff_le_comap.2 fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := mem_homogeneousSubmodule_iff.1 hx
  simpa using mk_mem_homogeneousSubmodule (Submodule.tmul_mem_baseChange_of_mem (1 : S) ha)

/-- *The degree-{lean}`p` indecomposables commute with extension of scalars*: the restriction
$`S \otimes_{R} Q^p(A) \simeq Q^p(S \otimes_{R} A)` of
{name}`TauCeti.Indecomposables.baseChangeEquiv`. -/
def homogeneousBaseChangeEquiv (p : ℤ) :
    S ⊗[R] homogeneousSubmodule 𝒜 p ≃ₗ[S]
      homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p :=
  (LinearEquiv.ofBijective _
      (DirectSum.IsInternal.toBaseChange_bijective (homogeneousSubmodule 𝒜)
        (isInternal_homogeneousSubmodule (𝒜 := 𝒜)) p)).trans <|
    ((baseChangeEquiv S).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_baseChange_homogeneousSubmodule S p))

/-- The equivalence of degree-{lean}`p` indecomposables is the restriction of the equivalence of all
indecomposables. -/
@[simp]
theorem coe_homogeneousBaseChangeEquiv_tmul (p : ℤ) (s : S) (x : homogeneousSubmodule 𝒜 p) :
    (homogeneousBaseChangeEquiv S p (s ⊗ₜ[R] x) : Indecomposables fun p => (𝒜 p).baseChange S) =
      baseChangeEquiv S (s ⊗ₜ[R] (x : Indecomposables 𝒜)) := by
  simp [homogeneousBaseChangeEquiv, Submodule.coe_toBaseChange_tmul]

end Indecomposables

end TauCeti
