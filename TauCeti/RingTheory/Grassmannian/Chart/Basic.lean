/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Basis.Basic
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
public import TauCeti.RingTheory.Grassmannian.Basic
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

import Mathlib.RingTheory.Flat.LocallyFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Standard affine charts of the Grassmannian

Let $`M` be a module over a commutative ring $`R`. Mathlib's {name}`Module.Grassmannian` of $`R`,
$`M` and $`k`, written $`G(k, M; R)`, is the set of submodules $`N \le M` whose quotient $`M / N` is
finite projective of constant rank $`k`, and {name}`Module.Grassmannian.functor` (at $`k`) is the
functor $`A \mapsto G(k, A \otimes_{R} M; A)` on commutative $`R`-algebras. This file constructs the
standard affine charts of this functor and proves that each of them is represented by an explicit
$`R`-algebra.

For a family $`x : \operatorname{Fin} k \to M`, the chart {forward}`Module.Grassmannian.chart` (over
$`R`, at $`x`) consists of those $`N \in G(k, M; R)` for which the images of the $`x(i)` form a
basis of $`M / N`, that is, for which $`R^k \to M \to M / N` is bijective. Such an $`N` is the
kernel of a unique linear map $`\varphi : M \to R^k` with $`\varphi(x(i)) = e_i`, namely the inverse
of $`R^k \simeq M / N` composed with the projection; conversely the kernel of any such $`\varphi`
lies in the chart ({forward}`Module.Grassmannian.chartEquiv`). Over an $`R`-algebra $`A` the same
applies to $`A \otimes_{R} M` and the family $`1 \otimes x(i)`, and an $`A`-linear map
$`A \otimes_{R} M \to A^k` is an $`R`-linear map $`M \to A^k`. These are the $`R`-algebra maps out
of the quotient {forward}`Module.Grassmannian.ChartAlgebra` (of $`R` and $`x`) of the symmetric
algebra on $`M^k` by the relations $`\varphi(x(i)) = e_i`. Base change along $`A \to B` of the
kernel of $`A \otimes_{R} M \to A^k` is the kernel of the base-changed map
({forward}`Module.Grassmannian.map_ofSurjective_liftBaseChange`), so the charts over all $`A` form a
subfunctor {forward}`Module.Grassmannian.chartFunctor` (of $`R` and $`x`) of the Grassmannian
functor, corepresented by
{forward}`Module.Grassmannian.ChartAlgebra` (of $`R` and $`x`)
({forward}`Module.Grassmannian.chartHomEquiv`, natural by
{forward}`Module.Grassmannian.chartHomEquiv_comp`).

These charts are the affine pieces from which the Grassmannian scheme is glued. That they are open
subfunctors and cover the Grassmannian functor is proved in
{module -checked}`TauCeti.RingTheory.Grassmannian.Chart.Locus`, and the transition maps between them
are constructed in {module -checked}`TauCeti.RingTheory.Grassmannian.Chart.Transition`.

## Main definitions

* {forward}`Module.Grassmannian.chart` (over $`R`, at $`x`): the chart of $`G(k, M; R)` at
  $`x : \operatorname{Fin} k \to M`.
* {forward}`Module.Grassmannian.chartEquiv` (of $`R` and $`x`): the chart at $`x` is in bijection
  with the linear maps $`\varphi : M \to R^k` with $`\varphi(x(i)) = e_i`.
* {forward}`Module.Grassmannian.chartFunctor` (of $`R` and $`x`): the chart at $`x` as a subfunctor
  of {name}`Module.Grassmannian.functor` (at $`k`).
* {forward}`Module.Grassmannian.chartBasisEquiv`: the points of the chart at the last $`k` vectors
  of a basis are the $`\iota \times k` matrices.
* {forward}`Module.Grassmannian.ChartAlgebra` (of $`R` and $`x`): the coordinate ring of the chart
  at $`x`.
* {forward}`Module.Grassmannian.chartHomEquiv` (of $`R`, $`x` and $`A`): $`R`-algebra maps
  $`\operatorname{ChartAlgebra}(R, x) \to A` are the points of the chart over $`A`.

## Main results

* {forward}`Module.Grassmannian.mem_chart_iff_sup_eq_top`: $`N` lies in the chart at $`x` exactly
  when the images of the $`x(i)` generate $`M / N`.
* {forward}`Module.Grassmannian.grassmannianCongr_mem_chart` and
  {forward}`Module.Grassmannian.chartEquiv_grassmannianCongr_apply`: transport of charts and of
  their linear forms along a linear equivalence.
* {forward}`Module.Grassmannian.map_ofSurjective_liftBaseChange`: base change along $`A \to B` sends
  the kernel of a surjection $`A \otimes_{R} M \to A^k` to the kernel of its base change
  $`B \otimes_{R} M \to B^k`.
* {forward}`Module.Grassmannian.toSubmodule_chartBasisEquiv_symm`: the point of a basis chart with
  matrix $`\Phi` is the graph of $`-\Phi`, spanned by the vectors
  {forward}`Module.Grassmannian.chartGraphVector`.
* {forward}`Module.Grassmannian.chartHomEquiv_comp`:
  {forward (full := Module.Grassmannian.chartHomEquiv)}`chartHomEquiv` is natural in the algebra.
* {forward}`Module.Grassmannian.chartCorepresentableBy`: the chart subfunctor, on $`R`-algebras in
  the universe of {forward}`Module.Grassmannian.ChartAlgebra` (of $`R` and $`x`), is corepresented
  by {forward}`Module.Grassmannian.ChartAlgebra` (of $`R` and $`x`).

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u v w

open CategoryTheory TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

section Chart

variable (R) in
/-- The chart of {lean}`G(k, M; R)` at {lean}`x : Fin k → M`: the points $`N` for which the images
of the $`x(i)` form a basis of $`M / N`, that is, for which $`R^k \to M \to M / N` is bijective. -/
def chart (x : Fin k → M) : Set G(k, M; R) :=
  {N | Function.Bijective (N.toSubmodule.mkQ ∘ₗ Fintype.linearCombination R x)}

@[simp]
theorem mem_chart_iff {x : Fin k → M} {N : G(k, M; R)} :
    N ∈ chart R x ↔ Function.Bijective (N.toSubmodule.mkQ ∘ₗ Fintype.linearCombination R x) :=
  (Iff.rfl)

/-- {lean}`N` lies in the chart at {lean}`x` exactly when {lean}`N` and the $`x(i)` together span
{lean}`M`, that is, when the images of the $`x(i)` generate $`M / N`. -/
theorem mem_chart_iff_sup_eq_top {x : Fin k → M} {N : G(k, M; R)} :
    N ∈ chart R x ↔ N.toSubmodule ⊔ Submodule.span R (Set.range x) = ⊤ := by
  rw [mem_chart_iff, ← Submodule.map_mkQ_eq_top, ← Fintype.range_linearCombination,
    ← LinearMap.range_comp, LinearMap.range_eq_top]
  exact ⟨Function.Bijective.surjective, fun h ↦ bijective_of_surjective_of_rankAtStalk_eq h
    fun m _ ↦ by rw [rankAtStalk_fin_fun, N.rankAtStalk_eq]⟩

/-- The kernel of a linear map $`\varphi : M \to R^k` with $`\varphi(x(i)) = e_i` lies in the chart
at {lean}`x`. -/
theorem ofSurjective_mem_chart {x : Fin k → M} {φ : M →ₗ[R] Fin k → R}
    (hφ : ∀ i, φ (x i) = Pi.single i 1) :
    ofSurjective φ (TauCeti.leftInverse_fintypeLinearCombination hφ).surjective
      (rankAtStalk_fin_fun k) ∈ chart R x := by
  set e := φ.quotKerEquivOfSurjective (TauCeti.leftInverse_fintypeLinearCombination hφ).surjective
  -- `R^k → M ⧸ ker φ` is the inverse of `M ⧸ ker φ ≃ R^k`
  have h : (LinearMap.ker φ).mkQ ∘ₗ Fintype.linearCombination R x = (e.symm : _ →ₗ[R] _) :=
    LinearMap.ext fun v ↦ e.injective <| by
      simpa [e] using TauCeti.leftInverse_fintypeLinearCombination hφ v
  rw [mem_chart_iff, toSubmodule_ofSurjective, h]
  exact LinearEquiv.bijective _

/-- The linear isomorphism $`R^k \simeq M / N` for {lean}`N` in the chart at {lean}`x`. -/
noncomputable def chartQuotEquiv {x : Fin k → M} (N : chart R x) :
    (Fin k → R) ≃ₗ[R] M ⧸ N.val.toSubmodule :=
  LinearEquiv.ofBijective (N.val.toSubmodule.mkQ ∘ₗ Fintype.linearCombination R x) N.property

@[simp]
theorem chartQuotEquiv_apply {x : Fin k → M} (N : chart R x) (v : Fin k → R) :
    chartQuotEquiv N v = Submodule.Quotient.mk (Fintype.linearCombination R x v) :=
  (rfl)

variable (R) in
/-- The chart at {lean}`x` is in bijection with the linear maps $`\varphi : M \to R^k` with
$`\varphi(x(i)) = e_i`: a point $`N` corresponds to the inverse of $`R^k \simeq M / N` composed with
the projection, and $`\varphi` corresponds to its kernel. -/
noncomputable def chartEquiv (x : Fin k → M) :
    chart R x ≃ {φ : M →ₗ[R] Fin k → R // ∀ i, φ (x i) = Pi.single i 1} where
  toFun N := ⟨(chartQuotEquiv N).symm.toLinearMap ∘ₗ N.val.toSubmodule.mkQ, fun i ↦ by
    apply (chartQuotEquiv N).injective
    simp⟩
  invFun φ := ⟨_, ofSurjective_mem_chart φ.property⟩
  left_inv N := by
    ext : 2
    simp [LinearMap.ker_comp]
  right_inv φ := by
    ext m : 2
    -- `R^k ≃ M ⧸ ker φ` sends `φ m` to the class of `m`
    refine (LinearEquiv.symm_apply_eq _).2 ((Submodule.Quotient.eq _).2 ?_)
    rw [toSubmodule_ofSurjective, LinearMap.mem_ker, map_sub,
      TauCeti.leftInverse_fintypeLinearCombination φ.property, sub_self]

@[simp]
theorem toSubmodule_chartEquiv_symm_apply (x : Fin k → M)
    (φ : {φ : M →ₗ[R] Fin k → R // ∀ i, φ (x i) = Pi.single i 1}) :
    ((chartEquiv R x).symm φ).val.toSubmodule = LinearMap.ker φ.val :=
  toSubmodule_ofSurjective _ _ _

@[simp]
theorem chartEquiv_apply_apply_self (x : Fin k → M) (N : chart R x) (i : Fin k) :
    (chartEquiv R x N).val (x i) = Pi.single i 1 :=
  (chartEquiv R x N).property i

/-- The linear map $`M \to R^k` attached to a point {lean}`N` of the chart at {lean}`x`, followed by
$`R^k \simeq M / N`, is the projection $`M \to M / N`. -/
theorem chartQuotEquiv_chartEquiv_apply (x : Fin k → M) (N : chart R x) (m : M) :
    chartQuotEquiv N ((chartEquiv R x N).val m) = Submodule.Quotient.mk m := by
  simp [chartEquiv]

@[simp]
theorem ker_chartEquiv_apply (x : Fin k → M) (N : chart R x) :
    LinearMap.ker (chartEquiv R x N).val = N.val.toSubmodule := by
  rw [← toSubmodule_chartEquiv_symm_apply, Equiv.symm_apply_apply]

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- *Charts are transported along linear equivalences.* If {lean}`N` lies in the chart at {lean}`x`,
then its image under a linear equivalence {lean}`e` lies in the chart at $`e \circ x`. -/
theorem grassmannianCongr_mem_chart (e : M ≃ₗ[R] M') {x : Fin k → M} {N : G(k, M; R)}
    (hN : N ∈ chart R x) : e.grassmannianCongr N ∈ chart R (e ∘ x) := by
  rw [mem_chart_iff_sup_eq_top] at hN ⊢
  have h : (e.grassmannianCongr N).toSubmodule ⊔ Submodule.span R (Set.range (e ∘ x)) =
      (N.toSubmodule ⊔ Submodule.span R (Set.range x)).map (e : M →ₗ[R] M') := by
    rw [Submodule.map_sup, Submodule.map_span, ← Set.range_comp,
      LinearEquiv.toSubmodule_grassmannianCongr_apply, LinearEquiv.coe_toLinearMap]
  rw [h, hN, Submodule.map_top, LinearEquiv.range]

/-- *Transport of the linear form of a chart.* The linear map $`M' \to R^k` of the chart at
$`e \circ x` attached to the image of {lean}`N` under a linear equivalence {lean}`e` is that of
{lean}`N`, composed with $`e^{-1}`. -/
theorem chartEquiv_grassmannianCongr_apply (e : M ≃ₗ[R] M') {x : Fin k → M} (N : chart R x)
    (m : M) :
    (chartEquiv R (e ∘ x) ⟨e.grassmannianCongr N.val, grassmannianCongr_mem_chart e N.property⟩).val
      (e m) = (chartEquiv R x N).val m := by
  have h : (⟨e.grassmannianCongr N.val, grassmannianCongr_mem_chart e N.property⟩ :
      chart R (e ∘ x)) = (chartEquiv R (e ∘ x)).symm
        ⟨(chartEquiv R x N).val ∘ₗ e.symm.toLinearMap, fun i ↦ by simp⟩ := by
    refine Subtype.ext (Grassmannian.ext ?_)
    rw [toSubmodule_chartEquiv_symm_apply, LinearEquiv.toSubmodule_grassmannianCongr_apply,
      LinearMap.ker_comp, ker_chartEquiv_apply, Submodule.comap_equiv_eq_map_symm,
      LinearEquiv.symm_symm]
  rw [h, Equiv.apply_symm_apply]
  simp

/-- {name}`Module.Grassmannian.chartEquiv_grassmannianCongr_apply` with the transported chart and
point given by equations. -/
theorem chartEquiv_apply_eq_of_grassmannianCongr (e : M ≃ₗ[R] M') {x : Fin k → M}
    {y : Fin k → M'} (hxy : e ∘ x = y) {N : G(k, M; R)} {N' : G(k, M'; R)}
    (hNN' : e.grassmannianCongr N = N') (hN : N ∈ chart R x) (hN' : N' ∈ chart R y) (m : M) :
    (chartEquiv R y ⟨N', hN'⟩).val (e m) = (chartEquiv R x ⟨N, hN⟩).val m := by
  subst hxy hNN'
  exact chartEquiv_grassmannianCongr_apply e ⟨N, hN⟩ m

end Chart

section BaseChange

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

-- For `B` an `A`-algebra and `ψ : M → A^k` whose base change `φ : A ⊗[R] M → A^k` is surjective,
-- the map `B ⊗[R] M → B ⊗[A] ((A ⊗[R] M) ⧸ ker φ)` underlying `Grassmannian.map`, followed by
-- `B ⊗[A] ((A ⊗[R] M) ⧸ ker φ) ≃ B ⊗[A] A^k ≃ B^k`, is the base change of `M → A^k → B^k`.
private lemma piScalarRight_comp_baseChangeMkQ [Algebra A B] [IsScalarTower R A B]
    (ψ : M →ₗ[R] Fin k → A) (hψ : Function.Surjective (ψ.liftBaseChange A)) :
    (((ψ.liftBaseChange A).quotKerEquivOfSurjective hψ).baseChange A B _ _ ≪≫ₗ
        TensorProduct.piScalarRight A B B (Fin k)).toLinearMap ∘ₗ
        baseChangeMkQ B (LinearMap.ker (ψ.liftBaseChange A)) =
      ((IsScalarTower.toAlgHom R A B).toLinearMap.compLeft (Fin k) ∘ₗ ψ).liftBaseChange B := by
  ext m i
  simp [Algebra.smul_def]

/-- If the base change $`A \otimes_{R} M \to A^k` of $`\psi : M \to A^k` is surjective, then so is
the base change $`B \otimes_{R} M \to B^k` of $`f \circ \psi`, for every algebra map $`f : A \to B`.
-/
theorem liftBaseChange_compLeft_surjective (f : A →ₐ[R] B) (ψ : M →ₗ[R] Fin k → A)
    (hψ : Function.Surjective (ψ.liftBaseChange A)) :
    Function.Surjective ((f.toLinearMap.compLeft (Fin k) ∘ₗ ψ).liftBaseChange B) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  rw [← hf, ← piScalarRight_comp_baseChangeMkQ ψ hψ]
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.surjective _).comp (baseChangeMkQ_surjective _)

/-- Base change along an algebra map $`f : A \to B` sends the kernel of the surjection
$`A \otimes_{R} M \to A^k` induced by $`\psi : M \to A^k` to the kernel of the surjection
$`B \otimes_{R} M \to B^k` induced by $`f \circ \psi`. -/
theorem map_ofSurjective_liftBaseChange (f : A →ₐ[R] B) (ψ : M →ₗ[R] Fin k → A)
    (hψ : Function.Surjective (ψ.liftBaseChange A)) :
    map f (ofSurjective (ψ.liftBaseChange A) hψ (rankAtStalk_fin_fun k)) =
      ofSurjective ((f.toLinearMap.compLeft (Fin k) ∘ₗ ψ).liftBaseChange B)
        (liftBaseChange_compLeft_surjective f ψ hψ) (rankAtStalk_fin_fun k) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have h := congrArg LinearMap.ker (piScalarRight_comp_baseChangeMkQ (B := B) ψ hψ)
  rw [LinearEquiv.ker_comp, hf] at h
  ext : 1
  rw [map_toSubmodule, toSubmodule_ofSurjective, toSubmodule_ofSurjective, h]

end BaseChange

section ChartFunctor

variable (R) {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Over an {lean}`R`-algebra {lean}`A`, the chart of {lean}`G(k, A ⊗[R] M; A)` at the family
$`1 \otimes x(i)` is in bijection with the {lean}`R`-linear maps $`\psi : M \to A^k` with
$`\psi(x(i)) = e_i`: the point attached to $`\psi` is the kernel of $`A \otimes_{R} M \to A^k`,
$`a \otimes m \mapsto a \cdot \psi(m)`. -/
noncomputable def chartBaseChangeEquiv (A : Type w) [CommRing A] [Algebra R A] (x : Fin k → M) :
    chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) ≃
      {ψ : M →ₗ[R] Fin k → A // ∀ i, ψ (x i) = Pi.single i 1} :=
  (chartEquiv A _).trans <|
    (LinearMap.liftBaseChangeEquiv A).symm.toEquiv.subtypeEquiv fun φ ↦ by simp

variable {R}

@[simp]
theorem chartBaseChangeEquiv_apply_apply (x : Fin k → M)
    (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) (m : M) :
    (chartBaseChangeEquiv R A x N).val m = (chartEquiv A _ N).val (1 ⊗ₜ m) := by
  simp [chartBaseChangeEquiv]

@[simp]
theorem toSubmodule_chartBaseChangeEquiv_symm_apply (x : Fin k → M)
    (ψ : {ψ : M →ₗ[R] Fin k → A // ∀ i, ψ (x i) = Pi.single i 1}) :
    ((chartBaseChangeEquiv R A x).symm ψ).val.toSubmodule = LinearMap.ker (ψ.val.liftBaseChange A)
        :=
  toSubmodule_ofSurjective _ _ _

/-- The chart points over {lean}`A` and {lean}`B` attached to $`\psi : M \to A^k` and to
$`f \circ \psi : M \to B^k` correspond under base change along $`f : A \to B`. -/
theorem map_chartBaseChangeEquiv_symm (f : A →ₐ[R] B) (x : Fin k → M)
    (ψ : {ψ : M →ₗ[R] Fin k → A // ∀ i, ψ (x i) = Pi.single i 1}) :
    map f ((chartBaseChangeEquiv R A x).symm ψ).val =
      ((chartBaseChangeEquiv R B x).symm ⟨f.toLinearMap.compLeft (Fin k) ∘ₗ ψ.val, fun i ↦ by
        ext j
        simp [ψ.property, Pi.single_apply, apply_ite f]⟩).val :=
  map_ofSurjective_liftBaseChange f ψ.val
    (TauCeti.leftInverse_fintypeLinearCombination (x := fun i ↦ (1 : A) ⊗ₜ[R] x i)
      fun i ↦ by simp [ψ.property]).surjective

variable (R) in
/-- The chart at {lean}`x : Fin k → M` as a subfunctor of the Grassmannian functor
$`A \mapsto G(k, A \otimes_{R} M; A)`: over $`A`, it is the chart of $`G(k, A \otimes_{R} M; A)` at
the family $`1 \otimes x(i)`. -/
def chartFunctor (x : Fin k → M) : Subfunctor (functor.{u, v, w} (R := R) (M := M) k) where
  obj A := chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)
  map {A B} f N hN := by
    obtain ⟨ψ, hψ⟩ := (chartBaseChangeEquiv R A x).symm.surjective ⟨N, hN⟩
    obtain rfl : ((chartBaseChangeEquiv R A x).symm ψ).val = N := congrArg Subtype.val hψ
    -- the image of `N` under `(functor k).map f` is `map f.hom N`, a point of the chart over `B`
    have h : map f.hom ((chartBaseChangeEquiv R A x).symm ψ).val ∈
        chart B (fun i ↦ (1 : B) ⊗ₜ[R] x i) := by
      rw [map_chartBaseChangeEquiv_symm]
      exact Subtype.prop _
    exact h

@[simp]
theorem mem_chartFunctor_obj_iff (x : Fin k → M) (A : CommAlgCat.{w} R)
    (N : G(k, A ⊗[R] M; A)) :
    N ∈ (chartFunctor R x).obj A ↔ N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) :=
  (Iff.rfl)

end ChartFunctor

section Basis

variable {ι : Type*} (b : Basis (ι ⊕ Fin k) R M) (A : Type w) [CommRing A] [Algebra R A]

/-- The chart at the last {lean}`k` vectors of a basis {lean}`b` of {lean}`M` is the affine space of
$`\iota \times k` matrices: a point over {lean}`A` corresponds to the matrix of the values
$`\psi(b(\operatorname{inl}(l)))(j)` of the linear map $`\psi : M \to A^k`, with
$`\psi(b(\operatorname{inr}(j))) = e_j`, whose base change it is the kernel of. -/
noncomputable def chartBasisEquiv :
    chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j)) ≃ Matrix ι (Fin k) A :=
  ((chartBaseChangeEquiv R A _).trans (b.constrSumInrEquiv fun j ↦ Pi.single j 1)).trans Matrix.of

variable {A}

private theorem chartBasisEquiv_symm_apply_eq (Φ : Matrix ι (Fin k) A) :
    (chartBasisEquiv b A).symm Φ =
      (chartBaseChangeEquiv R A _).symm
        ((b.constrSumInrEquiv fun j ↦ Pi.single j 1).symm (Matrix.of.symm Φ)) :=
  (rfl)

/-- The entries of the matrix of a chart point are the values on {lean}`(1 : A) ⊗ₜ[R] b (Sum.inl l)`
of the linear map $`A \otimes_{R} M \to A^k` whose kernel it is. -/
@[simp]
theorem chartBasisEquiv_apply (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) (l : ι) :
    chartBasisEquiv b A N l = (chartEquiv A _ N).val (1 ⊗ₜ b (Sum.inl l)) :=
  (b.constrSumInrEquiv_apply _ _ l).trans (chartBaseChangeEquiv_apply_apply _ N _)

/-- The vector
$`1 \otimes b(\operatorname{inl}(l)) - \sum_j \Phi(l, j) \cdot (1 \otimes b(\operatorname{inr}(j)))`
of $`A \otimes_{R} M`. These vectors span the point of the chart with matrix {lean}`Φ`: it is the
graph of $`-\Phi`. -/
noncomputable def chartGraphVector (Φ : Matrix ι (Fin k) A) (l : ι) : A ⊗[R] M :=
  (1 : A) ⊗ₜ b (Sum.inl l) - ∑ j, Φ l j • (1 : A) ⊗ₜ[R] b (Sum.inr j)

/-- The defining formula of the graph vector {lean}`chartGraphVector b Φ l`. -/
theorem chartGraphVector_def (Φ : Matrix ι (Fin k) A) (l : ι) :
    chartGraphVector b Φ l =
      (1 : A) ⊗ₜ b (Sum.inl l) - ∑ j, Φ l j • (1 : A) ⊗ₜ[R] b (Sum.inr j) :=
  (rfl)

/-- At the matrix $`-1` the graph vectors are the sums of paired basis vectors. -/
@[simp] theorem chartGraphVector_neg_one (b : Basis (Fin k ⊕ Fin k) R M) (i : Fin k) :
    chartGraphVector b (-1 : Matrix (Fin k) (Fin k) A) i =
      (1 : A) ⊗ₜ[R] b (.inl i) + (1 : A) ⊗ₜ[R] b (.inr i) := by
  rw [chartGraphVector_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [neg_one_smul A ((1 : A) ⊗ₜ[R] b (.inr i))]
  · intro j _ hj
    simp [Ne.symm hj]

/-- *The point of the chart with matrix {lean}`Φ` is the graph of $`-\Phi`*: it is spanned by the
graph vectors
$`1 \otimes b(\operatorname{inl}(l)) - \sum_j \Phi(l, j) \cdot (1 \otimes b(\operatorname{inr}(j)))`.
-/
theorem toSubmodule_chartBasisEquiv_symm (Φ : Matrix ι (Fin k) A) :
    ((chartBasisEquiv b A).symm Φ).val.toSubmodule =
      Submodule.span A (Set.range (chartGraphVector b Φ)) := by
  rw [chartBasisEquiv_symm_apply_eq, toSubmodule_chartBaseChangeEquiv_symm_apply,
    Basis.coe_constrSumInrEquiv_symm_apply]
  set ψ : M →ₗ[R] Fin k → A := b.constr ℕ (Sum.elim (Matrix.of.symm Φ) fun j ↦ Pi.single j 1)
  have hψl (l : ι) : ψ (b (Sum.inl l)) = Φ l := by ext j; simp [ψ]
  have hψr (j : Fin k) : ψ (b (Sum.inr j)) = Pi.single j 1 := by simp [ψ]
  set x : Fin k → A ⊗[R] M := fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j)
  -- `T v = v - ∑ⱼ (ψ_A v)ⱼ • x j` is the identity on the kernel of `ψ_A`, and its range is spanned
  -- by its values on the basis `1 ⊗ b i`: the graph vectors and zero
  set T : A ⊗[R] M →ₗ[A] A ⊗[R] M :=
    LinearMap.id - Fintype.linearCombination A x ∘ₗ ψ.liftBaseChange A
  have hT (m : M) : T (1 ⊗ₜ m) = 1 ⊗ₜ m - ∑ j, ψ m j • x j := by
    simp [T, Fintype.linearCombination_apply]
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.2 ?_)
  · have hTv : T v = v := by
      simp [T, LinearMap.mem_ker.1 hv]
    rw [← hTv]
    have hrange : LinearMap.range T ≤ Submodule.span A (Set.range (chartGraphVector b Φ)) := by
      rw [LinearMap.range_eq_map, ← (Algebra.TensorProduct.basis A b).span_eq,
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rcases i with l | j
      · refine Submodule.subset_span ⟨l, ?_⟩
        simp [hT, hψl, chartGraphVector, x]
      · simp [hT, hψr, x, Pi.single_apply]
    exact hrange (LinearMap.mem_range_self T v)
  · rintro _ ⟨l, rfl⟩
    ext j
    simp [chartGraphVector, hψl, hψr, map_sub, map_sum, LinearMap.liftBaseChange_tmul,
      Pi.single_apply]

variable {B : Type w} [CommRing B] [Algebra R B]

/-- The chart coordinates are natural: base change along $`f : A \to B` applies {lean}`f` to the
matrix. -/
theorem map_chartBasisEquiv_symm (f : A →ₐ[R] B) (Φ : Matrix ι (Fin k) A) :
    map f ((chartBasisEquiv b A).symm Φ).val = ((chartBasisEquiv b B).symm (Φ.map f)).val := by
  rw [chartBasisEquiv_symm_apply_eq, chartBasisEquiv_symm_apply_eq]
  refine (map_chartBaseChangeEquiv_symm f _ _).trans
    (congrArg (fun ψ ↦ ((chartBaseChangeEquiv R B _).symm ψ).val) ?_)
  refine Subtype.ext (b.ext fun i ↦ ?_)
  rcases i with l | j
  · ext j
    simp
  · ext j'
    simp [Pi.single_apply, apply_ite f]

end Basis

section ChartAlgebra

variable (R)

/-- The relations $`\psi(x(i)) = e_i` defining the chart at {lean}`x`, as an ideal of the symmetric
algebra on $`M^k`: an {lean}`R`-algebra map $`g` out of the symmetric algebra is an {lean}`R`-linear
map $`M^k \to A`, that is, a family of {lean}`k` linear maps $`\psi_j : M \to A`, and the relations
say $`\psi_j(x(i)) = \delta_{ij}`. -/
def chartIdeal (x : Fin k → M) : Ideal (SymmetricAlgebra R (Fin k → M)) :=
  Ideal.span <| Set.range fun ij : Fin k × Fin k ↦
    SymmetricAlgebra.ι R (Fin k → M) (Pi.single ij.2 (x ij.1)) -
      algebraMap R _ ((Pi.single ij.1 1 : Fin k → R) ij.2)

/-- The coordinate ring of the chart at {lean}`x : Fin k → M`: the symmetric algebra on $`M^k`
modulo the relations $`\psi(x(i)) = e_i` ({name}`Module.Grassmannian.chartIdeal`). Its
{lean}`R`-algebra maps to $`A` are the points of the chart over $`A`
({forward}`Module.Grassmannian.chartHomEquiv`).
-/
abbrev ChartAlgebra (x : Fin k → M) : Type (max u v) :=
  SymmetricAlgebra R (Fin k → M) ⧸ chartIdeal R x

/-- For a finitely presented module {lean}`M`, the coordinate ring of each chart is a finitely
presented {lean}`R`-algebra: the symmetric algebra on $`M^k` is finitely presented, and
{lean}`chartIdeal R x` is generated by $`k^2` relations. -/
instance [Module.FinitePresentation R M] (x : Fin k → M) :
    Algebra.FinitePresentation R (ChartAlgebra R x) :=
  .quotient (Submodule.fg_span (Set.finite_range _))

namespace ChartAlgebra

variable (x : Fin k → M)

/-- The universal point of the chart at {lean}`x`: the linear map
$`M \to \operatorname{ChartAlgebra}(R, x)^k` whose $`j`-th component sends $`m` to the class of the
generator {name}`Pi.single` applied to $`j` and $`m` of the symmetric algebra.
-/
noncomputable def universalLinearMap : M →ₗ[R] Fin k → ChartAlgebra R x :=
  LinearMap.pi fun j ↦ (Ideal.Quotient.mkₐ R (chartIdeal R x)).toLinearMap ∘ₗ
    SymmetricAlgebra.ι R (Fin k → M) ∘ₗ LinearMap.single R (fun _ ↦ M) j

@[simp]
theorem universalLinearMap_apply_self (i : Fin k) :
    universalLinearMap R x (x i) = Pi.single i 1 := by
  ext j
  have h : SymmetricAlgebra.ι R (Fin k → M) (Pi.single j (x i)) -
      algebraMap R _ ((Pi.single i 1 : Fin k → R) j) ∈ chartIdeal R x :=
    Ideal.subset_span ⟨(i, j), rfl⟩
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
  simpa [universalLinearMap, Pi.single_apply, apply_ite (algebraMap R _)] using h

/-- {lean}`R`-algebra maps out of {lean}`ChartAlgebra R x` are determined by their values on the
universal point. The target need not be commutative. -/
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {g g' : ChartAlgebra R x →ₐ[R] A}
    (h : ∀ m j, g (universalLinearMap R x m j) = g' (universalLinearMap R x m j)) : g = g' := by
  -- `SymmetricAlgebra.algHom_ext` needs a commutative target, so induct on the generators.
  refine Ideal.Quotient.algHom_ext R (AlgHom.ext fun a ↦ ?_)
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    rw [← Finset.univ_sum_single v]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa [universalLinearMap] using h (v j) j
  | mul a b ha hb => simp_all
  | add a b ha hb => simp_all

variable {A : Type w} [CommRing A] [Algebra R A]

/-- {lean}`R`-algebra maps {lean}`ChartAlgebra R x → A` are the linear maps $`\psi : M \to A^k` with
$`\psi(x(i)) = e_i`, by composing with the universal point. -/
noncomputable def homEquiv :
    (ChartAlgebra R x →ₐ[R] A) ≃ {ψ : M →ₗ[R] Fin k → A // ∀ i, ψ (x i) = Pi.single i 1} where
  toFun g := ⟨g.toLinearMap.compLeft (Fin k) ∘ₗ universalLinearMap R x, fun i ↦ by
    ext j
    simp [universalLinearMap_apply_self, Pi.single_apply, apply_ite g]⟩
  invFun ψ := Ideal.Quotient.liftₐ (chartIdeal R x)
    (SymmetricAlgebra.lift (LinearMap.lsum R (fun _ ↦ M) R fun j ↦ LinearMap.proj j ∘ₗ ψ.val))
    (by
      -- the generators of `chartIdeal R x` are sent to `ψ (x i) j - δᵢⱼ = 0`
      have : chartIdeal R x ≤ RingHom.ker (SymmetricAlgebra.lift
          (LinearMap.lsum R (fun _ ↦ M) R fun j ↦ LinearMap.proj j ∘ₗ ψ.val) :
            SymmetricAlgebra R (Fin k → M) →+* A) := by
        rw [chartIdeal, Ideal.span_le, Set.range_subset_iff]
        intro ij
        simp [-LinearMap.lsum_apply, LinearMap.lsum_piSingle, ψ.property, Pi.single_apply]
      exact fun a ha ↦ RingHom.mem_ker.1 (this ha))
  left_inv g := by
    refine Ideal.Quotient.algHom_ext R
      (SymmetricAlgebra.algHom_ext (LinearMap.pi_ext' fun j ↦ LinearMap.ext fun m ↦ ?_))
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [Ideal.Quotient.liftₐ_comp]
    simp [-LinearMap.lsum_apply, LinearMap.lsum_piSingle, universalLinearMap]
  right_inv ψ := by
    ext m j
    simp only [universalLinearMap, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.compLeft_apply, LinearMap.pi_apply, AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply _ (Ideal.Quotient.mkₐ R _), Ideal.Quotient.liftₐ_comp]
    simp [-LinearMap.lsum_apply, LinearMap.lsum_piSingle]

@[simp]
theorem homEquiv_apply_apply (g : ChartAlgebra R x →ₐ[R] A) (m : M) (j : Fin k) :
    (homEquiv R x g).val m j = g (universalLinearMap R x m j) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply_universalLinearMap
    (ψ : {ψ : M →ₗ[R] Fin k → A // ∀ i, ψ (x i) = Pi.single i 1}) (m : M) (j : Fin k) :
    (homEquiv R x).symm ψ (universalLinearMap R x m j) = ψ.val m j := by
  rw [← homEquiv_apply_apply, Equiv.apply_symm_apply]

/-- An {lean}`R`-algebra map into {lean}`ChartAlgebra R x` whose range contains every coordinate of
the universal point is surjective. -/
theorem surjective_of_forall_mem_range {B : Type*} [Semiring B] [Algebra R B]
    {f : B →ₐ[R] ChartAlgebra R x} (h : ∀ m j, universalLinearMap R x m j ∈ f.range) :
    Function.Surjective f := by
  -- The universal point factors through the range `S`, and the induced map `C_x → S` is a
  -- section of the inclusion of `S`, by `hom_ext`.
  set S := f.range
  let ψ : {ψ : M →ₗ[R] Fin k → S // ∀ i, ψ (x i) = Pi.single i 1} :=
    ⟨{ toFun m j := ⟨universalLinearMap R x m j, h m j⟩
       map_add' m m' := funext fun j ↦ Subtype.ext (by simp)
       map_smul' r m := funext fun j ↦ Subtype.ext (by simp) },
      fun i ↦ funext fun j ↦ Subtype.ext (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, universalLinearMap_apply_self, Pi.single_apply]
        split_ifs <;> rfl)⟩
  have hsec : S.val.comp ((homEquiv R x).symm ψ) = AlgHom.id R _ :=
    hom_ext R x fun m j ↦ by simp [ψ]
  intro c
  have hc : S.val ((homEquiv R x).symm ψ c) = c := DFunLike.congr_fun hsec c
  exact (hc ▸ ((homEquiv R x).symm ψ c).property : c ∈ S)

end ChartAlgebra

/-- The {lean}`R`-algebra maps {lean}`ChartAlgebra R x → A` are the points of the chart at {lean}`x`
over {lean}`A`: the point attached to $`g` is the kernel of $`A \otimes_{R} M \to A^k`,
$`a \otimes m \mapsto a \cdot g(\psi(m))`, where $`\psi` is the universal point
{lean}`ChartAlgebra.universalLinearMap R x`. -/
noncomputable def chartHomEquiv (x : Fin k → M) (A : Type w) [CommRing A] [Algebra R A] :
    (ChartAlgebra R x →ₐ[R] A) ≃ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) :=
  (ChartAlgebra.homEquiv R x).trans (chartBaseChangeEquiv R A x).symm

variable {R}

@[simp]
theorem toSubmodule_chartHomEquiv_apply (x : Fin k → M) {A : Type w} [CommRing A] [Algebra R A]
    (g : ChartAlgebra R x →ₐ[R] A) :
    (chartHomEquiv R x A g).val.toSubmodule =
      LinearMap.ker ((g.toLinearMap.compLeft (Fin k) ∘ₗ
        ChartAlgebra.universalLinearMap R x).liftBaseChange A) :=
  toSubmodule_ofSurjective _ _ _

@[simp]
theorem chartHomEquiv_symm_apply_universalLinearMap (x : Fin k → M) {A : Type w} [CommRing A]
    [Algebra R A] (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) (m : M) (j : Fin k) :
    (chartHomEquiv R x A).symm N (ChartAlgebra.universalLinearMap R x m j) =
      (chartEquiv A _ N).val (1 ⊗ₜ m) j := by
  simp [chartHomEquiv]

/-- The linear map $`A \otimes_{R} M \to A^k` attached to the point of the chart at {lean}`x`
classified by {lean}`g : ChartAlgebra R x →ₐ[R] A` sends {lean}`(1 : A) ⊗ₜ[R] m` to the image under
{lean}`g` of the universal point at {lean}`m`. -/
@[simp]
theorem chartEquiv_chartHomEquiv_apply_tmul (x : Fin k → M) {A : Type w} [CommRing A]
    [Algebra R A] (g : ChartAlgebra R x →ₐ[R] A) (m : M) (j : Fin k) :
    (chartEquiv A _ (chartHomEquiv R x A g)).val (1 ⊗ₜ m) j =
      g (ChartAlgebra.universalLinearMap R x m j) := by
  rw [← chartHomEquiv_symm_apply_universalLinearMap, Equiv.symm_apply_apply]

/-- {name}`chartHomEquiv` is natural: composing with $`f : A \to B` corresponds to base change of
points along {lean}`f`. -/
theorem chartHomEquiv_comp (x : Fin k → M) {A B : Type w} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (g : ChartAlgebra R x →ₐ[R] A) :
    (chartHomEquiv R x B (f.comp g)).val = map f (chartHomEquiv R x A g).val := by
  simp only [chartHomEquiv, Equiv.trans_apply, map_chartBaseChangeEquiv_symm]
  -- both points come from the linear map `m ↦ f ∘ g ∘ (universal point at m)`
  exact congrArg (fun ψ ↦ ((chartBaseChangeEquiv R B x).symm ψ).val) <|
    Subtype.ext <| LinearMap.ext fun m ↦ funext fun j ↦ by simp

/-- The chart subfunctor at {lean}`x` is corepresented by {lean}`ChartAlgebra R x`. -/
noncomputable def chartCorepresentableBy (x : Fin k → M) :
    (chartFunctor.{u, v, max u v} R x).toFunctor.CorepresentableBy
      (CommAlgCat.of R (ChartAlgebra R x)) where
  homEquiv {A} := ConcreteCategory.homEquiv.trans (chartHomEquiv R x A.carrier)
  -- `(chartFunctor R x).toFunctor.map f` acts on underlying points as `map f.hom`
  homEquiv_comp f g := Subtype.ext <| by exact chartHomEquiv_comp x f.hom g.hom

end ChartAlgebra

end Module.Grassmannian
