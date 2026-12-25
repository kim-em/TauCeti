/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of variables on pairs of infinite and finite adelic vectors

The adelic vectors $`\mathbb{A}^{\iota}` are often written as pairs
$`K_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` of an infinite and a finite vector
({name}`TauCeti.adelicVectorEquiv`), and an invertible adelic matrix as a pair $`(a_{\infty}, a_f)`
acting componentwise. Pushing an additive Haar measure on the pairs forward by $`(a_{\infty}, a_f)`
divides it by the idele norm of the idele $`(\det a_{\infty}, \det a_f)`, as for adelic vectors
({name}`MeasureTheory.Measure.map_mulVec_addHaar_adeleRing`).

## Main results

* {forward}`Matrix.GeneralLinearGroup.det_prodEquivGL_symm_adeleRing`: the determinant of the adelic
  matrix $`(a_{\infty}, a_f)` is the idele $`(\det a_{\infty}, \det a_f)`, over any Dedekind domain.
* {forward}`TauCeti.adelicVectorEquiv_symm_mulVec`: a matrix $`M` over the adeles acts on the pairs
  by its components $`(M_{\infty}, M_f)`, over any Dedekind domain.
* {forward}`MeasureTheory.Measure.map_adelicMulVec_addHaar`:
  $`\nu \circ (a_{\infty}, a_f)^{-1} = |\det a|^{-1} \nu`.
* {forward}`MeasureTheory.Measure.integral_comp_adelicMulVec`:
  $`\int f(a_{\infty} x_{\infty}, a_f x_f) \, d\nu(x) = |\det a|^{-1} \int f \, d\nu` for every
  $`f`.

## References

The measure statement is the pair form of the source's lemma New.volume\_map\_mulVec\_adele in
[src/Lib/Adelic/Adeles/IdeleModulus.lean][IdeleModulus], and the integral form follows
the source's lemma integral\_comp\_conjTranspose\_mulVec in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance], of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[IdeleModulus]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Adeles/IdeleModulus.lean
[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open MeasureTheory NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing NNReal

namespace Matrix.GeneralLinearGroup

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype ι] [DecidableEq ι]

/-- The determinant of the adelic matrix with infinite component $`a_{\infty}` and finite component
$`a_f` is the idele $`(\det a_{\infty}, \det a_f)`, over any Dedekind domain {lean}`R` with fraction
field {lean}`K`. -/
@[simp]
theorem det_prodEquivGL_symm_adeleRing
    (a : GL ι (InfiniteAdeleRing K) × GL ι (FiniteAdeleRing R K)) :
    det ((TauCeti.prodEquivGL ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm a :
        GL ι (AdeleRing R K)) =
      IdeleGroup.ofInfiniteIdele R K (det a.1) * IdeleGroup.ofFiniteIdele R K (det a.2) := by
  -- The underlying matrix is the entrywise pairing of the components `a.1` and `a.2`.
  have h : ((TauCeti.prodEquivGL ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm a :
      Matrix ι ι (InfiniteAdeleRing K × FiniteAdeleRing R K)) =
        (prodRingEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm
          ((a.1 : Matrix ι ι (InfiniteAdeleRing K)), (a.2 : Matrix ι ι (FiniteAdeleRing R K))) := by
    ext i j <;> simp [TauCeti.coe_prodEquivGL_symm_apply]
  refine Units.ext ?_
  rw [val_det_apply, Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele]
  rw [h, det_prodRingEquiv_symm]
  simp [val_det_apply]

end Matrix.GeneralLinearGroup

namespace TauCeti

variable {R K m n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype m]

/-- Identifying adelic vectors with pairs of infinite and finite vectors, a matrix {lean}`M` over
the adeles acts by its infinite and finite components: $`(M v)_{\infty} = M_{\infty} v_{\infty}` and
$`(M v)_f = M_f v_f`. -/
theorem adelicVectorEquiv_symm_mulVec
    (M : Matrix n m (InfiniteAdeleRing K × FiniteAdeleRing R K)) (v : m → AdeleRing R K) :
    (adelicVectorEquiv R K n).symm (M *ᵥ v) =
      Prod.map (M.map Prod.fst *ᵥ ·) (M.map Prod.snd *ᵥ ·) ((adelicVectorEquiv R K m).symm v) := by
  have h₁ : ((adelicVectorEquiv R K m).symm v).1 = Prod.fst ∘ v :=
    funext (adelicVectorEquiv_symm_apply_fst v)
  have h₂ : ((adelicVectorEquiv R K m).symm v).2 = Prod.snd ∘ v :=
    funext (adelicVectorEquiv_symm_apply_snd v)
  -- Each component is `RingHom.map_mulVec` for the projection of `AdeleRing R K` onto it.
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa [h₁] using
      RingHom.map_mulVec (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K)) M v i
  · simpa [h₂] using
      RingHom.map_mulVec (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K)) M v i

end TauCeti

namespace MeasureTheory.Measure

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- Pushing an additive Haar measure on $`K_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` forward by
the componentwise action of
$`(a_{\infty}, a_f) \in \operatorname{GL}_{\iota}(K_{\infty}) \times \operatorname{GL}_{\iota}(\mathbb{A}_f)`
divides it by the idele norm of $`(\det a_{\infty}, \det a_f)`. -/
theorem map_adelicMulVec_addHaar (ν : Measure ((ι → K∞) × (ι → 𝔸ᶠ[K])))
    [ν.IsAddHaarMeasure] (a : GL ι K∞ × GL ι 𝔸ᶠ[K]) :
    ν.map (Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K]))) =
      (TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 K) K
          (GeneralLinearGroup.det a.2)) : ℝ≥0)⁻¹ • ν := by
  -- The adelic action of `(a.1, a.2)` is `Prod.map (a.1 *ᵥ ·) (a.2 *ᵥ ·)`.
  have hA : ⇑(Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K]))) =
      Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) :=
    funext fun v ↦ by rw [Prod.adelicMulVec_apply, Prod.map_apply]
  set e := TauCeti.adelicVectorEquiv (𝓞 K) K ι
  set g := (TauCeti.prodEquivGL ι K∞ 𝔸ᶠ[K]).symm a with hg_def
  -- Transport the action of `g` on adelic vectors along `e`.
  have hcomp : Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) =
      e.symm ∘ ((g : Matrix ι ι (K∞ × 𝔸ᶠ[K])) *ᵥ ·) ∘ e := by
    ext1 v
    -- The entrywise projections of `g` are `a.1` and `a.2`.
    have h₁ : (g : Matrix ι ι (K∞ × 𝔸ᶠ[K])).map Prod.fst = a.1 := by
      ext i j
      simp [hg_def, TauCeti.coe_prodEquivGL_symm_apply]
    have h₂ : (g : Matrix ι ι (K∞ × 𝔸ᶠ[K])).map Prod.snd = a.2 := by
      ext i j
      simp [hg_def, TauCeti.coe_prodEquivGL_symm_apply]
    rw [Function.comp_apply, Function.comp_apply, TauCeti.adelicVectorEquiv_symm_mulVec, h₁, h₂,
      e.symm_apply_apply]
  have hg : Measurable ((g : Matrix ι ι (K∞ × 𝔸ᶠ[K])) *ᵥ · : (ι → 𝔸[K]) → ι → 𝔸[K]) :=
    (continuous_const (y := (g : Matrix ι ι (K∞ × 𝔸ᶠ[K])))).matrix_mulVec continuous_id
      |>.measurable
  have hν : ν = (ν.map e).map e.symm := by
    rw [map_map (map_continuous e.symm).measurable (map_continuous e).measurable]
    simp
  rw [hA, hcomp, ← Function.comp_assoc,
    ← map_map ((map_continuous e.symm).measurable.comp hg) (map_continuous e).measurable,
    ← map_map (map_continuous e.symm).measurable hg,
    map_mulVec_addHaar_adeleRing (ν.map e) g, Measure.map_smul, ← hν, hg_def,
    GeneralLinearGroup.det_prodEquivGL_symm_adeleRing]
  exact (map_continuous e.symm).aemeasurable

/-- *Change of variables* on $`K_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`: for an additive Haar
measure {lean}`ν`, any {lean}`f` and
$`(a_{\infty}, a_f) \in \operatorname{GL}_{\iota}(K_{\infty}) \times \operatorname{GL}_{\iota}(\mathbb{A}_f)`,
$`\int f(a_{\infty} x_{\infty}, a_f x_f) \, d\nu(x) = |(\det a_{\infty}, \det a_f)|^{-1} \int f \, d\nu`.
-/
theorem integral_comp_adelicMulVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure ((ι → K∞) × (ι → 𝔸ᶠ[K]))) [ν.IsAddHaarMeasure] (a : GL ι K∞ × GL ι 𝔸ᶠ[K])
    (f : (ι → K∞) × (ι → 𝔸ᶠ[K]) → F) :
    ∫ ξ, f (Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K])) ξ) ∂ν =
      ((TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 K) K
          (GeneralLinearGroup.det a.2)) : ℝ≥0) : ℝ)⁻¹ • ∫ ξ, f ξ ∂ν := by
  -- The adelic action of `a` is the homeomorphism `(a.1 • ·) × (a.2 • ·)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → K∞) × (ι → 𝔸ᶠ[K]) ≃ₜ (ι → K∞) × (ι → 𝔸ᶠ[K]),
      ⇑φ = Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K])) := by
    refine ⟨(Homeomorph.smul a.1).prodCongr (Homeomorph.smul a.2), funext fun v ↦ ?_⟩
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.adelicMulVec_apply, Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd,
        Homeomorph.smul_apply, Units.smul_def, Matrix.smul_eq_mulVec]
  have h := φ.measurableEmbedding.integral_map (μ := ν) f
  rw [hφ, map_adelicMulVec_addHaar ν a, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_inv] at h
  exact h.symm

end MeasureTheory.Measure
