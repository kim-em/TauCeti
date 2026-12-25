/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The additive Haar measure of the standard basis

The additive Haar measure attached to a basis gives measure one to the parallelepiped the basis
spans. For the standard basis of $`\iota \to \mathbb{R}` that parallelepiped is the unit cube, so
the measure is product Lebesgue measure. A general change of basis rescales its normalized Haar
measure by the inverse absolute determinant, while the linear equivalence sending one basis to
another carries the normalized Haar measure of the first to that of the second.

## Main results

* {forward}`Module.Basis.addHaar_basisFun` — the additive Haar measure of the standard
  basis {name}`Pi.basisFun` of $`\iota \to \mathbb{R}` is
  {name (full := MeasureTheory.MeasureSpace.volume)}`volume`.
* {forward}`Module.Basis.addHaar_singleton`, {forward}`Module.Basis.addHaar_finTwoProd` — the
  additive Haar measures of the standard bases of $`\mathbb{R}` and $`\mathbb{R} \times \mathbb{R}`
  are {name (full := MeasureTheory.MeasureSpace.volume)}`volume`.
* {forward}`Complex.addHaar_basisOneI` — the additive Haar measure of the basis $`(1, i)` of
  $`\mathbb{C}` is {name (full := MeasureTheory.MeasureSpace.volume)}`volume`.
* {forward}`Module.Basis.addHaar_pi` — the additive Haar measure of a product basis {name}`Pi.basis`
  of the bases $`b` is the product of the additive Haar measures of the factors.
* {forward}`Module.Basis.addHaar_eq_dirac` — the additive Haar measure of a basis indexed by an
  empty type is the Dirac mass at $`0`.
* {forward}`Module.Basis.setIntegral_addHaar_of_subsingleton` — on a subsingleton normed space, the
  set integral against {name}`Module.Basis.addHaar` of $`b` over any nonempty set is evaluation at
  any point.
* {forward}`Module.Basis.addHaar_withDensity_eq_of_eq_abs_det_mul` — Haar measures weighted by
  densities that scale by the absolute determinant of a change of basis agree.
* {forward}`Module.Basis.setLIntegral_prod_of_addHaar_withDensity_eq` — a weighted Haar integral
  over a product set whose density factors in a product basis is the product of the factor
  integrals.
* {forward}`Module.Basis.measurePreserving_equiv` — the linear equivalence matching two bases
  carries the additive Haar measure of one to that of the other.
* {forward}`Module.Basis.setIntegral_addHaar_congr_measurableSpace` — set integrals against
  {name}`Module.Basis.addHaar` of $`b` do not depend on the choice of Borel measurable-space
  instance.
* {forward}`ContinuousLinearEquiv.exists_map_restrict_preimage_eq_smul_addHaar` — a continuous
  linear equivalence onto a finite-dimensional space maps an additive Haar measure, restricted to
  preimages, to a fixed positive multiple of the restricted Haar measure of {name}`Module.finBasis`.
* {forward}`TauCeti.EuclideanSpace.finBasisAddHaarFactor`,
  {forward}`TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume` — the Haar measure of
  {forward_lean}`Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))` is the positive constant multiple
  {forward_lean (ns := TauCeti.EuclideanSpace)}`finBasisAddHaarFactor m` of Lebesgue
  {name (full := MeasureTheory.MeasureSpace.volume)}`volume`.

## Attribution

{forward}`Module.Basis.measurePreserving_equiv` is adapted from the measure-preservation lemma for
the chart coordinate change in
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Module.Basis

/-- The additive Haar measure attached to the standard basis of $`\iota \to \mathbb{R}` is product
Lebesgue measure, because the basis parallelepiped is the unit cube. -/
theorem addHaar_basisFun (ι : Type*) [Fintype ι] :
    (Pi.basisFun ℝ ι).addHaar = (volume : Measure (ι → ℝ)) := by
  rw [addHaar_def, parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]

/-- The additive Haar measure attached to the standard basis of $`\mathbb{R}`, indexed by any type
with exactly one element, is Lebesgue measure.

The {lean}`Fintype ι` instance is a separate argument, rather than the one derived from
{lean}`Unique ι`, so that the lemma rewrites {name}`addHaar` whatever finiteness instance it carries
(e.g. {lean}`Fin.fintype 1`). -/
@[simp]
theorem addHaar_singleton {ι : Type*} [Fintype ι] [Unique ι] :
    (Basis.singleton ι ℝ).addHaar = volume := by
  -- `addHaar` depends on the `Fintype` instance only up to `Subsingleton (Fintype ι)`.
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  rw [← OrthonormalBasis.toBasis_singleton]
  exact OrthonormalBasis.addHaar_eq_volume _

/-- The additive Haar measure attached to the standard basis $`((1, 0), (0, 1))` of
$`\mathbb{R} \times \mathbb{R}` is Lebesgue measure. -/
theorem addHaar_finTwoProd : (Basis.finTwoProd ℝ).addHaar = volume := by
  have h : ((Basis.singleton (Fin 1) ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv = Basis.finTwoProd ℝ :=
    Basis.eq_of_apply_eq (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [← h, addHaar_reindex, prod_addHaar, addHaar_singleton, Measure.volume_eq_prod]

/-- The additive Haar measure attached to the product basis {lean}`Pi.basis b` of {lean}`∀ i, Es i`
is the product of the additive Haar measures of the bases $`b_i`, because the parallelepiped of
{lean}`Pi.basis b` is the product of the parallelepipeds of the $`b_i`. -/
theorem addHaar_pi {η : Type*} [Fintype η] {ιs : η → Type*} [∀ i, Fintype (ιs i)]
    {Es : η → Type*} [∀ i, NormedAddCommGroup (Es i)] [∀ i, NormedSpace ℝ (Es i)]
    [∀ i, MeasurableSpace (Es i)] [∀ i, BorelSpace (Es i)]
    (b : ∀ i, Basis (ιs i) ℝ (Es i)) :
    -- The finite bases give second countability for the product Borel instance.
    have (i : η) : FiniteDimensional ℝ (Es i) := (b i).finiteDimensional_of_finite
    (Pi.basis b).addHaar = Measure.pi fun i ↦ (b i).addHaar := by
  extract_lets
  rw [addHaar_eq_iff, coe_parallelepiped, parallelepiped_basis_eq]
  have h : {x : ∀ i, Es i | ∀ σ, (Pi.basis b).repr x σ ∈ Set.Icc 0 1} =
      Set.univ.pi fun i ↦ parallelepiped (b i) := by
    ext x
    simp [parallelepiped_basis_eq, Sigma.forall, Pi.basis_repr]
  rw [h, Measure.pi_pi]
  simp [addHaar_self]

/-- The normalized Haar measure of a basis indexed by an empty type is the Dirac mass at the
origin of the (zero) space. -/
@[simp]
theorem addHaar_eq_dirac {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] [IsEmpty ι]
    (b : Basis ι ℝ V) : b.addHaar = Measure.dirac 0 := by
  have : Subsingleton V := b.equivFun.injective.subsingleton
  have hp : _root_.parallelepiped ℝ b = Set.univ := Set.Nonempty.eq_univ
    ⟨0, (mem_parallelepiped_iff _ _).2 ⟨0, by simp, Subsingleton.elim _ _⟩⟩
  ext s -
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [hs.eq_univ, Measure.dirac_apply_of_mem (Set.mem_univ 0), ← hp, addHaar_self]

/-- On a subsingleton normed space, the set integral of a function against the normalized Haar
measure of any basis over a nonempty set equals its value at any point {lean}`x`. -/
theorem setIntegral_addHaar_of_subsingleton {V ι F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [Subsingleton V]
    [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : Basis ι ℝ V) (f : V → F) {s : Set V} (hs : s.Nonempty) (x : V) :
    (∫ y in s, f y ∂b.addHaar) = f x := by
  have : IsEmpty ι := (linearIndependent_subsingleton_iff (R := ℝ) (⇑b)).mp b.linearIndependent
  rw [hs.eq_univ, Measure.restrict_univ, addHaar_eq_dirac, integral_dirac, Subsingleton.elim 0 x]

section ChangeBasis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

/-- A change of basis rescales its normalized Haar measure by the inverse absolute determinant. -/
theorem addHaar_eq_smul_of_basis (b b' : Basis ι ℝ E) :
    b'.addHaar = ENNReal.ofReal |(b.det b')⁻¹| • b.addHaar := by
  have := b.finiteDimensional_of_finite
  let e : E ≃ₗ[ℝ] E := b.equiv b' (Equiv.refl ι)
  have hmap : b.map e = b' := by
    ext i
    simp [e]
  have hdet : e.toLinearMap.det = b.det b' := by
    simpa only [e] using det_basis b' b
  calc
    b'.addHaar = Measure.map e.toContinuousLinearEquiv b.addHaar := by
      rw [b.map_addHaar, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, hmap]
    _ = _ := by
      simpa only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_toLinearMap, hdet] using
        Measure.map_linearMap_addHaar_eq_smul_addHaar b.addHaar e.isUnit_det'.ne_zero

/-- *Densities that scale like a change of basis give the same weighted Haar measure.* If the
density {lean}`f` used with the Haar measure of {lean}`b'` is the density {lean}`g` used with the
Haar measure of {lean}`b`, multiplied by the absolute determinant of the change of basis, then the
two weighted measures agree: the change of basis rescales the Haar measure by the inverse factor. -/
theorem addHaar_withDensity_eq_of_eq_abs_det_mul (b b' : Basis ι ℝ E) {f g : E → ℝ≥0∞}
    (hfg : ∀ x, f x = ENNReal.ofReal |b.det b'| * g x) :
    b'.addHaar.withDensity f = b.addHaar.withDensity g := by
  have hd : ENNReal.ofReal |(b.det b')⁻¹| * ENNReal.ofReal |b.det b'| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ (b.isUnit_det b').ne_zero,
      abs_one, ENNReal.ofReal_one]
  have hf : f = ENNReal.ofReal |b.det b'| • g := funext hfg
  rw [addHaar_eq_smul_of_basis b b', withDensity_smul_measure, hf,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul, hd, one_smul]

end ChangeBasis

section Prod

variable {E F ι ι' κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Fintype ι] [Fintype ι'] [Fintype κ]

/-- *Weighted Haar integrals over product sets.* Suppose the Haar measure of a basis {lean}`b₀` of
$`E \times F` weighted by {lean}`D₀` is the Haar measure of the product basis of {lean}`b₁` and
{lean}`b₂`, reindexed along {lean}`e`, weighted by {lean}`D`. If {lean}`D` factors on
{lean}`A₁ ×ˢ A₂` as {lean}`fun z : E × F => f z.1 * g z.2`, then the integral of {lean}`D₀` over
{lean}`A₁ ×ˢ A₂` is the product of the integrals of {lean}`f` and {lean}`g`, since the Haar measure
of a product basis is the product of the Haar measures. The Borel structure on $`E \times F` is
arbitrary, so this applies to the chart measurable structure of a manifold model space. -/
theorem setLIntegral_prod_of_addHaar_withDensity_eq [mEF : MeasurableSpace (E × F)]
    [BorelSpace (E × F)] (e : ι ⊕ ι' ≃ κ) (b₀ : Basis κ ℝ (E × F)) (b₁ : Basis ι ℝ E)
    (b₂ : Basis ι' ℝ F) {A₁ : Set E} {A₂ : Set F} (hA₁ : MeasurableSet A₁)
    (hA₂ : MeasurableSet A₂) {D₀ D : E × F → ℝ≥0∞} {f : E → ℝ≥0∞} {g : F → ℝ≥0∞}
    (hD : b₀.addHaar.withDensity D₀ = ((b₁.prod b₂).reindex e).addHaar.withDensity D)
    (hf : AEMeasurable f (b₁.addHaar.restrict A₁)) (hg : AEMeasurable g (b₂.addHaar.restrict A₂))
    (hfg : ∀ z ∈ A₁ ×ˢ A₂, D z = f z.1 * g z.2) :
    ∫⁻ z in A₁ ×ˢ A₂, D₀ z ∂b₀.addHaar =
      (∫⁻ x in A₁, f x ∂b₁.addHaar) * ∫⁻ y in A₂, g y ∂b₂.addHaar := by
  have : FiniteDimensional ℝ F := b₂.finiteDimensional_of_finite
  obtain rfl : mEF = Prod.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans (Prod.borelSpace (α := E) (β := F)).measurable_eq.symm
  rw [← withDensity_apply _ (hA₁.prod hA₂), hD, withDensity_apply _ (hA₁.prod hA₂),
    setLIntegral_congr_fun (hA₁.prod hA₂) hfg, addHaar_reindex, prod_addHaar,
    ← Measure.prod_restrict, lintegral_prod_mul hf hg]

end Prod


section Equiv

variable {E F ι ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Fintype ι] [Fintype ι']

/-- The linear equivalence {lean}`b.equiv b' e` sending each vector of a basis {lean}`b` to the
corresponding vector of a basis {lean}`b'` carries the normalized Haar measure of {lean}`b` to that
of {lean}`b'`. -/
theorem measurePreserving_equiv (b : Basis ι ℝ E) (b' : Basis ι' ℝ F) (e : ι ≃ ι') :
    MeasurePreserving (b.equiv b' e) b.addHaar b'.addHaar := by
  have := b.finiteDimensional_of_finite
  have := b'.finiteDimensional_of_finite
  have hmap : b.map (b.equiv b' e) = b'.reindex e.symm := by
    ext i
    simp
  refine ⟨(b.equiv b' e).toContinuousLinearEquiv.continuous.measurable, ?_⟩
  rw [← LinearEquiv.coe_toContinuousLinearEquiv', b.map_addHaar,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, hmap, addHaar_reindex]

end Equiv

/-- Set integrals against {lean}`b.addHaar` are independent of the choice of Borel measurable-space
instance on the ambient vector space. -/
theorem setIntegral_addHaar_congr_measurableSpace
    {V ι F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (b : Basis ι ℝ V) (s : Set V) (f : V → F)
    (ms₁ ms₂ : MeasurableSpace V) (hb₁ : @BorelSpace V _ ms₁) (hb₂ : @BorelSpace V _ ms₂) :
    ∫ v in s, f v ∂(@Basis.addHaar _ _ _ _ _ ms₁ hb₁ b) =
      ∫ v in s, f v ∂(@Basis.addHaar _ _ _ _ _ ms₂ hb₂ b) := by
  obtain rfl : ms₁ = ms₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
  rfl

end Module.Basis

/-- A continuous linear equivalence {lean}`L` onto a finite-dimensional space {lean}`E` maps an
additive Haar measure {lean}`μ`, restricted to the preimage of a set $`s`, to a fixed positive
multiple of the Haar measure of {lean}`Module.finBasis ℝ E` restricted to $`s`. -/
theorem ContinuousLinearEquiv.exists_map_restrict_preimage_eq_smul_addHaar
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (L : F ≃L[ℝ] E) (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ c : NNReal, c ≠ 0 ∧ ∀ s : Set E,
      (μ.restrict (L ⁻¹' s)).map L = c • (Module.finBasis ℝ E).addHaar.restrict s := by
  refine ⟨Measure.addHaarScalarFactor (μ.map L) (Module.finBasis ℝ E).addHaar,
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', fun s ↦ ?_⟩
  rw [← Measure.restrict_smul, ← Measure.isAddLeftInvariant_eq_smul]
  exact (L.toHomeomorph.toMeasurableEquiv.restrict_map μ s).symm

/-- The additive Haar measure attached to the basis $`(1, i)` of $`\mathbb{C}` is Lebesgue measure.
-/
theorem Complex.addHaar_basisOneI : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
  rw [← Complex.toBasis_orthonormalBasisOneI]
  exact Complex.orthonormalBasisOneI.addHaar_eq_volume

namespace TauCeti.EuclideanSpace

/-- The constant rescaling factor $`|\det(\operatorname{reindex}(\operatorname{finBasis}))|^{-1}`
relating {lean}`(Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))).addHaar` to Lebesgue measure
{name}`volume` on {lean}`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def finBasisAddHaarFactor (m : ℕ) : ℝ :=
  |((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det
    ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)))))|⁻¹

/-- The defining formula for {name}`TauCeti.EuclideanSpace.finBasisAddHaarFactor`. -/
theorem finBasisAddHaarFactor_def (m : ℕ) :
    finBasisAddHaarFactor m =
      |((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det
        ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)))))|⁻¹ :=
  (rfl)

/-- {lean}`TauCeti.EuclideanSpace.finBasisAddHaarFactor m` is strictly positive. -/
theorem finBasisAddHaarFactor_pos (m : ℕ) : 0 < finBasisAddHaarFactor m :=
  inv_pos.2 <| abs_pos.2 ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.isUnit_det _).ne_zero

/-- {lean}`TauCeti.EuclideanSpace.finBasisAddHaarFactor m` is nonzero. -/
theorem finBasisAddHaarFactor_ne_zero (m : ℕ) : finBasisAddHaarFactor m ≠ 0 :=
  (finBasisAddHaarFactor_pos m).ne'

/-- The Haar measure on {lean}`EuclideanSpace ℝ (Fin m)` normalized by {name}`Module.finBasis` is
{lean}`TauCeti.EuclideanSpace.finBasisAddHaarFactor m` times Lebesgue volume. -/
theorem finBasis_addHaar_eq_smul_volume (m : ℕ) :
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))).addHaar =
      ENNReal.ofReal (finBasisAddHaarFactor m) • (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
  let stdB := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let finσ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
  rw [← Module.Basis.addHaar_reindex _ finσ, Module.Basis.addHaar_eq_smul_of_basis stdB,
    finBasisAddHaarFactor_def]
  simp only [stdB, finσ, OrthonormalBasis.addHaar_eq_volume, abs_inv]

end TauCeti.EuclideanSpace

end
