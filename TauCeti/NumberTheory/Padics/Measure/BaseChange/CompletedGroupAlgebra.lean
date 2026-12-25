/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.BaseChange.Basic
public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.BaseChange
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite free $`O`-valued measures and completed group algebras

For a compact, locally compact group $`\Gamma` and a finite free Hausdorff topological $`R`-algebra
$`O` over a compact commutative ring $`R` with continuous $`R`-action ({name}`ContinuousSMul`), the
comparison homomorphism {name}`AbstractMeasure.toCompletedGroupAlgebra`, an algebra homomorphism
$`D(\Gamma, O) \to O[[\Gamma]]` over the coefficient ring, intertwines scalar retraction
{name}`AbstractMeasure.mapScalars`, scalar extension {name}`AbstractMeasure.extendScalars`, and
finite free measure base change {name}`AbstractMeasure.baseChangeAlgEquiv` with the maps
{name (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom)}`completedGroupAlgebra.mapAddMonoidHom`,
{name (full := TauCeti.completedGroupAlgebra.mapRingHom)}`completedGroupAlgebra.mapRingHom`, and
{name (full := TauCeti.completedGroupAlgebra.baseChangeEquiv)}`completedGroupAlgebra.baseChangeEquiv`
corresponding to them on the completed group algebra.

When $`\Gamma` is a profinite group and $`R = \mathbb{Z}_p`, combining
{name}`AbstractMeasure.baseChangeAlgEquiv` applied to $`O` with
{name (full := TauCeti.completedGroupAlgebra.baseChangeEquiv)}`completedGroupAlgebra.baseChangeEquiv`
applied to $`\mathbb{Z}_p`, $`O` and $`\Gamma` and the integral-measure isomorphism
{name}`AbstractMeasure.completedGroupAlgebraEquiv`, a $`\mathbb{Z}_p`-algebra isomorphism
$`D(\Gamma, \mathbb{Z}_p) \simeq \mathbb{Z}_p[[\Gamma]]`, proves that the $`O`-algebra homomorphism
{name}`AbstractMeasure.toCompletedGroupAlgebra` from $`D(\Gamma, O)` to $`O[[\Gamma]]` is an
isomorphism of $`O`-algebras ({forward}`AbstractMeasure.completedGroupAlgebraEquivOfFreeOfFinite`,
Rodrigues Jacinto–Williams, Proposition 3.16). When $`O` is moreover a normed commutative ring,
this isomorphism is a homeomorphism from the weak topology on $`D(\Gamma, O)` to the inverse-limit
topology on $`O[[\Gamma]]`, making $`D(\Gamma, O)` with its weak topology
{name (full := AbstractMeasure.WeakTopology)}`WeakTopology` a compact topological ring.

## Main definitions

* {forward}`AbstractMeasure.completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and $`O`: the
  $`O`-algebra isomorphism from $`D(\Gamma, O)` to
  {name (full := TauCeti.completedGroupAlgebra)}`completedGroupAlgebra` $`O` $`\Gamma` for a
  profinite group $`\Gamma` and a finite free Hausdorff topological $`\mathbb{Z}_p`-algebra $`O`
  with continuous $`\mathbb{Z}_p`-action (the instance {name}`ContinuousSMul` for $`\mathbb{Z}_p`
  acting on $`O`).

## Main results

* {forward}`AbstractMeasure.toCompletedGroupAlgebra_mapScalars`,
  {forward}`AbstractMeasure.toCompletedGroupAlgebra_extendScalars`,
  {forward}`AbstractMeasure.toCompletedGroupAlgebra_baseChangeAlgEquiv`: compatibility of
  {name (full := AbstractMeasure.toCompletedGroupAlgebra)}`toCompletedGroupAlgebra` with scalar
  retraction, scalar extension, and finite free base change.
* {forward}`AbstractMeasure.toCompletedGroupAlgebra_surjective_of_free_of_finite`,
  {forward}`AbstractMeasure.completedGroupAlgebraEquivOfFreeOfFinite_symm_of`,
  {forward}`AbstractMeasure.completedGroupAlgebraEquivOfFreeOfFinite_symm_mapRingHom`,
  {forward}`AbstractMeasure.completedGroupAlgebraEquivOfFreeOfFinite_symm_apply`.
* {forward}`AbstractMeasure.isHomeomorph_toCompletedGroupAlgebra_weak_of_free_of_finite`,
  {forward}`AbstractMeasure.isTopologicalRing_weak_of_free_of_finite`,
  {forward}`AbstractMeasure.compactSpace_weak_of_free_of_finite`.

## References

* J. Rodrigues Jacinto and C. Williams,
  [_An introduction to p-adic L-functions_](https://doi.org/10.2140/ent.2025.4.101),
  Essential Number Theory *4* (2025), no. 1, 101–216, §3.3, Proposition 3.16.
-/

public noncomputable section

open ContinuousMap TauCeti
open scoped TensorProduct

namespace AbstractMeasure

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

section CompactGroup

variable {R O : Type*} [ContinuousMul Γ] [LocallyCompactSpace Γ]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra R O] [ContinuousSMul R O] [Module.Free R O] [Module.Finite R O]

omit [Module.Free R O] in
/-- {name}`toCompletedGroupAlgebra` intertwines $`\operatorname{mapScalars}(l)` on measures with
{name}`completedGroupAlgebra.mapAddMonoidHom` along {lean}`l.toAddMonoidHom`. -/
@[simp]
theorem toCompletedGroupAlgebra_mapScalars (l : O →ₗ[R] R) (ν : D(Γ, O)) :
    toCompletedGroupAlgebra (mapScalars l ν) =
      completedGroupAlgebra.mapAddMonoidHom Γ l.toAddMonoidHom (toCompletedGroupAlgebra ν) := by
  ext U a
  rw [completedGroupAlgebra.coeff_proj_mapAddMonoidHom, proj_toCompletedGroupAlgebra,
    proj_toCompletedGroupAlgebra, ContinuousMonoidHom.finiteProjectionAlgHom_coeff,
    ContinuousMonoidHom.finiteProjectionAlgHom_coeff, finiteProjection_mapScalars,
    Finsupp.mapRange_apply, LinearMap.toAddMonoidHom_coe]

/-- {name}`toCompletedGroupAlgebra` intertwines $`\operatorname{extendScalars}(O)` on measures with
{name}`completedGroupAlgebra.mapRingHom` along {lean}`algebraMap R O`. -/
@[simp]
theorem toCompletedGroupAlgebra_extendScalars (μ : D(Γ, R)) :
    toCompletedGroupAlgebra (extendScalars O μ) =
      completedGroupAlgebra.mapRingHom Γ (algebraMap R O) (toCompletedGroupAlgebra μ) := by
  ext U a
  rw [completedGroupAlgebra.coeff_proj_mapRingHom, proj_toCompletedGroupAlgebra,
    proj_toCompletedGroupAlgebra, ContinuousMonoidHom.finiteProjectionAlgHom_coeff,
    ContinuousMonoidHom.finiteProjectionAlgHom_coeff, finiteProjection_extendScalars,
    Finsupp.mapRange_apply]

/-- {name}`toCompletedGroupAlgebra` intertwines $`\operatorname{baseChangeAlgEquiv}(O)` on
$`O \otimes_{R} D(\Gamma, R)` with {lean}`completedGroupAlgebra.baseChangeEquiv R O Γ` on
$`O \otimes_{R} R[[\Gamma]]`. -/
theorem toCompletedGroupAlgebra_baseChangeAlgEquiv (z : O ⊗[R] D(Γ, R)) :
    toCompletedGroupAlgebra (baseChangeAlgEquiv O z) =
      completedGroupAlgebra.baseChangeEquiv R O Γ
        (Algebra.TensorProduct.map (AlgHom.id O O) toCompletedGroupAlgebra z) := by
  refine TensorProduct.inductionOn z ?_ fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  intro a μ
  simp

end CompactGroup

section ProfinitePadicInt

variable [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ]

/-- *Surjectivity of {name}`toCompletedGroupAlgebra` for finite free Hausdorff
$`\mathbb{Z}_p`-algebras.* For a profinite group {lean}`Γ` and a Hausdorff topological commutative
$`\mathbb{Z}_p`-algebra {lean}`O` that is finite and free over $`\mathbb{Z}_p` with continuous
$`\mathbb{Z}_p`-action ({lean}`ContinuousSMul ℤ_[p] O`), every element of $`O[[\Gamma]]` arises from
an {lean}`O`-valued measure on {lean}`Γ`. -/
theorem toCompletedGroupAlgebra_surjective_of_free_of_finite (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    Function.Surjective
      (toCompletedGroupAlgebra : D(Γ, O) →ₐ[O] completedGroupAlgebra O Γ) := by
  intro y
  let e : O ⊗[ℤ_[p]] D(Γ, ℤ_[p]) ≃ₐ[O] O ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : O ≃ₐ[O] O)
      (completedGroupAlgebraEquiv (Γ := Γ) (p := p))
  refine ⟨baseChangeAlgEquiv O (e.symm ((completedGroupAlgebra.baseChangeEquiv ℤ_[p] O Γ).symm y)),
    ?_⟩
  rw [toCompletedGroupAlgebra_baseChangeAlgEquiv, ← toAlgHom_completedGroupAlgebraEquiv (p := p),
    ← AlgEquiv.refl_toAlgHom, ← Algebra.TensorProduct.congr_apply, e.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

/-- *{lean}`O`-valued measures are the completed group algebra (Rodrigues Jacinto–Williams,
Proposition 3.16).* For a profinite group {lean}`Γ` and a Hausdorff topological commutative
$`\mathbb{Z}_p`-algebra {lean}`O` that is finite and free over $`\mathbb{Z}_p` with continuous
$`\mathbb{Z}_p`-action, $`D(\Gamma, O)` is canonically isomorphic as an {lean}`O`-algebra to
$`O[[\Gamma]]`. -/
def completedGroupAlgebraEquivOfFreeOfFinite (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    D(Γ, O) ≃ₐ[O] completedGroupAlgebra O Γ :=
  AlgEquiv.ofBijective toCompletedGroupAlgebra
    ⟨toCompletedGroupAlgebra_injective, toCompletedGroupAlgebra_surjective_of_free_of_finite p O⟩

/-- The forward map of {name}`completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and $`O` is
{name}`toCompletedGroupAlgebra`. -/
@[simp]
theorem coe_completedGroupAlgebraEquivOfFreeOfFinite {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    ⇑(completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O) = toCompletedGroupAlgebra :=
  funext <| AlgEquiv.ofBijective_apply _ _

/-- Forgetting invertibility of {name}`completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and
$`O` gives {name}`toCompletedGroupAlgebra`. -/
@[simp]
theorem toAlgHom_completedGroupAlgebraEquivOfFreeOfFinite {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    (completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O).toAlgHom = toCompletedGroupAlgebra :=
  AlgEquiv.toAlgHom_ofBijective _ _

/-- the inverse of {name}`completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and $`O` is a
left inverse to {name}`toCompletedGroupAlgebra`. -/
@[simp]
theorem completedGroupAlgebraEquivOfFreeOfFinite_symm_toCompletedGroupAlgebra
    {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (ν : D(Γ, O)) :
    (completedGroupAlgebraEquivOfFreeOfFinite p O).symm (toCompletedGroupAlgebra ν) = ν :=
  (completedGroupAlgebraEquivOfFreeOfFinite p O).symm_apply_apply ν

/-- {name}`toCompletedGroupAlgebra` is a right inverse to
{lean}`(completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O).symm`. -/
@[simp]
theorem toCompletedGroupAlgebra_completedGroupAlgebraEquivOfFreeOfFinite_symm
    {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (y : completedGroupAlgebra O Γ) :
    toCompletedGroupAlgebra ((completedGroupAlgebraEquivOfFreeOfFinite p O).symm y) = y :=
  (completedGroupAlgebraEquivOfFreeOfFinite p O).apply_symm_apply y

/-- the inverse of {name}`completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and $`O` sends
the group element {lean}`γ` in $`O[[\Gamma]]` to {lean}`dirac O γ`. -/
@[simp]
theorem completedGroupAlgebraEquivOfFreeOfFinite_symm_of {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (γ : Γ) :
    (completedGroupAlgebraEquivOfFreeOfFinite p O).symm (completedGroupAlgebra.of O Γ γ) =
      dirac O γ := by
  rw [← toCompletedGroupAlgebra_dirac,
    completedGroupAlgebraEquivOfFreeOfFinite_symm_toCompletedGroupAlgebra]

/-- the inverse of {name}`completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and $`O`
intertwines coefficient extension along {lean}`algebraMap ℤ_[p] O` on $`\mathbb{Z}_p[[\Gamma]]` with
{lean}`extendScalars O ∘ (completedGroupAlgebraEquiv (p := p) (Γ := Γ)).symm`. -/
@[simp]
theorem completedGroupAlgebraEquivOfFreeOfFinite_symm_mapRingHom {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (x : completedGroupAlgebra ℤ_[p] Γ) :
    (completedGroupAlgebraEquivOfFreeOfFinite p O).symm
        (completedGroupAlgebra.mapRingHom Γ (algebraMap ℤ_[p] O) x) =
      extendScalars O (completedGroupAlgebraEquiv.symm x) := by
  apply (completedGroupAlgebraEquivOfFreeOfFinite p O).injective
  simp

/-- In any finite $`\mathbb{Z}_p`-basis {lean}`b` of {lean}`O`,
{lean}`(completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O).symm` extracts each scalar
coordinate in $`\mathbb{Z}_p[[\Gamma]]`, converts it to an integral measure, and recombines in
$`D(\Gamma, O)`. -/
theorem completedGroupAlgebraEquivOfFreeOfFinite_symm_apply {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ_[p] O) (y : completedGroupAlgebra O Γ) :
    (completedGroupAlgebraEquivOfFreeOfFinite p O).symm y =
      ∑ i : ι, b i • extendScalars O
        (completedGroupAlgebraEquiv.symm
          (completedGroupAlgebra.mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y)) := by
  apply (completedGroupAlgebraEquivOfFreeOfFinite p O).injective
  rw [AlgEquiv.apply_symm_apply, coe_completedGroupAlgebraEquivOfFreeOfFinite]
  have hsum : ∑ i : ι, b i • extendScalars O
      (completedGroupAlgebraEquiv.symm
        (completedGroupAlgebra.mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y)) =
      baseChangeAlgEquiv O (∑ i : ι, b i ⊗ₜ[ℤ_[p]]
        completedGroupAlgebraEquiv.symm
          (completedGroupAlgebra.mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y)) := by
    simp [map_sum]
  rw [hsum, toCompletedGroupAlgebra_baseChangeAlgEquiv]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    toCompletedGroupAlgebra_completedGroupAlgebraEquiv_symm]
  rw [← map_sum, ← completedGroupAlgebra.baseChangeEquiv_symm_apply b y,
    AlgEquiv.apply_symm_apply]

open Topology in
/-- *Weak-topology homeomorphism for finite free normed $`\mathbb{Z}_p`-algebras.* For a profinite
group {lean}`Γ` and a normed commutative $`\mathbb{Z}_p`-algebra {lean}`O` that is finite and free
over $`\mathbb{Z}_p` with continuous $`\mathbb{Z}_p`-action ({lean}`ContinuousSMul ℤ_[p] O`),
{lean}`(toCompletedGroupAlgebra : D(Γ, O) →ₐ[O] completedGroupAlgebra O Γ)` is a homeomorphism
from the weak topology on measures to the inverse-limit topology on the completed group algebra. -/
theorem isHomeomorph_toCompletedGroupAlgebra_weak_of_free_of_finite (p : ℕ) [Fact p.Prime]
    (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    @IsHomeomorph _ _ (WeakTopology (X := Γ) (R := O) (E := O)) _
      (toCompletedGroupAlgebra : D(Γ, O) →ₐ[O] completedGroupAlgebra O Γ) := by
  let _ : TopologicalSpace D(Γ, O) := WeakTopology
  let _ : TopologicalSpace D(Γ, ℤ_[p]) := WeakTopology
  let b := Module.Free.chooseBasis ℤ_[p] O
  have hZp_coe : ⇑(completedGroupAlgebraEquiv (Γ := Γ) (p := p)).toEquiv =
      ⇑(toCompletedGroupAlgebra : D(Γ, ℤ_[p]) →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ) :=
    funext fun μ ↦ completedGroupAlgebraEquiv_apply μ
  have hZp_symm : Continuous ⇑(completedGroupAlgebraEquiv (Γ := Γ) (p := p)).symm :=
    ((completedGroupAlgebraEquiv (Γ := Γ) (p := p)).toEquiv.isHomeomorph_iff.mp
      (by rw [hZp_coe]; exact isHomeomorph_toCompletedGroupAlgebra_weak (Γ := Γ) (p := p))).2
  have hsymm_cont :
      Continuous ⇑(completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O).symm := by
    have hcont_i (i : _) :
        Continuous (fun y : completedGroupAlgebra O Γ ↦
          extendScalars O ((completedGroupAlgebraEquiv (Γ := Γ) (p := p)).symm
            (completedGroupAlgebra.mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y))) :=
      (continuous_extendScalars_weak (X := Γ) (R := ℤ_[p]) (O := O)).comp
        (hZp_symm.comp
          (completedGroupAlgebra.continuous_mapAddMonoidHom
            (b.coord i).continuous_of_finite_of_compactSpace))
    refine continuous_induced_rng.mpr (continuous_pi fun f : C(Γ, O) ↦ ?_)
    simp only [Function.comp_apply]
    have hfun : (fun y : completedGroupAlgebra O Γ ↦
        (completedGroupAlgebraEquivOfFreeOfFinite p O).symm y f) =
        fun y ↦ ∑ i, b i *
          extendScalars O ((completedGroupAlgebraEquiv (Γ := Γ) (p := p)).symm
            (completedGroupAlgebra.mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y)) f := by
      ext y
      rw [← coe_toCLMEquiv, completedGroupAlgebraEquivOfFreeOfFinite_symm_apply b y,
        map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_eq_mul]
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (((continuous_apply f).comp continuous_induced_dom).comp (hcont_i i))
  have hO_coe : ⇑(completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O).toEquiv =
      ⇑(toCompletedGroupAlgebra : D(Γ, O) →ₐ[O] completedGroupAlgebra O Γ) := by
    rw [AlgEquiv.toEquiv_eq_coe, AlgEquiv.coe_toEquiv, coe_completedGroupAlgebraEquivOfFreeOfFinite]
  rw [← hO_coe]
  exact (completedGroupAlgebraEquivOfFreeOfFinite (Γ := Γ) p O).toEquiv.isHomeomorph_iff.mpr
    ⟨by rw [hO_coe]; exact continuous_toCompletedGroupAlgebra, hsymm_cont⟩

open Topology in
/-- For a profinite group {lean}`Γ` and a finite free normed $`\mathbb{Z}_p`-algebra {lean}`O` with
continuous $`\mathbb{Z}_p`-action, $`D(\Gamma, O)` is a topological ring for convolution and the
weak topology. -/
theorem isTopologicalRing_weak_of_free_of_finite (p : ℕ) [Fact p.Prime]
    (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    @IsTopologicalRing D(Γ, O) WeakTopology _ := by
  let _ : TopologicalSpace D(Γ, O) := WeakTopology
  exact (isHomeomorph_toCompletedGroupAlgebra_weak_of_free_of_finite (Γ := Γ) p O)
    |>.isInducing.isTopologicalRing (toCompletedGroupAlgebra (Γ := Γ) (R := O))

/-- *Weak compactness of {lean}`O`-valued measures.* For a profinite group {lean}`Γ` and a finite
free normed $`\mathbb{Z}_p`-algebra {lean}`O` with continuous $`\mathbb{Z}_p`-action,
$`D(\Gamma, O)` is compact for the weak topology. -/
theorem compactSpace_weak_of_free_of_finite (p : ℕ) [Fact p.Prime]
    (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    @CompactSpace D(Γ, O) (WeakTopology (X := Γ) (R := O) (E := O)) := by
  let _ : TopologicalSpace D(Γ, O) := WeakTopology
  have : CompactSpace O := Module.Finite.compactSpace ℤ_[p] O
  exact ((isHomeomorph_toCompletedGroupAlgebra_weak_of_free_of_finite (Γ := Γ) p O).homeomorph
    _).symm.compactSpace

end ProfinitePadicInt

section Examples

variable {p : ℕ} [Fact p.Prime] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ]
  (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
  [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]

/-! Sanity check: {name}`completedGroupAlgebraEquivOfFreeOfFinite` applied to $`p` and $`O`
identifies $`a \cdot \operatorname{dirac}(O, \gamma)` with $`a` times
{name (full := TauCeti.completedGroupAlgebra.of)}`completedGroupAlgebra.of` applied to $`O`,
$`\Gamma` and $`\gamma`. -/

example (a : O) (γ : Γ) :
    completedGroupAlgebraEquivOfFreeOfFinite p O (a • dirac O γ) =
      a • completedGroupAlgebra.of O Γ γ := by
  simp

end Examples

end AbstractMeasure
