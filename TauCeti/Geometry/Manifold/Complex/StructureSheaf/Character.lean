/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hartogs
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of algebras of holomorphic functions on complex normed spaces and planar domains

For an open subset $`U` of a complex manifold $`X` and a point $`x \in U`, point evaluation defines
a unital $`\mathbb{C}`-algebra homomorphism
{name (full := TauCeti.holomorphicStructureSheaf.sectionEvalAlgHom)}`sectionEvalAlgHom` from
$`\mathcal{O}_X(U)` to $`\mathbb{C}`; on global sections this is
{name (full := TauCeti.holomorphicStructureSheaf.evalTopAlgHom)}`evalTopAlgHom` from
$`\mathcal{O}_X(\top)` to $`\mathbb{C}`.

On any complex normed space $`E`, continuous linear functionals separate points by the Hahn–Banach
theorem, so {name (full := TauCeti.holomorphicStructureSheaf.evalTopAlgHom)}`evalTopAlgHom` for
$`E` with its self-model $`\mathcal{I}(\mathbb{C}, E)` is injective
({forward (full := TauCeti.holomorphicStructureSheaf.evalTopAlgHom_injective)}`evalTopAlgHom_injective`).
When $`E` is finite-dimensional over $`\mathbb{C}`, global holomorphic Hadamard division along a
finite basis ({name}`Module.Basis.exists_analyticOnNhd_univ_sub_eq_sum`) shows that every character
$`\varphi` from $`\mathcal{O}_E(\top)` to $`\mathbb{C}` evaluates at the point whose coordinates are
the images under $`\varphi` of the basis functionals
({forward (full := TauCeti.holomorphicStructureSheaf.evalTopAlgHom_surjective)}`evalTopAlgHom_surjective`,
{forward (full := TauCeti.holomorphicStructureSheaf.existsUnique_eq_evalTopAlgHom)}`existsUnique_eq_evalTopAlgHom`,
{forward (full := TauCeti.holomorphicStructureSheaf.evalTopAlgHomEquiv)}`evalTopAlgHomEquiv`). In
particular, on {forward_lean}`Fin N → ℂ` for every $`N : \mathbb{N}`, every unital
$`\mathbb{C}`-algebra homomorphism from $`\mathcal{O}(\mathbb{C}^N)` to $`\mathbb{C}` is point
evaluation at a unique point.

In complex dimension one, the same phenomenon holds on _every_ open subset
{forward_lean}`(U : TopologicalSpace.Opens ℂ)`: if $`\varphi` sends the coordinate function $`z` to
$`a`, invertibility of $`(z - a)^{-1}` on $`U` forces $`a \in U`, and one-variable analytic
difference-quotient division via {name}`dslope` identifies $`\varphi` with evaluation at $`a`
({forward (full := TauCeti.holomorphicStructureSheaf.sectionEvalAlgHom_bijective_of_opens_complex)}`sectionEvalAlgHom_bijective_of_opens_complex`,
{forward (full := TauCeti.holomorphicStructureSheaf.existsUnique_eq_sectionEvalAlgHom_of_opens_complex)}`existsUnique_eq_sectionEvalAlgHom_of_opens_complex`).
By contrast, when $`2 \le \operatorname{finrank}_{\mathbb{C}} E`, Hartogs' extension isomorphism
{name (full := TauCeti.holomorphicStructureSheaf.restrictComplSingletonAlgEquiv)}`restrictComplSingletonAlgEquiv`
produces a character on $`E \setminus \{p\}` evaluating the unique entire extension at the missing
point $`p`, so point evaluations fail to exhaust the characters of
$`\mathcal{O}_E(E \setminus \{p\})`
({forward (full := TauCeti.holomorphicStructureSheaf.not_surjective_sectionEvalAlgHom_compl_singleton)}`not_surjective_sectionEvalAlgHom_compl_singleton`).

## Main definitions

* {forward}`TauCeti.holomorphicStructureSheaf.evalTopAlgHomEquiv`: the canonical bijection between a
  finite-dimensional complex normed space $`E` and the characters of $`\mathcal{O}_E(\top)`.

## Main results

* {forward}`TauCeti.holomorphicStructureSheaf.evalTopAlgHom_injective`: point evaluations of global
  holomorphic functions separate points on every complex normed space.
* {forward}`TauCeti.holomorphicStructureSheaf.evalTopAlgHom_surjective`,
  {forward}`TauCeti.holomorphicStructureSheaf.evalTopAlgHom_bijective`,
  {forward}`TauCeti.holomorphicStructureSheaf.existsUnique_eq_evalTopAlgHom`: every character of
  $`\mathcal{O}_E(\top)` on a finite-dimensional complex normed space $`E` is evaluation at a unique
  point.
* {forward}`TauCeti.holomorphicStructureSheaf.sectionEvalAlgHom_bijective_of_opens_complex`,
  {forward}`TauCeti.holomorphicStructureSheaf.existsUnique_eq_sectionEvalAlgHom_of_opens_complex`:
  on every open subset {forward_lean}`(U : TopologicalSpace.Opens ℂ)` (including
  $`\mathbb{C} \setminus \{0\}` and {lean}`(⊥ : TopologicalSpace.Opens ℂ)`), every character of
  $`\mathcal{O}_{\mathbb{C}}(U)` is evaluation at a unique point of $`U`.
* {forward}`TauCeti.holomorphicStructureSheaf.not_surjective_sectionEvalAlgHom_compl_singleton`:
  when $`2 \le \operatorname{finrank}_{\mathbb{C}} E`, point evaluations on $`E \setminus \{p\}` are
  not surjective onto the characters of $`\mathcal{O}_E(E \setminus \{p\})`.

## References

* Olivier Benoist, _Stein spaces and Stein algebras_, arXiv:2410.05521, Theorem 3.1.
* Hans Grauert and Reinhold Remmert, _Theory of Stein Spaces_, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
* Otto Forster, _Lectures on Riemann Surfaces_, §26.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section NormedSpace

/-- Global holomorphic functions separate points on every complex normed space {lean}`E`: if
evaluation at $`x` agrees with evaluation at $`y` on $`\mathcal{O}_E(\top)`, then $`x = y`. -/
theorem evalTopAlgHom_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Function.Injective (evalTopAlgHom 𝓘(ℂ, E) E) := by
  intro x y hxy
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) (sub_ne_zero.2 hne)
  have hval := congrArg (fun φ ↦ φ (ofAnalyticOnNhd (U := ⊤) ℓ (ℓ.analyticOnNhd _))) hxy
  rw [evalTopAlgHom_apply, evalTopAlgHom_apply, ofAnalyticOnNhd_apply,
    ofAnalyticOnNhd_apply] at hval
  exact hℓ (by rw [map_sub, map_zero, hval, sub_self])

/-- *The finite-dimensional complex normed space character theorem (surjectivity).* On a
finite-dimensional complex normed space {lean}`E`, every unital $`\mathbb{C}`-algebra homomorphism
from $`\mathcal{O}_E(\top)` to $`\mathbb{C}` is point evaluation at some $`a : E`. -/
theorem evalTopAlgHom_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    Function.Surjective (evalTopAlgHom 𝓘(ℂ, E) E) := by
  intro φ
  let b := Module.finBasis ℂ E
  let coordSec (j : Fin (Module.finrank ℂ E)) :
      (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
    ofAnalyticOnNhd (U := ⊤) (LinearMap.toContinuousLinearMap (b.coord j))
      ((LinearMap.toContinuousLinearMap (b.coord j)).analyticOnNhd _)
  let a : E := ∑ j, φ (coordSec j) • b j
  have hcoord (j : Fin (Module.finrank ℂ E)) : b.coord j a = φ (coordSec j) := by
    simp [a, b.coord_apply, b.repr_self, Finsupp.single_apply]
  refine ⟨a, AlgHom.ext fun s ↦ ?_⟩
  let f : E → ℂ := extend s
  have hfx (x : (⊤ : Opens E)) : s x = f x.val := (extend_apply s x).symm
  have hf : AnalyticOnNhd ℂ f univ := analyticOnNhd_extend s
  obtain ⟨g, hg, -, hsub⟩ := b.exists_analyticOnNhd_univ_sub_eq_sum a hf
  let G (j : Fin (Module.finrank ℂ E)) :
      (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
    ofAnalyticOnNhd (g j) (hg j)
  have hsec : s - algebraMap ℂ _ (f a) =
      ∑ j, (coordSec j - algebraMap ℂ _ (b.coord j a)) * G j := by
    ext x
    simpa only [sum_apply, sub_apply, algebraMap_apply, mul_apply, coordSec, G,
      ofAnalyticOnNhd_apply, LinearMap.coe_toContinuousLinearMap', hfx x] using hsub x.val
  rw [evalTopAlgHom_apply, hfx]
  exact (φ.apply_eq_of_sub_eq_sum_mul (t := Finset.univ) (fun j _ ↦ (hcoord j).symm) hsec).symm

/-- Point evaluation identifies a finite-dimensional complex normed space {lean}`E` bijectively with
the characters of $`\mathcal{O}_E(\top)`. -/
theorem evalTopAlgHom_bijective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    Function.Bijective (evalTopAlgHom 𝓘(ℂ, E) E) :=
  ⟨evalTopAlgHom_injective, evalTopAlgHom_surjective⟩

/-- *The Euclidean and finite-dimensional complex normed space character theorem.* Every unital
$`\mathbb{C}`-algebra homomorphism $`\varphi` from $`\mathcal{O}_E(\top)` to $`\mathbb{C}` on a
finite-dimensional complex normed space {lean}`E` (in particular on {forward_lean}`Fin N → ℂ` for
every $`N : \mathbb{N}`) is evaluation at a unique point $`a : E`. -/
theorem existsUnique_eq_evalTopAlgHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (φ : (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    ∃! a : E, φ = evalTopAlgHom 𝓘(ℂ, E) E a := by
  simpa only [eq_comm] using evalTopAlgHom_bijective.existsUnique φ

/-- The canonical bijection between a finite-dimensional complex normed space {lean}`E` and the
unital $`\mathbb{C}`-algebra homomorphisms from $`\mathcal{O}_E(\top)` to $`\mathbb{C}`. -/
def evalTopAlgHomEquiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    E ≃ ((holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  Equiv.ofBijective (evalTopAlgHom 𝓘(ℂ, E) E) evalTopAlgHom_bijective

@[simp]
theorem evalTopAlgHomEquiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (a : E) :
    evalTopAlgHomEquiv E a = evalTopAlgHom 𝓘(ℂ, E) E a := (rfl)

@[simp]
theorem evalTopAlgHom_evalTopAlgHomEquiv_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (φ : (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    evalTopAlgHom 𝓘(ℂ, E) E ((evalTopAlgHomEquiv E).symm φ) = φ :=
  (evalTopAlgHomEquiv E).apply_symm_apply φ

end NormedSpace

section PlanarAndPunctured

/-- *Characters of holomorphic functions on an arbitrary planar open set.* For _every_ open subset
{lean}`U : Opens ℂ` (including $`\mathbb{C} \setminus \{0\}`, disconnected open sets, and
{lean}`(⊥ : TopologicalSpace.Opens ℂ)`), point evaluation identifies {lean}`U` bijectively with the
unital $`\mathbb{C}`-algebra homomorphisms from $`\mathcal{O}_{\mathbb{C}}(U)` to $`\mathbb{C}`. -/
theorem sectionEvalAlgHom_bijective_of_opens_complex (U : Opens ℂ) :
    Function.Bijective (fun x : U ↦ sectionEvalAlgHom 𝓘(ℂ) ℂ U x.val x.property) := by
  let zSec : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
    ofMDifferentiable (fun x : U ↦ x.val)
      (contMDiff_subtypeVal (n := 1).mdifferentiable one_ne_zero)
  have hz (x : U) : zSec x = x.val := ofMDifferentiable_apply _ _ x
  refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun φ ↦ ?_⟩
  · simpa only [sectionEvalAlgHom_apply, hz] using congrArg (fun ψ ↦ ψ zSec) hxy
  · let a : ℂ := φ zSec
    have ha : a ∈ U := by
      by_contra haU
      have hne (x : U) : x.val - a ≠ 0 := sub_ne_zero.2 fun h ↦ haU (h ▸ x.property)
      have hr : AnalyticOnNhd ℂ (fun z ↦ (z - a)⁻¹) U := fun z hzU ↦
        (analyticAt_id.sub analyticAt_const).inv (hne ⟨z, hzU⟩)
      have hunit : (zSec - algebraMap ℂ _ a) * ofAnalyticOnNhd _ hr = 1 := by
        ext x
        simp [hz, ofAnalyticOnNhd_apply _ hr, mul_inv_cancel₀ (hne x)]
      have hφ := congrArg φ hunit
      simp only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, map_one, a,
        sub_self, zero_mul, zero_ne_one] at hφ
    refine ⟨⟨a, ha⟩, AlgHom.ext fun s ↦ ?_⟩
    let qSec : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
      ofAnalyticOnNhd (dslope (extend s) a) ((analyticOnNhd_extend s).dslope a)
    have hdiv : s - algebraMap ℂ _ (s ⟨a, ha⟩) = (zSec - algebraMap ℂ _ a) * qSec := by
      ext x
      simpa [hz, qSec, extend_apply s ⟨a, ha⟩, smul_eq_mul] using
        (sub_smul_dslope (extend s) a x.val).symm
    rw [sectionEvalAlgHom_apply]
    have hφ : φ s - s ⟨a, ha⟩ = 0 := by
      simpa [a] using congrArg φ hdiv
    exact (sub_eq_zero.mp hφ).symm

/-- Every unital $`\mathbb{C}`-algebra homomorphism $`\varphi` from $`\mathcal{O}_{\mathbb{C}}(U)`
to $`\mathbb{C}` on an open subset {lean}`U : Opens ℂ` is point evaluation at a unique point of
{lean}`U`. -/
theorem existsUnique_eq_sectionEvalAlgHom_of_opens_complex (U : Opens ℂ)
    (φ : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) →ₐ[ℂ] ℂ) :
    ∃! x : U, φ = sectionEvalAlgHom 𝓘(ℂ) ℂ U x.val x.property := by
  simpa only [eq_comm] using (sectionEvalAlgHom_bijective_of_opens_complex U).existsUnique φ

/-- *Failure of surjectivity of point evaluations on punctured space in dimension at least two.*
When {lean}`2 ≤ Module.finrank ℂ E` and $`p : E`, Hartogs' extension isomorphism
{name}`restrictComplSingletonAlgEquiv` produces a character of $`\mathcal{O}_E(E \setminus \{p\})`
evaluating the unique entire extension at the missing point {lean}`p`, which is not equal to
evaluation at any point of $`E \setminus \{p\}`. -/
theorem not_surjective_sectionEvalAlgHom_compl_singleton {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hE : 2 ≤ Module.finrank ℂ E) (p : E) :
    ¬ Function.Surjective
      (fun x : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) ↦
        sectionEvalAlgHom 𝓘(ℂ, E) E _ x.val x.property) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  set e := restrictComplSingletonAlgEquiv 𝓘(ℂ, E) hE p
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((evalTopAlgHom 𝓘(ℂ, E) E p).comp e.symm.toAlgHom)
  have hcomp := congrArg (fun ψ ↦ ψ.comp e.toAlgHom) hx
  have hlhs : (sectionEvalAlgHom 𝓘(ℂ, E) E _ x.val x.property).comp e.toAlgHom =
      evalTopAlgHom 𝓘(ℂ, E) E x.val := by
    rw [restrictComplSingletonAlgEquiv_toAlgHom, sectionEvalAlgHom_comp_restrictAlgHom,
      evalTopAlgHom_def]
  have hrhs : ((evalTopAlgHom 𝓘(ℂ, E) E p).comp e.symm.toAlgHom).comp e.toAlgHom =
      evalTopAlgHom 𝓘(ℂ, E) E p := by
    ext s
    simp [AlgHom.comp_apply]
  rw [hlhs, hrhs] at hcomp
  exact x.property (evalTopAlgHom_injective hcomp)

end PlanarAndPunctured

end TauCeti.holomorphicStructureSheaf
