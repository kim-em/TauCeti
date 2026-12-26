/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.Logic.Function.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Period invariants and admissibility of products

For representations $`\rho i` of a monoid $`G` on $`F`-vector spaces $`V i` and a commutative
$`F`-algebra $`B` with an $`F`-linear $`G`-action, {name}`TensorProduct.piRightHom` applied to $`F`,
$`B`, $`B`, $`V` intertwines the diagonal period action on {name}`Representation.pi` ρ with the
componentwise diagonal actions, as a specialization of
{name}`Representation.periodAction_baseChange` to the coordinate projections. For an arbitrary index
type $`\iota`, membership in $`D_B(\prod_i V i)` is checked componentwise (using
{name}`TensorProduct.piRightHom_injective`), and injectivity, surjectivity, and bijectivity of
{forward_lean (ns := Representation)}`periodComparison` descend from {name}`Representation.pi` ρ to
each factor $`\rho i` by retraction descent
({name}`Representation.periodComparison_injective_of_retract` and
{name}`Representation.periodComparison_surjective_of_surjective`).

When $`\iota` is finite, {name}`TensorProduct.piRightHom` restricts to an $`E`-linear equivalence
$`D_B(\prod_i V i) \simeq \prod_i D_B(V i)` for any commutative semiring $`E` of $`G`-invariant
scalars of $`B`, identifying {forward_lean (ns := Representation)}`periodComparison` on the product
with the product of the factor comparison maps.

## Main definitions

* {forward}`Representation.periodInvariantsPi`: an $`E`-linear equivalence
  $`D_B(\prod_i V i) \simeq \prod_i D_B(V i)` for finite $`\iota`.
* {forward}`Representation.periodComparisonPiDomainEquiv`: a $`B`-linear equivalence
  $`B \otimes_E D_B(\prod_i V i) \simeq \prod_i B \otimes_E D_B(V i)` for finite $`\iota` (with
  {forward}`Representation.periodComparisonPiDomainEquiv_tmul`).

## Main results

* {forward}`Representation.piRightHom_periodAction`,
  {forward}`Representation.mem_periodInvariants_pi_iff`: equivariance and componentwise
  characterization of period invariants for arbitrary $`\iota`.
* {forward}`Representation.periodComparison_apply_injective_of_pi`,
  {forward}`Representation.periodComparison_apply_surjective_of_pi`,
  {forward}`Representation.periodComparison_apply_bijective_of_pi`: descent of comparison
  injectivity, surjectivity, and bijectivity from an arbitrary product to each factor.
* {forward}`Representation.piRightHom_periodComparison_pi_apply`,
  {forward}`Representation.piRightHom_periodComparison_pi`: comparison compatibility for finite
  $`\iota`.
* {forward}`Representation.periodComparison_pi_injective_iff`,
  {forward}`Representation.periodComparison_pi_surjective_iff`,
  {forward}`Representation.periodComparison_pi_bijective_iff`: finite-product criteria for
  {forward_lean (ns := Representation)}`periodComparison`.
* {forward}`Representation.finrank_periodInvariants_pi`: additivity of {name}`Module.finrank`
  of $`D_B(-)` for finite free $`D_B(V i)` over a commutative semiring $`E`
  with {name}`StrongRankCondition` $`E`.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994), Exp. III.
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Ch. 5.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Crystalline/Regularity.lean][Regularity] (the source's
admissibility-of-retraction lemma, the source's admissibility-of-jointly-injective-family lemma), in
the {name}`Representation.periodInvariants` and {name}`Representation.periodComparison` framework.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Regularity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Regularity.lean
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

universe uB uV

variable {F G ι : Type*} (B : Type uB) {V : ι → Type uV} [Field F] [CommRing B] [Algebra F B]
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [Monoid G] [MulSemiringAction G B]
  [SMulCommClass G F B]

/-- {name}`TensorProduct.piRightHom` intertwines the diagonal period action on a product
representation with the componentwise diagonal actions. -/
@[simp]
theorem piRightHom_periodAction (ρ : ∀ i, Representation F G (V i)) (g : G)
    (x : B ⊗[F] (∀ i, V i)) (i : ι) :
    TensorProduct.piRightHom F B B V ((Representation.pi ρ).periodAction B g x) i =
      (ρ i).periodAction B g (TensorProduct.piRightHom F B B V x i) := by
  let p : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  rw [TensorProduct.piRightHom_apply_eq_lTensor_proj,
    TensorProduct.piRightHom_apply_eq_lTensor_proj,
    ← LinearMap.baseChange_eq_lTensor]
  exact (periodAction_baseChange p g x).symm

section Invariants

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass G E B]
  (ρ : ∀ i, Representation F G (V i))

/-- An element of {lean}`B ⊗[F] (∀ i, V i)` lies in $`D_B(\prod_i V i)` iff each component under
{name}`TensorProduct.piRightHom` lies in $`D_B(V i)`. -/
theorem mem_periodInvariants_pi_iff {x : B ⊗[F] (∀ i, V i)} :
    x ∈ (Representation.pi ρ).periodInvariants B E ↔
      ∀ i, TensorProduct.piRightHom F B B V x i ∈ (ρ i).periodInvariants B E := by
  have hinj : Function.Injective (TensorProduct.piRightHom F B B V) :=
    TensorProduct.piRightHom_injective B
  simp only [mem_periodInvariants_iff]
  refine ⟨fun hx i g ↦ ?_, fun hx g ↦ hinj ?_⟩
  · simpa using congrArg (fun y ↦ TensorProduct.piRightHom F B B V y i) (hx g)
  · ext i; simpa using hx i g

/-- Injectivity of {name}`periodComparison` descends from an arbitrary product
{lean}`Representation.pi ρ` to each factor {lean}`ρ i`. -/
theorem periodComparison_apply_injective_of_pi
    (hinj : Function.Injective ((Representation.pi ρ).periodComparison B E)) (i : ι) :
    Function.Injective ((ρ i).periodComparison B E) := by
  classical
  let r : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  let s : (ρ i).IntertwiningMap (Representation.pi ρ) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.single F V i) fun g v ↦ by
      ext j
      by_cases hij : j = i
      · subst hij; simp [pi_apply]
      · simp [pi_apply, Pi.single_eq_of_ne hij]
  have hrs : r.comp s = IntertwiningMap.id (ρ i) := by
    ext v
    exact Pi.single_eq_same i v
  exact periodComparison_injective_of_retract B E r s hrs hinj

/-- Surjectivity of {name}`periodComparison` descends from an arbitrary product
{lean}`Representation.pi ρ` to each factor {lean}`ρ i`. -/
theorem periodComparison_apply_surjective_of_pi
    (hsurj : Function.Surjective ((Representation.pi ρ).periodComparison B E)) (i : ι) :
    Function.Surjective ((ρ i).periodComparison B E) := by
  classical
  exact periodComparison_surjective_of_surjective B E (LinearMap.proj i)
    (fun g x ↦ pi_apply ρ g x i)
    (Function.RightInverse.surjective (g := Pi.single i) (Pi.single_eq_same i)) hsurj

/-- Bijectivity ({lean}`B`-admissibility) of {name}`periodComparison` descends from an arbitrary
product {lean}`Representation.pi ρ` to each factor {lean}`ρ i`. -/
theorem periodComparison_apply_bijective_of_pi
    (hbij : Function.Bijective ((Representation.pi ρ).periodComparison B E)) (i : ι) :
    Function.Bijective ((ρ i).periodComparison B E) :=
  ⟨periodComparison_apply_injective_of_pi B E ρ hbij.1 i,
    periodComparison_apply_surjective_of_pi B E ρ hbij.2 i⟩

section Finite

variable [Finite ι]

/-- For finite {lean}`ι`, the period invariants of {lean}`Representation.pi ρ` are
{lean}`E`-linearly equivalent to the product of the period invariants of the factors $`\rho i`. -/
noncomputable def periodInvariantsPi :
    (Representation.pi ρ).periodInvariants B E ≃ₗ[E] ∀ i, (ρ i).periodInvariants B E :=
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι
  (LinearEquiv.ofSubmodules
    ((TensorProduct.piRight F B B V).restrictScalars E)
    ((Representation.pi ρ).periodInvariants B E)
    (Submodule.pi Set.univ fun i ↦ (ρ i).periodInvariants B E)
    (by
      ext y
      rw [Submodule.mem_map_equiv, mem_periodInvariants_pi_iff]
      simp [← TensorProduct.piRight_apply])).trans
    (Submodule.piEquiv fun i ↦ (ρ i).periodInvariants B E)

@[simp]
theorem periodInvariantsPi_apply (x : (Representation.pi ρ).periodInvariants B E) (i : ι) :
    (periodInvariantsPi B E ρ x i : B ⊗[F] V i) = TensorProduct.piRightHom F B B V x i := by
  let _ := Fintype.ofFinite ι; classical
  simp [periodInvariantsPi]

@[simp]
theorem periodInvariantsPi_symm_apply (y : ∀ i, (ρ i).periodInvariants B E) (i : ι) :
    TensorProduct.piRightHom F B B V ((periodInvariantsPi B E ρ).symm y) i = y i := by
  rw [← periodInvariantsPi_apply, LinearEquiv.apply_symm_apply]

/-- For finite {lean}`ι`, the domain $`B \otimes_E D_B(\prod_i V i)` of the product comparison map
is {lean}`B`-linearly equivalent to the product $`\prod_i B \otimes_E D_B(V i)` of the factor
domains. -/
noncomputable def periodComparisonPiDomainEquiv :
    B ⊗[E] (Representation.pi ρ).periodInvariants B E ≃ₗ[B]
      ∀ i, B ⊗[E] (ρ i).periodInvariants B E :=
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι
  (AlgebraTensorModule.congr (LinearEquiv.refl B B) (periodInvariantsPi B E ρ)).trans
    (TensorProduct.piRight E B B (fun i ↦ (ρ i).periodInvariants B E))

@[simp]
theorem periodComparisonPiDomainEquiv_tmul (b : B)
    (x : (Representation.pi ρ).periodInvariants B E) (i : ι) :
    periodComparisonPiDomainEquiv B E ρ (b ⊗ₜ[E] x) i = b ⊗ₜ[E] periodInvariantsPi B E ρ x i := by
  let _ := Fintype.ofFinite ι; classical
  simp [periodComparisonPiDomainEquiv]

/-- Pointwise compatibility of {name}`periodComparison` on a finite product with
{name}`TensorProduct.piRightHom` and {name}`periodComparisonPiDomainEquiv`. -/
@[simp]
theorem piRightHom_periodComparison_pi_apply
    (a : B ⊗[E] (Representation.pi ρ).periodInvariants B E) (i : ι) :
    TensorProduct.piRightHom F B B V ((Representation.pi ρ).periodComparison B E a) i =
      (ρ i).periodComparison B E (periodComparisonPiDomainEquiv B E ρ a i) := by
  let p : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  have hp (w : B ⊗[F] (∀ j, V j)) :
      TensorProduct.piRightHom F B B V w i = p.toLinearMap.baseChange B w := by
    rw [TensorProduct.piRightHom_apply_eq_lTensor_proj, ← LinearMap.baseChange_eq_lTensor]
    rfl
  have hdom : (periodInvariants.map B E p).baseChange B a =
      periodComparisonPiDomainEquiv B E ρ a i := by
    induction a using TensorProduct.inductionOn with
    | tmul b x =>
      simp only [LinearMap.baseChange_tmul, periodComparisonPiDomainEquiv_tmul]
      congr 1
      ext
      simp [periodInvariants.coe_map, hp]
    | add x y hx hy => simp [hx, hy]
  rw [hp, baseChange_periodComparison_apply B E p a, hdom]

/-- The comparison map for {lean}`Representation.pi ρ` commutes with
{name}`TensorProduct.piRightHom` and {name}`Representation.periodComparisonPiDomainEquiv`. -/
theorem piRightHom_periodComparison_pi :
    (TensorProduct.piRightHom F B B V).comp ((Representation.pi ρ).periodComparison B E) =
      (LinearMap.piMap fun i ↦ (ρ i).periodComparison B E).comp
        (periodComparisonPiDomainEquiv B E ρ).toLinearMap :=
  LinearMap.ext fun a ↦ funext fun i ↦ piRightHom_periodComparison_pi_apply B E ρ a i

/-- The comparison map for a finite product is injective iff each factor's comparison map is. -/
theorem periodComparison_pi_injective_iff :
    Function.Injective ((Representation.pi ρ).periodComparison B E) ↔
      ∀ i, Function.Injective ((ρ i).periodComparison B E) := by
  refine ⟨periodComparison_apply_injective_of_pi B E ρ, fun h a₁ a₂ ha ↦ ?_⟩
  apply (periodComparisonPiDomainEquiv B E ρ).injective
  ext i
  apply h i
  simpa only [piRightHom_periodComparison_pi_apply] using
    congrArg (fun w ↦ TensorProduct.piRightHom F B B V w i) ha

/-- The comparison map for a finite product is surjective iff each factor's comparison map is. -/
theorem periodComparison_pi_surjective_iff :
    Function.Surjective ((Representation.pi ρ).periodComparison B E) ↔
      ∀ i, Function.Surjective ((ρ i).periodComparison B E) := by
  refine ⟨periodComparison_apply_surjective_of_pi B E ρ, fun h w ↦ ?_⟩
  obtain ⟨a, ha⟩ := Pi.map_surjective.mpr h (TensorProduct.piRightHom F B B V w)
  refine ⟨(periodComparisonPiDomainEquiv B E ρ).symm a, TensorProduct.piRightHom_injective B ?_⟩
  ext i
  simpa [piRightHom_periodComparison_pi_apply] using congrFun ha i

/-- A finite product of representations is {lean}`B`-admissible (bijective comparison map) iff each
factor is. -/
theorem periodComparison_pi_bijective_iff :
    Function.Bijective ((Representation.pi ρ).periodComparison B E) ↔
      ∀ i, Function.Bijective ((ρ i).periodComparison B E) := by
  simp only [Function.Bijective, periodComparison_pi_injective_iff,
    periodComparison_pi_surjective_iff, forall_and]

end Finite

end Invariants

/-- Over a commutative semiring {lean}`E` of invariant scalars satisfying
{lean}`StrongRankCondition E`, if each $`D_B(V i)` is finite and free over {lean}`E`, then
$`\operatorname{finrank}_E(D_B(\prod_i V i)) = \sum_i \operatorname{finrank}_E(D_B(V i))`. -/
theorem finrank_periodInvariants_pi [Fintype ι] {E : Type*} [CommSemiring E]
    [StrongRankCondition E] [Algebra E B] [SMulCommClass G E B]
    (ρ : ∀ i, Representation F G (V i)) [∀ i, Module.Free E ((ρ i).periodInvariants B E)]
    [∀ i, Module.Finite E ((ρ i).periodInvariants B E)] :
    Module.finrank E ((Representation.pi ρ).periodInvariants B E) =
      ∑ i, Module.finrank E ((ρ i).periodInvariants B E) := by
  rw [(periodInvariantsPi B E ρ).finrank_eq, Module.finrank_pi_fintype]

end Representation
