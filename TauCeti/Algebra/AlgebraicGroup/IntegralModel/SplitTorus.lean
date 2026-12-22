/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.DiagonalizableGroup
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard integral model of a split torus

For a commutative ring $`O` with an algebra map to a commutative ring $`K`, the split torus
$`\mathbb{G}_m^n` over $`O`, with coordinate algebra $`O[\mathbb{Z}^n]`, is a smooth affine
$`O`-model of $`\mathbb{G}_m^n` over $`K` ({forward}`TauCeti.IntegralModel.SmoothModel.splitTorus`).
When $`O` is local and $`K` is a field the model is reductive, so its integral points satisfy
{name}`TauCeti.IntegralModel.IsHyperspecialSubgroup`. Its integral points are the points of
$`\mathbb{G}_m^n` over $`K` whose coordinates are units of $`O`: when $`O \to K` is injective they
form the group $`(O^x)^n`.

## Main declarations

* {forward}`TauCeti.IntegralModel.SmoothModel.splitTorus`: the standard model of $`\mathbb{G}_m^n`.
* {forward}`TauCeti.IntegralModel.SmoothModel.isReductive_splitTorus`: it is reductive over a local
  ring with a field $`K`.
* {forward}`TauCeti.IntegralModel.SmoothModel.isHyperspecialSubgroup_splitTorus`: its integral
  points satisfy {forward_lean (ns := TauCeti.IntegralModel.SmoothModel)}`IsHyperspecialSubgroup`.
* {forward}`TauCeti.IntegralModel.SmoothModel.mem_integralPoints_splitTorus_iff`: a point of
  $`\mathbb{G}_m^n` over $`K` is integral for the standard model exactly when its coordinates come
  from $`O^x`.
* {forward}`TauCeti.IntegralModel.SmoothModel.integralPointsSplitTorusEquiv`: when $`O \to K` is
  injective, the integral points of the standard model are $`(O^x)^n`.
-/

public section

open CategoryTheory

namespace TauCeti.IntegralModel.SmoothModel

universe u

section CommRing

variable (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]

/-- The standard smooth model $`\mathbb{G}_{m,O}^n` of $`\mathbb{G}_{m,K}^n`, with coordinate
algebra $`O[\mathbb{Z}^n]` and generic fiber identified by
$`K \otimes_{O} O[\mathbb{Z}^n] \cong K[\mathbb{Z}^n]`. -/
noncomputable def splitTorus (n : ℕ) :
    SmoothModel O K
      (DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{u} (Fin n)))) where
  coord := DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{u} (Fin n)))
  smooth := SplitTorus.algebraSmooth_coordinateRing O _
  genericFiberIso := DiagonalizableGroup.baseChangeCoordinateRingIso O K _

/-- The coordinate algebra of the standard model is the coordinate algebra of $`\mathbb{G}_m^n` over
{lean}`O`. -/
@[simp]
theorem splitTorus_coord (n : ℕ) :
    (splitTorus O K n).coord =
      DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{u} (Fin n))) :=
  (rfl)

/-- The generic fiber isomorphism of the standard model is the base change isomorphism of the
group algebra, transported along {name}`splitTorus_coord`. -/
@[simp]
theorem splitTorus_genericFiberIso (n : ℕ) :
    (splitTorus O K n).genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K))
        (splitTorus_coord O K n)) ≪≫
        DiagonalizableGroup.baseChangeCoordinateRingIso O K _ := by
  -- `splitTorus_coord` holds by `rfl`, so the transport `eqToHom` is the identity.
  ext1
  exact (Category.id_comp _).symm

end CommRing

section LocalRing

variable (O K : Type u) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]

/-- *The standard model $`\mathbb{G}_{m,O}^n` is a reductive model of $`\mathbb{G}_{m,K}^n`.* -/
theorem isReductive_splitTorus (n : ℕ) : (splitTorus O K n).IsReductive :=
  isReductive_of_reductiveCommHopfAlgPropertyOver
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing O n)

/-- The two selected base changes of the standard model of $`\mathbb{G}_m^n` are geometrically
connected. -/
theorem hasConnectedFibers_splitTorus (n : ℕ) : (splitTorus O K n).HasConnectedFibers :=
  (isReductive_splitTorus O K n).hasConnectedFibers

/-- The integral points of the standard model $`\mathbb{G}_{m,O}^n` satisfy
{name}`IsHyperspecialSubgroup` over {lean}`O`. -/
theorem isHyperspecialSubgroup_splitTorus (n : ℕ) :
    IsHyperspecialSubgroup O (splitTorus O K n).integralPoints :=
  (isReductive_splitTorus O K n).isHyperspecialSubgroup

end LocalRing

section Points

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K] {n : ℕ}

/-- *Integral points of the standard model of $`\mathbb{G}_m^n`.* A {lean}`K`-point {lean}`g` of
$`\mathbb{G}_m^n` is integral for the standard model exactly when each of its coordinates
{lean}`fun i => (SplitTorus.pointsMulEquiv g i : Kˣ)` is the image of a unit of {lean}`O`. -/
theorem mem_integralPoints_splitTorus_iff
    (g : WithConv (DiagonalizableGroup.coordinateRing K
      (SplitTorus.characterGroup (ULift.{u} (Fin n))) →ₐ[K] K)) :
    g ∈ (splitTorus O K n).integralPoints ↔
      ∀ i, SplitTorus.pointsMulEquiv g i ∈ (Units.map (algebraMap O K : O →* K)).range := by
  rw [mem_integralPoints_iff_mapDomain]
  -- The next two steps unfold the fields of `splitTorus` definitionally: `coord` is the group
  -- algebra `O[ℤⁿ]` (`splitTorus_coord`), and `genericFiberIso` is the abbreviation
  -- `baseChangeCoordinateRingIso`, which packages `MonoidAlgebra.scalarTensorBialgEquiv`
  -- (`splitTorus_genericFiberIso`). Both are fixed by the definition above. Rewriting with these
  -- lemmas instead fails: the types of `g` and of the integral points depend on the fields.
  refine (mem_integralPoints_monoidAlgebra_iff _).trans ?_
  have key : DiagonalizableGroup.baseChangePointsMulEquiv
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom
        (splitTorus O K n).genericFiberIso.hom) g) = DiagonalizableGroup.pointsMulEquiv g :=
    DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv g
  rw [key, SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv]
  constructor
  · rintro ⟨χ, hχ⟩ i
    exact ⟨freeAbelianCharEquiv χ i, by rw [← hχ, freeAbelianCharEquiv_comp]⟩
  · intro h
    choose u hu using h
    refine ⟨freeAbelianCharEquiv.symm u, freeAbelianCharEquiv.injective (funext fun i ↦ ?_)⟩
    rw [freeAbelianCharEquiv_comp, MulEquiv.apply_symm_apply, hu]

variable (O K n)

/-- The {lean}`K`-points of $`\mathbb{G}_m^n` with coordinates in $`O^x`, as a homomorphism from
$`(O^x)^n` into the integral points of the standard model. -/
noncomputable def unitsToIntegralPointsSplitTorus :
    (ULift.{u} (Fin n) → Oˣ) →* (splitTorus O K n).integralPoints :=
  ((SplitTorus.pointsMulEquiv (R := K) (A := K) (σ := ULift.{u} (Fin n))).symm.toMonoidHom.comp
      (MonoidHom.compLeft (Units.map (algebraMap O K : O →* K)) _)).codRestrict _
    fun u ↦ (mem_integralPoints_splitTorus_iff _).2 fun i ↦ ⟨u i, by
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulEquiv.apply_symm_apply, MonoidHom.compLeft_apply]⟩

/-- The coordinates of {lean}`unitsToIntegralPointsSplitTorus O K n u` are the images of {lean}`u`
in $`K^x`. -/
@[simp]
theorem pointsMulEquiv_unitsToIntegralPointsSplitTorus (u : ULift.{u} (Fin n) → Oˣ)
    (i : ULift.{u} (Fin n)) :
    SplitTorus.pointsMulEquiv (unitsToIntegralPointsSplitTorus O K n u).val i =
      Units.map (algebraMap O K : O →* K) (u i) := by
  simp only [unitsToIntegralPointsSplitTorus, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MonoidHom.compLeft_apply,
    Function.comp_apply]

variable [FaithfulSMul O K]

/-- When $`O \to K` is injective, $`(O^x)^n` maps isomorphically onto the integral points of the
standard model of $`\mathbb{G}_m^n`. -/
theorem unitsToIntegralPointsSplitTorus_bijective :
    Function.Bijective (unitsToIntegralPointsSplitTorus O K n) := by
  have hinj : Function.Injective (Units.map (algebraMap O K : O →* K)) :=
    Units.map_injective (FaithfulSMul.algebraMap_injective O K)
  refine ⟨fun u v huv ↦ funext fun i ↦ hinj ?_, fun g ↦ ?_⟩
  · have := congrArg (fun g ↦ SplitTorus.pointsMulEquiv g.val i) huv
    rwa [pointsMulEquiv_unitsToIntegralPointsSplitTorus,
      pointsMulEquiv_unitsToIntegralPointsSplitTorus] at this
  · choose u hu using (mem_integralPoints_splitTorus_iff g.val).1 g.property
    refine ⟨u, Subtype.ext (SplitTorus.pointsMulEquiv.injective (funext fun i ↦ ?_))⟩
    rw [pointsMulEquiv_unitsToIntegralPointsSplitTorus, hu]

/-- *The integral points of $`\mathbb{G}_{m,O}^n` are $`(O^x)^n`*, when $`O \to K` is injective: the
coordinates of an integral point are units of {lean}`O`. -/
noncomputable def integralPointsSplitTorusEquiv :
    (splitTorus O K n).integralPoints ≃* (ULift.{u} (Fin n) → Oˣ) :=
  (MulEquiv.ofBijective _ (unitsToIntegralPointsSplitTorus_bijective O K n)).symm

/-- The inverse of {name}`integralPointsSplitTorusEquiv` is {name}`unitsToIntegralPointsSplitTorus`.
-/
@[simp]
theorem integralPointsSplitTorusEquiv_symm_apply (u : ULift.{u} (Fin n) → Oˣ) :
    (integralPointsSplitTorusEquiv O K n).symm u = unitsToIntegralPointsSplitTorus O K n u :=
  (rfl)

/-- The {lean}`i`-th coordinate of an integral point of $`\mathbb{G}_{m,O}^n`, mapped to $`K^x`, is
its {lean}`i`-th coordinate as a point of $`\mathbb{G}_m^n` over {lean}`K`. -/
@[simp]
theorem unitsMap_integralPointsSplitTorusEquiv_apply (g : (splitTorus O K n).integralPoints)
    (i : ULift.{u} (Fin n)) :
    Units.map (algebraMap O K : O →* K) (integralPointsSplitTorusEquiv O K n g i) =
      SplitTorus.pointsMulEquiv g.val i := by
  rw [← pointsMulEquiv_unitsToIntegralPointsSplitTorus, integralPointsSplitTorusEquiv,
    MulEquiv.ofBijective_apply_symm_apply]

end Points

end TauCeti.IntegralModel.SmoothModel
