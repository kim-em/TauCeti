/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice
public import TauCeti.RepresentationTheory.FDRep.Prod
public import TauCeti.RepresentationTheory.Subrepresentation
public import Mathlib.RepresentationTheory.FinGroupCharZero
import scripts.DocRoles

set_option doc.verso true

/-!
# The decomposition map

Let $`O` be a discrete valuation ring with fraction field $`K` of characteristic zero and residue
field $`k`, and let $`G` be a finite group. Every finite-dimensional representation of $`G` over
$`K` contains a $`G`-stable full $`O`-lattice
({name}`TauCeti.exists_isFullLattice_subrepresentation`), and the class in $`G_0(k[G])` of the
reduction of such a lattice does not depend on the lattice
({name}`TauCeti.reductionK0_residueField_eq_of_isFullLattice`). Because $`K` has characteristic
zero, every short exact sequence of $`K[G]`-modules splits, so reduction of stable lattices is
additive on short exact sequences; it therefore descends to a homomorphism

{forward}`TauCeti.decompositionMap` : $`G_0(K[G]) \to_{+} G_0(k[G])`,

the *decomposition map* of modular representation theory, sending the class of a
representation to the class of the reduction of any of its $`G`-stable full $`O`-lattices
({forward}`TauCeti.decompositionMap_of`).

## Main definitions

* {forward}`FDRep.reductionK0`: the reduction class of a finite-dimensional representation over
  $`K`, computed from a chosen stable full lattice ({name}`Representation.stableLattice`, in
  {module}`TauCeti.RepresentationTheory.Lattice`).
* {forward}`TauCeti.decompositionMap`: the decomposition map (an additive group homomorphism from
  $`G_0(K[G])` to $`G_0(k[G])`).

## Main results

* {name}`TauCeti.reductionK0_prod`: the reduction class of a product of representations is
  the sum of the reduction classes (in
  {module}`TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Reduction`).
* {name}`TauCeti.reductionK0_eq_of_equiv_of_isFullLattice`: stable full lattices in
  equivalent representations over $`K` have the same reduction class (in
  {module}`TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice`).
* {forward}`FDRep.reductionK0_eq_of_isFullLattice`: the reduction class of a representation is the
  reduction class of any of its stable full lattices.
* {forward}`TauCeti.decompositionMap_of`: the decomposition map sends the class of a representation
  to the reduction class of any of its stable full lattices, for an unbundled representation
  with an independent $`O`-module structure on its carrier.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2.
* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge University Press (2016),
  §9.4.
-/

public section

open CategoryTheory Limits TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]

/-! ### The $`O`-module structure on a representation over $`K`

The carrier of $`V` in {name}`FDRep` $`K` $`G` is given the $`O`-module structure
{name}`Module.restrictScalars` and scalar tower {name}`IsScalarTower.restrictScalars`, each applied
to $`O`, $`K` and $`V`, supplied locally at the specializations below. -/

section ReductionClass

variable {G : Type u} [Monoid G] [Finite G]

/-! ### The reduction class of a finite-dimensional representation -/

/-- The reduction class of the chosen stable lattice of a finite-dimensional representation.
The {lean}`O`-module structure on the carrier is the restriction-of-scalars structure
{lean}`Module.restrictScalars O K V`, supplied locally. -/
noncomputable def _root_.FDRep.reductionK0 (V : FDRep K G) :
    ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  letI := Module.restrictScalars O K V
  letI := IsScalarTower.restrictScalars O K V
  letI : Module.Finite O
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  TauCeti.reductionK0 (IsLocalRing.ResidueField O)
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toRepresentation

omit [CharZero K] in
/-- *The reduction class of a representation is the reduction class of any stable full lattice in
it.* For a finite-dimensional representation {lean}`V` of {lean}`G` over {lean}`K` and any
{lean}`G`-stable full {lean}`O`-lattice {lean}`L` in {lean}`V.ρ` — taken with respect to the
restriction-of-scalars structure {lean}`Module.restrictScalars O K V` — the reduction class
{lean}`FDRep.reductionK0 (O := O) (K := K) (G := G) V` is the reduction class of {lean}`L`. -/
theorem _root_.FDRep.reductionK0_eq_of_isFullLattice (V : FDRep K G) :
    letI := Module.restrictScalars O K V
    letI := IsScalarTower.restrictScalars O K V
    ∀ (L : Subrepresentation (Representation.restrictScalars O V.ρ))
      [L.toSubmodule.IsFullLattice K],
      FDRep.reductionK0 (O := O) (K := K) (G := G) V =
        letI : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
        TauCeti.reductionK0 (IsLocalRing.ResidueField O) L.toRepresentation := by
  intro L _
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ) L
    (Representation.Equiv.refl _)

omit [CharZero K] in
/-- Isomorphic finite-dimensional representations have the same reduction class: the
reduction of the chosen stable lattice does not depend on the representation within its
isomorphism class. -/
theorem _root_.FDRep.reductionK0_eq_of_iso {V W : FDRep K G} (e : V ≅ W) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) V =
      FDRep.reductionK0 (O := O) (K := K) (G := G) W := by
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  let := Module.restrictScalars O K W
  let := IsScalarTower.restrictScalars O K W
  rw [FDRep.reductionK0_eq_of_isFullLattice V
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ),
    FDRep.reductionK0_eq_of_isFullLattice W
      (Representation.stableLattice (O := O) (K := K) (G := G) W.ρ)]
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ)
    (Representation.stableLattice (O := O) (K := K) (G := G) W.ρ) (FDRep.isoToEquiv e)

omit [CharZero K] in
/-- The reduction class of a biproduct is the sum of the reduction classes of the
factors. -/
theorem _root_.FDRep.reductionK0_biprod (X Y : FDRep K G) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) (X ⊞ Y) =
      FDRep.reductionK0 (O := O) (K := K) (G := G) X +
        FDRep.reductionK0 (O := O) (K := K) (G := G) Y := by
  let := Module.restrictScalars O K X
  let := IsScalarTower.restrictScalars O K X
  let := Module.restrictScalars O K Y
  let := IsScalarTower.restrictScalars O K Y
  let := Module.restrictScalars O K ↥(X ⊞ Y)
  let := IsScalarTower.restrictScalars O K ↥(X ⊞ Y)
  rw [FDRep.reductionK0_eq_of_isFullLattice (X ⊞ Y)
      (Representation.stableLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ),
    FDRep.reductionK0_eq_of_isFullLattice X
      (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ),
    FDRep.reductionK0_eq_of_isFullLattice Y
      (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)]
  -- The three reduction classes are rewritten to stable lattices above; the
  -- product lattice is transported along `Representation.restrictScalars_prod`,
  -- and `reductionK0_prod_subrepresentation` concludes.
  let M : Subrepresentation
      (Representation.restrictScalars O (Representation.prod X.ρ Y.ρ)) :=
    { toSubmodule := ((Representation.stableLattice (O := O) (K := K) (G := G)
        X.ρ).prod (Representation.stableLattice (O := O) (K := K) (G := G)
        Y.ρ)).toSubmodule
      apply_mem_toSubmodule := fun g _ hv ↦ by
        simpa [Representation.restrictScalars_apply] using
          ((Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).prod
            (Representation.stableLattice (O := O) (K := K) (G := G)
            Y.ρ)).apply_mem_toSubmodule g hv }
  let : M.toSubmodule.IsFullLattice K :=
    Subrepresentation.isFullLattice_prod
      (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ)
      (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)
  let : Module.Finite O ↥M.toSubmodule := Submodule.IsLattice.finite K _
  let : Module.Finite O
      ↥(Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  let : Module.Finite O
      ↥(Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  have e0 : Representation.Equiv M.toRepresentation
      ((Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).prod
        (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)).toRepresentation :=
    { toLinearEquiv := LinearEquiv.refl O ↥M.toSubmodule
      isIntertwining' := fun g ↦ by
        ext v <;> simp [Representation.restrictScalars_prod,
          Subrepresentation.coe_toRepresentation_apply,
          Representation.restrictScalars_apply] }
  refine (reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ) M
    (FDRep.biprodEquivProd X Y)).trans ?_
  refine (reductionK0_congr (IsLocalRing.ResidueField O) e0).trans ?_
  exact reductionK0_prod_subrepresentation (IsLocalRing.ResidueField O)
    (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ)
    (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)

end ReductionClass

section WithGroup

variable {G : Type u} [Group G] [Finite G]

/-! ### The decomposition map -/

/-- Reduction of stable lattices is additive on short exact sequences of
finite-dimensional representations over {lean}`K`: such a sequence splits, since {lean}`K` has
characteristic zero, so the middle term is a biproduct of the outer terms. -/
theorem _root_.FDRep.reductionK0_X₂_eq_add_of_conflation {S : ShortComplex (FDRep K G)}
    (hS : (ExactStructure.abelian (FDRep K G)).Conflation S) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) S.X₂ =
      FDRep.reductionK0 (O := O) (K := K) (G := G) S.X₁ +
        FDRep.reductionK0 (O := O) (K := K) (G := G) S.X₃ := by
  have hSE : S.ShortExact := (ExactStructure.abelian_conflation _).mp hS
  have : NeZero (Nat.card G : K) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
  have e : S.X₂ ≅ S.X₁ ⊞ S.X₃ := hSE.splittingOfProjective.isoBinaryBiproduct
  rw [FDRep.reductionK0_eq_of_iso e, FDRep.reductionK0_biprod]

/-- *The decomposition map* (an additive group homomorphism from $`G_0(K[G])` to $`G_0(k[G])`): the
class of a finite-dimensional representation of {lean}`G` over {lean}`K` is sent to the class in
$`G_0(k[G])` of the reduction of any {lean}`G`-stable full {lean}`O`-lattice in it. -/
noncomputable def decompositionMap :
    ExactK0 (finiteModulesExactStructure K[G]) →+
      ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  liftFDRepK0 FDRep.reductionK0
    (fun {S} hS ↦ FDRep.reductionK0_X₂_eq_add_of_conflation
      ((ExactStructure.abelian_conflation S).mpr hS))

/-- *The decomposition map on the class of a representation, in simp normal form.* The
decomposition map sends the class of a finite-dimensional representation {lean}`V` to the
reduction class of {lean}`V`, with the class of {lean}`V` written as the class of its associated
group-algebra module {lean}`Representation.asModule V.ρ` — the form that the simp lemma
{name}`fdRepK0RingEquiv_of` rewrites {lean}`fdRepK0RingEquiv K G (ExactK0.of V)` to. -/
@[simp]
theorem decompositionMap_of_fdRep (V : FDRep K G) :
    decompositionMap (O := O) (K := K) (G := G)
        (ExactK0.of (FGModuleCat.of K[G] (Representation.asModule V.ρ))) =
      FDRep.reductionK0 (O := O) (K := K) (G := G) V :=
  liftFDRepK0_of _ _ V

/-- *The decomposition map on a representation class.* For a finite-dimensional representation
{lean}`ρ` of {lean}`G` over {lean}`K` and any {lean}`G`-stable full {lean}`O`-lattice {lean}`L` in
it, the decomposition map sends the class of {lean}`ρ` to the reduction class of {lean}`L`. The
representation is unbundled, with its {lean}`O`-module structure and scalar tower as independent
instance arguments, matching {name}`TauCeti.reductionK0_residueField_eq_of_isFullLattice`: the
statement therefore applies to representations whose carrier already carries an {lean}`O`-module
structure (for example {lean}`K` itself via {name}`Algebra.toModule`, or a tensor product via
{name}`TensorProduct.leftModule`). -/
theorem decompositionMap_of {V : Type u} [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [FiniteDimensional K V] (ρ : Representation K G V)
    (L : Subrepresentation (ρ.restrictScalars O)) [L.toSubmodule.IsFullLattice K] :
    decompositionMap (O := O) (K := K) (G := G)
        (ExactK0.of (FGModuleCat.of K[G] (Representation.asModule ρ))) =
      letI : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
      reductionK0 (IsLocalRing.ResidueField O) L.toRepresentation := by
  let := Module.restrictScalars O K (FDRep.ofShrink ρ)
  let := IsScalarTower.restrictScalars O K (FDRep.ofShrink ρ)
  have hLHS : ExactK0.of (FGModuleCat.of K[G] (Representation.asModule ρ)) =
      fdRepK0RingEquiv K G (ExactK0.of (FDRep.ofShrink ρ)) := by
    rw [fdRepK0RingEquiv_of]
    exact (ExactK0.of_congr (LinearEquiv.toFGModuleCatIso (R := K[G])
      (Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv ρ)))).symm
  rw [hLHS, fdRepK0RingEquiv_of, decompositionMap_of_fdRep,
    FDRep.reductionK0_eq_of_isFullLattice (FDRep.ofShrink ρ)
      (Representation.stableLattice (O := O) (K := K) (G := G) (FDRep.ofShrink ρ).ρ)]
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) (FDRep.ofShrink ρ).ρ) L
    (FDRep.ofShrinkEquiv ρ)

end WithGroup

end TauCeti
