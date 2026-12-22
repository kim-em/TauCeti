/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# A full lattice as an integral form of its ambient space

Let $`L` be a $`\mathbb{Z}`-lattice in a finite-dimensional vector space $`E` over a normed ordered
field $`K`, that is, a discrete subgroup spanning $`E`. Every $`\mathbb{Z}`-basis of $`L` is a
$`K`-basis of $`E` ({name}`Module.Basis.ofZLatticeBasis`), so $`E` is the base change
$`K \otimes_{\mathbb{Z}} L` through the inclusion of $`L`. This is the analogue, for a normed field
such as $`\mathbb{R}` in place of the field of fractions $`\mathbb{Q}`, of
{name (scope := "TauCeti.Algebra.Module.Lattice")}`Submodule.isBaseChange_subtype`.

In this form a lattice can be fed to statements about integral forms of a representation, such as
the comparison of the Herbrand quotients of two Galois-stable lattices in one real representation
({name (scope := "TauCeti.RepresentationTheory.Homological.TateCohomology.Lattice")}`TauCeti.TateCohomology.herbrandQuotient_eq_of_isBaseChange`).

## Main results

* {forward}`ZLattice.isBaseChange_subtype`: the inclusion of a full $`\mathbb{Z}`-lattice exhibits
  the ambient space as its base change to $`K`.
* {forward}`TauCeti.ZLattice.baseChangeEquiv`: the resulting identification
  $`K \otimes_{\mathbb{Z}} L \simeq E`, $`r \otimes x \mapsto r \cdot x`.
* {forward}`TauCeti.ZLattice.baseChangeEquiv_baseChange_restrict`: this identification is natural in
  $`K`-linear maps $`f : E \to E'` with $`f(L) \subseteq L'`.
-/

public section

open Module TensorProduct

namespace ZLattice

variable (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
  [HasSolidNorm K] [FloorRing K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [ProperSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L]

/-- *A full lattice is an integral form of its ambient space*: the inclusion of a discrete
$`\mathbb{Z}`-submodule {lean}`L` spanning {lean}`E` over {lean}`K` exhibits {lean}`E` as the base
change $`K \otimes_{\mathbb{Z}} L`. -/
theorem isBaseChange_subtype : IsBaseChange K L.subtype := by
  have := ZLattice.module_free K L
  -- `L.subtype` carries a `ℤ`-basis `b` of `L` to the `K`-basis `b.ofZLatticeBasis K L` of `E`
  let b := Free.chooseBasis ℤ L
  exact b.isBaseChange_of_map_basis (b.ofZLatticeBasis K L) L.subtype
    fun i ↦ (b.ofZLatticeBasis_apply K L i).symm

end ZLattice

namespace TauCeti.ZLattice

variable (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
  [HasSolidNorm K] [FloorRing K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [ProperSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L]

/-- The base change $`K \otimes_{\mathbb{Z}} L` of a full lattice $`L \subseteq E` is identified
with {lean}`E`, by $`r \otimes x \mapsto r \cdot x`. -/
noncomputable def baseChangeEquiv : K ⊗[ℤ] L ≃ₗ[K] E :=
  (_root_.ZLattice.isBaseChange_subtype K L).equiv

/-- The identification sends a pure tensor $`r \otimes x` to $`r \cdot x`. -/
@[simp]
theorem baseChangeEquiv_tmul (r : K) (x : L) :
    baseChangeEquiv K L (r ⊗ₜ x) = r • (x : E) :=
  (_root_.ZLattice.isBaseChange_subtype K L).equiv_tmul r x

/-- A lattice vector {lean}`x` corresponds to $`1 \otimes x` in the base change. -/
@[simp]
theorem baseChangeEquiv_symm_coe (x : L) :
    (baseChangeEquiv K L).symm x = 1 ⊗ₜ x :=
  (_root_.ZLattice.isBaseChange_subtype K L).equiv_symm_apply x

variable {K L} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace K E'] [FiniteDimensional K E']
  [ProperSpace E'] {L' : Submodule ℤ E'} [DiscreteTopology L'] [IsZLattice K L']

/-- *Naturality of {name}`baseChangeEquiv`*: for a {lean}`K`-linear map $`f : E \to E'` carrying
{lean}`L` into {lean}`L'`, the base change of its restriction $`L \to L'` corresponds to {lean}`f`
under the identifications $`K \otimes_{\mathbb{Z}} L \simeq E` and
$`K \otimes_{\mathbb{Z}} L' \simeq E'`. -/
@[simp]
theorem baseChangeEquiv_baseChange_restrict (f : E →ₗ[K] E')
    (hf : ∀ x ∈ L, f.restrictScalars ℤ x ∈ L') (x : K ⊗[ℤ] L) :
    baseChangeEquiv K L' (LinearMap.baseChange K ((f.restrictScalars ℤ).restrict hf) x) =
      f (baseChangeEquiv K L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp
  | add x y hx hy => simp [hx, hy]

end TauCeti.ZLattice
