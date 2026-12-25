/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Chevalley

import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The root system of the pinned rational Lie algebra

This file identifies the rational root system attached to a valid Dynkin type with the Killing root
system of its pinned rational Geck Lie algebra. The identification is pinned: on simple roots it
follows the common Bourbaki numbering supplied by $`\operatorname{Fin}(\operatorname{rank}(t))`.
Unlike {name}`RootPairing.GeckConstruction.equivRootSystem`, which assumes an algebraically closed
coefficient field, this construction works over $`\mathbb{Q}` by using the rational splitting and
distinguished basis already established for the pinned Lie algebra.

Through this identification the roots of the Lie algebra, its nonzero weights, are numbered by the
root indices of {name}`TauCeti.DynkinType.simplyConnectedRootDatum`, so that root vectors, structure
constants and root subgroups can all be indexed by the one enumeration of the roots fixed there.
The general theory of normalized root-vector systems indexes its families by all weights, the zero
weight included, so the file also translates a family indexed by the root numbers into that form.

## Main declarations

* {forward}`TauCeti.DynkinType.rationalRootSystemEquiv`: the pinned equivalence from the rational
  root system to the Killing root system of the rational Lie algebra.
* {forward}`TauCeti.DynkinType.rootEquiv`: the resulting enumeration of the roots of the rational
  Lie algebra by the root indices $`\operatorname{Fin}(\operatorname{numRoots}(t))` of the pinned
  root datum.
* {forward}`TauCeti.DynkinType.rootEquiv_apply_cartanBasis` and
  {forward}`TauCeti.DynkinType.coe_rootEquiv_eq_iff`: the root numbered $`\alpha` takes the values
  of root $`\alpha` of the pinned datum on the Cartan generators, and is characterized by them.
* {forward}`TauCeti.DynkinType.rootEquiv_simpleIndex`,
  {forward}`TauCeti.DynkinType.pairingIn_rootEquiv`,
  {forward}`TauCeti.DynkinType.rootEquiv_reflectionPerm_self` and
  {forward}`TauCeti.DynkinType.rootEquiv_reflectionPerm`: the enumeration matches the numbered
  simple roots, preserves the integer Cartan pairing, and commutes with negation and with
  reflections.
* {forward}`TauCeti.DynkinType.coe_rootEquiv_eq_add`: the enumeration carries sums of roots of the
  rational root system to sums of weights.
* {forward}`TauCeti.DynkinType.coe_rootEquiv_eq_add_iff`: a weight sum of enumerated roots is an
  enumerated root exactly when the corresponding sum holds in the pinned integral datum.
* {forward}`TauCeti.DynkinType.coe_rootEquiv_add_eq_zero_iff`: two enumerated roots are opposite
  exactly when they are opposite in the pinned integral datum.
* {forward}`TauCeti.DynkinType.chainBotCoeff_rootEquiv`: at a root sum, the descending root-string
  coefficient of the Lie weights is that of the pinned integral datum.
* {forward}`TauCeti.DynkinType.extendRootFamily`: a family of vectors indexed by the root numbers,
  extended by $`0` to the weight-indexed family that {name}`TauCeti.IsSl2System` and
  {name}`TauCeti.IsChevalleySystem` take.
* {forward}`TauCeti.DynkinType.isSl2System_extendRootFamily_iff` and
  {forward}`TauCeti.DynkinType.isChevalleySystem_extendRootFamily_iff`: the two conditions read in
  the root numbering.
-/

public section

namespace TauCeti.DynkinType

open LieAlgebra LieAlgebra.IsKilling LieModule

noncomputable section

variable (t : DynkinType) (ht : t.Valid)

/-- The support equivalence between the pinned rational base and the base of the distinguished
Lie-algebra basis, following the common Bourbaki numbering. -/
private def rationalLieBaseSupportEquiv :
    (t.rationalBase ht).support ≃ (t.lieBasis ht).base.support :=
  (t.simpleSupportEquiv ht).symm.trans (t.lieBasis ht).baseSupportEquiv

private theorem cartanMatrix_rationalLieBaseSupportEquiv (i j : (t.rationalBase ht).support) :
    (t.lieBasis ht).base.cartanMatrix (t.rationalLieBaseSupportEquiv ht i)
        (t.rationalLieBaseSupportEquiv ht j) =
      (t.rationalBase ht).cartanMatrix i j := by
  let a := (t.simpleSupportEquiv ht).symm i
  let b := (t.simpleSupportEquiv ht).symm j
  have hi : t.simpleSupportEquiv ht a = i := (t.simpleSupportEquiv ht).apply_symm_apply i
  have hj : t.simpleSupportEquiv ht b = j := (t.simpleSupportEquiv ht).apply_symm_apply j
  rw [← hi, ← hj]
  simp only [rationalLieBaseSupportEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    LieAlgebra.Basis.cartanMatrix_base_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
    lieBasis_A_eq, cartanMatrix_rationalBase]

/-- *The pinned rational root system is equivalent to the Killing root system of the pinned
rational Lie algebra.* The equivalence sends each rational simple root to the root attached to
the correspondingly numbered generator of the distinguished Lie-algebra basis. -/
def rationalRootSystemEquiv :
    (t.rationalRootSystem ht).Equiv (rootSystem (t.cartanSubalgebra ht)) :=
  (t.rationalBase ht).equivOfCartanMatrixEq (t.lieBasis ht).base
    (t.rationalLieBaseSupportEquiv ht) (t.cartanMatrix_rationalLieBaseSupportEquiv ht)

/-! ## The pinned enumeration of the roots -/

/-- *The pinned enumeration of the roots of the rational Lie algebra.* The roots of
{name}`TauCeti.DynkinType.lieAlgebra` are its nonzero weights for the distinguished Cartan
subalgebra, collected in {name}`LieSubalgebra.root`. This is their bijection with the root indices
{lean}`Fin t.numRoots` of {name}`TauCeti.DynkinType.simplyConnectedRootDatum`, carried by
{name}`TauCeti.DynkinType.rationalRootSystemEquiv`; no second enumeration of the roots is
introduced. -/
def rootEquiv : Fin t.numRoots ≃ (t.cartanSubalgebra ht).root :=
  (t.rationalRootSystemEquiv ht).indexEquiv

/-- The root enumeration is the index bijection of the pinned root-system equivalence. Rewriting
with this equation makes the general {name}`RootPairing.Hom` API available for the enumeration. -/
theorem rootEquiv_eq_indexEquiv :
    t.rootEquiv ht = (t.rationalRootSystemEquiv ht).indexEquiv := (rfl)

/-- The Killing root system of the pinned rational Lie algebra has the exact Cartan integers of
{name}`TauCeti.DynkinType.simplyConnectedRootDatum` under {name}`TauCeti.DynkinType.rootEquiv`. -/
@[simp] theorem pairingIn_rootEquiv (i j : Fin t.numRoots) :
    (rootSystem (t.cartanSubalgebra ht)).pairingIn ℤ (t.rootEquiv ht i) (t.rootEquiv ht j) =
      (t.simplyConnectedRootDatum ht).pairing i j :=
  FaithfulSMul.algebraMap_injective ℤ ℚ <| by
    rw [RootPairing.algebraMap_pairingIn, rootEquiv_eq_indexEquiv,
      (t.rationalRootSystemEquiv ht).toHom.pairing, t.pairing_rationalRootSystem ht, eq_intCast]

/-- The enumeration, the index bijection of the pinned root-system equivalence, sends a
Bourbaki-numbered simple root to the simple root of the correspondingly numbered Chevalley
generator. -/
@[simp] theorem rootEquiv_simpleIndex (i : Fin t.rank) :
    t.rootEquiv ht (t.simpleIndex ht i) = (t.lieBasis ht).baseSupportEquiv i := by
  simpa only [rootEquiv, rationalRootSystemEquiv, rationalLieBaseSupportEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, coe_simpleSupportEquiv] using
    equivOfCartanMatrixEq_indexEquiv_apply (t.rationalBase ht) (t.lieBasis ht).base
      (t.rationalLieBaseSupportEquiv ht) (t.cartanMatrix_rationalLieBaseSupportEquiv ht)
      (t.simpleSupportEquiv ht i)

/-- On a Bourbaki-numbered simple root, the weight equivalence lands at the simple Killing root
of the correspondingly numbered Lie-algebra generator. -/
@[simp] theorem rationalRootSystemEquiv_weightMap_root_simpleIndex (i : Fin t.rank) :
    (t.rationalRootSystemEquiv ht).weightMap
        ((t.rationalRootSystem ht).root (t.simpleIndex ht i)) =
      (rootSystem (t.cartanSubalgebra ht)).root
        ((t.lieBasis ht).baseSupportEquiv i) := by
  calc
    _ = (rootSystem (t.cartanSubalgebra ht)).root
        ((t.rationalRootSystemEquiv ht).indexEquiv (t.simpleIndex ht i)) := by
      exact RootPairing.Hom.root_weightMap_apply _ _ (t.simpleIndex ht i)
        (t.rationalRootSystemEquiv ht).toHom
    _ = _ := congrArg _ (t.rootEquiv_simpleIndex ht i)

/-- On a standard coordinate vector, the covariant inverse coweight equivalence lands at the
simple Killing coroot of the correspondingly numbered Lie-algebra generator. -/
@[simp] theorem rationalRootSystemEquiv_coweightEquiv_symm_single (i : Fin t.rank) :
    (t.rationalRootSystemEquiv ht).coweightEquiv.symm (Pi.single i 1) =
      (rootSystem (t.cartanSubalgebra ht)).coroot
        ((t.lieBasis ht).baseSupportEquiv i) := by
  have h : (t.rationalRootSystemEquiv ht).coweightEquiv.symm
      ((t.rationalRootSystem ht).coroot (t.simpleIndex ht i)) =
      (rootSystem (t.cartanSubalgebra ht)).coroot
        ((t.lieBasis ht).baseSupportEquiv i) := by
    simpa only [rationalRootSystemEquiv, rationalLieBaseSupportEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply, coe_simpleSupportEquiv] using
      equivOfCartanMatrixEq_coweightEquiv_symm_apply_coroot (t.rationalBase ht) (t.lieBasis ht).base
        (t.rationalLieBaseSupportEquiv ht) (t.cartanMatrix_rationalLieBaseSupportEquiv ht)
        (t.simpleSupportEquiv ht i)
  simpa only [coroot_rationalRootSystem_simpleIndex] using h

/-- The {lean}`i`-th vector of the Cartan basis is the {lean}`i`-th coroot generator of the numbered
basis. -/
private theorem cartanBasis_eq_h' (i : Fin t.rank) : t.cartanBasis ht i = (t.lieBasis ht).h' i :=
  Subtype.ext (t.coe_cartanBasis ht i)

/-- Every Killing coroot has the simple-coroot coordinates of the pinned integral datum. -/
theorem coroot_rootEquiv_eq_sum (α : Fin t.numRoots) :
    ((coroot (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht)
        (t.lieAlgebra ht)) : t.cartanSubalgebra ht) : t.lieAlgebra ht) =
      ∑ i, (t.simplyConnectedRootDatum ht).coroot α i • (t.lieBasis ht).h i := by
  let E := t.rationalRootSystemEquiv ht
  have hcoroot : E.coweightEquiv.symm ((t.rationalRootSystem ht).coroot α) =
      (rootSystem (t.cartanSubalgebra ht)).coroot (t.rootEquiv ht α) := by
    apply E.coweightEquiv.injective
    rw [LinearEquiv.apply_symm_apply, RootPairing.Equiv.coweightEquiv_apply]
    simpa only [rootEquiv_eq_indexEquiv, Equiv.symm_apply_apply] using
      (RootPairing.Hom.coroot_coweightMap_apply _ _ (E.indexEquiv α) E.toHom).symm
  have hsimple (i : Fin t.rank) :
      E.coweightEquiv.symm (Pi.single i 1) = t.cartanBasis ht i := by
    rw [rationalRootSystemEquiv_coweightEquiv_symm_single, rootSystem_coroot_apply,
      (t.lieBasis ht).coroot_eq_h', cartanBasis_eq_h']
  have hexp := congrArg E.coweightEquiv.symm
    (pi_eq_sum_univ' ((t.rationalRootSystem ht).coroot α))
  rw [map_sum] at hexp
  simp only [map_smul, hsimple, coroot_rationalRootSystem] at hexp
  rw [hcoroot] at hexp
  simpa only [rootSystem_coroot_apply, Int.cast_smul_eq_zsmul ℚ,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul_of_tower, coe_cartanBasis] using
    congrArg Subtype.val hexp

/-- *The enumerated roots are the roots of the pinned root datum.* Root number {lean}`α` takes the
value $`\langle \alpha, \alpha_i^\vee \rangle` on the {lean}`i`-th Cartan generator
$`h_i = \alpha_i^\vee`, which is the {lean}`i`-th coordinate of {lean}`α` in
{name}`TauCeti.DynkinType.simplyConnectedRootDatum`, written against the fundamental weights. -/
@[simp] theorem rootEquiv_apply_cartanBasis (α : Fin t.numRoots) (i : Fin t.rank) :
    (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) (t.cartanBasis ht i) =
      (t.simplyConnectedRootDatum ht).root α i := by
  have hcoroot : coroot ((t.lieBasis ht).baseSupportEquiv i :
      Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = (t.lieBasis ht).h' i := by
    -- Mathlib states this coroot under the instance `(t.lieBasis ht).isCartanSubalgebra`; the two
    -- sides differ only in such propositional instance arguments, which `convert` identifies.
    convert (t.lieBasis ht).coroot_eq_h' i using 1
  have hpairing : (t.rationalRootSystem ht).pairing α (t.simpleIndex ht i) =
      (t.simplyConnectedRootDatum ht).root α i := by
    rw [pairing_rationalRootSystem, ← RootPairing.root_coroot'_eq_pairing,
      coroot'_simpleIndex_apply]
  have h := (t.rationalRootSystemEquiv ht).toHom.pairing (i := α) (j := t.simpleIndex ht i)
  rw [← rootEquiv_eq_indexEquiv, rootEquiv_simpleIndex, rootSystem_pairing_apply, hcoroot] at h
  exact (congrArg _ (cartanBasis_eq_h' t ht i)).trans (h.trans hpairing)

/-- *A weight is the root with a given number exactly when it takes the values of that root of the
pinned datum on the Cartan generators.* The Cartan generators are a basis of the Cartan
subalgebra, so this characterizes the enumeration completely. -/
theorem coe_rootEquiv_eq_iff {α : Fin t.numRoots}
    {χ : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)} :
    (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = χ ↔
      ∀ i, χ (t.cartanBasis ht i) = (t.simplyConnectedRootDatum ht).root α i := by
  refine ⟨fun h i => h ▸ t.rootEquiv_apply_cartanBasis ht α i, fun h => ?_⟩
  have hlin : ((t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
      t.cartanSubalgebra ht →ₗ[ℚ] ℚ) = (χ : t.cartanSubalgebra ht →ₗ[ℚ] ℚ) :=
    (t.cartanBasis ht).ext fun i => by
      simp only [Weight.toLinear_apply, rootEquiv_apply_cartanBasis, h]
  exact Weight.ext fun x => LinearMap.congr_fun hlin x

/-- *The enumeration is additive*: when root {lean}`γ` of the rational root system is the sum of
roots {lean}`α` and {lean}`β`, the root numbered {lean}`γ` of the Lie algebra is the sum of those
numbered {lean}`α` and {lean}`β`. -/
theorem coe_rootEquiv_eq_add {α β γ : Fin t.numRoots}
    (h : (t.rationalRootSystem ht).root γ =
      (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β) :
    ((t.rootEquiv ht γ : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
        t.cartanSubalgebra ht → ℚ) =
      (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) +
        (t.rootEquiv ht β : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) := by
  have hlin := congrArg (t.rationalRootSystemEquiv ht).weightMap h
  simp only [map_add, RootPairing.Hom.root_weightMap_apply, ← rootEquiv_eq_indexEquiv,
    rootSystem_root_apply] at hlin
  funext z
  exact LinearMap.congr_fun hlin z

variable {t ht}

/-- *Root sums in the root numbering.* The root numbered {lean}`γ` of the rational Lie algebra is
the sum of those numbered {lean}`α` and {lean}`β` exactly when root {lean}`γ` of the pinned integral
datum is the sum of roots {lean}`α` and {lean}`β`. -/
theorem coe_rootEquiv_eq_add_iff {α β γ : Fin t.numRoots} :
    ((t.rootEquiv ht γ : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
        t.cartanSubalgebra ht → ℚ) =
      (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) +
        (t.rootEquiv ht β : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) ↔
      (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β := by
  refine ⟨fun h => funext fun i => ?_, fun h => t.coe_rootEquiv_eq_add ht (funext fun i => ?_)⟩
  · have hi := congrFun h (t.cartanBasis ht i)
    simp only [Pi.add_apply, rootEquiv_apply_cartanBasis] at hi
    exact_mod_cast hi
  · simp [h]

/-- The Killing root system and the rational root system have the same descending root-string
coefficients along the root enumeration. -/
private theorem chainBotCoeff_rootSystem_rootEquiv (α β : Fin t.numRoots) :
    (rootSystem (t.cartanSubalgebra ht)).chainBotCoeff (t.rootEquiv ht α) (t.rootEquiv ht β) =
      (t.rationalRootSystem ht).chainBotCoeff α β := by
  simp only [rootEquiv_eq_indexEquiv]
  exact (t.rationalRootSystemEquiv ht).toHom.chainBotCoeff_indexEquiv α β

/-- The Lie-weight root string agrees with the Killing root system's, read at enumerated roots. -/
private theorem chainBotCoeff_eq_rootSystem_chainBotCoeff {α β : Fin t.numRoots}
    (hlin : LinearIndependent ℚ ![(rootSystem (t.cartanSubalgebra ht)).root (t.rootEquiv ht α),
      (rootSystem (t.cartanSubalgebra ht)).root (t.rootEquiv ht β)]) :
    chainBotCoeff ((t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
        t.cartanSubalgebra ht → ℚ)
      (t.rootEquiv ht β : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) =
      (rootSystem (t.cartanSubalgebra ht)).chainBotCoeff (t.rootEquiv ht α) (t.rootEquiv ht β) :=
  (rootSystem_chainCoeffs_eq
    (a := (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)))
    (b := (t.rootEquiv ht β : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)))
    (by simpa only [rootSystem_root_apply] using hlin)).2.symm

/-- *Root strings in the root numbering.* If $`\alpha + \beta` is a root of the pinned integral
datum, the number of times the Lie weight numbered {lean}`α` can be subtracted from the one numbered
{lean}`β` and remain a weight is the descending root-string coefficient
$`\operatorname{chainBotCoeff}(\alpha, \beta)` of the datum. -/
theorem chainBotCoeff_rootEquiv {α β : Fin t.numRoots}
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
      Set.range (t.simplyConnectedRootDatum ht).root) :
    chainBotCoeff ((t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
        t.cartanSubalgebra ht → ℚ)
      (t.rootEquiv ht β : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) =
      (t.simplyConnectedRootDatum ht).chainBotCoeff α β := by
  obtain ⟨γ, hγ⟩ := h
  -- The two roots are independent because their sum is a root of the reduced Killing system.
  have hlin : LinearIndependent ℚ ![(rootSystem (t.cartanSubalgebra ht)).root (t.rootEquiv ht α),
      (rootSystem (t.cartanSubalgebra ht)).root (t.rootEquiv ht β)] := by
    refine (rootSystem (t.cartanSubalgebra ht)).linearIndependent_of_add_mem_range_root'
      ⟨t.rootEquiv ht γ, ?_⟩
    ext x
    simpa only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply,
      Pi.add_apply] using congrFun (coe_rootEquiv_eq_add_iff.2 hγ) x
  exact (chainBotCoeff_eq_rootSystem_chainBotCoeff hlin).trans
    ((chainBotCoeff_rootSystem_rootEquiv α β).trans (chainBotCoeff_rationalRootSystem t ht α β))

variable (t ht)

/-- *The enumeration commutes with negation*: the root indexed by the reflection of {lean}`α` in
itself, which is the index of $`-\alpha` in the pinned datum, is the negative of the root indexed by
{lean}`α`. -/
@[simp] theorem rootEquiv_reflectionPerm_self (α : Fin t.numRoots) :
    t.rootEquiv ht ((t.simplyConnectedRootDatum ht).reflectionPerm α α) = -t.rootEquiv ht α := by
  rw [← reflectionPerm_rationalRootSystem]
  exact ((t.rationalRootSystemEquiv ht).toHom.indexEquiv_reflectionPerm α α).trans
    (rootSystem_reflectionPerm_self_eq_neg _)

/-- *The enumeration commutes with reflections*: the root numbered by the reflection of {lean}`β` in
{lean}`α` in the pinned datum is the reflection, in the Killing root system, of the root numbered
{lean}`β` in the root numbered {lean}`α`. -/
theorem rootEquiv_reflectionPerm (α β : Fin t.numRoots) :
    t.rootEquiv ht ((t.simplyConnectedRootDatum ht).reflectionPerm α β) =
      (rootSystem (t.cartanSubalgebra ht)).reflectionPerm (t.rootEquiv ht α)
        (t.rootEquiv ht β) := by
  rw [← reflectionPerm_rationalRootSystem]
  exact (t.rationalRootSystemEquiv ht).toHom.indexEquiv_reflectionPerm α β

variable {t ht} in
/-- *Opposite roots in the root numbering.* The weights numbered {lean}`α` and {lean}`β` of the
rational Lie algebra sum to zero exactly when roots {lean}`α` and {lean}`β` of the pinned integral
datum do. -/
theorem coe_rootEquiv_add_eq_zero_iff {α β : Fin t.numRoots} :
    ((t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
        t.cartanSubalgebra ht → ℚ) +
        (t.rootEquiv ht β : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = 0 ↔
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · have hi := congrFun h (t.cartanBasis ht i)
    simp only [Pi.add_apply, Pi.zero_apply, rootEquiv_apply_cartanBasis] at hi
    simp only [Pi.add_apply, Pi.zero_apply]
    exact_mod_cast hi
  · -- The root `β` is `-α`, numbered by the reflection of `α` in itself.
    obtain rfl : β = (t.simplyConnectedRootDatum ht).reflectionPerm α α :=
      (t.simplyConnectedRootDatum ht).root.injective <| by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        exact eq_neg_of_add_eq_zero_right h
    rw [rootEquiv_reflectionPerm_self, IsKilling.val_neg_root]
    funext x
    simp

/-- The numbered raising generator $`e_i` is a root vector for the enumerated simple root
$`\alpha_i`. -/
theorem lieBasis_e_mem_rootSpace_rootEquiv (i : Fin t.rank) :
    (t.lieBasis ht).e i ∈ rootSpace (t.cartanSubalgebra ht)
      (t.rootEquiv ht (t.simpleIndex ht i) :
        Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) := by
  rw [rootEquiv_simpleIndex]
  exact lieBasis_e_mem_rootSpace (t.lieBasis ht) i

/-- The numbered lowering generator $`f_i` is a root vector for the negative of the enumerated
simple root $`\alpha_i`. -/
theorem lieBasis_f_mem_rootSpace_rootEquiv (i : Fin t.rank) :
    (t.lieBasis ht).f i ∈ rootSpace (t.cartanSubalgebra ht)
      (-(t.rootEquiv ht (t.simpleIndex ht i) :
        Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))) := by
  rw [rootEquiv_simpleIndex]
  exact lieBasis_f_mem_rootSpace (t.lieBasis ht) i

/-- Every root of the rational Lie algebra is enumerated. -/
theorem exists_coe_rootEquiv_eq {χ : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)}
    (hχ : χ.IsNonZero) :
    ∃ α, (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = χ :=
  ⟨(t.rootEquiv ht).symm ⟨χ, by simpa using hχ⟩, by simp⟩

/-! ## Root-indexed families of root vectors

{name}`TauCeti.IsSl2System` and {name}`TauCeti.IsChevalleySystem` are stated for families indexed by
all weights of the Cartan subalgebra, including the zero weight, where they ask for the value $`0`.
A family indexed by the pinned root numbering is turned into such a family by
{forward}`TauCeti.DynkinType.extendRootFamily`, and the two conditions are restated in that
numbering. -/

variable {t ht}

/-- *The weight-indexed family of a root-indexed family.* It takes the value $`x \alpha` at the root
numbered $`\alpha` and the value $`0` at the zero weight, which is the value
{name}`TauCeti.IsSl2System` prescribes there. -/
def extendRootFamily (x : Fin t.numRoots → t.lieAlgebra ht) :
    Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht) → t.lieAlgebra ht :=
  Function.extend
    (fun α => (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))) x 0

/-- The extended family takes the value {lean}`x α` at the root numbered {lean}`α`. -/
@[simp] theorem extendRootFamily_rootEquiv (x : Fin t.numRoots → t.lieAlgebra ht)
    (α : Fin t.numRoots) :
    extendRootFamily x (t.rootEquiv ht α) = x α :=
  (Subtype.val_injective.comp (t.rootEquiv ht).injective).extend_apply x 0 α

/-- The extended family takes the value {lean}`x (-α)` at the negative of the root numbered
{lean}`α`, where $`-\alpha` is numbered by the reflection of {lean}`α` in itself. -/
@[simp] theorem extendRootFamily_neg_rootEquiv (x : Fin t.numRoots → t.lieAlgebra ht)
    (α : Fin t.numRoots) :
    extendRootFamily x (-(t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))) =
      x ((t.simplyConnectedRootDatum ht).reflectionPerm α α) := by
  rw [← val_neg_root, ← rootEquiv_reflectionPerm_self, extendRootFamily_rootEquiv]

/-- The extended family vanishes at the zero weight. -/
@[simp] theorem extendRootFamily_of_isZero (x : Fin t.numRoots → t.lieAlgebra ht)
    {χ : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)} (hχ : χ.IsZero) :
    extendRootFamily x χ = 0 := by
  refine Function.extend_apply' _ _ _ fun ⟨α, hα⟩ => ?_
  exact LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht α) (hα ▸ hχ)

/-- A weight-indexed family vanishing at the zero weight is the extension of its restriction to
the enumerated roots. -/
theorem extendRootFamily_restrict
    {y : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht) → t.lieAlgebra ht}
    (hy : ∀ χ, χ.IsZero → y χ = 0) :
    extendRootFamily (fun α => y (t.rootEquiv ht α)) = y := by
  funext χ
  by_cases hχ : χ.IsNonZero
  · obtain ⟨α, rfl⟩ := t.exists_coe_rootEquiv_eq ht hχ
    exact extendRootFamily_rootEquiv _ α
  · have hχ' : χ.IsZero := not_not.mp hχ
    rw [extendRootFamily_of_isZero _ hχ', hy χ hχ']

/-- *The $`sl_2` normalization in the root numbering.* The extension of a root-indexed family is a
{name}`TauCeti.IsSl2System` exactly when each $`x \alpha` lies in the root space of the root
numbered $`\alpha` and $`[x(\alpha), x(-\alpha)]` is the coroot of that root. -/
theorem isSl2System_extendRootFamily_iff (x : Fin t.numRoots → t.lieAlgebra ht) :
    IsSl2System (extendRootFamily x) ↔
      (∀ α, x α ∈ rootSpace (t.cartanSubalgebra ht)
        (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))) ∧
      ∀ α, ⁅x α, x ((t.simplyConnectedRootDatum ht).reflectionPerm α α)⁆ =
        ((coroot (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
          t.cartanSubalgebra ht) : t.lieAlgebra ht) := by
  refine ⟨fun hx => ⟨fun α => ?_, fun α => ?_⟩, fun ⟨hmem, hlie⟩ => ⟨fun χ => ?_, fun χ hχ => ?_,
    fun χ hχ => extendRootFamily_of_isZero x hχ⟩⟩
  · simpa using hx.mem_rootSpace (t.rootEquiv ht α)
  · simpa using hx.lie_neg (t.rootEquiv ht α) (LieSubalgebra.isNonZero_coe_root _)
  · by_cases hχ : χ.IsNonZero
    · obtain ⟨α, rfl⟩ := t.exists_coe_rootEquiv_eq ht hχ
      simpa using hmem α
    · rw [extendRootFamily_of_isZero x (not_not.mp hχ)]
      exact zero_mem _
  · obtain ⟨α, rfl⟩ := t.exists_coe_rootEquiv_eq ht hχ
    simpa using hlie α

/-- *Chevalley systems in the root numbering.* The extension of a root-indexed family is a
{name}`TauCeti.IsChevalleySystem` for {lean}`ω` exactly when it is normalized and
$`\omega(x(\alpha)) = -x(-\alpha)` for every root number $`\alpha`. -/
theorem isChevalleySystem_extendRootFamily_iff (ω : t.lieAlgebra ht ≃ₗ⁅ℚ⁆ t.lieAlgebra ht)
    (x : Fin t.numRoots → t.lieAlgebra ht) :
    IsChevalleySystem ω (extendRootFamily x) ↔
      IsSl2System (extendRootFamily x) ∧
        ∀ α, ω (x α) = -x ((t.simplyConnectedRootDatum ht).reflectionPerm α α) := by
  refine ⟨fun hx => ⟨hx.toIsSl2System, fun α => ?_⟩, fun ⟨hs, hω⟩ => ⟨hs, fun χ => ?_⟩⟩
  · simpa using hx.map_root (t.rootEquiv ht α)
  · by_cases hχ : χ.IsNonZero
    · obtain ⟨α, rfl⟩ := t.exists_coe_rootEquiv_eq ht hχ
      simpa using hω α
    · have hχ' : χ.IsZero := not_not.mp hχ
      rw [extendRootFamily_of_isZero x hχ', extendRootFamily_of_isZero x
        (Weight.isZero_neg.mpr hχ'), map_zero, neg_zero]

end


end TauCeti.DynkinType
