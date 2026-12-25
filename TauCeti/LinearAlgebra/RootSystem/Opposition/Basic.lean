/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
import scripts.DocRoles

set_option doc.verso true

/-!
# The opposition involution of a base

The longest element $`w_0` of a finite Weyl group exchanges the positive and the negative roots, so
$`\alpha \mapsto -w_0 \alpha` permutes the positive roots. This file proves that it permutes the
*simple* roots: it is an involution of the base, the *opposition involution*
{forward}`TauCeti.opposition`.

The proof is the classical one. A simple root is exactly a positive root that is not the sum of two
positive roots — that is {name}`TauCeti.mem_support_iff_isPos_and_forall_ne_add`, proved in
{module}`TauCeti.LinearAlgebra.RootSystem.Positive` — and $`\alpha \mapsto -w_0 \alpha` is an
additive bijection of the positive roots, so it preserves that description.

Restricting $`-w_0` to the base is what lets a condition imposed on the values of the _simple_
coroot functionals be transported along it. Its companion
{module}`TauCeti.LinearAlgebra.RootSystem.LongestElement` already transports one such condition:
{name}`TauCeti.neg_smul_mem_dominantChamber_longestElement` says $`-(w_0 \cdot x)` is dominant
whenever $`x` is, and that argument needs only that $`-w_0` carries positive roots to positive
roots. Integrality is the condition that needs the restriction to the base itself.
{name (scope := "TauCeti.Algebra.Lie.HighestWeight.Basic")}`TauCeti.IsDominantIntegral` in
{module -checked}`TauCeti.Algebra.Lie.HighestWeight.Basic` is such a condition —
$`\forall i \in \operatorname{support}(b),\ \exists n \in \mathbb{N},\ \operatorname{lam}(\operatorname{coroot}(i)) = (n : K)`
— and transporting it along $`-w_0` asks for the natural value of $`\operatorname{lam}` at the
_simple_ index $`\operatorname{opposition}(i)`, so it needs exactly
{forward}`TauCeti.opposition_mem_support` and {forward}`TauCeti.coroot'_opposition`. That transport
is
{name (scope := "TauCeti.Algebra.Lie.HighestWeight.LowestWeight")}`TauCeti.IsDominantIntegral.neg_longestElement_smul`
in {module -checked}`TauCeti.Algebra.Lie.HighestWeight.LowestWeight`; the statements here involve
root pairings alone.

## Main definitions

* {forward}`TauCeti.opposition` is the opposition involution $`i \mapsto -w_0 i` on root indices.
* {forward}`TauCeti.oppositionPerm` is the permutation of the base that it induces.

## Main results

* {forward}`TauCeti.root_opposition`, {forward}`TauCeti.coroot'_opposition` and
  {forward}`TauCeti.opposition_involutive`: the opposition map is an involution of the root indices
  realising $`\alpha \mapsto -w_0 \alpha` on roots, and negating the longest-element translate on
  the coroot functionals.
* {forward}`RootPairing.coroot_opposition`: the coroot of $`\operatorname{opposition}(i)` is $`-w_0`
  applied to the coroot of $`i`.
* {forward}`RootPairing.pairing_opposition` and {forward}`RootPairing.pairingIn_opposition`: the
  opposition involution preserves the root pairings, also when they are valued in a coefficient
  subring.
* {forward}`RootPairing.cartanMatrix_oppositionPerm` and
  {forward}`RootPairing.oppositionPerm_mem_matrixSymmetryGroup`: the opposition involution preserves
  the Cartan matrix, with its orientation, so it is a symmetry of the Cartan matrix.
* {forward}`TauCeti.opposition_mem_support`: *the opposition involution permutes the simple roots.*
* {forward}`TauCeti.neg_smul_mem_posRootCone_longestElement`: *$`-w_0` preserves the positive root
  cone*, the consequence of that permutation for nonnegative combinations of the simple roots;
  {forward}`TauCeti.neg_smul_mem_posRootCone_longestElement_iff` is the resulting {tactic}`simp`
  normalisation, $`-w_0` being an involution.
* {forward}`TauCeti.neg_longestElement_smul_eq_self_iff`: when the coroots span, a weight is fixed
  by $`-w_0` exactly when its simple-coroot coordinates are constant on the orbits of the opposition
  involution.

## Implementation notes

{forward}`TauCeti.opposition` is defined on all of $`\iota`, not on the subtype
$`\uparrow \operatorname{support}(b)`, so that it composes with the permutation action of the Weyl
group without coercions; {forward}`TauCeti.oppositionPerm` is its restriction to the base. The
definition spells root negation as {name}`RootPairing.reflectionPerm` of $`P` at $`i` applied to
$`i` rather than through Mathlib's {name}`RootPairing.indexNeg`, since the latter is not a global
instance and would have to be introduced by a {tactic}`let` at every use site.
{forward}`TauCeti.oppositionPerm` is the {name}`Equiv.Perm.subtypePerm` of the ambient
{name}`Function.Involutive.toPerm`; its membership hypothesis is rewritten along
{name}`Function.Involutive.coe_toPerm` instead of being supplied directly, because
{forward}`TauCeti.opposition` is not {attr}`@[expose]` and the term is then not type-correct at
reducible transparency, which blocks {tactic}`rw` and {tactic}`simp` on
{forward}`TauCeti.coe_oppositionPerm`.

## References

The argument is the one in J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, GTM 9, Ch. III, §10.3 and §13.1, and in N. Bourbaki, _Groupes et algèbres de Lie_,
Ch. VI, §1.6.
-/

public section

namespace TauCeti

open Function

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-! ### The opposition involution -/

section Opposition

variable [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- *The opposition involution* of a base: the map $`i \mapsto -w_0 i` on root indices, where $`w_0`
is the longest element of the Weyl group. On root vectors it is $`\alpha \mapsto -w_0 \alpha`, so it
permutes the positive roots; {forward}`TauCeti.opposition_mem_support` says that it permutes the
simple roots. -/
noncomputable def opposition (i : ι) : ι :=
  P.reflectionPerm (P.weylGroupToPerm (longestElement P b) i)
    (P.weylGroupToPerm (longestElement P b) i)

/-- *The opposition involution negates the longest-element translate of a root.* -/
@[simp]
theorem root_opposition (i : ι) :
    P.root (opposition P b i) = -(longestElement P b • P.root i) := by
  rw [opposition, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, RootPairing.weylGroup_apply_root]

/-- *The opposition involution negates the coroot functional along the longest element.* This is the
coroot-side companion of {name}`TauCeti.root_opposition`: dominance is a condition on the values of
the simple coroot functionals, so this is the form in which the involution is applied to weights.
Like its siblings {name}`RootPairing.coroot'_smul` and
{name}`RootPairing.coroot'_weylGroupToPerm_smul` it is stated pointwise and tagged
{attr}`@[grind =]` rather than {attr}`@[simp]`, since {name}`RootPairing.coroot'` of $`P` at $`j`,
evaluated at $`x` is not in simp-normal form: {tactic}`simp` rewrites it to
$`\operatorname{toLinearMap}_P(x)(\operatorname{coroot}_P(j))` by {name}`LinearMap.flip_apply`. -/
@[grind =]
theorem coroot'_opposition (i : ι) (x : M) :
    P.coroot' (opposition P b i) x = -P.coroot' i (longestElement P b • x) := by
  rw [opposition, RootPairing.coroot'_reflectionPerm_self, coroot'_smul_longestElement,
    LinearMap.neg_apply]

variable {P b} in
/-- *The opposition involution preserves positivity.* -/
theorem isPos_opposition {i : ι} (hi : b.IsPos i) : b.IsPos (opposition P b i) := by
  -- The longest element sends a positive root to a negative root, and negating a negative root
  -- gives a positive one.
  let := P.indexNeg
  rw [opposition, ← RootPairing.indexNeg_neg,
    RootPairing.Base.IsPos.neg_iff_not, ← mem_negRoots]
  exact mapsTo_posRoots_negRoots_longestElement P b ((mem_posRoots P b i).mpr hi)

/-- *The opposition involution is an involution.* -/
@[simp]
theorem opposition_opposition (i : ι) : opposition P b (opposition P b i) = i := by
  -- Root negation commutes with the Weyl-group action on indices, and the longest element is an
  -- involution.
  let := P.indexNeg
  rw [opposition, opposition, ← RootPairing.indexNeg_neg,
    ← RootPairing.indexNeg_neg, RootPairing.weylGroupToPerm_neg, neg_neg]
  exact weylGroupToPerm_longestElement_involutive P b i

/-- *The opposition involution is an involution*, in bundled form. -/
theorem opposition_involutive : Involutive (opposition P b) := opposition_opposition P b

/-- *The opposition involution permutes the simple roots.* -/
theorem opposition_mem_support {i : ι} (hi : i ∈ b.support) : opposition P b i ∈ b.support := by
  -- A simple root is an indecomposable positive root; `-w₀` is additive, preserves positivity and
  -- is its own inverse, so applying it to a decomposition of `-w₀ αᵢ` decomposes `αᵢ` itself.
  rw [mem_support_iff_isPos_and_forall_ne_add]
  refine ⟨isPos_opposition (RootPairing.Base.isPos_of_mem_support hi), fun j k hj hk hjk ↦ ?_⟩
  refine root_ne_add_of_mem_support hi (isPos_opposition hj) (isPos_opposition hk) ?_
  -- Additivity: `-w₀` carries a decomposition of a root to one of its opposite.
  have hadd : ∀ a c d : ι, P.root a = P.root c + P.root d →
      P.root (opposition P b a) = P.root (opposition P b c) + P.root (opposition P b d) :=
    fun _ _ _ h ↦ by simp only [root_opposition, h, smul_add, neg_add]
  simpa only [opposition_opposition] using hadd _ _ _ hjk

variable {P b} in
/-- Membership of the base is invariant under the opposition involution. -/
@[simp]
theorem opposition_mem_support_iff {i : ι} : opposition P b i ∈ b.support ↔ i ∈ b.support := by
  refine ⟨fun h ↦ ?_, opposition_mem_support P b⟩
  simpa only [opposition_opposition] using opposition_mem_support P b h

variable {P b} in
/-- *$`-w_0` preserves the positive root cone.* The cone is the additive submonoid generated by the
simple roots, and the opposition involution permutes those ({name}`TauCeti.opposition_mem_support`),
so it carries a nonnegative combination of simple roots to another one. -/
theorem neg_smul_mem_posRootCone_longestElement {u : M} (hu : u ∈ posRootCone P b) :
    -(longestElement P b • u) ∈ posRootCone P b := by
  obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hu
  have key : -(longestElement P b • ∑ j ∈ b.support, f j • P.root j)
      = ∑ j ∈ b.support, f j • -(longestElement P b • P.root j) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, smul_neg]
  rw [key]
  refine sum_mem fun j hj => nsmul_mem ?_ _
  rw [← root_opposition P b j]
  exact root_mem_posRootCone_of_mem_posRoots P b
    (support_subset_posRoots P b (opposition_mem_support P b hj))

variable {P b} in
/-- *Membership of the positive root cone is invariant under $`-w_0`*: the map preserves the cone
({name}`TauCeti.neg_smul_mem_posRootCone_longestElement`) and is an involution, so applying it twice
returns the original vector. -/
@[simp]
theorem neg_smul_mem_posRootCone_longestElement_iff {u : M} :
    -(longestElement P b • u) ∈ posRootCone P b ↔ u ∈ posRootCone P b := by
  refine ⟨fun hu => ?_, neg_smul_mem_posRootCone_longestElement⟩
  have h := neg_smul_mem_posRootCone_longestElement hu
  rwa [smul_neg, neg_neg, smul_smul_longestElement] at h

/-- *The permutation of the base induced by the opposition involution*: the restriction of
{name}`TauCeti.opposition` to the simple roots, which it permutes by
{name}`TauCeti.opposition_mem_support`. -/
noncomputable def oppositionPerm : Equiv.Perm b.support :=
  -- The membership hypothesis is rewritten along `Involutive.coe_toPerm` rather than supplied
  -- directly, so that the resulting term stays type-correct at reducible transparency and
  -- `TauCeti.coe_oppositionPerm` is a `simp` consequence of the two constructors.
  ((opposition_involutive P b).toPerm _).subtypePerm fun _ ↦ by
    rw [Involutive.coe_toPerm]; exact opposition_mem_support_iff

@[simp]
theorem coe_oppositionPerm (i : b.support) :
    (oppositionPerm P b i : ι) = opposition P b i := by
  simp [oppositionPerm]

/-- The longest element sends a simple root to the negative of its opposite simple root. -/
theorem longestElement_smul_root_eq_neg_root_oppositionPerm (i : b.support) :
    longestElement P b • P.root (i : ι) = -P.root (oppositionPerm P b i : ι) := by
  rw [coe_oppositionPerm, root_opposition, neg_neg]

/-- *The induced permutation of the base is an involution.* -/
@[simp]
theorem oppositionPerm_oppositionPerm (i : b.support) :
    oppositionPerm P b (oppositionPerm P b i) = i :=
  Subtype.ext (by simp)

variable {P} in
/-- Opposition permutes the root coefficients by its action on the simple roots. -/
lemma _root_.RootPairing.Base.rootCoefficients_opposition (r : ι) (i : b.support) :
    b.rootCoefficients (opposition P b r) (oppositionPerm P b i) = b.rootCoefficients r i := by
  have hfun : b.rootCoefficients (opposition P b r) =
      fun k : b.support ↦ b.rootCoefficients r (oppositionPerm P b k) := by
    rw [b.rootCoefficients_eq_iff, root_opposition]
    have hsum : -(longestElement P b • P.root r) =
        ∑ k : b.support, b.rootCoefficients r k • P.root (oppositionPerm P b k : ι) := by
      rw [← b.sum_rootCoefficients_smul_root r, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_comm, ← smul_neg, coe_oppositionPerm, root_opposition]
    rw [hsum]; exact Fintype.sum_equiv (oppositionPerm P b) _ _ fun k ↦ by simp
  rw [congrFun hfun (oppositionPerm P b i)]; simp

variable {P b} in
/-- *A weight is fixed by $`-w_0` exactly when its simple-coroot coordinates are constant on the
orbits of the opposition involution*: $`-(w_0 \cdot x) = x` exactly when
$`\langle x, \alpha_{\delta(i)}^\vee \rangle = \langle x, \alpha_i^\vee \rangle` for every simple
root $`\alpha_i`, where $`\delta` is the opposition involution. This needs the coroots to span the
coweight space; without that, a weight is not determined by its coroot values. -/
theorem neg_longestElement_smul_eq_self_iff (hspan : P.corootSpan R = ⊤) {x : M} :
    -(longestElement P b • x) = x ↔
      ∀ i ∈ b.support, P.coroot' (opposition P b i) x = P.coroot' i x := by
  have key (i : ι) :
      P.coroot' i (-(longestElement P b • x)) = P.coroot' (opposition P b i) x := by
    rw [map_neg, coroot'_opposition]
  refine ⟨fun h i _ ↦ by rw [← key, h], fun h ↦ ?_⟩
  -- The difference `-(w₀ • x) - x` is killed by the simple coroots, hence by every coroot, and the
  -- coroots span the coweight space.
  rw [← sub_eq_zero]
  have hker : -(longestElement P b • x) - x ∈ ⨅ j, LinearMap.ker (P.coroot' j) :=
    Submodule.mem_iInf _ |>.mpr fun j ↦ P.coroot'_eq_zero_of_forall_mem_support b
      (fun i hi ↦ by rw [map_sub, key, h i hi, sub_self]) j
  simpa [← P.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot', hspan] using hker

end Opposition

end TauCeti

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)
  [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- *The coroot of $`\operatorname{opposition}(i)` is $`-w_0` applied to the coroot of {lean}`i`*,
where an automorphism $`g` acts on coweights by {name}`LinearEquiv.symm` of
{name}`RootPairing.Equiv.coweightEquiv` of $`g`, the contragredient of its action on weights. This
is the coroot companion of {name}`TauCeti.root_opposition`. -/
theorem coroot_opposition (i : ι) :
    P.coroot (opposition P b i) =
      -(longestElement P b : P.Aut).coweightEquiv.symm (P.coroot i) := by
  -- An automorphism `g` carries the coroot `αᵢ^∨` to `α_{g i}^∨`.
  have h : (longestElement P b : P.Aut).coweightEquiv.symm (P.coroot i) =
      P.coroot ((longestElement P b : P.Aut).indexEquiv i) := by
    rw [LinearEquiv.symm_apply_eq, Equiv.coweightEquiv_apply, Hom.coroot_coweightMap_apply,
      _root_.Equiv.symm_apply_apply]
  rw [h, P.coroot_eq_neg_iff, ← P.root_eq_neg_iff, root_opposition,
    Equiv.root_indexEquiv_eq_smul, Subgroup.smul_def]

/-- *The opposition involution preserves the root pairings.* -/
@[simp]
theorem pairing_opposition (i j : ι) :
    P.pairing (opposition P b i) (opposition P b j) = P.pairing i j := by
  rw [← root_coroot'_eq_pairing, coroot'_opposition, root_opposition, smul_neg,
    smul_smul_longestElement, map_neg, neg_neg, root_coroot'_eq_pairing]

/-- *The opposition involution is a symmetry of the Cartan matrix*, with its orientation: the
entry at $`(\delta i, \delta j)` is the entry at $`(i, j)`. -/
@[simp]
theorem cartanMatrix_oppositionPerm (i j : b.support) :
    b.cartanMatrix (oppositionPerm P b i) (oppositionPerm P b j) = b.cartanMatrix i j :=
  FaithfulSMul.algebraMap_injective ℤ R <| by
    simp only [Base.algebraMap_cartanMatrixIn_apply, coe_oppositionPerm, pairing_opposition]

/-- *The opposition involution preserves the root pairings valued in a coefficient subring.* -/
@[simp]
theorem pairingIn_opposition (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [P.IsValuedIn S] (i j : ι) :
    P.pairingIn S (opposition P b i) (opposition P b j) = P.pairingIn S i j :=
  FaithfulSMul.algebraMap_injective S R <| by
    simp only [algebraMap_pairingIn, pairing_opposition]

/-- *The opposition involution is a symmetry of the Cartan matrix*, as an element of its symmetry
group {name}`TauCeti.matrixSymmetryGroup`. -/
theorem oppositionPerm_mem_matrixSymmetryGroup :
    oppositionPerm P b ∈ matrixSymmetryGroup b.cartanMatrix :=
  mem_matrixSymmetryGroup_iff.mpr <| Matrix.ext fun i j ↦ by
    simpa only [Matrix.submatrix_apply] using cartanMatrix_oppositionPerm P b i j

end RootPairing
