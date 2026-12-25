/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Balanced root pairings and projection onto the root span

Let $`P` be a root pairing over a commutative ring $`R`, with weight module $`M` and coweight module
$`N`. When $`P` is not a root system, $`M` can carry central directions outside
{name}`RootPairing.rootSpan` of $`P` over $`R`, such as the character or cocharacter directions of
the center of a reductive group like $`\operatorname{GL}_n`. The natural candidate complement to
{name}`RootPairing.rootSpan` of $`P` over $`R` is the *central kernel* {name}`RootPairing.corootKer`
of $`P`: the common kernel $`\bigcap_i \ker(\operatorname{coroot'}_P(i))` of all coroot functionals,
which the perfect pairing identifies with the dual annihilator of $`\operatorname{corootSpan}_R(P)`.

Mathlib's {name}`RootPairing.IsBalanced` says precisely that {name}`RootPairing.rootSpan` of $`P`
over $`R` and {name}`RootPairing.corootSpan` of $`P` over $`R` are perfectly complementary, which
unfolds on the weight side to
$`\operatorname{IsCompl}(\operatorname{rootSpan}_R(P), \operatorname{corootKer}(P))` and on the
coweight side to the dual statement for {name}`RootPairing.flip` of $`P`.

When $`P` is balanced, the direct-sum decomposition
$`M = \operatorname{rootSpan}_R(P) \oplus \operatorname{corootKer}(P)` yields a linear projection
$`\operatorname{rootSpanProj}_P`, an $`R`-linear map from $`M` to $`\operatorname{rootSpan}_R(P)`,
along {name}`RootPairing.corootKer` of $`P`. Subtracting {forward}`RootPairing.rootSpanProj` of $`P`
applied to $`x` from $`x` changes $`x` only by an element of $`\operatorname{corootKer}(P)`, so
{forward}`RootPairing.rootSpanProj` of $`P` preserves every coroot evaluation and commutes with root
reflections.

## Main definitions

* {forward}`RootPairing.rootSpanProj`: the linear projection (an $`R`-linear map from $`M` to
  {name}`RootPairing.rootSpan` of $`P` over $`R`) along {name}`RootPairing.corootKer` of $`P` for a
  balanced root pairing.

## Main results

* {forward}`RootPairing.instFlipIsBalanced`: the dual of a balanced root pairing is balanced.
* {forward}`RootPairing.isCompl_rootSpan_corootKer` and
  {forward}`RootPairing.isBalanced_iff_isCompl`: a root pairing is balanced if and only if
  {name}`RootPairing.rootSpan` of $`P` over $`R` complements {name}`RootPairing.corootKer` of $`P`
  and {name}`RootPairing.corootSpan` of $`P` over $`R` complements {name}`RootPairing.corootKer` of
  {name}`RootPairing.flip` of $`P`.
* {forward}`RootPairing.rootSpanProj_eq_iff`: characterizes {forward}`RootPairing.rootSpanProj` of
  $`P` applied to $`x` as the unique element of $`\operatorname{rootSpan}_R(P)` differing from $`x`
  by an element of $`\operatorname{corootKer}(P)`.
* {forward}`RootPairing.toLinearMap_coe_rootSpanProj_coroot`: $`\operatorname{rootSpanProj}_P`
  preserves all coroot evaluations.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.
* M. Demazure, A. Grothendieck (eds.), _Schémas en groupes III_ (SGA 3), Exposé XXI, §1.
-/

public section

open Function Module Set Submodule

namespace RootPairing

section IsBalanced

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The dual of a balanced root pairing is balanced. -/
instance instFlipIsBalanced [P.IsBalanced] : P.flip.IsBalanced where
  isPerfectCompl := (IsBalanced.isPerfectCompl (P := P)).flip

/-- In a balanced root pairing, the root span and the central kernel are complementary
submodules of the weight space. -/
theorem isCompl_rootSpan_corootKer [P.IsBalanced] :
    IsCompl (P.rootSpan R) P.corootKer := by
  rw [corootKer_def, ← P.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot']
  exact (IsBalanced.isPerfectCompl (P := P)).isCompl_left

/-- A root pairing is balanced precisely when {lean}`P.rootSpan R` complements {lean}`P.corootKer`
in {lean}`M` and {lean}`P.corootSpan R` complements {lean}`P.flip.corootKer` in {lean}`N`. -/
theorem isBalanced_iff_isCompl :
    P.IsBalanced ↔
      IsCompl (P.rootSpan R) P.corootKer ∧ IsCompl (P.corootSpan R) P.flip.corootKer := by
  refine ⟨fun _ ↦ ⟨P.isCompl_rootSpan_corootKer, P.flip.isCompl_rootSpan_corootKer⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  rw [corootKer_def] at h₁ h₂
  refine ⟨⟨?_, ?_⟩⟩
  · exact P.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot'.symm ▸ h₁
  · exact P.rootSpan_dualAnnihilator_map_eq_iInf_ker_root'.symm ▸ h₂

end IsBalanced

section RootSpanProj

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsBalanced]

/-- The *root-span projection* of a balanced root pairing: the {lean}`R`-linear projection
{lean}`M →ₗ[R] P.rootSpan R` along the central kernel {lean}`P.corootKer`. -/
noncomputable def rootSpanProj : M →ₗ[R] P.rootSpan R :=
  (P.rootSpan R).projectionOnto P.corootKer P.isCompl_rootSpan_corootKer

/-- {name}`RootPairing.rootSpanProj` acts as the identity on elements of {lean}`P.rootSpan R`. -/
@[simp]
theorem rootSpanProj_coe (x : P.rootSpan R) : P.rootSpanProj x = x :=
  Submodule.projectionOnto_apply_left P.isCompl_rootSpan_corootKer x

/-- On a weight belonging to {lean}`P.rootSpan R`, {lean}`P.rootSpanProj` returns that weight as a
subtype element. -/
theorem rootSpanProj_apply_of_mem {x : M} (hx : x ∈ P.rootSpan R) :
    P.rootSpanProj x = ⟨x, hx⟩ :=
  Submodule.projectionOnto_apply_of_mem_left P.isCompl_rootSpan_corootKer hx

/-- Coercing {lean}`P.rootSpanProj x` back to {lean}`M` gives {lean}`x` whenever
{lean}`x ∈ P.rootSpan R`. -/
theorem coe_rootSpanProj_of_mem {x : M} (hx : x ∈ P.rootSpan R) :
    (P.rootSpanProj x : M) = x :=
  Submodule.projection_apply_of_mem_left P.isCompl_rootSpan_corootKer hx

/-- {name}`RootPairing.rootSpanProj` sends each root {lean}`P.root i` to {lean}`P.rootSpanMem R i`.
-/
@[simp]
theorem rootSpanProj_root (i : ι) : P.rootSpanProj (P.root i) = P.rootSpanMem R i :=
  P.rootSpanProj_apply_of_mem (subset_span (mem_range_self i))

/-- {lean}`P.rootSpanProj x` vanishes if and only if {lean}`x` lies in the central kernel
{lean}`P.corootKer`. -/
@[simp]
theorem rootSpanProj_eq_zero_iff {x : M} : P.rootSpanProj x = 0 ↔ x ∈ P.corootKer :=
  Submodule.projectionOnto_apply_eq_zero_iff P.isCompl_rootSpan_corootKer

/-- The kernel of {lean}`P.rootSpanProj` is the central kernel {lean}`P.corootKer`. -/
@[simp]
theorem ker_rootSpanProj : LinearMap.ker P.rootSpanProj = P.corootKer :=
  Submodule.ker_projectionOnto P.isCompl_rootSpan_corootKer

/-- {lean}`P.rootSpanProj` is surjective onto {lean}`P.rootSpan R`. -/
@[simp]
theorem range_rootSpanProj : LinearMap.range P.rootSpanProj = ⊤ :=
  Submodule.range_projectionOnto P.isCompl_rootSpan_corootKer

/-- Every weight differs from its root-span projection by an element of the central kernel. -/
theorem sub_coe_rootSpanProj_mem_corootKer (x : M) :
    x - (P.rootSpanProj x : M) ∈ P.corootKer :=
  Submodule.sub_projection_mem P.isCompl_rootSpan_corootKer x

/-- {lean}`P.rootSpanProj x` is the unique element of {lean}`P.rootSpan R` differing from {lean}`x`
by an element of {lean}`P.corootKer`. -/
theorem rootSpanProj_eq_iff {x : M} {y : P.rootSpan R} :
    P.rootSpanProj x = y ↔ x - (y : M) ∈ P.corootKer := by
  refine ⟨fun h ↦ h ▸ P.sub_coe_rootSpanProj_mem_corootKer x, fun h ↦ ?_⟩
  have hzero := P.rootSpanProj_eq_zero_iff.mpr h
  rwa [map_sub, rootSpanProj_coe, sub_eq_zero] at hzero

/-- Pairing {lean}`P.rootSpanProj x` with any coroot agrees with pairing {lean}`x` with that coroot.
-/
@[simp]
theorem toLinearMap_coe_rootSpanProj_coroot (i : ι) (x : M) :
    P.toLinearMap (P.rootSpanProj x : M) (P.coroot i) = P.toLinearMap x (P.coroot i) := by
  have h := mem_corootKer.mp (P.sub_coe_rootSpanProj_mem_corootKer x) i
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- The root-span projection commutes with every root reflection. -/
@[simp]
theorem coe_rootSpanProj_reflection (i : ι) (x : M) :
    (P.rootSpanProj (P.reflection i x) : M) = P.reflection i (P.rootSpanProj x : M) := by
  rw [reflection_apply, map_sub, map_smul, Submodule.coe_sub, SetLike.val_smul,
    rootSpanProj_root, reflection_apply]
  dsimp only [coroot', LinearMap.flip_apply]
  rw [toLinearMap_coe_rootSpanProj_coroot]

/-- When two weights differ by an element of the root span, projecting onto the root span
preserves their difference. -/
theorem coe_sub_rootSpanProj_eq_sub_of_sub_mem {x y : M} (h : y - x ∈ P.rootSpan R) :
    ((P.rootSpanProj y - P.rootSpanProj x : P.rootSpan R) : M) = y - x := by
  rw [← map_sub, P.coe_rootSpanProj_of_mem h]

/-- Two weights whose difference lies in the root span have equal root-span projections if and
only if they are equal. -/
theorem rootSpanProj_inj_of_sub_mem {x y : M} (h : y - x ∈ P.rootSpan R) :
    P.rootSpanProj x = P.rootSpanProj y ↔ x = y := by
  refine ⟨fun heq ↦ ?_, fun hxy ↦ hxy ▸ rfl⟩
  have hsub := P.coe_sub_rootSpanProj_eq_sub_of_sub_mem h
  rw [heq, sub_self, ZeroMemClass.coe_zero] at hsub
  exact (sub_eq_zero.mp hsub.symm).symm

end RootSpanProj

end RootPairing
