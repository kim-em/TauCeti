/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import Mathlib.Data.ZMod.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Character decomposition of modular forms for $`\Gamma_1(N)`

For each character $`\chi` of type {forward_lean}`(ZMod N)ˣ →* ℂˣ`, the nebentypus character space
$`\operatorname{modFormCharSpace}(k, \chi)` and its cusp-form analogue
$`\operatorname{cuspFormCharSpace}(k, \chi)` are cut out in
{module}`TauCeti.NumberTheory.ModularForms.DiamondOperators` as simultaneous diamond-eigenspaces.
This file proves the internal direct sum decomposition

  $`M_k(\Gamma_1(N)) = \bigoplus_{\chi} M_k(\Gamma_1(N), \chi)`

together with its cusp-form analogues and the refinement to diamond-invariant
submodules, by simultaneous diagonalization of the commuting finite-order diamond
operators ({module}`TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic`).

The statements are unconditional, at every level $`N` (including $`N = 0`, where the diamond group
is $`\mathbb{Z}^x`): the diamond group {forward_lean}`(ZMod N)ˣ` is finite
({name}`ZMod.instFiniteZModUnits`, from {module}`Mathlib.Data.ZMod.Units`) and commutative, so the
classical character projectors decompose every vector
({name}`TauCeti.iSup_iInf_eigenspace_unitHom_eq_top_of_commGroup`), with no finite-dimensionality
hypotheses anywhere.

Ported from the AINTLIB LeanModularForms project
(file LeanModularForms/HeckeRIngs/GL2/CharacterDecomp.lean, Chris Birkbeck,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`).

## Main results

* {forward}`iSup_modFormCharSpace_eq_top`, {forward}`iSup_cuspFormCharSpace_eq_top`: the character
  spaces span $`M_k(\Gamma_1(N))` resp. $`S_k(\Gamma_1(N))`.
* {forward}`iSupIndep_modFormCharSpace`, {forward}`iSupIndep_cuspFormCharSpace`: the families are
  supremum-independent.
* {forward}`isInternal_modFormCharSpace`, {forward}`isInternal_cuspFormCharSpace`: the
  {name}`DirectSum.IsInternal` statements.
* {forward}`span_range_inf_modFormCharSpace`: the forms of one character in a span of forms with
  characters are spanned by the forms of that character.
* {forward}`iSup_inf_modFormCharSpace_of_invariant`,
  {forward}`iSup_inf_cuspFormCharSpace_of_invariant`: any diamond-invariant submodule is the
  supremum of its intersections with the character spaces, with finsupp-indexed corollaries
  {forward}`exists_finsupp_of_diamondOp_invariant` and
  {forward}`exists_finsupp_of_diamondOpCusp_invariant`.
* {forward}`linearMap_ext_of_mem_modFormCharSpace`,
  {forward}`linearMap_ext_of_mem_cuspFormCharSpace`: two endomorphisms agreeing on every character
  space are equal — the gluing principle for extending Hecke-operator identities proven per
  character space to the whole space.

## References

* Diamond–Shurman, _A first course in modular forms_, §5.2
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti

open scoped MatrixGroups DirectSum

noncomputable section

variable {N : ℕ} {k : ℤ}

private instance : NeZero ((Nat.card (ZMod N)ˣ : ℂ)) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

private instance : NeZero (Monoid.exponent (ZMod N)ˣ) :=
  ⟨Monoid.exponent_ne_zero_of_finite⟩

private instance : NeZero ((Monoid.exponent (ZMod N)ˣ : ℂ)) :=
  ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩

private lemma isUnit_card_unitsZMod :
    IsUnit ((Nat.card ((ZMod N)ˣ) : ℂ)) :=
  isUnit_iff_ne_zero.mpr (NeZero.ne _)

/-- *Character decomposition of a diamond-invariant submodule of $`M_k(\Gamma_1(N))`.*
If $`p \subseteq M_k(\Gamma_1(N))` is stable under every diamond operator $`\langle d\rangle` for
$`d` in {lean}`(ZMod N)ˣ`, then {lean}`p` equals the supremum of its intersections with the
nebentypus character subspaces {forward_lean}`modFormCharSpace k χ`. Specializing $`p = \top`
recovers {forward}`iSup_modFormCharSpace_eq_top`. -/
theorem iSup_inf_modFormCharSpace_of_invariant
    (k : ℤ) (p : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k))
    (hp : ∀ d : (ZMod N)ˣ, ∀ f ∈ p, diamondOpHom k d f ∈ p) :
    (⨆ χ : (ZMod N)ˣ →* ℂˣ, p ⊓ modFormCharSpace k χ) = p := by
  have h : (⨆ χ₀ : (ZMod N)ˣ →* ℂˣ,
      p ⊓ ⨅ d : (ZMod N)ˣ, (diamondOpHom k d).eigenspace ((χ₀ d : ℂ))) = p :=
    TauCeti.iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup
      isUnit_card_unitsZMod p hp
  simpa only [modFormCharSpace_def] using h

/-- *Character decomposition of a diamond-invariant submodule of $`S_k(\Gamma_1(N))`.*
The cusp-form analogue of {name}`iSup_inf_modFormCharSpace_of_invariant`. -/
theorem iSup_inf_cuspFormCharSpace_of_invariant
    (k : ℤ) (p : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))
    (hp : ∀ d : (ZMod N)ˣ, ∀ f ∈ p, diamondOpCuspHom k d f ∈ p) :
    (⨆ χ : (ZMod N)ˣ →* ℂˣ, p ⊓ cuspFormCharSpace k χ) = p := by
  have h : (⨆ χ₀ : (ZMod N)ˣ →* ℂˣ,
      p ⊓ ⨅ d : (ZMod N)ˣ, (diamondOpCuspHom k d).eigenspace ((χ₀ d : ℂ))) = p :=
    TauCeti.iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup
      isUnit_card_unitsZMod p hp
  simpa only [cuspFormCharSpace_def] using h

/-- *The character subspaces {forward_lean}`modFormCharSpace k χ` span the whole space*:
modular forms for $`\Gamma_1(N)` decompose into the span of nebentypus character
spaces, one for each character {lean}`(ZMod N)ˣ →* ℂˣ`. -/
@[simp]
theorem iSup_modFormCharSpace_eq_top (k : ℤ) :
    (⨆ χ : (ZMod N)ˣ →* ℂˣ, modFormCharSpace k χ) =
    (⊤ : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  simpa only [top_inf_eq] using
    iSup_inf_modFormCharSpace_of_invariant k ⊤ fun _ _ _ ↦ Submodule.mem_top

/-- *The character subspaces form an independent family.* -/
theorem iSupIndep_modFormCharSpace (k : ℤ) :
    iSupIndep (fun χ : (ZMod N)ˣ →* ℂˣ ↦ modFormCharSpace (N := N) k χ) := by
  have h : iSupIndep (fun χ₀ : (ZMod N)ˣ →* ℂˣ ↦
      ⨅ d : (ZMod N)ˣ, (diamondOpHom k d).eigenspace ((χ₀ d : ℂ))) :=
    TauCeti.iSupIndep_iInf_eigenspace_unitHom (ρ := diamondOpHom k)
  simpa only [modFormCharSpace_def] using h

/-- *Internal direct sum decomposition*: $`M_k(\Gamma_1(N))` decomposes as the direct
sum of the nebentypus character spaces {forward_lean}`modFormCharSpace k χ`. -/
theorem isInternal_modFormCharSpace (k : ℤ) [DecidableEq ((ZMod N)ˣ →* ℂˣ)] :
    DirectSum.IsInternal (fun χ : (ZMod N)ˣ →* ℂˣ ↦ modFormCharSpace k χ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_modFormCharSpace k) (iSup_modFormCharSpace_eq_top k)

/-- *A span of forms with characters, cut by one character space*: if each $`f(i)` lies in the
character space of $`\chi i`, the forms of character {lean}`ψ` in the span of all the $`f(i)` form
the span of those $`f(i)` with $`\chi i = \psi`. -/
theorem span_range_inf_modFormCharSpace {ι : Type*}
    (f : ι → ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : ι → (ZMod N)ˣ →* ℂˣ)
    (hf : ∀ i, f i ∈ modFormCharSpace k (χ i)) (ψ : (ZMod N)ˣ →* ℂˣ) :
    Submodule.span ℂ (Set.range f) ⊓ modFormCharSpace k ψ =
      Submodule.span ℂ (f '' {i | χ i = ψ}) := by
  let W (ψ' : (ZMod N)ˣ →* ℂˣ) := Submodule.span ℂ (f '' {i | χ i = ψ'})
  have hWle (ψ' : (ZMod N)ˣ →* ℂˣ) : W ψ' ≤ modFormCharSpace k ψ' := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi ▸ hf i
  have hsup : Submodule.span ℂ (Set.range f) = ⨆ ψ', W ψ' := by
    refine le_antisymm ?_ (iSup_le fun ψ' ↦ Submodule.span_mono (Set.image_subset_range _ _))
    rw [Submodule.span_le, Set.range_subset_iff]
    exact fun i ↦ Submodule.mem_iSup_of_mem (χ i) (Submodule.subset_span ⟨i, rfl, rfl⟩)
  -- Independence of the character spaces cuts `⨆ ψ', W ψ'` down to `W ψ`.
  rw [hsup, iSup_split_single W ψ, sup_inf_assoc_of_le _ (hWle ψ), sup_eq_left]
  exact ((iSupIndep_modFormCharSpace k ψ).symm.mono_left
    (iSup₂_mono fun ψ' _ ↦ hWle ψ')).le_bot.trans bot_le

/-- *The cusp-form character subspaces form an independent family.* -/
theorem iSupIndep_cuspFormCharSpace (k : ℤ) :
    iSupIndep (fun χ : (ZMod N)ˣ →* ℂˣ ↦ cuspFormCharSpace (N := N) k χ) := by
  have h : iSupIndep (fun χ₀ : (ZMod N)ˣ →* ℂˣ ↦
      ⨅ d : (ZMod N)ˣ, (diamondOpCuspHom k d).eigenspace ((χ₀ d : ℂ))) :=
    TauCeti.iSupIndep_iInf_eigenspace_unitHom (ρ := diamondOpCuspHom k)
  simpa only [cuspFormCharSpace_def] using h

/-- *The cusp-form character subspaces span the whole space.* -/
@[simp]
theorem iSup_cuspFormCharSpace_eq_top (k : ℤ) :
    (⨆ χ : (ZMod N)ˣ →* ℂˣ, cuspFormCharSpace k χ) =
    (⊤ : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  simpa only [top_inf_eq] using
    iSup_inf_cuspFormCharSpace_of_invariant k ⊤ fun _ _ _ ↦ Submodule.mem_top

/-- *Internal direct sum decomposition of cusp forms*: $`S_k(\Gamma_1(N))` decomposes as the
direct sum of the nebentypus character spaces {forward_lean}`cuspFormCharSpace k χ`. -/
theorem isInternal_cuspFormCharSpace (k : ℤ) [DecidableEq ((ZMod N)ˣ →* ℂˣ)] :
    DirectSum.IsInternal (fun χ : (ZMod N)ˣ →* ℂˣ ↦ cuspFormCharSpace k χ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_cuspFormCharSpace k) (iSup_cuspFormCharSpace_eq_top k)

section InvariantSubmodule

/-- *Finsupp-indexed character decomposition of a modular form in a
diamond-invariant submodule.* Consumer-facing corollary of
{name}`iSup_inf_modFormCharSpace_of_invariant`: any element of a diamond-invariant
submodule $`p \subseteq M_k(\Gamma_1(N))` is a finitely-supported sum of nebentypus-character
components, each landing simultaneously in {lean}`p` and in its character subspace. -/
theorem exists_finsupp_of_diamondOp_invariant
    (k : ℤ) (p : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k))
    (hp : ∀ d : (ZMod N)ˣ, ∀ f ∈ p, diamondOpHom k d f ∈ p)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ p) :
    ∃ g : ((ZMod N)ˣ →* ℂˣ) →₀ ModularForm ((Gamma1 N).map (mapGL ℝ)) k,
      (∀ χ : (ZMod N)ˣ →* ℂˣ, g χ ∈ p ⊓ modFormCharSpace k χ) ∧
        (g.sum fun _ y ↦ y) = f :=
  (Submodule.mem_iSup_iff_exists_finsupp _ _).mp <|
    (iSup_inf_modFormCharSpace_of_invariant k p hp).symm ▸ hf

/-- *Finsupp-indexed character decomposition of a cusp form in a
diamond-invariant submodule.* Cusp-form analogue of
{name}`exists_finsupp_of_diamondOp_invariant`. -/
theorem exists_finsupp_of_diamondOpCusp_invariant
    (k : ℤ) (p : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))
    (hp : ∀ d : (ZMod N)ˣ, ∀ f ∈ p, diamondOpCuspHom k d f ∈ p)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ p) :
    ∃ g : ((ZMod N)ˣ →* ℂˣ) →₀ CuspForm ((Gamma1 N).map (mapGL ℝ)) k,
      (∀ χ : (ZMod N)ˣ →* ℂˣ, g χ ∈ p ⊓ cuspFormCharSpace k χ) ∧
        (g.sum fun _ y ↦ y) = f :=
  (Submodule.mem_iSup_iff_exists_finsupp _ _).mp <|
    (iSup_inf_cuspFormCharSpace_of_invariant k p hp).symm ▸ hf

end InvariantSubmodule

/-- *Extensionality along the character decomposition*: two $`\mathbb{C}`-linear maps out of
$`M_k(\Gamma_1(N))` that agree on every nebentypus subspace {forward_lean}`modFormCharSpace k χ` are
equal. This is the gluing principle by which identities of Hecke operators proven per character
space extend to the whole space of modular forms. -/
theorem linearMap_ext_of_mem_modFormCharSpace
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {S T : (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) →ₗ[ℂ] W}
    (h : ∀ (χ : (ZMod N)ˣ →* ℂˣ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k),
      f ∈ modFormCharSpace k χ → S f = T f) : S = T := by
  refine LinearMap.ext fun f ↦ ?_
  have hf : f ∈ ⨆ χ : (ZMod N)ˣ →* ℂˣ, modFormCharSpace k χ :=
    iSup_modFormCharSpace_eq_top (N := N) k ▸ Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := fun g ↦ S g = T g) hf h (by simp only [map_zero])
    fun x y hx hy ↦ by simp only [map_add, hx, hy]

/-- *Extensionality along the cusp-form character decomposition*: two $`\mathbb{C}`-linear maps out
of $`S_k(\Gamma_1(N))` that agree on every nebentypus subspace {forward_lean}`cuspFormCharSpace k χ`
are equal. -/
theorem linearMap_ext_of_mem_cuspFormCharSpace
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {S T : (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) →ₗ[ℂ] W}
    (h : ∀ (χ : (ZMod N)ˣ →* ℂˣ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k),
      f ∈ cuspFormCharSpace k χ → S f = T f) : S = T := by
  refine LinearMap.ext fun f ↦ ?_
  have hf : f ∈ ⨆ χ : (ZMod N)ˣ →* ℂˣ, cuspFormCharSpace k χ :=
    iSup_cuspFormCharSpace_eq_top (N := N) k ▸ Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := fun g ↦ S g = T g) hf h (by simp only [map_zero])
    fun x y hx hy ↦ by simp only [map_add, hx, hy]

end
