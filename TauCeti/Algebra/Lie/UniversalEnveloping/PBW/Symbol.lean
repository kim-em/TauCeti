/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Injective
import TauCeti.RingTheory.GradedAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The PBW symbol

Let $`L` be a Lie algebra over a commutative ring $`R` that is free as an $`R`-module, and filter
its enveloping algebra $`U = U(L)` by the PBW filtration $`U_{\le n}`. By the Poincaré–Birkhoff–Witt
theorem ({name}`TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedEquiv`) the associated graded
algebra of $`U` is the symmetric algebra $`\operatorname{Sym} L`. The _symbol_ of $`u \in U_{\le n}`
is the class of $`u` in $`U_{\le n} / U_{\le n - 1}`, read in $`\operatorname{Sym} L`. It is a
linear map $`U_{\le n} \to \operatorname{Sym} L` whose image is the homogeneous component
$`\operatorname{Sym}^n L` and whose kernel is $`U_{\le n - 1}`. Symbols are multiplicative: for
$`u \in U_{\le m}` and $`v \in U_{\le n}`, the symbol of $`u v` in degree $`m + n` is the product of
the symbols of $`u` and $`v`, and the symbols of $`1` and $`\iota(x)` are $`1` and $`x`.

Symbols turn questions about the PBW filtration into questions about the graded algebra
$`\operatorname{Sym} L`. For instance, they carry the associated graded of the standard complex
$`U(L) \otimes \bigwedge L` of $`L` to the Koszul complex
$`\operatorname{Sym} L \otimes \bigwedge L` (see
{module -checked}`TauCeti.Algebra.Lie.Cohomology.StandardComplex.Exact`).

## Main definitions

* {forward}`TauCeti.UniversalEnvelopingAlgebra.pbwSymbol`: the symbol
  $`U_{\le n} \to \operatorname{Sym} L`.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_pbwSymbol`: the map
  $`\operatorname{Sym} L \to gr U(L)` carries the symbol of $`u` to the class of $`u`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_eq_zero_iff`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.exact_inclusion_pbwSymbol`: the kernel of the symbol
  in degree $`n` is $`U_{\le n - 1}`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.range_pbwSymbol`: the symbols of degree $`n` are the
  homogeneous elements of degree $`n`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_one`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_ι`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_mul`: the symbols of $`1` and $`\iota(x)`
  are $`1` and $`x`, and the symbol of a product is the product of the symbols.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Chapter V, §17.
* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapter I, §2.7.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- The *PBW symbol* $`U_{\le n} \to \operatorname{Sym} L` of a Lie algebra that is free as a
module: the class of $`u` in $`U_{\le n} / U_{\le n - 1}`, read in {lean}`Sym L` through the
Poincaré–Birkhoff–Witt theorem. -/
noncomputable def pbwSymbol (n : ℕ) : pbwFiltration R L n →ₗ[R] SymmetricAlgebra R L :=
  (pbwAssociatedGradedEquiv R L).symm.toLinearMap ∘ₗ
    DirectSum.lof R ℕ (PBWGradedPiece R L) n ∘ₗ pbwGradedPieceMk R L n

variable {R L}

/-- The map $`\operatorname{Sym} L \to gr U(L)` of the Poincaré–Birkhoff–Witt theorem carries the
symbol of {lean}`u` to the class of {lean}`u` in degree {lean}`n`. -/
@[simp]
theorem pbwAssociatedGradedMap_pbwSymbol {n : ℕ} (u : pbwFiltration R L n) :
    pbwAssociatedGradedMap R L (pbwSymbol R L n u) =
      DirectSum.of (PBWGradedPiece R L) n (pbwGradedPieceMk R L n u) := by
  rw [← coe_pbwAssociatedGradedEquiv, pbwSymbol, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, DirectSum.lof_eq_of]

/-- The symbol of {lean}`u` vanishes exactly when {lean}`u` has PBW degree below {lean}`n`. -/
@[simp]
theorem pbwSymbol_eq_zero_iff {n : ℕ} (u : pbwFiltration R L n) :
    pbwSymbol R L n u = 0 ↔ (u : U) ∈ pbwFiltrationPrevious R L n := by
  rw [← pbwGradedPieceMk_eq_zero_iff, ← (pbwAssociatedGradedMap_injective R L).eq_iff, map_zero,
    pbwAssociatedGradedMap_pbwSymbol, ← map_zero (DirectSum.of (PBWGradedPiece R L) n),
    (DirectSum.of_injective n).eq_iff]

variable (R L) in
/-- The symbol is injective in degree zero. -/
theorem pbwSymbol_zero_injective : Function.Injective (pbwSymbol R L 0) :=
  (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    rwa [pbwSymbol_eq_zero_iff, pbwFiltrationPrevious_zero, Submodule.mem_bot,
      ZeroMemClass.coe_eq_zero] at hu

/-- $`U_{\le n} \to U_{\le n + 1} \to \operatorname{Sym} L` is exact: the symbol in degree $`n + 1`
vanishes exactly on $`U_{\le n}`. -/
theorem exact_inclusion_pbwSymbol (n : ℕ) :
    Function.Exact (Submodule.inclusion (pbwFiltration_mono R L n.le_succ))
      (pbwSymbol R L (n + 1)) := fun u ↦ by
  rw [pbwSymbol_eq_zero_iff, pbwFiltrationPrevious_succ]
  refine ⟨fun hu ↦ ⟨⟨u, hu⟩, Subtype.ext (Submodule.coe_inclusion _ _)⟩, ?_⟩
  rintro ⟨v, rfl⟩
  rw [Submodule.coe_inclusion]
  exact v.property

/-- The symbol of $`1` in degree zero is $`1`. -/
@[simp]
theorem pbwSymbol_one : pbwSymbol R L 0 ⟨1, one_mem_pbwFiltration R L 0⟩ = 1 := by
  apply pbwAssociatedGradedMap_injective R L
  simp [pbwGradedPieceMk_apply]

/-- The symbol of $`\iota(x)` in degree one is {lean}`x`. -/
-- `simp`-normal form is `pbwSymbol_ι'`, since `simp` unfolds `ι` through `ι_apply`.
theorem pbwSymbol_ι (x : L) :
    pbwSymbol R L 1 ⟨_root_.UniversalEnvelopingAlgebra.ι R x, ι_mem_pbwFiltration_one R L x⟩ =
      SymmetricAlgebra.ι R L x := by
  apply pbwAssociatedGradedMap_injective R L
  rw [pbwAssociatedGradedMap_pbwSymbol, pbwAssociatedGradedMap_ι, pbwGradedGenerator_apply,
    pbwGradedPieceMk_apply]

/-- The {tactic}`simp`-normal form of {name}`pbwSymbol_ι`, stated for the canonical generators as
{tactic}`simp` writes them: $`\iota R x` unfolds to
{lean}`_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem pbwSymbol_ι' (x : L) :
    pbwSymbol R L 1 ⟨_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x),
        by simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using
          ι_mem_pbwFiltration_one R L x⟩ =
      SymmetricAlgebra.ι R L x := by
  simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using pbwSymbol_ι x

/-- *Symbols are multiplicative*: for $`u \in U_{\le m}` and $`v \in U_{\le n}`, the symbol of
$`u v` in degree $`m + n` is the product of the symbols of {lean}`u` and {lean}`v`. -/
theorem pbwSymbol_mul {m n : ℕ} (u : pbwFiltration R L m) (v : pbwFiltration R L n) :
    pbwSymbol R L (m + n) ⟨u * v, mul_mem_pbwFiltration R L u.property v.property⟩ =
      pbwSymbol R L m u * pbwSymbol R L n v := by
  apply pbwAssociatedGradedMap_injective R L
  simp

/-- The symbol of $`u \iota(x)` is the symbol of {lean}`u` times {lean}`x`. -/
theorem pbwSymbol_mul_ι {n : ℕ} (u : pbwFiltration R L n) (x : L) :
    pbwSymbol R L (n + 1) ⟨u * _root_.UniversalEnvelopingAlgebra.ι R x,
        mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L x)⟩ =
      pbwSymbol R L n u * SymmetricAlgebra.ι R L x := by
  rw [← pbwSymbol_ι, ← pbwSymbol_mul]

/-- A homogeneous element of degree {lean}`n` whose PBW class is the class of {lean}`u` is the
symbol of {lean}`u`. -/
theorem pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq {n : ℕ} {u : pbwFiltration R L n}
    {s : SymmetricAlgebra.homogeneousSubmodule R L n}
    (h : pbwHomogeneousComponentMap R L n s = pbwGradedPieceMk R L n u) :
    pbwSymbol R L n u = s := by
  apply pbwAssociatedGradedMap_injective R L
  rw [pbwAssociatedGradedMap_pbwSymbol, pbwAssociatedGradedMap_apply_homogeneous, h]

/-- Symbols in degree {lean}`n` are homogeneous of degree {lean}`n`. -/
theorem pbwSymbol_mem_homogeneousSubmodule {n : ℕ} (u : pbwFiltration R L n) :
    pbwSymbol R L n u ∈ SymmetricAlgebra.homogeneousSubmodule R L n := by
  obtain ⟨s, hs⟩ := pbwHomogeneousComponentMap_surjective R L n (pbwGradedPieceMk R L n u)
  rw [pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq hs]
  exact s.property

variable (R L) in
/-- The symbols in degree {lean}`n` are exactly the homogeneous elements of degree {lean}`n`. -/
theorem range_pbwSymbol (n : ℕ) :
    LinearMap.range (pbwSymbol R L n) = SymmetricAlgebra.homogeneousSubmodule R L n := by
  refine le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun u _ ↦
    pbwSymbol_mem_homogeneousSubmodule u)) fun s hs ↦ ?_
  obtain ⟨u, hu⟩ := pbwGradedPieceMk_surjective R L n
    (pbwHomogeneousComponentMap R L n ⟨s, hs⟩)
  exact ⟨u, pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq hu.symm⟩

/-- The component of degree {lean}`n` of an element of $`\operatorname{Sym} L \otimes N` is the
symbol of an element of $`U_{\le n} \otimes N`. -/
theorem exists_rTensor_pbwSymbol_eq_rTensor_proj {N : Type*} [AddCommMonoid N] [Module R N]
    (n : ℕ) (t : SymmetricAlgebra R L ⊗[R] N) :
    ∃ w : pbwFiltration R L n ⊗[R] N, (pbwSymbol R L n).rTensor N w =
      (GradedAlgebra.proj (SymmetricAlgebra.homogeneousSubmodule R L) n).rTensor N t := by
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    have ha : GradedAlgebra.proj (SymmetricAlgebra.homogeneousSubmodule R L) n a ∈
        LinearMap.range (pbwSymbol R L n) := by
      rw [range_pbwSymbol]
      exact TauCeti.GradedAlgebra.proj_mem _ n a
    obtain ⟨u, hu⟩ := ha
    exact ⟨u ⊗ₜ y, by rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hu]⟩
  | add a b ha hb =>
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w', hw'⟩ := hb
    exact ⟨w + w', by rw [map_add, map_add, hw, hw']⟩

end TauCeti.UniversalEnvelopingAlgebra
