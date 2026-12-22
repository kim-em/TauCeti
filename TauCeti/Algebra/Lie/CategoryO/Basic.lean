/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.DirectSum
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Submodule.LocallyFinite
-- Non-public: `LieSubmodule.inf_iSup_weightSpace` and the weight-space transport lemmas, used only
-- in the closure proofs.
import TauCeti.Algebra.Lie.Weights.Basic
-- Non-public: finite generation of Lie submodules, used only in the closure under submodules.
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The BGG category $`O`

Let $`L` be a finite-dimensional Lie algebra over a field $`K`, and let
$`\mathfrak{h} \le \mathfrak{b}` play the roles of a split Cartan subalgebra and a Borel subalgebra
containing it. A Lie module $`M` lies in the *Bernstein–Gelfand–Gelfand category $`O`* relative to
$`\mathfrak{h}` and $`\mathfrak{b}` (`{forward}`TauCeti.IsCategoryO` applied to $`\mathfrak{h}`, $`\mathfrak{b}` and $`M``) when

* $`M` is finitely generated as a Lie module, equivalently as a $`U(L)`-module;
* $`M` is the sum of its weight spaces for $`\mathfrak{h}`, so that $`\mathfrak{h}` acts
  diagonalisably with eigenvalues in $`K`;
* $`\mathfrak{b}` acts locally finitely: every vector of $`M` lies in a finite-dimensional
  $`\mathfrak{b}`-stable subspace.

The category $`O` depends only on $`L`, $`\mathfrak{h}` and $`\mathfrak{b}`, and the definition
makes sense, and the closure properties below hold, for an arbitrary pair of Lie subalgebras; no
hypothesis on $`\mathfrak{h}` or $`\mathfrak{b}` is needed for them. For a split reductive Lie
algebra, $`\mathfrak{h}` a split Cartan subalgebra and $`\mathfrak{b}` a Borel subalgebra containing
it, this is the category of Bernstein, Gelfand and Gelfand, in the form used by Orlik and Strauch;
its first objects, the Verma modules and their quotients, are in
{module -checked}`TauCeti.Algebra.Lie.CategoryO.HighestWeight`.

## Main definitions

* `{forward}`TauCeti.IsCategoryO` applied to $`\mathfrak{h}`, $`\mathfrak{b}` and $`M``: the module $`M` lies in the category $`O` relative to $`\mathfrak{h}`
  and $`\mathfrak{b}`.

## Main results

* {forward}`TauCeti.IsCategoryO.of_range_sup_range_eq_top`: a module that is the sum of the images
  of two modules of $`O` lies in $`O`.
* {forward}`TauCeti.IsCategoryO.of_surjective` and {forward}`TauCeti.IsCategoryO.quotient`: $`O` is
  closed under quotients.
* {forward}`TauCeti.IsCategoryO.of_injective` and {forward}`TauCeti.IsCategoryO.lieSubmodule`: $`O`
  is closed under submodules. Finite generation passes to submodules because $`U(L)` is Noetherian
  ({name}`LieModuleHom.exists_finset_lieSpan_eq_top_of_injective`), and the weight decomposition
  does because a Lie submodule meets the sum of the weight spaces in the sum of its own
  ({name}`LieSubmodule.inf_iSup_weightSpace`).
* {forward}`TauCeti.IsCategoryO.of_iSup_range_eq_top`: a module that is the sum of the images of
  finitely many modules of $`O` lies in $`O`.
* {forward}`TauCeti.IsCategoryO.prod` and {forward}`TauCeti.IsCategoryO.directSum`: $`O` is closed
  under finite direct sums.
* {forward}`TauCeti.isCategoryO_iff_of_finiteDimensional`: a finite-dimensional module lies in $`O`
  exactly when it is the sum of its weight spaces.

## References

* J. E. Humphreys, _Representations of Semisimple Lie Algebras in the BGG Category $`O`_, GSM 94,
  §1.1.
* S. Orlik and M. Strauch, _On Jordan–Hölder series of some locally analytic representations_,
  J. Amer. Math. Soc. 28 (2015), §2.5.
-/

public section

namespace TauCeti

open LieModule

open scoped DirectSum

universe u v w w₁ w₂

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (𝔥 𝔟 : LieSubalgebra K L)
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {M₁ : Type w₁} [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
  {M₂ : Type w₂} [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]

variable (M) in
/-- A Lie module {lean}`M` lies in the *BGG category $`O`* relative to the Lie subalgebras {lean}`𝔥`
and {lean}`𝔟` when it is finitely generated, is the sum of its {lean}`𝔥`-weight spaces, and is
locally finite for {lean}`𝔟`. For a split Cartan subalgebra {lean}`𝔥` contained in a Borel
subalgebra {lean}`𝔟` of a split reductive Lie algebra this is the category $`O` of Bernstein,
Gelfand and Gelfand. -/
structure IsCategoryO : Prop where
  /-- {lean}`M` is generated, as a Lie module, by finitely many vectors. -/
  exists_finset_lieSpan_eq_top : ∃ s : Finset M, LieSubmodule.lieSpan K L (s : Set M) = ⊤
  /-- {lean}`M` is the sum of its weight spaces for {lean}`𝔥`. -/
  iSup_weightSpace_eq_top : ⨆ χ : 𝔥 → K, weightSpace M χ = ⊤
  /-- Every vector of {lean}`M` lies in a finitely generated {lean}`𝔟`-stable subspace. -/
  locallyFiniteSubmodule_eq_top : locallyFiniteSubmodule K M (𝔟 : Set L) = ⊤

namespace IsCategoryO

variable {𝔥 𝔟}

/-- *A sum of images of two modules of $`O` lies in $`O`.* If the images of $`f : M_1 \to M` and
$`g : M_2 \to M` together span {lean}`M`, and {lean}`M₁` and {lean}`M₂` lie in $`O`, then so does
{lean}`M`. This gives closure under quotients ({forward}`TauCeti.IsCategoryO.of_surjective`) and
under finite direct sums ({forward}`TauCeti.IsCategoryO.prod`). -/
theorem of_range_sup_range_eq_top (h₁ : IsCategoryO 𝔥 𝔟 M₁) (h₂ : IsCategoryO 𝔥 𝔟 M₂)
    (f : M₁ →ₗ⁅K,L⁆ M) (g : M₂ →ₗ⁅K,L⁆ M) (hfg : f.range ⊔ g.range = ⊤) :
    IsCategoryO 𝔥 𝔟 M where
  exists_finset_lieSpan_eq_top := by
    classical
    obtain ⟨s₁, hs₁⟩ := h₁.exists_finset_lieSpan_eq_top
    obtain ⟨s₂, hs₂⟩ := h₂.exists_finset_lieSpan_eq_top
    refine ⟨s₁.image f ∪ s₂.image g, ?_⟩
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, LieSubmodule.span_union,
      ← LieSubmodule.map_lieSpan, ← LieSubmodule.map_lieSpan, hs₁, hs₂, LieModuleHom.map_top,
      LieModuleHom.map_top, hfg]
  iSup_weightSpace_eq_top := by
    refine eq_top_iff.2 fun m _ ↦ ?_
    obtain ⟨_, ⟨m₁, rfl⟩, _, ⟨m₂, rfl⟩, rfl⟩ :=
      (LieSubmodule.mem_sup _ _ _).1 (hfg ▸ LieSubmodule.mem_top m)
    refine add_mem (map_iSup_weightSpace_le (f.restrictLie 𝔥) ?_)
      (map_iSup_weightSpace_le (g.restrictLie 𝔥) ?_)
    · exact LieSubmodule.mem_map_of_mem (h₁.iSup_weightSpace_eq_top ▸ LieSubmodule.mem_top m₁)
    · exact LieSubmodule.mem_map_of_mem (h₂.iSup_weightSpace_eq_top ▸ LieSubmodule.mem_top m₂)
  locallyFiniteSubmodule_eq_top := by
    refine eq_top_iff.2 (hfg ▸ sup_le ?_ ?_)
    · rw [← LieModuleHom.map_top, ← h₁.locallyFiniteSubmodule_eq_top]
      exact map_locallyFiniteSubmodule_le f _
    · rw [← LieModuleHom.map_top, ← h₂.locallyFiniteSubmodule_eq_top]
      exact map_locallyFiniteSubmodule_le g _

/-- *A sum of images of finitely many modules of $`O` lies in $`O`.* If the images of the morphisms
$`f i : N i \to M` together span {lean}`M`, the index type is finite and every `N i` lies in $`O`,
then so does {lean}`M`. This gives closure under finite direct sums
({forward}`TauCeti.IsCategoryO.directSum`). -/
theorem of_iSup_range_eq_top {ι : Type*} [Finite ι] {N : ι → Type w₁}
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] [∀ i, LieRingModule L (N i)]
    [∀ i, LieModule K L (N i)] (h : ∀ i, IsCategoryO 𝔥 𝔟 (N i)) (f : ∀ i, N i →ₗ⁅K,L⁆ M)
    (hf : ⨆ i, (f i).range = ⊤) : IsCategoryO 𝔥 𝔟 M where
  exists_finset_lieSpan_eq_top := by
    classical
    have := Fintype.ofFinite ι
    choose s hs using fun i ↦ (h i).exists_finset_lieSpan_eq_top
    refine ⟨Finset.univ.biUnion fun i ↦ (s i).image (f i), ?_⟩
    simp_rw [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      LieSubmodule.span_iUnion, ← LieSubmodule.map_lieSpan, hs, LieModuleHom.map_top, hf]
  iSup_weightSpace_eq_top := by
    refine eq_top_iff.2 fun m _ ↦ ?_
    refine LieSubmodule.iSup_induction (motive := (· ∈ ⨆ χ : 𝔥 → K, weightSpace M χ)) _
      (hf ▸ LieSubmodule.mem_top m) ?_ (zero_mem _) fun _ _ ↦ add_mem
    rintro i _ ⟨n, rfl⟩
    exact map_iSup_weightSpace_le ((f i).restrictLie 𝔥) (LieSubmodule.mem_map_of_mem
      ((h i).iSup_weightSpace_eq_top ▸ LieSubmodule.mem_top n))
  locallyFiniteSubmodule_eq_top := by
    refine eq_top_iff.2 (hf ▸ iSup_le fun i ↦ ?_)
    rw [← LieModuleHom.map_top, ← (h i).locallyFiniteSubmodule_eq_top]
    exact map_locallyFiniteSubmodule_le (f i) _

/-- *$`O` is closed under quotients*: the target of a surjective morphism out of a module of $`O`
lies in $`O`. -/
theorem of_surjective (hM : IsCategoryO 𝔥 𝔟 M₁) {f : M₁ →ₗ⁅K,L⁆ M}
    (hf : Function.Surjective f) : IsCategoryO 𝔥 𝔟 M :=
  of_range_sup_range_eq_top hM hM f f (by rw [sup_idem, (LieModuleHom.range_eq_top f).2 hf])

/-- *$`O` is closed under quotients*: the quotient of a module of $`O` by a Lie submodule lies in
$`O`. -/
theorem quotient (hM : IsCategoryO 𝔥 𝔟 M) (N : LieSubmodule K L M) : IsCategoryO 𝔥 𝔟 (M ⧸ N) :=
  hM.of_surjective (LieSubmodule.Quotient.surjective_mk' N)

/-- *$`O` is closed under finite direct sums*: the product of two modules of $`O` lies in $`O`. -/
theorem prod (h₁ : IsCategoryO 𝔥 𝔟 M₁) (h₂ : IsCategoryO 𝔥 𝔟 M₂) :
    IsCategoryO 𝔥 𝔟 (M₁ × M₂) :=
  of_range_sup_range_eq_top h₁ h₂ (LieModuleHom.inl K L M₁ M₂) (LieModuleHom.inr K L M₁ M₂) <|
    eq_top_iff.2 fun p _ ↦
      (LieSubmodule.mem_sup _ _ _).2 ⟨(p.1, 0), ⟨p.1, LieModuleHom.inl_apply _⟩, (0, p.2),
        ⟨p.2, LieModuleHom.inr_apply _⟩, by simp⟩

/-- *$`O` is closed under finite direct sums*: the direct sum of a finite family of modules of $`O`
lies in $`O`. -/
theorem directSum {ι : Type*} [Finite ι] {N : ι → Type w₁}
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] [∀ i, LieRingModule L (N i)]
    [∀ i, LieModule K L (N i)] (h : ∀ i, IsCategoryO 𝔥 𝔟 (N i)) :
    IsCategoryO 𝔥 𝔟 (⨁ i, N i) := by
  classical
  refine of_iSup_range_eq_top h (DirectSum.lieModuleOf K ι L N) <| eq_top_iff.2 fun x _ ↦
    DirectSum.induction_on x (zero_mem _) (fun i n ↦ LieSubmodule.mem_iSup_of_mem i ⟨n, rfl⟩)
      fun _ _ ↦ add_mem

/-- *$`O` is closed under submodules*: the source of an injective morphism into a module of $`O`
lies in $`O`. -/
theorem of_injective (hM : IsCategoryO 𝔥 𝔟 M) {f : M₁ →ₗ⁅K,L⁆ M} (hf : Function.Injective f) :
    IsCategoryO 𝔥 𝔟 M₁ where
  exists_finset_lieSpan_eq_top :=
    f.exists_finset_lieSpan_eq_top_of_injective hf hM.exists_finset_lieSpan_eq_top
  iSup_weightSpace_eq_top := by
    let f𝔥 := f.restrictLie 𝔥
    have hf𝔥 : Function.Injective f𝔥 := by rwa [LieModuleHom.coe_restrictLie]
    refine eq_top_iff.2 fun m _ ↦ ?_
    -- The image of `m` is a sum of weight vectors lying in the image of `f`, so each of them is
    -- the image of a weight vector.
    have hm : f m ∈ f𝔥.range ⊓ ⨆ χ : 𝔥 → K, weightSpace M χ :=
      (LieSubmodule.mem_inf _ _ _).2
        ⟨⟨m, rfl⟩, hM.iSup_weightSpace_eq_top ▸ LieSubmodule.mem_top (f m)⟩
    have hmap : f𝔥.range ⊓ ⨆ χ : 𝔥 → K, weightSpace M χ =
        (⨆ χ : 𝔥 → K, weightSpace M₁ χ).map f𝔥 := by
      rw [LieSubmodule.inf_iSup_weightSpace, LieSubmodule.map_iSup]
      exact iSup_congr fun χ ↦ by rw [map_weightSpace_eq_of_injective χ hf𝔥, inf_comm]
    obtain ⟨m', hm', hfm'⟩ := (LieSubmodule.mem_map _).1 (hmap ▸ hm)
    exact hf𝔥 hfm' ▸ hm'
  locallyFiniteSubmodule_eq_top := by
    refine eq_top_iff.2 fun m _ ↦ comap_locallyFiniteSubmodule_le hf _ ?_
    rw [LieSubmodule.mem_comap, hM.locallyFiniteSubmodule_eq_top]
    exact LieSubmodule.mem_top _

/-- *$`O` is closed under submodules*: a Lie submodule of a module of $`O` lies in $`O`. -/
theorem lieSubmodule (hM : IsCategoryO 𝔥 𝔟 M) (N : LieSubmodule K L M) : IsCategoryO 𝔥 𝔟 N :=
  hM.of_injective N.injective_incl

end IsCategoryO

/-- *The finite-dimensional objects of $`O`*: a finite-dimensional module lies in $`O` exactly when
it is the sum of its {lean}`𝔥`-weight spaces, finite generation and local finiteness being
automatic. -/
theorem isCategoryO_iff_of_finiteDimensional [FiniteDimensional K M] :
    IsCategoryO 𝔥 𝔟 M ↔ ⨆ χ : 𝔥 → K, weightSpace M χ = ⊤ := by
  refine ⟨IsCategoryO.iSup_weightSpace_eq_top, fun h ↦ ⟨?_, h, ?_⟩⟩
  · classical
    refine ⟨Finset.univ.image (Module.finBasis K M), ?_⟩
    rw [← LieSubmodule.toSubmodule_eq_top, eq_top_iff, ← (Module.finBasis K M).span_eq]
    refine (Submodule.span_mono ?_).trans LieSubmodule.submodule_span_le_lieSpan
    simp
  · exact eq_top_iff.2 fun m _ ↦ mem_locallyFiniteSubmodule.2
      ⟨⊤, Module.Finite.fg_top, fun _ _ _ _ ↦ Submodule.mem_top, Submodule.mem_top⟩

end TauCeti
