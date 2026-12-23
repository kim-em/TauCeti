/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.KrullDimension.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Hypersurface sections of closed subsets of projective space

Let $`N` be a finite-dimensional vector space over a field $`k`, let
$`\mathbb{P} = \operatorname{Proj}(\operatorname{Sym} N)` be the projective space of lines in its
dual, and let $`f \in \operatorname{Sym} N` be homogeneous of positive degree, with zero locus
$`H = V_+(f)`, the complement of the standard open $`D_+(f)`. For a closed subset
$`Z \subseteq \mathbb{P}` of dimension $`d \ge 1`:

* $`Z \cap H` is nonempty, and has dimension at least $`d - 1`;
* if $`Z` is irreducible and not contained in $`H`, then $`Z \cap H` has dimension exactly $`d - 1`.

For a nonzero linear form $`f`, $`H` is a hyperplane. The hypothesis $`d \ge 1` cannot be dropped: a
point of $`\mathbb{P}` outside $`H` is a closed subset of dimension $`0` that does not meet $`H`.

Nonemptiness comes from properness: a closed subset of $`\mathbb{P}` missing $`H` lies in the affine
open $`D_+(f)`, and a closed subset of an affine open of a scheme proper over $`k` has dimension at
most $`0` ({name}`AlgebraicGeometry.IsAffineOpen.topologicalKrullDim_le_zero_of_subset`). For the
dimension bound, take an irreducible component $`C` of $`Z` of positive dimension, a point
$`x \in C \cap H` and a linear form $`\mathcal{l}` with $`x \in D_+(\mathcal{l})`. On the chart
$`D_+(\mathcal{l}) = \operatorname{Spec} (\operatorname{Sym} N)_(\mathcal{l}_)`, the set $`H` is the
zero locus of the single function $`f / \mathcal{l}^m`, for $`m` the degree of $`f`, so by Krull's
principal ideal theorem $`\dim C \le \dim (C \cap H) + 1`
({name}`TauCeti.AlgebraicGeometry.topologicalKrullDim_le_topologicalKrullDim_inter_add_one`). The
upper bound for an irreducible $`Z \not\subseteq H` holds because $`Z \cap H` is then a proper
closed subset of $`Z`.

## Main results

All in the namespace TauCeti.SymmetricAlgebra:

* {forward (full := TauCeti.SymmetricAlgebra.topologicalKrullDim_le_zero_of_subset_basicOpen)}`topologicalKrullDim_le_zero_of_subset_basicOpen`:
  a closed subset of $`\mathbb{P}` contained in $`D_+(f)` has dimension at most $`0`.
* {forward (full := TauCeti.SymmetricAlgebra.nonempty_inter_compl_basicOpen)}`nonempty_inter_compl_basicOpen`:
  a closed subset of $`\mathbb{P}` of dimension at least $`1` meets $`V_+(f)`.
* {forward (full := TauCeti.SymmetricAlgebra.topologicalKrullDim_le_topologicalKrullDim_inter_compl_basicOpen_add_one)}`topologicalKrullDim_le_topologicalKrullDim_inter_compl_basicOpen_add_one`:
  for such a subset $`Z`, $`\dim Z \le \dim (Z \cap V_+(f)) + 1`.
* {forward (full := TauCeti.SymmetricAlgebra.topologicalKrullDim_inter_compl_basicOpen_add_one_of_isIrreducible)}`topologicalKrullDim_inter_compl_basicOpen_add_one_of_isIrreducible`:
  if moreover $`Z` is irreducible and not contained in $`V_+(f)`, then
  $`\dim (Z \cap V_+(f)) + 1 = \dim Z`.

## References

* J. S. Milne, _Algebraic Groups_, online notes v2.00, the dimension of a hyperplane section in
  the proof of Proposition 21.20.
* R. Hartshorne, _Algebraic Geometry_, Exercise I.1.8 and Theorem I.7.2.
-/

public section

open CategoryTheory AlgebraicGeometry Topology PrimeSpectrum

namespace TauCeti.SymmetricAlgebra

universe u

variable {k N : Type u} [Field k] [AddCommMonoid N] [Module k N] [Module.Finite k N]
  {f : _root_.SymmetricAlgebra k N} {m : ℕ}

/-- A closed subset of the projective space $`\operatorname{Proj}(\operatorname{Sym} N)` contained
in the standard open $`D_+(f)` of a homogeneous element {lean}`f` of positive degree has Krull
dimension at most $`0`. -/
theorem topologicalKrullDim_le_zero_of_subset_basicOpen
    (hf : f ∈ homogeneousSubmodule k N m) (hm : 0 < m)
    {Z : Set (Proj (homogeneousSubmodule k N))} (hZ : IsClosed Z)
    (hZf : Z ⊆ Proj.basicOpen (homogeneousSubmodule k N) f) :
    topologicalKrullDim Z ≤ 0 :=
  (Proj.isAffineOpen_basicOpen _ f hf hm).topologicalKrullDim_le_zero_of_subset
    (projToSpec k N) hZ hZf

/-- A closed subset of dimension at least $`1` of the projective space
$`\operatorname{Proj}(\operatorname{Sym} N)` meets the hypersurface $`V_+(f)`, the complement of
$`D_+(f)`, of every homogeneous element {lean}`f` of positive degree. -/
theorem nonempty_inter_compl_basicOpen
    (hf : f ∈ homogeneousSubmodule k N m) (hm : 0 < m)
    {Z : Set (Proj (homogeneousSubmodule k N))} (hZ : IsClosed Z)
    (hZd : 1 ≤ topologicalKrullDim Z) :
    (Z ∩ (Proj.basicOpen (homogeneousSubmodule k N) f : Set _)ᶜ).Nonempty := by
  refine Set.inter_compl_nonempty_iff.mpr fun hZf ↦ ?_
  exact absurd (hZd.trans (topologicalKrullDim_le_zero_of_subset_basicOpen hf hm hZ hZf))
    (by decide)

/-- The irreducible case of
{forward}`TauCeti.SymmetricAlgebra.topologicalKrullDim_le_topologicalKrullDim_inter_compl_basicOpen_add_one`,
computed on a standard chart of a linear form. -/
private theorem topologicalKrullDim_le_of_isIrreducible
    (hf : f ∈ homogeneousSubmodule k N m) (hm : 0 < m)
    {Z : Set (Proj (homogeneousSubmodule k N))} (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (hZd : 1 ≤ topologicalKrullDim Z) :
    topologicalKrullDim Z ≤
      topologicalKrullDim ↥(Z ∩ (Proj.basicOpen (homogeneousSubmodule k N) f : Set _)ᶜ) + 1 := by
  obtain ⟨x, hxZ, hxH⟩ := nonempty_inter_compl_basicOpen hf hm hZc hZd
  -- `x` lies in the standard chart `D₊(ℓ)` of some linear form `ℓ = ι v`.
  have hx : x ∈ (⊤ : (Proj (homogeneousSubmodule k N)).Opens) := trivial
  rw [← iSup_basicOpen_ι_eq_top k N (id : N → N) (by simp)] at hx
  obtain ⟨v, hv⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hv1 := ι_mem_homogeneousSubmodule k N v
  let g := Proj.awayι (homogeneousSubmodule k N) _ hv1 one_pos
  have hrange : Set.range g =
      Proj.basicOpen (homogeneousSubmodule k N) (_root_.SymmetricAlgebra.ι k N v) := by
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
  -- On the chart, `V₊(f)` is the zero locus of the single function `f / ℓ ^ m`.
  refine AlgebraicGeometry.topologicalKrullDim_le_topologicalKrullDim_inter_add_one
    (projToSpec k N) g (HomogeneousLocalization.Away.isLocalizationElem hv1 hf) hZ hZc ?_
    ⟨x, ⟨hxZ, hxH⟩, by simpa [hrange] using hv⟩
  have := Proj.awayι_preimage_basicOpen (homogeneousSubmodule k N) hv1 one_pos hf hm
  refine Set.ext fun y ↦ (not_congr (SetLike.ext_iff.mp this y)).trans ?_
  -- The carrier of `Spec R` is `PrimeSpectrum R` by definition.
  exact ((mem_basicOpen _ y).not.trans not_not).trans
    (Set.singleton_subset_iff.symm.trans (mem_zeroLocus y _).symm)

/-- *Dimension of a hypersurface section.* Let {lean}`Z` be a closed subset of dimension at least
$`1` of the projective space $`\operatorname{Proj}(\operatorname{Sym} N)`, and let {lean}`f` be
homogeneous of positive degree. Then the hypersurface section $`Z \cap V_+(f)` has dimension at
least $`\dim Z - 1`; it is nonempty by
{name}`TauCeti.SymmetricAlgebra.nonempty_inter_compl_basicOpen`. -/
theorem topologicalKrullDim_le_topologicalKrullDim_inter_compl_basicOpen_add_one
    (hf : f ∈ homogeneousSubmodule k N m) (hm : 0 < m)
    {Z : Set (Proj (homogeneousSubmodule k N))} (hZ : IsClosed Z)
    (hZd : 1 ≤ topologicalKrullDim Z) :
    topologicalKrullDim Z ≤
      topologicalKrullDim ↥(Z ∩ (Proj.basicOpen (homogeneousSubmodule k N) f : Set _)ᶜ) + 1 := by
  set H : Set (Proj (homogeneousSubmodule k N)) :=
    (Proj.basicOpen (homogeneousSubmodule k N) f : Set _)ᶜ
  obtain ⟨x, hx⟩ := nonempty_inter_compl_basicOpen hf hm hZ hZd
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ H) :=
    topologicalKrullDim_nonneg_iff.mpr ⟨⟨x, hx⟩⟩
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine iSup_le fun C ↦ ?_
  -- Each irreducible component `C` of `Z` is an irreducible closed subset of the projective space.
  let C' : Set (Proj (homogeneousSubmodule k N)) := Subtype.val '' C.val
  have hC' : IsIrreducible C' := C.property.1.image _ continuous_subtypeVal.continuousOn
  have hC'c : IsClosed C' := hZ.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ C.property)
  rw [(IsEmbedding.subtypeVal.homeomorphImage C.val).isHomeomorph.topologicalKrullDim_eq]
  by_cases h1 : 1 ≤ topologicalKrullDim C'
  · refine (topologicalKrullDim_le_of_isIrreducible hf hm hC' hC'c h1).trans ?_
    gcongr
    exact (IsEmbedding.inclusion (Set.inter_subset_inter_left _
      (Subtype.coe_image_subset _ _))).isInducing.topologicalKrullDim_le
  · -- A component of dimension `0` is bounded through the nonemptiness of `Z ∩ H`.
    calc topologicalKrullDim C' ≤ 0 + 1 := by simpa using (not_le.mp h1).le
      _ ≤ topologicalKrullDim ↥(Z ∩ H) + 1 := by gcongr

/-- *Dimension of a hypersurface section of an irreducible closed subset.* Let {lean}`Z` be an
irreducible closed subset of dimension at least $`1` of the projective space
$`\operatorname{Proj}(\operatorname{Sym} N)`, and let {lean}`f` be homogeneous of positive degree
with $`Z \not\subseteq V_+(f)`. Then $`\dim (Z \cap V_+(f)) + 1 = \dim Z`. -/
theorem topologicalKrullDim_inter_compl_basicOpen_add_one_of_isIrreducible
    (hf : f ∈ homogeneousSubmodule k N m) (hm : 0 < m)
    {Z : Set (Proj (homogeneousSubmodule k N))} (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (hZd : 1 ≤ topologicalKrullDim Z)
    (hZf : ¬ Z ⊆ (Proj.basicOpen (homogeneousSubmodule k N) f : Set _)ᶜ) :
    topologicalKrullDim ↥(Z ∩ (Proj.basicOpen (homogeneousSubmodule k N) f : Set _)ᶜ) + 1 =
      topologicalKrullDim Z :=
  le_antisymm (hZ.topologicalKrullDim_add_one_le
      (hZc.inter (Proj.basicOpen _ f).isOpen.isClosed_compl)
      ⟨Set.inter_subset_left, fun h ↦ hZf (h.trans Set.inter_subset_right)⟩)
    (topologicalKrullDim_le_of_isIrreducible hf hm hZ hZc hZd)

end TauCeti.SymmetricAlgebra
