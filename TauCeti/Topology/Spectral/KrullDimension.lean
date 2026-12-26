/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.Topology.KrullDimension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Krull dimension of boundaries in spectral spaces

Let $`S` be a pro-constructible subset of a spectral space $`X`, contained in an open subset $`V`.
The closure of $`S` is the set of specializations of points of $`S`, so every point of the boundary
piece $`\operatorname{closure}(S) \setminus V` is a specialization of a point of $`S`, which lies
outside this closed set. Hence $`\operatorname{closure}(S) \setminus V` contains no irreducible
component of $`\operatorname{closure}(S)`, and
$`\operatorname{topologicalKrullDim}(\operatorname{closure}(S) \setminus V) + 1 \le \operatorname{topologicalKrullDim}(\operatorname{closure}(S))`.
No noetherianity or finiteness is needed; for Noetherian spaces the analogous strict bound for
locally closed subsets is
{name (scope := "TauCeti.Topology.KrullDimension.ClosedCover")}`IsLocallyClosed.topologicalKrullDim_closure_sdiff_lt`.

The case used for cohomological dimension bounds on spatial diamonds has a closed subset $`Z`, the
complement of an open subset on which a sheaf vanishes, and a quasi-compact open $`V`. The
intersection $`V \cap Z` is pro-constructible, and the boundary
$`\operatorname{closure}(V \cap Z) \setminus V` of the stratum $`V \cap Z` has dimension strictly
smaller than $`Z` whenever $`Z` is nonempty of finite dimension. This is what makes an induction on
the dimension of the support terminate.

## Main declarations

* {forward}`TauCeti.IsProConstructible.topologicalKrullDim_closure_sdiff_add_one_le`: for $`S`
  pro-constructible and contained in an open $`V`,
  $`\operatorname{topologicalKrullDim}(\operatorname{closure}(S) \setminus V) + 1 \le \operatorname{topologicalKrullDim}(\operatorname{closure}(S))`.
* {forward}`IsCompact.topologicalKrullDim_closure_inter_sdiff_add_one_le`: for a quasi-compact open
  $`V` and a closed $`Z`,
  $`\operatorname{topologicalKrullDim}(\operatorname{closure}(V \cap Z) \setminus V) + 1 \le \operatorname{topologicalKrullDim}(Z)`.
* {forward}`IsCompact.topologicalKrullDim_closure_inter_sdiff_lt`: the strict inequality
  $`\operatorname{topologicalKrullDim}(\operatorname{closure}(V \cap Z) \setminus V) < \operatorname{topologicalKrullDim}(Z)`
  when $`Z` is nonempty of finite dimension.

## References

* P. Scholze, _Étale cohomology of diamonds_, arXiv:1709.07343, Lemma 2.4 and the proof of
  Proposition 21.11.
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [QuasiSober X] [PrespectralSpace X]
  [QuasiSeparatedSpace X]

namespace TauCeti.IsProConstructible

variable {S V : Set X}

/-- If a pro-constructible subset {lean}`S` of a spectral space lies in an open subset {lean}`V`,
the part {lean}`closure S \ V` of its closure outside {lean}`V` satisfies
$`\operatorname{topologicalKrullDim}(\operatorname{closure}(S) \setminus V) + 1 \le \operatorname{topologicalKrullDim}(\operatorname{closure}(S))`:
each of its points is a specialization of a point of {lean}`S`, which lies outside it. -/
theorem topologicalKrullDim_closure_sdiff_add_one_le (hS : IsProConstructible S) (hV : IsOpen V)
    (hSV : S ⊆ V) :
    topologicalKrullDim ↥(closure S \ V) + 1 ≤ topologicalKrullDim ↥(closure S) := by
  have : QuasiSober ↥(closure S) := isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober
  -- Work inside `closure S`, where `closure S \ V` is the closed preimage of `Vᶜ`.
  have hB : IsClosed ((Subtype.val : closure S → X) ⁻¹' Vᶜ) :=
    hV.isClosed_compl.preimage continuous_subtypeVal
  have h := hB.topologicalKrullDim_add_one_le_of_forall_exists_specializes fun y _ ↦ by
    have hy' : y.val ∈ {y | ∃ x ∈ S, x ⤳ y} := hS.closure_eq_setOfPred_specializes ▸ y.property
    obtain ⟨x, hxS, hxy⟩ := hy'
    exact ⟨⟨x, subset_closure hxS⟩, fun hx ↦ hx (hSV hxS),
      IsInducing.subtypeVal.specializes_iff.mp hxy⟩
  rwa [IsEmbedding.subtypeVal.topologicalKrullDim_preimage, Subtype.range_coe, inter_comm,
    ← sdiff_eq] at h

end TauCeti.IsProConstructible

namespace IsCompact

variable {V Z : Set X}

/-- For a quasi-compact open subset {lean}`V` and a closed subset {lean}`Z` of a spectral space, the
boundary {lean}`closure (V ∩ Z) \ V` of the stratum $`V \cap Z` satisfies
$`\operatorname{topologicalKrullDim}(\operatorname{closure}(V \cap Z) \setminus V) + 1 \le \operatorname{topologicalKrullDim}(Z)`.
-/
theorem topologicalKrullDim_closure_inter_sdiff_add_one_le (hVc : IsCompact V) (hV : IsOpen V)
    (hZ : IsClosed Z) :
    topologicalKrullDim ↥(closure (V ∩ Z) \ V) + 1 ≤ topologicalKrullDim Z := by
  have hS := (hVc.isProConstructible hV).inter hZ.isProConstructible
  have hcl : closure (V ∩ Z) ⊆ Z := closure_minimal inter_subset_right hZ
  exact (hS.topologicalKrullDim_closure_sdiff_add_one_le hV inter_subset_left).trans
    (IsEmbedding.inclusion hcl).isInducing.topologicalKrullDim_le

/-- For a quasi-compact open subset {lean}`V` and a nonempty closed subset {lean}`Z` of finite Krull
dimension in a spectral space, the boundary {lean}`closure (V ∩ Z) \ V` of the stratum $`V \cap Z`
has strictly smaller Krull dimension than {lean}`Z`. -/
theorem topologicalKrullDim_closure_inter_sdiff_lt (hVc : IsCompact V) (hV : IsOpen V)
    (hZ : IsClosed Z) (hZne : Z.Nonempty) (hZd : topologicalKrullDim Z ≠ ⊤) :
    topologicalKrullDim ↥(closure (V ∩ Z) \ V) < topologicalKrullDim Z := by
  have h := hVc.topologicalKrullDim_closure_inter_sdiff_add_one_le hV hZ
  -- A nonempty space has Krull dimension at least the codimension of any of its points, so the
  -- dimension of `Z` is a natural number.
  obtain ⟨z⟩ := hZne.to_subtype
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot (TauCeti.coheight_le_topologicalKrullDim z))
  have hm' : m ≠ ⊤ := by
    rintro rfl
    exact hZd hm.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hm'
  rw [← hm] at h ⊢
  exact ENat.WithBot.add_one_le_natCast_iff.mp h

end IsCompact
