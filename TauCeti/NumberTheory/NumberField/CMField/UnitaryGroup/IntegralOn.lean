/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.Image
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Levels at a set of places and representatives of their cosets

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` its finite adelic unitary group and
$`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})` its integral subgroup. For a set $`A` of finite
places, the *level at $`A`* $`K_A`
({forward_lean (ns := TauCeti.finiteAdelicUnitaryGroup)}`integralOn E ι A`) is the subgroup of the
$`g \in G_f` whose component $`g_w` lies in $`\operatorname{GL}_n(\mathcal{O}_w)` at every place
$`w \in A`. It contains $`K_0`, so it is open, and it only depends on
$`A \cup \operatorname{conj}(A)`, because the components of $`g \in G_f` at $`w` and at
$`\operatorname{conj}(w)` determine each other.

Write $`G_f^A` for the elements of $`G_f` supported on $`A \cup \operatorname{conj}(A)`
({forward_lean (ns := TauCeti.finiteAdelicUnitaryGroup)}`supportedOn E ι (A ∪ IsDedekindDomain.HeightOneSpectrum.conjPlace ⁻¹' A)`).
Every coset $`q \in G_f/K_A` has a representative in $`G_f^A`: the cut along
$`A \cup \operatorname{conj}(A)` of a chosen member of $`q`, which agrees with that member at the
places of $`A \cup \operatorname{conj}(A)` and is $`1` elsewhere
({forward}`TauCeti.finiteAdelicUnitaryGroup.cosetRep`). Sums over $`G_f/K_A` indexed by these
representatives, such as series of translates $`\Sigma_q c(r(q)) y(g r(q))`, therefore only involve
elements with components at the places of $`A \cup \operatorname{conj}(A)`. Two elements of $`G_f^A`
represent the same coset exactly when they differ by an element of $`K_0 \cap G_f^A`; the
representative of $`q` lies in $`K_0` exactly when $`q` is the trivial coset.

If $`A_2` is disjoint from $`A_1 \cup \operatorname{conj}(A_1)`, the cosets of the level at
$`A_1 \cup A_2` are the pairs of a coset at $`A_1` and a coset at $`A_2`
({forward}`TauCeti.finiteAdelicUnitaryGroup.quotientIntegralOnUnionEquiv`), and the coset of a pair
is represented by the product of the representatives
({forward}`TauCeti.finiteAdelicUnitaryGroup.bijective_mk_cosetRep_mul`). This is what makes sums
over the cosets of $`K_A` multiplicative over disjoint sets of places.

## Main definitions

* {forward_lean (ns := TauCeti.finiteAdelicUnitaryGroup)}`integralOn E ι A`: the level $`K_A`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.cosetRep` $`q`: the representative of $`q \in G_f/K_A`
  supported on $`A \cup \operatorname{conj}(A)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.quotientIntegralOnUnionEquiv`: for $`A_2` disjoint from
  $`A_1 \cup \operatorname{conj}(A_1)`, the bijection
  $`G_f/K_{A_1 \cup A_2} \simeq G_f/K_{A_1} \times G_f/K_{A_2}`.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.integralOn_univ`: the level at all finite places is
  $`K_0`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn`: if
  $`g \in K_A`, every entry of $`g` is integral at every place $`w \in A`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.integralOn_union_preimage_conjPlace`:
  $`K_{A \cup \operatorname{conj}(A)} = K_A`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.isOpen_integralOn`: $`K_A` is open.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_comap_proj`: the level at
  $`\{w, \operatorname{conj}(w)\}` is the preimage of $`\operatorname{GL}_n(\mathcal{O}_w)` under
  $`\operatorname{proj}(E, \iota, w)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.mk_cosetRep`:
  {forward}`TauCeti.finiteAdelicUnitaryGroup.cosetRep` $`q` represents $`q`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.mk_eq_mk_iff_of_mem_supportedOn`: two elements of
  $`G_f^A` represent the same coset of $`K_A` exactly when they differ by an element of
  $`K_0 \cap G_f^A`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.cosetRep_mem_integralAdelicUnitaryGroup_iff`: the
  representative of $`q` lies in $`K_0` exactly when $`q` is the trivial coset.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.mk_mul_eq_mk_iff`: for $`A_2` disjoint from
  $`A_1 \cup \operatorname{conj}(A_1)`, a product $`u_1 u_2` with $`u_i \in G_f^{A_i}` represents
  the coset of $`g` at $`A_1 \cup A_2` exactly when each $`u_i` represents the coset of $`g` at
  $`A_i`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.bijective_mk_cosetRep_mul`: for such $`A_1`, $`A_2`,
  the map $`(q_1, q_2) \mapsto r(q_1) r(q_2) K_{A_1 \cup A_2}` is a bijection
  $`G_f/K_{A_1} \times G_f/K_{A_2} \to G_f/K_{A_1 \cup A_2}`.

## Attribution

The level at a set of places, the representatives of its cosets and the bijection for disjoint sets
of places follow grh-lean's [New.localLevel][Defs-348], [New.SiegelWeil.cosetRep][VC-81],
[New.SiegelWeil.mk\_cosetRep][VC-85],
[New.SiegelWeil.mk\_eq\_mk\_iff\_of\_supportedOn][VC-157],
[New.SiegelWeil.mk\_mul\_eq\_mk\_iff][VC-308] and
[New.SiegelWeil.bijective\_mk\_cosetRep\_mul][VC-326] in the file
[src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean][VacuumCoefficients] of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The
formalization here is written independently, on the supports and cuts of
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support`.

{forward}`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_comap_proj` is adapted from
grh-lean's [New.isLocalRetraction\_ofSplitPlace][CHF-533] in
[src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean][CommutingHeckeFamilies] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[VacuumCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean
[CommutingHeckeFamilies]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Defs-348]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/Defs.lean#L348
[VC-81]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L81
[VC-85]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L85
[VC-157]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L157
[VC-308]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L308
[VC-326]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L326
[CHF-533]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean#L533
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! # The level at a set of places -/

variable (E ι) in
/-- The *level at a set {lean}`A` of finite places*: the subgroup $`K_A` of the elements of $`G_f`
whose component $`g_w` lies in $`\operatorname{GL}_n(\mathcal{O}_w)` at every place $`w \in A`. -/
def integralOn (A : Set (HeightOneSpectrum (𝓞 E))) : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  ⨅ w ∈ A, (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range.comap
    (proj E ι w)

/-- {lean}`g` lies in the level at {lean}`A` exactly when
$`g_w \in \operatorname{GL}_n(\mathcal{O}_w)` at every place $`w \in A`. -/
@[simp low]
theorem mem_integralOn_iff {A : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralOn E ι A ↔ ∀ w ∈ A, proj E ι w g ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  simp only [integralOn, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- If $`g \in K_A`, then every entry of {lean}`g` is integral at every place $`w \in A`. -/
theorem entry_mem_adicCompletionIntegers_of_mem_integralOn {A : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralOn E ι A)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ A) (i j : ι) :
    ((g : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
      Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j w ∈
        w.adicCompletionIntegers E := by
  rw [← proj_apply w g i j]
  exact ((GeneralLinearGroup.mem_range_map_subtype_iff
    (w.adicCompletionIntegers E).toSubring).1 (mem_integralOn_iff.1 hg w hw)).1 i j

/-- The level at a larger set of places is smaller. -/
theorem integralOn_antitone : Antitone (integralOn E ι) := fun _ _ hAB _ hg ↦
  mem_integralOn_iff.2 fun w hw ↦ mem_integralOn_iff.1 hg w (hAB hw)

/-- The level at the empty set of places is all of $`G_f`. -/
@[simp]
theorem integralOn_empty : integralOn E ι ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_integralOn_iff.2 fun _ hw ↦ (Set.notMem_empty _ hw).elim

/-- The level at all finite places is the integral subgroup $`K_0`. -/
@[simp]
theorem integralOn_univ : integralOn E ι Set.univ = integralAdelicUnitaryGroup E ι := by
  ext g
  simp only [mem_integralOn_iff, Set.mem_univ, true_imp_iff,
    mem_integralAdelicUnitaryGroup_iff_forall_place]

/-- The level at $`A \cup B` is the intersection of the levels at {lean}`A` and at {lean}`B`. -/
theorem integralOn_union (A B : Set (HeightOneSpectrum (𝓞 E))) :
    integralOn E ι (A ∪ B) = integralOn E ι A ⊓ integralOn E ι B := by
  rw [integralOn, integralOn, integralOn, iInf_union]

/-- The integral subgroup $`K_0` lies in the level at every set of places. -/
theorem integralAdelicUnitaryGroup_le_integralOn (A : Set (HeightOneSpectrum (𝓞 E))) :
    integralAdelicUnitaryGroup E ι ≤ integralOn E ι A :=
  integralOn_univ (E := E) (ι := ι) ▸ integralOn_antitone (Set.subset_univ A)

/-- The level at the conjugate of {lean}`A` is the level at {lean}`A`. -/
@[simp]
theorem integralOn_preimage_conjPlace (A : Set (HeightOneSpectrum (𝓞 E))) :
    integralOn E ι (conjPlace ⁻¹' A) = integralOn E ι A := by
  ext g
  simp only [mem_integralOn_iff, Set.mem_preimage]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ (proj_conjPlace_mem_range_iff g w).1 (h _ hw)⟩
  rw [← conjPlace_conjPlace w] at hw ⊢
  exact (proj_conjPlace_mem_range_iff g _).2 (h _ hw)

/-- The level at $`A \cup \operatorname{conj}(A)` is the level at {lean}`A`. -/
theorem integralOn_union_preimage_conjPlace (A : Set (HeightOneSpectrum (𝓞 E))) :
    integralOn E ι (A ∪ conjPlace ⁻¹' A) = integralOn E ι A := by
  rw [integralOn_union, integralOn_preimage_conjPlace, inf_idem]

/-- Integrality of $`g \in G_f` on {lean}`({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))` is
equivalent to integrality of $`\operatorname{proj}(E, \iota, w, g)`. -/
theorem integralOn_pair_eq_comap_proj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w, w.conjPlace} =
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range.comap
        (proj E ι w) := by
  ext g
  simp only [mem_integralOn_iff, Subgroup.mem_comap, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h w (Or.inl rfl), fun h v hv ↦ ?_⟩
  rcases hv with rfl | rfl
  · exact h
  · exact (proj_conjPlace_mem_range_iff g w).mpr h

/-- The level at any set of places is open, as it contains the open subgroup $`K_0`. -/
theorem isOpen_integralOn (A : Set (HeightOneSpectrum (𝓞 E))) :
    IsOpen (integralOn E ι A : Set (finiteAdelicUnitaryGroup E ι)) :=
  Subgroup.isOpen_mono (integralAdelicUnitaryGroup_le_integralOn A)
    (isOpen_integralAdelicUnitaryGroup E ι)

/-- Membership in the level at {lean}`A` only sees the components at the places of {lean}`A`: if
{lean}`k` is trivial at every place of {lean}`A`, then $`a k b \in K_A` exactly when $`a b \in K_A`.
-/
theorem mul_mul_mem_integralOn_iff {A : Set (HeightOneSpectrum (𝓞 E))}
    {k : finiteAdelicUnitaryGroup E ι} (hk : ∀ w ∈ A, proj E ι w k = 1)
    {a b : finiteAdelicUnitaryGroup E ι} :
    a * k * b ∈ integralOn E ι A ↔ a * b ∈ integralOn E ι A := by
  simp only [mem_integralOn_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [map_mul, map_mul, hk w hw, mul_one, map_mul]

/-! # Cuts and the cosets of a level -/

/-- Cutting {lean}`g` along a set $`S \supseteq A` stable under conjugation does not change its
coset modulo the level at {lean}`A`. -/
theorem mk_cut {A S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hAS : A ⊆ S)
    (g : finiteAdelicUnitaryGroup E ι) :
    (cut E ι S hS g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = g := by
  refine QuotientGroup.eq.2 (mem_integralOn_iff.2 fun w hw ↦ ?_)
  rw [map_mul, map_inv, proj_cut_of_mem hS g (hAS hw), inv_mul_cancel]
  exact one_mem _

/-- For a set {lean}`S` stable under conjugation, the cut of {lean}`g` along {lean}`S` lies in
$`K_0` exactly when {lean}`g` lies in the level at {lean}`S`. -/
theorem cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    {g : finiteAdelicUnitaryGroup E ι} :
    cut E ι S hS g ∈ integralAdelicUnitaryGroup E ι ↔ g ∈ integralOn E ι S := by
  rw [cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range, mem_integralOn_iff]

/-- Two elements supported on $`A \cup \operatorname{conj}(A)` represent the same coset of the level
at {lean}`A` exactly when they differ by an element of $`K_0` supported on
$`A \cup \operatorname{conj}(A)`. -/
theorem mk_eq_mk_iff_of_mem_supportedOn {A : Set (HeightOneSpectrum (𝓞 E))}
    {u u' : finiteAdelicUnitaryGroup E ι} (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A))
    (hu' : u' ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = u' ↔
      u⁻¹ * u' ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := by
  have hS := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  have hv : u⁻¹ * u' ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := mul_mem (inv_mem hu) hu'
  -- An element supported on `A ∪ conj A` is its own cut there.
  have hK : u⁻¹ * u' ∈ integralAdelicUnitaryGroup E ι ↔ u⁻¹ * u' ∈ integralOn E ι A := by
    conv_lhs => rw [← (cut_eq_self_iff hS).2 hv]
    rw [cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn, integralOn_union_preimage_conjPlace]
  rw [QuotientGroup.eq, Subgroup.mem_inf, hK, and_iff_left hv]

/-! # Representatives of the cosets of a level -/

/-- The *representative of a coset* {lean}`q` of the level at {lean}`A`: the cut along
$`A \cup \operatorname{conj}(A)` of a chosen member of {lean}`q`, with the components of that member
at the places of $`A \cup \operatorname{conj}(A)` and $`1` elsewhere. It represents {lean}`q`
({forward}`mk_cosetRep`) and is supported on $`A \cup \operatorname{conj}(A)`
({forward}`cosetRep_mem_supportedOn`). -/
def cosetRep {A : Set (HeightOneSpectrum (𝓞 E))}
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) : finiteAdelicUnitaryGroup E ι :=
  cut E ι (A ∪ conjPlace ⁻¹' A) (Function.Involutive.preimage_union_preimage conjPlace_conjPlace A)
    q.out

/-- The representative of {lean}`q` is the cut along $`A \cup \operatorname{conj}(A)` of the chosen
member {lean}`q.out`. -/
theorem cosetRep_def {A : Set (HeightOneSpectrum (𝓞 E))}
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    cosetRep q = cut E ι (A ∪ conjPlace ⁻¹' A)
      (Function.Involutive.preimage_union_preimage conjPlace_conjPlace A) q.out :=
  (rfl)

variable {A : Set (HeightOneSpectrum (𝓞 E))}

/-- The representative of {lean}`q` represents {lean}`q`. -/
@[simp]
theorem mk_cosetRep (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = q := by
  rw [cosetRep_def, mk_cut _ Set.subset_union_left, QuotientGroup.out_eq']

/-- Distinct cosets have distinct representatives. -/
theorem cosetRep_injective :
    Function.Injective (cosetRep : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A → _) :=
  Function.LeftInverse.injective mk_cosetRep

/-- The representative of {lean}`q` is supported on $`A \cup \operatorname{conj}(A)`. -/
@[simp]
theorem cosetRep_mem_supportedOn (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    cosetRep q ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := by
  rw [cosetRep_def]
  exact cut_mem_supportedOn _ _

/-- At a place of $`A \cup \operatorname{conj}(A)`, the representative of {lean}`q` has the
component of the chosen member {lean}`q.out`. -/
theorem proj_cosetRep_of_mem (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ A ∪ conjPlace ⁻¹' A) :
    proj E ι w (cosetRep q) = proj E ι w q.out := by
  rw [cosetRep_def, proj_cut_of_mem _ _ hw]

/-- Away from $`A \cup \operatorname{conj}(A)`, the representative of {lean}`q` has component $`1`.
-/
theorem proj_cosetRep_of_notMem (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ A ∪ conjPlace ⁻¹' A) :
    proj E ι w (cosetRep q) = 1 :=
  mem_supportedOn_iff.1 (cosetRep_mem_supportedOn q) w hw

/-- An element {lean}`u` supported on $`A \cup \operatorname{conj}(A)` differs from the
representative of its coset by an element of $`K_0` supported on $`A \cup \operatorname{conj}(A)`.
-/
theorem inv_mul_cosetRep_mem {u : finiteAdelicUnitaryGroup E ι}
    (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    u⁻¹ * cosetRep (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) ∈
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
  (mk_eq_mk_iff_of_mem_supportedOn hu (cosetRep_mem_supportedOn _)).1 (mk_cosetRep _).symm

/-- The representative of {lean}`q` lies in $`K_0` exactly when {lean}`q` is the trivial coset
$`K_A`. -/
theorem cosetRep_mem_integralAdelicUnitaryGroup_iff
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    cosetRep q ∈ integralAdelicUnitaryGroup E ι ↔
      q = ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
  rw [cosetRep_def, cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn,
    integralOn_union_preimage_conjPlace, QuotientGroup.out_mem_iff]

/-! # Cosets at two disjoint sets of places -/

section Union

variable {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))}

/-- *Cosets at two disjoint sets of places.* Let {lean}`A₂` be disjoint from
$`A_1 \cup \operatorname{conj}(A_1)`, and let {lean}`u₁`, {lean}`u₂` be supported on
$`A_1 \cup \operatorname{conj}(A_1)` and on $`A_2 \cup \operatorname{conj}(A_2)`. Then $`u_1 u_2`
represents the coset of {lean}`g` modulo the level at $`A_1 \cup A_2` exactly when {lean}`u₁`
represents the coset of {lean}`g` modulo the level at {lean}`A₁` and {lean}`u₂` represents the coset
of {lean}`g` modulo the level at {lean}`A₂`. -/
theorem mk_mul_eq_mk_iff (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    {u₁ u₂ : finiteAdelicUnitaryGroup E ι} (hu₁ : u₁ ∈ supportedOn E ι (A₁ ∪ conjPlace ⁻¹' A₁))
    (hu₂ : u₂ ∈ supportedOn E ι (A₂ ∪ conjPlace ⁻¹' A₂)) (g : finiteAdelicUnitaryGroup E ι) :
    ((u₁ * u₂ : finiteAdelicUnitaryGroup E ι) : finiteAdelicUnitaryGroup E ι ⧸
        integralOn E ι (A₁ ∪ A₂)) = g ↔
      (u₁ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) = g ∧
        (u₂ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) = g := by
  -- At the places of `A₁` the component of `u₂` is `1`, and at those of `A₂` that of `u₁` is.
  have h₁ (w) (hw : w ∈ A₁) : proj E ι w ((u₁ * u₂)⁻¹ * g) = proj E ι w (u₁⁻¹ * g) := by
    have hu₂w := mem_supportedOn_iff.1 hu₂ w <| Set.disjoint_left.1
      (Function.Involutive.disjoint_union_preimage conjPlace_conjPlace h) hw
    simp only [_root_.mul_inv_rev, map_mul, map_inv, hu₂w, inv_one, one_mul]
  have h₂ (w) (hw : w ∈ A₂) : proj E ι w ((u₁ * u₂)⁻¹ * g) = proj E ι w (u₂⁻¹ * g) := by
    have hu₁w := mem_supportedOn_iff.1 hu₁ w (Set.disjoint_right.1 h hw)
    simp only [_root_.mul_inv_rev, map_mul, map_inv, hu₁w, inv_one, mul_one]
  simp only [QuotientGroup.eq, mem_integralOn_iff, Set.mem_union, or_imp, forall_and]
  exact and_congr (forall₂_congr fun w hw ↦ by rw [h₁ w hw])
    (forall₂_congr fun w hw ↦ by rw [h₂ w hw])

variable (E ι) in
/-- *The cosets at two disjoint sets of places.* If {lean}`A₂` is disjoint from
$`A_1 \cup \operatorname{conj}(A_1)`, the natural map
$`G_f/K_{A_1 \cup A_2} \to G_f/K_{A_1} \times G_f/K_{A_2}` is a bijection; its inverse sends
$`(q_1, q_2)` to the coset of $`r(q_1) r(q_2)` ({forward}`quotientIntegralOnUnionEquiv_symm_apply`).
-/
def quotientIntegralOnUnionEquiv (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) :
    finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ≃
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
        (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) where
  toFun q := (Subgroup.quotientMapOfLE (integralOn_antitone Set.subset_union_left) q,
    Subgroup.quotientMapOfLE (integralOn_antitone Set.subset_union_right) q)
  invFun p := ((cosetRep p.1 * cosetRep p.2 : finiteAdelicUnitaryGroup E ι) :
    finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂))
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    simp only [Subgroup.quotientMapOfLE_apply_mk]
    exact (mk_mul_eq_mk_iff h (cosetRep_mem_supportedOn _) (cosetRep_mem_supportedOn _) g).2
      ⟨mk_cosetRep _, mk_cosetRep _⟩
  right_inv p := by
    obtain ⟨h₁, h₂⟩ := (mk_mul_eq_mk_iff h (cosetRep_mem_supportedOn p.1)
      (cosetRep_mem_supportedOn p.2) (cosetRep p.1 * cosetRep p.2)).1 rfl
    rw [mk_cosetRep] at h₁ h₂
    simp only [Subgroup.quotientMapOfLE_apply_mk, ← h₁, ← h₂]

/-- The bijection of cosets at two disjoint sets of places sends the coset of {lean}`g` to the pair
of its cosets. -/
@[simp]
theorem quotientIntegralOnUnionEquiv_apply_mk (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (g : finiteAdelicUnitaryGroup E ι) :
    quotientIntegralOnUnionEquiv E ι h g = ((g : finiteAdelicUnitaryGroup E ι ⧸
      integralOn E ι A₁), (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂)) := by
  simp only [quotientIntegralOnUnionEquiv, Equiv.coe_fn_mk, Subgroup.quotientMapOfLE_apply_mk]

/-- The inverse of the bijection of cosets at two disjoint sets of places sends $`(q_1, q_2)` to the
coset of the product of the representatives. -/
@[simp]
theorem quotientIntegralOnUnionEquiv_symm_apply (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂)) :
    (quotientIntegralOnUnionEquiv E ι h).symm p =
      ((cosetRep p.1 * cosetRep p.2 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂)) := by
  simp only [quotientIntegralOnUnionEquiv, Equiv.coe_fn_symm_mk]

/-- *Products of representatives.* If {lean}`A₂` is disjoint from
$`A_1 \cup \operatorname{conj}(A_1)`, then $`(q_1, q_2) \mapsto r(q_1) r(q_2) K_{A_1 \cup A_2}` is a
bijection $`G_f/K_{A_1} \times G_f/K_{A_2} \to G_f/K_{A_1 \cup A_2}`. -/
theorem bijective_mk_cosetRep_mul (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) :
    Function.Bijective fun p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
        (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) ↦
      ((cosetRep p.1 * cosetRep p.2 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂)) :=
  (quotientIntegralOnUnionEquiv E ι h).symm.bijective

end Union

end TauCeti.finiteAdelicUnitaryGroup
