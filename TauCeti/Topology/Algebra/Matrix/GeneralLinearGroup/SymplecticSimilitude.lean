/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
-- Non-public, used only in the proofs: the neighbourhood basis of principal congruence kernels of
-- `GL` and its entrywise description, open embeddings of `GL` along open embeddings of rings, the
-- adic topology of a compact noetherian local ring, unipotent symplectic block matrices and
-- truncation modulo `p ^ n`.
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Ring.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of the symplectic similitude group and its congruence levels

For a topological commutative ring $`R`, the symplectic similitude group
$`\operatorname{GSp}(l \oplus l, R)` carries the subspace topology of
$`\operatorname{GL} (l \oplus l) R`, itself topologized as the unit group of the matrix ring. Over a
Hausdorff ring it is closed in $`\operatorname{GL} (l \oplus l) R`, so it is compact when $`R` is
compact. An open embedding of rings $`f` from $`R` to $`S`, such as
$`\mathbb{Z}_p \to \mathbb{Q}_p`, induces an open embedding
$`\operatorname{GSp}(l \oplus l, R) \to \operatorname{GSp}(l \oplus l, S)`. When the kernels of ring
morphisms $`f(i)` form a basis of neighbourhoods of $`0` in $`R`, the congruence kernels
$`\Gamma(f i)` form a basis of neighbourhoods of the identity of
$`\operatorname{GSp}(l \oplus l, R)`. The Klingen level of a ring morphism with open kernel is open.

For $`R = \mathbb{Z}_p` this gives the topological properties of the level groups
$`\Gamma(p^m) \subseteq \Gamma_1(p^m) \subseteq \Gamma_0(p^m)` of
$`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` used to index the infinite-level towers of Siegel modular
varieties:

* the three level groups are compact open subgroups of $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`, and
  $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` is a compact open subgroup of
  $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`;
* *cofinality*: every open subgroup of $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` contains some
  $`\Gamma(p^m)`, and every open subgroup of $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)` contains the
  image of some $`\Gamma(p^m)`; so the principal congruence levels are cofinal among the compact
  open subgroups of $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`;
* *non-cofinality*: for $`g \ge 1` no $`\Gamma_1(p^n)` or $`\Gamma_0(p^n)` lies in the open subgroup
  $`\Gamma(p)`, since every $`\Gamma_1(p^n)` contains the unipotent
  $`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`. The intersections
  $`\Gamma_0(p^{\infty}) = \bigcap_n \Gamma_0(p^n)` and
  $`\Gamma_1(p^{\infty}) = \bigcap_n \Gamma_1(p^n)` are closed subgroups that are not open, since
  $`\Gamma(p^m)` contains the unipotent $`\begin{pmatrix} 1 & 0 \\ p^m & 1 \end{pmatrix}`, which
  does not lie in $`\Gamma_0(p^{m+1})`.

## Main results

* {forward}`TauCeti.isClosed_GSp`: $`\operatorname{GSp}(l \oplus l, R)` is closed in
  $`\operatorname{GL} (l \oplus l) R` over a Hausdorff ring, and it is a compact space over a
  compact Hausdorff ring.
* {forward}`TauCeti.GSp.continuous_map`, {forward}`TauCeti.GSp.isOpenEmbedding_map`: change of value
  ring along a continuous map, or an open embedding, of rings.
* {forward}`TauCeti.GSp.hasBasis_nhds_one_Gamma`: congruence kernels form a basis of neighbourhoods
  of $`1`.
* {forward}`TauCeti.GSp.isOpen_klingenLevel`: the Klingen level of a ring morphism with open kernel
  is open.
* {forward}`TauCeti.GSp.hasBasis_nhds_one_Gamma_toZModPow`: the $`\Gamma(p^m)` form a basis of
  neighbourhoods of $`1` in $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`.
* {forward}`TauCeti.GSp.isOpen_Gamma_toZModPow`, {forward}`TauCeti.GSp.isCompact_Gamma_toZModPow`
  and their $`\Gamma_1`, $`\Gamma_0` companions: the level groups are compact open.
* {forward}`TauCeti.GSp.exists_Gamma_toZModPow_le`,
  {forward}`TauCeti.GSp.exists_map_Gamma_toZModPow_le`: the cofinality witnesses in
  $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` and in $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`.
* {forward}`TauCeti.GSp.isOpenEmbedding_map_coe`: $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` is an
  open subgroup of $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`;
  {forward}`TauCeti.GSp.isOpen_map_Gamma_toZModPow` and
  {forward}`TauCeti.GSp.isCompact_map_Gamma_toZModPow`: the image of $`\Gamma(p^m)` is a compact
  open subgroup of $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`.
* {forward}`TauCeti.GSp.not_Gamma1_toZModPow_le_Gamma`,
  {forward}`TauCeti.GSp.not_Gamma0_toZModPow_le_Gamma`: the $`\Gamma_1`- and $`\Gamma_0`-levels are
  not cofinal.
* {forward}`TauCeti.GSp.not_isOpen_iInf_Gamma0_toZModPow`,
  {forward}`TauCeti.GSp.isClosed_iInf_Gamma0_toZModPow` and their $`\Gamma_1` companions:
  $`\Gamma_0(p^{\infty})` and $`\Gamma_1(p^{\infty})` are closed and not open.

## References

* P. Scholze, _On torsion in the cohomology of locally symmetric varieties_, Ann. of Math. 182
  (2015), §3.1, Definition 3.1.1 and the sentences after it.
-/

public section

open Filter Matrix Topology

namespace TauCeti

variable {l : Type*} [DecidableEq l] [Fintype l]

section General

variable (l) (R : Type*) [CommRing R] [TopologicalSpace R]

/-- *$`\operatorname{GSp}(l \oplus l, R)` is closed in {lean}`GL (l ⊕ l) R`* over a Hausdorff
topological ring. -/
theorem isClosed_GSp [IsTopologicalRing R] [T2Space R] :
    IsClosed (GSp l R : Set (GL (l ⊕ l) R)) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty l
  · convert isClosed_univ
    exact Set.eq_univ_of_forall fun M ↦ GSp.mem_iff.2 ⟨1, Subsingleton.elim _ _⟩
  have hF : Continuous fun M : GL (l ⊕ l) R ↦
      (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ :=
    (Units.continuous_val.matrix_mul continuous_const).matrix_mul
      Units.continuous_val.matrix_transpose
  have h : (GSp l R : Set (GL (l ⊕ l) R)) =
      {M : GL (l ⊕ l) R | (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
        (-((M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ)
          (Sum.inl i) (Sum.inr i)) • J l R} :=
    Set.ext fun _ ↦ GSp.mem_iff_mul_J_mul_transpose_eq_neg_apply_smul i
  rw [h]
  exact isClosed_eq hF ((hF.matrix_elem _ _).neg.smul continuous_const)

/-- Over a compact Hausdorff topological ring, $`\operatorname{GSp}(l \oplus l, R)` is compact, as a
closed subgroup of the compact group {lean}`GL (l ⊕ l) R`. -/
instance GSp.instCompactSpace [IsTopologicalRing R] [T2Space R] [CompactSpace R] :
    CompactSpace (GSp l R) :=
  have : CompactSpace (Matrix (l ⊕ l) (l ⊕ l) R) := Pi.compactSpace
  isCompact_iff_compactSpace.1 (isClosed_GSp l R).isCompact

namespace GSp

variable {l R} {S : Type*} [CommRing S] [TopologicalSpace S]

omit [TopologicalSpace R] [TopologicalSpace S] in
/-- Change of value ring, read in $`\operatorname{GL}`, is change of value ring of the underlying
invertible matrix. -/
private theorem val_comp_map (f : R →+* S) :
    Subtype.val ∘ map l f = Matrix.GeneralLinearGroup.map f ∘ Subtype.val :=
  funext fun M ↦ coe_map f M

/-- Change of value ring along a continuous ring morphism is continuous. -/
theorem continuous_map {f : R →+* S} (hf : Continuous f) : Continuous (map l f) := by
  rw [IsInducing.subtypeVal.continuous_iff, val_comp_map]
  exact hf.generalLinearGroup_map.comp continuous_subtypeVal

/-- *Change of value ring along an open embedding is an open embedding* of similitude groups. For
instance $`\operatorname{GSp}(l \oplus l, \mathbb{Z}_p)` is an open subgroup of
$`\operatorname{GSp}(l \oplus l, \mathbb{Q}_p)`. -/
theorem isOpenEmbedding_map {f : R →+* S} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (map l f) := by
  have hGL := hf.generalLinearGroup_map (n := l ⊕ l)
  have hrange : Set.range (map l f) =
      Subtype.val ⁻¹' Set.range (Matrix.GeneralLinearGroup.map (n := l ⊕ l) f) := by
    ext M
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, (coe_map f N).symm.trans (congrArg Subtype.val hN)⟩,
      fun ⟨N, hN⟩ ↦ ?_⟩
    exact ⟨⟨N, (map_mem_iff hf.injective).1 (hN ▸ M.property)⟩,
      Subtype.ext ((coe_map f _).trans hN)⟩
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩
  · rw [val_comp_map]
    exact hGL.isEmbedding.comp IsEmbedding.subtypeVal
  · rw [hrange]
    exact hGL.isOpen_range.preimage continuous_subtypeVal

/-- *Congruence kernels form a basis of neighbourhoods of the identity.* If the kernels of ring
morphisms $`f(i)` from $`R` to $`T(i)` form a basis of neighbourhoods of $`0` in {lean}`R`, then the
congruence kernels $`\Gamma(f i)` form a basis of neighbourhoods of $`1` in
$`\operatorname{GSp}(l \oplus l, R)`. -/
theorem hasBasis_nhds_one_Gamma [IsTopologicalRing R] {ι : Sort*} {p : ι → Prop} {T : ι → Type*}
    [∀ i, CommRing (T i)] {f : ∀ i, R →+* T i}
    (hf : (𝓝 (0 : R)).HasBasis p fun i ↦ (RingHom.ker (f i) : Set R)) :
    (𝓝 (1 : GSp l R)).HasBasis p fun i ↦ (Gamma l (f i) : Set (GSp l R)) := by
  rw [nhds_induced]
  refine ((GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk (l ⊕ l) hf).comap
    Subtype.val).congr (fun _ ↦ Iff.rfl) fun i _ ↦ ?_
  ext M
  simp only [Set.mem_preimage, SetLike.mem_coe,
    Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff, mem_Gamma_iff_forall_sub_one_mem_ker,
    Matrix.sub_apply]

/-- *The Klingen level is open.* If the kernel of a ring morphism {lean}`f` from {lean}`R` to a
field is open, the Klingen level $`\Pi(f)` is an open subgroup of
$`\operatorname{GSp}(l \oplus l, R)`. -/
theorem isOpen_klingenLevel {K : Type*} [Field K] {f : R →+* K}
    (hf : IsOpen (RingHom.ker f : Set R)) (i : l) :
    IsOpen (klingenLevel l f i : Set (GSp l R)) := by
  have h : (klingenLevel l f i : Set (GSp l R)) = ⋂ k ∈ {k | k ≠ Sum.inl i},
      (fun M : GSp l R ↦ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i)) ⁻¹'
        (RingHom.ker f : Set R) := by
    ext M
    simp [mem_klingenLevel_iff]
  rw [h]
  exact (Set.toFinite _).isOpen_biInter fun k _ ↦
    hf.preimage ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem k _)

end GSp

end General

namespace GSp

/-! ### The level groups of $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` -/

section Padic

variable {p : ℕ} [Fact p.Prime]

variable (l p) in
/-- *The principal congruence levels $`\Gamma(p^m)` form a basis of neighbourhoods of the identity*
of $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`. -/
theorem hasBasis_nhds_one_Gamma_toZModPow :
    (𝓝 (1 : GSp l ℤ_[p])).HasBasis (fun _ : ℕ ↦ True)
      fun m ↦ (Gamma l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) := by
  refine hasBasis_nhds_one_Gamma (f := fun m ↦ PadicInt.toZModPow (p := p) m)
    ((IsLocalRing.isAdic_maximalIdeal ℤ_[p]).hasBasis_nhds_zero.congr (fun _ ↦ Iff.rfl)
      fun m _ ↦ ?_)
  rw [PadicInt.ker_toZModPow, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]

/-- $`\Gamma(p^m)` is open in $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`. -/
theorem isOpen_Gamma_toZModPow (m : ℕ) :
    IsOpen (Gamma l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) :=
  Subgroup.isOpen_of_mem_nhds _ ((hasBasis_nhds_one_Gamma_toZModPow l p).mem_of_mem trivial)

/-- $`\Gamma(p^m)` is compact. -/
theorem isCompact_Gamma_toZModPow (m : ℕ) :
    IsCompact (Gamma l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) :=
  (Subgroup.isClosed_of_isOpen _ (isOpen_Gamma_toZModPow m)).isCompact

/-- *Cofinality of the principal congruence levels in $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`*:
every open subgroup contains $`\Gamma(p^m)` for some $`m`. -/
theorem exists_Gamma_toZModPow_le {H : Subgroup (GSp l ℤ_[p])}
    (hH : IsOpen (H : Set (GSp l ℤ_[p]))) :
    ∃ m, Gamma l (PadicInt.toZModPow (p := p) m) ≤ H := by
  obtain ⟨m, -, hm⟩ :=
    (hasBasis_nhds_one_Gamma_toZModPow l p).mem_iff.1 (hH.mem_nhds H.one_mem)
  exact ⟨m, hm⟩

/-! ### $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` inside $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)` -/

variable (l p) in
/-- *$`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` is an open subgroup of
$`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`*: the inclusion is an open embedding. As
$`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` is compact, its image is a compact open subgroup. -/
theorem isOpenEmbedding_map_coe : IsOpenEmbedding (map l (PadicInt.Coe.ringHom (p := p))) :=
  isOpenEmbedding_map PadicInt.isOpenEmbedding_coe

/-- The image of $`\Gamma(p^m)` is open in $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`. -/
theorem isOpen_map_Gamma_toZModPow (m : ℕ) :
    IsOpen (((Gamma l (PadicInt.toZModPow (p := p) m)).map (map l PadicInt.Coe.ringHom) :
      Subgroup (GSp l ℚ_[p])) : Set (GSp l ℚ_[p])) := by
  rw [Subgroup.coe_map]
  exact (isOpenEmbedding_map_coe l p).isOpenMap _ (isOpen_Gamma_toZModPow m)

/-- The image of $`\Gamma(p^m)` is compact in $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`. -/
theorem isCompact_map_Gamma_toZModPow (m : ℕ) :
    IsCompact (((Gamma l (PadicInt.toZModPow (p := p) m)).map (map l PadicInt.Coe.ringHom) :
      Subgroup (GSp l ℚ_[p])) : Set (GSp l ℚ_[p])) := by
  rw [Subgroup.coe_map]
  exact (isCompact_Gamma_toZModPow m).image (isOpenEmbedding_map_coe l p).continuous

/-- *Cofinality of the principal congruence levels in $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)`*:
every open subgroup of $`\operatorname{GSp}_{2g}(\mathbb{Q}_p)` contains the image of $`\Gamma(p^m)`
for some $`m`. -/
theorem exists_map_Gamma_toZModPow_le {H : Subgroup (GSp l ℚ_[p])}
    (hH : IsOpen (H : Set (GSp l ℚ_[p]))) :
    ∃ m, (Gamma l (PadicInt.toZModPow (p := p) m)).map (map l PadicInt.Coe.ringHom) ≤ H := by
  obtain ⟨m, hm⟩ := exists_Gamma_toZModPow_le (H := H.comap (map l PadicInt.Coe.ringHom))
    (hH.preimage (isOpenEmbedding_map_coe l p).continuous)
  exact ⟨m, Subgroup.map_le_iff_le_comap.2 hm⟩

/-! ### The $`\Gamma_1`- and $`\Gamma_0`-levels -/

variable [Nonempty l]

/-- $`\Gamma_1(p^m)` is open in $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`. -/
theorem isOpen_Gamma1_toZModPow (m : ℕ) :
    IsOpen (Gamma1 l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) :=
  Subgroup.isOpen_mono (Gamma_le_Gamma1 _) (isOpen_Gamma_toZModPow m)

/-- $`\Gamma_0(p^m)` is open in $`\operatorname{GSp}_{2g}(\mathbb{Z}_p)`. -/
theorem isOpen_Gamma0_toZModPow (m : ℕ) :
    IsOpen (Gamma0 l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) :=
  Subgroup.isOpen_mono (Gamma_le_Gamma0 _) (isOpen_Gamma_toZModPow m)

/-- $`\Gamma_1(p^m)` is compact. -/
theorem isCompact_Gamma1_toZModPow (m : ℕ) :
    IsCompact (Gamma1 l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) :=
  (Subgroup.isClosed_of_isOpen _ (isOpen_Gamma1_toZModPow m)).isCompact

/-- $`\Gamma_0(p^m)` is compact. -/
theorem isCompact_Gamma0_toZModPow (m : ℕ) :
    IsCompact (Gamma0 l (PadicInt.toZModPow (p := p) m) : Set (GSp l ℤ_[p])) :=
  (Subgroup.isClosed_of_isOpen _ (isOpen_Gamma0_toZModPow m)).isCompact

/-- *The $`\Gamma_1`-levels are not cofinal*: no $`\Gamma_1(p^n)` lies in the open subgroup
$`\Gamma(p)`, since every $`\Gamma_1(p^n)` contains the unipotent
$`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`. -/
theorem not_Gamma1_toZModPow_le_Gamma (n : ℕ) :
    ¬Gamma1 l (PadicInt.toZModPow (p := p) n) ≤ Gamma l (PadicInt.toZModPow (p := p) 1) := by
  obtain ⟨i⟩ := ‹Nonempty l›
  have hU : fromBlocks (1 : Matrix l l ℤ_[p]) 1 0 1 ∈ symplecticGroup l ℤ_[p] :=
    SymplecticGroup.fromBlocks_upper_mem_iff.mpr transpose_one
  intro h
  have hU1 : ofSymplecticGroup l ℤ_[p] ⟨_, hU⟩ ∈ Gamma1 l (PadicInt.toZModPow (p := p) n) :=
    mem_Gamma1_iff.2 (by simp)
  have hp := mem_Gamma_iff_forall_sub_one_mem_ker.1 (h hU1) (Sum.inl i) (Sum.inr i)
  rw [coe_ofSymplecticGroup, RingHom.mem_ker, PadicInt.toZModPow_eq_zero_iff_dvd] at hp
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one (by simpa using hp))

/-- *The $`\Gamma_0`-levels are not cofinal*: no $`\Gamma_0(p^n)` lies in the open subgroup
$`\Gamma(p)`. -/
theorem not_Gamma0_toZModPow_le_Gamma (n : ℕ) :
    ¬Gamma0 l (PadicInt.toZModPow (p := p) n) ≤ Gamma l (PadicInt.toZModPow (p := p) 1) :=
  fun h ↦ not_Gamma1_toZModPow_le_Gamma n ((Gamma1_le_Gamma0 _).trans h)

/-- $`\Gamma(p^m)` does not lie in $`\Gamma_0(p^{m+1})`: it contains the unipotent
$`\begin{pmatrix} 1 & 0 \\ p^m & 1 \end{pmatrix}`. -/
theorem not_Gamma_toZModPow_le_Gamma0_succ (m : ℕ) :
    ¬Gamma l (PadicInt.toZModPow (p := p) m) ≤ Gamma0 l (PadicInt.toZModPow (p := p) (m + 1)) := by
  obtain ⟨i⟩ := ‹Nonempty l›
  have hL : fromBlocks (1 : Matrix l l ℤ_[p]) 0 ((p : ℤ_[p]) ^ m • 1) 1 ∈ symplecticGroup l ℤ_[p] :=
    SymplecticGroup.fromBlocks_lower_mem_iff.mpr (by simp)
  intro h
  have hLm :
      ofSymplecticGroup l ℤ_[p] ⟨_, hL⟩ ∈ Gamma l (PadicInt.toZModPow (p := p) m) := by
    refine mem_Gamma_iff_forall_sub_one_mem_ker.2 fun a b ↦ ?_
    rw [coe_ofSymplecticGroup, RingHom.mem_ker, PadicInt.toZModPow_eq_zero_iff_dvd]
    rcases a with a | a <;> rcases b with b | b <;> by_cases hab : a = b <;>
      simp [hab]
  have hp := congrFun (congrFun (mem_Gamma0_iff.1 (h hLm)).1 i) i
  simp only [coe_ofSymplecticGroup, toBlocks_fromBlocks₂₁, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
    PadicInt.toZModPow_eq_zero_iff_dvd] at hp
  rw [pow_dvd_pow_iff PadicInt.irreducible_p.ne_zero PadicInt.irreducible_p.not_isUnit] at hp
  omega

/-- *$`\Gamma_0(p^{\infty}) = \bigcap_n \Gamma_0(p^n)` is not open.* -/
theorem not_isOpen_iInf_Gamma0_toZModPow :
    ¬IsOpen ((⨅ n, Gamma0 l (PadicInt.toZModPow (p := p) n) : Subgroup (GSp l ℤ_[p])) :
      Set (GSp l ℤ_[p])) := fun h ↦
  have ⟨m, hm⟩ := exists_Gamma_toZModPow_le h
  not_Gamma_toZModPow_le_Gamma0_succ m (hm.trans (iInf_le _ (m + 1)))

/-- *$`\Gamma_1(p^{\infty}) = \bigcap_n \Gamma_1(p^n)` is not open.* -/
theorem not_isOpen_iInf_Gamma1_toZModPow :
    ¬IsOpen ((⨅ n, Gamma1 l (PadicInt.toZModPow (p := p) n) : Subgroup (GSp l ℤ_[p])) :
      Set (GSp l ℤ_[p])) := fun h ↦
  not_isOpen_iInf_Gamma0_toZModPow
    (Subgroup.isOpen_mono (iInf_mono fun _ ↦ Gamma1_le_Gamma0 _) h)

/-- $`\Gamma_0(p^{\infty}) = \bigcap_n \Gamma_0(p^n)` is closed. -/
theorem isClosed_iInf_Gamma0_toZModPow :
    IsClosed ((⨅ n, Gamma0 l (PadicInt.toZModPow (p := p) n) : Subgroup (GSp l ℤ_[p])) :
      Set (GSp l ℤ_[p])) := by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun n ↦ Subgroup.isClosed_of_isOpen _ (isOpen_Gamma0_toZModPow n)

/-- $`\Gamma_1(p^{\infty}) = \bigcap_n \Gamma_1(p^n)` is closed. -/
theorem isClosed_iInf_Gamma1_toZModPow :
    IsClosed ((⨅ n, Gamma1 l (PadicInt.toZModPow (p := p) n) : Subgroup (GSp l ℤ_[p])) :
      Set (GSp l ℤ_[p])) := by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun n ↦ Subgroup.isClosed_of_isOpen _ (isOpen_Gamma1_toZModPow n)

end Padic

end GSp

end TauCeti
