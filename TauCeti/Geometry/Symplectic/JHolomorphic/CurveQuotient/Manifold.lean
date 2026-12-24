/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.LocalPower
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Regular
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Set.Card.Arithmetic
import scripts.DocRoles

set_option doc.verso true

/-!
# Branch charts on the quotient by coincident branches

Let $`S` be a compact connected Hausdorff Riemann surface, $`N` a Hausdorff manifold with a smooth
almost complex structure $`J`, and $`u : S \to N` a nonconstant pseudoholomorphic map of class
$`C^2`, with the finite preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))` of its critical values. In
McDuff–Salamon's construction of the simple curve underlying $`u` (Proposition 2.5.1), $`u` factors
as $`u = v \circ \pi` through the quotient map $`\pi : S \to S / \Gamma` by the closure $`\Gamma` of
the coincident-branch relation ({name}`TauCeti.CoincidentBranchQuotient`). This file constructs the
*branch charts* of $`S / \Gamma`.

Take a holomorphic coordinate $`\varphi` of $`S` centred at $`z`, and the product
$`g(q) = \prod \varphi(y)` over the points $`y` of the fibre $`\pi^{-1}(q)` in a small neighbourhood
$`V` of $`z` ({name}`TauCeti.CoincidentBranchQuotient.branchProduct`). In a suitable coordinate
$`\chi` centred at $`z` the pullback is $`g \circ \pi = \chi^e_z`
({name}`TauCeti.CoincidentBranchQuotient.exists_isOpen_branchProduct_eq_pow`), where $`e_z` is the
local multiplicity {name}`TauCeti.coincidentBranchMultiplicity`. Near $`z`, a point of $`S / \Gamma`
off $`\pi(B)` has exactly $`e_z` preimages in the domain of $`\chi`, and their coordinates are
$`e_z`-th roots of one number, so they are all of its $`e_z`-th roots. Hence two points of the
domain of $`\chi` with the same $`e_z`-th power of their coordinates have the same image under
$`\pi`, and $`g` is a homeomorphism from $`\pi(\operatorname{dom}(\chi))` onto an open subset of
$`\mathbb{C}`
({forward}`TauCeti.CoincidentBranchQuotient.exists_openPartialHomeomorph_apply_mk_eq_pow`).

The Riemann surface structure of $`S / \Gamma`, whose atlas consists of all charts $`e` with
$`e \circ \pi` holomorphic (and so contains the branch charts), is constructed in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface`.

## Main results

* {forward}`TauCeti.CoincidentBranchQuotient.exists_openPartialHomeomorph_apply_mk_eq_pow`: the
  branch chart at $`\pi z`, with domain $`\pi(\operatorname{dom}(\chi))`, in which $`\pi` is
  $`x \mapsto x^e_z`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, _Lectures on holomorphic curves in symplectic and contact geometry_, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology IsManifold Polynomial
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-! ### Branch charts -/

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- A function on $`S / \Gamma` whose pullback is $`\chi^m` on the domain of a chart {lean}`χ` of
{lean}`S` maps the open subsets of $`\pi(\operatorname{dom}(\chi))` to open sets. -/
private theorem isOpen_image_of_apply_mk_eq_pow {g : CoincidentBranchQuotient I u → ℂ}
    {χ : OpenPartialHomeomorph S ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ w ∈ χ.source, g (mk I u w) = χ w ^ m) {U : Set (CoincidentBranchQuotient I u)}
    (hU : U ⊆ mk I u '' χ.source) (hUo : IsOpen U) : IsOpen (g '' U) := by
  have himage : g '' U = (fun x : ℂ ↦ x ^ m) '' (χ '' (χ.source ∩ mk I u ⁻¹' U)) := by
    ext x
    constructor
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hU hq
      exact ⟨χ w, ⟨w, ⟨hw, hq⟩, rfl⟩, (hg w hw).symm⟩
    · rintro ⟨_, ⟨w, ⟨hw, hwU⟩, rfl⟩, rfl⟩
      exact ⟨mk I u w, hwU, hg w hw⟩
  -- The power map is a nonconstant entire function, hence open.
  have hpow : IsOpenMap fun x : ℂ ↦ x ^ m :=
    ((analyticOnNhd_id.pow m).is_constant_or_isOpenMap).resolve_left fun ⟨c, hc⟩ ↦
      zero_ne_one ((zero_pow hm.ne').symm.trans ((hc 0).trans (hc 1).symm) |>.trans (one_pow m))
  rw [himage]
  exact hpow _ (χ.isOpen_image_of_subset_source
    (χ.open_source.inter (hUo.preimage continuous_mk)) inter_subset_left)

variable [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]

/-- A function on $`S / \Gamma` whose pullback is $`\chi^m` on the domain of a chart {lean}`χ` of
{lean}`S` is continuous on $`\pi(\operatorname{dom}(\chi))`. -/
private theorem continuousOn_image_of_apply_mk_eq_pow (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {g : CoincidentBranchQuotient I u → ℂ} {χ : OpenPartialHomeomorph S ℂ} {m : ℕ}
    (hg : ∀ w ∈ χ.source, g (mk I u w) = χ w ^ m) : ContinuousOn g (mk I u '' χ.source) := by
  rintro _ ⟨w, hw, rfl⟩
  have hgw : (g ∘ mk I u) =ᶠ[𝓝 w] fun y ↦ χ y ^ m := by
    filter_upwards [χ.open_source.mem_nhds hw] with y hy using hg y hy
  have hc : ContinuousAt (g ∘ mk I u) w :=
    ((continuous_pow m).continuousAt.comp (χ.continuousAt hw)).congr hgw.symm
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, ← (isOpenMap_mk hu hJu hne).map_nhds_eq continuous_mk.continuousAt]
  exact tendsto_map'_iff.2 hc

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N] in
/-- A function on $`S / \Gamma` whose pullback is $`\chi^m` on the domain of a chart {lean}`χ` of
{lean}`S` centred at {lean}`z` is injective on $`\pi(\operatorname{dom}(\chi))`, provided every
point of $`\pi(\operatorname{dom}(\chi))` other than $`\pi z` lies off $`\pi(B)` and has {lean}`m`
preimages in the domain of {lean}`χ`: these preimages have as coordinates all the {lean}`m`-th roots
of one number. -/
private theorem injOn_image_of_apply_mk_eq_pow {g : CoincidentBranchQuotient I u → ℂ}
    {χ : OpenPartialHomeomorph S ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ w ∈ χ.source, g (mk I u w) = χ w ^ m) {z : S} (hzχ : z ∈ χ.source) (hχz : χ z = 0)
    (hB : ∀ w ∈ χ.source, mk I u w ∈ mk I u '' criticalValuePreimage I u → mk I u w = mk I u z)
    (hcount : ∀ w ∈ χ.source, mk I u w ∉ mk I u '' criticalValuePreimage I u →
      (χ.source ∩ mk I u ⁻¹' {mk I u w}).ncard = m) :
    InjOn g (mk I u '' χ.source) := by
  classical
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
  rw [hg w hw, hg w' hw'] at h
  -- A point with vanishing coordinate is `z`.
  have hzero : ∀ y ∈ χ.source, χ y ^ m = 0 → y = z := fun y hy hy0 ↦
    χ.injOn hy hzχ ((pow_eq_zero_iff hm.ne').1 hy0 |>.trans hχz.symm)
  by_cases hc : χ w ^ m = 0
  · rw [hzero w hw hc, hzero w' hw' (h ▸ hc)]
  have hwB : mk I u w ∉ mk I u '' criticalValuePreimage I u := fun hwB ↦
    hc (by rw [← hg w hw, hB w hw hwB, hg z hzχ, hχz, zero_pow hm.ne'])
  -- The `m` points of the fibre of `π w` in the domain of `χ` have as coordinates `m` of the at
  -- most `m` roots of `χ w ^ m`, hence all of them, among which `χ w'`.
  set F := χ.source ∩ mk I u ⁻¹' {mk I u w}
  have hsub : χ '' F ⊆ ((nthRoots m (χ w ^ m)).toFinset : Set ℂ) := by
    rintro _ ⟨y, ⟨hy, hyw⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots hm, ← hg y hy, mem_preimage.1 hyw,
      hg w hw]
  have hcard : ((nthRoots m (χ w ^ m)).toFinset : Set ℂ).ncard ≤ (χ '' F).ncard := by
    rw [ncard_coe_finset, (χ.injOn.mono inter_subset_left).ncard_image, hcount w hw hwB]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots m _)
  have hw'F : χ w' ∈ χ '' F := by
    rw [eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _), Finset.mem_coe,
      Multiset.mem_toFinset, mem_nthRoots hm, h]
  obtain ⟨y, ⟨hy, hyw⟩, hyw'⟩ := hw'F
  rw [χ.injOn hy hw' hyw'] at hyw
  exact hyw.symm

/-- *The branch chart at $`\pi z`.* For a nonconstant $`C^2` pseudoholomorphic map {lean}`u` from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold and a point
{lean}`z`, there is a chart $`e` of the quotient $`S / \Gamma` by the coincident branches of
{lean}`u`, and a chart $`\chi` of {lean}`S` centred at {lean}`z`, such that the domain of $`e` is
the image under $`\pi` of the domain of $`\chi` and $`e \circ \pi = \chi^e_z` there, where $`e_z` is
the local multiplicity {name}`TauCeti.coincidentBranchMultiplicity` of {lean}`u` at {lean}`z`. -/
theorem exists_openPartialHomeomorph_apply_mk_eq_pow (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    ∃ (e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ)
      (χ : OpenPartialHomeomorph S ℂ), χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧ z ∈ χ.source ∧ χ z = 0 ∧
        e.source = mk I u '' χ.source ∧
        ∀ w ∈ χ.source, e (mk I u w) = χ w ^ coincidentBranchMultiplicity I u z := by
  set m := coincidentBranchMultiplicity I u z
  have hm : 0 < m := coincidentBranchMultiplicity_pos hu hJu hne z
  -- A chart of `S` centred at `z`.
  have hd : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (id : S → S) y :=
    Eventually.of_forall fun _ ↦ mdifferentiableAt_id
  obtain ⟨φ, hφ, hzφ, hφ0, -⟩ := exists_chart_eq_pow_localMultiplicity hd
    ((localMultiplicity_pos_iff hd).1 (by rw [localMultiplicity_id]; exact one_pos))
    (chart_mem_maximalAtlas z) (mem_chart_source ℂ z) univ_mem
  -- The branch product in a coordinate `χ₀` centred at `z` in which it is `χ₀ ^ m`.
  obtain ⟨W₀, hW₀, hcount⟩ :=
    exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq hu hJu hne z
  obtain ⟨V, hVW, -, -, -, -, -, -, χ₀, hχ₀, hzχ₀, hχ₀0, hχ₀V, hpow⟩ :=
    exists_isOpen_branchProduct_eq_pow hu hJu hne hφ hzφ hφ0 hW₀
  -- Near `π z`, a point off `π(B)` has `m` preimages in the domain of `χ₀`, and the only point of
  -- `π(B)` is `π z`. Restrict `χ₀` to the preimage of such a neighbourhood `O`.
  have := t2Space hu hJu hne
  have hB : ∀ᶠ q in 𝓝 (mk I u z), q ∈ mk I u '' criticalValuePreimage I u → q = mk I u z := by
    have hfin := ((finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).image
      (mk I u)).sdiff (t := {mk I u z})
    filter_upwards [hfin.isClosed.compl_mem_nhds fun h ↦ h.2 rfl] with q hq hqB
    by_contra hqz
    exact hq ⟨hqB, hqz⟩
  obtain ⟨O, hOsub, hOo, hzO⟩ := mem_nhds_iff.1
    ((hcount χ₀.source (χ₀.open_source.mem_nhds hzχ₀) (hχ₀V.trans hVW)).and hB)
  have hOo' : IsOpen (mk I u ⁻¹' O) := hOo.preimage continuous_mk
  set χ := χ₀.restr (mk I u ⁻¹' O)
  have hχs : χ.source = χ₀.source ∩ mk I u ⁻¹' O := χ₀.restr_source' _ hOo'
  have hg : ∀ w ∈ χ.source, branchProduct V φ (mk I u w) = χ w ^ m := fun w hw ↦
    hpow w (hχs ▸ hw).1
  have hzχ : z ∈ χ.source := hχs ▸ ⟨hzχ₀, hzO⟩
  have hinj := injOn_image_of_apply_mk_eq_pow hm hg hzχ (by simpa [χ] using hχ₀0)
    (fun w hw ↦ (hOsub (hχs ▸ hw).2).2) fun w hw hwB ↦ by
      -- The fibre of `π w` lies in the preimage of `O`.
      have hwO : mk I u w ∈ O := (hχs ▸ hw).2
      have hfib : χ.source ∩ mk I u ⁻¹' {mk I u w} = χ₀.source ∩ mk I u ⁻¹' {mk I u w} := by
        rw [hχs, inter_assoc, inter_eq_right.2 fun y hy ↦ mem_preimage.2
          ((mem_preimage.1 hy : mk I u y = mk I u w) ▸ hwO)]
      rw [hfib]
      exact (hOsub hwO).1 hwB
  have hso : IsOpen (mk I u '' χ.source) := isOpenMap_mk hu hJu hne _ χ.open_source
  have : Nonempty (CoincidentBranchQuotient I u) := ⟨mk I u z⟩
  refine ⟨.ofContinuousOpenRestrict hinj.toPartialEquiv
    (continuousOn_image_of_apply_mk_eq_pow hu hJu hne hg) (fun U hU ↦ ?_) hso,
    χ, restr_mem_maximalAtlas _ hχ₀ hOo', hzχ, by simpa [χ] using hχ₀0, rfl, hg⟩
  rw [Set.domRestrict_eq, image_comp]
  exact isOpen_image_of_apply_mk_eq_pow hm hg (Subtype.coe_image_subset _ U)
    (hso.isOpenMap_subtypeVal U hU)

end TauCeti.CoincidentBranchQuotient
