/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Hyperfunction.OneDimensional
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Complex.Compacts
import TauCeti.Topology.Sets.Closeds
import TauCeti.Topology.Sets.Compacts
import TauCeti.Analysis.Complex.SeparationOfSingularities
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic functions vanishing at infinity and hyperfunctions with compact support

Let $`K` be a compact subset of $`\mathbb{C}`. A holomorphic function on $`V \setminus K`, for an
open $`V \supseteq K`, determines a class in $`O(V \setminus K) / O(V)`, its singular part along
$`K`. By the separation of singularities ({name}`IsCompact.exists_eqOn_add_tendsto_cocompact`),
every such class has exactly one representative that is holomorphic on all of
$`\mathbb{C} \setminus K` and tends to $`0` at infinity. This file records this in the
ambient-function encoding of {module}`TauCeti.Analysis.Hyperfunction.OneDimensional`, as two
complex-linear isomorphisms.

* For compact $`K \subseteq V \subseteq \mathbb{C}`, the space $`O_0(\mathbb{C} \setminus K)` of
  holomorphic functions on $`\mathbb{C} \setminus K` vanishing at infinity is isomorphic to
  $`O(V \setminus K) / O(V)`, by restricting to $`V \setminus K`
  ({forward}`TauCeti.Hyperfunction.zeroAtInftyEquiv`). The isomorphisms for different $`V` are
  compatible with restriction, so the quotient does not depend on $`V`.
* For a compact set $`K` of the real line and an open set $`U \subseteq \mathbb{R}` containing it,
  the one-dimensional hyperfunctions on $`U` supported in $`K`, the classes in
  $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` whose restriction to $`U \setminus K` vanishes,
  are isomorphic to $`O_0(\mathbb{C} \setminus K)`
  ({forward}`TauCeti.Hyperfunction.zeroAtInftyEquivSupported`). A hyperfunction supported in $`K`
  thus has a canonical representative holomorphic on $`\mathbb{C} \setminus K` and vanishing at
  infinity, and the space of such hyperfunctions does not depend on $`U`.

The representative in $`O_0(\mathbb{C} \setminus K)` of the class of $`f \in O(V \setminus K)` is
the Cauchy integral $`w \mapsto -(2\pi i)^{-1} \oint_\Gamma \frac{f(z)}{z - w} \, dz` over a cycle
$`\Gamma` around $`K` in $`V \setminus K`
({forward}`TauCeti.Hyperfunction.zeroAtInftyEquiv_symm_mk_apply`).

## Main declarations

* {forward_lean}`TauCeti.Hyperfunction.zeroAtInftyHolomorphicSections K`: the holomorphic functions
  on $`\mathbb{C} \setminus K` tending to $`0` at infinity.
* {forward_lean}`TauCeti.Hyperfunction.throughCompact K V`: the holomorphic functions on
  $`V \setminus K` extending holomorphically across $`K`.
* {forward}`TauCeti.Hyperfunction.zeroAtInftyEquiv`: the isomorphism
  $`O_0(\mathbb{C} \setminus K) \simeq O(V \setminus K) / O(V)`, with its naturality in $`V`
  ({forward}`TauCeti.Hyperfunction.mapQ_zeroAtInftyEquiv`) and the Cauchy integral formula for its
  inverse ({forward}`TauCeti.Hyperfunction.zeroAtInftyEquiv_symm_mk_apply`).
* {forward}`TauCeti.Hyperfunction.zeroAtInftyToHyperfunction`: the class in
  $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` of a function in $`O_0(\mathbb{C} \setminus K)`
  for compact $`K \subseteq \mathbb{R}`, with
  {forward}`TauCeti.Hyperfunction.zeroAtInftyToHyperfunction_injective` and
  {forward}`TauCeti.Hyperfunction.range_zeroAtInftyToHyperfunction` (its range is the kernel of the
  restriction to $`U \setminus K`), packaged as
  {forward}`TauCeti.Hyperfunction.zeroAtInftyEquivSupported`.

## References

* H. Komatsu, _An introduction to the theory of hyperfunctions_, in *Hyperfunctions and
  pseudo-differential equations*, Lecture Notes in Mathematics 287 (1973), 3–40, §1.
* A. Kaneko, _Introduction to hyperfunctions_, Chapter 1.
* L. Hörmander, _The analysis of linear partial differential operators I_, §9.1.
-/

public section

noncomputable section

open Filter Set TopologicalSpace

open scoped Real Topology

namespace TauCeti.Hyperfunction

/-! ### Holomorphic functions vanishing at infinity -/

/-- The holomorphic functions on $`\mathbb{C} \setminus K` that tend to $`0` at infinity, for a
compact set $`K \subseteq \mathbb{C}`, in the ambient-function encoding of
{name}`holomorphicSections`. -/
def zeroAtInftyHolomorphicSections (K : Compacts ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {h | h ∈ holomorphicSections K.toCloseds.compl ∧ Tendsto h (cocompact ℂ) (𝓝 0)}
  zero_mem' := ⟨zero_mem _, tendsto_const_nhds⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, by rw [← add_zero (0 : ℂ)]; exact hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, by rw [← smul_zero c]; exact hf.2.const_smul c⟩

theorem mem_zeroAtInftyHolomorphicSections_iff {K : Compacts ℂ} {h : ℂ → ℂ} :
    h ∈ zeroAtInftyHolomorphicSections K ↔
      h ∈ holomorphicSections K.toCloseds.compl ∧ Tendsto h (cocompact ℂ) (𝓝 0) :=
  Iff.rfl

theorem zeroAtInftyHolomorphicSections_le_holomorphicSections (K : Compacts ℂ) :
    zeroAtInftyHolomorphicSections K ≤ holomorphicSections K.toCloseds.compl :=
  fun _ hh => (mem_zeroAtInftyHolomorphicSections_iff.mp hh).1

/-- A function lies in $`O_0(\mathbb{C} \setminus K)` exactly when it is holomorphic off {lean}`K`,
zero on {lean}`K`, and vanishes at infinity. -/
theorem mem_zeroAtInftyHolomorphicSections_iff_differentiableOn {K : Compacts ℂ} {h : ℂ → ℂ} :
    h ∈ zeroAtInftyHolomorphicSections K ↔ DifferentiableOn ℂ h (K : Set ℂ)ᶜ ∧
      (∀ z ∈ (K : Set ℂ), h z = 0) ∧ Tendsto h (cocompact ℂ) (𝓝 0) := by
  simp only [mem_zeroAtInftyHolomorphicSections_iff, mem_holomorphicSections_iff,
    Closeds.coe_compl, Compacts.coe_toCloseds, Closeds.mem_compl, Compacts.mem_toCloseds, not_not,
    SetLike.mem_coe, and_assoc]

/-- A function holomorphic off {lean}`K` and vanishing at infinity, made zero on {lean}`K`, lies in
$`O_0(\mathbb{C} \setminus K)`. -/
theorem indicator_mem_zeroAtInftyHolomorphicSections {K : Compacts ℂ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (K : Set ℂ)ᶜ) (hlim : Tendsto h (cocompact ℂ) (𝓝 0)) :
    (K : Set ℂ)ᶜ.indicator h ∈ zeroAtInftyHolomorphicSections K :=
  ⟨indicator_mem_holomorphicSections_of_differentiableOn (U := K.toCloseds.compl) hh,
    hlim.congr' (eventuallyEq_of_mem K.isCompact.compl_mem_cocompact fun _ hz =>
      (indicator_of_mem hz h).symm)⟩

/-- At a point of $`V \setminus K` where $`f = g + h`, the singular part {lean}`h` made zero on
{lean}`K`, minus {lean}`f`, is minus the regular part {lean}`g` made zero off {lean}`V`. -/
private theorem neg_indicator_eq_indicator_sub {V K : Set ℂ} {f g h : ℂ → ℂ} {z : ℂ}
    (hzV : z ∈ V) (hzK : z ∉ K) (hfgh : f z = g z + h z) :
    -V.indicator g z = Kᶜ.indicator h z - f z := by
  rw [indicator_of_mem hzV, indicator_of_mem (mem_compl hzK), hfgh]
  ring

/-! ### The quotient $`O(V \setminus K) / O(V)` -/

/-- The holomorphic functions on $`V \setminus K` that extend holomorphically across the compact set
{lean}`K`, that is, that are restrictions of holomorphic functions on {lean}`V`. -/
def throughCompact (K : Compacts ℂ) (V : Opens ℂ) :
    Submodule ℂ (holomorphicSections (V ⊓ K.toCloseds.compl)) :=
  LinearMap.range (holomorphicRestrict inf_le_left)

theorem throughCompact_def (K : Compacts ℂ) (V : Opens ℂ) :
    throughCompact K V = LinearMap.range (holomorphicRestrict inf_le_left) :=
  (rfl)

/-- A holomorphic function on $`V \setminus K` extends across {lean}`K` exactly when it agrees on
$`V \setminus K` with a holomorphic function on {lean}`V`. -/
theorem mem_throughCompact_iff {K : Compacts ℂ} {V : Opens ℂ}
    {f : holomorphicSections (V ⊓ K.toCloseds.compl)} :
    f ∈ throughCompact K V ↔ ∃ g ∈ holomorphicSections V, EqOn g f ((V : Set ℂ) \ K) := by
  rw [throughCompact_def, mem_range_holomorphicRestrict_iff, Opens.coe_inf, Closeds.coe_compl,
    Compacts.coe_toCloseds, ← sdiff_eq]

/-- The map $`O_0(\mathbb{C} \setminus K) \to O(V \setminus K) / O(V)` sending a function to the
class of its restriction. -/
def zeroAtInftyToQuotient (K : Compacts ℂ) (V : Opens ℂ) :
    zeroAtInftyHolomorphicSections K →ₗ[ℂ]
      holomorphicSections (V ⊓ K.toCloseds.compl) ⧸ throughCompact K V :=
  (throughCompact K V).mkQ ∘ₗ holomorphicRestrict inf_le_right ∘ₗ
    Submodule.inclusion (zeroAtInftyHolomorphicSections_le_holomorphicSections K)

@[simp]
theorem zeroAtInftyToQuotient_apply (K : Compacts ℂ) (V : Opens ℂ)
    (h : zeroAtInftyHolomorphicSections K) :
    zeroAtInftyToQuotient K V h = Submodule.Quotient.mk (holomorphicRestrict inf_le_right
      ⟨h, zeroAtInftyHolomorphicSections_le_holomorphicSections K h.property⟩) :=
  (rfl)

/-- A function in $`O_0(\mathbb{C} \setminus K)` whose restriction to $`V \setminus K` extends
across {lean}`K` is zero. -/
theorem zeroAtInftyToQuotient_injective {K : Compacts ℂ} {V : Opens ℂ}
    (hKV : (K : Set ℂ) ⊆ V) : Function.Injective (zeroAtInftyToQuotient K V) := by
  refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
  rw [zeroAtInftyToQuotient_apply, Submodule.Quotient.mk_eq_zero,
    mem_throughCompact_iff] at hh
  obtain ⟨g, hg, hgh⟩ := hh
  obtain ⟨hd, hK, hlim⟩ := mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.mp h.property
  have hzero := K.isCompact.eqOn_zero_of_eqOn_of_tendsto_cocompact V.isOpen hKV
    (mem_holomorphicSections_iff.mp hg).1 hd (fun z hz => (hgh hz).trans
      (holomorphicRestrict_apply_of_mem _ _ (Compacts.mem_inf_compl_toCloseds.mpr hz))) hlim
  refine Subtype.ext (funext fun z => ?_)
  by_cases hzK : z ∈ (K : Set ℂ)
  exacts [hK z hzK, hzero.2 hzK]

/-- Every class in $`O(V \setminus K) / O(V)` is represented by a function in
$`O_0(\mathbb{C} \setminus K)`, by the separation of singularities along {lean}`K`. -/
theorem zeroAtInftyToQuotient_surjective {K : Compacts ℂ} {V : Opens ℂ}
    (hKV : (K : Set ℂ) ⊆ V) : Function.Surjective (zeroAtInftyToQuotient K V) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨hfd, -⟩ := mem_holomorphicSections_iff.mp f.property
    obtain ⟨g, h, hg, hh, hlim, hfgh⟩ :=
      K.isCompact.exists_eqOn_add_tendsto_cocompact V.isOpen hKV hfd
    refine ⟨⟨_, indicator_mem_zeroAtInftyHolomorphicSections hh hlim⟩, ?_⟩
    rw [zeroAtInftyToQuotient_apply, Submodule.Quotient.eq, mem_throughCompact_iff]
    -- The difference with `f` is minus the regular part.
    refine ⟨-(V : Set ℂ).indicator g, neg_mem
      (indicator_mem_holomorphicSections_of_differentiableOn hg), fun z hz => ?_⟩
    rw [Submodule.coe_sub, Pi.sub_apply,
      holomorphicRestrict_apply_of_mem _ _ (Compacts.mem_inf_compl_toCloseds.mpr hz), Pi.neg_apply,
      Submodule.coe_mk, Submodule.coe_mk]
    exact neg_indicator_eq_indicator_sub hz.1 hz.2 (hfgh hz)

/-- *The quotient $`O(V \setminus K) / O(V)` is the space of holomorphic functions on
$`\mathbb{C} \setminus K` vanishing at infinity.* For a compact set {lean}`K` contained in an open
set $`V \subseteq \mathbb{C}`, restriction to $`V \setminus K` induces a complex-linear isomorphism
$`O_0(\mathbb{C} \setminus K) \simeq O(V \setminus K) / O(V)`. -/
def zeroAtInftyEquiv {K : Compacts ℂ} {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V) :
    zeroAtInftyHolomorphicSections K ≃ₗ[ℂ]
      holomorphicSections (V ⊓ K.toCloseds.compl) ⧸ throughCompact K V :=
  LinearEquiv.ofBijective (zeroAtInftyToQuotient K V)
    ⟨zeroAtInftyToQuotient_injective hKV, zeroAtInftyToQuotient_surjective hKV⟩

@[simp]
theorem zeroAtInftyEquiv_apply {K : Compacts ℂ} {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V)
    (h : zeroAtInftyHolomorphicSections K) :
    zeroAtInftyEquiv hKV h = zeroAtInftyToQuotient K V h :=
  (rfl)

/-- *The inverse of {name}`zeroAtInftyEquiv` is a Cauchy integral.* The function in
$`O_0(\mathbb{C} \setminus K)` representing the class of $`f \in O(V \setminus K)` is
$`w \mapsto -(2\pi i)^{-1} \oint_\Gamma \frac{f(z)}{z - w} \, dz`, for a cycle {lean}`Γ` in
$`V \setminus K`, null-homologous in {lean}`V` and winding once around every point of {lean}`K`, at
every point {lean}`w` off {lean}`Γ` around which {lean}`Γ` winds zero times. -/
theorem zeroAtInftyEquiv_symm_mk_apply {K : Compacts ℂ} {V : Opens ℂ}
    (hKV : (K : Set ℂ) ⊆ V) (f : holomorphicSections (V ⊓ K.toCloseds.compl))
    {Γ : Contour.Cycle} (hΓ : Γ.IsIn ((V : Set ℂ) \ K)) (hΓV : Γ.IsNullHomologous V)
    (hΓK : ∀ z ∈ (K : Set ℂ), Contour.Cycle.windingNumber z Γ = 1) {w : ℂ}
    (hw : w ∉ Contour.Cycle.trace Γ) (hw₀ : Contour.Cycle.windingNumber w Γ = 0) :
    ((zeroAtInftyEquiv hKV).symm (Submodule.Quotient.mk f) : ℂ → ℂ) w =
      -(2 * π * Complex.I)⁻¹ * Contour.Cycle.integral (fun z ↦ (f : ℂ → ℂ) z / (z - w)) Γ := by
  set h := (zeroAtInftyEquiv hKV).symm (Submodule.Quotient.mk f)
  have hq : zeroAtInftyToQuotient K V h = Submodule.Quotient.mk f :=
    (zeroAtInftyEquiv hKV).apply_symm_apply _
  rw [zeroAtInftyToQuotient_apply, Submodule.Quotient.eq, mem_throughCompact_iff] at hq
  obtain ⟨g, hg, hgf⟩ := hq
  obtain ⟨hd, -, hlim⟩ := mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.mp h.property
  -- `f = -g + h` on `V ∖ K`, so `h` is the singular part of `f`.
  have hfgh : EqOn f ((fun z => -g z) + (h : ℂ → ℂ)) ((V : Set ℂ) \ K) := fun z hz => by
    have hz' := hgf hz
    rw [Submodule.coe_sub, Pi.sub_apply,
      holomorphicRestrict_apply_of_mem _ _ (Compacts.mem_inf_compl_toCloseds.mpr hz)] at hz'
    simp only [Pi.add_apply]
    linear_combination hz'
  have hint := K.isCompact.isClosed.integral_div_sub_eq_of_windingNumber_eq_zero V.isOpen
    (mem_holomorphicSections_iff.mp hg).1.neg hd hlim hfgh hΓ hΓV hΓK hw hw₀
  rw [hint]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Restriction maps functions on $`V \setminus K` extending across {lean}`K` to functions on
$`V' \setminus K` extending across {lean}`K`. -/
theorem throughCompact_le_comap {K : Compacts ℂ} {V' V : Opens ℂ} (h : V' ≤ V) :
    throughCompact K V ≤
      (throughCompact K V').comap (holomorphicRestrict (inf_le_inf_right _ h)) :=
  range_holomorphicRestrict_le_comap _ _ _ h

/-- *Naturality in {lean}`V`.* For compact $`K \subseteq V' \subseteq V`, restricting classes from
$`V \setminus K` to $`V' \setminus K` intertwines the isomorphisms
$`O_0(\mathbb{C} \setminus K) \simeq O(V \setminus K) / O(V)` and
$`O_0(\mathbb{C} \setminus K) \simeq O(V' \setminus K) / O(V')`. In particular the restriction
$`O(V \setminus K) / O(V) \to O(V' \setminus K) / O(V')` is an isomorphism. -/
theorem mapQ_zeroAtInftyEquiv {K : Compacts ℂ} {V' V : Opens ℂ}
    (hKV' : (K : Set ℂ) ⊆ V') (h : V' ≤ V) (q : zeroAtInftyHolomorphicSections K) :
    (throughCompact K V).mapQ (throughCompact K V')
        (holomorphicRestrict (inf_le_inf_right _ h)) (throughCompact_le_comap h)
        (zeroAtInftyEquiv (hKV'.trans h) q) =
      zeroAtInftyEquiv hKV' q := by
  simp only [zeroAtInftyEquiv_apply, zeroAtInftyToQuotient_apply,
    Submodule.mapQ_apply, holomorphicRestrict_holomorphicRestrict]

/-! ### Hyperfunctions supported in a compact subset of the real line -/

/-- The non-real complex numbers avoid a compact set of the real line. -/
theorem nonRealOpen_le_compl_ofReal (K : Compacts ℝ) :
    nonRealOpen ≤ K.ofReal.toCloseds.compl := fun _ hz hzK =>
  mem_nonRealOpen_iff.mp hz (Compacts.mem_ofReal_iff.mp hzK).1

/-- A compact set of an open set $`U \subseteq \mathbb{R}` lies in $`W(U)`. -/
theorem ofReal_subset_complexNeighborhood {K : Compacts ℝ} {U : Opens ℝ}
    (hKU : (K : Set ℝ) ⊆ U) : (K.ofReal : Set ℂ) ⊆ complexNeighborhood U :=
  fun _ hz => mem_complexNeighborhood_iff.mpr (Or.inr (hKU (Compacts.mem_ofReal_iff.mp hz).2))

/-- The open set $`W(U \setminus K)` is $`W(U) \setminus K`. -/
theorem complexNeighborhood_inf_compl (U : Opens ℝ) (K : Compacts ℝ) :
    complexNeighborhood (U ⊓ K.toCloseds.compl) =
      complexNeighborhood U ⊓ K.ofReal.toCloseds.compl := by
  ext z
  simp only [SetLike.mem_coe, Opens.mem_inf, mem_complexNeighborhood_iff,
    Closeds.mem_compl, Compacts.mem_toCloseds, Compacts.mem_ofReal_iff]
  by_cases him : z.im = 0 <;> simp [him]

/-- The class in $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` of a holomorphic function on
$`\mathbb{C} \setminus K` vanishing at infinity, for a compact set {lean}`K` of the real line: the
hyperfunction on {lean}`U` represented by its restriction to $`\mathbb{C} \setminus \mathbb{R}`. -/
def zeroAtInftyToHyperfunction (K : Compacts ℝ) (U : Opens ℝ) :
    zeroAtInftyHolomorphicSections K.ofReal →ₗ[ℂ] OneDimBoundaryQuotient U :=
  (throughReal U).mkQ ∘ₗ holomorphicRestrict (nonRealOpen_le_compl_ofReal K) ∘ₗ
    Submodule.inclusion (zeroAtInftyHolomorphicSections_le_holomorphicSections _)

@[simp]
theorem zeroAtInftyToHyperfunction_apply (K : Compacts ℝ) (U : Opens ℝ)
    (h : zeroAtInftyHolomorphicSections K.ofReal) :
    zeroAtInftyToHyperfunction K U h =
      Submodule.Quotient.mk (holomorphicRestrict (nonRealOpen_le_compl_ofReal K)
        ⟨h, zeroAtInftyHolomorphicSections_le_holomorphicSections _ h.property⟩) :=
  (rfl)

/-- The hyperfunction class of a function in $`O_0(\mathbb{C} \setminus K)` is compatible with
restriction. -/
theorem oneDimBoundaryRestrict_zeroAtInftyToHyperfunction (K : Compacts ℝ)
    {U' U : Opens ℝ} (h : U' ≤ U) (q : zeroAtInftyHolomorphicSections K.ofReal) :
    oneDimBoundaryRestrict h (zeroAtInftyToHyperfunction K U q) =
      zeroAtInftyToHyperfunction K U' q := by
  rw [zeroAtInftyToHyperfunction_apply, zeroAtInftyToHyperfunction_apply,
    oneDimBoundaryRestrict_mk]

/-- *Injectivity.* For a compact set {lean}`K` contained in an open set $`U \subseteq \mathbb{R}`, a
holomorphic function on $`\mathbb{C} \setminus K` vanishing at infinity whose hyperfunction class on
{lean}`U` is zero is zero. -/
theorem zeroAtInftyToHyperfunction_injective {K : Compacts ℝ} {U : Opens ℝ}
    (hKU : (K : Set ℝ) ⊆ U) : Function.Injective (zeroAtInftyToHyperfunction K U) := by
  refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
  rw [zeroAtInftyToHyperfunction_apply, Submodule.Quotient.mk_eq_zero,
    mem_throughReal_iff] at hh
  obtain ⟨g, hg, hgh⟩ := hh
  obtain ⟨hd, hK, hlim⟩ := mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.mp h.property
  -- The extension `g` agrees with `h` on `W(U) ∖ K`, the real points being limits of non-real ones.
  have hgh' : EqOn g h (complexNeighborhood U ⊓ K.ofReal.toCloseds.compl :) :=
    eqOn_inf_of_eqOn_nonRealOpen (mem_holomorphicSections_iff.mp hg).1.continuousOn
      hd.continuousOn (nonRealOpen_le_complexNeighborhood U) (nonRealOpen_le_compl_ofReal K)
      fun z hz => (hgh hz).trans (holomorphicRestrict_apply_of_mem _ _ hz)
  have hzero := K.ofReal.isCompact.eqOn_zero_of_eqOn_of_tendsto_cocompact
    (complexNeighborhood U).isOpen (ofReal_subset_complexNeighborhood hKU)
    (mem_holomorphicSections_iff.mp hg).1 hd (fun z hz => hgh' hz) hlim
  refine Subtype.ext (funext fun z => ?_)
  by_cases hzK : z ∈ (K.ofReal : Set ℂ)
  exacts [hK z hzK, hzero.2 hzK]

/-- *The hyperfunctions supported in {lean}`K`.* For a compact set {lean}`K` contained in an open
set $`U \subseteq \mathbb{R}`, the hyperfunctions on {lean}`U` whose restriction to $`U \setminus K`
vanishes are exactly the classes of holomorphic functions on $`\mathbb{C} \setminus K` vanishing at
infinity. -/
theorem range_zeroAtInftyToHyperfunction {K : Compacts ℝ} {U : Opens ℝ}
    (hKU : (K : Set ℝ) ⊆ U) :
    LinearMap.range (zeroAtInftyToHyperfunction K U) =
      LinearMap.ker (oneDimBoundaryRestrict (inf_le_left : U ⊓ K.toCloseds.compl ≤ U)) := by
  refine le_antisymm ?_ fun q hq => ?_
  · -- A function holomorphic off `K` extends across `U ∖ K`, where `W(U ∖ K) = W(U) ∖ K`.
    rintro _ ⟨h, rfl⟩
    obtain ⟨hd, -, -⟩ := mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.mp h.property
    rw [LinearMap.mem_ker, oneDimBoundaryRestrict_zeroAtInftyToHyperfunction,
      zeroAtInftyToHyperfunction_apply, Submodule.Quotient.mk_eq_zero,
      mem_throughReal_iff]
    refine ⟨_, indicator_mem_holomorphicSections_of_differentiableOn
      (hd.mono (complexNeighborhood_inf_compl U K ▸ inf_le_right)), fun z hz => ?_⟩
    rw [indicator_of_mem (nonRealOpen_le_complexNeighborhood _ hz),
      holomorphicRestrict_apply_of_mem _ _ hz]
  · -- A representative extending across `U ∖ K` has its singular part along `K` in `O₀(ℂ ∖ K)`.
    induction q using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearMap.mem_ker, oneDimBoundaryRestrict_mk, Submodule.Quotient.mk_eq_zero,
        mem_throughReal_iff, complexNeighborhood_inf_compl] at hq
      obtain ⟨F, hF, hFf⟩ := hq
      obtain ⟨g, h, hg, hh, hlim, hFgh⟩ :=
        K.ofReal.isCompact.exists_eqOn_add_tendsto_cocompact
          (complexNeighborhood U).isOpen (ofReal_subset_complexNeighborhood hKU)
          (mem_holomorphicSections_iff.mp hF).1
      refine ⟨⟨_, indicator_mem_zeroAtInftyHolomorphicSections hh hlim⟩, ?_⟩
      rw [zeroAtInftyToHyperfunction_apply, Submodule.Quotient.eq, mem_throughReal_iff]
      -- The difference with `f` is minus the regular part, holomorphic on `W(U)`.
      refine ⟨-(complexNeighborhood U : Set ℂ).indicator g, neg_mem
        (indicator_mem_holomorphicSections_of_differentiableOn hg), fun z hz => ?_⟩
      have hzW : z ∈ complexNeighborhood U := nonRealOpen_le_complexNeighborhood U hz
      have hzK : z ∉ (K.ofReal : Set ℂ) := fun h ↦ Closeds.mem_compl.mp
        (nonRealOpen_le_compl_ofReal K hz) (Compacts.mem_toCloseds.mpr h)
      rw [Submodule.coe_sub, Pi.sub_apply, holomorphicRestrict_apply_of_mem _ _ hz, ← hFf hz,
        Pi.neg_apply, Submodule.coe_mk, Submodule.coe_mk]
      exact neg_indicator_eq_indicator_sub hzW hzK (hFgh ⟨hzW, hzK⟩)

/-- *Hyperfunctions with compact support.* For a compact set {lean}`K` contained in an open set
$`U \subseteq \mathbb{R}`, the space of one-dimensional hyperfunctions on {lean}`U` supported in
{lean}`K`, the classes in $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` whose restriction to
$`U \setminus K` vanishes, is isomorphic to the space of holomorphic functions on
$`\mathbb{C} \setminus K` vanishing at infinity. -/
def zeroAtInftyEquivSupported {K : Compacts ℝ} {U : Opens ℝ} (hKU : (K : Set ℝ) ⊆ U) :
    zeroAtInftyHolomorphicSections K.ofReal ≃ₗ[ℂ]
      LinearMap.ker (oneDimBoundaryRestrict (inf_le_left : U ⊓ K.toCloseds.compl ≤ U)) :=
  (LinearEquiv.ofInjective _ (zeroAtInftyToHyperfunction_injective hKU)).trans
    (LinearEquiv.ofEq _ _ (range_zeroAtInftyToHyperfunction hKU))

@[simp]
theorem coe_zeroAtInftyEquivSupported_apply {K : Compacts ℝ} {U : Opens ℝ}
    (hKU : (K : Set ℝ) ⊆ U) (h : zeroAtInftyHolomorphicSections K.ofReal) :
    (zeroAtInftyEquivSupported hKU h : OneDimBoundaryQuotient U) =
      zeroAtInftyToHyperfunction K U h :=
  (rfl)

end TauCeti.Hyperfunction
