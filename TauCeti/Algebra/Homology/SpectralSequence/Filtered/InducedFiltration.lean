/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.HomologyImage
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative
import scripts.DocRoles

set_option doc.verso true

/-!
# The induced filtration of the cohomology and the limit of the pages, with products

Let $`K` be an $`\mathbb{N}`-indexed cochain complex of modules over a commutative ring $`R` with a
decreasing filtration $`F^s K`, $`s \in \mathbb{Z}`, by subcomplexes
({name}`CochainComplex.SubmoduleFiltration`), and let $`E_r^{s,n}` be the pages of its spectral
sequence built from almost cycles ({name}`CochainComplex.SubmoduleFiltration.page`). This file
identifies the pages, at the positions where they have stopped changing, with the graded pieces of
the cohomology of $`K`, compatibly with products.

The *induced filtration* of the cohomology is

$`F^s H^n(K) = im (H^n(F^s K) \to H^n(K))`
({forward}`CochainComplex.SubmoduleFiltration.homologyFiltration`),

the classes of the cocycles of filtration $`s`, $`Z_{\infty}^{s,n} = F^s K^n \cap \ker d`
({forward}`CochainComplex.SubmoduleFiltration.filtrationCycles`), that is, the classes represented
in $`F^s K^n` ({name}`HomologicalComplex.moduleCatHomologyImage`). Its graded piece
$`gr^s H^n(K) = F^s H^n(K) / F^{s+1} H^n(K)`
({forward}`CochainComplex.SubmoduleFiltration.homologyGr`) is the quotient of $`Z_{\infty}^{s,n}` by
$`Z_{\infty}^{s+1,n} + B_{\infty}^{s,n}`, where $`B_{\infty}^{s,n} = F^s K^n \cap d K^{n-1}` are the
coboundaries of filtration $`s` ({forward}`CochainComplex.SubmoduleFiltration.filtrationBoundaries`,
{forward}`CochainComplex.SubmoduleFiltration.toHomologyGr_eq_zero_iff`).

Page $`r` is $`E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})`. Two conditions make it
the graded piece $`gr^s H^n(K)`:

* if the differential sends no nonzero element of $`F^s K^n` into $`F^{s+r} K^{n+1}`, then the
  almost cycles $`Z_r^{s,n}` and $`Z_{r-1}^{s+1,n}` are cocycles, all differentials $`d_{r'}`,
  $`r' \ge r`, out of $`(s, n)` vanish, and the class of an almost cycle defines a surjection
  $`E_r^{s,n} \to gr^s H^n(K)` ({forward}`CochainComplex.SubmoduleFiltration.pageToHomologyGr`,
  {forward}`CochainComplex.SubmoduleFiltration.pageToHomologyGr_surjective`);
* if moreover every coboundary of filtration $`s` lies in $`Z_{r-1}^{s+1,n} + B_{r-1}^{s,n}`, so
  that no differential $`d_{r'}`, $`r' \ge r`, reaches $`(s, n)`, this surjection is an isomorphism
  ({forward}`CochainComplex.SubmoduleFiltration.pageToHomologyGr_injective`,
  {forward}`CochainComplex.SubmoduleFiltration.pageEquivHomologyGr`). This holds when
  $`F^{s-r+1} K^{n-1} = K^{n-1}`
  ({forward}`CochainComplex.SubmoduleFiltration.filtrationBoundaries_le_almostBoundaries`).

For a filtration that is finite in each degree, both conditions hold on every page $`r` large
compared with $`s` and $`n`, and $`E_r^{s,n}` is the limit page
$`E_{\infty}^{s,n} \cong gr^s H^n(K)`.

*Products.* Let $`\mu : K_1 \times K_2 \to K_0` be a family of bilinear products obeying the Leibniz
rule and multiplicative for the filtrations, $`\mu(F^s K_1, F^t K_2) \subseteq F^{s+t} K_0`, as in
{module}`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative`. The product it induces
on cohomology ({name}`TauCeti.CochainComplex.moduleCatHomologyMap₂`) respects the induced
filtrations
({forward}`CochainComplex.SubmoduleFiltration.moduleCatHomologyMap₂_mem_homologyFiltration`), so it
induces products $`gr^s H^p(K_1) \times gr^t H^q(K_2) \to gr^{s+t} H^{p+q}(K_0)` of the graded
pieces ({forward}`CochainComplex.SubmoduleFiltration.homologyGrProduct`). Where the pages have
stopped changing, the product on page $`r` ({name}`CochainComplex.SubmoduleFiltration.pageProduct`)
is this product of graded pieces
({forward}`CochainComplex.SubmoduleFiltration.pageToHomologyGr_pageProduct`): the product on the
limit page is the one induced by the product on cohomology.

## Main definitions

In the namespace {name}`CochainComplex.SubmoduleFiltration`:

* {forward (full := CochainComplex.SubmoduleFiltration.filtrationCycles)}`filtrationCycles`,
  {forward (full := CochainComplex.SubmoduleFiltration.filtrationBoundaries)}`filtrationBoundaries`:
  the cocycles $`Z_{\infty}^{s,n}` and coboundaries $`B_{\infty}^{s,n}` of filtration $`s`.
* {forward (full := CochainComplex.SubmoduleFiltration.toHomology)}`toHomology`: the cohomology
  class of a cocycle of filtration $`s`.
* {forward (full := CochainComplex.SubmoduleFiltration.homologyFiltration)}`homologyFiltration`: the
  induced filtration $`F^s H^n(K)`.
* {forward (full := CochainComplex.SubmoduleFiltration.homologyGr)}`homologyGr`: its graded piece
  $`gr^s H^n(K)`, and
  {forward (full := CochainComplex.SubmoduleFiltration.toHomologyGr)}`toHomologyGr`, the class there
  of a cocycle of filtration $`s`.
* {forward (full := CochainComplex.SubmoduleFiltration.pageToHomologyGr)}`pageToHomologyGr`: the map
  $`E_r^{s,n} \to gr^s H^n(K)` once the differentials out of $`(s, n)` vanish, and
  {forward (full := CochainComplex.SubmoduleFiltration.pageEquivHomologyGr)}`pageEquivHomologyGr`,
  the isomorphism once those into $`(s, n)` vanish too.
* {forward (full := CochainComplex.SubmoduleFiltration.homologyGrProduct)}`homologyGrProduct`: the
  product of graded pieces of the cohomology.

## Main results

* {forward (full := CochainComplex.SubmoduleFiltration.toHomologyGr_eq_zero_iff)}`toHomologyGr_eq_zero_iff`:
  $`gr^s H^n(K) = Z_{\infty}^{s,n} / (Z_{\infty}^{s+1,n} + B_{\infty}^{s,n})`.
* {forward (full := CochainComplex.SubmoduleFiltration.pageToHomologyGr_surjective)}`pageToHomologyGr_surjective`,
  {forward (full := CochainComplex.SubmoduleFiltration.pageToHomologyGr_injective)}`pageToHomologyGr_injective`:
  the limit page is the graded piece.
* {forward (full := CochainComplex.SubmoduleFiltration.moduleCatHomologyMap₂_mem_homologyFiltration)}`moduleCatHomologyMap₂_mem_homologyFiltration`:
  the product on cohomology respects the induced filtrations.
* {forward (full := CochainComplex.SubmoduleFiltration.pageToHomologyGr_pageProduct)}`pageToHomologyGr_pageProduct`:
  the product on the limit page is the product of graded pieces.

## References

* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, Theorem 2.6 and the products of
  Theorem 2.14.
* J. P. May, _A primer on spectral sequences_: the spectral sequence of a filtered complex and its
  products.
* The Stacks Project, Tag 012K, Section 12.24, _Spectral sequences: filtered complexes_.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open TauCeti.CochainComplex
  (moduleCatHomologyMap₂ moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk)

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

section Graded

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-! ### Cocycles and coboundaries of a given filtration -/

/-- The *cocycles of filtration {lean}`s`* $`Z_{\infty}^{s,n} = F^s K^n \cap \ker d`. -/
def filtrationCycles (s : ℤ) (n : ℕ) : Submodule R (K.X n) :=
  𝓕.F s n ⊓ LinearMap.ker (K.d n (n + 1)).hom

theorem mem_filtrationCycles_iff {s : ℤ} {n : ℕ} {x : K.X n} :
    x ∈ 𝓕.filtrationCycles s n ↔ x ∈ 𝓕.F s n ∧ (K.d n (n + 1)).hom x = 0 :=
  Iff.rfl

/-- The cocycles of filtration {lean}`s'` are cocycles of filtration $`s \le s'`. -/
theorem filtrationCycles_le_filtrationCycles {s s' : ℤ} (h : s ≤ s') (n : ℕ) :
    𝓕.filtrationCycles s' n ≤ 𝓕.filtrationCycles s n :=
  inf_le_inf_right _ (𝓕.antitone n h)

/-- A cocycle of filtration {lean}`s` is an almost cycle of filtration {lean}`s` and every depth. -/
theorem filtrationCycles_le_almostCycles (r s : ℤ) (n : ℕ) :
    𝓕.filtrationCycles s n ≤ 𝓕.almostCycles r s n := fun x hx ↦
  𝓕.mem_almostCycles_iff.2 ⟨hx.1, by
    rw [(𝓕.mem_filtrationCycles_iff.1 hx).2]
    exact zero_mem _⟩

/-- If the differential sends no nonzero element of $`F^s K^n` into $`F^t K^{n+1}`, $`t = s + r`,
every almost cycle of filtration {lean}`s` and depth {lean}`r` in degree {lean}`n` is a cocycle. -/
theorem almostCycles_le_filtrationCycles {r s t : ℤ} (hst : s + r = t) {n : ℕ}
    (hZ : 𝓕.F t (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥) :
    𝓕.almostCycles r s n ≤ 𝓕.filtrationCycles s n := fun _ hx ↦
  𝓕.mem_filtrationCycles_iff.2 ⟨𝓕.mem_F_of_mem_almostCycles hx,
    (Submodule.eq_bot_iff _).1 hZ _
      ⟨hst ▸ 𝓕.d_mem_F_of_mem_almostCycles hx,
        Submodule.mem_map_of_mem (𝓕.mem_F_of_mem_almostCycles hx)⟩⟩

/-- The *coboundaries of filtration {lean}`s`* $`B_{\infty}^{s,n} = F^s K^n \cap d K^{n-1}`. There
are none in degree $`0`. -/
def filtrationBoundaries (s : ℤ) : ∀ n : ℕ, Submodule R (K.X n)
  | 0 => ⊥
  | n + 1 => 𝓕.F s (n + 1) ⊓ LinearMap.range (K.d n (n + 1)).hom

@[simp]
theorem filtrationBoundaries_zero (s : ℤ) : 𝓕.filtrationBoundaries s 0 = ⊥ :=
  (rfl)

theorem filtrationBoundaries_succ (s : ℤ) (n : ℕ) :
    𝓕.filtrationBoundaries s (n + 1) = 𝓕.F s (n + 1) ⊓ LinearMap.range (K.d n (n + 1)).hom :=
  (rfl)

/-- Coboundaries of filtration {lean}`s` are cocycles of filtration {lean}`s`. -/
theorem filtrationBoundaries_le_filtrationCycles (s : ℤ) (n : ℕ) :
    𝓕.filtrationBoundaries s n ≤ 𝓕.filtrationCycles s n := by
  cases n with
  | zero => simp
  | succ n =>
    rintro _ ⟨hy, z, rfl⟩
    exact 𝓕.mem_filtrationCycles_iff.2 ⟨hy, K.d_comp_d_apply n (n + 1) (n + 1 + 1) z⟩

/-- Almost boundaries of filtration {lean}`s` are coboundaries of filtration {lean}`s`. -/
theorem almostBoundaries_le_filtrationBoundaries (r s : ℤ) (n : ℕ) :
    𝓕.almostBoundaries r s n ≤ 𝓕.filtrationBoundaries s n := by
  cases n with
  | zero => simp
  | succ n =>
    intro y hy
    obtain ⟨z, -, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hy
    exact ⟨𝓕.mem_F_of_mem_almostBoundaries hy, LinearMap.mem_range_self _ z⟩

/-- If $`F^{s-r+1} K^{n-1} = K^{n-1}`, every coboundary of filtration {lean}`s` is an almost
boundary of depth $`r - 1`. -/
theorem filtrationBoundaries_le_almostBoundaries {r s : ℤ} {n : ℕ}
    (h : ∀ m, m + 1 = n → 𝓕.F (s - r + 1) m = ⊤) :
    𝓕.filtrationBoundaries s n ≤ 𝓕.almostBoundaries (r - 1) s n := by
  cases n with
  | zero => simp
  | succ n =>
    rintro _ ⟨hy, z, rfl⟩
    refine (𝓕.mem_almostBoundaries_succ_iff).2 ⟨z, 𝓕.mem_almostCycles_iff.2 ⟨?_, ?_⟩, rfl⟩
    · rw [show s - (r - 1) = s - r + 1 by omega, h n rfl]
      exact Submodule.mem_top
    · rwa [show s - (r - 1) + (r - 1) = s by omega]

/-! ### The induced filtration of the cohomology -/

/-- The *cohomology class* in $`H^n(K)` of a cocycle of filtration {lean}`s`. -/
def toHomology (s : ℤ) (n : ℕ) : 𝓕.filtrationCycles s n →ₗ[R] K.homology n :=
  K.moduleCatHomologyClass (CochainComplex.next ℕ n) (𝓕.filtrationCycles s n).subtype
    fun x ↦ (𝓕.mem_filtrationCycles_iff.1 x.property).2

theorem toHomology_apply (s : ℤ) (n : ℕ) (x : 𝓕.filtrationCycles s n) :
    𝓕.toHomology s n x = K.homologyπ n (K.moduleCatCyclesMk (x : K.X n) (n + 1)
      (CochainComplex.next ℕ n) (𝓕.mem_filtrationCycles_iff.1 x.property).2) :=
  K.moduleCatHomologyClass_apply _ _ _ x

/-- The class of a cocycle does not depend on the filtration in which it is viewed. -/
theorem toHomology_eq_toHomology_of_coe_eq {s t : ℤ} {n : ℕ} {x : 𝓕.filtrationCycles s n}
    {y : 𝓕.filtrationCycles t n} (h : (x : K.X n) = y) :
    𝓕.toHomology s n x = 𝓕.toHomology t n y := by
  rw [toHomology_apply, toHomology_apply]
  congr 1
  exact K.moduleCat_iCycles_injective n (by simp [h])

@[simp]
theorem toHomology_inclusion {s s' : ℤ} (h : s ≤ s') (n : ℕ) (x : 𝓕.filtrationCycles s' n) :
    𝓕.toHomology s n (Submodule.inclusion (𝓕.filtrationCycles_le_filtrationCycles h n) x) =
      𝓕.toHomology s' n x :=
  𝓕.toHomology_eq_toHomology_of_coe_eq rfl

/-- Two cocycles of filtrations {lean}`s` and {lean}`t` have the same cohomology class exactly when
their difference is a coboundary. -/
theorem toHomology_eq_toHomology_iff {s t : ℤ} {n : ℕ} (x : 𝓕.filtrationCycles s n)
    (y : 𝓕.filtrationCycles t n) :
    𝓕.toHomology s n x = 𝓕.toHomology t n y ↔
      ∃ z : K.X ((ComplexShape.up ℕ).prev n), (K.d _ n).hom z = (x : K.X n) - y := by
  rw [toHomology_apply, toHomology_apply, K.moduleCat_homologyπ_eq_iff rfl,
    iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

/-- The coboundaries of filtration {lean}`s` are the coboundaries lying in $`F^s K^n`, in every
degree. -/
theorem mem_filtrationBoundaries_iff {s : ℤ} {n : ℕ} {x : K.X n} :
    x ∈ 𝓕.filtrationBoundaries s n ↔
      x ∈ 𝓕.F s n ∧ ∃ z : K.X ((ComplexShape.up ℕ).prev n), (K.d _ n).hom z = x := by
  cases n with
  | zero =>
    -- No differential enters degree `0`.
    rw [filtrationBoundaries_zero, Submodule.mem_bot]
    have hd : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
    simp only [hd, ModuleCat.hom_zero, LinearMap.zero_apply, exists_const]
    exact ⟨fun h ↦ ⟨h ▸ zero_mem _, h.symm⟩, fun h ↦ h.2.symm⟩
  | succ n =>
    rw [CochainComplex.prev_nat_succ]
    exact Iff.rfl

/-- The *induced filtration* $`F^s H^n(K) = im (H^n(F^s K) \to H^n(K))`: the classes represented by
a cocycle of filtration {lean}`s` ({name}`HomologicalComplex.moduleCatHomologyImage`). -/
abbrev homologyFiltration (s : ℤ) (n : ℕ) : Submodule R (K.homology n) :=
  K.moduleCatHomologyImage n (𝓕.F s n)

theorem toHomology_mem_homologyFiltration (s : ℤ) (n : ℕ) (x : 𝓕.filtrationCycles s n) :
    𝓕.toHomology s n x ∈ 𝓕.homologyFiltration s n := by
  rw [toHomology_apply]
  exact homologyπ_mem_moduleCatHomologyImage (by rw [iCycles_moduleCatCyclesMk]; exact x.property.1)

/-- The induced filtration consists of the classes of the cocycles of filtration {lean}`s`. -/
theorem range_toHomology (s : ℤ) (n : ℕ) :
    LinearMap.range (𝓕.toHomology s n) = 𝓕.homologyFiltration s n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact 𝓕.toHomology_mem_homologyFiltration s n x
  · intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_moduleCatHomologyImage_iff.1 hc
    refine ⟨⟨K.iCycles n z, hz, K.moduleCat_d_iCycles_apply n _ z⟩, ?_⟩
    rw [toHomology_apply]
    congr 1
    exact K.moduleCat_iCycles_injective n (iCycles_moduleCatCyclesMk ..)

/-- The induced filtration is decreasing. -/
theorem homologyFiltration_le_homologyFiltration {s s' : ℤ} (h : s ≤ s') (n : ℕ) :
    𝓕.homologyFiltration s' n ≤ 𝓕.homologyFiltration s n :=
  moduleCatHomologyImage_mono K n (𝓕.antitone n h)

/-- The *graded piece* $`gr^s H^n(K) = F^s H^n(K) / F^{s+1} H^n(K)` of the induced filtration. -/
abbrev homologyGr (s : ℤ) (n : ℕ) : Type v :=
  𝓕.homologyFiltration s n ⧸
    (𝓕.homologyFiltration (s + 1) n).comap (𝓕.homologyFiltration s n).subtype

/-- The class in $`gr^s H^n(K)` of a cocycle of filtration {lean}`s`. -/
def toHomologyGr (s : ℤ) (n : ℕ) : 𝓕.filtrationCycles s n →ₗ[R] 𝓕.homologyGr s n :=
  Submodule.mkQ _ ∘ₗ
    (𝓕.toHomology s n).codRestrict _ (𝓕.toHomology_mem_homologyFiltration s n)

theorem toHomologyGr_apply (s : ℤ) (n : ℕ) (x : 𝓕.filtrationCycles s n) :
    𝓕.toHomologyGr s n x =
      Submodule.Quotient.mk ⟨𝓕.toHomology s n x, 𝓕.toHomology_mem_homologyFiltration s n x⟩ :=
  (rfl)

theorem toHomologyGr_surjective (s : ℤ) (n : ℕ) : Function.Surjective (𝓕.toHomologyGr s n) :=
  (Submodule.mkQ_surjective _).comp fun c ↦ by
    obtain ⟨x, hx⟩ := (𝓕.range_toHomology s n).ge c.property
    exact ⟨x, Subtype.ext hx⟩

/-- *The graded piece through cocycles*: a cocycle of filtration {lean}`s` has zero class in
$`gr^s H^n(K)` exactly when it is the sum of a cocycle of filtration $`s + 1` and a coboundary of
filtration {lean}`s`, so that
$`gr^s H^n(K) = Z_{\infty}^{s,n} / (Z_{\infty}^{s+1,n} + B_{\infty}^{s,n})`. -/
theorem toHomologyGr_eq_zero_iff {s : ℤ} {n : ℕ} (x : 𝓕.filtrationCycles s n) :
    𝓕.toHomologyGr s n x = 0 ↔
      (x : K.X n) ∈ 𝓕.filtrationCycles (s + 1) n ⊔ 𝓕.filtrationBoundaries s n := by
  rw [toHomologyGr_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, ← 𝓕.range_toHomology (s + 1) n, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := (𝓕.toHomology_eq_toHomology_iff x y).1 hy.symm
    -- `x = y + (x - y)`, with `x - y = d z` a coboundary of filtration `s`.
    refine Submodule.mem_sup.2 ⟨y, y.property, _, ?_, add_sub_cancel _ _⟩
    exact 𝓕.mem_filtrationBoundaries_iff.2
      ⟨sub_mem x.property.1 (𝓕.antitone n (by omega) y.property.1), z, hz⟩
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    refine ⟨⟨a, ha⟩, ((𝓕.toHomology_eq_toHomology_iff x ⟨a, ha⟩).2 ?_).symm⟩
    obtain ⟨-, z, hz⟩ := 𝓕.mem_filtrationBoundaries_iff.1 hb
    exact ⟨z, by rw [hz, ← hab, add_sub_cancel_left]⟩

/-! ### The limit of the pages -/

variable {𝓕} in
/-- An almost cycle of depth {lean}`r` vanishing on page {lean}`r` has zero class in $`gr^s H^n(K)`,
when the differential sends no nonzero element of $`F^s K^n` into $`F^{s+r} K^{n+1}`. -/
private lemma toHomologyGr_eq_zero_of_mem_sup {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (x : 𝓕.filtrationCycles s n)
    (hx : (x : K.X n) ∈ 𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n) :
    𝓕.toHomologyGr s n x = 0 :=
  (𝓕.toHomologyGr_eq_zero_iff x).2 (sup_le_sup
    -- `d (F^{s+1} Kⁿ) ⊆ d (F^s Kⁿ)`, so the hypothesis also holds for filtration `s + 1`.
    (𝓕.almostCycles_le_filtrationCycles (t := s + r) (by omega) (eq_bot_iff.2
      ((inf_le_inf_left _ (Submodule.map_mono (𝓕.antitone n (by omega)))).trans hZ.le)))
    (𝓕.almostBoundaries_le_filtrationBoundaries (r - 1) s n) hx)

/-- *The limit of the pages*: when the differential sends no nonzero element of $`F^s K^n` into
$`F^{s+r} K^{n+1}`, so that the differentials $`d_{r'}`, $`r' \ge r`, out of $`(s, n)` vanish, the
class in $`gr^s H^n(K)` of an almost cycle of depth {lean}`r`, which is then a cocycle, induces a
map $`E_r^{s,n} \to gr^s H^n(K)`. -/
def pageToHomologyGr {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥) :
    𝓕.page r s n →ₗ[R] 𝓕.homologyGr s n :=
  Submodule.liftQ _
    (𝓕.toHomologyGr s n ∘ₗ Submodule.inclusion (𝓕.almostCycles_le_filtrationCycles rfl hZ))
    fun _ hx ↦ toHomologyGr_eq_zero_of_mem_sup hZ _ hx

/-- The map from page {lean}`r` to $`gr^s H^n(K)` sends the class of an almost cycle to the class of
its cohomology class. -/
@[simp]
theorem pageToHomologyGr_mk {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (x : 𝓕.almostCycles r s n) :
    𝓕.pageToHomologyGr hZ (Submodule.Quotient.mk x) =
      𝓕.toHomologyGr s n (Submodule.inclusion (𝓕.almostCycles_le_filtrationCycles rfl hZ) x) :=
  (rfl)

/-- Every class of $`gr^s H^n(K)` lives on page {lean}`r`, once the differentials out of $`(s, n)`
vanish from page {lean}`r` on. -/
theorem pageToHomologyGr_surjective {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥) :
    Function.Surjective (𝓕.pageToHomologyGr hZ) := by
  intro c
  obtain ⟨x, rfl⟩ := 𝓕.toHomologyGr_surjective s n c
  exact ⟨Submodule.Quotient.mk
    (Submodule.inclusion (𝓕.filtrationCycles_le_almostCycles r s n) x), rfl⟩

/-- The map from page {lean}`r` to $`gr^s H^n(K)` is injective when moreover every coboundary of
filtration {lean}`s` vanishes on page {lean}`r`, so that no differential $`d_{r'}`, $`r' \ge r`,
reaches $`(s, n)`.
-/
theorem pageToHomologyGr_injective {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (hB : 𝓕.filtrationBoundaries s n ≤
      𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n) :
    Function.Injective (𝓕.pageToHomologyGr hZ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, pageToHomologyGr_mk, toHomologyGr_eq_zero_iff,
    Submodule.coe_inclusion] at hx
  rw [Submodule.mkQ_apply, page_mk_eq_zero_iff]
  -- `x = a + b` with `a` a cocycle of filtration `s + 1` and `b` a coboundary of filtration `s`.
  exact sup_le (le_sup_left.trans' (𝓕.filtrationCycles_le_almostCycles (r - 1) (s + 1) n)) hB hx

/-- *The limit page is the graded piece of the cohomology*: when the differential sends no nonzero
element of $`F^s K^n` into $`F^{s+r} K^{n+1}` and every coboundary of filtration {lean}`s` vanishes
on page {lean}`r`, $`E_r^{s,n} \cong gr^s H^n(K)`. -/
def pageEquivHomologyGr {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (hB : 𝓕.filtrationBoundaries s n ≤
      𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n) :
    𝓕.page r s n ≃ₗ[R] 𝓕.homologyGr s n :=
  LinearEquiv.ofBijective (𝓕.pageToHomologyGr hZ)
    ⟨𝓕.pageToHomologyGr_injective hZ hB, 𝓕.pageToHomologyGr_surjective hZ⟩

@[simp]
theorem coe_pageEquivHomologyGr {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (hB : 𝓕.filtrationBoundaries s n ≤
      𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n) :
    ⇑(𝓕.pageEquivHomologyGr hZ hB) = 𝓕.pageToHomologyGr hZ :=
  (rfl)

end Graded

/-! ### Products -/

section Product

variable {K₁ K₂ K₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  {𝓕₁ : SubmoduleFiltration K₁} {𝓕₂ : SubmoduleFiltration K₂} {𝓕₀ : SubmoduleFiltration K₀}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hμF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → μ p q n h a b ∈ 𝓕₀.F (s + t) n)

include hμ hμF in
/-- The product of cocycles of filtrations {lean}`s` and {lean}`t` is a cocycle of every filtration
$`u \le s + t`. -/
theorem product_mem_filtrationCycles {s t u : ℤ} (hu : u ≤ s + t) {p q n : ℕ} (h : p + q = n)
    {a : K₁.X p} {b : K₂.X q} (ha : a ∈ 𝓕₁.filtrationCycles s p)
    (hb : b ∈ 𝓕₂.filtrationCycles t q) : μ p q n h a b ∈ 𝓕₀.filtrationCycles u n :=
  𝓕₀.mem_filtrationCycles_iff.2 ⟨𝓕₀.antitone n hu (hμF s t p q n h ha.1 hb.1), by
    rw [hμ, (𝓕₁.mem_filtrationCycles_iff.1 ha).2, (𝓕₂.mem_filtrationCycles_iff.1 hb).2]
    simp⟩

/-- The product on cohomology of the classes of two cocycles of filtrations {lean}`s` and {lean}`t`
is the class of their product, a cocycle of filtration $`u \le s + t`. -/
theorem moduleCatHomologyMap₂_toHomology {s t u : ℤ} (hu : u ≤ s + t) {p q n : ℕ}
    (h : p + q = n) (x : 𝓕₁.filtrationCycles s p) (y : 𝓕₂.filtrationCycles t q) :
    moduleCatHomologyMap₂ μ hμ p q n h (𝓕₁.toHomology s p x) (𝓕₂.toHomology t q y) =
      𝓕₀.toHomology u n
        ⟨μ p q n h x y, product_mem_filtrationCycles μ hμ hμF hu h x.property y.property⟩ := by
  rw [toHomology_apply, toHomology_apply, toHomology_apply,
    moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk]

include hμF in
/-- *The product on cohomology respects the induced filtrations*:
$`F^s H^p(K_1) \cdot F^t H^q(K_2) \subseteq F^u H^{p+q}(K_0)` for $`u \le s + t`. -/
theorem moduleCatHomologyMap₂_mem_homologyFiltration {s t u : ℤ} (hu : u ≤ s + t) {p q n : ℕ}
    (h : p + q = n) {a : K₁.homology p} {b : K₂.homology q}
    (ha : a ∈ 𝓕₁.homologyFiltration s p) (hb : b ∈ 𝓕₂.homologyFiltration t q) :
    moduleCatHomologyMap₂ μ hμ p q n h a b ∈ 𝓕₀.homologyFiltration u n := by
  rw [← range_toHomology] at ha hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [moduleCatHomologyMap₂_toHomology μ hμ hμF hu]
  exact 𝓕₀.toHomology_mem_homologyFiltration u n _

/-- The product $`F^s H^p(K_1) \times F^t H^q(K_2) \to F^u H^{p+q}(K_0)` of the induced filtrations,
for $`u \le s + t`. -/
def homologyFiltrationProduct {s t u : ℤ} (hu : u ≤ s + t) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.homologyFiltration s p →ₗ[R] 𝓕₂.homologyFiltration t q →ₗ[R] 𝓕₀.homologyFiltration u n :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨moduleCatHomologyMap₂ μ hμ p q n h a b,
      moduleCatHomologyMap₂_mem_homologyFiltration μ hμ hμF hu h a.property b.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem coe_homologyFiltrationProduct_apply {s t u : ℤ} (hu : u ≤ s + t) (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.homologyFiltration s p) (b : 𝓕₂.homologyFiltration t q) :
    (homologyFiltrationProduct μ hμ hμF hu p q n h a b : K₀.homology n) =
      moduleCatHomologyMap₂ μ hμ p q n h a b :=
  (rfl)

/-- *The product of graded pieces* $`gr^s H^p(K_1) \times gr^t H^q(K_2) \to gr^u H^n(K_0)`, for
$`u = s + t` and $`n = p + q`, induced by the product on cohomology. -/
def homologyGrProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.homologyGr s p →ₗ[R] 𝓕₂.homologyGr t q →ₗ[R] 𝓕₀.homologyGr u n :=
  LinearMap.liftQ₂ _ _
    ((homologyFiltrationProduct μ hμ hμF hu.ge p q n h).compr₂ (Submodule.mkQ _))
    (fun _ ha ↦ LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).2
      (moduleCatHomologyMap₂_mem_homologyFiltration μ hμ hμF (by omega) h ha b.property))
    (fun _ hb ↦ LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).2
      (moduleCatHomologyMap₂_mem_homologyFiltration μ hμ hμF (by omega) h a.property hb))

/-- The product of graded pieces on classes of elements of the induced filtrations. -/
@[simp]
theorem homologyGrProduct_mk (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (a : 𝓕₁.homologyFiltration s p) (b : 𝓕₂.homologyFiltration t q) :
    homologyGrProduct μ hμ hμF s t u hu p q n h (Submodule.Quotient.mk a)
        (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (homologyFiltrationProduct μ hμ hμF hu.ge p q n h a b) :=
  (rfl)

/-- The product of graded pieces on classes of cocycles: the class of the product of representing
cocycles. -/
@[simp]
theorem homologyGrProduct_toHomologyGr (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : 𝓕₁.filtrationCycles s p) (y : 𝓕₂.filtrationCycles t q) :
    homologyGrProduct μ hμ hμF s t u hu p q n h (𝓕₁.toHomologyGr s p x) (𝓕₂.toHomologyGr t q y) =
      𝓕₀.toHomologyGr u n
        ⟨μ p q n h x y, product_mem_filtrationCycles μ hμ hμF hu.ge h x.property y.property⟩ := by
  rw [toHomologyGr_apply, toHomologyGr_apply, toHomologyGr_apply, homologyGrProduct_mk]
  congr 1
  exact Subtype.ext (moduleCatHomologyMap₂_toHomology μ hμ hμF hu.ge h x y)

/-- *The product on the limit page is induced by the product on cohomology*: where the differentials
send no nonzero element of filtration {lean}`s`, {lean}`t`, respectively $`u = s + t` into
filtration $`s + r`, $`t + r`, respectively $`u + r`, the maps from page {lean}`r` to the graded
pieces of the cohomology ({name}`CochainComplex.SubmoduleFiltration.pageToHomologyGr`) carry the
product on page {lean}`r` to the product of graded pieces. -/
theorem pageToHomologyGr_pageProduct {r s t u : ℤ} (hu : s + t = u) {p q n : ℕ} (h : p + q = n)
    (hZ₁ : 𝓕₁.F (s + r) (p + 1) ⊓ (𝓕₁.F s p).map (K₁.d p (p + 1)).hom = ⊥)
    (hZ₂ : 𝓕₂.F (t + r) (q + 1) ⊓ (𝓕₂.F t q).map (K₂.d q (q + 1)).hom = ⊥)
    (hZ₀ : 𝓕₀.F (u + r) (n + 1) ⊓ (𝓕₀.F u n).map (K₀.d n (n + 1)).hom = ⊥)
    (x : 𝓕₁.page r s p) (y : 𝓕₂.page r t q) :
    𝓕₀.pageToHomologyGr hZ₀ (pageProduct μ hμ hμF r s t u hu p q n h x y) =
      homologyGrProduct μ hμ hμF s t u hu p q n h (𝓕₁.pageToHomologyGr hZ₁ x)
        (𝓕₂.pageToHomologyGr hZ₂ y) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, pageProduct_mk, pageToHomologyGr_mk,
    pageToHomologyGr_mk, pageToHomologyGr_mk, homologyGrProduct_toHomologyGr]
  -- Both sides are the class of the product of the underlying elements.
  congr 1
  exact Subtype.ext (by simp)

end Product

end SubmoduleFiltration

end CochainComplex
