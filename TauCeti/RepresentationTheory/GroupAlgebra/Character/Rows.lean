/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Character
public import TauCeti.RingTheory.FittingIdeal.TriangleCost
import TauCeti.Algebra.Module.FunctionModule
import TauCeti.Algebra.Polynomial.AlgHom
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Submodule.CommonUnitRow
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Span
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Tied rows for the characters

This file proves the character step of Ribet's method to first order. Let $`O` be a discrete
valuation ring with valuation $`v`, $`J` a finite linear order, $`R_J = O[X_j : j \in J]`, $`G` a
monoid and $`u x : R_J[G] \to A` ($`x \in Y`) a family of representations. The generators are
elements $`\delta v` ($`v \in W`) and two finite families $`g_0 i` ($`i \in \iota_0`) and $`g k`
($`k \in \iota`) of $`G`; the rows $`z h` give coordinates of every $`h - 1` in the
$`\operatorname{gen} - 1` modulo the tie ideal
$`\mathfrak{a} = \operatorname{tieIdeal}(u, p, \operatorname{fst}, \tau, \varphi, \varepsilon, \rho_0)`
({name}`TauCeti.tieIdeal`, with {name}`Prod.fst`) of the tied normalizer $`\rho_0` of
$`(\gamma, a, c_1)` ({name}`TauCeti.tiedNormalizer`); the _tied rows_ are the rows tied modulo
$`\mathfrak{a}` ({name}`TauCeti.MonoidAlgebra.tiedRows`).

Let $`\eta e : R_J[G] \to R_J` ($`e \in E`, a finite linear order) be the characters that send $`h`
to the constant $`\chi e h`, trivial at $`\gamma` and at the $`\delta v`. Let $`o v(X) (X - 1)` kill
every $`u x (\delta v)`, let $`p \ne 0` with $`\varepsilon j(\chi e (\varphi k)) \equiv 1 \bmod p`,
let $`q e \in R_J[G]` act as $`C` on $`\eta e` and as $`0` on the other characters, and let
$`ty : J \to E` be monotone. Suppose that, for every $`e`, every module of character cocycles for
$`\chi e` (relative to the $`u x`, vanishing at the $`\delta v`, at $`\gamma` and $`a`) has triangle
cost $`(\{j \mid ty j = e\}, C, b e)` for $`\tau (j, \mathrm{true})`, $`\tau (j, \mathrm{false})`,
$`\varphi (j, \mathrm{true})`, $`\varphi (j, \mathrm{false})` ({name}`Submodule.HasTriangleCost`),
and is detected by the $`g k` ({name}`Submodule.IsDetectedBy`). The main theorem
{forward}`TauCeti.exists_tiedRows_det_map_eq` gives matrices $`B e i` and weights $`w e i` over
$`R_J` and, for each choice $`i = (i e)_e`, a square matrix of tied rows whose determinant on
$`\eta e` is $`c_0 \det (B e (i e))`, $`c_0 = (\prod_v o v(1)) C^{\#\iota}`, such that

$`\sum_i w e i \det (B e i) = \Gamma e \prod_{ty j = e} X_j + \zeta e`,

with $`v(\Gamma e (0)) \le b e + (\#\{j \mid ty j = e\} + \#\iota) v(C)` and $`\zeta e` in the colon
ideal $`(\mathfrak{n} : \prod_{ty j < e} X_j)` of the ideal $`\mathfrak{n}` spanned by the monomials
that do not divide $`\prod_j X_j`; that is, no monomial of $`\zeta e \prod_{ty j < e} X_j` divides
$`\prod_j X_j`.

For each character, the rows tied modulo $`\mathfrak{a}`, read on $`\eta e` and with the coordinates
of the $`g_0 i` eliminated, form a module of relations whose module of functions consists of
character cocycles ({name}`TauCeti.isCharacterCocycle_of_mem_functionModule_tiedRows`); enlarged by
the colon ideal, it has a triangle cost, and
{name}`Submodule.exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost` puts a multiple of
$`\prod_{ty j = e} X_j` in its Fitting ideal. Detection by the $`g k` and duality with values in
$`O / (p)` give tied rows that are, on every character, the unit vectors on the coordinates of the
$`g_0 i`; they eliminate those coordinates, the elements $`q e` glue the characters into one matrix,
and the rows $`o v(\delta v) e_v` complete it to a square matrix of tied rows.

## Main results

* {forward}`TauCeti.exists_tiedRows_det_map_eq`: the tied rows for the characters.

## Provenance

The statement and the structure of the proof follow grh-lean (https://github.com/lsernau/grh-lean,
at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC): the source's lemma that character rows exist, the source's lemma giving an element
of the Fitting ideal for a character, the source's lemma putting unit rows in the tied rows, the
source's lemma on the determinant of the tame rows under a polynomial character and the source's
lemma giving a weighted sum of determinants from an element of the Fitting ideal of the rows
evaluated at a character in [src/New/Congruences/FirstOrder/RibetMatrices.lean][RibetMatrices], and
the source's common unit row lemma, the source's lemma writing a determinant of rows as a power
times a determinant, the source's unit row lemma, the source's lemma giving a row that vanishes and
[New.Selmer.X\_mem\_colon\_nonDivisorIdeal][FittingBlock-517] in
[src/New/Congruences/FirstOrder/FittingBlock.lean][FittingBlock]. The general steps are credited in
their API files: the source's lemma bounding the Fitting ideal enlarged by a multiple of the top
module ({name}`Submodule.minorsIdeal_sup_smul_top_le`), the source's common unit row lemma
({name}`Submodule.exists_mem_forall_map_eq_ite`), the source's lemma writing a determinant of rows
as a power times a determinant ({name}`Matrix.det_eq_prod_mul_det_submatrix_inr_inr`), the source's
lemma that a variable lies in the colon of the non-divisor ideal
({name}`MvPolynomial.X_mem_colon_restrictSupportIdeal`) and the duality step of the source's unit
row lemma and the source's lemma giving a row that vanishes
({name}`Submodule.mem_of_forall_mem_functionModule_apply_eq_zero`). Here the representations enter
only through their extensions to $`R_J[G]`, the coordinates are taken modulo the tie ideal, and the
characters are any algebra maps sending each $`h` to a constant.

## References

* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque 324 (2009), for Ribet's method.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RibetMatrices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetMatrices.lean
[FittingBlock]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean
[FittingBlock-517]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean#L517
-/

public section

open MonoidAlgebra Finset

namespace TauCeti

section CharacterRows

variable {O G J W ι₀ ι Y A : Type*} [CommRing O] [Monoid G] [Ring A]
  [Algebra (MvPolynomial J O) A] [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  [Fintype W] [Fintype ι₀] [Fintype ι]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {τ φ : J × Bool → G}
  {ε : J → Polynomial O} {δ : W → G} {g₀ : ι₀ → G} {g : ι → G}
  {z : G → W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]} {γ a : G} {c₁ : O}
  {η : (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O} {χ : G → O}

/-- *Functions of tied rows read on a character are character cocycles.* Read the rows tied modulo
the tie ideal on a character {lean}`η` sending each $`h` to the constant $`\chi h`, with
{lean}`χ γ = 1`, and then through a linear map {lean}`L` that kills the coordinates of the
$`\delta v`. If {lean}`K` contains these images, every function of {lean}`K` along {lean}`z` is a
character cocycle for {lean}`χ`, relative to the representations $`u x`, vanishing at the
$`\delta v`, at {lean}`γ` and {lean}`a`. -/
private theorem isCharacterCocycle_of_mem_functionModule_map [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι] {κ : Type*}
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] κ → MvPolynomial J O)
    (hL : ∀ v, L (Pi.single (Sum.inl v) 1) = 0)
    {K : Submodule (MvPolynomial J O) (κ → MvPolynomial J O)}
    (hK : ∀ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
      (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)), L (η ∘ r) ∈ K)
    {c : G → O ⧸ Ideal.span {p}}
    (hc : c ∈ K.functionModule ((L ∘ₗ η.toLinearMap.compLeft _).restrictScalars O) z p) :
    IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 : G → Y → A) χ
      (Set.range δ) γ a c := by
  -- Restricting the scalars of `η`, `L` and `K` to `O` changes neither the maps nor the
  -- members, so `hK` and `hc` apply as they stand.
  refine isCharacterCocycle_of_mem_functionModule_tiedRows hz (fun θ hθ ↦ ?_)
    (fun h ↦ mul_mem_tieIdeal (by simp)) (η.restrictScalars O) hη hγ (L.restrictScalars O)
    (K := K.restrictScalars O) ?_ (fun r hr ↦ hK r hr)
    (Submodule.functionModule_le_functionModule (N := K.restrictScalars O) (N' := K)
      (fun _ hv ↦ hv) hc)
  · exact linearCombination_mem_tieIdeal hθ
  · rintro _ ⟨v, rfl⟩
    exact ⟨Sum.inl v, rfl, by simp [hL]⟩

omit [Fintype W] [Fintype ι₀] [Fintype ι] in
/-- Reading a row on {lean}`η` and then through {lean}`L`. -/
private theorem comp_compLeft_apply {κ : Type*}
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] κ → MvPolynomial J O)
    (r : W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]) :
    (L ∘ₗ η.toLinearMap.compLeft _) r = L (η ∘ r) :=
  -- `LinearMap.compLeft` composes pointwise.
  rfl

omit [Module O A] [IsScalarTower O (MvPolynomial J O) A] in
/-- If {lean}`K` contains the tied rows read on {lean}`η` and through {lean}`L`, it contains the row
of $`z(\operatorname{gen}(j))` minus {lean}`L` of the unit row {lean}`j`. -/
private theorem sub_single_mem_of_forall_tiedRows [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι] {κ : Type*}
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] κ → MvPolynomial J O)
    {K : Submodule (MvPolynomial J O) (κ → MvPolynomial J O)}
    (hK : ∀ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
      (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)), L (η ∘ r) ∈ K)
    (j : W ⊕ ι₀ ⊕ ι) :
    L (η ∘ z (Sum.elim δ (Sum.elim g₀ g) j)) - L (Pi.single j 1) ∈ K := by
  have h := hK _ (MonoidAlgebra.sub_single_mem_tiedRows_iff.mpr
    (hz (Sum.elim δ (Sum.elim g₀ g) j)))
  have hsingle : η ∘ Pi.single j (1 : (MvPolynomial J O)[G]) = Pi.single j 1 := funext fun k ↦
    (Pi.apply_single (fun _ ↦ η) (fun _ ↦ map_zero η) j 1 k).trans (by rw [map_one])
  rwa [← comp_compLeft_apply, map_sub, comp_compLeft_apply, comp_compLeft_apply, hsingle] at h

/-- *Unit rows on one character.* If every module of character cocycles for {lean}`χ` is detected by
the $`g k`, then for each {lean}`i` some tied row is, on {lean}`η`, the unit vector {lean}`i` on the
coordinates of the {lean}`g₀`: the image of {lean}`z (g₀ i)` is forced into the tied rows by duality
with values in $`O / (p)`. -/
private theorem exists_mem_tiedRows_map_eq_ite [IsDomain O] [IsPrincipalIdealRing O]
    [DecidableEq ι₀] (hp : p ≠ 0)
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (h_detect : ∀ Z : Submodule O (G → O ⧸ Ideal.span {p}),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) χ (Set.range δ) γ a c) → Z.IsDetectedBy (Set.range g))
    (i : ι₀) :
    ∃ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
        (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)),
      ∀ j, η (r (Sum.inr (Sum.inl j))) = if j = i then 1 else 0 := by
  classical
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  -- Read the tied rows on `η`, on the coordinates of the `g₀` only.
  let L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] ι₀ → MvPolynomial J O :=
    LinearMap.funLeft _ _ (Sum.inr ∘ Sum.inl)
  let K : Submodule (MvPolynomial J O) (ι₀ → MvPolynomial J O) :=
    (N.restrictScalars (MvPolynomial J O)).map (L ∘ₗ η.toLinearMap.compLeft _)
  set Φ := (L ∘ₗ η.toLinearMap.compLeft (W ⊕ ι₀ ⊕ ι)).restrictScalars O
  -- `restrictScalars` does not change the function.
  have hΦ (r) : Φ r = L (η ∘ r) := comp_compLeft_apply L r
  have hK (r) (hr : r ∈ N) : L (η ∘ r) ∈ K := by
    rw [← comp_compLeft_apply]
    exact Submodule.mem_map_of_mem hr
  have hpN (v) : Φ (p • v) ∈ K := by
    rw [hΦ]
    exact hK _ (smul_mem_tiedRows_tieIdeal v)
  have hg (k : ι) : Φ (z (g k)) ∈ K := by
    have hL : L (Pi.single (Sum.inr (Sum.inr k)) 1) = 0 := by
      ext j
      simp [L]
    rw [hΦ]
    simpa [hL] using sub_single_mem_of_forall_tiedRows hz L hK (Sum.inr (Sum.inr k))
  -- Every function vanishes on the `g k`, so it is zero, and `Φ (z (g₀ i)) ∈ K` by duality.
  have hdet : (K.functionModule Φ z p).IsDetectedBy (Set.range g) :=
    h_detect _ fun c hc ↦ isCharacterCocycle_of_mem_functionModule_map hz hη hγ L
      (fun v ↦ by ext j; simp [L]) hK hc
  have hzero (c) (hc : c ∈ K.functionModule Φ z p) : c = 0 := by
    refine Submodule.isDetectedBy_iff.1 hdet c hc ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨Ψ, hΨ, hΨc⟩ := Submodule.mem_functionModule.1 hc
    rw [← hΨc]
    exact hΨ _ (hg k)
  have hg₀ : Φ (z (g₀ i)) ∈ K := Submodule.mem_of_forall_mem_functionModule_apply_eq_zero hp hpN
    fun c hc ↦ by rw [hzero c hc, Pi.zero_apply]
  have hunit : Pi.single i 1 ∈ K := by
    have hL : L (Pi.single (Sum.inr (Sum.inl i)) 1) = Pi.single i 1 := by
      ext j
      by_cases hj : j = i <;> simp [L, hj]
    rw [hΦ] at hg₀
    simpa [hL] using K.sub_mem hg₀
      (sub_single_mem_of_forall_tiedRows hz L hK (Sum.inr (Sum.inl i)))
  obtain ⟨r, hr, hrL⟩ := Submodule.mem_map.1 hunit
  refine ⟨r, hr, fun j ↦ ?_⟩
  rw [comp_compLeft_apply] at hrL
  simpa [L, Pi.single_apply] using congrFun hrL j

/-- *The triangle step for one character.* Read the tied rows on {lean}`η` and through a linear map
{lean}`L` that kills the coordinates of the $`\delta v` and sends the unit row of $`g k` to the unit
vector $`k`, and let {lean}`𝔮` contain the variables $`X i` of the types
$`\operatorname{ty}(i) < e`. If every module of character cocycles for {lean}`χ` has triangle cost
{lean}`({j | ty j = e}, C, b)`, then some $`\Gamma` with
$`v(\Gamma(0)) \le b + (\#\{j \mid ty j = e\} + \#\iota) v(C)` has $`\Gamma \prod_{ty j = e} X_j` in
the Fitting ideal of the image enlarged by $`\mathfrak{q} \cdot \top`. -/
private theorem exists_mul_prod_X_mem_minorsIdeal_sup [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype J] [LinearOrder J] {E : Type*} [LinearOrder E] [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι] (hp : p ≠ 0)
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (hε : ∀ k, p ∣ (ε k.1).eval (χ (φ k)) - 1) (ty : J →o E) (e : E) {C : O} {b : ℕ∞}
    (h_cost : ∀ Z : Submodule O (G → O ⧸ Ideal.span {p}),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) χ (Set.range δ) γ a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = e} C b)
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] ι → MvPolynomial J O)
    (hL : ∀ v, L (Pi.single (Sum.inl v) 1) = 0)
    (hLg : ∀ k, L (Pi.single (Sum.inr (Sum.inr k)) 1) = Pi.single k 1)
    {𝔮 : Ideal (MvPolynomial J O)} (h𝔮 : ∀ i, ty i < e → MvPolynomial.X i ∈ 𝔮) :
    ∃ Γ : MvPolynomial J O,
      IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff Γ) ≤
        b + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C ∧
      Γ * ∏ j with ty j = e, MvPolynomial.X j ∈
        (((MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
          (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))).restrictScalars
            (MvPolynomial J O)).map (L ∘ₗ η.toLinearMap.compLeft _) ⊔
          𝔮 • ⊤).minorsIdeal (Fintype.card ι) := by
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  set K := (N.restrictScalars (MvPolynomial J O)).map (L ∘ₗ η.toLinearMap.compLeft _) ⊔
    𝔮 • (⊤ : Submodule (MvPolynomial J O) (ι → MvPolynomial J O))
  set Φ := (L ∘ₗ η.toLinearMap.compLeft (W ⊕ ι₀ ⊕ ι)).restrictScalars O
  -- `restrictScalars` does not change the function.
  have hΦ (r) : Φ r = L (η ∘ r) := comp_compLeft_apply L r
  have hK (r) (hr : r ∈ N) : L (η ∘ r) ∈ K := by
    rw [← comp_compLeft_apply]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hr)
  have hpN (v) : Φ (p • v) ∈ K := by
    rw [hΦ]
    exact hK _ (smul_mem_tiedRows_tieIdeal v)
  have hgen (k : ι) : Φ (z (g k)) - Pi.single k 1 ∈ K := by
    simpa [hΦ, hLg] using sub_single_mem_of_forall_tiedRows hz L hK (Sum.inr (Sum.inr k))
  -- The ties hold on `η` up to `p` times a tied row, as `ε j(χ (φ k)) = 1 + p c'`.
  have htie (k : J × Bool) :
      Φ (z (τ k)) - (MvPolynomial.X k.1 : MvPolynomial J O) • Φ (z (φ k)) ∈ K := by
    obtain ⟨c', hc'⟩ := hε k
    have h := hK _ (add_mem (sub_X_smul_mem_tiedRows_tieIdeal (k := k) (hz (τ k)) (hz (φ k)))
      (smul_mem_tiedRows_tieIdeal (u := u) (κ := Prod.fst) (τ := τ) (φ := φ) (ε := ε)
        (ρ₀ := tiedNormalizer γ a c₁) (gen := Sum.elim δ (Sum.elim g₀ g)) (p := p)
        ((MvPolynomial.X k.1 * MvPolynomial.C c' : MvPolynomial J O) • z (φ k))))
    have hC : MvPolynomial.C ((ε k.1).eval (χ (φ k))) =
        1 + MvPolynomial.C p * (MvPolynomial.C c' : MvPolynomial J O) := by
      rw [← map_mul, ← hc', map_sub, map_one, add_sub_cancel]
    have hrow : η ∘ (z (τ k) - (MvPolynomial.X k.1 : MvPolynomial J O) •
          Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε k.1) • z (φ k) +
        p • ((MvPolynomial.X k.1 * MvPolynomial.C c' : MvPolynomial J O) • z (φ k))) =
        η ∘ z (τ k) - (MvPolynomial.X k.1 : MvPolynomial J O) • (η ∘ z (φ k)) := by
      funext l
      simp [η.map_aeval_eq_algebraMap_eval (x := single (φ k) 1) (c := χ (φ k)) (by simp [hη]), hC,
        MvPolynomial.smul_eq_C_mul, AlgHom.map_smul_of_tower]
      ring
    rwa [hrow, map_sub, map_smul, ← hΦ, ← hΦ] at h
  have hI (j : J) (hj : j ∈ ({j | ty j = e} : Finset J)) (i : J) (hij : i < j)
      (hi : i ∉ ({j | ty j = e} : Finset J)) (v : ι → MvPolynomial J O) :
      (MvPolynomial.X i : MvPolynomial J O) • v ∈ K := by
    have hlt : ty i < e := lt_of_le_of_ne ((ty.mono hij.le).trans_eq (by simpa using hj))
      (by simpa using hi)
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul (h𝔮 i hlt) Submodule.mem_top)
  exact Submodule.exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost K (gen := g) hp
    (h_cost _ fun c hc ↦ isCharacterCocycle_of_mem_functionModule_map hz hη hγ L hL hK hc) hpN
    hgen (fun j ↦ htie (j, true)) (fun j ↦ htie (j, false)) hI

/-- *The Fitting block of one character.* Read the tied rows on {lean}`η`, with the coordinates of
the {lean}`g₀` eliminated by rows $`\nu i` that {lean}`η` reads as the unit vectors there. If every
module of character cocycles for {lean}`χ` has triangle cost {lean}`({j | ty j = e}, C, b)`, then
some combination $`\sum_m w m \det (B m)` of determinants of matrices whose rows lift to tied rows
vanishing on the coordinates of the {lean}`g₀` under {lean}`η` is
$`\Gamma \prod_{ty j = e} X_j + \zeta`, with $`\zeta \prod_{ty j < e} X_j` free of monomials
dividing $`\prod_j X_j` and $`v(\Gamma(0)) \le b + (\#\{j \mid ty j = e\} + \#\iota) v(C)`. -/
private theorem exists_sum_mul_det_eq_mul_prod_X_add [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype J] [LinearOrder J] {E : Type*} [LinearOrder E] [DecidableEq ι₀] [DecidableEq ι]
    (hp : p ≠ 0)
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (hε : ∀ k, p ∣ (ε k.1).eval (χ (φ k)) - 1) (ty : J →o E) (e : E) {C : O} {b : ℕ∞}
    (h_cost : ∀ Z : Submodule O (G → O ⧸ Ideal.span {p}),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) χ (Set.range δ) γ a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = e} C b)
    {ν : ι₀ → W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]}
    (hν : ∀ i, ν i ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
      (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)))
    (hν_eq : ∀ i j, η (ν i (Sum.inr (Sum.inl j))) = if j = i then 1 else 0) :
    ∃ (n : ℕ) (w : Fin n → MvPolynomial J O) (B : Fin n → Matrix ι ι (MvPolynomial J O))
      (Γ ζ : MvPolynomial J O),
      (∀ m k, ∃ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
          (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)),
        (∀ j, η (r (Sum.inr (Sum.inl j))) = 0) ∧ ∀ l, η (r (Sum.inr (Sum.inr l))) = B m k l) ∧
      ∑ m, w m * (B m).det = Γ * ∏ j with ty j = e, MvPolynomial.X j + ζ ∧
      (∀ d ≤ ∑ j, Finsupp.single j 1,
        (ζ * ∏ j with ty j < e, MvPolynomial.X j).coeff d = 0) ∧
      IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff Γ) ≤
        b + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C := by
  classical
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  -- Read the tied rows on `η` and eliminate the coordinates of the `g₀` by the `ν i`.
  let L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] ι → MvPolynomial J O :=
    LinearMap.pi fun l ↦ LinearMap.proj (Sum.inr (Sum.inr l)) -
      ∑ i, η (ν i (Sum.inr (Sum.inr l))) • LinearMap.proj (Sum.inr (Sum.inl i))
  have hL (v : W ⊕ ι₀ ⊕ ι → MvPolynomial J O) (l : ι) :
      L v l = v (Sum.inr (Sum.inr l)) -
        ∑ i, η (ν i (Sum.inr (Sum.inr l))) * v (Sum.inr (Sum.inl i)) := by
    simp [L]
  obtain ⟨Γ, hΓ, hmem⟩ := exists_mul_prod_X_mem_minorsIdeal_sup hp hz hη hγ hε ty e h_cost L
    (fun v ↦ by ext l; simp [hL]) (fun k ↦ by ext l; by_cases hl : l = k <;> simp [hL, hl])
    fun i hi ↦ MvPolynomial.X_mem_colon_restrictSupportIdeal (s := {j | ty j < e})
      (d := ∑ j, Finsupp.single j 1) (by simpa using hi) (by simp)
  -- Split off the colon ideal, and expand the rest as a combination of determinants.
  obtain ⟨d, hd, ζ', hζ', hdζ⟩ :=
    Submodule.mem_sup.1 (Submodule.minorsIdeal_sup_smul_top_le _ _ _ hmem)
  rw [Submodule.minorsIdeal_card_eq_span_det] at hd
  obtain ⟨n, w, D, hD⟩ := Submodule.mem_span_set'.1 hd
  choose B hB hBdet using fun m ↦ (D m).prop
  refine ⟨n, w, B, Γ, -ζ', fun m k ↦ ?_, ?_, fun d' hd' ↦ ?_, hΓ⟩
  · -- Clear the coordinates of the `g₀` from a tied row reading as row `k` of `B m`.
    obtain ⟨r, hr, hrB⟩ := Submodule.mem_map.1 (hB m k)
    rw [comp_compLeft_apply] at hrB
    refine ⟨r - ∑ i, r (Sum.inr (Sum.inl i)) • ν i,
      sub_mem hr (sum_mem fun i _ ↦ N.smul_mem _ (hν i)), fun j ↦ ?_, fun l ↦ ?_⟩
    · simp [hν_eq]
    · rw [← hrB]
      simp [hL, mul_comm]
  · rw [eq_add_neg_iff_add_eq, ← hdζ, ← hD]
    simp only [hBdet, smul_eq_mul]
  · have h := Submodule.mem_colon_singleton.1 (neg_mem hζ')
    rw [smul_eq_mul] at h
    exact MvPolynomial.notMem_support_iff.1 fun hs ↦ h hs hd'

/-- *Tied rows for the characters* (Ribet's method to first order). Let {lean}`O` be a discrete
valuation ring, $`R_J = O[X_j : j \in J]` for a finite linear order {lean}`J`, and
$`u x : R_J[G] \to A` ($`x \in Y`) representations of the monoid {lean}`G`. Let the rows $`z h` give
coordinates of the $`h - 1` in the $`\operatorname{gen} - 1`, for the generators
$`\operatorname{gen} = (\delta v, g_0 i, g k)`, modulo the tie ideal of the tied normalizer of
$`(\gamma, a, c_1)`. Let $`\eta e` ($`e \in E`, a finite linear order) be characters sending each
$`h` to the constant $`\chi e h`, trivial at {lean}`γ` and at the $`\delta v`; let $`o v(X) (X - 1)`
kill every $`u x (\delta v)`; let $`p \ne 0`, with
$`\varepsilon j(\chi e (\varphi k)) \equiv 1 \bmod p`; let $`q e` act as {lean}`C` on $`\eta e` and
as $`0` on the other characters, and $`ty : J \to E` be monotone. Suppose that, for every $`e`,
every module of character cocycles for $`\chi e` (relative to the $`u x`, vanishing at the
$`\delta v`, at {lean}`γ` and {lean}`a`) has triangle cost $`(\{j \mid ty j = e\}, C, b e)` for
$`\tau (j, \mathrm{true})`, $`\tau (j, \mathrm{false})`, $`\varphi (j, \mathrm{true})`,
$`\varphi (j, \mathrm{false})`, and is detected by the $`g k`.

Then there are matrices $`B e m` and weights $`w e m` over $`R_J` and, for each choice
$`i = (i e)_e`, a square matrix $`M i` of tied rows with
$`\det (\eta e (M i)) = (\prod_v o v(1)) C^{\#\iota} \det (B e (i e))` for every $`e`, such that
$`\sum_m w e m \det (B e m) = \Gamma e \prod_{ty j = e} X_j + \zeta e`, where no monomial of
$`\zeta e \prod_{ty j < e} X_j` divides $`\prod_j X_j` (so $`\zeta e` lies in the colon ideal
$`(\mathfrak{n} : \prod_{ty j < e} X_j)` of the ideal $`\mathfrak{n}` spanned by the monomials that
do not divide $`\prod_j X_j`) and
$`v(\Gamma e (0)) \le b e + (\#\{j \mid ty j = e\} + \#\iota) v(C)`. -/
theorem exists_tiedRows_det_map_eq [IsDomain O] [IsDiscreteValuationRing O] [Fintype J]
    [LinearOrder J] {E : Type*} [Finite E] [LinearOrder E] [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι]
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    {η : E → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O} {χ : E → G → O}
    (hη : ∀ e h, η e (single h 1) = MvPolynomial.C (χ e h)) (hγ : ∀ e, χ e γ = 1)
    (hδ : ∀ e v, χ e (δ v) = 1) {o : W → Polynomial O}
    (ho : ∀ v x, u x (Polynomial.aeval (single (δ v) (1 : MvPolynomial J O)) (o v) *
      (single (δ v) 1 - 1)) = 0)
    (hp : p ≠ 0) (hε : ∀ e k, p ∣ (ε k.1).eval (χ e (φ k)) - 1) {C : O}
    {q : E → (MvPolynomial J O)[G]}
    (hq : ∀ e e', η e' (q e) = if e' = e then MvPolynomial.C C else 0) (ty : J →o E)
    {b : E → ℕ∞}
    (h_cost : ∀ e (Z : Submodule O (G → O ⧸ Ideal.span {p})),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) (χ e) (Set.range δ) γ a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = e} C (b e))
    (h_detect : ∀ e (Z : Submodule O (G → O ⧸ Ideal.span {p})),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) (χ e) (Set.range δ) γ a c) → Z.IsDetectedBy (Set.range g)) :
    ∃ (n : E → ℕ) (w : ∀ e, Fin (n e) → MvPolynomial J O)
      (B : ∀ e, Fin (n e) → Matrix ι ι (MvPolynomial J O))
      (M : (∀ e, Fin (n e)) → Matrix (W ⊕ ι₀ ⊕ ι) (W ⊕ ι₀ ⊕ ι) (MvPolynomial J O)[G])
      (Γ ζ : E → MvPolynomial J O),
      (∀ i k, M i k ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
        (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))) ∧
      (∀ i e, ((M i).map (η e)).det =
        MvPolynomial.C ((∏ v, (o v).eval 1) * C ^ Fintype.card ι) * (B e (i e)).det) ∧
      (∀ e, ∑ m, w e m * (B e m).det = Γ e * ∏ j with ty j = e, MvPolynomial.X j + ζ e) ∧
      (∀ e, ∀ d ≤ ∑ j, Finsupp.single j 1,
        (ζ e * ∏ j with ty j < e, MvPolynomial.X j).coeff d = 0) ∧
      ∀ e, IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff (Γ e)) ≤
        b e + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C := by
  have := Fintype.ofFinite E
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  -- Rows that are the unit vectors on the coordinates of the `g₀` on every character at once.
  choose ν hν hν_eq using N.exists_mem_forall_map_eq_ite (fun e ↦ (η e).toRingHom)
    (Sum.inr ∘ Sum.inl) fun e i ↦
    exists_mem_tiedRows_map_eq_ite hp hz (hη e) (hγ e) (h_detect e) i
  choose n w B Γ ζ hrows hsum hζ hΓ using fun e ↦
    exists_sum_mul_det_eq_mul_prod_X_add hp hz (hη e) (hγ e) (hε e) ty e (h_cost e) hν
      fun i j ↦ hν_eq i e j
  choose r hr hr₀ hr₁ using hrows
  -- The rows `o v(δ v) e_v`, the `ν i`, and the rows `∑_e q e r e (i e) k`.
  let M (i : ∀ e, Fin (n e)) : Matrix (W ⊕ ι₀ ⊕ ι) (W ⊕ ι₀ ⊕ ι) (MvPolynomial J O)[G] :=
    Matrix.of (Sum.elim (fun v ↦ Pi.single (Sum.inl v)
      (Polynomial.aeval (single (δ v) (1 : MvPolynomial J O)) (o v)))
      (Sum.elim ν fun k ↦ ∑ e, q e • r e (i e) k))
  refine ⟨n, w, B, M, Γ, ζ, fun i k ↦ ?_, fun i e ↦ ?_, hsum, hζ, hΓ⟩
  · rcases k with v | i₀ | k
    · exact MonoidAlgebra.single_mem_tiedRows_iff.mpr (mem_tieIdeal_of_forall_eq_zero (ho v))
    · exact hν i₀
    · exact sum_mem fun e _ ↦ N.smul_mem _ (hr e (i e) k)
  · have hsum_map (k : ι) (j : W ⊕ ι₀ ⊕ ι) :
        η e (M i (Sum.inr (Sum.inr k)) j) = MvPolynomial.C C * η e (r e (i e) k j) := by
      simp [M, Finset.sum_apply, hq]
    have hB : ((M i).map (η e)).submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) =
        (MvPolynomial.C C : MvPolynomial J O) • B e (i e) := by
      ext k l
      simp [hsum_map, hr₁]
    rw [Matrix.det_eq_prod_mul_det_submatrix_inr_inr _ (fun v ↦ MvPolynomial.C ((o v).eval 1))
      (fun v ↦ ?_) (fun i₀ j ↦ by simpa [M, Matrix.one_apply, eq_comm] using hν_eq i₀ e j)
      (fun k j ↦ by simp [hsum_map, hr₀]), hB, Matrix.det_smul, map_mul, map_pow, map_prod,
      mul_assoc]
    ext j
    by_cases hj : j = Sum.inl v
    · subst hj
      simp [M, (η e).map_aeval_eq_algebraMap_eval (x := single (δ v) 1) (c := χ e (δ v))
        (by simp [hη]), hδ]
    · simp [M, hj]

end CharacterRows

end TauCeti
