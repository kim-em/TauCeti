/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Algebra.Hom.Sub
public import TauCeti.Algebra.MonoidAlgebra.RelationModule.TiedRows
import scripts.DocRoles

set_option doc.verso true

/-!
# The tie ideal and the tied normalizer

Ribet's method to first order works in the group algebra $`R_J[G]` of a monoid $`G` over the
polynomial ring $`R_J = O[X_j : j \in J]`. A family of representations $`u_x` of $`G`, indexed by
any type, is extended to $`R_J`-algebra maps $`u_x : R_J[G] \to A`, and auxiliary elements
$`\tau_k, \varphi_k \in G` are _tied_ to a variable $`X_{\kappa(k)}`: the relation
$`\tau_k - 1 = X_{\kappa(k)} \varepsilon_{\kappa(k)}(\varphi_k) (\varphi_k - 1)` is imposed, for a
polynomial $`\varepsilon_j \in O[X]`. With $`I` the augmentation ideal of $`R_J[G]`, $`p \in O` and
$`\rho_0 \in R_J[G]`, the *tie ideal* ({forward}`TauCeti.tieIdeal`) is the left ideal of $`R_J[G]`
spanned by

* the elements killed by every $`u_x`,
* $`p I`,
* the ties $`\tau_k - 1 - X_{\kappa(k)} \varepsilon_{\kappa(k)}(\varphi_k) (\varphi_k - 1)`, and
* $`I \rho_0`.

The tied rows of Ribet's method are the rows tied modulo the tie ideal
({name}`TauCeti.MonoidAlgebra.tiedRows`): the rows $`r` with
$`\sum_i r_i (\operatorname{gen}_i - 1)` in the tie ideal, so that a square matrix $`B` of tied rows
has every entry of $`B y` in the tie ideal, for $`y` the column of the $`\operatorname{gen}_i - 1`.
The relation rows are tied modulo every left ideal, and the cocycle and generator rows modulo any
left ideal modulo which the $`z g` are coordinates of the $`g - 1`. Moreover $`p` times any row is
tied for the tie ideal, and so are the rows given by the ties when the $`z g` are coordinates modulo
the tie ideal ({forward}`TauCeti.smul_mem_tiedRows_tieIdeal`,
{forward}`TauCeti.sub_X_smul_mem_tiedRows_tieIdeal`).

For $`\gamma, a \in G` and $`c_1 \in O`, the *tied normalizer* is $`\rho_0 = n + (1 - n)(a - 1)`,
$`n = c_1 (\gamma - 1)` ({forward}`TauCeti.tiedNormalizer`), in $`R[G]` for any $`O`-algebra $`R`.
When $`z \gamma` and $`z a` are coordinates of $`\gamma - 1` and $`a - 1` modulo a left ideal, its
row $`c_1 z \gamma + (1 - n) z a` ({forward}`TauCeti.tiedNormalizerRow`) gives coordinates of
$`\rho_0` modulo that ideal. When they are coordinates modulo the tie ideal for this $`\rho_0`,
every multiple of that row by an element of the augmentation ideal, such as $`g - 1`, is tied for
that tie ideal. The tied normalizer acts as $`1` on a representation in which $`n` acts as $`1`, for
instance where $`\gamma` acts by a scalar $`y` with $`c_1 (y - 1) = 1`, and as $`\chi(a) - 1` on a
character $`\chi` trivial on $`\gamma`; in particular it lies in the augmentation ideal.

## Main definitions

* {forward}`TauCeti.tieIdeal`: the tie ideal for
  $`u, p, \kappa, \tau, \varphi, \varepsilon, \rho_0`.
* {forward}`TauCeti.tiedNormalizer`: for $`\gamma, a, c_1`, the element $`n + (1 - n)(a - 1)`,
  $`n = c_1 (\gamma - 1)`.
* {forward}`TauCeti.tiedNormalizerRow`: for $`z, \gamma, a, c_1`, its row
  $`c_1 z \gamma + (1 - n) z a`.

## Main results

* {forward}`TauCeti.tieIdeal_le_iff`: the universal property of the tie ideal, with its four
  introduction rules {forward}`TauCeti.iInf_ker_le_tieIdeal`, {forward}`TauCeti.smul_mem_tieIdeal`,
  {forward}`TauCeti.tie_mem_tieIdeal` and {forward}`TauCeti.mul_mem_tieIdeal`, and
  {forward}`TauCeti.mem_tieIdeal_of_forall_eq_zero`.
* {forward}`TauCeti.linearCombination_mem_tieIdeal`: the scalar relations among the $`u_x(g) - 1`
  give elements of the tie ideal.
* {forward}`TauCeti.mem_tieIdeal_iff`: an element lies in the tie ideal for $`\rho_0` exactly when
  it differs by some $`r \rho_0`, $`r \in I`, from an element of the tie ideal for $`0`.
* {forward}`TauCeti.smul_mem_tiedRows_tieIdeal`,
  {forward}`TauCeti.sub_X_smul_mem_tiedRows_tieIdeal`: $`p` times any row and the tie rows are tied
  for the tie ideal.
* {forward}`TauCeti.sum_tiedNormalizerRow_mul_sub_mem`: the row of the tied normalizer gives
  coordinates of the tied normalizer.
* {forward}`TauCeti.smul_tiedNormalizerRow_mem_tiedRows`,
  {forward}`TauCeti.smul_tiedNormalizerRow_mem_tiedRows_tieIdeal`: the multiples of the normalizer
  row by the $`c` with $`c \rho_0` in the ideal, such as the elements of $`I` for the tie ideal, are
  tied.
* {forward}`AlgHom.map_tiedNormalizer_of_map_smul_eq_one`,
  {forward}`AlgHom.map_tiedNormalizer_of_eq_algebraMap`,
  {forward}`AlgHom.map_tiedNormalizer_of_eq_one`, {forward}`TauCeti.augmentation_tiedNormalizer`:
  the values of the tied normalizer.
* {forward}`AlgHom.map_sub_one_mul_tiedNormalizerRow`: where $`n` acts as $`1`, the entries of
  $`(\gamma - 1)` times the normalizer row have the images of the entries of $`z \gamma`. That row
  is tied by {forward}`TauCeti.smul_tiedNormalizerRow_mem_tiedRows_tieIdeal`, under its coordinate
  hypotheses.
* {forward}`AlgHom.map_sub_one_mul_tiedNormalizerRow_of_map_single_eq_one`: where $`\gamma` acts
  trivially, the entries of $`(g - 1)` times the normalizer row have the images
  $`(f(g) - 1)(c_1 f(z(\gamma, i)) + f(z(a, i)))`.

## Provenance

The tie ideal, the tied normalizer and its row, and the tied relations, are adapted from grh-lean
(https://github.com/lsernau/grh-lean, file src/New/Congruences/FirstOrder/RibetMatrices.lean, Apache
2.0, Copyright 2026 Anthropic, PBC): the source's tie ideal, its tied normaliser, its normaliser row
and the lemmas the source's lemma on the coordinate rows of the ties, its lemma that the multiples
of the normaliser row by the $`g - 1` are tied and its lemma that, where $`\gamma` acts as a scalar,
the row of $`z \gamma` has the image of a tied row at $`X_j = 0`; the value of $`(g - 1)` times
the row of the tied normalizer on a character trivial at $`\gamma` is the computation in the proof
of the source's lemma that tied rows give character cocycles. Here the representations enter only
through their extensions to the group algebra, and coordinates are taken modulo an arbitrary left
ideal.

## References

* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque 324 (2009), for Ribet's method.
-/

public section

open MonoidAlgebra

namespace TauCeti

/-! ### The tie ideal -/

section TieIdeal

variable {O G J K Y A : Type*} [CommRing O] [Monoid G] [Semiring A] [Algebra (MvPolynomial J O) A]

/-- The *tie ideal* of Ribet's method to first order, in the group algebra $`R_J[G]` of {lean}`G`
over $`R_J = O[X_j : j \in J]`. For $`R_J`-algebra maps $`u x : R_J[G] \to A` (the representations),
$`p \in O`, elements $`\tau k, \varphi k \in G` tied to the variables $`X(\kappa(k))`, polynomials
$`\varepsilon j \in O[X]` and $`\rho_0 \in R_J[G]`, it is the left ideal spanned by the elements
that every $`u(x)` kills, by $`p I`, by the ties
$`\tau(k) - 1 - X(\kappa(k)) \cdot \varepsilon(\kappa(k))(\varphi(k)) (\varphi(k) - 1)` and by
$`I \rho_0`, where $`I` is the augmentation ideal. -/
noncomputable def tieIdeal (u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A) (p : O)
    (κ : K → J) (τ φ : K → G) (ε : J → Polynomial O) (ρ₀ : (MvPolynomial J O)[G]) :
    Ideal (MvPolynomial J O)[G] :=
  (⨅ x, RingHom.ker (u x : (MvPolynomial J O)[G] →+* A)) ⊔
    Submodule.map (LinearMap.mulRight _ (algebraMap O (MvPolynomial J O)[G] p))
      (RingHom.ker (augmentation (MvPolynomial J O) G)) ⊔
    Submodule.span _ (Set.range fun k ↦ single (τ k) 1 - 1 -
      (MvPolynomial.X (κ k) : MvPolynomial J O) •
        (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) *
          (single (φ k) 1 - 1))) ⊔
    Submodule.map (LinearMap.mulRight _ ρ₀) (RingHom.ker (augmentation (MvPolynomial J O) G))

variable {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {κ : K → J} {τ φ : K → G}
  {ε : J → Polynomial O} {ρ₀ : (MvPolynomial J O)[G]}

/-- The tie ideal is the smallest left ideal that contains the elements every $`u(x)` kills, the
$`p r` and $`r \rho_0` for $`r` in the augmentation ideal, and the ties. -/
theorem tieIdeal_le_iff {𝔟 : Ideal (MvPolynomial J O)[G]} :
    tieIdeal u p κ τ φ ε ρ₀ ≤ 𝔟 ↔
      (⨅ x, RingHom.ker (u x : (MvPolynomial J O)[G] →+* A)) ≤ 𝔟 ∧
      (∀ r ∈ RingHom.ker (augmentation (MvPolynomial J O) G), p • r ∈ 𝔟) ∧
      (∀ k, single (τ k) 1 - 1 - (MvPolynomial.X (κ k) : MvPolynomial J O) •
        (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) *
          (single (φ k) 1 - 1)) ∈ 𝔟) ∧
      ∀ r ∈ RingHom.ker (augmentation (MvPolynomial J O) G), r * ρ₀ ∈ 𝔟 := by
  simp only [tieIdeal, sup_le_iff, Submodule.map_le_iff_le_comap, Submodule.span_le,
    Set.range_subset_iff, SetLike.mem_coe, IsMemLE.le_iff_mem_imp_mem (S := RingHom.ker _),
    Submodule.mem_comap, LinearMap.mulRight_apply, ← Algebra.commutes, ← Algebra.smul_def,
    and_assoc]

/-- The elements that every $`u(x)` kills lie in the tie ideal. -/
theorem iInf_ker_le_tieIdeal :
    (⨅ x, RingHom.ker (u x : (MvPolynomial J O)[G] →+* A)) ≤ tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).1

/-- {lean}`p` times an element of the augmentation ideal lies in the tie ideal. -/
theorem smul_mem_tieIdeal {r : (MvPolynomial J O)[G]}
    (hr : r ∈ RingHom.ker (augmentation (MvPolynomial J O) G)) :
    p • r ∈ tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).2.1 r hr

/-- The tie $`\tau(k) - 1 - X(\kappa(k)) \cdot \varepsilon(\kappa(k))(\varphi(k)) (\varphi(k) - 1)`
lies in the tie ideal. -/
theorem tie_mem_tieIdeal (k : K) :
    single (τ k) 1 - 1 - (MvPolynomial.X (κ k) : MvPolynomial J O) •
      (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) * (single (φ k) 1 - 1)) ∈
      tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).2.2.1 k

/-- An element of the augmentation ideal times {lean}`ρ₀` lies in the tie ideal. -/
theorem mul_mem_tieIdeal {r : (MvPolynomial J O)[G]}
    (hr : r ∈ RingHom.ker (augmentation (MvPolynomial J O) G)) :
    r * ρ₀ ∈ tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).2.2.2 r hr

/-- An element that every $`u(x)` kills lies in the tie ideal. In particular, if the images
$`u(x, z(g, i))` of one fixed row $`z g` of $`R_J[G]` give, for every $`x`, coordinates of
$`u(x, g) - 1` in the $`u(x, \operatorname{gen}(i)) - 1`, then $`z g` gives coordinates of $`g - 1`
modulo the tie ideal; coordinates chosen separately in each target do not suffice. -/
theorem mem_tieIdeal_of_forall_eq_zero {a : (MvPolynomial J O)[G]} (h : ∀ x, u x a = 0) :
    a ∈ tieIdeal u p κ τ φ ε ρ₀ :=
  iInf_ker_le_tieIdeal (Submodule.mem_iInf _ |>.mpr fun x ↦ RingHom.mem_ker.mpr (h x))

/-- The tie ideal for {lean}`ρ₀` is generated by the tie ideal for $`0` and the $`r \rho_0`,
$`r \in I`. -/
theorem tieIdeal_eq_sup :
    tieIdeal u p κ τ φ ε ρ₀ = tieIdeal u p κ τ φ ε 0 ⊔
      Submodule.map (LinearMap.mulRight _ ρ₀)
        (RingHom.ker (augmentation (MvPolynomial J O) G)) := by
  simp [tieIdeal]

/-- An element lies in the tie ideal for {lean}`ρ₀` exactly when it differs from an element of the
tie ideal for $`0` by $`r \rho_0` for some $`r` in the augmentation ideal. -/
theorem mem_tieIdeal_iff {w : (MvPolynomial J O)[G]} :
    w ∈ tieIdeal u p κ τ φ ε ρ₀ ↔ ∃ r ∈ RingHom.ker (augmentation (MvPolynomial J O) G),
      w - r * ρ₀ ∈ tieIdeal u p κ τ φ ε 0 := by
  rw [tieIdeal_eq_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, _, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by simpa using hy⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨_, h, _, ⟨r, hr, rfl⟩, sub_add_cancel w _⟩

variable {ι : Type*} [Fintype ι] {gen : ι → G}

/-- {lean}`p` times any row is tied for the tie ideal. -/
theorem smul_mem_tiedRows_tieIdeal (r : ι → (MvPolynomial J O)[G]) :
    p • r ∈ MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε ρ₀) := by
  rw [MonoidAlgebra.tiedRows_def, Submodule.mem_comap, LinearMap.map_smul_of_tower]
  exact smul_mem_tieIdeal
    (MonoidAlgebra.range_linearCombination_le_ker_augmentation gen (LinearMap.mem_range_self _ r))

variable {z : G → ι → (MvPolynomial J O)[G]}

/-- The ties. If the rows {lean}`z (τ k)` and {lean}`z (φ k)` are coordinates of the $`\tau k - 1`
and $`\varphi k - 1` in the $`\operatorname{gen}(i) - 1` modulo the tie ideal, then the row
$`z(\tau(k)) - X(\kappa(k)) \cdot \varepsilon(\kappa(k))(\varphi(k))\, z(\varphi(k))` is tied for
the tie ideal. -/
theorem sub_X_smul_mem_tiedRows_tieIdeal {k : K}
    (hτ : ∑ i, z (τ k) i * (single (gen i) 1 - 1) - (single (τ k) 1 - 1) ∈
      tieIdeal u p κ τ φ ε ρ₀)
    (hφ : ∑ i, z (φ k) i * (single (gen i) 1 - 1) - (single (φ k) 1 - 1) ∈
      tieIdeal u p κ τ φ ε ρ₀) :
    z (τ k) - (MvPolynomial.X (κ k) : MvPolynomial J O) •
      Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) • z (φ k) ∈
      MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε ρ₀) := by
  classical
  set c := Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k))
  have h := MonoidAlgebra.linearCombination_mem_tiedRows (gen := gen) (z := z)
    (Finsupp.single (τ k) 1 - Finsupp.single (φ k) ((MvPolynomial.X (κ k) : MvPolynomial J O) • c))
    (s := {τ k} ∪ {φ k})
    (Finsupp.support_sub.trans <|
      Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
    (by simpa only [Finset.forall_mem_union, Finset.mem_singleton, forall_eq] using ⟨hτ, hφ⟩)
    (by simpa [smul_mul_assoc] using tie_mem_tieIdeal k)
  simpa [smul_assoc] using h

end TieIdeal

section ScalarRelation

variable {O G J K Y A : Type*} [CommRing O] [Monoid G] [Ring A] [Algebra (MvPolynomial J O) A]
  [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {κ : K → J} {τ φ : K → G}
  {ε : J → Polynomial O} {ρ₀ : (MvPolynomial J O)[G]}

/-- A scalar relation $`\sum_g \theta_g (u(x, g) - 1) = 0`, holding for every $`x`, puts
$`\sum_g \theta_g (g - 1)` in the tie ideal. -/
theorem linearCombination_mem_tieIdeal {θ : G →₀ O}
    (hθ : Finsupp.linearCombination O
      (fun g x ↦ u x (single g (1 : MvPolynomial J O)) - 1 : G → Y → A) θ = 0) :
    Finsupp.linearCombination O (fun g ↦ single g (1 : MvPolynomial J O) - 1) θ ∈
      tieIdeal u p κ τ φ ε ρ₀ :=
  mem_tieIdeal_of_forall_eq_zero fun x ↦ by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AlgHom.map_smul_of_tower]
      using congrFun hθ x

end ScalarRelation

/-! ### The tied normalizer -/

section TiedNormalizer

variable {O R G : Type*} [CommRing O] [Ring R] [Algebra O R] [Monoid G]

/-- The *tied normalizer* $`\rho_0 = n + (1 - n)(a - 1)` with $`n = c_1 (\gamma - 1)`, in the group
algebra $`R[G]` over an {lean}`O`-algebra {lean}`R`. -/
noncomputable def tiedNormalizer (γ a : G) (c₁ : O) : R[G] :=
  c₁ • (single γ 1 - 1) + (1 - c₁ • (single γ 1 - 1)) * (single a 1 - 1)

/-- The defining formula of the tied normalizer. -/
theorem tiedNormalizer_def (γ a : G) (c₁ : O) :
    (tiedNormalizer γ a c₁ : R[G]) =
      c₁ • (single γ 1 - 1) + (1 - c₁ • (single γ 1 - 1)) * (single a 1 - 1) :=
  (rfl)

/-- The row $`c_1 z \gamma + (1 - n) z a`, $`n = c_1 (\gamma - 1)`, of the tied normalizer: when the
rows {lean}`z γ` and {lean}`z a` are coordinates of $`\gamma - 1` and $`a - 1` modulo a left ideal,
it gives coordinates of the tied normalizer modulo the same left ideal
({forward}`TauCeti.sum_tiedNormalizerRow_mul_sub_mem`). -/
noncomputable def tiedNormalizerRow {ι : Type*} (z : G → ι → R[G]) (γ a : G) (c₁ : O) : ι → R[G] :=
  c₁ • z γ + (1 - c₁ • (single γ (1 : R) - 1)) • z a

/-- The entries of the row of the tied normalizer. -/
@[simp]
theorem tiedNormalizerRow_apply {ι : Type*} (z : G → ι → R[G]) (γ a : G) (c₁ : O) (i : ι) :
    tiedNormalizerRow z γ a c₁ i = c₁ • z γ i + (1 - c₁ • (single γ (1 : R) - 1)) * z a i := by
  simp [tiedNormalizerRow]

/-- The tied normalizer lies in the augmentation ideal. -/
@[simp]
theorem augmentation_tiedNormalizer (γ a : G) (c₁ : O) :
    augmentation R G (tiedNormalizer γ a c₁) = 0 := by
  simp [tiedNormalizer_def, Algebra.smul_def]

variable {ι : Type*} [Fintype ι] {gen : ι → G} {𝔞 : Ideal R[G]} {z : G → ι → R[G]} {γ a : G}

/-- If the rows {lean}`z γ` and {lean}`z a` are coordinates of $`\gamma - 1` and $`a - 1` in the
$`\operatorname{gen}(i) - 1` modulo {lean}`𝔞`, then the row of the tied normalizer gives coordinates
of the tied normalizer modulo {lean}`𝔞`. -/
theorem sum_tiedNormalizerRow_mul_sub_mem (c₁ : O)
    (hγ : ∑ i, z γ i * (single (gen i) 1 - 1) - (single γ 1 - 1) ∈ 𝔞)
    (ha : ∑ i, z a i * (single (gen i) 1 - 1) - (single a 1 - 1) ∈ 𝔞) :
    ∑ i, tiedNormalizerRow z γ a c₁ i * (single (gen i) 1 - 1) - tiedNormalizer γ a c₁ ∈ 𝔞 := by
  classical
  set θ := Finsupp.single γ (c₁ • 1) + Finsupp.single a (1 - c₁ • (single γ (1 : R) - 1))
  have hz : Finsupp.linearCombination R[G] z θ = tiedNormalizerRow z γ a c₁ := by
    simp only [θ, map_add, Finsupp.linearCombination_single, smul_one_smul, tiedNormalizerRow]
  have hρ₀ : Finsupp.linearCombination R[G] (fun g ↦ single g (1 : R) - 1) θ =
      tiedNormalizer γ a c₁ := by
    simp only [θ, map_add, Finsupp.linearCombination_single, smul_one_mul, smul_eq_mul,
      tiedNormalizer_def]
  rw [← hz, ← hρ₀]
  exact MonoidAlgebra.sum_linearCombination_mul_sub_mem θ (s := {γ} ∪ {a})
    (Finsupp.support_add.trans <|
      Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
    (by simpa only [Finset.forall_mem_union, Finset.mem_singleton, forall_eq] using ⟨hγ, ha⟩)

/-- If the rows {lean}`z γ` and {lean}`z a` are coordinates of $`\gamma - 1` and $`a - 1` in the
$`\operatorname{gen}(i) - 1` modulo {lean}`𝔞`, and {lean}`c` times the tied normalizer lies in
{lean}`𝔞`, then {lean}`c` times the row of the tied normalizer is tied modulo {lean}`𝔞`. -/
theorem smul_tiedNormalizerRow_mem_tiedRows {c₁ : O}
    (hγ : ∑ i, z γ i * (single (gen i) 1 - 1) - (single γ 1 - 1) ∈ 𝔞)
    (ha : ∑ i, z a i * (single (gen i) 1 - 1) - (single a 1 - 1) ∈ 𝔞) {c : R[G]}
    (hc : c * tiedNormalizer γ a c₁ ∈ 𝔞) :
    c • tiedNormalizerRow z γ a c₁ ∈ MonoidAlgebra.tiedRows gen 𝔞 := by
  rw [MonoidAlgebra.tiedRows_def, Submodule.mem_comap, map_smul, smul_eq_mul,
    Fintype.linearCombination_apply]
  have h := add_mem (Ideal.mul_mem_left 𝔞 c (sum_tiedNormalizerRow_mul_sub_mem c₁ hγ ha)) hc
  simpa only [← mul_add, sub_add_cancel, smul_eq_mul] using h

/-- If the rows {lean}`z γ` and {lean}`z a` are coordinates of $`\gamma - 1` and $`a - 1` in the
$`\operatorname{gen}(i) - 1` modulo the tie ideal for the tied normalizer $`\rho_0` of
$`(\gamma, a, c_1)`, then every multiple of the row of $`\rho_0` by an element of the augmentation
ideal is tied for that tie ideal. -/
theorem smul_tiedNormalizerRow_mem_tiedRows_tieIdeal {J Y A K : Type*} [Semiring A]
    [Algebra (MvPolynomial J O) A] {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O}
    {κ : K → J} {τ φ : K → G} {ε : J → Polynomial O} {z : G → ι → (MvPolynomial J O)[G]}
    {c₁ : O}
    (hγ : ∑ i, z γ i * (single (gen i) 1 - 1) - (single γ 1 - 1) ∈
      tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))
    (ha : ∑ i, z a i * (single (gen i) 1 - 1) - (single a 1 - 1) ∈
      tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁)) {r : (MvPolynomial J O)[G]}
    (hr : r ∈ RingHom.ker (augmentation (MvPolynomial J O) G)) :
    r • tiedNormalizerRow z γ a c₁ ∈
      MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁)) :=
  smul_tiedNormalizerRow_mem_tiedRows hγ ha (mul_mem_tieIdeal hr)

end TiedNormalizer

end TauCeti

/-! ### Values of the tied normalizer -/

namespace AlgHom

open TauCeti

variable {O R G B : Type*} [CommRing O] [Ring R] [Algebra O R] [Monoid G] [Semiring B]
  [Algebra O B] (f : R[G] →ₐ[O] B) {γ : G} {c₁ : O}

/-- Where {lean}`γ` acts by a scalar {lean}`y` with $`c_1 (y - 1) = 1`, $`n = c_1 (\gamma - 1)` acts
as $`1`. -/
theorem map_smul_single_sub_one_of_eq_algebraMap {y : O} (hγ : f (single γ 1) = algebraMap O B y)
    (hc₁ : c₁ * (y - 1) = 1) : f (c₁ • (single γ 1 - 1)) = 1 := by
  rw [map_smul, f.map_sub_of_eq_algebraMap hγ (c := 1) (by simp), Algebra.smul_def, ← map_mul, hc₁,
    map_one]

/-- Where $`n = c_1 (\gamma - 1)` acts as $`1`, $`1 - n` acts as $`0`. -/
private theorem map_one_sub_smul_single_sub_one (hn : f (c₁ • (single γ 1 - 1)) = 1) :
    f (1 - c₁ • (single γ 1 - 1)) = 0 := by
  rw [f.map_sub_of_eq_algebraMap (y := 1) (c := 1) (by simp) (by simp [hn]), sub_self, map_zero]

/-- Where $`n = c_1 (\gamma - 1)` acts as $`1`, the tied normalizer acts as $`1`. -/
theorem map_tiedNormalizer_of_map_smul_eq_one (hn : f (c₁ • (single γ 1 - 1)) = 1) (a : G) :
    f (tiedNormalizer γ a c₁) = 1 := by
  simp [tiedNormalizer_def, hn, f.map_one_sub_smul_single_sub_one hn]

/-- If {lean}`γ` acts by a scalar {lean}`y` with $`c_1 (y - 1) = 1`, the tied normalizer acts as
$`1`. -/
theorem map_tiedNormalizer_of_eq_algebraMap {y : O} (hγ : f (single γ 1) = algebraMap O B y)
    (hc₁ : c₁ * (y - 1) = 1) (a : G) : f (tiedNormalizer γ a c₁) = 1 :=
  f.map_tiedNormalizer_of_map_smul_eq_one (f.map_smul_single_sub_one_of_eq_algebraMap hγ hc₁) a

/-- If {lean}`γ` acts trivially, the tied normalizer acts as $`a - 1`. -/
theorem map_tiedNormalizer_of_eq_one {C : Type*} [Ring C] [Algebra O C] (f : R[G] →ₐ[O] C)
    (hγ : f (single γ 1) = 1) (a : G) (c₁ : O) :
    f (tiedNormalizer γ a c₁) = f (single a 1) - 1 := by
  simp [tiedNormalizer_def, hγ]

/-- Where $`n = c_1 (\gamma - 1)` acts as $`1`, the entries of $`(\gamma - 1)` times the row of the
tied normalizer have the images of the entries of {lean}`z γ`. This is an identity of images; that
row is tied by {name}`TauCeti.smul_tiedNormalizerRow_mem_tiedRows_tieIdeal`, under its coordinate
hypotheses. -/
theorem map_sub_one_mul_tiedNormalizerRow {ι : Type*} {z : G → ι → R[G]}
    (hn : f (c₁ • (single γ 1 - 1)) = 1) (a : G) (i : ι) :
    f ((single γ 1 - 1) * tiedNormalizerRow z γ a c₁ i) = f (z γ i) := by
  have h : (single γ 1 - 1) * tiedNormalizerRow z γ a c₁ i =
      c₁ • (single γ 1 - 1) * z γ i + (single γ 1 - 1) * (1 - c₁ • (single γ 1 - 1)) * z a i := by
    rw [tiedNormalizerRow_apply, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [h, map_add, map_mul, hn, f.map_one_sub_smul_single_sub_one hn, one_mul, mul_zero,
    zero_mul, add_zero]

/-- Where {lean}`γ` acts trivially, the entries of $`g - 1` times the row of the tied normalizer
have the images $`(f(g) - 1)(c_1 f(z(\gamma, i)) + f(z(a, i)))`. For a character {lean}`f` trivial
on {lean}`γ`, these are the relations that make the functions of tied rows character cocycles
({name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Character")}`TauCeti.isCharacterCocycle_of_mem_functionModule`).
-/
theorem map_sub_one_mul_tiedNormalizerRow_of_map_single_eq_one {C : Type*} [Ring C]
    [Algebra O C] (f : R[G] →ₐ[O] C) {ι : Type*} {z : G → ι → R[G]} (hγ : f (single γ 1) = 1)
    (g a : G) (c₁ : O) (i : ι) :
    f ((single g 1 - 1) * tiedNormalizerRow z γ a c₁ i) =
      (f (single g 1) - 1) * (c₁ • f (z γ i) + f (z a i)) := by
  simp [hγ]

end AlgHom
