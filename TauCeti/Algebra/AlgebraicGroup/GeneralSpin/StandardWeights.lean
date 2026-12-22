/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.StandardWeights
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.StandardWeights
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard representations of the dual groups of the general spin groups

The dual group of $`\operatorname{GSpin}_{2n+1}` is $`\operatorname{GSp}_{2n}`
({name}`TauCeti.flip_gspinOddRootDatum`) and that of $`\operatorname{GSpin}_{2n}` is
$`\operatorname{GSO}_{2n}` ({name}`TauCeti.flip_gspinEvenRootDatum`). Both act on a
$`2n`-dimensional space preserving a form up to the multiplier $`\varepsilon_0`, and their standard
representations have, in the coordinates
$`X = \mathbb{Z}\varepsilon_1 \oplus \cdots \oplus \mathbb{Z}\varepsilon_n \oplus \mathbb{Z}\varepsilon_0`
of their diagonal tori, the weights

$`\varepsilon_i` and $`\varepsilon_0 - \varepsilon_i`  ($`1 \le i \le n`),

each once ({forward}`TauCeti.gspStandardWeights`, {forward}`TauCeti.gsoStandardWeights`). Both are
the set {forward}`TauCeti.similitudeStandardWeights` of the characters $`(e_a, 0)` and $`(-e_a, 1)`
of $`(\iota \to \mathbb{Z}) \times \mathbb{Z}`, on which the degree, the determinant and the
description by norms are proved once for every finite $`\iota`; for $`\operatorname{GSp}_{2n}` it is
transported to finitely supported functions. These are cocharacters of the diagonal torus of
$`\operatorname{GSpin}`, and $`\varepsilon_0` is its central cocharacter $`e_0\lor`. Writing the
characters of the dual torus as pairs $`(y, m)`, the weights are those with $`y` of norm one and
$`\langle\Upsilon, (y, m)\rangle = 1`, where
$`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` is the Clifford norm of
$`\operatorname{GSpin}` ({name}`TauCeti.gspinOddUpsilon`, {name}`TauCeti.gspinEvenUpsilon`). The
Weyl group permutes them: on the first factor it acts as the Weyl group of $`\operatorname{Sp}_{2n}`
or $`\operatorname{SO}_{2n}`, which preserves the norm, and $`\Upsilon` pairs to zero with every
coroot of $`\operatorname{GSpin}`.

There are $`2n` weights and they sum to $`n \varepsilon_0`: the determinant of the standard
representation of the dual group is the $`n`-th power of the multiplier. Read at the Satake
parameter of an unramified representation $`\pi` of $`\operatorname{GSpin}`, at which
$`\varepsilon_0 = e_0\lor` takes the value of the central character of $`\pi` along $`e_0\lor`, this
is the rule that the standard transfer of $`\pi` has determinant $`\chi_{\pi}^n`; Satake parameters
themselves are not constructed here. For $`n = 1`, where
$`\operatorname{GSpin}_2 = \mathbb{G}_m \times \mathbb{G}_m`, the two weights $`\varepsilon_1` and
$`\varepsilon_0 - \varepsilon_1` give the unordered pair $`(\sigma, \sigma^{-1} \chi_{\pi})`
attached to a character of $`\operatorname{GSpin}_2`.

## Main definitions

* {forward}`TauCeti.similitudeStandardWeights`: the characters $`(e_a, 0)` and $`(-e_a, 1)` of
  $`(\iota \to \mathbb{Z}) \times \mathbb{Z}`.
* {forward}`TauCeti.gspStandardWeights`: the weights $`\varepsilon_i`,
  $`\varepsilon_0 - \varepsilon_i` of the standard representation of $`\operatorname{GSp}_{2n}`.
* {forward}`TauCeti.gsoStandardWeights`: the weights $`\varepsilon_i`,
  $`\varepsilon_0 - \varepsilon_i` of the standard representation of $`\operatorname{GSO}_{2n}`.

## Main results

* {forward}`TauCeti.mem_gspStandardWeights` and {forward}`TauCeti.mem_gsoStandardWeights`: the
  weights are $`(\varepsilon_a, 0)` and $`(-\varepsilon_a, 1)`.
* {forward}`TauCeti.mem_gspStandardWeights_iff_dotProduct_self_and_gspinOddUpsilon` and
  {forward}`TauCeti.mem_gsoStandardWeights_iff_dotProduct_self_and_gspinEvenUpsilon`: the weights
  are the characters whose first coordinate has norm one and which pair to $`1` with $`\Upsilon`.
* {forward}`TauCeti.weylGroup_smul_mem_gspStandardWeights_iff` and
  {forward}`TauCeti.weylGroup_smul_mem_gsoStandardWeights_iff`: the Weyl groups permute the weights.
* {forward}`TauCeti.card_gspStandardWeights` and {forward}`TauCeti.card_gsoStandardWeights`: the
  degree is $`2n`.
* {forward}`TauCeti.sum_gspStandardWeights` and {forward}`TauCeti.sum_gsoStandardWeights`: *the
  determinant is $`n \varepsilon_0`.*

## References

* M. Asgari, _Local L-functions for split spinor groups_, Canad. J. Math. 54 (2002), §2.
* M. Asgari, F. Shahidi, _Generic transfer for general spin groups_, Duke Math. J. 132 (2006),
  §§2–3.
* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math.,
  §1 and §3.2.
-/

public section

open Finset Matrix

namespace TauCeti

universe u

/-! ### The weights $`\varepsilon_a` and $`\varepsilon_0 - \varepsilon_a` -/

section Similitude

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The $`2 |\iota|` characters $`(e_a, 0)` and $`(-e_a, 1)` of
$`(\iota \to \mathbb{Z}) \times \mathbb{Z}`. In the coordinates
$`\varepsilon_1, \ldots, \varepsilon_n, \varepsilon_0` of the diagonal torus of the similitude
groups $`\operatorname{GSp}_{2n}` and $`\operatorname{GSO}_{2n}`, with {lean}`ι` of size $`n`, these
are the weights $`\varepsilon_a` and $`\varepsilon_0 - \varepsilon_a` of the standard
representation. -/
def similitudeStandardWeights : Finset ((ι → ℤ) × ℤ) :=
  univ.image (Pi.single · 1) ×ˢ {0} ∪ univ.image (-Pi.single · 1) ×ˢ {1}

variable {ι}

/-- The weights $`\varepsilon_a` and $`\varepsilon_0 - \varepsilon_a` are the characters $`(e_a, 0)`
and $`(-e_a, 1)`. -/
theorem mem_similitudeStandardWeights {x : (ι → ℤ) × ℤ} :
    x ∈ similitudeStandardWeights ι ↔
      ∃ a, x = (Pi.single a 1, 0) ∨ x = (-Pi.single a 1, 1) := by
  obtain ⟨y, m⟩ := x
  simp only [similitudeStandardWeights, mem_union, mem_product, mem_image, mem_univ, true_and,
    mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨a, rfl⟩, rfl⟩ | ⟨⟨a, rfl⟩, rfl⟩)
    exacts [⟨a, .inl ⟨rfl, rfl⟩⟩, ⟨a, .inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.inl ⟨⟨a, rfl⟩, rfl⟩, .inr ⟨⟨a, rfl⟩, rfl⟩]

/-- The weights $`\varepsilon_a` and $`\varepsilon_0 - \varepsilon_a` are the characters $`(y, m)`
with $`y` of norm one and $`y_1 + \cdots + y_n + 2m = 1`. -/
theorem mem_similitudeStandardWeights_iff_dotProduct_self_and_sum {x : (ι → ℤ) × ℤ} :
    x ∈ similitudeStandardWeights ι ↔ x.1 ⬝ᵥ x.1 = 1 ∧ ∑ a, x.1 a + 2 * x.2 = 1 := by
  obtain ⟨y, m⟩ := x
  simp only [mem_similitudeStandardWeights, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · rintro ⟨hy, hm⟩
    obtain ⟨a, rfl | rfl⟩ := mem_signedCoordinateVectors.mp
      (mem_signedCoordinateVectors_iff_dotProduct_self_eq_one.mpr hy)
    · simp only [Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact ⟨a, .inl ⟨rfl, by omega⟩⟩
    · simp only [Pi.neg_apply, sum_neg_distrib, Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact ⟨a, .inr ⟨rfl, by omega⟩⟩

/-- The characters $`(e_a, 0)` and $`(-e_b, 1)`, the two halves of
{name}`TauCeti.similitudeStandardWeights`, are distinct: their second coordinates differ. -/
private theorem disjoint_image_prod_zero_image_prod_one :
    Disjoint (univ.image (Pi.single · 1) ×ˢ {0} : Finset ((ι → ℤ) × ℤ))
      (univ.image (-Pi.single · 1) ×ˢ {1}) :=
  disjoint_product.2 (.inr (by simp))

/-- There are $`2 |\iota|` weights $`\varepsilon_a` and $`\varepsilon_0 - \varepsilon_a`. -/
@[simp]
theorem card_similitudeStandardWeights :
    #(similitudeStandardWeights ι) = 2 * Fintype.card ι := by
  rw [similitudeStandardWeights, card_union_of_disjoint disjoint_image_prod_zero_image_prod_one]
  simp [card_image_of_injective _ (Pi.single_left_injective one_ne_zero),
    card_image_of_injective _ (neg_single_left_injective (one_ne_zero (α := ℤ))), two_mul]

/-- The weights $`\varepsilon_a` and $`\varepsilon_0 - \varepsilon_a` sum to
$`|\iota| \varepsilon_0`: the $`\varepsilon_a` cancel. -/
@[simp]
theorem sum_similitudeStandardWeights :
    ∑ x ∈ similitudeStandardWeights ι, x = Fintype.card ι • (0, 1) := by
  rw [similitudeStandardWeights, sum_union disjoint_image_prod_zero_image_prod_one, sum_product,
    sum_product, sum_image (Pi.single_left_injective one_ne_zero).injOn,
    sum_image (neg_single_left_injective one_ne_zero).injOn]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end Similitude

variable (n : ℕ)

/-! ### The standard representation of $`\operatorname{GSp}_{2n}` -/

/-- The weights $`\varepsilon_i` and $`\varepsilon_0 - \varepsilon_i` of the standard representation
of $`\operatorname{GSp}_{2n}`, the dual group of $`\operatorname{GSpin}_{2n+1}`, in the character
lattice {lean}`(ULift (Fin n) →₀ ℤ) × ℤ` of its diagonal torus, the second factor being
$`\mathbb{Z}\varepsilon_0`: the weights {name}`TauCeti.similitudeStandardWeights`, transported from
functions to finitely supported functions. -/
noncomputable def gspStandardWeights : Finset ((ULift.{u} (Fin n) →₀ ℤ) × ℤ) :=
  (similitudeStandardWeights (ULift.{u} (Fin n))).map
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).symm.prodCongr
      (LinearEquiv.refl ℤ ℤ)).toEquiv.toEmbedding

variable {n}

/-- A character is in {name}`TauCeti.gspStandardWeights` exactly when its coordinate function is in
{name}`TauCeti.similitudeStandardWeights`. -/
theorem mem_gspStandardWeights_iff_mem_similitudeStandardWeights
    {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔ (⇑x.1, x.2) ∈ similitudeStandardWeights (ULift.{u} (Fin n)) :=
  mem_map_equiv

/-- The standard weights of $`\operatorname{GSp}_{2n}` are the characters $`(\varepsilon_a, 0)` and
$`(-\varepsilon_a, 1)`. -/
theorem mem_gspStandardWeights {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔
      ∃ a, x = (Finsupp.single a 1, 0) ∨ x = (-Finsupp.single a 1, 1) := by
  obtain ⟨y, m⟩ := x
  simp only [mem_gspStandardWeights_iff_mem_similitudeStandardWeights,
    mem_similitudeStandardWeights, Prod.mk.injEq, ← DFunLike.coe_fn_eq, FunLike.coe_neg,
    Finsupp.coe_single]

/-- *The standard weights of $`\operatorname{GSp}_{2n}`* are the characters $`(y, m)` with $`y` of
norm one that pair to $`1` with the Clifford norm
$`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` of
$`\operatorname{GSpin}_{2n+1}`. -/
theorem mem_gspStandardWeights_iff_dotProduct_self_and_gspinOddUpsilon
    {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔
      ⇑x.1 ⬝ᵥ ⇑x.1 = 1 ∧ (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n) x = 1 := by
  rw [mem_gspStandardWeights_iff_mem_similitudeStandardWeights,
    mem_similitudeStandardWeights_iff_dotProduct_self_and_sum,
    gspinOddRootDatum_toLinearMap_gspinOddUpsilon]

/-- The character $`\varepsilon_a` is a standard weight of $`\operatorname{GSp}_{2n}`. -/
@[simp]
theorem single_mem_gspStandardWeights (a : ULift.{u} (Fin n)) :
    (Finsupp.single a 1, 0) ∈ gspStandardWeights.{u} n :=
  mem_gspStandardWeights.2 ⟨a, .inl rfl⟩

/-- The character $`\varepsilon_0 - \varepsilon_a` is a standard weight of
$`\operatorname{GSp}_{2n}`. -/
@[simp]
theorem neg_single_mem_gspStandardWeights (a : ULift.{u} (Fin n)) :
    (-Finsupp.single a 1, 1) ∈ gspStandardWeights.{u} n :=
  mem_gspStandardWeights.2 ⟨a, .inr rfl⟩

/-- *The degree of the standard representation of $`\operatorname{GSp}_{2n}` is $`2n`.* -/
@[simp]
theorem card_gspStandardWeights : #(gspStandardWeights.{u} n) = 2 * n := by
  rw [gspStandardWeights, card_map, card_similitudeStandardWeights, Fintype.card_ulift,
    Fintype.card_fin]

/-- *The standard representation of $`\operatorname{GSp}_{2n}` has determinant $`\varepsilon_0^n`*:
its weights sum to $`n \varepsilon_0`, the {lean}`n`-th power of the multiplier. -/
@[simp]
theorem sum_gspStandardWeights : ∑ x ∈ gspStandardWeights.{u} n, x = n • (0, 1) := by
  rw [gspStandardWeights, sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, ← map_sum,
    sum_similitudeStandardWeights]
  simp

/-- *The Weyl group of $`\operatorname{GSp}_{2n}` permutes the weights of its standard
representation.* -/
@[simp]
theorem weylGroup_smul_mem_gspStandardWeights_iff (w : (gspRootDatum.{u} n).weylGroup)
    {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    w • x ∈ gspStandardWeights.{u} n ↔ x ∈ gspStandardWeights.{u} n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (gspStandardWeights.{u} n : Set ((ULift.{u} (Fin n) →₀ ℤ) × ℤ))) (fun i x hx ↦ ?_) w
  simp only [mem_coe, mem_gspStandardWeights_iff_dotProduct_self_and_gspinOddUpsilon] at hx ⊢
  rw [gspRootDatum_reflection_fst, Symplectic.dotProduct_self_diagonalRootDatum_reflection,
    ← flip_gspinOddRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coreflection]
  exact hx

/-! ### The standard representation of $`\operatorname{GSO}_{2n}` -/

variable (n) in
/-- The weights $`\varepsilon_i` and $`\varepsilon_0 - \varepsilon_i` of the standard representation
of $`\operatorname{GSO}_{2n}`, the dual group of $`\operatorname{GSpin}_{2n}`, in the character
lattice {lean}`(Fin n → ℤ) × ℤ` of its diagonal torus, the second factor being
$`\mathbb{Z}\varepsilon_0`: the weights {name}`TauCeti.similitudeStandardWeights` for
{forward_lean}`ι = Fin n`. -/
def gsoStandardWeights : Finset ((Fin n → ℤ) × ℤ) :=
  similitudeStandardWeights (Fin n)

variable (n) in
/-- The standard weights of $`\operatorname{GSO}_{2n}` are the weights
{name}`TauCeti.similitudeStandardWeights` for {forward_lean}`ι = Fin n`. -/
theorem gsoStandardWeights_def : gsoStandardWeights n = similitudeStandardWeights (Fin n) :=
  (rfl)

/-- The standard weights of $`\operatorname{GSO}_{2n}` are the characters $`(\varepsilon_a, 0)` and
$`(-\varepsilon_a, 1)`. -/
theorem mem_gsoStandardWeights {x : (Fin n → ℤ) × ℤ} :
    x ∈ gsoStandardWeights n ↔ ∃ a, x = (Pi.single a 1, 0) ∨ x = (-Pi.single a 1, 1) :=
  mem_similitudeStandardWeights

/-- *The standard weights of $`\operatorname{GSO}_{2n}`* are the characters $`(y, m)` with $`y` of
norm one that pair to $`1` with the Clifford norm
$`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` of
$`\operatorname{GSpin}_{2n}`. -/
theorem mem_gsoStandardWeights_iff_dotProduct_self_and_gspinEvenUpsilon {x : (Fin n → ℤ) × ℤ} :
    x ∈ gsoStandardWeights n ↔
      x.1 ⬝ᵥ x.1 = 1 ∧ (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) x = 1 := by
  rw [gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon]
  exact mem_similitudeStandardWeights_iff_dotProduct_self_and_sum

/-- The character $`\varepsilon_a` is a standard weight of $`\operatorname{GSO}_{2n}`. -/
@[simp]
theorem single_mem_gsoStandardWeights (a : Fin n) : (Pi.single a 1, 0) ∈ gsoStandardWeights n :=
  mem_gsoStandardWeights.2 ⟨a, .inl rfl⟩

/-- The character $`\varepsilon_0 - \varepsilon_a` is a standard weight of
$`\operatorname{GSO}_{2n}`. -/
@[simp]
theorem neg_single_mem_gsoStandardWeights (a : Fin n) :
    (-Pi.single a 1, 1) ∈ gsoStandardWeights n :=
  mem_gsoStandardWeights.2 ⟨a, .inr rfl⟩

/-- *The degree of the standard representation of $`\operatorname{GSO}_{2n}` is $`2n`.* -/
@[simp]
theorem card_gsoStandardWeights : #(gsoStandardWeights n) = 2 * n := by
  rw [gsoStandardWeights, card_similitudeStandardWeights, Fintype.card_fin]

/-- *The standard representation of $`\operatorname{GSO}_{2n}` has determinant $`\varepsilon_0^n`*:
its weights sum to $`n \varepsilon_0`, the {lean}`n`-th power of the multiplier. -/
@[simp]
theorem sum_gsoStandardWeights : ∑ x ∈ gsoStandardWeights n, x = n • (0, 1) := by
  rw [gsoStandardWeights, sum_similitudeStandardWeights, Fintype.card_fin]

/-- *The Weyl group of $`\operatorname{GSO}_{2n}` permutes the weights of its standard
representation.* -/
@[simp]
theorem weylGroup_smul_mem_gsoStandardWeights_iff (w : (gsoRootDatum n).weylGroup)
    {x : (Fin n → ℤ) × ℤ} :
    w • x ∈ gsoStandardWeights n ↔ x ∈ gsoStandardWeights n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (gsoStandardWeights n : Set ((Fin n → ℤ) × ℤ))) (fun i x hx ↦ ?_) w
  simp only [mem_coe, mem_gsoStandardWeights_iff_dotProduct_self_and_gspinEvenUpsilon] at hx ⊢
  rw [gsoRootDatum_reflection_fst, DynkinType.dotProduct_self_typeDClassicalRootDatum_reflection,
    ← flip_gspinEvenRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_coreflection]
  exact hx

/-! ### Checks -/

/-- For `GSpin₂ = 𝔾ₘ × 𝔾ₘ` the two weights are `ε₁` and `ε₀ - ε₁`: the pair `(σ, σ⁻¹ χ_π)` of a
character `π` of `GSpin₂`, with product the multiplier `ε₀`. -/
example : gsoStandardWeights 1 = {(Pi.single 0 1, 0), (-Pi.single 0 1, 1)} := by
  decide

/-- For `GSpin₅` the determinant of the standard transfer is the square of the multiplier. -/
example : ∑ x ∈ gspStandardWeights.{0} 2, x = (0, 2) := by
  simp

/-- For `GSpin₃`, whose dual group is `GSp₂ = GL₂`, the determinant of the standard transfer is the
multiplier itself. -/
example : ∑ x ∈ gspStandardWeights.{0} 1, x = (0, 1) := by
  simp

end TauCeti
