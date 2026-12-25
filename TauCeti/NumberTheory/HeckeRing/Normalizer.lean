/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Normalizer
public import TauCeti.NumberTheory.HeckeRing.Associativity

import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke double cosets at a normalizing element

{module}`TauCeti.GroupTheory.DoubleCoset.Normalizer` collapses a double coset $`\Gamma g \Gamma` to
the single right coset $`\Gamma g` when $`g` normalizes $`\Gamma`. This file draws the Hecke-ring
consequences, for a Hecke triple $`(\Delta, \Gamma, \Gamma)` and an $`x : \Delta` normalizing
$`\Gamma`:

* the underlying set of {name}`HeckeCoset.mk` applied to Γ, Γ and x is $`\Gamma x`, and so is the
  double coset of its chosen representative — the shape in which the slash sum of a double coset
  consumes a decomposition;
* the chosen representative again normalizes $`\Gamma`, so the decomposition quotient
  $`\Gamma / (\Gamma \cap x \Gamma x^{-1})` is a subsingleton;
* consequently the basis elements multiply with no structure constant to count,
  $`[\Gamma x \Gamma] \cdot [\Gamma y \Gamma] = [\Gamma (xy) \Gamma]`, as soon as *one* of the two
  factors normalizes $`\Gamma` — the other is an arbitrary element of $`\Delta`. Both handednesses
  are proved, and neither follows from the other:
  $`\operatorname{multiplicity}(\Gamma_1, \Gamma_2, \Gamma_3, g, h, d)` quotients by $`\Gamma_3` on
  the right only, so it is not symmetric in its two arguments.

The last statement is what lets a submonoid of the normalizer of $`\Gamma` act on the Hecke ring
through its basis elements, and, because the right factor is unconstrained, lets that action be
computed against an arbitrary basis element rather than only against another normalizing one. For
$`\Gamma_1(N) \trianglelefteq \Gamma_0(N)` it is the diamond direction of the $`\Gamma_1(N)` Hecke
ring, in {module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.DiamondCosets`.

## Main results

* {forward}`DoubleCoset.subsingleton_decompQuotient_of_mem_normalizer`: the decomposition quotient
  at a normalizing element is a subsingleton.
* {forward}`HeckeCoset.toSet_mk_eq_rightCoset_of_mem_normalizer` and
  {forward}`HeckeCoset.doubleCoset_out_mk_eq_rightCoset_of_mem_normalizer`: the double coset of a
  normalizing element is the single right coset $`\Gamma x`, at $`x` itself and at the chosen
  representative.
* {forward}`DoubleCoset.multiplicity_le_one_of_mem_normalizer_right`: the mirror of
  {name (full := DoubleCoset.multiplicity_le_one_of_subsingleton)}`multiplicity_le_one_of_subsingleton`,
  bounding via the _second_ decomposition quotient. It asks only that the second element normalize
  $`\Gamma`; the subsingleton hypothesis its counterpart takes is implied here.
* {forward}`HeckeCosetModule.single_mul_single_of_mem_normalizer` and
  {forward}`HeckeCosetModule.single_mul_single_of_mem_normalizer_right`: the basis element of a
  normalizing element times the basis element of an arbitrary one is the basis element of their
  product, with the normalizing factor on either side.
* {forward}`HeckeCosetModule.commute_single_of_mem_normalizer`: consequently a commutation question
  in the Hecke ring is discharged by the single coset identity
  $`\Gamma(xy)\Gamma = \Gamma(yx)\Gamma`.
* {forward}`HeckeCosetModule.single_pow_of_mem_normalizer`: the powers
  $`[\Gamma x \Gamma]^k = [\Gamma x^k \Gamma]` of the basis element of a normalizing
  $`x \in \Delta`, also when $`x^{-1} \notin \Delta`.
* {forward}`HeckeCosetModule.unitOfMemNormalizer`: when $`x \in \Delta` normalizes $`\Gamma` and
  $`x^{-1} \in \Delta`, the basis elements $`[\Gamma x \Gamma]` and $`[\Gamma x^{-1} \Gamma]` form a
  two-sided unit of $`\mathbb{T} \Delta \Gamma R`, whose $`k`-th power is the basis element
  $`[\Gamma x^k \Gamma]` ({forward}`HeckeCosetModule.val_unitOfMemNormalizer_pow`).

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1.
-/

public section

open DoubleCoset MulOpposite

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G] {Γ : Subgroup G} {g : G}

/-- *The decomposition quotient at a normalizing element is a subsingleton*: the stabilizer
$`\Gamma \cap g \Gamma g^{-1}` is all of {lean}`Γ`. This is
{name}`subsingleton_decompQuotient_of_mem` with membership in {lean}`Γ` weakened to membership in
its normalizer. -/
lemma subsingleton_decompQuotient_of_mem_normalizer
    (hg : g ∈ Subgroup.normalizer (Γ : Set G)) : Subsingleton (DecompQuotient Γ Γ g) :=
  subsingleton_decompQuotient (Subgroup.conjAct_pointwise_smul_eq_self hg).ge

/-- *A second factor that normalizes {lean}`Γ` forces multiplicity at most one.*

The mirror of {name}`multiplicity_le_one_of_subsingleton`, which bounds via the _first_
decomposition quotient. {name}`multiplicity` is not symmetric — it quotients by $`\Gamma_3` on the
right only — so this is a separate statement rather than that one applied backwards, and
normalisation is what replaces the subsingleton hypothesis the first-quotient version takes: here it
is implied, by {name}`subsingleton_decompQuotient_of_mem_normalizer`. -/
lemma multiplicity_le_one_of_mem_normalizer_right {Γ : Subgroup G} {g h d : G}
    (hh : h ∈ Subgroup.normalizer (Γ : Set G)) :
    multiplicity Γ Γ Γ g h d ≤ 1 := by
  have hs : Subsingleton (DecompQuotient Γ Γ h) :=
    subsingleton_decompQuotient_of_mem_normalizer hh
  rw [multiplicity_def]
  have hfib : Subsingleton {p : DecompQuotient Γ Γ g × DecompQuotient Γ Γ h |
      ((p.1.out : G) * g * ((p.2.out : G) * h) : G ⧸ Γ) = (d : G ⧸ Γ)} := by
    constructor
    rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂
    obtain rfl : j₁ = j₂ := hs.elim j₁ j₂
    obtain rfl : i₁ = i₂ := by
      refine mk_out_mul_injective Γ Γ g ?_
      have hq := hp₁.trans hp₂.symm
      rw [QuotientGroup.eq] at hq ⊢
      -- `hq` says the goal's element is `Γ`-conjugate by the whole trailing word `τ h`, with
      -- `τ = j₁.out ∈ Γ`. That word normalizes `Γ` — `τ` does because `Γ ≤ normalizer Γ`, and
      -- `h` by hypothesis — so conjugation by it may simply be undone.
      have hw : (j₁.out : G) * h ∈ Subgroup.normalizer (Γ : Set G) :=
        Subgroup.mul_mem _ (Subgroup.le_normalizer j₁.out.property) hh
      refine (Subgroup.mem_normalizer_iff''.mp hw _).mpr ?_
      have hrw : ((j₁.out : G) * h)⁻¹ * (((i₁.out : G) * g)⁻¹ * ((i₂.out : G) * g)) *
            ((j₁.out : G) * h) =
          ((i₁.out : G) * g * ((j₁.out : G) * h))⁻¹ *
            ((i₂.out : G) * g * ((j₁.out : G) * h)) := by group
      rw [hrw]
      exact hq
    rfl
  exact Finite.card_le_one_iff_subsingleton.mpr hfib

end DoubleCoset

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G} {x y : Δ}

/-- *The double coset of a normalizing element is a single right coset*,
$`\Gamma x \Gamma = \Gamma x`. -/
lemma toSet_mk_eq_rightCoset_of_mem_normalizer
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    (mk Γ Γ x).toSet = op (x : G) • (Γ : Set G) :=
  (toSet_mk x).trans (DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer hx)

/-- The same collapse read at the chosen representative of {lean}`HeckeCoset.mk Γ Γ x`, which is the
shape a decomposition of a double coset into right cosets is stated in. -/
lemma doubleCoset_out_mk_eq_rightCoset_of_mem_normalizer
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    DoubleCoset.doubleCoset (((mk Γ Γ x).out : Δ) : G) Γ Γ = op (x : G) • (Γ : Set G) :=
  (eq_iff.mp (Quotient.out_eq (mk Γ Γ x))).trans
    (DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer hx)

/-- The chosen representative of {lean}`HeckeCoset.mk Γ Γ x` lies in the right coset $`\Gamma x`. -/
lemma rep_mk_mem_rightCoset_of_mem_normalizer
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    (((mk Γ Γ x).rep : Δ) : G) ∈ op (x : G) • (Γ : Set G) :=
  toSet_mk_eq_rightCoset_of_mem_normalizer hx ▸ (mk Γ Γ x).rep_mem

/-- The chosen representative of {lean}`HeckeCoset.mk Γ Γ x` again normalizes {lean}`Γ`: it lies in
$`\Gamma x \Gamma`, all of whose elements do. -/
lemma rep_mk_mem_normalizer_of_mem_normalizer
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    (((mk Γ Γ x).rep : Δ) : G) ∈ Subgroup.normalizer (Γ : Set G) :=
  DoubleCoset.mem_normalizer_of_mem_doubleCoset hx (toSet_mk x ▸ (mk Γ Γ x).rep_mem)

/-- *Every value of {name}`HeckeCoset.mulMap` at a normalizing left factor is the double coset of
the product*, $`\Gamma \cdot xy \cdot \Gamma` — so there is no structure constant to compute.

Only the *left* factor need normalize {lean}`Γ`. The right one is an arbitrary element of {lean}`Δ`,
which is what lets this compute a product against an arbitrary basis element rather than only
against another normalizing one. -/
lemma mulMap_rep_mk_eq_of_mem_normalizer [IsHeckeTriple Δ Γ Γ]
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G))
    (p : DecompQuotient Γ Γ (((mk Γ Γ x).rep : Δ) : G) ×
      DecompQuotient Γ Γ (((mk Γ Γ y).rep : Δ) : G)) :
    mulMap Γ Γ Γ (mk Γ Γ x).rep (mk Γ Γ y).rep p = mk Γ Γ (x * y) := by
  -- Name the representatives as `a x` (with `a ∈ Γ`) and `c y d` (with `c, d ∈ Γ`), so the
  -- identity below is between short words in eight atoms. The intervening `Γ` factors are then
  -- pushed across `x`, which is legitimate exactly because `x` normalizes `Γ`, leaving `Γ xy Γ`.
  obtain ⟨a, ha, hA⟩ : ∃ a ∈ Γ, (((mk Γ Γ x).rep : Δ) : G) = a * (x : G) :=
    ⟨_, (mem_rightCoset_iff _).mp (rep_mk_mem_rightCoset_of_mem_normalizer hx),
      (inv_mul_cancel_right _ _).symm⟩
  obtain ⟨c, hc', d, hd', hB⟩ :
      ∃ c ∈ Γ, ∃ d ∈ Γ, (((mk Γ Γ y).rep : Δ) : G) = c * (y : G) * d :=
    DoubleCoset.mem_doubleCoset.mp (toSet_mk y ▸ (mk Γ Γ y).rep_mem)
  -- the intervening `Γ` factor, conjugated across `x`
  have hc : (x : G) * ((p.2.out : G) * c) * (x : G)⁻¹ ∈ Γ :=
    (Subgroup.mem_normalizer_iff.mp hx _).mp (Subgroup.mul_mem _ p.2.out.property hc')
  -- the word identity, in eight free atoms: quantifying over `u` and `v` keeps `group` away
  -- from the coset representatives, whose types are large
  have key₀ : ∀ u v : G, u * (a * (x : G)) * (v * (c * (y : G) * d)) =
      u * a * ((x : G) * (v * c) * (x : G)⁻¹) * ((x : G) * (y : G)) * d := fun u v ↦ by group
  have key := key₀ (p.1.out : G) (p.2.out : G)
  rw [← hA, ← hB] at key
  exact mulMap_eq_of_eq_mul_mul (d := x * y)
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ p.1.out.property ha) hc) hd' key

/-- *Every value of {name}`HeckeCoset.mulMap` at a normalizing right factor is the double coset of
the product* — the mirror of {name}`mulMap_rep_mk_eq_of_mem_normalizer`, with the normalisation
hypothesis on the right factor instead of the left. -/
lemma mulMap_rep_mk_eq_of_mem_normalizer_right [IsHeckeTriple Δ Γ Γ]
    (hy : (y : G) ∈ Subgroup.normalizer (Γ : Set G))
    (p : DecompQuotient Γ Γ (((mk Γ Γ x).rep : Δ) : G) ×
      DecompQuotient Γ Γ (((mk Γ Γ y).rep : Δ) : G)) :
    mulMap Γ Γ Γ (mk Γ Γ x).rep (mk Γ Γ y).rep p = mk Γ Γ (x * y) := by
  obtain ⟨a, ha, b, hb, hA⟩ :
      ∃ a ∈ Γ, ∃ b ∈ Γ, (((mk Γ Γ x).rep : Δ) : G) = a * (x : G) * b :=
    DoubleCoset.mem_doubleCoset.mp (toSet_mk x ▸ (mk Γ Γ x).rep_mem)
  obtain ⟨c, hc, hB⟩ : ∃ c ∈ Γ, (((mk Γ Γ y).rep : Δ) : G) = c * (y : G) :=
    ⟨_, (mem_rightCoset_iff _).mp (rep_mk_mem_rightCoset_of_mem_normalizer hy),
      (inv_mul_cancel_right _ _).symm⟩
  -- Here the left representative is the arbitrary `a x b` and the right one is `c y`, so the
  -- intervening `Γ` factor is conjugated across `y` rather than across `x`.
  have hd : (y : G)⁻¹ * (b * ((p.2.out : G) * c)) * (y : G) ∈ Γ :=
    (Subgroup.mem_normalizer_iff''.mp hy _).mp
      (Subgroup.mul_mem _ hb (Subgroup.mul_mem _ p.2.out.property hc))
  have key₀ : ∀ u v : G, u * (a * (x : G) * b) * (v * (c * (y : G))) =
      u * a * ((x : G) * (y : G)) * ((y : G)⁻¹ * (b * (v * c)) * (y : G)) := fun u v ↦ by group
  have key := key₀ (p.1.out : G) (p.2.out : G)
  rw [← hA, ← hB] at key
  exact mulMap_eq_of_eq_mul_mul (d := x * y)
    (Subgroup.mul_mem _ p.1.out.property ha) hd key

end HeckeCoset

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G} {x y : Δ}

/-- *A normalizing basis element multiplies any other*,
$`[\Gamma x \Gamma] \cdot [\Gamma y \Gamma] = [\Gamma (xy) \Gamma]`, over any coefficient semiring,
when {lean}`x` normalizes {lean}`Γ`. {lean}`y` is arbitrary.

There is no structure constant to compute: {lean}`x` normalizes {lean}`Γ`, so its decomposition
quotient is a subsingleton and {name (full := DoubleCoset.multiplicity)}`multiplicity` $`\le 1`
follows, and every pair of representatives multiplies into the same double coset. Both facts need
only {lean}`x`. -/
theorem single_mul_single_of_mem_normalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    single R (HeckeCoset.mk Γ Γ x) 1 * single R (HeckeCoset.mk Γ Γ y) 1 =
      single R (HeckeCoset.mk Γ Γ (x * y)) 1 := by
  classical
  rw [mul_def]
  refine mul_single_single_of_mulMap_eq R _ _ _
    (HeckeCoset.mulMap_rep_mk_eq_of_mem_normalizer hx) ?_
  exact DoubleCoset.multiplicity_le_one_of_subsingleton
    (DoubleCoset.subsingleton_decompQuotient_of_mem_normalizer
      (HeckeCoset.rep_mk_mem_normalizer_of_mem_normalizer hx))

/-- *A normalizing basis element multiplies any other from the right*,
$`[\Gamma x \Gamma] \cdot [\Gamma y \Gamma] = [\Gamma (xy) \Gamma]`, when {lean}`y` normalizes
{lean}`Γ`. {lean}`x` is arbitrary.

The mirror of {name}`single_mul_single_of_mem_normalizer`. It is a separate proof rather than that
one applied backwards: $`\operatorname{multiplicity}(\Gamma_1, \Gamma_2, \Gamma_3, g, h, d)`
quotients by $`\Gamma_3` on the right only, so the two sides are not interchangeable, and the bound
used here is {name}`multiplicity_le_one_of_mem_normalizer_right`. -/
theorem single_mul_single_of_mem_normalizer_right [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hy : (y : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    single R (HeckeCoset.mk Γ Γ x) 1 * single R (HeckeCoset.mk Γ Γ y) 1 =
      single R (HeckeCoset.mk Γ Γ (x * y)) 1 := by
  classical
  rw [mul_def]
  refine mul_single_single_of_mulMap_eq R _ _ _
    (HeckeCoset.mulMap_rep_mk_eq_of_mem_normalizer_right hy) ?_
  exact DoubleCoset.multiplicity_le_one_of_mem_normalizer_right
    (HeckeCoset.rep_mk_mem_normalizer_of_mem_normalizer hy)

/-- *A normalizing basis element commutes with another whenever the double cosets of their two
products agree*, $`\Gamma(xy)\Gamma = \Gamma(yx)\Gamma`.

This is what having both handednesses buys: the left-handed lemma computes
$`[\Gamma x \Gamma] \cdot [\Gamma y \Gamma]` and the right-handed one computes
$`[\Gamma y \Gamma] \cdot [\Gamma x \Gamma]`, both as basis elements, so a commutation question in
the Hecke ring is discharged by the single coset identity $`\Gamma(xy)\Gamma = \Gamma(yx)\Gamma`.
Neither lemma alone suffices, since each constrains a different side.

Only this direction is claimed, and only {lean}`x` need normalize {lean}`Γ`; {lean}`y` is arbitrary.
-/
theorem commute_single_of_mem_normalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G))
    (hxy : HeckeCoset.mk Γ Γ (x * y) = HeckeCoset.mk Γ Γ (y * x)) :
    Commute (single R (HeckeCoset.mk Γ Γ x) 1) (single R (HeckeCoset.mk Γ Γ y) 1) := by
  rw [Commute, SemiconjBy, single_mul_single_of_mem_normalizer R hx,
    single_mul_single_of_mem_normalizer_right R hx, hxy]

/-- *Powers of a normalizing basis element*, $`[\Gamma x \Gamma]^k = [\Gamma x^k \Gamma]`, over any
coefficient semiring, when $`x \in \Delta` normalizes {lean}`Γ`. Nothing is asked of $`x^{-1}`,
which need not lie in {lean}`Δ`. -/
theorem single_pow_of_mem_normalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) (k : ℕ) :
    single R (HeckeCoset.mk Γ Γ x) 1 ^ k = single R (HeckeCoset.mk Γ Γ (x ^ k)) 1 := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, one_def R, HeckeCoset.one_def]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))
  | succ k ih => rw [pow_succ, ih, single_mul_single_of_mem_normalizer_right R hx, pow_succ]

section Units

open scoped HeckeCosetModule

/-- *A normalizing element invertible in {lean}`Δ` gives a unit of the Hecke ring.* When
$`x \in \Delta` normalizes {lean}`Γ` and $`x^{-1} \in \Delta`, $`[\Gamma x \Gamma]` and
$`[\Gamma x^{-1} \Gamma]` are two-sided inverses in {lean}`𝕋 Δ Γ R`. -/
noncomputable def unitOfMemNormalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R] {x : G}
    (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) : (𝕋 Δ Γ R)ˣ where
  val := single R (HeckeCoset.mk Γ Γ ⟨x, hx⟩) 1
  inv := single R (HeckeCoset.mk Γ Γ ⟨x⁻¹, hxi⟩) 1
  val_inv := by
    rw [single_mul_single_of_mem_normalizer R hnorm, one_def R, HeckeCoset.one_def]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))
  inv_val := by
    rw [single_mul_single_of_mem_normalizer_right R hnorm, one_def R, HeckeCoset.one_def]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))

/-- The underlying Hecke-ring element of {name}`unitOfMemNormalizer` is the basis element
$`[\Gamma x \Gamma]`.
-/
@[simp]
theorem val_unitOfMemNormalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) :
    (unitOfMemNormalizer R hx hxi hnorm : 𝕋 Δ Γ R) = single R (HeckeCoset.mk Γ Γ ⟨x, hx⟩) 1 := (rfl)

/-- The inverse of {name}`unitOfMemNormalizer` has underlying element the basis element
$`[\Gamma x^{-1} \Gamma]`.
-/
@[simp]
theorem val_inv_unitOfMemNormalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) :
    (↑(unitOfMemNormalizer R hx hxi hnorm)⁻¹ : 𝕋 Δ Γ R) =
      single R (HeckeCoset.mk Γ Γ ⟨x⁻¹, hxi⟩) 1 := (rfl)

/-- The {lean}`k`-th power of {name}`unitOfMemNormalizer` has underlying element the basis element
$`[\Gamma x^k \Gamma]`, by {name}`single_pow_of_mem_normalizer`. -/
theorem val_unitOfMemNormalizer_pow [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) (k : ℕ) :
    (↑(unitOfMemNormalizer R hx hxi hnorm ^ k) : 𝕋 Δ Γ R) =
      single R (HeckeCoset.mk Γ Γ ⟨x ^ k, pow_mem hx k⟩) 1 := by
  rw [Units.val_pow_eq_pow_val, val_unitOfMemNormalizer]
  simpa only [SubmonoidClass.mk_pow] using single_pow_of_mem_normalizer R (x := ⟨x, hx⟩) hnorm k

end Units

end HeckeCosetModule

end
