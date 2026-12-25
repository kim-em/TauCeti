/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponent map and the weight characters of the positive parahoric monoid

Let $`O` be a discrete valuation ring with fraction field $`L`, $`\pi` a uniformizer of $`O` and
$`\varpi` its image in $`L^x`. Let $`b : I \to \beta` rank the indices of square matrices into
blocks, and let $`K` be an ideal of $`O` in its Jacobson radical (that is, in its maximal ideal), so
that $`\mathcal{Q} = P_b(\top, K)` is the parahoric of matrices over $`O` that are block upper
triangular modulo $`K`. Every element $`g` of the positive parahoric monoid
$`\operatorname{positiveParahoricMonoid}(b, K, \varpi)` lies in a double coset
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` with $`a` antitone
({name}`TauCeti.mem_positiveParahoricMonoid_iff`).

The exponents $`a \circ b : I \to \mathbb{Z}`, the power of $`\varpi` in each row of
$`\nu_a(\varpi)`, are determined by $`g`. Indeed $`g` already determines its double coset under the
larger group $`\operatorname{GL}_I(O)`, and listing the indices block by block turns the antitone
$`a \circ b` into a monotone vector, which the Cartan decomposition of $`\operatorname{GL}_I(L)`
determines ({name}`TauCeti.eq_of_monotone_of_mem_doubleCoset_diagGL_zpow`). Together with the monoid
property
$`\nu_a(\varpi) \mathcal{Q} \nu_{a'}(\varpi) \subseteq \mathcal{Q} \nu_{a + a'}(\varpi) \mathcal{Q}`,
this makes $`g \mapsto a \circ b` a monoid homomorphism, the *exponent map*
{forward}`TauCeti.positiveParahoricExponent`, with values in
$`\operatorname{Multiplicative}(I \to \mathbb{Z})`. Its fibres are exactly the double cosets
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}`; in particular its kernel is $`\mathcal{Q}`.

Pairing the exponents with weights gives characters of the monoid. For units $`u \tau` of a
commutative group $`G` and integer weight rows $`\mu \tau : I \to \mathbb{Z}`, indexed by a finite
type $`T`, {forward}`TauCeti.positiveParahoricCharacter` applied to $`u` and $`μ` sends $`g` to
$`\prod_\tau u_\tau^{\langle e(g), \mu_\tau \rangle}`. It is trivial on $`\mathcal{Q}` and sends
$`\nu_a(\varpi)` to $`\prod_\tau u_\tau^{\langle a \circ b, \mu_\tau \rangle}`. For the embeddings
$`\tau` of the local field into a coefficient field $`E`, $`u \tau = \tau(\varpi)` in $`E^x`, and
$`\mu \tau = w_0 \lambda_\tau`, the transform of a dual Weyl weight $`\lambda_\tau` by the longest
Weyl element $`w_0` (the row $`i \mapsto \lambda_\tau(w_0^{-1} i)`), this is the lowest-weight
scaling character of Caraiani–Newton, by which the action of the monoid on an integral coefficient
lattice is rescaled.

## Main definitions

* {forward}`TauCeti.positiveParahoricExponent`: the exponent map from the positive parahoric monoid
  to $`\operatorname{Multiplicative}(I \to \mathbb{Z})`.
* $`\operatorname{positiveParahoricCharacter}(u, \mu)`: the character
  $`g \mapsto \prod_\tau u_\tau^{\langle e(g), \mu_\tau \rangle}`.

## Main results

* {forward}`TauCeti.comp_eq_of_mem_doubleCoset_blockCocharacter`: if $`g \in \operatorname{GL}_I(L)`
  lies in the $`\operatorname{GL}_I(O)` double cosets of $`\nu_a(\varpi)` and $`\nu_{a'}(\varpi)`
  with $`a`, $`a'` antitone, then $`a \circ b = a' \circ b`.
* {forward}`TauCeti.positiveParahoricExponent_eq_ofAdd`: the exponent of $`q_1 \nu_a(\varpi) q_2` is
  $`a \circ b`.
* {forward}`TauCeti.positiveParahoricExponent_eq_ofAdd_iff`: the fibre of $`a \circ b` is
  $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}`.
* {forward}`TauCeti.positiveParahoricExponent_eq_of_mem_doubleCoset`: the exponent map is constant
  on the double cosets of $`\mathcal{Q}`.
* {forward}`TauCeti.positiveParahoricExponent_eq_one_iff`: the kernel of the exponent map is
  $`\mathcal{Q}`.
* {forward}`TauCeti.positiveParahoricCharacter_eq`,
  {forward}`TauCeti.positiveParahoricCharacter_map`: the values of the weight character on
  $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` and on $`\mathcal{Q}`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic fields*,
  §2.1.13 (the monoids $`\Delta^Q`, with a tilde, and the lowest-weight characters $`\alpha`) and
  Lemma 2.1.15 (the monoid property).
* I. G. Macdonald, _Spherical Functions on a Group of p-adic Type_, Ramanujan Institute (1971),
  Chapter II, §2.6, for the Cartan decomposition.
-/

public section

open Matrix DoubleCoset

namespace TauCeti

variable {O L I β : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] [Fintype I] [DecidableEq I] [LinearOrder β] {b : I → β}
  {π : O} {ϖ : Lˣ}

/-! ### Uniqueness of the exponents -/

/-- *Uniqueness of the exponents of a block-central double coset.* If
$`g \in \operatorname{GL}_I(L)` lies in the $`\operatorname{GL}_I(O)` double cosets of
$`\nu_a(\varpi)` and of $`\nu_{a'}(\varpi)`, with {lean}`a` and {lean}`a'` antitone and {lean}`ϖ`
the image of a uniformizer, then {lean}`a` and {lean}`a'` agree on every block:
$`a \circ b = a' \circ b`. -/
theorem comp_eq_of_mem_doubleCoset_blockCocharacter (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) {a a' : β → ℤ} (ha : Antitone a) (ha' : Antitone a')
    {g : GL I L}
    (hg : g ∈ doubleCoset (blockCocharacter b ϖ a)
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range)
    (hg' : g ∈ doubleCoset (blockCocharacter b ϖ a')
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range) :
    a ∘ b = a' ∘ b := by
  -- List the indices block by block: then `b ∘ σ` is antitone, so `a ∘ b ∘ σ` is monotone.
  set σ : Fin (Fintype.card I) ≃ I :=
    (Tuple.sortDesc (b ∘ (Fintype.equivFin I).symm)).trans (Fintype.equivFin I).symm
  have hσ : Antitone (b ∘ σ) := Tuple.antitone_sortDesc (b ∘ (Fintype.equivFin I).symm)
  -- Reindexing along `σ` preserves the integral points and turns `ν_c(ϖ)` into the diagonal
  -- matrix `diag(ϖ ^ c (b (σ j)))`.
  have hreindex (c : β → ℤ) (hc : g ∈ doubleCoset (blockCocharacter b ϖ c)
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range) :
      GeneralLinearGroup.reindex L σ.symm g ∈ doubleCoset (GeneralLinearGroup.diagonal fun j ↦
          ϖ ^ (c ∘ b ∘ σ) j)
        (GeneralLinearGroup.map (n := Fin (Fintype.card I)) (algebraMap O L)).range
        (GeneralLinearGroup.map (n := Fin (Fintype.card I)) (algebraMap O L)).range := by
    have := GeneralLinearGroup.reindex_mem_doubleCoset_map_range σ.symm (algebraMap O L) hc
    rwa [reindex_blockCocharacter, Equiv.symm_symm, blockCocharacter_def] at this
  have h := eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hπ hϖ (ha.comp hσ) (ha'.comp hσ)
    (hreindex a hg) (hreindex a' hg')
  funext i
  simpa using congrFun h (σ.symm i)

/-- Two presentations $`q_1 \nu_a(\varpi) q_2 = q_1' \nu_{a'}(\varpi) q_2'` with integral $`q_i`,
$`q_i'` and antitone {lean}`a`, {lean}`a'` have the same exponents. -/
private theorem comp_eq_of_map_mul_blockCocharacter_mul_map_eq (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) {a a' : β → ℤ} (ha : Antitone a) (ha' : Antitone a')
    {q₁ q₂ q₁' q₂' : GL I O}
    (h : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
        GeneralLinearGroup.map (algebraMap O L) q₂ =
      GeneralLinearGroup.map (algebraMap O L) q₁' * blockCocharacter b ϖ a' *
        GeneralLinearGroup.map (algebraMap O L) q₂') :
    a ∘ b = a' ∘ b :=
  comp_eq_of_mem_doubleCoset_blockCocharacter hπ hϖ ha ha'
    (mem_doubleCoset.mpr ⟨_, ⟨q₁, rfl⟩, _, ⟨q₂, rfl⟩, rfl⟩)
    (mem_doubleCoset.mpr ⟨_, ⟨q₁', rfl⟩, _, ⟨q₂', rfl⟩, h⟩)

/-! ### The exponent map -/

variable {K : Ideal O}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O L] in
/-- An element of the positive parahoric monoid lies in a double coset
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` with $`a` antitone; the exponent $`a` comes first, so that
it can be chosen. -/
private theorem exists_antitone_map_mul_blockCocharacter_mul_map_eq (hK : K ≤ Ring.jacobson O)
    (hϖ : algebraMap O L π = ϖ) (g : positiveParahoricMonoid b K ϖ) :
    ∃ a : β → ℤ, Antitone a ∧ ∃ q₁ ∈ blockCongruenceSubgroup b ⊤ K,
      ∃ q₂ ∈ blockCongruenceSubgroup b ⊤ K,
        GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
          GeneralLinearGroup.map (algebraMap O L) q₂ = g := by
  obtain ⟨q₁, hq₁, q₂, hq₂, a, ha, h⟩ := (mem_positiveParahoricMonoid_iff hK hϖ).mp g.property
  exact ⟨a, ha, q₁, hq₁, q₂, hq₂, h⟩

/-- The chosen exponent of {lean}`g` is the exponent of any presentation
$`g = q_1 \nu_a(\varpi) q_2`. -/
private theorem choose_comp_eq (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O}
    {a : β → ℤ} (ha : Antitone a)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    (exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g).choose ∘ b = a ∘ b := by
  obtain ⟨hc, q₁', -, q₂', -, hc'⟩ :=
    (exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g).choose_spec
  exact comp_eq_of_map_mul_blockCocharacter_mul_map_eq hπ hϖ hc ha (hc'.trans hg.symm)

variable (b K) in
/-- The *exponent map* of the positive parahoric monoid, for {lean}`K` in the Jacobson radical and
{lean}`ϖ` the image of a uniformizer {lean}`π`: it sends an element of the double coset
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}`, with $`a` antitone, to the exponents
$`a \circ b : I \to \mathbb{Z}` of the rows of $`\nu_a(\varpi)`, which do not depend on the choice
of $`a` ({forward}`TauCeti.positiveParahoricExponent_eq_ofAdd`). -/
noncomputable def positiveParahoricExponent (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) : positiveParahoricMonoid b K ϖ →* Multiplicative (I → ℤ) where
  toFun g := .ofAdd ((exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g).choose ∘ b)
  map_one' := by
    rw [choose_comp_eq hK hπ hϖ (q₁ := 1) (q₂ := 1) (a := 0) antitone_const (by simp),
      Pi.zero_comp, ofAdd_zero]
  map_mul' g h := by
    obtain ⟨a, ha, q₁, -, q₂, hq₂, hg⟩ :=
      exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g
    obtain ⟨a', ha', q₃, hq₃, q₄, -, hh⟩ :=
      exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ h
    obtain ⟨p₁, -, p₂, -, hp⟩ :=
      exists_blockCocharacter_mul_map_mul_blockCocharacter hK hϖ (mul_mem hq₂ hq₃) ha ha'
    have hgh : GeneralLinearGroup.map (algebraMap O L) (q₁ * p₁) * blockCocharacter b ϖ (a + a') *
        GeneralLinearGroup.map (algebraMap O L) (p₂ * q₄) = ↑(g * h) := by
      rw [Submonoid.coe_mul, ← hg, ← hh]
      have := congrArg (fun x ↦ GeneralLinearGroup.map (algebraMap O L) q₁ * x *
        GeneralLinearGroup.map (algebraMap O L) q₄) hp
      simp only [map_mul, mul_assoc] at this ⊢
      exact this.symm
    rw [choose_comp_eq hK hπ hϖ (a := a + a') (ha.add ha') hgh, choose_comp_eq hK hπ hϖ ha hg,
      choose_comp_eq hK hπ hϖ ha' hh, Pi.add_comp, ofAdd_add]

variable (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π) (hϖ : algebraMap O L π = ϖ)

/-- The exponent of $`q_1 \nu_a(\varpi) q_2`, for integral {lean}`q₁`, {lean}`q₂` and antitone
{lean}`a`, is $`a \circ b`. -/
theorem positiveParahoricExponent_eq_ofAdd {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O}
    {a : β → ℤ} (ha : Antitone a)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    positiveParahoricExponent b K hK hπ hϖ g = .ofAdd (a ∘ b) :=
  congrArg Multiplicative.ofAdd (choose_comp_eq hK hπ hϖ ha hg)

/-- The exponent of $`\nu_a(\varpi)`, for antitone {lean}`a`, is $`a \circ b`. -/
@[simp]
theorem positiveParahoricExponent_blockCocharacter {a : β → ℤ} (ha : Antitone a) :
    positiveParahoricExponent b K hK hπ hϖ
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      .ofAdd (a ∘ b) :=
  positiveParahoricExponent_eq_ofAdd hK hπ hϖ (q₁ := 1) (q₂ := 1) ha (by simp)

/-- The elements of the parahoric $`\mathcal{Q}` have exponent zero. -/
@[simp]
theorem positiveParahoricExponent_map {q : GL I O} (hq : q ∈ blockCongruenceSubgroup b ⊤ K) :
    positiveParahoricExponent b K hK hπ hϖ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ = 1 :=
  positiveParahoricExponent_eq_ofAdd hK hπ hϖ (q₁ := q) (q₂ := 1) (a := 0) antitone_const
    (by simp)

/-- *The fibres of the exponent map are the double cosets.* For antitone {lean}`a`, an element of
the positive parahoric monoid has exponent $`a \circ b` exactly when it lies in
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}`. -/
theorem positiveParahoricExponent_eq_ofAdd_iff {g : positiveParahoricMonoid b K ϖ} {a : β → ℤ}
    (ha : Antitone a) :
    positiveParahoricExponent b K hK hπ hϖ g = .ofAdd (a ∘ b) ↔
      ∃ q₁ ∈ blockCongruenceSubgroup b ⊤ K, ∃ q₂ ∈ blockCongruenceSubgroup b ⊤ K,
        GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
          GeneralLinearGroup.map (algebraMap O L) q₂ = g := by
  refine ⟨fun h ↦ ?_, fun ⟨q₁, _, q₂, _, hg⟩ ↦ positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha hg⟩
  obtain ⟨a', ha', q₁, hq₁, q₂, hq₂, hg⟩ :=
    exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g
  have hcomp : a' ∘ b = a ∘ b := by
    rw [← Multiplicative.ofAdd.injective.eq_iff, ← h,
      positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha' hg]
  exact ⟨q₁, hq₁, q₂, hq₂, by rwa [← blockCocharacter_congr ϖ hcomp]⟩

/-- *The exponent map is constant on the double cosets of $`\mathcal{Q}`.* If {lean}`g'` lies in
$`\mathcal{Q} g \mathcal{Q}`, then {lean}`g` and {lean}`g'` have the same exponent. -/
theorem positiveParahoricExponent_eq_of_mem_doubleCoset {g g' : positiveParahoricMonoid b K ϖ}
    (h : (g' : GL I L) ∈ doubleCoset (g : GL I L)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    positiveParahoricExponent b K hK hπ hϖ g' = positiveParahoricExponent b K hK hπ hϖ g := by
  obtain ⟨a, ha, q₁, -, q₂, -, hg⟩ := exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g
  obtain ⟨_, ⟨p₁, -, rfl⟩, _, ⟨p₂, -, rfl⟩, h'⟩ := mem_doubleCoset.mp h
  rw [positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha hg,
    positiveParahoricExponent_eq_ofAdd hK hπ hϖ (q₁ := p₁ * q₁) (q₂ := q₂ * p₂) ha
      (by rw [h', ← hg]; simp only [map_mul, mul_assoc])]

/-- *The kernel of the exponent map is the parahoric $`\mathcal{Q}`.* -/
theorem positiveParahoricExponent_eq_one_iff {g : positiveParahoricMonoid b K ϖ} :
    positiveParahoricExponent b K hK hπ hϖ g = 1 ↔
      ∃ q ∈ blockCongruenceSubgroup b ⊤ K, GeneralLinearGroup.map (algebraMap O L) q = g := by
  have h := positiveParahoricExponent_eq_ofAdd_iff hK hπ hϖ (g := g) (a := 0) antitone_const
  simp only [Pi.zero_comp, ofAdd_zero, blockCocharacter_zero, mul_one] at h
  rw [h]
  refine ⟨fun ⟨q₁, hq₁, q₂, hq₂, hg⟩ ↦ ⟨q₁ * q₂, mul_mem hq₁ hq₂, by rwa [map_mul]⟩,
    fun ⟨q, hq, hg⟩ ↦ ⟨q, hq, 1, one_mem _, by rwa [map_one, mul_one]⟩⟩

/-! ### Weight characters -/

variable {G T : Type*} [CommGroup G] [Fintype T]

variable (b K) in
/-- The *weight character* of the positive parahoric monoid attached to units $`u \tau` of a
commutative group and integer weight rows $`\mu \tau : I \to \mathbb{Z}`: it sends $`g` to
$`\prod_\tau u_\tau^{\langle e(g), \mu_\tau \rangle}`, where $`e` is the exponent map
{name}`TauCeti.positiveParahoricExponent`. For the embeddings $`\tau` of the local field into a
coefficient field $`E`, $`u \tau = \tau(\varpi)` and $`\mu \tau` the transform of a dominant weight
by the longest Weyl element, this is the lowest-weight scaling character. -/
noncomputable def positiveParahoricCharacter (u : T → G) (μ : T → I → ℤ) :
    positiveParahoricMonoid b K ϖ →* G where
  toFun g := ∏ τ, u τ ^ ((positiveParahoricExponent b K hK hπ hϖ g).toAdd ⬝ᵥ μ τ)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, toAdd_mul, add_dotProduct, _root_.zpow_add, Finset.prod_mul_distrib]

theorem positiveParahoricCharacter_apply (u : T → G) (μ : T → I → ℤ)
    (g : positiveParahoricMonoid b K ϖ) :
    positiveParahoricCharacter b K hK hπ hϖ u μ g =
      ∏ τ, u τ ^ ((positiveParahoricExponent b K hK hπ hϖ g).toAdd ⬝ᵥ μ τ) :=
  (rfl)

/-- The weight character takes the value $`\prod_\tau u_\tau^{\langle a \circ b, \mu_\tau \rangle}`
on $`q_1 \nu_a(\varpi) q_2`, for integral {lean}`q₁`, {lean}`q₂` and antitone {lean}`a`. -/
theorem positiveParahoricCharacter_eq (u : T → G) (μ : T → I → ℤ)
    {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O} {a : β → ℤ} (ha : Antitone a)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    positiveParahoricCharacter b K hK hπ hϖ u μ g = ∏ τ, u τ ^ ((a ∘ b) ⬝ᵥ μ τ) := by
  rw [positiveParahoricCharacter_apply, positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha hg,
    toAdd_ofAdd]

/-- The weight character sends $`\nu_a(\varpi)`, for antitone {lean}`a`, to
$`\prod_\tau u_\tau^{\langle a \circ b, \mu_\tau \rangle}`. -/
@[simp]
theorem positiveParahoricCharacter_blockCocharacter (u : T → G) (μ : T → I → ℤ) {a : β → ℤ}
    (ha : Antitone a) :
    positiveParahoricCharacter b K hK hπ hϖ u μ
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      ∏ τ, u τ ^ ((a ∘ b) ⬝ᵥ μ τ) := by
  rw [positiveParahoricCharacter_apply, positiveParahoricExponent_blockCocharacter hK hπ hϖ ha,
    toAdd_ofAdd]

/-- The weight character is trivial on the parahoric $`\mathcal{Q}`. -/
@[simp]
theorem positiveParahoricCharacter_map (u : T → G) (μ : T → I → ℤ) {q : GL I O}
    (hq : q ∈ blockCongruenceSubgroup b ⊤ K) :
    positiveParahoricCharacter b K hK hπ hϖ u μ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ = 1 := by
  simp [positiveParahoricCharacter_apply, hq]

/-- The weight character of the zero weights is trivial. -/
@[simp]
theorem positiveParahoricCharacter_zero (u : T → G) :
    positiveParahoricCharacter b K hK hπ hϖ u 0 = 1 := by
  ext g
  simp [positiveParahoricCharacter_apply]

end TauCeti
