/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# Character orthogonality for finite commutative groups

For a finite commutative group $`G` and a domain $`M` with enough roots of unity, the characters of
$`G` are the monoid homomorphisms $`G \to M^{\times}`. This file records the _column_ orthogonality
relation — the one summed over the character group — in both its punctured and its normal form, and
shows that the commutativity it assumes is necessary: the column relation fails for every finite
non-commutative group whenever the number of characters is nonzero in $`M`, as it is in
characteristic zero. The underlying group-theoretic fact, that homomorphisms into a commutative
monoid separate elements only in a commutative group, is
{name (scope := "TauCeti.GroupTheory.Commutator.Basic")}`TauCeti.isMulCommutative_of_forall_exists_monoidHom_apply_ne_one`
in {module -checked}`TauCeti.GroupTheory.Commutator.Basic`.

## Main results

* {forward}`CommGroup.sum_monoidHom_apply_eq_zero_of_ne_one`: for $`g \ne 1`, the sum
  $`\sum_{\chi} \chi(g)` over all characters vanishes.
* {forward}`CommGroup.sum_monoidHom_apply_eq_ite`: the same sum in normal form,
  {forward_lean}`Nat.card G` at $`g = 1` and $`0` elsewhere. This is the shape an indicator-formula
  consumer wants, and it is the {tactic}`simp` normal form for such a sum.
* {forward}`CommGroup.sum_monoidHom_apply_eq_ite`'s tagged form,
  {forward}`CommGroup.sum_inv_mul_monoidHom_apply_eq_ite`: summing $`\chi(\sigma)^{-1} \chi(g)`
  isolates the single element $`\sigma`, giving {forward_lean}`Nat.card G` when $`g = \sigma` and
  $`0` otherwise.
* {forward}`CommGroup.sum_inv_smul_sum_smul`: Fourier inversion with coefficients in a module, the
  tagged relation applied termwise to an expansion $`\sum_{g} \chi(g) \cdot u(g)`.
* {forward}`TauCeti.sum_monoidHom_apply_eq_card_of_mem_commutator`: at an element of the commutator
  subgroup the character sum is the number of characters, every summand being $`1`.
* {forward}`TauCeti.exists_sum_inv_mul_monoidHom_apply_ne_ite`: *column orthogonality fails for
  every finite non-commutative group* whenever the number of characters is nonzero in $`M`, as in
  characteristic zero: at the tag $`1` and a nontrivial commutator the tagged sum is the number of
  characters, not $`0`.

The file also registers a {name}`Fintype` instance on the monoid homomorphisms from $`G` to
$`M^{\times}`, which Mathlib leaves at {name}`Finite`; without it a consumer's own character sum
does not elaborate, and two ad-hoc {name}`Fintype.ofFinite` introductions give syntactically
distinct sums. That instance needs only {forward_lean}`LeftCancelMonoid G`, so it also serves
consumers indexing over the characters of a finite noncommutative group or monoid.

## Row orthogonality

The companion _row_ relation — for a nontrivial $`\chi` (monoid homomorphisms from $`G` to
$`M^{\times}`), the sum $`\sum_{g \in G} \chi(g)` over the group vanishes — is already
{name}`sum_hom_units_eq_zero` in {module}`Mathlib.RingTheory.IntegralDomain`, which states exactly
that for an arbitrary monoid homomorphism from $`G` to $`R` into a domain. Specialising it to a
character means applying it to the composite of {name}`Units.coeHom` with $`\chi`, i.e. the Mathlib
lemma composed with the unit coercion and nothing else, so no declaration for it is added. Callers
wanting the row relation should use the Mathlib lemma directly.
({name (scope := "Mathlib.NumberTheory.MulChar.Basic")}`MulChar.sum_eq_zero_of_ne_one` in
{module -checked}`Mathlib.NumberTheory.MulChar.Basic` is the analogous statement in the
{name (scope := "Mathlib.NumberTheory.MulChar.Basic")}`MulChar` vocabulary, for a multiplicative
character of a finite commutative monoid valued in a domain.)

The column relation genuinely is not in Mathlib in this generality. It appears there only in
specialisations: the {forward_lean}`ZMod n` one,
{name (scope := "Mathlib.NumberTheory.DirichletCharacter.Orthogonality")}`DirichletCharacter.sum_characters_eq_zero`
in {module -checked}`Mathlib.NumberTheory.DirichletCharacter.Orthogonality`, and the
finite-additive-group one over $`\mathbb{C}`,
{name (scope := "Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality")}`AddChar.sum_apply_eq_ite`
in {module -checked}`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality` (with
{name (scope := "Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality")}`AddChar.sum_apply_eq_zero_iff_ne_zero`
beside it). Neither implies the statement below, which is multiplicative and valued in an arbitrary
domain with enough roots of unity rather than in $`\mathbb{C}` or over {forward_lean}`ZMod n`.

## References

Two of the results are adapted from
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca).

* {forward}`CommGroup.sum_monoidHom_apply_eq_zero_of_ne_one` comes from the source's character-sum
  vanishing lemma in CebotarevDensity/ForMathlib/CharacterOrthogonality.lean, at commit
  [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d].
* {forward}`CommGroup.sum_inv_mul_monoidHom_apply_eq_ite` comes from the private Galois-character
  sum lemma in CebotarevDensity/Cyclotomic.lean, at commit
  [55a89985d47a3befcf6069aca1da250ff088b5c7][chebotarevdensity-55a8998], where the argument is
  attributed to Sharifi, _Algebraic Number Theory_, 7.2.1 step (iii), p. 142. The source writes the
  sum as $`\sum_{\chi} \chi(\sigma) \chi(\tau)^{-1}` with the inverse on the second argument and
  concludes $`\sigma \cdot \tau^{-1} = 1`; the statement here carries the inverse on the tag and
  concludes $`g = \sigma`, which is the same identity read in the other orientation.

[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
[chebotarevdensity-55a8998]: https://github.com/CBirkbeck/chebotarev-density/tree/55a89985d47a3befcf6069aca1da250ff088b5c7
-/

public section

open scoped commutatorElement

section Finite

variable {G : Type*} [Finite G] {M : Type*} [CommRing M] [IsDomain M]

/-- The characters of a finite left-cancellative monoid valued in a domain form a {name}`Fintype`.
Mathlib registers only {lean}`Finite (G →* Mˣ)`, so a character sum written by a consumer has no
{name}`Finset` to range over without this; it mirrors
{name (scope := "Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality")}`AddChar.instFintype`.
Neither commutativity nor invertibility is needed: {lean}`Finite (G →* Mˣ)` already holds at
{name}`LeftCancelMonoid`, which is where this is stated. -/
noncomputable instance instFintypeMonoidHomUnits [LeftCancelMonoid G] : Fintype (G →* Mˣ) :=
  Fintype.ofFinite _

namespace CommGroup

variable [CommGroup G] [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- *Character-column orthogonality* for a finite commutative group {lean}`G` valued in a domain
{lean}`M` with enough roots of unity: for $`g \ne 1`, the sum of $`\chi g` over all characters
$`\chi` (monoid homomorphisms from $`G` to $`M^{\times}`) vanishes. -/
theorem sum_monoidHom_apply_eq_zero_of_ne_one {g : G} (hg : g ≠ 1) :
    ∑ χ : G →* Mˣ, (χ g : M) = 0 := by
  -- A specialisation of `sum_hom_units_eq_zero` on the dual group `G →* Mˣ` along the
  -- evaluation homomorphism `χ ↦ χ g`.
  obtain ⟨χ₀, hχ₀⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity G M hg
  exact sum_hom_units_eq_zero ((Units.coeHom M).comp (MonoidHom.eval g))
    fun h ↦ hχ₀ <| Units.val_eq_one.mp <| DFunLike.congr_fun h χ₀

/-- *Column orthogonality in normal form*: the character sum is {lean}`Nat.card G` at the identity
and vanishes elsewhere. This covers both cases at once, and states the identity value as the
cardinality of {lean}`G` itself rather than of its dual, which is the shape an indicator-formula
consumer wants. -/
@[simp]
theorem sum_monoidHom_apply_eq_ite [DecidableEq G] (g : G) :
    ∑ χ : G →* Mˣ, (χ g : M) = if g = 1 then (Nat.card G : M) else 0 := by
  split
  · next hg =>
    subst hg
    -- the dual of `G` has the cardinality of `G`, by Mathlib's character duality
    have hcard : Fintype.card (G →* Mˣ) = Nat.card G := by
      simpa using card_monoidHom_of_hasEnoughRootsOfUnity G M
    simp [hcard]
  · next hg => exact sum_monoidHom_apply_eq_zero_of_ne_one hg

/-- *Tagged column orthogonality.* Summing $`\chi(\sigma)^{-1} \chi(g)` over all characters isolates
the single element {lean}`σ`: the sum is {lean}`Nat.card G` when $`g = \sigma` and $`0` otherwise.
This is the form a fibre-selecting argument uses, {name}`sum_monoidHom_apply_eq_ite` being the case
$`\sigma = 1`.

The inverse sits on the tag {lean}`σ`, not on the argument {lean}`g`. Without it the sum is
$`\sum_{\chi} \chi(\sigma g)`, which is the indicator of $`g = \sigma^{-1}` — a different fibre, and
one that genuinely differs whenever {lean}`σ` is not an involution. -/
@[simp]
theorem sum_inv_mul_monoidHom_apply_eq_ite [DecidableEq G] (σ g : G) :
    ∑ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) * ((χ g : Mˣ) : M) =
      if g = σ then (Nat.card G : M) else 0 := by
  have key : ∀ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) * ((χ g : Mˣ) : M) = ((χ (σ⁻¹ * g) : Mˣ) : M) :=
    fun χ ↦ by rw [map_mul, map_inv, Units.val_mul]
  simp only [key, sum_monoidHom_apply_eq_ite, inv_mul_eq_one, eq_comm]

end CommGroup

end Finite

section Fintype

variable {G : Type*} [Fintype G] [CommGroup G] {M : Type*} [CommRing M] [IsDomain M]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- *Fourier inversion on a finite commutative group.* For a family $`u : G \to V` in an
{lean}`M`-module, summing $`(\chi \sigma)^{-1}` against the transform $`\sum_{g} \chi(g) \cdot u(g)`
over all characters $`\chi` recovers {lean}`Nat.card G • u σ`. This is
{name (full := CommGroup.sum_inv_mul_monoidHom_apply_eq_ite)}`sum_inv_mul_monoidHom_apply_eq_ite`
with coefficients in a module: it inverts any expansion of a family of vectors indexed by characters
in terms of vectors indexed by group elements. -/
theorem CommGroup.sum_inv_smul_sum_smul {V : Type*} [AddCommMonoid V] [Module M V]
    (u : G → V) (σ : G) :
    ∑ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) • ∑ g, ((χ g : Mˣ) : M) • u g =
      (Nat.card G : M) • u σ := by
  classical
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_inv_mul_monoidHom_apply_eq_ite, ite_smul, zero_smul]
  simp

/-- Normalized Fourier inversion recovers a vector-valued function when the group order
is nonzero in the coefficient field. -/
theorem CommGroup.eq_inv_card_smul_sum_inv_smul_sum_smul {K V : Type*} [Field K]
    [HasEnoughRootsOfUnity K (Monoid.exponent G)] [NeZero (Nat.card G : K)]
    [AddCommMonoid V] [Module K V] (u : G → V) (σ : G) :
    u σ = (Nat.card G : K)⁻¹ • ∑ χ : G →* Kˣ,
      (((χ σ)⁻¹ : Kˣ) : K) • ∑ g, (χ g : K) • u g := by
  rw [CommGroup.sum_inv_smul_sum_smul, inv_smul_smul₀ (NeZero.ne _)]

end Fintype

variable {G : Type*} [Finite G] {M : Type*} [CommRing M] [IsDomain M]

namespace TauCeti

variable [Group G]

/-- *The character sum at an element of the commutator subgroup counts the characters.* Every
character $`\chi` (monoid homomorphisms from $`G` to $`M^{\times}`) kills the commutator subgroup,
so at such an element every summand of the column sum is $`1`. For a commutative group the
commutator subgroup is trivial and this is the $`g = 1` case of
{name}`CommGroup.sum_monoidHom_apply_eq_ite`; for a non-commutative group it is the value at which
the column relation breaks. -/
@[simp]
theorem sum_monoidHom_apply_eq_card_of_mem_commutator {g : G} (hg : g ∈ commutator G) :
    ∑ χ : G →* Mˣ, (χ g : M) = Nat.card (G →* Mˣ) := by
  have h (χ : G →* Mˣ) : (χ g : M) = 1 := by
    rw [MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ hg), Units.val_one]
  simp [h, Nat.card_eq_fintype_card]

/-- *Column orthogonality fails for every finite non-commutative group.* In a non-commutative group
some commutator $`g = [a, b]` differs from $`1`, and every character kills it, so the tagged sum at
$`\sigma = 1` and this $`g` is the number of characters rather than the $`0` that
{name}`CommGroup.sum_inv_mul_monoidHom_apply_eq_ite` gives for $`g \ne \sigma` in a commutative
group. Besides the standing assumption that {lean}`M` is a domain, the only hypothesis on {lean}`M`
is that this count is nonzero in {lean}`M`; in characteristic zero it is supplied by
{name}`Nat.cast_ne_zero` applied to {name}`Nat.card_pos`, and no roots of unity are needed. -/
theorem exists_sum_inv_mul_monoidHom_apply_ne_ite [DecidableEq G] (hG : ¬ IsMulCommutative G)
    (hcard : (Nat.card (G →* Mˣ) : M) ≠ 0) :
    ∃ σ g : G, ∑ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) * ((χ g : Mˣ) : M) ≠
      if g = σ then (Nat.card G : M) else 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b : G, ⁅a, b⁆ ≠ 1 := by
    contrapose! hG
    exact IsMulCommutative.of_comm fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp (hG a b)
  refine ⟨1, ⁅a, b⁆, ?_⟩
  rw [ite_eq_right hab]
  simp only [map_one, inv_one, Units.val_one, one_mul]
  rw [sum_monoidHom_apply_eq_card_of_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))]
  exact hcard

end TauCeti
