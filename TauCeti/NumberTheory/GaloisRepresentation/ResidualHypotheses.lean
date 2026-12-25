/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.End.Coinvariants
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.InvariantBasisNumber
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace
import TauCeti.RepresentationTheory.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Residual and image hypotheses of the cyclotomic main conjectures

The theorems of Skinner–Urban, Fouquet–Wan and Burungale–Castella–Skinner on the Iwasawa main
conjecture of a modular form are proved under explicit hypotheses on its Galois representation. Some
concern the residual representation $`\rho_0 : G_{\mathbb{Q}} \to \operatorname{GL}(W)` over a
finite field, read on a decomposition group $`D_{\mathcal{l}}` and its inertia subgroup
$`I_{\mathcal{l}}`; one, the image condition, concerns an integral lattice $`T` lifting $`\rho_0`.
This file states these hypotheses for a representation of an abstract group $`G`, with the
decomposition and inertia groups given as subgroups, so that they apply to any model of the Galois
groups.

* {forward_lean}`Representation.HasRankOneImage ρ H`, the image condition (Im): some
  $`\sigma \in H` acts on $`T` with free rank-one coinvariants $`T / (\sigma - 1) T \simeq O`
  (Burungale–Castella–Skinner, Theorem 1.1.2(b), with $`H` the absolute Galois group of
  $`\mathbb{Q}(\mu_{p^{\infty}})`). It fails on any subgroup acting trivially on a module whose
  rank is not one
  ({forward}`Representation.not_hasRankOneImage_of_le_ker`), in particular on the identity subgroup
  and for the trivial representation, and holds for the natural representation of the full
  automorphism group of a free rank-two module, witnessed by a unipotent
  ({forward}`Representation.hasRankOneImage_unitsCoeHom`).
* {forward_lean}`Representation.FWAuxiliaryCondition ρ D I`, the auxiliary local condition of
  Fouquet–Wan at a prime $`\mathcal{l} \ne p` (in their cohomological normalisation): the
  $`I`-invariants of $`\rho_0` form a line and the $`D`-invariants vanish. It forces $`I` to act
  nontrivially on a representation whose dimension is not one
  ({forward}`Representation.FWAuxiliaryCondition.not_le_ker`), which is the local part of the
  Skinner–Urban condition that $`\rho_0` be ramified at an auxiliary prime. On the sum of the lines
  of two characters it holds exactly when exactly one of the two characters is trivial on $`I` and
  neither is trivial on $`D`
  ({forward}`Representation.fwAuxiliaryCondition_prod_ofLinearCharacter_iff`), as for the two
  coordinate characters of $`k^x \times k^x` with $`I` the kernel of the first
  ({forward}`Representation.fwAuxiliaryCondition_fst_snd`).
* {forward_lean}`MonoidHom.LocalExclusion χ₁ χ₂ ω`, the local exclusion condition at $`p` for a
  reducible local representation with Jordan–Hölder characters $`\chi_1, \chi_2` and
  $`\omega` the mod $`p` cyclotomic character: the pair $`\{\chi_1, \chi_2\}` is not of the form
  $`\{\chi, \chi \omega\}`
  ({forward}`MonoidHom.localExclusion_iff_not_exists`). For $`\omega = 1` it is the distinctness
  $`\chi_1 \ne \chi_2` of the two characters ({forward}`MonoidHom.localExclusion_one_iff`), the
  condition (dist) of Skinner–Urban; distinct Jordan–Hölder characters imply that the local
  representation is not scalar, though a non-split extension of a character by itself is not scalar
  either.

Irreducibility of $`\rho_0` is Mathlib's {name}`Representation.IsIrreducible`, and ramification of a
global Galois representation at a finite place is the negation of
{name (scope := "TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification")}`TauCeti.ContinuousRep.IsUnramifiedAt`;
neither is restated here.

## References

* C. Skinner and E. Urban, _The Iwasawa main conjectures for GL₂_, Invent. Math. 195 (2014),
  Theorem 1 and Theorem 3.6.4.
* O. Fouquet and X. Wan, _The Iwasawa main conjecture for universal families of modular motives_,
  arXiv:2107.13726, Theorems 1.1, 1.6 and 1.7, Assumption 2.1 and Theorem 5.1.
* A. Burungale, F. Castella and C. Skinner, _Base change and Iwasawa main conjectures for GL₂_,
  arXiv:2405.00270, Theorem 1.1.2.
-/

public section

open Module

namespace Representation

section RankOneImage

variable {O G T : Type*} [Group G] [AddCommGroup T]

section Ring

variable [Ring O] [Module O T]

/-- A representation {lean}`ρ` of {lean}`G` on an {lean}`O`-module {lean}`T` satisfies the *image
condition* on a subgroup {lean}`H` if some $`\sigma \in H` acts with free rank-one coinvariants,
$`T / (\rho \sigma - 1) T \simeq O`. This is an integral condition: a quotient that is free of rank
one only after inverting a uniformiser is not a witness. -/
def HasRankOneImage (ρ : Representation O G T) (H : Subgroup G) : Prop :=
  ∃ σ ∈ H, Module.End.HasRankOneCoinvariants (ρ σ)

theorem hasRankOneImage_iff {ρ : Representation O G T} {H : Subgroup G} :
    ρ.HasRankOneImage H ↔ ∃ σ ∈ H, Module.End.HasRankOneCoinvariants (ρ σ) :=
  Iff.rfl

/-- The image condition passes to larger subgroups. -/
theorem HasRankOneImage.mono {ρ : Representation O G T} {H K : Subgroup G}
    (h : ρ.HasRankOneImage H) (hHK : H ≤ K) : ρ.HasRankOneImage K := by
  obtain ⟨σ, hσ, hσ'⟩ := h
  exact ⟨σ, hHK hσ, hσ'⟩

/-- A subgroup acting trivially on a module whose rank is not one does not satisfy the image
condition, since the coinvariants of the identity are the whole module. -/
theorem not_hasRankOneImage_of_le_ker [StrongRankCondition O] (ρ : Representation O G T)
    {H : Subgroup G} (hH : H ≤ ρ.ker) (hrank : finrank O T ≠ 1) : ¬ ρ.HasRankOneImage H := by
  rintro ⟨σ, hσ, h⟩
  rw [MonoidHom.mem_ker.mp (hH hσ)] at h
  exact Module.End.not_hasRankOneCoinvariants_one hrank h

/-- The identity subgroup never satisfies the image condition on a module whose rank is not
one. -/
theorem not_hasRankOneImage_bot [StrongRankCondition O] (ρ : Representation O G T)
    (hrank : finrank O T ≠ 1) : ¬ ρ.HasRankOneImage ⊥ :=
  ρ.not_hasRankOneImage_of_le_ker bot_le hrank

/-- The trivial representation on a module whose rank is not one satisfies the image condition
on no subgroup. -/
theorem not_hasRankOneImage_trivial [StrongRankCondition O] (H : Subgroup G)
    (hrank : finrank O T ≠ 1) :
    ¬ (trivial O G T).HasRankOneImage H :=
  (trivial O G T).not_hasRankOneImage_of_le_ker (by rw [ker_trivial]; exact le_top) hrank

end Ring

variable [CommRing O] [Module O T]

/-- *The full automorphism group satisfies the image condition.* On a free module {lean}`T` of rank
two over a commutative ring, the natural representation of the unit group of {lean}`End O T`
satisfies the image condition on the whole group: the unipotent automorphism $`1 + n`, with $`n`
sending the second vector of a basis to the first and killing the first, has coinvariants {lean}`O`.
-/
theorem hasRankOneImage_unitsCoeHom [Free O T] (hrank : finrank O T = 2) :
    HasRankOneImage (Units.coeHom (Module.End O T) : Representation O (Module.End O T)ˣ T) ⊤ := by
  -- `T` has positive rank, so `O` is nontrivial and has the strong rank condition.
  have : Nontrivial O := by
    by_contra hO
    rw [not_nontrivial_iff_subsingleton] at hO
    have := Module.subsingleton O T
    simp at hrank
  have : Module.Finite O T := Module.finite_of_finrank_eq_succ hrank
  let b := Module.finBasisOfFinrankEq O T hrank
  let n : Module.End O T := (b.coord 1).smulRight (b 0)
  have hn : n * n = 0 := by
    ext x
    simp [n]
  have hunit : IsUnit (1 + n) := IsNilpotent.isUnit_one_add ⟨2, by rw [sq, hn]⟩
  let u : (Module.End O T)ˣ := hunit.unit
  have hu : (u : Module.End O T) - 1 = n := by rw [hunit.unit_spec, add_sub_cancel_left]
  refine ⟨u, Subgroup.mem_top u, ?_⟩
  refine Module.End.hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular hrank (x := b 1) ?_ ?_
  · rw [Units.coeHom_apply, hu, sq, hn]
  · rw [Units.coeHom_apply, hu]
    exact isUnimodular_of_apply_eq_one (f := b.coord 0) (by simp [n])

end RankOneImage

section FWAuxiliary

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The *auxiliary local condition of Fouquet–Wan* for a representation {lean}`ρ` of {lean}`G`, read
on subgroups {lean}`D` and {lean}`I` (a decomposition group at a prime $`\mathcal{l} \ne p` and its
inertia subgroup): the {lean}`I`-invariants of {lean}`ρ` form a line and there are no nonzero
{lean}`D`-invariants. For the residual representation of a modular form of weight {lean}`k` it is to
be applied in Fouquet–Wan's cohomological normalisation, whose determinant is the $`(1 - k)`-th
power of the mod $`p` cyclotomic character; in the homological normalisation the inertia-invariant
line carries a different character, and the condition singles out different forms. The vanishing is
stated for the invariant submodule rather than for its dimension, so that it is not satisfied
vacuously by infinite-dimensional invariants. -/
def FWAuxiliaryCondition (ρ : Representation k G V) (D I : Subgroup G) : Prop :=
  finrank k (invariants (ρ.comp I.subtype)) = 1 ∧ invariants (ρ.comp D.subtype) = ⊥

theorem fwAuxiliaryCondition_iff {ρ : Representation k G V} {D I : Subgroup G} :
    ρ.FWAuxiliaryCondition D I ↔
      finrank k (invariants (ρ.comp I.subtype)) = 1 ∧ invariants (ρ.comp D.subtype) = ⊥ :=
  Iff.rfl

/-- *The auxiliary condition forces ramification.* If {lean}`ρ` satisfies the auxiliary condition of
Fouquet–Wan on {lean}`D` and {lean}`I`, and {lean}`V` does not have rank one (for instance {lean}`V`
is two-dimensional), then {lean}`I` acts nontrivially: the invariants of a trivially acting
{lean}`I` would be all of {lean}`V`. -/
theorem FWAuxiliaryCondition.not_le_ker {ρ : Representation k G V} {D I : Subgroup G}
    (h : ρ.FWAuxiliaryCondition D I) (hrank : finrank k V ≠ 1) : ¬ I ≤ ρ.ker := by
  intro hI
  have : IsTrivial (ρ.comp I.subtype) := ⟨fun g ↦ MonoidHom.mem_ker.mp (hI g.property)⟩
  apply hrank
  rw [← finrank_top k V, ← invariants_eq_top (ρ.comp I.subtype)]
  exact h.1

/-- A representation whose rank is not one, in particular a two-dimensional one, with trivial
inertia fails the auxiliary condition of Fouquet–Wan for every decomposition subgroup. -/
theorem not_fwAuxiliaryCondition_bot (ρ : Representation k G V) (D : Subgroup G)
    (hrank : finrank k V ≠ 1) : ¬ ρ.FWAuxiliaryCondition D ⊥ :=
  fun h ↦ h.not_le_ker hrank bot_le

/-- *The auxiliary condition on a sum of two characters.* Over a domain, the direct sum of the lines
of two linear characters {lean}`χ₁` and {lean}`χ₂` satisfies the auxiliary condition of Fouquet–Wan
on {lean}`D` and {lean}`I` exactly when exactly one of the characters is trivial on {lean}`I` and
neither is trivial on {lean}`D`. -/
theorem fwAuxiliaryCondition_prod_ofLinearCharacter_iff [IsDomain k]
    (χ₁ χ₂ : G →* kˣ) (D I : Subgroup G) :
    ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).FWAuxiliaryCondition D I ↔
      Xor (I ≤ χ₁.ker) (I ≤ χ₂.ker) ∧ ¬ D ≤ χ₁.ker ∧ ¬ D ≤ χ₂.ker := by
  classical
  -- Each invariant line is the whole line or zero, so it is free and finite.
  have hfree (χ : G →* kˣ) : Module.Free k (invariants ((ofLinearCharacter χ).comp I.subtype)) ∧
      Module.Finite k (invariants ((ofLinearCharacter χ).comp I.subtype)) := by
    by_cases h : I ≤ χ.ker
    · rw [invariants_ofLinearCharacter_comp_subtype_eq_top χ h]
      exact ⟨.of_equiv Submodule.topEquiv.symm, inferInstance⟩
    · rw [(invariants_ofLinearCharacter_comp_subtype_eq_bot_iff χ).2 h]
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hfree χ₁
  obtain ⟨_, _⟩ := hfree χ₂
  -- The dimension of the `I`-invariants of the sum is the sum of the dimensions; this is a
  -- rewrite inside the type argument of `finrank`, which `simp` does not reach.
  have hI : finrank k (invariants (((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).comp
      I.subtype)) = finrank k (invariants ((ofLinearCharacter χ₁).comp I.subtype)) +
        finrank k (invariants ((ofLinearCharacter χ₂).comp I.subtype)) := by
    rw [prod_comp, invariants_prod, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  simp only [fwAuxiliaryCondition_iff, hI, prod_comp, invariants_prod, Submodule.prod_eq_bot_iff,
    invariants_ofLinearCharacter_comp_subtype_eq_bot_iff,
    finrank_invariants_ofLinearCharacter_comp_subtype]
  by_cases h₁ : I ≤ χ₁.ker <;> by_cases h₂ : I ≤ χ₂.ker <;> simp [h₁, h₂, Xor]

/-- *A witness for the auxiliary condition.* Let $`k^x \times k^x` act on $`k^2` through its two
coordinate characters, and let $`I` be the kernel of the first one. If {lean}`k` has a unit other
than $`1` (for instance $`k = \mathbb{F}_7`), the $`I`-invariants are the first coordinate line and
there are no nonzero invariants of the whole group. -/
theorem fwAuxiliaryCondition_fst_snd [IsDomain k] [Nontrivial kˣ] :
    ((ofLinearCharacter (MonoidHom.fst kˣ kˣ)).prod
      (ofLinearCharacter (MonoidHom.snd kˣ kˣ))).FWAuxiliaryCondition ⊤
      (MonoidHom.fst kˣ kˣ).ker := by
  obtain ⟨a, ha⟩ := exists_ne (1 : kˣ)
  have hmem : ((1 : kˣ), a) ∈ (MonoidHom.fst kˣ kˣ).ker := MonoidHom.mem_ker.mpr rfl
  have h₂ : ¬ (MonoidHom.fst kˣ kˣ).ker ≤ (MonoidHom.snd kˣ kˣ).ker := fun h ↦
    ha (MonoidHom.mem_ker.mp (h hmem))
  exact (fwAuxiliaryCondition_prod_ofLinearCharacter_iff _ _ _ _).2
    ⟨Or.inl ⟨le_rfl, h₂⟩, fun h ↦ ha (MonoidHom.mem_ker.mp (h (Subgroup.mem_top (a, 1)))),
      fun h ↦ h₂ (le_top.trans h)⟩

end FWAuxiliary

end Representation

namespace MonoidHom

section LocalExclusion

variable {D M : Type*} [MulOneClass D]

section CommMonoid

variable [CommMonoid M]

/-- The *local exclusion* condition on two characters $`\chi_1, \chi_2` of a group {lean}`D`,
relative to a character {lean}`ω` (in the application, the Jordan–Hölder characters of the residual
representation restricted to a decomposition group at $`p`, and the mod $`p` cyclotomic character):
the unordered pair $`\{\chi_1, \chi_2\}` is not of the form $`\{\chi, \chi \omega\}`. -/
def LocalExclusion (χ₁ χ₂ ω : D →* M) : Prop :=
  χ₂ ≠ χ₁ * ω ∧ χ₁ ≠ χ₂ * ω

theorem localExclusion_iff {χ₁ χ₂ ω : D →* M} :
    χ₁.LocalExclusion χ₂ ω ↔ χ₂ ≠ χ₁ * ω ∧ χ₁ ≠ χ₂ * ω :=
  Iff.rfl

/-- Local exclusion says that no character $`\chi` makes $`\{\chi_1, \chi_2\}` the pair
$`\{\chi, \chi \omega\}`. -/
theorem localExclusion_iff_not_exists {χ₁ χ₂ ω : D →* M} :
    χ₁.LocalExclusion χ₂ ω ↔ ¬ ∃ χ, (χ₁ = χ ∧ χ₂ = χ * ω) ∨ (χ₂ = χ ∧ χ₁ = χ * ω) := by
  simp only [LocalExclusion, ne_eq, not_exists, not_or, not_and]
  exact ⟨fun h χ ↦ ⟨fun h₁ h₂ ↦ h.1 (h₁ ▸ h₂), fun h₁ h₂ ↦ h.2 (h₁ ▸ h₂)⟩,
    fun h ↦ ⟨(h χ₁).1 rfl, (h χ₂).2 rfl⟩⟩

/-- Local exclusion depends only on the unordered pair of characters. -/
theorem localExclusion_comm {χ₁ χ₂ ω : D →* M} :
    χ₁.LocalExclusion χ₂ ω ↔ χ₂.LocalExclusion χ₁ ω :=
  and_comm

/-- For the trivial character $`\omega = 1`, local exclusion is the distinctness of the two
characters. -/
@[simp]
theorem localExclusion_one_iff {χ₁ χ₂ : D →* M} : χ₁.LocalExclusion χ₂ 1 ↔ χ₁ ≠ χ₂ := by
  rw [localExclusion_iff, mul_one, mul_one, ne_comm, and_self]

/-- The pair $`\{\chi, \chi \omega\}` fails local exclusion. -/
theorem not_localExclusion_mul (χ ω : D →* M) : ¬ χ.LocalExclusion (χ * ω) ω :=
  fun h ↦ h.1 rfl

end CommMonoid

/-- The pair $`\{1, \omega^2\}` satisfies local exclusion relative to {lean}`ω` exactly when
{lean}`ω` has order neither one nor three; for instance for the tautological character of
$`\mathbb{F}_7^x`, of order six. -/
theorem localExclusion_one_pow_two_iff [CommGroup M] (ω : D →* M) :
    (1 : D →* M).LocalExclusion (ω ^ 2) ω ↔ ω ≠ 1 ∧ ω ^ 3 ≠ 1 := by
  -- `ω² = ω` exactly when `ω = 1`, and `ω² ω = ω³`.
  have h₁ : ω ^ 2 = ω ↔ ω = 1 := by rw [pow_two, mul_eq_left]
  have h₂ : ω ^ 2 * ω = ω ^ 3 := (pow_succ ω 2).symm
  simp only [localExclusion_iff, one_mul, ne_eq, h₁, h₂, eq_comm (a := (1 : D →* M))]

end LocalExclusion

end MonoidHom
