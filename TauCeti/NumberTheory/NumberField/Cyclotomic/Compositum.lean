/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic compositum $`M = L(\mu_m)` and its joint restriction isomorphism

Let $`L / K` be a Galois extension of number fields and let $`M = L(\mu_m)` be obtained from $`L` by
adjoining the $`m`-th roots of unity. When $`m` is coprime to the discriminant of $`L`, the two
restriction maps out of $`\operatorname{Gal}(M/K)` — to $`\operatorname{Gal}(L/K)`, and to
{forward_lean}`(ZMod m)ˣ` via the cyclotomic character — are _jointly_ bijective:

$`\operatorname{Gal}(M/K) \simeq_{*} \operatorname{Gal}(L/K) \times \operatorname{ZMod}(m)^\times`.

## Main results

* {forward}`IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension`: $`M / K` is itself
  Galois, so $`\operatorname{Gal}(M/K)` below is not an extra assumption.
* {forward}`IsPrimitiveRoot.autToPow_bijective`: the cyclotomic character
  $`\operatorname{Gal}(M/L) \to \operatorname{ZMod}(m)^\times` is bijective.
* {forward}`IsCyclotomicExtension.restrictNormalHom_prod_autToPow_injective`: the joint restriction
  is faithful (no arithmetic hypothesis needed).
* {forward}`IsCyclotomicExtension.exists_restrictNormal_eq_and_autToPow_eq`: without any
  disjointness of $`L` and $`K(\mu_m)`, the restriction to $`L` of an automorphism of $`M` may be
  changed by any element of the commutator subgroup of $`\operatorname{Gal}(L/K)` without changing
  its cyclotomic character.
* {forward}`IsCyclotomicExtension.galEquivProd`: that map packaged as a {name}`MulEquiv`, with
  {forward}`IsCyclotomicExtension.galEquivProd_apply` computing both of its components, and
  {forward}`IsCyclotomicExtension.restrictNormal_galEquivProd_symm` together with
  {forward}`IsCyclotomicExtension.autToPow_galEquivProd_symm` eliminating its inverse. Those three
  {tactic}`simp` lemmas are the whole interface: no consumer needs the {name}`MulEquiv.ofBijective`
  that packages the equivalence, in either direction.
* {forward}`IsCyclotomicExtension.ker_autToPow_eq_comap_galEquivProd` and
  {forward}`IsCyclotomicExtension.ker_restrictNormalHom_eq_comap_galEquivProd`: the same interface
  one level up, on subgroups rather than elements — each component's kernel is what
  {forward (full := IsCyclotomicExtension.galEquivProd)}`galEquivProd` reads off as the opposite
  factor.

The two general prerequisites this rests on are stated where they belong rather than here: the
degree identity $`[M : K] = \varphi m` is {name}`IsCyclotomicExtension.finrank_eq_totient` in
{module}`TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank`, and the compositum step
$`K(\zeta) \sqcup L = \top` is {name}`TauCeti.IntermediateField.adjoin_sup_fieldRange_eq_top` in
{module}`TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop`, with its form
$`K(\mu_S) \sqcup L = \top` for $`M = L(\mu_S)` being
{name}`IsCyclotomicExtension.adjoin_sup_fieldRange_eq_top` in
{module}`TauCeti.NumberTheory.Cyclotomic.Basic`.

## Implementation notes

The file is split by hypothesis strength, in three steps.
{forward (full := IsCyclotomicExtension.restrictNormalHom_prod_autToPow_injective)}`restrictNormalHom_prod_autToPow_injective`
comes first and assumes only {name}`Normal` for $`K` and $`L`: normality is exactly what defines
{name}`AlgEquiv.restrictNormalHom` applied to $`L`, and the faithfulness argument never separates
anything, so requiring {name}`IsGalois` for $`K` and $`L` there would be an avoidable hypothesis.
Next
{forward (full := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension)}`isGalois_of_isGalois_of_isCyclotomicExtension`
turns on {name}`IsGalois` for $`K` and $`L`, needing no hypothesis beyond the tower itself
(algebraicity and separability of $`M / K` are both derived inside the proof from that $`L / K` is
Galois and the cyclotomic tower). Both are pure field theory and carry no {name}`NumberField`
instances. Only the results downstream of the degree count, which mention
$`\operatorname{discr}(L)`, take number fields.

{forward (full := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension)}`isGalois_of_isGalois_of_isCyclotomicExtension`
is a theorem and not an {attr}`instance` because neither $`L` nor the set of orders $`S` can be
recovered from the goal {name}`IsGalois` for $`K` and $`M`, so there is no synthesization order for
it; call sites introduce it with {tactic}`have`.

That $`M / K` is Galois is _derived_, not assumed, for any set $`S` of orders: $`M` is the
compositum of $`L` with the field $`K(\mu_S)` generated over $`K` by the roots of unity of the
orders in $`S`, both of which are normal over $`K`, and the engine for a compositum of two normal
extensions is Mathlib's {name}`IntermediateField.normal_sup`. So $`\operatorname{Gal}(M/K)` below
rests on no hypothesis beyond that $`L / K` is Galois and the cyclotomic tower. Separability comes
from transitivity along the same tower: $`L / K` is separable because it is Galois, and $`M / L`
because a cyclotomic extension is ({name}`IsCyclotomicExtension.isSeparable`). No characteristic
assumption is needed, since a primitive $`n`-th root of unity exists in $`M` only if the
characteristic does not divide $`n`.

Faithfulness of the joint restriction is _not_ re-derived here: it is Mathlib's compositum engine
{name}`IntermediateField.fixingSubgroup_sup` (with
{name (full := IntermediateField.fixingSubgroup_top)}`fixingSubgroup_top`), applied to $`K(\zeta)`
and the image of $`L` inside $`M`. We invoke that shared lemma rather than
{name}`IntermediateField.restrictRestrictAlgEquivMapHom_injective`, which is built from it, because
the latter concerns a monoid homomorphism from $`\operatorname{Gal}(M/L)` to
$`\operatorname{Gal}(K(\zeta)/K)` whereas the map here is defined on $`\operatorname{Gal}(M/K)`;
using it would first require transporting an element of $`\operatorname{Gal}(M/K)` that fixes $`L`
into $`\operatorname{Gal}(M/L)`, which is strictly more work than calling the underlying lemma
directly.

Surjectivity does go through a degree count. That is not an oversight: surjectivity onto the
{forward_lean}`(ZMod m)ˣ` factor _is_ the assertion that the $`m`-th cyclotomic polynomial stays
irreducible over $`L`, which is exactly what the coprimality hypothesis hcop buys. Mathlib's
companion
{name (full := IntermediateField.restrictRestrictAlgEquivMapHom_surjective)}`restrictRestrictAlgEquivMapHom_surjective`
needs $`K(\zeta) \sqcap L = \bot`, and the proof of that intersection statement is the same
discriminant input, so it would not avoid the arithmetic.

Adapted from the Birkbeck–Brasca Chebotarev density project.
-/

public section

section AutToPow

variable (L : Type*) [Field L] [NumberField L] {M : Type*} [Field M] [Algebra L M]
  {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} L M]

/-- *The cyclotomic character of the top layer is bijective.* For $`M = L(\mu_m)` with {lean}`m`
coprime to $`\operatorname{discr}(L)`, the character {lean}`Gal(M/L) → (ZMod m)ˣ` is a bijection, so
the top layer of the tower realises every prescribed action on the {lean}`m`-th roots of unity.

Stated in {name}`IsPrimitiveRoot` beside Mathlib's {name}`IsPrimitiveRoot.autToPow_injective`, and
with the same binder shape, so that {lean}`hζ.autToPow_bijective L` reads like its injective
counterpart. -/
theorem _root_.IsPrimitiveRoot.autToPow_bijective {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    (hcop : ((NumberField.discr L).natAbs).Coprime m) :
    Function.Bijective (hζ.autToPow L) := by
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional (S := {m}) (K := L) M
  have : IsGalois L M := IsCyclotomicExtension.isGalois (S := {m}) (K := L) (L := M)
  have hcard : Nat.card Gal(M/L) = Nat.card (ZMod m)ˣ := by
    rw [IsGalois.card_aut_eq_finrank L M, IsCyclotomicExtension.finrank_eq_totient L M m hcop,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hζ.autToPow_injective L, hcard⟩

end AutToPow

namespace IsCyclotomicExtension

section Compositum

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]

section Faithful

/-! Faithfulness of the joint restriction needs only that $`L / K` is _normal_ — enough to define
{name}`AlgEquiv.restrictNormalHom` applied to $`L` — not that it is Galois. Separability of $`L / K`
enters only with the compositum-Galois and degree-count results below. -/

variable [Normal K L]

/-- *The joint restriction is faithful.* An automorphism of $`M = L(\mu_m)` over {lean}`K` that is
trivial on {lean}`L` and trivial on the {lean}`m`-th roots of unity is the identity. No arithmetic
hypothesis is needed, only normality of $`L / K`. -/
theorem restrictNormalHom_prod_autToPow_injective {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective ((AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K)) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  rw [MonoidHom.prod_apply, Prod.mk_eq_one] at hσ
  obtain ⟨hσL, hσζ⟩ := hσ
  have hζfix : σ ζ = ζ := (hζ.autToPow_eq_one_iff σ).mp hσζ
  have hLfix : ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
    intro x
    have hcomm := σ.restrictNormal_commutes L x
    have hrn : σ.restrictNormal L = (1 : Gal(L/K)) := hσL
    rw [hrn] at hcomm
    simpa using hcomm.symm
  -- `σ` fixes the compositum of `K(ζ)` and (the image of) `L`, which is all of `M`.
  have hmem : σ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.adjoin K {ζ} ⊔ (IsScalarTower.toAlgHom K L M).fieldRange) := by
    rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy => rw [Set.mem_singleton_iff] at hy; subst hy; exact hζfix
      | algebraMap r => exact σ.commutes r
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    · rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨x, rfl⟩
      exact hLfix x
  have htop : IntermediateField.adjoin K {ζ} ⊔ (IsScalarTower.toAlgHom K L M).fieldRange
      = (⊤ : IntermediateField K M) :=
    TauCeti.IntermediateField.adjoin_sup_fieldRange_eq_top K L M
      (IntermediateField.adjoin_eq_top_of_algebra _ _
        (IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ))
  rw [htop, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hmem
  exact hmem

variable {K L M m} in
/-- An automorphism of $`M = L(\zeta)` over {lean}`K` is determined by its restriction to {lean}`L`
and by the image of the primitive root {lean}`ζ`. -/
theorem _root_.IsPrimitiveRoot.algEquiv_eq_of_restrictNormal_eq_of_apply_eq {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) {σ τ : M ≃ₐ[K] M}
    (hL : σ.restrictNormal L = τ.restrictNormal L) (h : σ ζ = τ ζ) : σ = τ := by
  apply restrictNormalHom_prod_autToPow_injective K L M m hζ
  refine Prod.ext hL (Units.ext (ZMod.val_injective m ?_))
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  simpa only [MonoidHom.prod_apply, hζ.autToPow_spec K] using h

end Faithful

variable [IsGalois K L]

/-- *The cyclotomic compositum of a Galois extension is Galois.* If $`L / K` is Galois and
$`M = L(\mu_S)` is obtained from {lean}`L` by adjoining the roots of unity of the orders in
{lean}`S`, then $`M / K` is Galois, so $`\operatorname{Gal}(M/K)` is available without a further
hypothesis.

Both tower hypotheses are needed, which is what the name records: the cyclotomic extension is
$`M / L`, and $`L / K` is Galois. Mathlib's {name}`IsCyclotomicExtension.isGalois` is the one-step
statement, for a cyclotomic extension of the base itself. Call sites introduce this with
{tactic}`have`; see the module Implementation notes. -/
theorem isGalois_of_isGalois_of_isCyclotomicExtension (S : Set ℕ) [IsCyclotomicExtension S L M] :
    IsGalois K M := by
  -- `M / K` is algebraic: `L / K` is Galois hence algebraic, and `M / L` is cyclotomic, hence
  -- integral. This is what the dropped `NumberField` instances used to supply.
  have : Algebra.IsIntegral L M := IsCyclotomicExtension.integral S L M
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.trans L
  -- The roots of unity of the orders in `S` generate an `S`-cyclotomic, hence Galois,
  -- extension of `K` inside `M`.
  have := isCyclotomicExtension_adjoin S K L (F := M)
  have : IsGalois K (IntermediateField.adjoin K {b : M | ∃ n ∈ S, n ≠ 0 ∧ b ^ n = 1}) :=
    IsCyclotomicExtension.isGalois S K _
  have : Normal K ((IsScalarTower.toAlgHom K L M).fieldRange) :=
    Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L M))
  have hsup : Normal K
      (IntermediateField.adjoin K {b : M | ∃ n ∈ S, n ≠ 0 ∧ b ^ n = 1} ⊔
        (IsScalarTower.toAlgHom K L M).fieldRange : IntermediateField K M) :=
    IntermediateField.normal_sup K M _ _
  rw [adjoin_sup_fieldRange_eq_top S K L M] at hsup
  have : Normal K M := Normal.of_algEquiv (h := hsup) IntermediateField.topEquiv
  have : Algebra.IsSeparable L M := IsCyclotomicExtension.isSeparable S L M
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.trans K L M
  exact ⟨⟩

/-- *Changing the restriction by a commutator.* Let $`\rho_0 \in \operatorname{Gal}(M/K)` and let
$`\sigma \in \operatorname{Gal}(L/K)` agree with the restriction of {lean}`ρ₀` to {lean}`L` modulo
the commutator subgroup of $`\operatorname{Gal}(L/K)`. Then some automorphism of $`M = L(\mu_m)`
over {lean}`K` restricts to {lean}`σ` on {lean}`L` and has the same cyclotomic character as
{lean}`ρ₀`.

No hypothesis on $`L \cap K(\mu_m)` is needed, which is the point: that intersection is abelian over
{lean}`K`, so it is fixed by the commutator subgroup and does not distinguish {lean}`σ` from
$`\rho_0|_L`. When {lean}`m` is coprime to the discriminant of {lean}`L`, every pair of coordinates
is realised, by {forward}`galEquivProd`. -/
theorem exists_restrictNormal_eq_and_autToPow_eq {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    {σ : Gal(L/K)} (ρ₀ : Gal(M/K)) (hσ : σ * (ρ₀.restrictNormal L)⁻¹ ∈ commutator Gal(L/K)) :
    ∃ ρ : Gal(M/K), ρ.restrictNormal L = σ ∧ hζ.autToPow K ρ = hζ.autToPow K ρ₀ := by
  have := isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  let f := (AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K)
  -- The image of the joint restriction projects onto `Gal(L/K)`, so it contains
  -- `(σ * (ρ₀|_L)⁻¹, 1)`, and multiplying by the image of `ρ₀` gives `(σ, autToPow ρ₀)`.
  have hsurj : Function.Surjective (Prod.fst ∘ f.range.subtype) := fun g ↦ by
    obtain ⟨ρ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
    exact ⟨⟨f ρ, ρ, rfl⟩, rfl⟩
  have hc := Subgroup.commutator_le_goursatFst hsurj hσ
  rw [Subgroup.mem_goursatFst] at hc
  obtain ⟨ρ, hρ⟩ := f.range.mul_mem hc ⟨ρ₀, rfl⟩
  simp only [f, MonoidHom.prod_apply, Prod.mk_mul_mk, inv_mul_cancel_right, one_mul,
    Prod.mk.injEq, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] at hρ
  exact ⟨ρ, hρ⟩

/-! The remaining results are arithmetic: they need the discriminant of $`L`, hence number fields
rather than bare characteristic-zero fields. Only the _base_ fields $`K` and $`L` carry
{name}`NumberField`; $`M` does not, because a cyclotomic extension of a number field is finite over
it and so is a number field already — the instances it needs are installed locally where used. -/

variable [NumberField K] [NumberField L]

/-- *The joint restriction is bijective.* The two restrictions out of $`\operatorname{Gal}(M/K)` —
to $`\operatorname{Gal}(L/K)`, and to {lean}`(ZMod m)ˣ` via the cyclotomic character — are jointly
bijective. Faithfulness is {name}`restrictNormalHom_prod_autToPow_injective`; surjectivity is then
forced by the degree identity {name}`IsCyclotomicExtension.finrank_eq_totient`, since
$`[M : K] = [L : K] \cdot \varphi m`.

Private: it exists only to build {forward}`galEquivProd`, after which it is recoverable as
{lean}`(galEquivProd K L M m hcop hζ).bijective`, so exporting it would duplicate that canonical
API. -/
private theorem restrictNormalHom_prod_autToPow_bijective
    (hcop : ((NumberField.discr L).natAbs).Coprime m) {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    Function.Bijective ((AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K)) := by
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional (S := {m}) (K := L) M
  have : FiniteDimensional K M := FiniteDimensional.trans K L M
  have : IsGalois L M := IsCyclotomicExtension.isGalois (S := {m}) (K := L) (L := M)
  have : IsGalois K M := isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  have hcard : Nat.card Gal(M/K) = Nat.card (Gal(L/K) × (ZMod m)ˣ) := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank K M, IsGalois.card_aut_eq_finrank K L,
      ← Module.finrank_mul_finrank K L M, IsCyclotomicExtension.finrank_eq_totient L M m hcop,
      Nat.card_eq_fintype_card (α := (ZMod m)ˣ), ZMod.card_units_eq_totient]
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨restrictNormalHom_prod_autToPow_injective K L M m hζ, hcard⟩

/-- The joint restriction {lean}`Gal(M/K) ≃* Gal(L/K) × (ZMod m)ˣ`, packaged as a {name}`MulEquiv`.
-/
noncomputable def galEquivProd (hcop : ((NumberField.discr L).natAbs).Coprime m)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) : Gal(M/K) ≃* Gal(L/K) × (ZMod m)ˣ :=
  MulEquiv.ofBijective _ (restrictNormalHom_prod_autToPow_bijective K L M m hcop hζ)

/-- Both components of {name}`galEquivProd`: it sends {lean}`σ` to its restriction to {lean}`L`
paired with its cyclotomic character. Consumers should compute with this rather than unfolding the
{name}`MulEquiv.ofBijective` that packages it. -/
@[simp]
theorem galEquivProd_apply (hcop : ((NumberField.discr L).natAbs).Coprime m)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (σ : Gal(M/K)) :
    galEquivProd K L M m hcop hζ σ = (σ.restrictNormal L, hζ.autToPow K σ) := by
  -- Not a bare `rfl`: this theorem is exported, so `galEquivProd`'s body is not available for
  -- unfolding downstream. Rewriting by its equation lemma first leaves a defeq between
  -- `AlgEquiv.restrictNormalHom L σ` and `σ.restrictNormal L`, which is Mathlib's to discharge.
  rw [galEquivProd]
  rfl

/-- Elimination for the inverse of {name}`galEquivProd`, first component: the automorphism it
produces restricts on {lean}`L` to the prescribed element of $`\operatorname{Gal}(L/K)`. Together
with {forward}`autToPow_galEquivProd_symm` this characterises the inverse {name}`MulEquiv.symm` of
{name}`galEquivProd`, so consumers never need the {name}`MulEquiv.ofBijective` that packages it. -/
@[simp]
theorem restrictNormal_galEquivProd_symm (hcop : ((NumberField.discr L).natAbs).Coprime m)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (x : Gal(L/K) × (ZMod m)ˣ) :
    ((galEquivProd K L M m hcop hζ).symm x).restrictNormal L = x.1 := by
  have h := galEquivProd_apply K L M m hcop hζ ((galEquivProd K L M m hcop hζ).symm x)
  rw [MulEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

/-- Elimination for the inverse of {name}`galEquivProd`, second component: the automorphism it
produces has the prescribed cyclotomic character. -/
@[simp]
theorem autToPow_galEquivProd_symm (hcop : ((NumberField.discr L).natAbs).Coprime m)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (x : Gal(L/K) × (ZMod m)ˣ) :
    hζ.autToPow K ((galEquivProd K L M m hcop hζ).symm x) = x.2 := by
  have h := galEquivProd_apply K L M m hcop hζ ((galEquivProd K L M m hcop hζ).symm x)
  rw [MulEquiv.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

/-- *The cyclotomic character's kernel is the first factor of the joint restriction.* The
automorphisms of {lean}`M` acting trivially on the {lean}`m`-th roots of unity are exactly those
that {name}`galEquivProd` sends into $`\operatorname{Gal}(L/K) \times 1`; equivalently, the kernel
of the cyclotomic character is the part of $`\operatorname{Gal}(M/K)` that the equivalence reads off
as pure $`\operatorname{Gal}(L/K)`.

This is the subgroup-level companion to {name}`galEquivProd_apply`: that lemma computes the
equivalence on elements, this one transports a distinguished subgroup across it.

Source: the identification of $`\operatorname{Gal}(M/K(\mu_m))` with the
$`\operatorname{Gal}(L/K) \times 1` factor is credited to
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit [55a89985d47a3befcf6069aca1da250ff088b5c7][chebotarevdensity-55a8998],
which states it in the docstring of the private auxiliary lemma of the source
([CebotarevDensity/Abelian.lean:659][Abelian-659]) and performs the step inline; isolating it as a
lemma over {name}`galEquivProd` is not the source's.

[chebotarevdensity-55a8998]: https://github.com/CBirkbeck/chebotarev-density/tree/55a89985d47a3befcf6069aca1da250ff088b5c7
[Abelian-659]: https://github.com/CBirkbeck/chebotarev-density/blob/55a89985d47a3befcf6069aca1da250ff088b5c7/CebotarevDensity/Abelian.lean#L659
-/
theorem ker_autToPow_eq_comap_galEquivProd (hcop : ((NumberField.discr L).natAbs).Coprime m)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    (hζ.autToPow K).ker = Subgroup.comap (galEquivProd K L M m hcop hζ).toMonoidHom
      ((⊤ : Subgroup Gal(L/K)).prod (⊥ : Subgroup (ZMod m)ˣ)) := by
  ext σ
  simp [Subgroup.mem_prod]

/-- *The restriction's kernel is the second factor of the joint restriction.* The automorphisms of
{lean}`M` acting trivially on {lean}`L` are exactly those that {name}`galEquivProd` sends into
{lean}`(⊥ : Subgroup Gal(L/K)).prod (⊤ : Subgroup (ZMod m)ˣ)`.

This is the mirror of {name}`ker_autToPow_eq_comap_galEquivProd`: between them the two components of
the equivalence are each characterised on subgroups, so a consumer holding either
$`\operatorname{Gal}(M/L)` or $`\operatorname{Gal}(M/K(\mu_m))` can transport it without unfolding
{name}`galEquivProd`.

Source: as for {name}`ker_autToPow_eq_comap_galEquivProd`. -/
theorem ker_restrictNormalHom_eq_comap_galEquivProd
    (hcop : ((NumberField.discr L).natAbs).Coprime m) {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).ker =
      Subgroup.comap (galEquivProd K L M m hcop hζ).toMonoidHom
        ((⊥ : Subgroup Gal(L/K)).prod (⊤ : Subgroup (ZMod m)ˣ)) := by
  ext σ
  simp only [MonoidHom.mem_ker, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    galEquivProd_apply, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top, and_true]
  -- Rewriting rather than closing by `rfl`: `restrictNormalHom` is `MonoidHom.mk'` around
  -- `restrictNormal`, so its equation lemma plus `MonoidHom.mk'_apply` gets there without
  -- depending on how the wrapper is packaged.
  rw [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]

end Compositum

end IsCyclotomicExtension
