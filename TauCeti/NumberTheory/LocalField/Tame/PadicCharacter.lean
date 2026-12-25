/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.AlgebraicClosure
public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathcal{l}`-adic tame character

Let $`K` be a nonarchimedean local field with residue characteristic $`p` and residue field of order
$`q`, and let $`I_K` be its inertia group. The tame character
$`I_K \to \hat{\mathbb{Z}}^{(p')}(1) = \lim_{p \nmid m} \mu_m(K^{alg})`,
$`\sigma \mapsto (\sigma(\pi^{1/m})/\pi^{1/m})_m`, identifies the tame inertia group $`I_K/P_K` with
$`\hat{\mathbb{Z}}^{(p')}(1)`, which as a profinite group is
$`\prod_{\mathcal{l} \ne p} \mathbb{Z}_{\mathcal{l}}`. This file specializes it at a single
$`\mathcal{l}` prime to $`p`: keeping only the components at the powers $`\mathcal{l}^n` gives the
*$`\mathcal{l}`-adic tame character*

$`t_{\mathcal{l}}`, a continuous homomorphism from $`I_K` to
$`\mathbb{Z}_{\mathcal{l}}(1) = \lim_n \mu_{\mathcal{l}^n}(K^{alg})`,
$`\sigma \mapsto (\sigma(\pi^{1/\mathcal{l}^n})/\pi^{1/\mathcal{l}^n})_n`.

It inherits from the tame character:

* its independence of the uniformizer $`\pi` and of the chosen roots $`\pi^{1/\mathcal{l}^n}`;
* surjectivity, since the tame character is onto at every finite level and $`I_K` is compact;
* triviality on wild inertia; more precisely, $`\sigma \in I_K` has trivial $`\mathcal{l}`-adic tame
  character exactly when it fixes every $`\mathcal{l}^n`-th root of $`\pi`;
* the twist: conjugation by $`g \in G_K` acts on $`\mathbb{Z}_{\mathcal{l}}(1)` through the action
  of $`g` on the $`\mathcal{l}`-power roots of unity, so that conjugation by an arithmetic Frobenius
  lift is $`x \mapsto x^q`.

Taken over all $`\mathcal{l} \ne p` together, the $`\mathcal{l}`-adic components identify
$`\hat{\mathbb{Z}}^{(p')}(1)` with $`\prod_{\mathcal{l} \ne p} \mathbb{Z}_{\mathcal{l}}(1)`, and
each $`\mathbb{Z}_{\mathcal{l}}(1)` is noncanonically $`\mathbb{Z}_{\mathcal{l}}`, so tame inertia
$`I_K/P_K` is isomorphic, as a topological group, to
$`\prod_{\mathcal{l} \ne p} \mathbb{Z}_{\mathcal{l}}`. The isomorphism depends on a choice of a
generator of each $`\mathbb{Z}_{\mathcal{l}}(1)`; the Frobenius twist is not visible in it.

## Main definitions

* {forward}`TauCeti.inertiaPadicTameCharacter` applied to $`K` and hℓ: the $`\mathcal{l}`-adic tame
  character from $`I_K` to $`\mathbb{Z}_{\mathcal{l}}(1)`, written multiplicatively, for
  $`\mathcal{l}` prime to $`p`.

## Main results

* {forward}`TauCeti.coe_proj_inertiaPadicTameCharacter_apply`: its level-$`n` component at $`\sigma`
  is $`\sigma(\alpha)/\alpha` for every root $`\alpha` of $`X^{\mathcal{l}^n} - \pi`, for any
  uniformizer $`\pi`.
* {forward}`TauCeti.inertiaPadicTameCharacter_surjective`: it is surjective.
* {forward}`TauCeti.inertiaPadicTameCharacter_eq_one_iff`: its kernel consists of the elements of
  inertia fixing every $`\mathcal{l}^n`-th root of a uniformizer.
* {forward}`TauCeti.inertiaPadicTameCharacter_eq_one_of_mem_wildInertiaSubgroup`: it is trivial on
  wild inertia.
* {forward}`TauCeti.inertiaPadicTameCharacter_conj`: it is equivariant for conjugation by $`G_K` and
  the Galois action on $`\mathbb{Z}_{\mathcal{l}}(1)`, for a prime $`\mathcal{l}`.
* {forward}`TauCeti.IsArithFrobeniusLift.inertiaPadicTameCharacter_conj`: conjugation by an
  arithmetic Frobenius lift raises it to the $`q`-th power.
* {forward}`TauCeti.nonempty_continuousMulEquiv_piPadicInt`: tame inertia $`I_K/P_K` is isomorphic,
  as a topological group, to $`\prod_{\mathcal{l} \ne p} \mathbb{Z}_{\mathcal{l}}`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, (7.5.2).
* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §2.
-/

public section

noncomputable section

namespace TauCeti

open PadicTateTwist _root_.ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ}

/-- *The {lean}`ℓ`-adic tame character* of {lean}`K`, for {lean}`ℓ` prime to the residue
characteristic $`p`: the continuous homomorphism from $`I_K` to $`\mathbb{Z}_{\mathcal{l}}(1)`,
written multiplicatively, sending $`\sigma` to
$`(\sigma(\pi^{1/\mathcal{l}^n})/\pi^{1/\mathcal{l}^n})_n` for a uniformizer $`\pi` and any
$`\mathcal{l}^n`-th roots $`\pi^{1/\mathcal{l}^n}` of it
({forward}`TauCeti.coe_proj_inertiaPadicTameCharacter_apply`). It is the specialization at {lean}`ℓ`
of the tame character from $`I_K` to $`\hat{\mathbb{Z}}^{(p')}(1)` (a continuous homomorphism). -/
def inertiaPadicTameCharacter (hℓ : ℓ.Coprime (ringChar 𝓀[K])) :
    inertiaSubgroup K →ₜ* Multiplicative (PadicTateTwist ℓ (AlgebraicClosure K)) :=
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  (PrimeToPTateModule.toPadicTateTwist ℓ hℓ).comp (inertiaTameCharacter K)

variable {K} {hℓ : ℓ.Coprime (ringChar 𝓀[K])}

/-- The {lean}`ℓ`-adic tame character is the {lean}`ℓ`-adic component of the tame character. -/
theorem inertiaPadicTameCharacter_apply [NeZero ℓ] (σ : inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ σ =
      PrimeToPTateModule.toPadicTateTwist ℓ hℓ (inertiaTameCharacter K σ) :=
  (rfl)

/-- *The {lean}`ℓ`-adic tame character at level {lean}`n`.* For a uniformizer {lean}`π` of {lean}`K`
and any root {lean}`α` of $`X^{\mathcal{l}^n} - \pi`, the $`\mathcal{l}^n`-th roots-of-unity
component of the {lean}`ℓ`-adic tame character at $`\sigma \in I_K` is $`\sigma(\alpha)/\alpha`. -/
theorem coe_proj_inertiaPadicTameCharacter_apply {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ)
    {α : AlgebraicClosure K} (hα : α ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π) :
    (((proj n (inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩).toAdd).toMul :
      (AlgebraicClosure K)ˣ) : AlgebraicClosure K) = σ α / α := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  rw [inertiaPadicTameCharacter_apply, PrimeToPTateModule.proj_toPadicTateTwist, toMul_ofMul]
  exact coe_proj_inertiaTameCharacter_apply hσ hπ _ hα

variable (K hℓ) in
/-- *The {lean}`ℓ`-adic tame character is surjective*: it is onto at each finite level, because the
tame character is ({name}`TauCeti.proj_inertiaTameCharacter_surjective`), and $`I_K` is compact. -/
theorem inertiaPadicTameCharacter_surjective :
    Function.Surjective (inertiaPadicTameCharacter K hℓ) := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have h := TateModule.surjective_of_forall_surjective_proj
    (f := fun σ ↦ (inertiaPadicTameCharacter K hℓ σ).toAdd)
    (continuous_toAdd.comp (map_continuous _)) fun n y ↦ by
      obtain ⟨σ, hσ⟩ := proj_inertiaTameCharacter_surjective K
        ⟨ℓ ^ n, pow_ne_zero n (NeZero.ne ℓ), hℓ.pow_left n⟩
        (levelAddEquivRootsOfUnity n y).toMul
      refine ⟨σ, (levelAddEquivRootsOfUnity n).injective ?_⟩
      rw [← proj_def, inertiaPadicTameCharacter_apply, PrimeToPTateModule.proj_toPadicTateTwist]
      exact congrArg Additive.ofMul hσ
  exact fun y ↦ (h y.toAdd).imp fun _ ↦ congrArg Multiplicative.ofAdd

/-- *The kernel of the {lean}`ℓ`-adic tame character*: $`\sigma \in I_K` has trivial {lean}`ℓ`-adic
tame character exactly when it fixes every $`\mathcal{l}^n`-th root of a uniformizer {lean}`π`, for
every $`n`. -/
theorem inertiaPadicTameCharacter_eq_one_iff {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) {π : Kˣ} (hπ : IsUniformizer K π) :
    inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ = 1 ↔
      ∀ (n : ℕ) (α : AlgebraicClosure K), α ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π →
        σ α = α := by
  have hne (n : ℕ) {α : AlgebraicClosure K}
      (hα : α ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π) : α ≠ 0 :=
    ne_zero_pow (pow_ne_zero n (ne_zero_of_coprime_ringChar hℓ)) (by simp [hα])
  constructor
  · intro h n α hα
    have h' := coe_proj_inertiaPadicTameCharacter_apply (hℓ := hℓ) hσ hπ n hα
    rwa [h, toAdd_one, map_zero, toMul_zero, OneMemClass.coe_one, Units.val_one, eq_comm,
      div_eq_one_iff_eq (hne n hα)] at h'
  · intro h
    refine Multiplicative.toAdd.injective <| PadicTateTwist.ext fun n ↦ ?_
    refine Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) π)
      (pow_pos (Nat.pos_of_ne_zero (ne_zero_of_coprime_ringChar hℓ)) n)
    rw [coe_proj_inertiaPadicTameCharacter_apply hσ hπ n hα, h n α hα, div_self (hne n hα)]
    simp

/-- *The {lean}`ℓ`-adic tame character is trivial on wild inertia*, as the tame character is
({name}`TauCeti.inertiaTameCharacter_eq_one_iff`). -/
theorem inertiaPadicTameCharacter_eq_one_of_mem_wildInertiaSubgroup
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    (hσ' : σ ∈ wildInertiaSubgroup K) : inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ = 1 := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  rw [inertiaPadicTameCharacter_apply, (inertiaTameCharacter_eq_one_iff hσ).2 hσ', map_one]

/-- *The {lean}`ℓ`-adic tame character is $`G_K`-equivariant*, for a prime {lean}`ℓ`: conjugating an
element of inertia by $`g \in G_K` applies to its {lean}`ℓ`-adic tame character the Galois
representation of {lean}`g` on $`\mathbb{Z}_{\mathcal{l}}(1)`, that is, {lean}`g` acting on the
{lean}`ℓ`-power roots of unity. This is the twist $`(1)` in $`\mathbb{Z}_{\mathcal{l}}(1)`. -/
theorem inertiaPadicTameCharacter_conj [Fact ℓ.Prime] (g : Gal(AlgebraicClosure K/K))
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      .ofAdd (galoisRepresentation g (inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩).toAdd) := by
  rw [inertiaPadicTameCharacter_apply, inertiaTameCharacter_conj,
    PrimeToPTateModule.toPadicTateTwist_smul, inertiaPadicTameCharacter_apply]

/-- *Conjugation by a Frobenius lift is the $`q`-th power on the {lean}`ℓ`-adic tame character*: for
an arithmetic Frobenius lift {lean}`φ` and $`\sigma \in I_K`,
$`t_{\mathcal{l}}(\varphi \sigma \varphi^{-1}) = t_{\mathcal{l}}(\sigma)^q`, since {lean}`φ` raises
every root of unity of order prime to $`p` to the $`q`-th power. -/
theorem IsArithFrobeniusLift.inertiaPadicTameCharacter_conj {φ : Gal(AlgebraicClosure K/K)}
    (hφ : IsArithFrobeniusLift K φ) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ ⟨φ * σ * φ⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ φ⟩ =
      inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ ^ Nat.card 𝓀[K] := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  rw [inertiaPadicTameCharacter_apply, inertiaTameCharacter_conj, hφ.smul_eq_pow, map_pow,
    inertiaPadicTameCharacter_apply]

/-! ### Tame inertia as a product of $`\mathcal{l}`-adic integers -/

variable (K) in
/-- *Tame inertia is $`\prod_{\mathcal{l} \ne p} \mathbb{Z}_{\mathcal{l}}`*: the tame inertia group
$`I_K/P_K` is isomorphic, as a topological group, to the product of the additive groups of
$`\mathcal{l}`-adic integers over the primes $`\mathcal{l}` different from the residue
characteristic $`p`. Up to a choice of an isomorphism
$`\mathbb{Z}_{\mathcal{l}}(1) \simeq \mathbb{Z}_{\mathcal{l}}` for each $`\mathcal{l}`
({name}`TauCeti.PadicTateTwist.nonempty_continuousAddEquiv`), it is the tame character
$`I_K/P_K \simeq \hat{\mathbb{Z}}^{(p')}(1)` ({name}`TauCeti.quotientWildInertiaSubgroupEquiv`)
followed by the decomposition of $`\hat{\mathbb{Z}}^{(p')}(1)` into its $`\mathcal{l}`-adic
components ({name}`TauCeti.PrimeToPTateModule.continuousMulEquivPiPadicTateTwist`). -/
theorem nonempty_continuousMulEquiv_piPadicInt :
    Nonempty (inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) ≃ₜ*
      Multiplicative (∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}, ℤ_[ℓ])) := by
  have hp := CharP.prime_ringChar 𝓀[K]
  have hroots (ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}) (n : ℕ) :
      HasEnoughRootsOfUnity (AlgebraicClosure K) ((ℓ : ℕ) ^ n) :=
    hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K
      (((Nat.coprime_primes ℓ.val.property hp).2 ℓ.property).pow_left n)
  let φ (ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}) :
      PadicTateTwist ℓ (AlgebraicClosure K) ≃ₜ+ ℤ_[ℓ] :=
    have := hroots ℓ
    (nonempty_continuousAddEquiv (ℓ : ℕ) (AlgebraicClosure K)).some
  exact ⟨(quotientWildInertiaSubgroupEquiv K).trans <|
    (PrimeToPTateModule.continuousMulEquivPiPadicTateTwist _ _).trans <|
    (PrimeToPTateModule.piPadicTateTwistReindex _ hp).trans <|
    ({ MulEquiv.piCongrRight fun ℓ ↦ (φ ℓ).toMultiplicative.toMulEquiv with
      continuous_toFun := continuous_pi fun ℓ ↦
        (φ ℓ).toMultiplicative.continuous.comp (continuous_apply ℓ)
      continuous_invFun := continuous_pi fun ℓ ↦
        (φ ℓ).toMultiplicative.symm.continuous.comp (continuous_apply ℓ) } :
      (∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]},
        Multiplicative (PadicTateTwist ℓ (AlgebraicClosure K))) ≃ₜ*
          ∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}, Multiplicative ℤ_[ℓ]).trans <|
    (ContinuousMulEquiv.piMultiplicative _).symm⟩

end TauCeti
