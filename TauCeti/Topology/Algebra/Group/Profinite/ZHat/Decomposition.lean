/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharZero.Idempotent
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.Data.ZMod.Divisibility
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component
import scripts.DocRoles

set_option doc.verso true

/-!
# The product decomposition of the profinite integers

The ring of profinite integers {forward_lean (ns := TauCeti.zHat)}`Additive zHat` is the product of
the rings of $`\mathcal{l}`-adic integers over all primes $`\mathcal{l}`: the ring homomorphism
{forward_lean (ns := TauCeti.zHat)}`Additive zHat →+* ∀ ℓ : Nat.Primes, ℤ_[ℓ]` whose components are
the $`\mathcal{l}`-adic components {name (full := TauCeti.zHat.component)}`zHat.component` ℓ is an
isomorphism of topological rings
({forward (full := TauCeti.zHat.ringEquivPiPadicInt)}`zHat.ringEquivPiPadicInt`, with
{forward (full := TauCeti.zHat.continuous_ringEquivPiPadicInt)}`zHat.continuous_ringEquivPiPadicInt`
and
{forward (full := TauCeti.zHat.continuous_ringEquivPiPadicInt_symm)}`zHat.continuous_ringEquivPiPadicInt_symm`).

Both halves of the bijectivity are the Chinese remainder theorem at each finite level. A residue
modulo $`n` is determined by its reductions modulo the prime powers dividing $`n`, and reduction
modulo $`\mathcal{l}^k` factors through the $`\mathcal{l}`-adic component
({forward (full := TauCeti.zHat.cast_toZMod_eq_toZModPow_component)}`zHat.cast_toZMod_eq_toZModPow_component`),
so a profinite integer is determined by its components
({forward (full := TauCeti.zHat.ext_of_component)}`zHat.ext_of_component`). Conversely, a family of
$`\mathcal{l}`-adic integers reduces, at each level $`n`, to a residue modulo $`n` assembled by
Mathlib's {name}`ZMod.equivPi` from its reductions modulo the prime powers exactly dividing $`n`;
these residues are compatible along divisibility, hence come from a profinite integer by the limit
property
{name (full := TauCeti.zHat.existsUnique_forall_toZMod_eq)}`zHat.existsUnique_forall_toZMod_eq`,
whose components are the given family
({forward (full := TauCeti.zHat.exists_forall_component_eq)}`zHat.exists_forall_component_eq`).
Continuity of the inverse is the compactness of {forward_lean (ns := TauCeti.zHat)}`zHat`.

The decomposition has idempotents: {forward (full := TauCeti.zHat.idem)}`zHat.idem` ℓ, written
$`\omega_{\mathcal{l}}` in prose, is the profinite integer with $`\mathcal{l}`-adic component $`1`
and all other components $`0`. It is idempotent, orthogonal to the idempotents of the other primes,
multiplication by it keeps the $`\mathcal{l}`-adic component and kills the others, and it reduces to
$`1` modulo every power of $`\mathcal{l}` and to $`0` modulo every $`n` prime to $`\mathcal{l}`. It
is unequal to every integer
({forward (full := TauCeti.zHat.idem_ne_intCast)}`zHat.idem_ne_intCast`), so
$`\mathbb{Z} \to \hat{\mathbb{Z}}` is not surjective
({forward (full := TauCeti.zHat.not_surjective_ofInt)}`zHat.not_surjective_ofInt`). In particular
$`\omega_2 \cdot (1 - \omega_2) = 0` with both factors nonzero: the profinite integers are not a
domain ({forward (full := TauCeti.zHat.not_isDomain)}`zHat.not_isDomain`). The finite sums of the
prime idempotents tend to $`1`
({forward (full := TauCeti.zHat.tendsto_sum_idem)}`zHat.tendsto_sum_idem`), expressing recovery from
the prime factors in the product topology.

## Main definitions

* {forward}`TauCeti.zHat.ringEquivPiPadicInt`: the ring isomorphism
  {forward_lean (ns := TauCeti.zHat)}`Additive zHat ≃+* ∀ ℓ : Nat.Primes, ℤ_[ℓ]` with components
  {name (full := TauCeti.zHat.component)}`zHat.component` ℓ.
* {forward}`TauCeti.zHat.ofPadicInt`: the continuous inclusion additive map from
  $`\mathbb{Z}_{\mathcal{l}}` to {forward_lean (ns := TauCeti.zHat)}`Additive zHat` of the
  $`\mathcal{l}`-adic factor, a section of {name (full := TauCeti.zHat.component)}`zHat.component`
  ℓ.
* {forward}`TauCeti.zHat.idem`: the idempotent $`\omega_{\mathcal{l}}` of the $`\mathcal{l}`-adic
  factor.

## Main results

* {forward}`TauCeti.zHat.ext_of_component`, {forward}`TauCeti.zHat.exists_forall_component_eq`: a
  profinite integer is determined by its $`\mathcal{l}`-adic components, and every family of
  $`\mathcal{l}`-adic integers occurs.
* {forward}`TauCeti.zHat.continuous_ringEquivPiPadicInt`,
  {forward}`TauCeti.zHat.continuous_ringEquivPiPadicInt_symm`: the decomposition is an isomorphism
  of topological rings.
* {forward}`TauCeti.zHat.component_idem`, {forward}`TauCeti.zHat.isIdempotentElem_idem`,
  {forward}`TauCeti.zHat.idem_mul_idem`, {forward}`TauCeti.zHat.idem_mul_idem_of_ne`,
  {forward}`TauCeti.zHat.idem_mul_eq_self_iff`: the components of $`\omega_{\mathcal{l}}`, its
  idempotence and orthogonality, and the characterization of $`\omega_{\mathcal{l}} \cdot a = a`.
* {forward}`TauCeti.zHat.toZMod_idem_of_dvd_pow`, {forward}`TauCeti.zHat.toZMod_idem_of_not_dvd`:
  the reductions of $`\omega_{\mathcal{l}}` at the finite levels.
* {forward}`TauCeti.zHat.idem_ne_intCast`: $`\omega_{\mathcal{l}}` is not an integer.
* {forward}`TauCeti.zHat.not_surjective_ofInt`: the integers are a proper subgroup of
  $`\hat{\mathbb{Z}}`.
* {forward}`TauCeti.zHat.not_isDomain`: the profinite integers are not a domain.
* The {forward_lean (ns := TauCeti.zHat)}`IsMulTorsionFree zHat` instance and
  {forward}`TauCeti.zHat.lift_gen_pow_injective`: the profinite integers are torsion free, so
  raising to a nonzero power is injective.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Sections 2.3 and 4.1.
-/

public section

namespace TauCeti

namespace zHat

universe u v

open Additive Multiplicative

section Components

/-- *Reduction modulo a prime power factors through the component.* For $`p^k \mid n`, reducing
{lean}`a` modulo {lean}`n` and then modulo $`p^k` is reducing the {lean}`p`-adic component of
{lean}`a` modulo $`p^k`. -/
theorem cast_toZMod_eq_toZModPow_component (n : ℕ+) {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (h : p ^ k ∣ n) (a : Additive zHat.{u}) :
    (ZMod.cast (toZMod n a) : ZMod (p ^ k)) = PadicInt.toZModPow k (component p a) := by
  rw [toZModPow_component]
  exact cast_toZMod (m := ⟨p ^ k, pow_pos hp.out.pos k⟩) h a

/-- *A profinite integer is determined by its $`\mathcal{l}`-adic components.* -/
theorem ext_of_component {a b : Additive zHat.{u}}
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], component ℓ a = component ℓ b) : a = b :=
  -- Two residues modulo `n` with the same reductions modulo the prime powers dividing `n` agree,
  -- and each of these reductions is a reduction of a component.
  ext_of_toZMod fun n ↦ ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp _ hpk ↦ by
    have := Fact.mk hp
    rw [cast_toZMod_eq_toZModPow_component n hpk, cast_toZMod_eq_toZModPow_component n hpk, h p]

/-- Two profinite integers are equal exactly when all their $`\mathcal{l}`-adic components agree. -/
theorem ext_iff_component {a b : Additive zHat.{u}} :
    a = b ↔ ∀ (ℓ : ℕ) [Fact ℓ.Prime], component ℓ a = component ℓ b :=
  ⟨fun h _ _ ↦ by rw [h], ext_of_component⟩

variable (u : ∀ ℓ : Nat.Primes, ℤ_[ℓ])

/-- The residue modulo {lean}`n` of a family of $`\mathcal{l}`-adic integers: the residue whose
reduction modulo $`p^k`, for each prime power $`p^k` exactly dividing {lean}`n`, is the reduction of
the $`p`-adic member of the family, assembled by the Chinese remainder theorem {name}`ZMod.equivPi`.
It is the level-{lean}`n` step of {forward}`zHat.exists_forall_component_eq`, and is characterized
by {forward}`TauCeti.zHat.cast_residue`. -/
private noncomputable def residue (n : ℕ+) : ZMod n :=
  (ZMod.equivPi n n.ne_zero).symm fun p ↦
    have hp : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    PadicInt.toZModPow ((n : ℕ).factorization p) (u ⟨p, hp.out⟩)

/-- The reduction of {lean}`residue u n` modulo a prime power $`p^k` dividing {lean}`n` is the
reduction of {lean}`u p` modulo $`p^k`. -/
private theorem cast_residue (n : ℕ+) (p : Nat.Primes) {k : ℕ} (hk : k ≠ 0)
    (h : (p : ℕ) ^ k ∣ n) :
    (ZMod.cast (residue u n) : ZMod ((p : ℕ) ^ k)) = PadicInt.toZModPow k (u p) := by
  have hpn : (p : ℕ) ∈ (n : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨p.property, (dvd_pow_self (p : ℕ) hk).trans h, n.ne_zero⟩
  have hk' : k ≤ (n : ℕ).factorization p := (p.property.pow_dvd_iff_le_factorization n.ne_zero).mp h
  -- At the level `p ^ n.factorization p` the residue reduces to the reduction of `u p`, by
  -- construction; cast down to `p ^ k`.
  have hv : ZMod.equivPi n n.ne_zero (residue u n) ⟨p, hpn⟩ =
      PadicInt.toZModPow ((n : ℕ).factorization p) (u p) :=
    congr_fun ((ZMod.equivPi n n.ne_zero).apply_symm_apply _) ⟨p, hpn⟩
  have hcc := RingHom.congr_fun
    (ZMod.castHom_comp (pow_dvd_pow (p : ℕ) hk') (Nat.ordProj_dvd n p)) (residue u n)
  simp only [ZMod.equivPi_apply, RingHom.comp_apply, ZMod.castHom_apply] at hv hcc
  rw [← PadicInt.cast_toZModPow k _ hk', ← hv, hcc]

/-- *Every family of $`\mathcal{l}`-adic integers is the family of components of a profinite
integer.* -/
theorem exists_forall_component_eq :
    ∃ a : Additive zHat.{u}, ∀ ℓ : Nat.Primes, component ℓ a = u ℓ := by
  -- The residues `residue u n` are compatible along divisibility, because both sides have the
  -- same reductions modulo the prime powers dividing the smaller level.
  obtain ⟨a, ha, -⟩ := existsUnique_forall_toZMod_eq (residue u) fun m n h ↦
    ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ by
      have hcc := RingHom.congr_fun (ZMod.castHom_comp hpk h) (residue u n)
      simp only [RingHom.comp_apply, ZMod.castHom_apply] at hcc ⊢
      exact hcc.trans ((cast_residue u n ⟨p, hp⟩ hk (hpk.trans h)).trans
        (cast_residue u m ⟨p, hp⟩ hk hpk).symm)
  refine ⟨a, fun ℓ ↦ ?_⟩
  -- At the levels `ℓ ^ (k + 1)` the component of `a` reduces to the reduction of `u ℓ`; the
  -- level `ℓ ^ 0` follows by casting down.
  have hk (k : ℕ) :
      PadicInt.toZModPow (k + 1) (component ℓ a) = PadicInt.toZModPow (k + 1) (u ℓ) := by
    let n : ℕ+ := ⟨(ℓ : ℕ) ^ (k + 1), pow_pos ℓ.property.pos _⟩
    rw [← cast_toZMod_eq_toZModPow_component n dvd_rfl a, ha n,
      cast_residue u n ℓ k.succ_ne_zero dvd_rfl]
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  rw [← PadicInt.cast_toZModPow k (k + 1) k.le_succ, hk k]
  exact PadicInt.cast_toZModPow k (k + 1) k.le_succ (u ℓ)

end Components

section ProductDecomposition

/-- *The product decomposition of the profinite integers.* The ring homomorphism from
{lean}`Additive zHat` to {lean}`∀ ℓ : Nat.Primes, ℤ_[ℓ]` with components the $`\mathcal{l}`-adic
components {name (full := TauCeti.zHat.component)}`zHat.component` ℓ is a ring isomorphism:
injective by {name}`zHat.ext_of_component` and surjective by
{name}`zHat.exists_forall_component_eq`. It is a homeomorphism
({forward}`zHat.continuous_ringEquivPiPadicInt`,
{forward}`zHat.continuous_ringEquivPiPadicInt_symm`), so an isomorphism of topological rings. -/
noncomputable def ringEquivPiPadicInt : Additive zHat.{u} ≃+* ∀ ℓ : Nat.Primes, ℤ_[ℓ] :=
  RingEquiv.ofBijective (RingHom.pi fun ℓ : Nat.Primes ↦ component.{u} ℓ)
    ⟨fun a b h ↦ ext_of_component fun ℓ _ ↦ congr_fun h ⟨ℓ, Fact.out⟩,
      fun u ↦ (exists_forall_component_eq u).imp fun _ h ↦ funext fun ℓ ↦ by
        rw [RingHom.pi_apply, h]⟩

/-- The components of the product decomposition are the {lean}`ℓ`-adic components. -/
@[simp]
theorem ringEquivPiPadicInt_apply (a : Additive zHat.{u}) (ℓ : Nat.Primes) :
    ringEquivPiPadicInt a ℓ = component ℓ a := by
  rfl

/-- The {lean}`ℓ`-adic component of the profinite integer with prescribed components is the
prescribed one. -/
@[simp]
theorem component_ringEquivPiPadicInt_symm (u : ∀ ℓ : Nat.Primes, ℤ_[ℓ]) (ℓ : Nat.Primes) :
    component ℓ (ringEquivPiPadicInt.{u}.symm u) = u ℓ := by
  rw [← ringEquivPiPadicInt_apply, RingEquiv.apply_symm_apply]

/-- The product decomposition is continuous: each component is. -/
theorem continuous_ringEquivPiPadicInt : Continuous ringEquivPiPadicInt.{u} :=
  continuous_pi fun ℓ ↦ by simpa only [ringEquivPiPadicInt_apply] using continuous_component ℓ

/-- The inverse of the product decomposition is continuous: a continuous bijection from the compact
space {lean}`Additive zHat` to the Hausdorff space {lean}`∀ ℓ : Nat.Primes, ℤ_[ℓ]` is a
homeomorphism. -/
theorem continuous_ringEquivPiPadicInt_symm : Continuous ringEquivPiPadicInt.{u}.symm := by
  rw [← RingEquiv.coe_coe_toEquiv_symm]
  exact continuous_ringEquivPiPadicInt.continuous_symm_of_equiv_compact_to_t2

/-- The profinite integers are torsion free: by the product decomposition, $`n \cdot a = 0` with
$`n \ne 0` forces every $`\mathcal{l}`-adic component of $`a` to vanish. -/
instance : IsAddTorsionFree (Additive zHat.{u}) :=
  Function.Injective.isAddTorsionFree ringEquivPiPadicInt.toAddMonoidHom
    ringEquivPiPadicInt.injective

/-- The profinite integers, written multiplicatively, are torsion free. -/
instance : IsMulTorsionFree zHat.{u} :=
  inferInstanceAs (IsMulTorsionFree (Multiplicative (Additive zHat.{u})))

/-- Raising to a nonzero power {lean}`n` is injective on the profinite integers, also when composed
with the change of universe {lean}`zHat.lift gen`: the lift of {lean}`gen ^ n` is injective. -/
theorem lift_gen_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (lift (gen.{u} ^ n) : zHat.{v} →ₜ* zHat.{u}) := by
  intro x y hxy
  rw [← zpow_natCast, lift_zpow_apply, lift_zpow_apply, zpow_natCast, zpow_natCast] at hxy
  have h := congrArg (lift gen.{v} : zHat.{u} →ₜ* zHat.{v})
    (Commute.eq_of_pow_eq_pow (mul_comm' _ _) hn hxy)
  rwa [map_lift, map_lift, lift_gen, lift_gen_apply, lift_gen_apply] at h

end ProductDecomposition

section Idempotents

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- *The inclusion of the {lean}`ℓ`-adic factor.*
{forward (full := TauCeti.zHat.ofPadicInt)}`zHat.ofPadicInt` ℓ t is the profinite integer with
{lean}`ℓ`-adic component $`t` and all other components $`0`: the additive section
{lean}`ℤ_[ℓ] → Additive zHat` of {lean}`zHat.component ℓ` ({forward}`zHat.component_ofPadicInt`),
with vanishing components at the other primes ({forward}`zHat.component_ofPadicInt_of_ne`), given by
the product decomposition ({forward}`zHat.ofPadicInt_apply`). It is continuous
({forward}`zHat.continuous_ofPadicInt`). -/
noncomputable def ofPadicInt : ℤ_[ℓ] →+ Additive zHat.{u} :=
  ringEquivPiPadicInt.symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun ℓ' : Nat.Primes ↦ ℤ_[ℓ']) ⟨ℓ, Fact.out⟩)

/-- Under the product decomposition, {lean}`zHat.ofPadicInt ℓ t` is the family with {lean}`t` at
{lean}`ℓ` and $`0` elsewhere. -/
theorem ofPadicInt_apply (t : ℤ_[ℓ]) :
    ofPadicInt.{u} ℓ t = ringEquivPiPadicInt.symm (Pi.single ⟨ℓ, Fact.out⟩ t) :=
  (rfl)

/-- The {lean}`ℓ`-adic component of {lean}`zHat.ofPadicInt ℓ t` is {lean}`t`. -/
@[simp]
theorem component_ofPadicInt (t : ℤ_[ℓ]) : component ℓ (ofPadicInt.{u} ℓ t) = t := by
  rw [ofPadicInt_apply]
  exact (component_ringEquivPiPadicInt_symm _ ⟨ℓ, Fact.out⟩).trans (Pi.single_eq_same _ _)

/-- The components of {lean}`zHat.ofPadicInt ℓ t` at the other primes vanish. -/
@[simp]
theorem component_ofPadicInt_of_ne {ℓ' : ℕ} [Fact ℓ'.Prime] (h : ℓ' ≠ ℓ) (t : ℤ_[ℓ]) :
    component ℓ' (ofPadicInt.{u} ℓ t) = 0 := by
  rw [ofPadicInt_apply]
  exact (component_ringEquivPiPadicInt_symm _ ⟨ℓ', Fact.out⟩).trans
    (Pi.single_eq_of_ne (ι := Nat.Primes) (fun h' ↦ h (Subtype.mk_eq_mk.mp h')) _)

/-- The inclusion of the {lean}`ℓ`-adic factor is continuous. -/
theorem continuous_ofPadicInt : Continuous (ofPadicInt.{u} ℓ) :=
  continuous_ringEquivPiPadicInt_symm.comp
    (continuous_single (A := fun ℓ' : Nat.Primes ↦ ℤ_[ℓ']) ⟨ℓ, Fact.out⟩)

/-- *The idempotent of the {lean}`ℓ`-adic factor.* {lean}`zHat.idem ℓ`, written
$`\omega_{\mathcal{l}}`, is the profinite integer with {lean}`ℓ`-adic component $`1` and all other
components $`0` ({forward}`zHat.component_idem`). -/
noncomputable def idem : Additive zHat.{u} :=
  ringEquivPiPadicInt.symm (Pi.single (⟨ℓ, Fact.out⟩ : Nat.Primes) 1)

/-- Under the product decomposition, $`\omega_{\mathcal{l}}` is the family with $`1` at {lean}`ℓ`
and $`0` elsewhere. -/
@[simp]
theorem ringEquivPiPadicInt_idem :
    ringEquivPiPadicInt (idem.{u} ℓ) = (Pi.single ⟨ℓ, Fact.out⟩ 1 : ∀ ℓ : Nat.Primes, ℤ_[ℓ]) :=
  RingEquiv.apply_symm_apply _ _

/-- $`\omega_{\mathcal{l}}` is the image of $`1` under the inclusion of the {lean}`ℓ`-adic factor.
-/
@[simp]
theorem ofPadicInt_one : ofPadicInt.{u} ℓ 1 = idem ℓ := by
  rw [ofPadicInt_apply, idem]

/-- The {lean}`ℓ`-adic component of $`\omega_{\mathcal{l}}` is $`1`. -/
@[simp]
theorem component_idem_self : component ℓ (idem.{u} ℓ) = 1 :=
  component_ofPadicInt ℓ 1

/-- The components of $`\omega_{\mathcal{l}}` at the other primes vanish. -/
@[simp]
theorem component_idem_of_ne {ℓ' : ℕ} [Fact ℓ'.Prime] (h : ℓ' ≠ ℓ) :
    component ℓ' (idem.{u} ℓ) = 0 := by
  rw [← ofPadicInt_one]
  exact component_ofPadicInt_of_ne ℓ h 1

/-- *The components of $`\omega_{\mathcal{l}}`*: $`1` at {lean}`ℓ` and $`0` at every other prime. -/
theorem component_idem (ℓ' : ℕ) [Fact ℓ'.Prime] :
    component ℓ' (idem.{u} ℓ) = if ℓ' = ℓ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact component_idem_self ℓ'
  · exact component_idem_of_ne ℓ h

/-- $`\omega_{\mathcal{l}}` is idempotent. -/
theorem isIdempotentElem_idem : IsIdempotentElem (idem.{u} ℓ) :=
  ext_of_component fun p _ ↦ by
    rw [map_mul, component_idem]
    split_ifs <;> simp

/-- $`\omega_{\mathcal{l}} \cdot \omega_{\mathcal{l}} = \omega_{\mathcal{l}}`: the idempotence of
$`\omega_{\mathcal{l}}` as a rewrite rule. -/
@[simp]
theorem idem_mul_idem : idem.{u} ℓ * idem ℓ = idem ℓ :=
  (isIdempotentElem_idem ℓ).eq

/-- The idempotents of distinct primes are orthogonal. -/
@[simp]
theorem idem_mul_idem_of_ne {ℓ' : ℕ} [Fact ℓ'.Prime] (h : ℓ ≠ ℓ') :
    idem.{u} ℓ * idem ℓ' = 0 :=
  ext_of_component fun p _ ↦ by
    rw [map_mul, map_zero]
    by_cases hp : p = ℓ
    · subst hp
      rw [component_idem_self, component_idem_of_ne ℓ' h, mul_zero]
    · rw [component_idem_of_ne ℓ hp, zero_mul]

/-- Multiplication by $`\omega_{\mathcal{l}}` keeps the {lean}`ℓ`-adic component. -/
theorem component_idem_mul (a : Additive zHat.{u}) :
    component ℓ (idem ℓ * a) = component ℓ a := by
  rw [map_mul, component_idem_self, one_mul]

/-- Multiplication by $`\omega_{\mathcal{l}}` kills every other component. -/
theorem component_idem_mul_of_ne {ℓ' : ℕ} [Fact ℓ'.Prime] (h : ℓ' ≠ ℓ)
    (a : Additive zHat.{u}) : component ℓ' (idem ℓ * a) = 0 := by
  rw [map_mul, component_idem_of_ne ℓ h, zero_mul]

/-- *$`\omega_{\mathcal{l}} \cdot a = a` exactly when every component of {lean}`a` other than the
{lean}`ℓ`-adic one vanishes.* -/
theorem idem_mul_eq_self_iff (a : Additive zHat.{u}) :
    idem ℓ * a = a ↔ ∀ (ℓ' : ℕ) [Fact ℓ'.Prime], ℓ' ≠ ℓ → component ℓ' a = 0 := by
  refine ⟨fun h ℓ' _ hne ↦ ?_, fun h ↦ ext_of_component fun p _ ↦ ?_⟩
  · rw [← h, component_idem_mul_of_ne ℓ hne]
  · by_cases hp : p = ℓ
    · subst hp
      exact component_idem_mul p a
    · rw [component_idem_mul_of_ne ℓ hp, h p hp]

/-- *Reduction of $`\omega_{\mathcal{l}}` modulo a power of {lean}`ℓ`.* $`\omega_{\mathcal{l}}`
reduces to $`1` modulo every {lean}`n` dividing a power of {lean}`ℓ`, in particular modulo every
$`\mathcal{l}^k`. -/
theorem toZMod_idem_of_dvd_pow {n : ℕ+} {k : ℕ} (h : (n : ℕ) ∣ ℓ ^ k) :
    toZMod n (idem.{u} ℓ) = 1 := by
  rw [← cast_toZMod (n := ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k⟩) h, ← toZModPow_component,
    component_idem_self, map_one]
  exact ZMod.cast_one h

/-- *Reduction of $`\omega_{\mathcal{l}}` modulo a level prime to {lean}`ℓ`.*
$`\omega_{\mathcal{l}}` reduces to $`0` modulo every {lean}`n` not divisible by {lean}`ℓ`. -/
theorem toZMod_idem_of_not_dvd {n : ℕ+} (h : ¬ ℓ ∣ n) : toZMod n (idem.{u} ℓ) = 0 := by
  -- Modulo every prime power `p ^ k` dividing `n` the reduction is that of the `p`-adic component
  -- of `ω_ℓ`, which vanishes because `p ≠ ℓ`.
  refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ ?_
  have := Fact.mk hp
  rw [cast_toZMod_eq_toZModPow_component n hpk, ZMod.cast_zero, component_idem_of_ne, map_zero]
  rintro rfl
  exact h ((dvd_pow_self p hk).trans hpk)

/-- $`\omega_{\mathcal{l}}` is not zero: its {lean}`ℓ`-adic component is $`1`. -/
theorem idem_ne_zero : idem.{u} ℓ ≠ 0 := fun h ↦
  zero_ne_one <| by rw [← component_idem_self.{u} ℓ, h, map_zero]

/-- $`\omega_{\mathcal{l}}` is not one: its components at the other primes vanish. -/
theorem idem_ne_one : idem.{u} ℓ ≠ 1 := fun h ↦ by
  -- A prime other than `ℓ` sees the difference.
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (ℓ + 1)
  have := Fact.mk hpp
  exact one_ne_zero <| by rw [← component_idem_of_ne ℓ (Nat.lt_of_succ_le hp).ne', h, map_one]

/-- The prime idempotent $`\omega_{\mathcal{l}}` is unequal to every integer in the profinite
integers. -/
theorem idem_ne_intCast (n : ℤ) : idem.{u} ℓ ≠ n := by
  intro h
  rcases isIdempotentElem_intCast_iff.mp (h ▸ isIdempotentElem_idem ℓ) with rfl | rfl
  · exact idem_ne_zero ℓ (by simpa using h)
  · exact idem_ne_one ℓ (by simpa using h)

/-- *The integers are a proper subgroup of the profinite integers*: the canonical homomorphism
$`\mathbb{Z} \to \hat{\mathbb{Z}}` is not surjective, since $`\omega_2` is not an integer. -/
theorem not_surjective_ofInt : ¬ Function.Surjective (ofInt : Multiplicative ℤ →* zHat.{u}) :=
  fun h ↦ by
    obtain ⟨z, hz⟩ := h (idem.{u} 2).toMul
    exact idem_ne_intCast 2 z.toAdd (by rw [← ofMul_ofInt, hz, ofMul_toMul])

/-- *The profinite integers are not a domain*: $`\omega_2 \cdot (1 - \omega_2) = 0` with both
factors nonzero. -/
theorem not_isDomain : ¬ IsDomain (Additive zHat.{u}) := fun _ ↦ by
  have h : idem.{u} 2 * (1 - idem 2) = 0 := by
    rw [mul_sub, mul_one, idem_mul_idem, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact idem_ne_zero 2 h
  · exact idem_ne_one 2 (sub_eq_zero.mp h).symm

end Idempotents

/-- The finite sums of the prime idempotents tend to $`1` as the finite set of primes grows. -/
theorem tendsto_sum_idem :
    Filter.Tendsto (fun s : Finset Nat.Primes ↦ ∑ p ∈ s, idem.{u} p)
      Filter.atTop (nhds 1) := by
  classical
  have h : Filter.Tendsto
      (fun s : Finset Nat.Primes ↦ ringEquivPiPadicInt (∑ p ∈ s, idem.{u} p))
      Filter.atTop (nhds 1) := by
    refine tendsto_pi_nhds.mpr fun p ↦ ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop ({p} : Finset Nat.Primes)] with s hs
    have hp : p ∈ s := hs (Finset.mem_singleton_self p)
    simp only [ringEquivPiPadicInt_apply, map_sum, component_idem]
    simp_rw [Nat.Primes.coe_nat_inj]
    simp [hp]
  simpa only [Function.comp_def, RingEquiv.symm_apply_apply, map_one] using
    continuous_ringEquivPiPadicInt_symm.{u}.continuousAt.tendsto.comp h

end zHat

end TauCeti
