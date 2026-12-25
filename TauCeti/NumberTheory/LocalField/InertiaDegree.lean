/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
public import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.Algebra.Group.Pow
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue degree of an extension of local fields, and $`e \cdot f = [L : K]`

Let $`L/K` be an extension of nonarchimedean local fields whose valuations are compatible, in the
sense of {name}`ValuativeExtension` for $`K` and $`L`. This file defines the residue degree

{forward}`TauCeti.inertiaDegree` $`K\ L \in \mathbb{N}`

as the degree of $`\mathcal{k}[L]` over $`\mathcal{k}[K]`, the second of the two invariants attached
to such an extension, and proves the fundamental identity $`e \cdot f = [L : K]` relating them to
the degree.

The identity is Mathlib's {name}`Ideal.sum_ramification_inertia_eq_finrank` for $`\mathcal{O}[L]`
over $`\mathcal{O}[K]`, read through three facts: $`\mathcal{m}[L]` is the only prime of
$`\mathcal{O}[L]` above $`\mathcal{m}[K]`, by {name}`IsLocalRing.primesOver_eq`, so the sum has a
single term; $`\mathcal{O}[L]` is a finite free $`\mathcal{O}[K]`-module of rank $`[L : K]`, by
{name}`TauCeti.finrank_integerRing`; and the two intrinsic invariants of $`L/K` are the
ideal-theoretic invariants of $`\mathcal{m}[L]` over $`\mathcal{O}[K]`. Those comparisons,
{name (full := TauCeti.ramificationIndex_eq_ramificationIdx)}`ramificationIndex_eq_ramificationIdx`
and {forward (full := TauCeti.inertiaDegree_eq_inertiaDeg)}`inertiaDegree_eq_inertiaDeg`, are stated
separately: they are what lets Dedekind-level results about
$`\mathcal{O}[K] \subseteq \mathcal{O}[L]` be used on the valuation-theoretic side, and conversely.

## Main definitions

* {forward}`TauCeti.inertiaDegree`: the residue degree $`f(L/K)` of an extension of nonarchimedean
  local fields.

## Main results

* {forward}`TauCeti.primesOver_maximalIdeal_eq_singleton`: $`\mathcal{m}[L]` is the unique prime of
  $`\mathcal{O}[L]` above $`\mathcal{m}[K]`.
* {forward}`TauCeti.inertiaDegree_eq_of_algEquiv`,
  {forward}`TauCeti.ramificationIndex_eq_of_algEquiv`,
  {forward}`TauCeti.wildRamificationExponent_eq_of_algEquiv`, and
  {forward}`TauCeti.tameRamificationIndex_eq_of_algEquiv`: residue degree, ramification index, wild
  ramification exponent, and tame index are invariant under $`K`-algebra equivalence;
  {forward}`TauCeti.inertiaDegree_eq_of_vle_iff` and
  {forward}`TauCeti.ramificationIndex_eq_of_vle_iff` extend this invariance to ring equivalences
  over a valuation-preserving base isomorphism.
* {forward}`TauCeti.inertiaDegree_eq_inertiaDeg`: the intrinsic residue degree agrees with
  {name}`Ideal.inertiaDeg` of $`\mathcal{m}[L]` over $`\mathcal{O}[K]`.
* {forward}`TauCeti.ramificationIndex_mul_inertiaDegree`: the fundamental identity
  $`e \cdot f = [L : K]`.
* {forward}`TauCeti.dvd_finrank_of_normalizedValuation_pow_eq`: if $`\alpha` has valuation $`a / q`
  in lowest terms for the valuation of $`L` extending $`v_K`, then $`q \mid [L : K]`.
* {forward}`TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one`: total ramification is equivalent to
  residue degree one; {forward}`TauCeti.IsTotallyRamified.inertiaDegree_eq_one` is the forward
  direction.
* {forward}`TauCeti.isTotallyRamified_iff_surjective_algebraMap_residueField`: total ramification is
  equivalent to surjectivity of the residue-field map.
* {forward}`TauCeti.inertiaDegree_tower`: multiplicativity $`f(M/K) = f(L/K) \cdot f(M/L)` in a
  tower.
* {forward}`TauCeti.natCard_residueField` and {forward}`TauCeti.natCard_residueField_eq_of_vle_iff`:
  $`\#\mathcal{k}[L] = \#\mathcal{k}[K]^{f(L/K)}`, and valuation-preserving ring equivalences
  preserve $`\#\mathcal{k}[F]`.
* {forward}`TauCeti.pow_natCard_residueField_pow_eq_self`: a root of $`X^{q^g} - X` is a root of
  $`X^{(q^f)^g} - X`, where $`q = \#\mathcal{k}[K]` and $`f = f(L/K)`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter I, §4.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §6.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

variable (K L) in
/-- The residue degree $`f(L/K)` of an extension of nonarchimedean local fields with compatible
valuations: the degree of the residue field of {lean}`L` over the residue field of {lean}`K`. -/
def inertiaDegree : ℕ := Module.finrank 𝓀[K] 𝓀[L]

variable (K L) in
/-- The defining formula of {name}`inertiaDegree`: the degree of the residue extension. -/
theorem inertiaDegree_def : inertiaDegree K L = Module.finrank 𝓀[K] 𝓀[L] := (rfl)

/-- The residue degree is positive. -/
theorem inertiaDegree_pos : 0 < inertiaDegree K L := Module.finrank_pos

variable (K L) in
/-- *The characteristic property of the residue degree*: the residue field of {lean}`L` has
$`\#\mathcal{k}[K]^{f(L/K)}` elements. The residue fields of nonarchimedean local fields are finite,
so both cardinalities here are genuine. -/
theorem natCard_residueField : Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ inertiaDegree K L :=
  Module.natCard_eq_pow_finrank

/-- A valuation-preserving ring isomorphism of valued fields identifies their residue-field
cardinalities. -/
theorem natCard_residueField_eq_of_vle_iff {F F' : Type*}
    [Field F] [ValuativeRel F] [Field F'] [ValuativeRel F']
    (e : F ≃+* F') (he : ∀ a b : F, e a ≤ᵥ e b ↔ a ≤ᵥ b) :
    Nat.card 𝓀[F] = Nat.card 𝓀[F'] := by
  have hmem (a : F) : a ∈ 𝒪[F] ↔ e a ∈ 𝒪[F'] := by
    simp only [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
    rw [← map_one e, he]
  exact Nat.card_congr (ResidueField.mapEquiv (e.restrict 𝒪[F] 𝒪[F'] hmem)).toEquiv

/-- *Transport of the residue degree along a valuation-preserving ring isomorphism.* Given ring
equivalences {lean}`e : K ≃+* K'` and {lean}`eL : L ≃+* L'` commuting with {name}`algebraMap` such
that {lean}`e` preserves {lean}`(· ≤ᵥ · : K → K → Prop)`, the extensions $`L/K` and $`L'/K'` have
the same residue degree. -/
theorem inertiaDegree_eq_of_vle_iff {K' L' : Type*}
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
    [Algebra K' L'] [ValuativeExtension K' L']
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    inertiaDegree K L = inertiaDegree K' L' := by
  have := finite_of_valuativeExtension K L
  have hvle (x y : L) : eL x ≤ᵥ eL y ↔ x ≤ᵥ y :=
    eL.toRingHom.map_vle_map_iff_of_vle_iff e.toRingHom he heL x y
  refine Nat.pow_right_injective (Finite.one_lt_card (α := 𝓀[K])) ?_
  dsimp only
  rw [← natCard_residueField K L, natCard_residueField_eq_of_vle_iff eL hvle,
    natCard_residueField K' L', ← natCard_residueField_eq_of_vle_iff e he]

variable (K L) in
/-- The residue degree is unchanged by an equivalence of extensions over the base field. -/
theorem inertiaDegree_eq_of_algEquiv (M : Type*) [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M]
    [ValuativeExtension K M] (e : L ≃ₐ[K] M) :
    inertiaDegree K L = inertiaDegree K M :=
  inertiaDegree_eq_of_vle_iff (RingEquiv.refl K) (fun _ _ ↦ Iff.rfl) e.toRingEquiv
    (fun c ↦ by simp [e.commutes])

/-- A root of $`X^{q^g} - X` is a root of $`X^{(q^f)^g} - X`, where $`q` and $`q^f` are the
cardinalities of the residue fields of {lean}`K` and {lean}`L`. -/
theorem pow_natCard_residueField_pow_eq_self {R : Type*} [Monoid R] {z : R} {g : ℕ}
    (hz : z ^ Nat.card 𝓀[K] ^ g = z) : z ^ Nat.card 𝓀[L] ^ g = z := by
  rw [natCard_residueField K L, ← pow_mul, mul_comm, pow_mul]
  exact pow_pow_eq_self hz _

variable (K L) in
/-- *The residue degree is the ideal-theoretic inertia degree* of $`\mathcal{m}[L]` over
$`\mathcal{O}[K]`. -/
theorem inertiaDegree_eq_inertiaDeg :
    inertiaDegree K L = 𝓂[L].inertiaDeg 𝒪[K] :=
  (Ideal.inertiaDeg_eq_of_isMaximal 𝓂[K] 𝓂[L]).symm

variable (K L) in
/-- The maximal ideal of $`\mathcal{O}[L]` is the unique prime above the maximal ideal of
$`\mathcal{O}[K]`. -/
theorem primesOver_maximalIdeal_eq_singleton : Ideal.primesOver 𝓂[K] 𝒪[L] = {𝓂[L]} :=
  IsLocalRing.primesOver_eq 𝒪[L] (IsDiscreteValuationRing.not_a_field 𝒪[K])

variable (K L) in
/-- *The fundamental identity* $`e(L/K) \cdot f(L/K) = [L : K]` for an extension of nonarchimedean
local fields with compatible valuations. -/
theorem ramificationIndex_mul_inertiaDegree :
    ramificationIndex K L * inertiaDegree K L = Module.finrank K L := by
  have hs := primesOver_maximalIdeal_eq_singleton K L
  have hmem : 𝓂[L] ∈ Ideal.primesOver 𝓂[K] 𝒪[L] := by rw [hs]; exact Set.mem_singleton _
  -- The sum below is indexed by the primes above `𝓂[K]`, a singleton; any `Fintype` will do.
  let : Fintype ↥(Ideal.primesOver 𝓂[K] 𝒪[L]) := by rw [hs]; infer_instance
  rw [ramificationIndex_eq_ramificationIdx, inertiaDegree_eq_inertiaDeg, ← finrank_integerRing K L,
    ← Ideal.sum_ramification_inertia_eq_finrank 𝓂[K] 𝒪[L]]
  symm
  refine Fintype.sum_eq_single (⟨𝓂[L], hmem⟩ : ↥(Ideal.primesOver 𝓂[K] 𝒪[L])) fun q hq ↦ ?_
  exact absurd (Subtype.ext (by simpa [hs] using q.property)) hq

/-- *Transport of the ramification index along a valuation-preserving ring isomorphism.* Given ring
equivalences {lean}`e : K ≃+* K'` and {lean}`eL : L ≃+* L'` commuting with {name}`algebraMap` such
that {lean}`e` preserves {lean}`(· ≤ᵥ · : K → K → Prop)`, the extensions $`L/K` and $`L'/K'` have
the same ramification index.
-/
theorem ramificationIndex_eq_of_vle_iff {K' L' : Type*}
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
    [Algebra K' L'] [ValuativeExtension K' L']
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    ramificationIndex K L = ramificationIndex K' L' := by
  apply Nat.eq_of_mul_eq_mul_right (inertiaDegree_pos (K := K) (L := L))
  rw [ramificationIndex_mul_inertiaDegree K L, inertiaDegree_eq_of_vle_iff e he eL heL,
    ramificationIndex_mul_inertiaDegree K' L']
  exact Algebra.finrank_eq_of_equiv_equiv e eL (RingHom.ext fun c ↦ (heL c).symm)

variable (K L) in
/-- The ramification index is unchanged by an equivalence of extensions over the base field. -/
theorem ramificationIndex_eq_of_algEquiv (M : Type*) [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M]
    [ValuativeExtension K M] (e : L ≃ₐ[K] M) :
    ramificationIndex K L = ramificationIndex K M :=
  ramificationIndex_eq_of_vle_iff (RingEquiv.refl K) (fun _ _ ↦ Iff.rfl) e.toRingEquiv
    (fun c ↦ by simp [e.commutes])

variable (K L) in
/-- The wild ramification exponent is an invariant of the extension up to algebra equivalence. -/
theorem wildRamificationExponent_eq_of_algEquiv (M : Type*) [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M]
    [ValuativeExtension K M] (e : L ≃ₐ[K] M) :
    wildRamificationExponent K L = wildRamificationExponent K M := by
  simp only [wildRamificationExponent_def, ramificationIndex_eq_of_algEquiv K L M e]

variable (K L) in
/-- The tame ramification index is an invariant of the extension up to algebra equivalence. -/
theorem tameRamificationIndex_eq_of_algEquiv (M : Type*) [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M]
    [ValuativeExtension K M] (e : L ≃ₐ[K] M) :
    tameRamificationIndex K L = tameRamificationIndex K M := by
  simp only [tameRamificationIndex_eq_ordCompl, ramificationIndex_eq_of_algEquiv K L M e]

/-- *Denominators of base-normalised valuations divide the degree.* If {lean}`α` has valuation
$`v_K(x) / q`, in lowest terms, for the valuation of {lean}`L` extending $`v_K`, then
$`q \mid [L : K]`: it divides $`e(L/K)`, which divides $`e(L/K) \cdot f(L/K) = [L : K]`. -/
theorem dvd_finrank_of_normalizedValuation_pow_eq {α : Lˣ} {x : Kˣ} {q : ℕ}
    (hcop : (normalizedValuation K x).toAdd.natAbs.Coprime q)
    (h : normalizedValuation L α ^ q =
      normalizedValuation L (Units.map (algebraMap K L : K →* L) x)) :
    q ∣ Module.finrank K L :=
  (dvd_ramificationIndex_of_normalizedValuation_pow_eq hcop h).trans
    ⟨_, (ramificationIndex_mul_inertiaDegree K L).symm⟩

variable (K L) in
/-- A finite extension of nonarchimedean local fields is totally ramified if and only if its
residue degree is one. -/
theorem isTotallyRamified_iff_inertiaDegree_eq_one :
    IsTotallyRamified K L ↔ inertiaDegree K L = 1 := by
  let _ : Module.Finite K L := finite_of_valuativeExtension K L
  constructor
  · intro h
    have hef := ramificationIndex_mul_inertiaDegree (K := K) (L := L)
    rw [(isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp h] at hef
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (by simpa using hef)
  · intro hf
    rw [isTotallyRamified_iff_ramificationIndex_eq_finrank, ← ramificationIndex_mul_inertiaDegree,
      hf, mul_one]

/-- A totally ramified extension of nonarchimedean local fields has residue degree one. -/
@[simp]
theorem IsTotallyRamified.inertiaDegree_eq_one (h : IsTotallyRamified K L) :
    inertiaDegree K L = 1 :=
  (isTotallyRamified_iff_inertiaDegree_eq_one K L).mp h

variable (K L) in
/-- A finite extension of nonarchimedean local fields is totally ramified if and only if every
residue class of {lean}`L` comes from {lean}`K`. -/
theorem isTotallyRamified_iff_surjective_algebraMap_residueField :
    IsTotallyRamified K L ↔ Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) := by
  rw [isTotallyRamified_iff_inertiaDegree_eq_one, inertiaDegree_def,
    ← Subalgebra.bot_eq_top_iff_finrank_eq_one, Algebra.surjective_algebraMap_iff, eq_comm]

variable (K L) in
/-- *Multiplicativity of the residue degree in a tower* $`M/L/K`: $`f(M/K) = f(L/K) \cdot f(M/L)`.

The compatibility of {lean}`M` over {lean}`K` is a hypothesis rather than a consequence of the two
steps because $`f(M/K)` is the degree of the residue extension $`\mathcal{k}[M] / \mathcal{k}[K]`,
which that compatibility is what produces. -/
theorem inertiaDegree_tower (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [ValuativeExtension L M] [ValuativeExtension K M] :
    inertiaDegree K M = inertiaDegree K L * inertiaDegree L M := by
  have := finite_of_valuativeExtension K L
  have := finite_of_valuativeExtension L M
  have key : ramificationIndex K M * inertiaDegree K M =
      ramificationIndex K M * (inertiaDegree K L * inertiaDegree L M) :=
    calc ramificationIndex K M * inertiaDegree K M
        = Module.finrank K L * Module.finrank L M := by
          rw [ramificationIndex_mul_inertiaDegree, Module.finrank_mul_finrank]
      _ = ramificationIndex K L * inertiaDegree K L *
            (ramificationIndex L M * inertiaDegree L M) := by
          rw [ramificationIndex_mul_inertiaDegree, ramificationIndex_mul_inertiaDegree]
      _ = ramificationIndex K M * (inertiaDegree K L * inertiaDegree L M) := by
          rw [ramificationIndex_tower (K := K) (L := L) M]; ring
  exact Nat.eq_of_mul_eq_mul_left ramificationIndex_pos key

end TauCeti
