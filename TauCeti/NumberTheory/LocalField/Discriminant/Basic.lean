/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Different.Basic
public import TauCeti.NumberTheory.LocalField.Different.AlgEquiv
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic
import TauCeti.NumberTheory.LocalField.Different.Monogenic
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.RingTheory.DedekindDomain.Different.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The local discriminant of an extension of local fields

The different $`\mathfrak{d}(L/K)` of Mathlib is an ideal of $`\mathcal{O}[L]`, the ring of integers
of the _upper_ field of an extension $`L/K` of nonarchimedean local fields. The discriminant
$`\mathfrak{l}(L/K)` of the same extension is an ideal of the _base_ ring $`\mathcal{O}[K]`: it is
the norm image $`N_{L/K}(\mathfrak{d}(L/K))`, which is Tau Ceti's
$`\operatorname{relDiscr}(\mathcal{O}[K], \mathcal{O}[L])`, the relative discriminant of the two
rings of integers, and is built from Mathlib's ideal norm {name}`Ideal.relNorm`. The two ideals live
in different rings and are not to be conflated: {name}`TauCeti.differentExponent` reads the exponent
of $`\mathfrak{d}(L/K)` in the maximal ideal of $`\mathcal{O}[L]`, and this file adds
{forward}`TauCeti.discriminantExponent` of $`K` and $`L`, for $`L/K` separable, the exponent
$`\delta(L/K)` of the maximal ideal of $`\mathcal{O}[K]` in $`\mathfrak{l}(L/K)`.

{forward}`TauCeti.discriminantExponent` is read for $`L/K` separable. The trace form of an
inseparable extension is degenerate, so the different ideal, and with it the discriminant ideal, is
the zero ideal, and
$`\operatorname{multiplicity}(\mathcal{m}, (\bot : \operatorname{Ideal}(\mathcal{O}[K]))) = 0`
whatever the maximal ideal: an $`\mathbb{N}`-valued order of vanishing would there be $`0` for every
power of the maximal ideal. The definition and the results below therefore carry the instance
hypothesis {name}`Algebra.IsSeparable` for $`K` and $`L`.

A norm multiplies valuations by the residue degree, by
{name}`TauCeti.toAdd_normalizedValuation_norm`, so
$`\operatorname{relNorm}_{\mathcal{O}[K]}(\mathcal{m}[L])` is $`\mathcal{m}[K]^f(L/K)`
({name}`TauCeti.relNorm_maximalIdeal_eq_maximalIdeal_pow`). The discriminant ideal is then
$`\mathfrak{l}(L/K) = \mathcal{m}[K]^{\delta}(L/K)`, the ideal form of the product formula
$`\delta(L/K) = f(L/K) \cdot d(L/K)`
({forward}`TauCeti.discriminantExponent_eq_inertiaDegree_mul_differentExponent`). Since for $`L/K`
separable {name}`TauCeti.differentExponent` is $`0` exactly for unramified extensions, the
discriminant inherits the unramified criterion and the bound
$`f(L/K) \cdot (e(L/K) - 1) \le \delta(L/K)`.

## Main definitions

* {forward}`TauCeti.discriminantIdeal`: the local discriminant ideal
  $`\mathfrak{l}(L/K) = N_{L/K}(\mathfrak{d}(L/K))`, the relative discriminant
  $`\operatorname{relDiscr}(\mathcal{O}[K], \mathcal{O}[L])` of the two rings of integers.
* {forward}`TauCeti.discriminantExponent`: the local discriminant exponent $`\delta(L/K)` of a
  separable extension, the multiplicity of $`\mathcal{m}[K]` in $`\mathfrak{l}(L/K)`.

## Main results

* {forward}`TauCeti.discriminantIdeal_def`, {forward}`TauCeti.discriminantExponent_def`: the
  defining formulas.
* {forward}`TauCeti.discriminantIdeal_eq_of_algEquiv` and
  {forward}`TauCeti.discriminantExponent_eq_of_algEquiv`: invariance under equivalence of finite
  extensions over the base field.
* {forward}`TauCeti.discriminantExponent_eq_inertiaDegree_mul_differentExponent`: the product
  formula $`\delta(L/K) = f(L/K) \cdot d(L/K)`.
* {forward}`TauCeti.discriminantIdeal_eq_maximalIdeal_pow`:
  $`\mathfrak{l}(L/K) = \mathcal{m}[K]^{\delta}(L/K)`.
* {forward}`TauCeti.addVal_discr_eq_discriminantExponent` and
  {forward}`TauCeti.span_discr_eq_discriminantIdeal`: the discriminant of an $`\mathcal{O}[K]`-basis
  of $`\mathcal{O}[L]` has valuation $`\delta(L/K)` and generates $`\mathfrak{l}(L/K)`.
* {forward}`TauCeti.IsTotallyRamified.addVal_aeval_derivative_minpoly_eq_discriminantExponent`:
  the derivative of a uniformizer's minimal polynomial has order $`\delta(L/K)` in a totally
  ramified extension.
* {forward}`TauCeti.pow_dvd_discriminantIdeal_iff_le_discriminantExponent`: the characteristic
  property, $`\mathcal{m}[K]^n \mid \mathfrak{l}(L/K) \leftrightarrow n \le \delta(L/K)`.
* {forward}`TauCeti.discriminantIdeal_eq_top_iff` and
  {forward}`TauCeti.discriminantExponent_eq_zero_iff`: the discriminant is trivial exactly when the
  extension is unramified.
* {forward}`TauCeti.inertiaDegree_mul_ramificationIndex_sub_one_le_discriminantExponent`: the local
  discriminant bound, $`f(L/K) \cdot (e(L/K) - 1) \le \delta(L/K)`.
* {forward}`TauCeti.ramificationIndex_sub_one_le_discriminantExponent`: the residue-degree-free form
  of that bound, $`e(L/K) - 1 \le \delta(L/K)`.
* {forward}`TauCeti.discriminantExponent_eq_inertiaDegree_mul_ramificationIndex_sub_one_iff`: the
  tame value of the discriminant exponent.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter III, §6, Proposition 13.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §8.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- The local discriminant ideal $`\mathfrak{l}(L/K) = N_{L/K}(\mathfrak{d}(L/K))` of an extension
$`L/K` of nonarchimedean local fields: the norm image of the different ideal, an ideal of the base
ring $`\mathcal{O}[K]`. It is not the different ideal $`\mathfrak{d}(L/K)`, which is an ideal of
$`\mathcal{O}[L]`.

It is the relative discriminant {lean}`relDiscr 𝒪[K] 𝒪[L]` of the two rings of integers, the same
carrier for any finite extension of Dedekind domains, named here for the local field extension. -/
noncomputable def discriminantIdeal : Ideal 𝒪[K] :=
  relDiscr 𝒪[K] 𝒪[L]

/-- The defining formula of the local discriminant ideal: the relative norm of the different
ideal, in the form of {name}`TauCeti.relDiscr_def`. -/
theorem discriminantIdeal_def :
    discriminantIdeal K L = Ideal.relNorm 𝒪[K] (differentIdeal 𝒪[K] 𝒪[L]) := by
  rw [discriminantIdeal, relDiscr_def]

variable [Algebra.IsSeparable K L]

/-- The local discriminant ideal is the $`f(L/K) \cdot d(L/K)`-th power of the maximal ideal of the
base ring, the form in which the norm image of the different is computed before the discriminant
exponent is read off it. -/
private theorem discriminantIdeal_eq_maximalIdeal_pow_mul :
    discriminantIdeal K L = 𝓂[K] ^ (inertiaDegree K L * differentExponent K L) := by
  rw [discriminantIdeal_def, differentIdeal_eq_maximalIdeal_pow (K := K) (L := L),
    map_pow, relNorm_maximalIdeal_eq_maximalIdeal_pow (K := K) (L := L), pow_mul]

/-- The local discriminant ideal of a separable extension of local fields is nonzero, being the
norm of the nonzero different ideal: the norm of an ideal of a Dedekind domain is zero only for the
zero ideal, by {name}`Ideal.relNorm_eq_bot_iff`. -/
theorem discriminantIdeal_ne_bot : discriminantIdeal K L ≠ ⊥ := by
  intro h
  rw [discriminantIdeal_def] at h
  exact differentIdeal_ne_bot (Ideal.relNorm_eq_bot_iff.mp h)

/-- The order of vanishing of the discriminant ideal of a separable extension at the maximal ideal
of the base ring is finite: the maximal ideal of $`\mathcal{O}[K]` is a prime ideal and the
discriminant ideal is nonzero, by {name}`discriminantIdeal_ne_bot`. -/
private theorem discriminantIdeal_finiteMultiplicity :
    FiniteMultiplicity 𝓂[K] (discriminantIdeal K L) :=
  FiniteMultiplicity.of_prime_left
    (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field 𝒪[K]) inferInstance)
    (discriminantIdeal_ne_bot (K := K) (L := L))

-- The parameters of `discriminantExponent` are spelled out rather than taken from the enclosing
-- `variable`s, so that the separability instance is an argument of the definition itself and
-- `discriminantExponent` cannot be formed at all for an inseparable extension.
/--
The local discriminant exponent $`\delta(L/K)` of a separable extension $`L/K` of nonarchimedean
local fields: the order of vanishing of the discriminant ideal {lean}`discriminantIdeal K L` at the
maximal ideal of $`\mathcal{O}[K]`, the largest $`n` with
$`\mathcal{m}[K]^n \mid \mathfrak{l}(L/K)`.

The separability hypothesis belongs to the definition and not only to the theorems below. The trace
form of an inseparable extension is degenerate, so the different ideal and with it
$`\mathfrak{l}(L/K)` is the zero ideal, and the multiplicity of a maximal ideal in the zero ideal is
$`0` whatever that maximal ideal is: an $`\mathbb{N}`-valued order of vanishing of
$`\mathfrak{l}(L/K)` would then be $`0` for every power of the maximal ideal and carry no
information. -/
def discriminantExponent (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsSeparable K L] : ℕ := by
  classical
  exact Nat.find (discriminantIdeal_finiteMultiplicity (K := K) (L := L))

/-- The defining formula of {name}`discriminantExponent`: the order of vanishing of the discriminant
ideal at the maximal ideal of the base ring is its multiplicity. -/
theorem discriminantExponent_def :
    discriminantExponent K L = multiplicity 𝓂[K] (discriminantIdeal K L) := by
  classical
  have hf : FiniteMultiplicity 𝓂[K] (discriminantIdeal K L) :=
    discriminantIdeal_finiteMultiplicity (K := K) (L := L)
  have h : emultiplicity 𝓂[K] (discriminantIdeal K L) = (Nat.find hf : ℕ∞) := by
    rw [emultiplicity, dite_eq_left hf]
  exact (multiplicity_eq_of_emultiplicity_eq_some h).symm

/-- *The product formula for the local discriminant exponent*: $`\delta(L/K) = f(L/K) \cdot d(L/K)`,
for $`L/K` separable. -/
theorem discriminantExponent_eq_inertiaDegree_mul_differentExponent :
    discriminantExponent K L = inertiaDegree K L * differentExponent K L := by
  rw [discriminantExponent_def, discriminantIdeal_eq_maximalIdeal_pow_mul,
    multiplicity_pow_self_of_prime
      (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field 𝒪[K]) inferInstance)]

variable {K L} in
/-- In a totally ramified separable extension, the derivative of the minimal polynomial over
$`\mathcal{O}[K]` of a uniformizer has order equal to the discriminant exponent. -/
theorem IsTotallyRamified.addVal_aeval_derivative_minpoly_eq_discriminantExponent
    (h : IsTotallyRamified K L) {ξ : 𝒪[L]} (hξ : Irreducible ξ) :
    IsDiscreteValuationRing.addVal 𝒪[L]
      (Polynomial.aeval ξ (minpoly 𝒪[K] ξ).derivative) = discriminantExponent K L := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent, h.inertiaDegree_eq_one,
    one_mul]
  exact (natCast_differentExponent_eq_addVal_aeval_derivative_minpoly K L
    (h.adjoin_eq_top_of_irreducible hξ)).symm

/-- *The local discriminant ideal is the $`\delta(L/K)`-th power of the maximal ideal of
$`\mathcal{O}[K]`*: $`\mathfrak{l}(L/K) = \mathcal{m}[K]^{\delta}(L/K)`, for $`L/K` separable. -/
theorem discriminantIdeal_eq_maximalIdeal_pow :
    discriminantIdeal K L = 𝓂[K] ^ discriminantExponent K L := by
  rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent,
    discriminantIdeal_eq_maximalIdeal_pow_mul]

section Basis

variable {K L} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The discriminant of an integral basis has valuation $`\delta(L/K)`.* For an
$`\mathcal{O}[K]`-basis {lean}`b` of $`\mathcal{O}[L]`, the additive valuation of
{lean}`Algebra.discr 𝒪[K] b` is the discriminant exponent. -/
theorem addVal_discr_eq_discriminantExponent (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    IsDiscreteValuationRing.addVal 𝒪[K] (Algebra.discr 𝒪[K] b) = discriminantExponent K L := by
  rw [← Ring.ord_eq_addVal, ord_discr_eq_multiplicity_mul_finrank K L b,
    discriminantExponent_eq_inertiaDegree_mul_differentExponent, differentExponent_def,
    inertiaDegree_def, mul_comm]
  norm_cast

/-- *The discriminant of an integral basis generates the discriminant ideal*: for an
$`\mathcal{O}[K]`-basis {lean}`b` of $`\mathcal{O}[L]`,
$`(\operatorname{discr}_{\mathcal{O}[K]}(b)) = \mathfrak{l}(L/K)`. -/
theorem span_discr_eq_discriminantIdeal (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    Ideal.span {Algebra.discr 𝒪[K] b} = discriminantIdeal K L := by
  ext y
  rw [Ideal.mem_span_singleton, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
    addVal_discr_eq_discriminantExponent, discriminantIdeal_eq_maximalIdeal_pow,
    IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]

end Basis

/-- *The characteristic property of the local discriminant exponent*: the {lean}`n`-th power of the
maximal ideal of $`\mathcal{O}[K]` divides the discriminant ideal exactly when $`n \le \delta(L/K)`.
-/
@[simp]
theorem pow_dvd_discriminantIdeal_iff_le_discriminantExponent {n : ℕ} :
    𝓂[K] ^ n ∣ discriminantIdeal K L ↔ n ≤ discriminantExponent K L :=
  (discriminantIdeal_finiteMultiplicity (K := K) (L := L)).pow_dvd_iff_le_multiplicity.trans
    (by rw [← discriminantExponent_def])

/-- *The first half of Dedekind's different theorem, for the discriminant*: the discriminant
exponent is at least $`f(L/K) \cdot (e(L/K) - 1)`. -/
theorem inertiaDegree_mul_ramificationIndex_sub_one_le_discriminantExponent :
    inertiaDegree K L * (ramificationIndex K L - 1) ≤ discriminantExponent K L := by
  rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent]
  exact Nat.mul_le_mul_left (inertiaDegree K L)
    (ramificationIndex_sub_one_le_differentExponent K L)

/-- The discriminant exponent is at least $`e(L/K) - 1`. -/
theorem ramificationIndex_sub_one_le_discriminantExponent :
    ramificationIndex K L - 1 ≤ discriminantExponent K L := by
  refine Nat.le_of_mul_le_mul_left (c := inertiaDegree K L) ?_
    (inertiaDegree_pos (K := K) (L := L))
  exact (inertiaDegree_mul_ramificationIndex_sub_one_le_discriminantExponent
    (K := K) (L := L)).trans
    (Nat.le_mul_of_pos_left (discriminantExponent K L) (inertiaDegree_pos (K := K) (L := L)))

/-- *Dedekind's different theorem for the discriminant in the tame case*:
$`\delta(L/K) = f(L/K) \cdot (e(L/K) - 1)` exactly when $`L/K` is tamely ramified. -/
@[simp]
theorem discriminantExponent_eq_inertiaDegree_mul_ramificationIndex_sub_one_iff :
    discriminantExponent K L = inertiaDegree K L * (ramificationIndex K L - 1) ↔
      IsTamelyRamified K L := by
  constructor
  · intro h
    have h1 : inertiaDegree K L * differentExponent K L
        = inertiaDegree K L * (ramificationIndex K L - 1) := by
      rw [← h, discriminantExponent_eq_inertiaDegree_mul_differentExponent]
    exact (differentExponent_eq_ramificationIndex_sub_one_iff (K := K) (L := L)).1
      (Nat.mul_left_cancel (inertiaDegree_pos (K := K) (L := L)) h1)
  · intro h
    rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent,
      (differentExponent_eq_ramificationIndex_sub_one_iff (K := K) (L := L)).2 h]

/-- *The local discriminant exponent vanishes exactly for unramified extensions*:
$`\delta(L/K) = 0` if and only if $`L/K` is unramified. -/
@[simp]
theorem discriminantExponent_eq_zero_iff :
    discriminantExponent K L = 0 ↔ IsUnramified K L := by
  constructor
  · intro h
    have h' : inertiaDegree K L * differentExponent K L = 0 := by
      rw [← discriminantExponent_eq_inertiaDegree_mul_differentExponent, h]
    rw [Nat.mul_eq_zero] at h'
    rcases h' with hf | hd
    · exact absurd hf (Nat.ne_of_gt (inertiaDegree_pos (K := K) (L := L)))
    · exact (differentExponent_eq_zero_iff (K := K) (L := L)).1 hd
  · intro h
    rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent,
      (differentExponent_eq_zero_iff (K := K) (L := L)).2 h, Nat.mul_zero]

/-- *The discriminant of a local extension is trivial exactly when the extension is
unramified*: $`\mathfrak{l}(L/K) = \mathcal{O}[K]` if and only if $`L/K` is unramified. -/
@[simp]
theorem discriminantIdeal_eq_top_iff : discriminantIdeal K L = ⊤ ↔ IsUnramified K L := by
  rw [← discriminantExponent_eq_zero_iff, discriminantIdeal_eq_maximalIdeal_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pow_zero, Ideal.one_eq_top]⟩
  by_contra hd
  exact (maximalIdeal.isMaximal 𝒪[K]).ne_top (eq_top_mono (Ideal.pow_le_self hd) h)

section AlgEquiv

variable (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K M] [ValuativeExtension K M]
  [Module.Finite K L]

/-- The discriminant ideal is unchanged by an equivalence of extensions over the base field. -/
theorem discriminantIdeal_eq_of_algEquiv (e : L ≃ₐ[K] M) :
    discriminantIdeal K L = discriminantIdeal K M := by
  have : Module.Finite K M := Module.Finite.equiv e.toLinearEquiv
  rw [discriminantIdeal_def, discriminantIdeal_def,
    ← differentIdeal_map_integerRingEquiv K L M e, Ideal.relNorm_map_algEquiv]

/-- The local discriminant exponent is invariant under equivalence of finite extensions. -/
theorem discriminantExponent_eq_of_algEquiv (e : L ≃ₐ[K] M) :
    discriminantExponent K L =
      (let _ : Algebra.IsSeparable K M := AlgEquiv.Algebra.isSeparable e
       discriminantExponent K M) := by
  have : Algebra.IsSeparable K M := AlgEquiv.Algebra.isSeparable e
  have : Module.Finite K M := Module.Finite.equiv e.toLinearEquiv
  rw [discriminantExponent_def, discriminantExponent_def,
    discriminantIdeal_eq_of_algEquiv K L M e]

end AlgEquiv

end TauCeti
