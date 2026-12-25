/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.Padics.BinomialSeries
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.OneAddXPow
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic operators $`\varphi` and $`\gamma_a` on $`\mathcal{O}[\![\pi]\!]`

Let $`\mathcal{O}` be a $`\mathbb{Z}_p`-algebra, for instance the Witt vectors $`W(k)` of a perfect
field $`k` of characteristic $`p`, an algebra over $`\mathbb{Z}_p = W(\mathbb{F}_p)`. The power
series ring $`\mathcal{O}[\![\pi]\!]` is the ring $`A^+` of $`p`-adic Hodge theory and of the theory
of $`(\varphi, \Gamma)`-modules, the coordinate $`\pi` standing for $`[\varepsilon] - 1`. It carries
two families of operators, both defined by substitution into the binomial series
$`(1 + \pi)^a = \sum_n \binom{a}{n} \pi^n`, whose coefficients are integral since $`\mathbb{Z}_p` is
a binomial ring:

* for $`a \in \mathbb{Z}_p`, the $`\mathcal{O}`-algebra endomorphism
  $`\gamma_a : f(\pi) \mapsto f((1 + \pi)^a - 1)` ({forward}`TauCeti.cyclotomicSubst`). The
  composition law $`\gamma_a \circ \gamma_b = \gamma_{a b}` makes $`a \mapsto \gamma_a` a monoid
  homomorphism from the multiplicative monoid of $`\mathbb{Z}_p`, so the units $`\mathbb{Z}_p^x`,
  the image of the cyclotomic character, act by $`\mathcal{O}`-algebra automorphisms
  ({forward}`TauCeti.cyclotomicGamma`). When $`a` is not a unit of $`\mathcal{O}`, for instance
  $`a = p` with $`\mathcal{O} = W(k)`, $`\gamma_a` is not surjective.
* for an $`\mathbb{Z}_p`-algebra endomorphism $`\sigma` of $`\mathcal{O}`, such as the Witt vector
  Frobenius, the Frobenius $`\varphi_{\sigma}(f)(\pi) = f^{\sigma}((1 + \pi)^p - 1)`, where
  $`f^{\sigma}` applies $`\sigma` to the coefficients ({forward}`TauCeti.cyclotomicFrobenius`
  applied to $`p` and $`\sigma`). It is the composite $`\gamma_p \circ (f \mapsto f^{\sigma})`, so
  it commutes with every $`\gamma_a`. When $`\sigma` lifts the $`p`-th power map of a ring $`k` of
  characteristic $`p`, $`\varphi_{\sigma}` reduces to the $`p`-th power map of $`k[\![\pi]\!]`.

The element $`\varphi(\pi) = (1 + \pi)^p - 1` factors as $`\pi q` with
$`q = \sum_{i < p} (1 + \pi)^i`, whose constant coefficient is $`p`; in particular $`\pi` is not in
the image of $`\varphi` when $`p` is not a unit of $`\mathcal{O}`.

## Main definitions

* {forward}`TauCeti.cyclotomicSubst` applied to 𝒪: the monoid homomorphism $`a \mapsto \gamma_a`
  from $`\mathbb{Z}_p` to the $`\mathcal{O}`-algebra endomorphisms of $`\mathcal{O}[\![X]\!]`.
* {forward}`TauCeti.cyclotomicGamma` applied to 𝒪: its restriction to the units, a monoid
  homomorphism from $`\mathbb{Z}_p^\times` to the $`\mathcal{O}`-algebra automorphisms of
  $`\mathcal{O}[\![X]\!]`.
* {forward}`TauCeti.cyclotomicFrobenius` applied to $`p` and $`\sigma`: the $`\sigma`-semilinear
  Frobenius $`f \mapsto f^{\sigma}((1 + X)^p - 1)`.

## Main results

* {forward}`TauCeti.cyclotomicSubst_X`, {forward}`TauCeti.cyclotomicSubst_binomialSeries`:
  $`\gamma_a(X) = (1 + X)^a - 1` and $`\gamma_a((1 + X)^b) = (1 + X)^{a b}`.
* {forward}`TauCeti.exists_cyclotomicSubst_X_eq`: for a unit $`a`, $`\gamma_a(X) = a X (1 + h_a)`
  with $`h_a \in X \mathbb{Z}_p[\![X]\!]`.
* {forward}`TauCeti.one_add_X_mul_cyclotomicSubst_neg_one_X`: $`\gamma_{-1}(X) = -X / (1 + X)`.
* {forward}`TauCeti.coeff_one_cyclotomicSubst`: the linear coefficient of $`\gamma_a(f)` is $`a`
  times that of $`f`.
* {forward}`TauCeti.X_notMem_range_cyclotomicSubst`: if $`a` is not a unit of $`\mathcal{O}`, then
  $`X` is not in the image of $`\gamma_a`.
* {forward}`TauCeti.cyclotomicSubst_injective`: $`\gamma_a` is injective when $`(1 + X)^a - 1 \ne 0`
  and $`\mathcal{O}` has no zero divisors.
* {forward}`TauCeti.continuous_cyclotomicSubst`: $`(a, f) \mapsto \gamma_a(f)` is jointly
  continuous.
* {forward}`TauCeti.map_cyclotomicSubst`: $`\gamma_a` commutes with $`\mathbb{Z}_p`-algebra maps on
  coefficients.
* {forward}`TauCeti.cyclotomicFrobenius_X`, {forward}`TauCeti.cyclotomicFrobenius_C`,
  {forward}`TauCeti.cyclotomicFrobenius_X_eq_X_mul`: the values of $`\varphi` on $`X` and on
  constants, and the factorization $`\varphi(X) = X q`.
* {forward}`TauCeti.constantCoeff_cyclotomicFrobenius`: $`\varphi` applies $`\sigma` to constant
  coefficients.
* {forward}`TauCeti.cyclotomicFrobenius_cyclotomicSubst`:
  $`\varphi \circ \gamma_a = \gamma_a \circ \varphi`.
* {forward}`TauCeti.cyclotomicFrobenius_injective`: $`\varphi` is injective when $`\sigma` is and
  $`\mathcal{O}` has no zero divisors.
* {forward}`TauCeti.map_cyclotomicFrobenius`: $`\varphi` reduces to the $`p`-th power map modulo
  $`p`.
* {forward}`TauCeti.X_notMem_range_cyclotomicFrobenius`: $`X` is not in the image of $`\varphi` when
  $`p` is not a unit of $`\mathcal{O}`.

## References

* J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, §4.3 (the operators
  $`\varphi` and $`\gamma` on $`A^+`, (4.10)).
* L. Berger, _Équations différentielles p-adiques et (φ, N)-modules filtrés_, Astérisque 319
  (2008), §I.2.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[p] O]

/-- The cyclotomic substitutions $`\gamma_a : f(X) \mapsto f((1 + X)^a - 1)` on {lean}`O⟦X⟧`, for
$`a \in \mathbb{Z}_p`, as a monoid homomorphism from the multiplicative monoid of $`\mathbb{Z}_p` to
the {lean}`O`-algebra endomorphisms of {lean}`O⟦X⟧`: $`\gamma_1` is the identity and
$`\gamma_{a b} = \gamma_a \circ \gamma_b`. -/
noncomputable def cyclotomicSubst : ℤ_[p] →* (O⟦X⟧ →ₐ[O] O⟦X⟧) where
  toFun a := substAlgHom (hasSubst_binomialSeries_sub_one a)
  map_one' := AlgHom.ext fun f ↦ by
    rw [coe_substAlgHom, binomialSeries_one, add_sub_cancel_left, X_subst, AlgHom.one_apply]
  map_mul' a b := AlgHom.ext fun f ↦ by
    rw [AlgHom.mul_apply, coe_substAlgHom, coe_substAlgHom, coe_substAlgHom,
      subst_comp_subst_apply (hasSubst_binomialSeries_sub_one b)
        (hasSubst_binomialSeries_sub_one a), subst_sub (hasSubst_binomialSeries_sub_one a),
      subst_one, subst_binomialSeries_sub_one]

variable {O}

theorem cyclotomicSubst_apply (a : ℤ_[p]) (f : O⟦X⟧) :
    cyclotomicSubst O a f = f.subst (binomialSeries O a - 1) := by
  simp [cyclotomicSubst, coe_substAlgHom]

@[simp]
theorem cyclotomicSubst_X (a : ℤ_[p]) : cyclotomicSubst O a X = binomialSeries O a - 1 := by
  rw [cyclotomicSubst_apply, subst_X (hasSubst_binomialSeries_sub_one a)]

@[simp]
theorem cyclotomicSubst_C (a : ℤ_[p]) (c : O) : cyclotomicSubst O a (C c) = C c :=
  (cyclotomicSubst O a).commutes c

/-- The cyclotomic substitutions commute: $`\gamma_a \circ \gamma_b = \gamma_b \circ \gamma_a`. -/
theorem cyclotomicSubst_comm (a b : ℤ_[p]) (f : O⟦X⟧) :
    cyclotomicSubst O a (cyclotomicSubst O b f) = cyclotomicSubst O b (cyclotomicSubst O a f) := by
  rw [← AlgHom.mul_apply, ← map_mul, mul_comm a b, map_mul, AlgHom.mul_apply]

/-- $`\gamma_a` sends the binomial series $`(1 + X)^b` to $`(1 + X)^{a b}`. -/
@[simp]
theorem cyclotomicSubst_binomialSeries (a b : ℤ_[p]) :
    cyclotomicSubst O a (binomialSeries O b) = binomialSeries O (a * b) := by
  rw [cyclotomicSubst_apply, subst_binomialSeries_sub_one]

theorem cyclotomicSubst_one_add_X (a : ℤ_[p]) :
    cyclotomicSubst O a (1 + X) = binomialSeries O a := by
  simp

/-- For a natural number {lean}`n`, $`\gamma_n` is the substitution $`X \mapsto (1 + X)^n - 1`. -/
theorem cyclotomicSubst_natCast_apply (n : ℕ) (f : O⟦X⟧) :
    cyclotomicSubst O (n : ℤ_[p]) f = f.subst ((1 + X) ^ n - 1 : O⟦X⟧) := by
  rw [cyclotomicSubst_apply, binomialSeries_nat]

/-- The linear coefficient of $`\gamma_a(X)` is {lean}`a`. -/
theorem coeff_one_cyclotomicSubst_X (a : ℤ_[p]) :
    coeff 1 (cyclotomicSubst O a X) = algebraMap ℤ_[p] O a := by
  simp [Algebra.smul_def]

/-- The linear coefficient of $`\gamma_a(f)` is {lean}`a` times that of {lean}`f`. -/
theorem coeff_one_cyclotomicSubst (a : ℤ_[p]) (f : O⟦X⟧) :
    coeff 1 (cyclotomicSubst O a f) = algebraMap ℤ_[p] O a * coeff 1 f := by
  rw [cyclotomicSubst_apply, coeff_one_subst (by simp)]
  simp [Algebra.smul_def, mul_comm]

/-- *The shape of $`\gamma_a(X)` for a unit {lean}`a`.* For $`a \in \mathbb{Z}_p^x`,
$`\gamma_a(X) = (1 + X)^a - 1` is $`a X (1 + h_a)` for a series $`h_a \in X \mathbb{Z}_p[\![X]\!]`
with {lean}`p`-adic integer coefficients. -/
theorem exists_cyclotomicSubst_X_eq (a : ℤ_[p]ˣ) :
    ∃ h : ℤ_[p]⟦X⟧, constantCoeff h = 0 ∧
      cyclotomicSubst O (a : ℤ_[p]) X =
        C (algebraMap ℤ_[p] O a) * X * (1 + map (algebraMap ℤ_[p] O) h) := by
  refine ⟨mk fun n ↦ if n = 0 then 0 else ↑a⁻¹ * Ring.choose (a : ℤ_[p]) (n + 1),
    by simp [← coeff_zero_eq_constantCoeff_apply], ?_⟩
  ext (_ | n)
  · simp
  rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, cyclotomicSubst_X, map_sub, binomialSeries_coeff]
  rcases n with _ | n
  · simp [Algebra.smul_def, ← coeff_zero_eq_constantCoeff_apply (map _ _), coeff_map]
  · simp [Algebra.smul_def, ← map_mul, ← mul_assoc]

/-- $`\gamma_{-1}(X) = -X / (1 + X)`, stated without division as $`(1 + X) \gamma_{-1}(X) = -X`. -/
theorem one_add_X_mul_cyclotomicSubst_neg_one_X :
    (1 + X) * cyclotomicSubst O (-1 : ℤ_[p]) X = -X := by
  have h : (1 + X : O⟦X⟧) * binomialSeries O (-1 : ℤ_[p]) = 1 := by
    rw [← binomialSeries_one (R := ℤ_[p]), ← binomialSeries_add, add_neg_cancel,
      binomialSeries_zero]
  rw [cyclotomicSubst_X, mul_sub, h]
  ring

/-- If {lean}`a` is not a unit of {lean}`O`, then $`\gamma_a` is not surjective: {name}`X` is not in
its image, since the linear coefficient of $`\gamma_a(f)` is {lean}`a` times that of $`f`. -/
theorem X_notMem_range_cyclotomicSubst {a : ℤ_[p]} (ha : ¬IsUnit (algebraMap ℤ_[p] O a)) :
    X ∉ Set.range (cyclotomicSubst O a) := by
  rintro ⟨f, hf⟩
  have h := congrArg (coeff 1) hf
  rw [coeff_one_cyclotomicSubst, coeff_one_X] at h
  exact ha (.of_mul_eq_one _ h)

/-- $`\gamma_a` is injective when {lean}`O` has no zero divisors and $`(1 + X)^a - 1 \ne 0`. -/
theorem cyclotomicSubst_injective [NoZeroDivisors O] {a : ℤ_[p]}
    (ha : binomialSeries O a - 1 ≠ 0) : Function.Injective (cyclotomicSubst O a) :=
  substAlgHom_injective (hasSubst_binomialSeries_sub_one a) ha

variable (O) in
/-- The cyclotomic action of the units $`\mathbb{Z}_p^x` on {lean}`O⟦X⟧` by the {lean}`O`-algebra
automorphisms $`\gamma_a : f(X) \mapsto f((1 + X)^a - 1)`. -/
noncomputable def cyclotomicGamma : ℤ_[p]ˣ →* (O⟦X⟧ ≃ₐ[O] O⟦X⟧) :=
  (AlgEquiv.algHomUnitsEquiv O O⟦X⟧).toMonoidHom.comp (Units.map (cyclotomicSubst O))

@[simp]
theorem cyclotomicGamma_apply (a : ℤ_[p]ˣ) (f : O⟦X⟧) :
    cyclotomicGamma O a f = cyclotomicSubst O (a : ℤ_[p]) f :=
  (rfl)

@[simp]
theorem cyclotomicGamma_symm_apply (a : ℤ_[p]ˣ) (f : O⟦X⟧) :
    (cyclotomicGamma O a).symm f = cyclotomicSubst O (↑a⁻¹ : ℤ_[p]) f := by
  rw [← cyclotomicGamma_apply, map_inv, AlgEquiv.aut_inv]

/-- The cyclotomic substitution $`(a, f) \mapsto \gamma_a(f)` is jointly continuous in the exponent
$`a \in \mathbb{Z}_p` and the series $`f`, for the coefficientwise topology on {lean}`O⟦X⟧`. -/
theorem continuous_cyclotomicSubst [TopologicalSpace O] [IsTopologicalRing O]
    [ContinuousSMul ℤ_[p] O] :
    Continuous fun x : ℤ_[p] × O⟦X⟧ ↦ cyclotomicSubst O x.1 x.2 := by
  simp only [cyclotomicSubst_apply]
  exact continuous_snd.powerSeries_subst_binomialSeries_sub_one continuous_fst

/-- The cyclotomic substitutions commute with applying an $`\mathbb{Z}_p`-algebra map
$`\sigma : O \to O'` to the coefficients: $`\gamma_a(f)^{\sigma} = \gamma_a(f^{\sigma})`. -/
theorem map_cyclotomicSubst {O' : Type*} [CommRing O'] [Algebra ℤ_[p] O'] (σ : O →ₐ[ℤ_[p]] O')
    (a : ℤ_[p]) (f : O⟦X⟧) :
    map (σ : O →+* O') (cyclotomicSubst O a f) = cyclotomicSubst O' a (map (σ : O →+* O') f) := by
  have hs : map (σ : O →+* O') (f.subst (binomialSeries O a - 1)) =
      (map (σ : O →+* O') f).subst (map (σ : O →+* O') (binomialSeries O a - 1)) :=
    PowerSeries.map_subst (hasSubst_binomialSeries_sub_one a) _
  rw [cyclotomicSubst_apply, cyclotomicSubst_apply, hs, map_sub, map_one,
    map_algHom_binomialSeries]

section Frobenius

variable (p) in
/-- The cyclotomic Frobenius $`\varphi_{\sigma}(f) = f^{\sigma}((1 + X)^p - 1)` on {lean}`O⟦X⟧`, for
an $`\mathbb{Z}_p`-algebra endomorphism {lean}`σ` of {lean}`O`: apply {lean}`σ` to the coefficients,
then substitute $`(1 + X)^p - 1`. It is {lean}`σ`-semilinear:
$`\varphi_{\sigma}(C(c)) = C(\sigma(c))`. -/
noncomputable def cyclotomicFrobenius (σ : O →ₐ[ℤ_[p]] O) : O⟦X⟧ →+* O⟦X⟧ :=
  (cyclotomicSubst O (p : ℤ_[p])).toRingHom.comp (map (σ : O →+* O))

variable (σ : O →ₐ[ℤ_[p]] O)

theorem cyclotomicFrobenius_eq_cyclotomicSubst (f : O⟦X⟧) :
    cyclotomicFrobenius p σ f = cyclotomicSubst O (p : ℤ_[p]) (map (σ : O →+* O) f) :=
  (rfl)

theorem cyclotomicFrobenius_apply (f : O⟦X⟧) :
    cyclotomicFrobenius p σ f = (map (σ : O →+* O) f).subst ((1 + X) ^ p - 1 : O⟦X⟧) := by
  rw [cyclotomicFrobenius_eq_cyclotomicSubst, cyclotomicSubst_natCast_apply]

@[simp]
theorem cyclotomicFrobenius_X : cyclotomicFrobenius p σ X = (1 + X) ^ p - 1 := by
  simp [cyclotomicFrobenius_eq_cyclotomicSubst, binomialSeries_nat]

@[simp]
theorem cyclotomicFrobenius_C (c : O) : cyclotomicFrobenius p σ (C c) = C (σ c) := by
  simp [cyclotomicFrobenius_eq_cyclotomicSubst]

/-- $`\varphi_{\sigma}` applies {lean}`σ` to constant coefficients. -/
@[simp]
theorem constantCoeff_cyclotomicFrobenius (f : O⟦X⟧) :
    constantCoeff (cyclotomicFrobenius p σ f) = σ (constantCoeff f) := by
  rw [cyclotomicFrobenius_apply]
  refine (constantCoeff_subst_of_constantCoeff_zero (S := O)
    (show constantCoeff ((1 + X) ^ p - 1 : O⟦X⟧) = 0 by simp) _).trans ?_
  rw [Algebra.algebraMap_self, RingHom.id_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, AlgHom.coe_toRingHom]

/-- $`\varphi(X) = X q` with $`q = \sum_{i < p} (1 + X)^i`, a series with constant coefficient
{lean}`p`. -/
theorem cyclotomicFrobenius_X_eq_X_mul :
    cyclotomicFrobenius p σ X = X * ∑ i ∈ Finset.range p, (1 + X) ^ i := by
  rw [cyclotomicFrobenius_X, ← mul_geom_sum, add_sub_cancel_left]

/-- *The Frobenius commutes with the cyclotomic substitutions*:
$`\varphi \circ \gamma_a = \gamma_a \circ \varphi`. -/
theorem cyclotomicFrobenius_cyclotomicSubst (a : ℤ_[p]) (f : O⟦X⟧) :
    cyclotomicFrobenius p σ (cyclotomicSubst O a f) =
      cyclotomicSubst O a (cyclotomicFrobenius p σ f) := by
  rw [cyclotomicFrobenius_eq_cyclotomicSubst, cyclotomicFrobenius_eq_cyclotomicSubst,
    map_cyclotomicSubst, cyclotomicSubst_comm]

/-- The Frobenius $`\varphi_{\sigma}` is injective when {lean}`σ` is injective and {lean}`O` has no
zero divisors. -/
theorem cyclotomicFrobenius_injective [NoZeroDivisors O] (hσ : Function.Injective σ) :
    Function.Injective (cyclotomicFrobenius p σ) := by
  nontriviality O
  have hne : binomialSeries O (p : ℤ_[p]) - 1 ≠ 0 := by
    rw [binomialSeries_nat]
    exact one_add_X_pow_sub_one_ne_zero (Fact.out : p.Prime).ne_zero
  exact (cyclotomicSubst_injective hne).comp (map_injective _ hσ)

/-- *Reduction of the Frobenius.* If {lean}`σ` lifts the {lean}`p`-th power map along a ring
homomorphism $`\pi : O \to k` to a ring of characteristic {lean}`p`, then $`\varphi_{\sigma}`
reduces to the {lean}`p`-th power map: $`\pi(\varphi_{\sigma} f) = (\pi f)^p` coefficientwise. -/
theorem map_cyclotomicFrobenius {k : Type*} [CommRing k] [CharP k p] (π : O →+* k)
    (hσ : ∀ x, π (σ x) = π x ^ p) (f : O⟦X⟧) :
    map π (cyclotomicFrobenius p σ f) = map π f ^ p := by
  -- On coefficients, `π ∘ σ` is the Frobenius of `k` after `π`.
  have hπσ : map π (map (σ : O →+* O) f) = map (frobenius k p) (map π f) := by
    ext n
    simp [hσ, frobenius_def]
  -- In characteristic `p`, the substituted series `(1 + X) ^ p - 1` reduces to `X ^ p`, so the
  -- reduced substitution is `expand p`.
  have hX : map π (binomialSeries O (p : ℤ_[p]) - 1) = X ^ p := by
    simpa [binomialSeries_nat] using one_add_X_pow_sub_one_eq_X_pow p k 1
  have hs : map π (cyclotomicFrobenius p σ f) =
      (map π (map (σ : O →+* O) f)).subst (X ^ p : k⟦X⟧) := by
    rw [← hX, cyclotomicFrobenius_eq_cyclotomicSubst, cyclotomicSubst_apply]
    exact PowerSeries.map_subst (hasSubst_binomialSeries_sub_one _) _
  rw [hs, hπσ, ← expand_apply p (Fact.out : p.Prime).ne_zero, ← map_expand, map_frobenius_expand]

/-- {name}`X` is not in the image of the Frobenius when {lean}`p` is not a unit of {lean}`O`: the
linear coefficient of $`\varphi(f)` is $`p \sigma(f_1)`. -/
theorem X_notMem_range_cyclotomicFrobenius (hp : ¬IsUnit (p : O)) :
    X ∉ Set.range (cyclotomicFrobenius p σ) := by
  rintro ⟨f, hf⟩
  exact X_notMem_range_cyclotomicSubst (a := (p : ℤ_[p])) (by simpa using hp)
    ⟨_, (cyclotomicFrobenius_eq_cyclotomicSubst σ f).symm.trans hf⟩

end Frobenius

/-! ### Examples -/

-- At `p = 2` the Frobenius sends `π` to `π ^ 2 + 2 π`.
example (σ : ℤ_[2] →ₐ[ℤ_[2]] ℤ_[2]) :
    cyclotomicFrobenius 2 σ X = X ^ 2 + 2 * X := by
  rw [cyclotomicFrobenius_X]
  ring

-- `γ_a(X) ≡ a X` modulo `X ^ 2`: the coefficient of `X` is `a`, here at `a = -1`.
example : coeff 1 (cyclotomicSubst ℤ_[3] (-1 : ℤ_[3]) X) = -1 := by
  simp

-- `γ_p` is not invertible on `ℤ_p⟦X⟧`.
example : X ∉ Set.range (cyclotomicSubst ℤ_[3] ((3 : ℕ) : ℤ_[3])) :=
  X_notMem_range_cyclotomicSubst PadicInt.prime_p.not_isUnit

end TauCeti
