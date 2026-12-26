/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.RingTheory.Perfectoid.Tilt
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# Mathlib's tilt of a field as compatible sequences

Let $`K` be a complete nontrivially normed field with an ultrametric norm in which the prime $`p` is
topologically nilpotent, so that its valuation ring $`O_K = \mathcal{O}[K]` is $`p`-adically
complete. Mathlib defines the tilt of $`K` as the fraction field
$`\operatorname{Tilt}(K, v, O_K, hv, p) = \operatorname{Frac}(\operatorname{PreTilt}(O_K, p))` of
the perfection of $`O_K / p`, for the valuation $`v` = {name}`NormedField.valuation` of the norm.
Tau Ceti's $`\operatorname{tiltField}(p, K)` is the tilt as the field of compatible sequences
$`(x_n)_n` in $`K`, $`x_{n+1}^p = x_n`, with termwise multiplication, the addition
$`(x + y)_n = \lim_m (x_{n+m} + y_{n+m})^{p^m}`
({name (full := TauCeti.Perfectoid.uniformTilt.coeff_add)}`uniformTilt.coeff_add`) and the norm
$`\|x\| = \|x_0\|`.

The valuation ring of $`\operatorname{tiltField}(p, K)` is $`\operatorname{PreTilt}(O_K, p)`
({name (full := TauCeti.Perfectoid.tiltField.integerEquivPreTilt)}`tiltField.integerEquivPreTilt`),
so the two fraction fields are isomorphic
({forward (full := TauCeti.Perfectoid.tiltField.equivMathlibTilt)}`tiltField.equivMathlibTilt`).
Under this isomorphism the $`n`-th term of the sequence attached to
$`x \in \operatorname{Tilt}(K, v, O_K, hv, p)` is $`(x^{1/p^n})^\sharp`, where
$`\sharp : \operatorname{Frac}(\operatorname{PreTilt}(O_K, p)) \to K`,
$`a / b \mapsto a^\sharp / b^\sharp`, is the extension {name}`PreTilt.untiltFraction` of Mathlib's
untilt {name}`PreTilt.untilt`. So $`x \mapsto ((x^{1/p^n})^\sharp)_n` is a bijection from Mathlib's
tilt onto the compatible sequences in $`K`, carrying multiplication to the termwise product and
addition to the limit sum. In particular the sharp map $`x \mapsto x_0` of
$`\operatorname{tiltField}(p, K)` is {name}`PreTilt.untiltFraction`, and the norm of the tilt is
$`\|x^\sharp\|`. No perfectoid hypothesis is needed.

## Main definitions

* {forward}`TauCeti.Perfectoid.tiltField.equivMathlibTilt` applied to $`p` and $`K`: the ring
  isomorphism
  $`\operatorname{tiltField}(p, K) \simeq_{+*} \operatorname{Tilt}(K, v, O_K, hv, p)`, with
  $`v` = {name}`NormedField.valuation`, extending
  {name (full := TauCeti.Perfectoid.tiltField.integerEquivPreTilt)}`tiltField.integerEquivPreTilt`
  to fraction fields.

## Main results

* {forward}`TauCeti.Perfectoid.tiltField.equivMathlibTilt_coe`,
  {forward}`TauCeti.Perfectoid.tiltField.equivMathlibTilt_symm_algebraMap`: on valuation rings, the
  isomorphism is
  {name (full := TauCeti.Perfectoid.tiltField.integerEquivPreTilt)}`tiltField.integerEquivPreTilt`.
* {forward}`TauCeti.Perfectoid.tiltField.coeff_zero_equivMathlibTilt_symm`,
  {forward}`TauCeti.Perfectoid.tiltField.untiltFraction_equivMathlibTilt`: the sharp map of the tilt
  is {name}`PreTilt.untiltFraction`.
* {forward}`TauCeti.Perfectoid.tiltField.coeff_equivMathlibTilt_symm`: the $`n`-th term of the
  sequence attached to $`x` is $`(x^{1/p^n})^\sharp`; for $`x \in \operatorname{PreTilt}(O_K, p)` it
  is {name}`PreTilt.untilt` of $`x^{1/p^n}`
  ({forward (full := TauCeti.Perfectoid.tiltField.coeff_equivMathlibTilt_symm_algebraMap)}`tiltField.coeff_equivMathlibTilt_symm_algebraMap`).
* {forward}`TauCeti.Perfectoid.tiltField.norm_equivMathlibTilt_symm`: the norm of the tilt is
  $`\|x^\sharp\|`.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), Lemma 3.4.
* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) 16 (1983), §4.1.
-/

public section

open scoped NormedField Valued

namespace TauCeti.Perfectoid.tiltField

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [Fact (IsTopologicallyNilpotent (p : K))]

/-- *The tilt of a field is Mathlib's tilt.* The tilt {lean}`tiltField p K` of compatible sequences
is isomorphic to Mathlib's tilt
$`\operatorname{Tilt}(K, v, O_K, hv, p) = \operatorname{Frac}(\operatorname{PreTilt}(O_K, p))` of
{lean}`K` for the valuation $`v` = {name}`NormedField.valuation` of the norm, as the fraction fields
of the isomorphic rings
$`\mathcal{O}[\operatorname{tiltField}(p, K)] \simeq_{+*} \operatorname{PreTilt}(O_K, p)`
({name}`tiltField.integerEquivPreTilt`). -/
noncomputable def equivMathlibTilt : tiltField p K ≃+*
    Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p :=
  IsFractionRing.ringEquivOfRingEquiv (integerEquivPreTilt p K)

variable {p K}

/-- On the valuation ring of {lean}`tiltField p K`, the isomorphism with Mathlib's tilt is
{name}`tiltField.integerEquivPreTilt`. -/
@[simp]
theorem equivMathlibTilt_coe (y : 𝒪[tiltField p K]) :
    equivMathlibTilt p K y = algebraMap _ _ (integerEquivPreTilt p K y) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ y

/-- The inverse of the isomorphism with Mathlib's tilt maps $`\operatorname{PreTilt}(O_K, p)` onto
the valuation ring of {lean}`tiltField p K` by the inverse of {name}`tiltField.integerEquivPreTilt`.
-/
@[simp]
theorem equivMathlibTilt_symm_algebraMap (x : PreTilt 𝒪[K] p) :
    (equivMathlibTilt p K).symm (algebraMap _ _ x) = (integerEquivPreTilt p K).symm x := by
  rw [RingEquiv.symm_apply_eq, equivMathlibTilt_coe, RingEquiv.apply_symm_apply]

/-- *The sharp map is the untilt.* The zeroth term $`x^\sharp` of the sequence attached to an
element {lean}`x` of Mathlib's tilt is {name}`PreTilt.untiltFraction` applied to {lean}`x`, the
value $`a^\sharp / b^\sharp` at $`x = a / b` with $`a, b \in \operatorname{PreTilt}(O_K, p)`. -/
@[simp]
theorem coeff_zero_equivMathlibTilt_symm
    (x : Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p) :
    uniformTilt.coeff p K 0 (WithAbs.ofAbs ((equivMathlibTilt p K).symm x)) =
      PreTilt.untiltFraction 𝒪[K] p _ K x := by
  -- both sides are multiplicative, preserve zero and agree on `PreTilt O_K p`
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := PreTilt 𝒪[K] p) x
  have hsharp (z : PreTilt 𝒪[K] p) :
      uniformTilt.coeffMonoidWithZeroHom p K 0
        (WithAbs.ofAbs ((equivMathlibTilt p K).symm (algebraMap _ _ z))) = z.untilt := by
    simp
  rw [← uniformTilt.coe_coeffMonoidWithZeroHom]
  simp only [map_div₀, WithAbs.ofAbs_div, hsharp, PreTilt.untiltFraction_algebraMap,
    Algebra.algebraMap_ofSubsemiring_apply]

/-- *The untilt is the sharp map.* For {lean}`y` in the tilt {lean}`tiltField p K`, the value
{name}`PreTilt.untiltFraction` of the corresponding element of Mathlib's tilt is the zeroth term
$`y^\sharp` of {lean}`y`. -/
@[simp]
theorem untiltFraction_equivMathlibTilt (y : tiltField p K) :
    PreTilt.untiltFraction 𝒪[K] p _ K (equivMathlibTilt p K y) =
      uniformTilt.coeff p K 0 (WithAbs.ofAbs y) := by
  rw [← coeff_zero_equivMathlibTilt_symm, RingEquiv.symm_apply_apply]

/-- *Mathlib's tilt as compatible sequences.* The {lean}`n`-th term of the sequence attached to an
element {lean}`x` of Mathlib's tilt is $`(x^{1/p^n})^\sharp`. -/
theorem coeff_equivMathlibTilt_symm
    (x : Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p) (n : ℕ) :
    uniformTilt.coeff p K n (WithAbs.ofAbs ((equivMathlibTilt p K).symm x)) =
      PreTilt.untiltFraction 𝒪[K] p _ K ((frobeniusEquiv _ p).symm^[n] x) := by
  -- `x` is the `p ^ n`-th power of its `p ^ n`-th root `y`, and `(y ^ p ^ n)ₙ = y₀ = y♯`
  set y := (frobeniusEquiv _ p).symm^[n] x
  have hx : x = y ^ p ^ n := (iterate_frobeniusEquiv_symm_pow_p_pow _ _ x n).symm
  have h := uniformTilt.coeff_pow_p_pow (WithAbs.ofAbs ((equivMathlibTilt p K).symm y)) 0 n
  rw [zero_add] at h
  rw [hx, map_pow, WithAbs.ofAbs_pow, map_pow, h, coeff_zero_equivMathlibTilt_symm]

/-- The {lean}`n`-th term of the sequence attached to an element {lean}`x` of
$`\operatorname{PreTilt}(O_K, p)` is the untilt $`(x^{1/p^n})^\sharp` of its $`p^n`-th root. -/
theorem coeff_equivMathlibTilt_symm_algebraMap (x : PreTilt 𝒪[K] p) (n : ℕ) :
    uniformTilt.coeff p K n (WithAbs.ofAbs ((equivMathlibTilt p K).symm (algebraMap _ _ x))) =
      (((frobeniusEquiv (PreTilt 𝒪[K] p) p).symm^[n] x).untilt : K) := by
  rw [coeff_equivMathlibTilt_symm, ← RingHom.map_iterate_frobeniusEquiv_symm,
    PreTilt.untiltFraction_algebraMap, Algebra.algebraMap_ofSubsemiring_apply]

/-- The norm of the tilt, transported to Mathlib's tilt, is $`\|x^\sharp\|`. -/
@[simp]
theorem norm_equivMathlibTilt_symm
    (x : Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p) :
    ‖(equivMathlibTilt p K).symm x‖ = ‖PreTilt.untiltFraction 𝒪[K] p _ K x‖ := by
  rw [norm_def, WithAbs.equiv_apply, coeff_zero_equivMathlibTilt_symm]

end TauCeti.Perfectoid.tiltField
