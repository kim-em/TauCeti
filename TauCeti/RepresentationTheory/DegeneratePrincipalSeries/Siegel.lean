/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Modulus
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The degenerate principal series of the Siegel parabolic of a doubled hermitian space

Let $`E / F` be a quadratic étale algebra, $`(V, h)` a signed hermitian space over $`E` of rank
$`n`, and $`P = M N` the Siegel parabolic of the doubled space $`W = V \oplus (-V)` inside its
unitary similitude group $`\operatorname{GU}(W)` ({name}`LinearMap.siegelParabolic`). An element
$`p \in P` has a restriction $`\Delta(p)` to the diagonal ({name}`LinearMap.siegelDiagHom`) and a
multiplier $`\nu(p) \in F^x`. Fix a multiplicative map $`v : F \to \mathbb{R}\ge0`, such as the
normalized absolute value of a local field, and put $`|z|_E = v (N_{E/F} z)`. For a character
$`\chi : E^x \to \mathbb{C}^x` and $`s \in \mathbb{C}`, the unitary degenerate principal series of
Eischen–Harris–Li–Skinner is the normalized induction

$`I(\chi, s) = \operatorname{Ind}_P^{\operatorname{GU}(W)} \left(\chi(\det \Delta) \cdot \delta_{\mathrm{EHLS}}^{-s / n} \cdot |\nu|^{s n / 2}\right)`,

with $`\delta_{\mathrm{EHLS}} = |\det \Delta|_E^{n}`: the smooth functions $`f` on
$`\operatorname{GU}(W)` with
$`f(m g) = \delta(m)^{1 / 2} \chi(\det \Delta(m)) |\det \Delta(m)|_E^{-s} |\nu(m)|^{s n / 2} f(g)`
for $`m \in P`, where $`\delta` is the modulus character of $`P` and matrices act on row vectors, on
which $`\operatorname{GU}(W)` acts by right translation. Complex powers of positive reals are taken
with the real logarithm.

Eischen–Harris–Li–Skinner let matrices act on row vectors, so their matrix products compose maps in
the opposite order. Here maps compose as functions, and their group is identified with the matrix
group through $`M \mapsto p^{-1}`, where $`p` is the map $`x \mapsto x M`, as in
{name}`TauCeti.SignedHermitianSpace.siegelModulus_inv`. Under this identification the Levi element
$`m(B, \lambda)` of Eischen–Harris–Li–Skinner, acting by $`B` on the diagonal with multiplier
$`\lambda`, becomes $`p^{-1}` for the map $`p` with $`\Delta(p) = B` and $`\nu(p) = \lambda`. So the
covariance character in this file,
{forward}`TauCeti.SignedHermitianSpace.siegelNormalizedCharacter`, is

$`p \mapsto \delta(p)^{1 / 2} \cdot \chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s} \cdot |\nu(p)|^{-s n / 2}`,

and its value at $`p^{-1}` is the displayed formula of Eischen–Harris–Li–Skinner at $`m(B, \lambda)`
({forward}`TauCeti.SignedHermitianSpace.coe_siegelNormalizedCharacter_inv_eq`). With the computation
$`\delta(p) = |\nu(p)|^{-n^2} |\det \Delta(p)|_E^{n}` of the modulus character
({name}`TauCeti.SignedHermitianSpace.siegelModulus_eq`), the covariance is

$`\chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s + n / 2} \cdot |\nu(p)|^{-(s n / 2 + n^2 / 2)}`

({forward}`TauCeti.SignedHermitianSpace.coe_siegelNormalizedCharacter_eq`). On the unitary group,
$`\nu(p) = 1`, the factor in $`\nu` disappears
({forward}`TauCeti.SignedHermitianSpace.coe_siegelInducingCharacter_eq_of_snd_eq_one`), and at
$`s = 0` only the half-modulus and $`\chi(\det \Delta)` remain.

The induced representation {forward}`TauCeti.SignedHermitianSpace.siegelDegeneratePrincipalSeries`
is the smooth part of the coinduction of this character from $`P` to $`\operatorname{GU}(W)`, as in
{name (scope := "TauCeti.RepresentationTheory.Smooth.Induction")}`TauCeti.SmoothRep.indFunctor`, for
the topology of $`\operatorname{GU}(W)` as a subgroup of the linear automorphisms of $`W`
({name}`TauCeti.instTopologicalSpaceLinearEquiv`) times $`F^x`. Smooth here means invariant on the
right under an open subgroup, so this is $`I(\chi, s)` for non-archimedean $`F`, where
$`\operatorname{GU}(W)` is totally disconnected. The characters above make sense for any $`v`, but
over an archimedean $`F` the open-stabilizer vectors are not the smooth (Casselman–Wallach)
induction $`I(\chi, s)`, which is a different object not constructed here.

## Main definitions

* {forward}`TauCeti.SignedHermitianSpace.siegelInducingCharacter`: the inducing character
  $`p \mapsto \chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s} \cdot |\nu(p)|^{-s n / 2}` of
  the Siegel parabolic.
* {forward}`TauCeti.SignedHermitianSpace.siegelNormalizedCharacter`: its product with the square
  root $`\delta^{1 / 2}` of the modulus character.
* {forward}`TauCeti.SignedHermitianSpace.siegelDegeneratePrincipalSeries`: the degenerate principal
  series $`I(\chi, s)` for non-archimedean $`F`, the functions on $`\operatorname{GU}(W)` with open
  stabilizer under right translation and this left covariance under $`P`.

## Main results

* {forward}`TauCeti.SignedHermitianSpace.coe_siegelNormalizedCharacter_eq`,
  {forward}`TauCeti.SignedHermitianSpace.coe_siegelNormalizedCharacter_inv_eq`: the covariance
  character in the function and the row-vector conventions.
* {forward}`TauCeti.SignedHermitianSpace.siegelNormalizedCharacter_eq_one_of_mem_siegelRadical`: the
  covariance character is trivial on the unipotent radical.
* {forward}`TauCeti.SignedHermitianSpace.coe_siegelNormalizedCharacter_eq_of_abs_eq_one`: where
  $`|\nu|` and $`|\det \Delta|_E` are trivial, the covariance character is $`\chi(\det \Delta)^{-1}`
  for every $`s`.
* {forward}`TauCeti.SignedHermitianSpace.coe_siegelInducingCharacter_eq_of_snd_eq_one`: on the
  unitary group the multiplier factor drops out.
* {forward}`TauCeti.SignedHermitianSpace.coe_siegelInducingCharacter_eq_mul_of_twist`: replacing
  $`\chi` by $`\chi \cdot |\cdot|_E^{t}` multiplies the inducing character by
  $`|\det \Delta|_E^{-t}`, and leaves the half-modulus unchanged.
* {forward}`TauCeti.SignedHermitianSpace.siegelDegeneratePrincipalSeries_apply_mul`: the left
  covariance
  $`f(p g) = \delta(p)^{1 / 2} \chi(\det \Delta(p))^{-1} |\det \Delta(p)|_E^{s} |\nu(p)|^{-s n / 2} f(g)`
  of the vectors of $`I(\chi, s)`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, _p-adic L-functions for unitary groups_,
  Forum Math. Pi 8 (2020), §4.1.2 and §4.3.1, (54).
* S. Gelbart, I. Piatetski-Shapiro and S. Rallis, *Explicit constructions of automorphic
  L-functions*, Lecture Notes in Math. 1254 (1987), Part A.
-/

public section

open Module
open scoped NNReal

namespace TauCeti.SignedHermitianSpace

section Characters

variable {F E V : Type*} [CommRing F] [CommRing E] [StarRing E] [Algebra F E] [AddCommGroup V]
  [Module E V] {ε : ℤˣ} (H : SignedHermitianSpace E V (starRingEnd E) ε)

variable (F)

/-- The positive real $`|\det \Delta(p)|_E = v (N_{E/F} (\det \Delta(p)))` of an element $`p` of the
Siegel parabolic, as a character. -/
private noncomputable def siegelDetAbs (v : F →*₀ ℝ≥0) : H.form.siegelParabolic F →* ℝ≥0ˣ :=
  (Units.map (v : F →* ℝ≥0)).comp <| (Units.map (Algebra.norm F : E →* F)).comp <|
    LinearEquiv.det.comp (H.form.siegelDiagHom F)

private theorem coe_siegelDetAbs_apply (v : F →*₀ ℝ≥0) (p : H.form.siegelParabolic F) :
    ((H.siegelDetAbs F v p : ℝ≥0ˣ) : ℝ≥0) =
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) := by
  simp [siegelDetAbs, LinearEquiv.coe_det]

/-- The positive real $`|\nu(p)| = v (\nu(p))` of the multiplier of an element $`p` of the Siegel
parabolic, as a character. -/
private noncomputable def siegelMultiplierAbs (v : F →*₀ ℝ≥0) :
    H.form.siegelParabolic F →* ℝ≥0ˣ :=
  (Units.map (v : F →* ℝ≥0)).comp <| (MonoidHom.snd _ _).comp (H.form.siegelParabolic F).subtype

private theorem coe_siegelMultiplierAbs_apply (v : F →*₀ ℝ≥0) (p : H.form.siegelParabolic F) :
    ((H.siegelMultiplierAbs F v p : ℝ≥0ˣ) : ℝ≥0) =
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) := by
  simp [siegelMultiplierAbs]

/-- *The inducing character of the degenerate principal series.* For a multiplicative
$`v : F \to \mathbb{R}\ge0`, a character {lean}`χ` of $`E^x` and $`s \in \mathbb{C}`, the character
$`p \mapsto \chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s} \cdot |\nu(p)|^{-s n / 2}` of the
Siegel parabolic of $`V \oplus (-V)`, where {lean}`V` has rank $`n`, $`\Delta(p)` is the restriction
of $`p` to the diagonal, $`\nu(p)` its multiplier, and $`|z|_E = v (N_{E/F} z)`. In the row-vector
convention of Eischen–Harris–Li–Skinner, which replaces $`p` by $`p^{-1}`, this is their inducing
character $`\chi(\det \Delta) \delta_{\mathrm{EHLS}}^{-s / n} |\nu|^{s n / 2}`
({forward}`coe_siegelInducingCharacter_inv_apply`). -/
noncomputable def siegelInducingCharacter (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ) :
    H.form.siegelParabolic F →* ℂˣ :=
  (χ.comp (LinearEquiv.det.comp (H.form.siegelDiagHom F)))⁻¹ *
    ((MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id s).toMonoidHom.comp (H.siegelDetAbs F v) *
      ((MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id
        (-(s * finrank E V / 2))).toMonoidHom.comp (H.siegelMultiplierAbs F v)

@[simp]
theorem coe_siegelInducingCharacter_apply (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : H.form.siegelParabolic F) :
    (H.siegelInducingCharacter F v χ s p : ℂ) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ)⁻¹ *
        ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) : ℝ) :
          ℂ) ^ s *
        ((v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) : ℝ) : ℂ) ^ (-(s * finrank E V / 2)) := by
  simp [siegelInducingCharacter, MonoidHom.coe_cpowCharacter_apply, coe_siegelDetAbs_apply,
    coe_siegelMultiplierAbs_apply]

/-- *The inducing character in the row-vector convention.* At $`p^{-1}`, the inducing character is
$`\chi(\det \Delta(p)) \cdot |\det \Delta(p)|_E^{-s} \cdot |\nu(p)|^{s n / 2}`. With matrices acting
on row vectors, as in Eischen–Harris–Li–Skinner, $`p^{-1}` is their Levi element $`m(B, \lambda)`
with $`B = \Delta(p)` and $`\lambda = \nu(p)`, and this is their inducing character
$`\chi(\det B) \delta_{\mathrm{EHLS}}^{-s / n} |\lambda|^{s n / 2}` for
$`\delta_{\mathrm{EHLS}} = |\det B|_E^{n}`. -/
theorem coe_siegelInducingCharacter_inv_apply (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : H.form.siegelParabolic F) :
    (H.siegelInducingCharacter F v χ s p⁻¹ : ℂ) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ) *
        ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) : ℝ) :
          ℂ) ^ (-s) *
        ((v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) : ℝ) : ℂ) ^ (s * finrank E V / 2) := by
  rw [map_inv, Units.val_inv_eq_inv_val, coe_siegelInducingCharacter_apply]
  simp only [Complex.cpow_neg, mul_inv, inv_inv]

/-- *The inducing character on the unitary group.* On the elements of the Siegel parabolic of
multiplier $`1` the factor $`|\nu|^{-s n / 2}` is trivial, and the inducing character is
$`\chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s}`. -/
theorem coe_siegelInducingCharacter_eq_of_snd_eq_one (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : H.form.siegelParabolic F) (hp : (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 = 1) :
    (H.siegelInducingCharacter F v χ s p : ℂ) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ)⁻¹ *
        ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) : ℝ) :
          ℂ) ^ s := by
  simp [hp]

/-- At $`s = 0` the inducing character is $`\chi(\det \Delta)^{-1}`. -/
@[simp]
theorem siegelInducingCharacter_zero (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) :
    H.siegelInducingCharacter F v χ 0 =
      (χ.comp (LinearEquiv.det.comp (H.form.siegelDiagHom F)))⁻¹ :=
  MonoidHom.ext fun p ↦ Units.ext <| by simp

/-- *Twisting the character of $`E^x`.* Replacing {lean}`χ` by $`\chi \cdot |\cdot|_E^{t}`
multiplies the inducing character by $`|\det \Delta(p)|_E^{-t}`: it changes the exponent of the
determinant by {lean}`t`, and leaves the multiplier factor unchanged. -/
theorem coe_siegelInducingCharacter_eq_mul_of_twist (v : F →*₀ ℝ≥0) {χ χ' : Eˣ →* ℂˣ} {t : ℂ}
    (h : ∀ z : Eˣ, (χ' z : ℂ) = χ z * ((v (Algebra.norm F (z : E)) : ℝ) : ℂ) ^ t) (s : ℂ)
    (p : H.form.siegelParabolic F) :
    (H.siegelInducingCharacter F v χ' s p : ℂ) =
      H.siegelInducingCharacter F v χ s p *
        ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) : ℝ) :
          ℂ) ^ (-t) := by
  rw [coe_siegelInducingCharacter_apply, coe_siegelInducingCharacter_apply, h,
    LinearEquiv.coe_det, mul_inv, Complex.cpow_neg _ t]
  ring

end Characters

section Normalized

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

variable (F)

/-- *The normalized inducing character of the degenerate principal series.* The product
$`p \mapsto \delta(p)^{1 / 2} \cdot \chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s} \cdot |\nu(p)|^{-s n / 2}`
of the square root of the modulus character $`\delta = \operatorname{siegelModulus}(F, v)` of the
Siegel parabolic with the inducing character {lean}`H.siegelInducingCharacter F v χ s`. It is the
left covariance of the vectors of the normalized induction $`I(\chi, s)`. -/
noncomputable def siegelNormalizedCharacter (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ) :
    H.form.siegelParabolic F →* ℂˣ :=
  ((MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id (1 / 2)).toMonoidHom.comp
    (H.siegelModulus F v).toHomUnits * H.siegelInducingCharacter F v χ s

@[simp]
theorem coe_siegelNormalizedCharacter_apply (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : H.form.siegelParabolic F) :
    (H.siegelNormalizedCharacter F v χ s p : ℂ) =
      ((H.siegelModulus F v p : ℝ) : ℂ) ^ (1 / 2 : ℂ) * H.siegelInducingCharacter F v χ s p := by
  simp [siegelNormalizedCharacter]

/-- At $`s = 0` the normalized inducing character is $`\delta^{1 / 2} \cdot \chi(\det \Delta)^{-1}`.
-/
theorem coe_siegelNormalizedCharacter_zero_apply (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ)
    (p : H.form.siegelParabolic F) :
    (H.siegelNormalizedCharacter F v χ 0 p : ℂ) =
      ((H.siegelModulus F v p : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ)⁻¹ := by
  simp [coe_siegelNormalizedCharacter_apply, siegelInducingCharacter_zero]

/-- The normalized inducing character is trivial on the unipotent radical. -/
theorem siegelNormalizedCharacter_eq_one_of_mem_siegelRadical (v : F →*₀ ℝ≥0)
    (χ : Eˣ →* ℂˣ) (s : ℂ) (p : H.form.siegelParabolic F)
    (hp : (p : ((V × V) ≃ₗ[E] V × V) × Fˣ) ∈ H.form.siegelRadical F) :
    H.siegelNormalizedCharacter F v χ s p = 1 :=
  Units.ext <| by
    rw [coe_siegelNormalizedCharacter_apply, H.siegelModulus_eq_one_of_mem_siegelRadical v p hp,
      coe_siegelInducingCharacter_apply, H.form.siegelDiagHom_eq_one_of_mem_siegelRadical F p hp,
      (LinearMap.mem_siegelRadical_iff.1 hp).2.1]
    simp

end Normalized

section Formula

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Nontrivial E] [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

/-- *The normalized inducing character.* For a quadratic étale algebra $`E / F` and a signed
hermitian space {lean}`V` over {lean}`E` of rank $`n`, the normalized inducing character of the
Siegel parabolic of $`V \oplus (-V)` is
$`p \mapsto \chi(\det \Delta(p))^{-1} \cdot |\det \Delta(p)|_E^{s + n / 2} \cdot |\nu(p)|^{-(s n / 2 + n^2 / 2)}`.
-/
theorem coe_siegelNormalizedCharacter_eq
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : H.form.siegelParabolic F) :
    (H.siegelNormalizedCharacter F v χ s p : ℂ) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ)⁻¹ *
        ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) : ℝ) :
          ℂ) ^ (s + finrank E V / 2) *
        ((v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) : ℝ) : ℂ) ^
          (-(s * finrank E V / 2 + finrank E V ^ 2 / 2)) := by
  -- the modulus character is `|ν| ^ (-n ^ 2) |det Δ|_E ^ n` as a character to `ℝ≥0ˣ`
  have hδ : (H.siegelModulus F v).toHomUnits p =
      (H.siegelMultiplierAbs F v p)⁻¹ ^ finrank E V ^ 2 * H.siegelDetAbs F v p ^ finrank E V :=
    Units.ext <| by
      simp [H.siegelModulus_eq hfix ht, coe_siegelDetAbs_apply, coe_siegelMultiplierAbs_apply]
  have hx : ((v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) : ℝ) : ℂ) ≠ 0 := by
    simp
  have hy : ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) :
      ℝ) : ℂ) ≠ 0 := by
    simpa [coe_siegelDetAbs_apply] using (H.siegelDetAbs F v p).ne_zero
  simp only [siegelNormalizedCharacter, MonoidHom.mul_apply, MonoidHom.comp_apply, hδ, map_mul,
    map_pow, map_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    coe_siegelInducingCharacter_apply]
  simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, MonoidHom.id_apply,
    MonoidHom.coe_cpowCharacter_apply,
    coe_siegelDetAbs_apply, coe_siegelMultiplierAbs_apply]
  -- merge the powers of each nonzero base into a single exponent
  simp only [inv_pow, ← Complex.cpow_nat_mul, Nat.cast_pow, mul_one_div, neg_add,
    Complex.cpow_add _ _ hx, Complex.cpow_add _ _ hy, Complex.cpow_neg]
  ring

/-- *The normalized inducing character in the row-vector convention.* At $`p^{-1}`, the normalized
inducing character is
$`\chi(\det \Delta(p)) \cdot |\det \Delta(p)|_E^{-(s + n / 2)} \cdot |\nu(p)|^{s n / 2 + n^2 / 2}`.
With matrices acting on row vectors, as in Eischen–Harris–Li–Skinner, $`p^{-1}` is their Levi
element $`m(B, \lambda)` with $`B = \Delta(p)` and $`\lambda = \nu(p)`, and this is the covariance
$`\delta(m(B, \lambda))^{1 / 2} \chi(\det B) \delta_{\mathrm{EHLS}}^{-s / n} |\lambda|^{s n / 2}` of
$`I(\chi, s)`, with $`\delta(m(B, \lambda)) = |\lambda|^{n^2} |\det B|_E^{-n}` and
$`\delta_{\mathrm{EHLS}} = |\det B|_E^{n}`. -/
theorem coe_siegelNormalizedCharacter_inv_eq
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : H.form.siegelParabolic F) :
    (H.siegelNormalizedCharacter F v χ s p⁻¹ : ℂ) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ) *
        ((v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) : ℝ) :
          ℂ) ^ (-(s + finrank E V / 2)) *
        ((v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) : ℝ) : ℂ) ^
          (s * finrank E V / 2 + finrank E V ^ 2 / 2) := by
  rw [map_inv, Units.val_inv_eq_inv_val, H.coe_siegelNormalizedCharacter_eq hfix ht]
  simp only [Complex.cpow_neg, mul_inv, inv_inv]

/-- *The normalized inducing character where the absolute values are trivial.* If $`|\nu(p)| = 1`
and $`|\det \Delta(p)|_E = 1`, as for every element of a compact subgroup when {lean}`v` is
continuous, then the modulus character is trivial at {lean}`p` and the normalized inducing character
at {lean}`p` is $`\chi(\det \Delta(p))^{-1}`, whatever {lean}`s` is. -/
theorem coe_siegelNormalizedCharacter_eq_of_abs_eq_one
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    {p : H.form.siegelParabolic F} (hν : v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1)
    (hdet : v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1) :
    (H.siegelNormalizedCharacter F v χ s p : ℂ) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ)⁻¹ := by
  rw [H.coe_siegelNormalizedCharacter_eq hfix ht, hν, hdet]
  simp

end Formula

section Induction

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Invertible (2 : E)] [Module.Free E V] [Module.Finite E V] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace F] [ContinuousMul F]

variable (F)

/-- *The degenerate principal series $`I(\chi, s)`* of the unitary similitude group
$`\operatorname{GU}(W)` of the doubled space $`W = V \oplus (-V)`, induced from the Siegel parabolic
$`P`: the smooth vectors of the coinduction to $`\operatorname{GU}(W)` of the normalized inducing
character {lean}`H.siegelNormalizedCharacter F v χ s` of $`P`. Its vectors are the functions $`f` on
$`\operatorname{GU}(W)`, invariant on the right under an open subgroup, with
$`f(p g) = \delta(p)^{1 / 2} \chi(\det \Delta(p))^{-1} |\det \Delta(p)|_E^{s} |\nu(p)|^{-s n / 2} f(g)`
for $`p \in P` ({forward}`siegelDegeneratePrincipalSeries_apply_mul`), and $`\operatorname{GU}(W)`
acts by right translation. This is the smooth induction of
{name (scope := "TauCeti.RepresentationTheory.Smooth.Induction")}`TauCeti.SmoothRep.indFunctor`,
where $`\operatorname{GU}(W)` carries the topology of a subgroup of the linear automorphisms of $`W`
times $`F^x`. It is $`I(\chi, s)` for a non-archimedean local field {lean}`F`, where
$`\operatorname{GU}(W)` is totally disconnected; over an archimedean {lean}`F` the open-stabilizer
vectors are not the smooth induction $`I(\chi, s)`, which is a different object. -/
noncomputable def siegelDegeneratePrincipalSeries (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ) :
    Subrepresentation (Representation.coind
      ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F)).subtype
      (Representation.ofLinearCharacter ((H.siegelNormalizedCharacter F v χ s).comp
        (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F) : _ →* _)))) :=
  Representation.smoothVectors _

variable {F}

/-- Two vectors of $`I(\chi, s)` are equal if they are equal as functions on
$`\operatorname{GU}(W)`. -/
@[ext]
theorem siegelDegeneratePrincipalSeries_ext {v : F →*₀ ℝ≥0} {χ : Eˣ →* ℂˣ} {s : ℂ}
    {f f' : H.siegelDegeneratePrincipalSeries F v χ s} (h : ∀ g, f.val.val g = f'.val.val g) :
    f = f' :=
  Subtype.ext (Subtype.ext (funext h))

/-- A coinduced function lies in $`I(\chi, s)` exactly when its stabilizer under right translation
is open. -/
theorem mem_siegelDegeneratePrincipalSeries_iff {v : F →*₀ ℝ≥0} {χ : Eˣ →* ℂˣ} {s : ℂ}
    {f : Representation.coindV
      ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F)).subtype
      (Representation.ofLinearCharacter ((H.siegelNormalizedCharacter F v χ s).comp
        (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F) : _ →* _)))} :
    f ∈ H.siegelDegeneratePrincipalSeries F v χ s ↔
      IsOpen ((Representation.coind _ _).stabilizer f : Set (H.form.doubled.similitudeGroup F)) :=
  Representation.mem_smoothVectors_iff

/-- *The covariance of the degenerate principal series.* A vector {lean}`f` of $`I(\chi, s)`
satisfies
$`f(p g) = \delta(p)^{1 / 2} \chi(\det \Delta(p))^{-1} |\det \Delta(p)|_E^{s} |\nu(p)|^{-s n / 2} f(g)`
for every {lean}`p` in the Siegel parabolic and every $`g \in \operatorname{GU}(W)`. The explicit
value of the character is {name}`coe_siegelNormalizedCharacter_eq`, and
{name}`coe_siegelNormalizedCharacter_inv_eq` in the row-vector convention of
Eischen–Harris–Li–Skinner. -/
theorem siegelDegeneratePrincipalSeries_apply_mul (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (f : H.siegelDegeneratePrincipalSeries F v χ s) (p : H.form.siegelParabolic F)
    (g : H.form.doubled.similitudeGroup F) :
    f.val.val (Subgroup.inclusion (H.form.siegelParabolic_le F) p * g) =
      H.siegelNormalizedCharacter F v χ s p * f.val.val g := by
  have hp : ((Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F)).symm p :
      H.form.doubled.similitudeGroup F) = Subgroup.inclusion (H.form.siegelParabolic_le F) p :=
    Subtype.ext (by simp)
  simpa [hp] using Representation.mem_coindV.1 f.val.property
    ((Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F)).symm p) g

/-- The unitary similitude group acts on $`I(\chi, s)` by right translation. -/
@[simp]
theorem siegelDegeneratePrincipalSeries_toRepresentation_apply (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ)
    (s : ℂ) (g x : H.form.doubled.similitudeGroup F)
    (f : H.siegelDegeneratePrincipalSeries F v χ s) :
    ((H.siegelDegeneratePrincipalSeries F v χ s).toRepresentation g f).val.val x =
      f.val.val (x * g) := by
  rw [Subrepresentation.coe_toRepresentation_apply, Representation.coe_coind_apply]

end Induction

end TauCeti.SignedHermitianSpace
