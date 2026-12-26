/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.FormalGroup.ExponentTwo.Coordinates
public import TauCeti.RingTheory.FormalGroup.ExponentTwo.Iso
-- Proof-only: the powers-of-`b` dichotomy, graded normalised logarithms and evaluation of weighted
-- homogeneous polynomials in graded rings.
import TauCeti.Data.Nat.Pow
import TauCeti.RingTheory.FormalGroup.ExponentTwo.Graded
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal formal group law of exponent two

A commutative formal group law $`F` over a commutative ring $`R` with $`[2]_F = 0` has a normalised
logarithm $`g_F(X) = X + \sum_{i \ge 1} a_i X^{i + 1}` with $`a_{2^k - 1} = 0` for every $`k \ge 1`
({name}`FormalGroup.exponentTwoLog`), and $`F(X, Y) = g_F^{-1}(g_F(X) + g_F(Y))`
({name}`FormalGroup.inv_smul_𝔾ₐ_eq`). Conversely, if $`2 = 0` in $`R`, every strict coordinate
$`g = X + \sum a_i X^{i + 1}` with $`a_{2^k - 1} = 0` is the normalised logarithm of the formal
group law $`g^{-1}(g(X) + g(Y))`, which has exponent two because $`2 X = 0`
({name}`FormalGroup.exponentTwoLog_inv_smul_𝔾ₐ`). So formal group laws of exponent two over $`R` are
classified by the free families $`(a_i)_{i \notin \{2^k - 1\}}`, and they are represented by the
polynomial ring

  $`\mathbb{F}_2[a_i : i \ge 1, i \ne 2^k - 1]`

({forward}`TauCeti.ExponentTwoLazardRing`). With $`a_i` in degree $`i`, this is the universal graded
ring for formal group laws of exponent two whose formal parameter has degree one, the grading of the
formal group law of a real orientation in homological degrees: graded ring homomorphisms out of it
correspond to the formal group laws whose coefficient of $`X^i Y^j` has degree $`i + j - 1`. Quillen
identified this ring with the unoriented bordism ring $`MO_*`, the formal group law being that of
the canonical real orientation of $`MO`.

## Main definitions

* {forward}`TauCeti.ExponentTwoLazardRing`: the polynomial ring
  $`\mathbb{F}_2[a_i : i \ge 1, i \ne 2^k - 1]`.
* {forward}`TauCeti.ExponentTwoLazardRing.log`: the universal normalised logarithm
  $`X + \sum a_i X^{i + 1}`, as a strict formal coordinate.
* {forward}`TauCeti.ExponentTwoLazardRing.formalGroup`: the universal formal group law of exponent
  two, $`\log^{-1}(\log(X) + \log(Y))`.
* {forward}`TauCeti.ExponentTwoLazardRing.lift`: the bijection between commutative formal group laws
  of exponent two over $`R` and ring homomorphisms from {forward}`TauCeti.ExponentTwoLazardRing` to
  $`R`.
* {forward}`TauCeti.ExponentTwoLazardRing.grading`: the grading with $`a_i` in degree $`i`.
* {forward}`TauCeti.ExponentTwoLazardRing.gradedLift`: the graded version of
  {forward (full := TauCeti.ExponentTwoLazardRing.lift)}`lift`.

## Main results

* {forward}`TauCeti.ExponentTwoLazardRing.map_lift`: the universal formal group law base-changes
  along {forward}`TauCeti.ExponentTwoLazardRing.lift` of $`F` to $`F`.
* {forward}`TauCeti.ExponentTwoLazardRing.lift_mem_iff`:
  {forward}`TauCeti.ExponentTwoLazardRing.lift` of $`F` is graded exactly when the coefficient of
  $`X^i Y^j` in $`F` has degree $`i + j - 1`.
* {forward}`TauCeti.ExponentTwoLazardRing.coeff_log_mem_grading`,
  {forward}`TauCeti.ExponentTwoLazardRing.coeff_formalGroup_mem_grading`: the coefficient of $`X^n`
  in the universal normalised logarithm has degree $`n - 1`, and that of $`X^i Y^j` in the universal
  formal group law has degree $`i + j - 1`.

## References

* D. Quillen, _On the formal group laws of unoriented and complex cobordism theory_, Bull. Amer.
  Math. Soc. 75 (1969).
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1.
-/

public section

noncomputable section

open TauCeti

namespace TauCeti

/-- The indices $`i \ge 1` with $`i + 1` not a power of two, those of the free coefficients $`a_i`
of the normalised logarithm $`X + \sum a_i X^{i + 1}` of a formal group law of exponent two. -/
abbrev ExponentTwoLazardRing.Index : Type :=
  {i : ℕ+ // ∀ k : ℕ, (i : ℕ) + 1 ≠ 2 ^ k}

/-- The *universal ring for formal group laws of exponent two*: the polynomial ring
$`\mathbb{F}_2[a_i : i \ge 1, i \ne 2^k - 1]` over {forward_lean}`𝔽₂ = ZMod 2`. Ring homomorphisms
out of it are the commutative formal group laws $`F` with $`[2]_F = 0`
({forward}`TauCeti.ExponentTwoLazardRing.lift`), $`a_i` being sent to the coefficient of
$`X^{i + 1}` in the normalised logarithm of $`F`. -/
abbrev ExponentTwoLazardRing : Type :=
  MvPolynomial ExponentTwoLazardRing.Index (ZMod 2)

namespace ExponentTwoLazardRing

open MvPolynomial

variable {R : Type*} [CommRing R]

open scoped Classical in
/-- The coefficients of the universal normalised logarithm: $`a_i` for $`i + 1` not a power of two,
and $`0` otherwise. -/
private def logCoeffs (i : ℕ+) : ExponentTwoLazardRing :=
  if h : ∀ k : ℕ, (i : ℕ) + 1 ≠ 2 ^ k then X ⟨i, h⟩ else 0

/-- The *universal normalised logarithm* $`X + \sum a_i X^{i + 1}` over
{name}`ExponentTwoLazardRing`, with $`a_i = 0` when $`i + 1` is a power of two. -/
def log : FormalCoordinate ExponentTwoLazardRing :=
  FormalCoordinate.ofStrictCoeffs logCoeffs

/-- The universal normalised logarithm has the generator $`a_i` as its coefficient of $`X^{i + 1}`.
-/
@[simp]
theorem coeff_succ_log (i : Index) : PowerSeries.coeff (i.val + 1) log.toPowerSeries = X i := by
  simp [log, logCoeffs, i.property]

/-- The coefficient of $`X^{n + 2}` in the universal normalised logarithm is the generator
$`a_{n + 1}` when $`n + 2` is not a power of two. -/
private theorem coeff_add_two_log {n : ℕ} (hn : ∀ k : ℕ, n + 1 + 1 ≠ 2 ^ k) :
    PowerSeries.coeff (n + 1 + 1) log.toPowerSeries =
      X ⟨n.succPNat, by simpa [Nat.succPNat_coe] using hn⟩ := by
  rw [← coeff_succ_log, Nat.succPNat_coe]

/-- The universal normalised logarithm has linear coefficient $`1`. -/
@[simp]
theorem coeff_one_log : PowerSeries.coeff 1 log.toPowerSeries = 1 :=
  FormalCoordinate.coeff_one_ofStrictCoeffs _

/-- The universal normalised logarithm has no term of degree $`2^k` for $`k \ge 1`. -/
theorem coeff_two_pow_log {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff (2 ^ k) log.toPowerSeries = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ+, (i : ℕ) + 1 = 2 ^ k :=
    ⟨⟨2 ^ k - 1, by have := Nat.one_lt_two_pow hk.ne'; omega⟩,
      Nat.sub_add_cancel Nat.one_le_two_pow⟩
  rw [← hi, log, FormalCoordinate.coeff_succ_ofStrictCoeffs]
  simp [logCoeffs, hi]

/-- The *universal formal group law of exponent two*, $`\log^{-1}(\log(X) + \log(Y))` for the
universal normalised logarithm {name}`log`. -/
def formalGroup : FormalGroup ExponentTwoLazardRing :=
  log⁻¹ • FormalGroup.𝔾ₐ

/-- The universal formal group law of exponent two is the transport of the additive formal group
law along the inverse of the universal normalised logarithm. -/
theorem formalGroup_def : formalGroup = log⁻¹ • FormalGroup.𝔾ₐ :=
  (rfl)

instance : formalGroup.IsComm :=
  FormalGroup.instIsCommSMul _ _

/-- The universal formal group law has exponent two: $`[2](X) = 0`. -/
theorem nsmulSeries_two_formalGroup : formalGroup.nsmulSeries 2 = 0 :=
  FormalGroup.nsmulSeries_smul_𝔾ₐ_eq_zero log⁻¹ (CharP.cast_eq_zero _ 2)

/-- Every base change of the universal formal group law of exponent two has exponent two. -/
@[simp]
theorem nsmulSeries_two_map_formalGroup (f : ExponentTwoLazardRing →+* R) :
    (formalGroup.map f).nsmulSeries 2 = 0 := by
  rw [← FormalGroup.map_nsmulSeries, nsmulSeries_two_formalGroup, map_zero]

/-- The normalised logarithm of the universal formal group law is the universal normalised
logarithm. -/
@[simp]
theorem exponentTwoLog_formalGroup :
    formalGroup.exponentTwoLog nsmulSeries_two_formalGroup = log.toPowerSeries :=
  FormalGroup.exponentTwoLog_inv_smul_𝔾ₐ log CharTwo.two_eq_zero coeff_one_log
    fun _ ↦ coeff_two_pow_log

/-- A ring homomorphism out of {name}`ExponentTwoLazardRing` is determined by its base change of the
universal formal group law. -/
theorem hom_ext {f g : ExponentTwoLazardRing →+* R}
    (h : formalGroup.map f = formalGroup.map g) : f = g := by
  -- The base change of `log` along `f` is the normalised logarithm of `formalGroup.map f`.
  have hlog (f : ExponentTwoLazardRing →+* R) := FormalGroup.map_exponentTwoLog _
    nsmulSeries_two_formalGroup f
  have key : log.toPowerSeries.map f = log.toPowerSeries.map g := by
    rw [← exponentTwoLog_formalGroup, hlog, hlog]
    congr 1
  refine ringHom_ext (fun r ↦ RingHom.congr_fun (RingHom.ext_zmod (f.comp C) (g.comp C)) r)
    fun i ↦ ?_
  simpa using congrArg (PowerSeries.coeff ((i.val : ℕ) + 1)) key

/-- The base change of the universal normalised logarithm along {lean}`f` is the series
$`g = X + \cdots` without terms of degree $`2^k`, $`k \ge 1`, whose coefficient of $`X^{i + 1}` is
$`f (a_i)`. -/
private theorem toPowerSeries_map_log_eq (f : ExponentTwoLazardRing →+* R) {g : PowerSeries R}
    (h₀ : PowerSeries.constantCoeff g = 0) (h₁ : PowerSeries.coeff 1 g = 1)
    (hp : ∀ k, 0 < k → PowerSeries.coeff (2 ^ k) g = 0)
    (hX : ∀ i : Index, f (X i) = PowerSeries.coeff ((i.val : ℕ) + 1) g) :
    (FormalCoordinate.map f log).toPowerSeries = g := by
  ext (_ | _ | n)
  · simp [h₀]
  · simp [h₁]
  · rw [FormalCoordinate.toPowerSeries_map, PowerSeries.coeff_map]
    obtain hn | ⟨k, hk0, hk⟩ := Nat.forall_ne_pow_or_exists_pos_eq_pow (by omega : n + 1 + 1 ≠ 1)
    · rw [coeff_add_two_log hn, hX, Nat.succPNat_coe, Nat.succ_eq_add_one]
    · rw [hk, coeff_two_pow_log hk0, hp k hk0, map_zero]

/-- The homomorphism classifying {lean}`F`, sending $`a_i` to the coefficient of $`X^{i + 1}` in the
normalised logarithm of {lean}`F`. It is defined on $`\mathbb{F}_2`-coefficients since $`2 = 0` in
{lean}`R`. -/
private def liftHom (F : FormalGroup R) [F.IsComm] (hF : F.nsmulSeries 2 = 0) :
    ExponentTwoLazardRing →+* R :=
  eval₂Hom (ZMod.castHom (ringChar.dvd (F.natCast_eq_zero_of_nsmulSeries_eq_zero hF)) R)
    fun i ↦ PowerSeries.coeff ((i.val : ℕ) + 1) (F.exponentTwoLog hF)

private theorem map_liftHom (F : FormalGroup R) [F.IsComm] (hF : F.nsmulSeries 2 = 0) :
    formalGroup.map (liftHom F hF) = F := by
  rw [formalGroup, FormalGroup.map_smul, map_inv, FormalGroup.map_𝔾ₐ]
  exact F.inv_smul_𝔾ₐ_eq hF (toPowerSeries_map_log_eq _ (by simp) (by simp)
    (fun k hk ↦ F.coeff_two_pow_exponentTwoLog hF hk) fun i ↦ eval₂Hom_X' _ _ _)

/-- *The universal property of {name}`ExponentTwoLazardRing`*: commutative formal group laws $`F`
over {lean}`R` with $`[2]_F = 0` correspond to ring homomorphisms
{lean}`ExponentTwoLazardRing →+* R`. The homomorphism attached to $`F` sends $`a_i` to the
coefficient of $`X^{i + 1}` in the normalised logarithm of $`F`
({forward}`TauCeti.ExponentTwoLazardRing.lift_X`), and the formal group law attached to $`f` is the
base change of the universal formal group law along $`f`. Both sides are empty unless $`2 = 0` in
{lean}`R`. -/
def lift : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ≃ (ExponentTwoLazardRing →+* R)
    where
  toFun F := have := F.property.1; liftHom F.val F.property.2
  invFun f := ⟨formalGroup.map f, inferInstance, nsmulSeries_two_map_formalGroup f⟩
  left_inv F := have := F.property.1; Subtype.ext (map_liftHom F.val F.property.2)
  right_inv _ := hom_ext (map_liftHom _ _)

/-- The homomorphism classifying {lean}`F` sends $`a_i` to the coefficient of $`X^{i + 1}` in the
normalised logarithm of {lean}`F`. -/
@[simp]
theorem lift_X (F : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0}) (i : Index) :
    lift F (X i) =
      PowerSeries.coeff ((i.val : ℕ) + 1) (@FormalGroup.exponentTwoLog _ _ F.val F.property.1
          F.property.2) :=
  eval₂Hom_X' _ _ i

/-- The formal group law classified by {lean}`f` is the base change of the universal formal group
law along {lean}`f`. -/
@[simp]
theorem coe_lift_symm (f : ExponentTwoLazardRing →+* R) :
    (lift.symm f).val = formalGroup.map f :=
  (rfl)

/-- The universal formal group law base-changes along {lean}`lift F` to {lean}`F`. -/
@[simp]
theorem map_lift (F : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0}) :
    formalGroup.map (lift F) = F.val := by
  rw [← coe_lift_symm, Equiv.symm_apply_apply]

/-- *Naturality of {name}`lift`*: the homomorphism classifying the base change of {lean}`F` along
{lean}`g : R →+* S` is {lean}`g` composed with the homomorphism classifying {lean}`F`. -/
theorem lift_map {S : Type*} [CommRing S]
    (F : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0}) (g : R →+* S) :
    lift ⟨F.val.map g, have := F.property.1; inferInstance,
      by rw [← FormalGroup.map_nsmulSeries, F.property.2, map_zero]⟩ = g.comp (lift F) :=
  hom_ext <| by rw [map_lift, ← FormalGroup.map_comp, map_lift]

section Graded

open MvPolynomial

/-- The *grading of {name}`ExponentTwoLazardRing`* with the generator $`a_i` in degree $`i`: the
degree of the coefficient of $`X^{i + 1}` in the normalised logarithm of the formal group law of a
real orientation, in homological degrees. -/
abbrev grading (n : ℕ) : Submodule (ZMod 2) ExponentTwoLazardRing :=
  weightedHomogeneousSubmodule (ZMod 2) (fun i : Index ↦ (i.val : ℕ)) n

/-- An element of {name}`ExponentTwoLazardRing` has degree {lean}`n` exactly when it is a polynomial
in the $`a_i` that is homogeneous of degree {lean}`n` when $`a_i` has degree $`i`. -/
theorem mem_grading_iff {n : ℕ} {x : ExponentTwoLazardRing} :
    x ∈ grading n ↔ x.IsWeightedHomogeneous (fun i : Index ↦ (i.val : ℕ)) n :=
  mem_weightedHomogeneousSubmodule _ _ _ _

/-- {name}`ExponentTwoLazardRing` is graded by {name}`TauCeti.ExponentTwoLazardRing.grading`. -/
instance : GradedAlgebra grading :=
  weightedGradedAlgebra (ZMod 2) _

/-- The generator $`a_i` has degree {lean}`i`. -/
theorem X_mem_grading (i : Index) : X i ∈ grading i :=
  mem_grading_iff.2 (isWeightedHomogeneous_X _ _ i)

/-- The coefficient of $`X^n` in the universal normalised logarithm has degree $`n - 1`. -/
theorem coeff_log_mem_grading (n : ℕ) :
    PowerSeries.coeff n log.toPowerSeries ∈ grading (n - 1) := by
  -- The coefficients of `X⁰`, `X¹` and `X^(2ᵏ)` are `0`, `1` and `0`; the others are generators.
  rcases n with _ | _ | n
  · simp [zero_mem]
  · rw [zero_add, coeff_one_log]
    exact SetLike.GradedOne.one_mem (A := grading)
  · obtain hn | ⟨k, hk0, hk⟩ := Nat.forall_ne_pow_or_exists_pos_eq_pow (by omega : n + 1 + 1 ≠ 1)
    · rw [coeff_add_two_log hn, Nat.add_sub_cancel]
      convert X_mem_grading _ using 2
      exact (Nat.succPNat_coe n).symm
    · rw [hk, coeff_two_pow_log hk0]
      exact zero_mem _

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

/-- *The graded universal property of {name}`ExponentTwoLazardRing`*, pointwise: for a commutative
ring {lean}`A` graded by {lean}`𝒜`, the homomorphism classifying a commutative formal group law
{lean}`F` over {lean}`A` with $`[2]_F = 0` is graded exactly when the coefficient of every monomial
$`X^{d 0} Y^{d 1}` in {lean}`F` lies in $`\mathcal{A} (d 0 + d 1 - 1)`, that is, when the formal
parameter of {lean}`F` has degree one. -/
theorem lift_mem_iff (F : {F : FormalGroup A // F.IsComm ∧ F.nsmulSeries 2 = 0}) :
    (∀ ⦃n : ℕ⦄ ⦃x : ExponentTwoLazardRing⦄, x ∈ grading n → lift F x ∈ 𝒜 n) ↔
      ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d F.val.toPowerSeries ∈ 𝒜 (d.degree - 1) := by
  obtain ⟨F, hc, hF⟩ := F
  rw [← FormalGroup.forall_coeff_exponentTwoLog_mem_iff F hF]
  refine ⟨fun h n ↦ ?_, fun h n x hx ↦ ?_⟩
  · -- The normalised logarithm of `F` is the base change of `log` along `lift F`.
    rw [← toPowerSeries_map_log_eq (lift ⟨F, hc, hF⟩) (by simp) (by simp)
      (fun k hk ↦ F.coeff_two_pow_exponentTwoLog hF hk) (lift_X ⟨F, hc, hF⟩),
      FormalCoordinate.toPowerSeries_map, PowerSeries.coeff_map]
    exact h (coeff_log_mem_grading n)
  · -- `lift F` evaluates polynomials over `𝔽₂`, whose coefficients land in degree zero.
    have he : lift ⟨F, hc, hF⟩ =
        eval₂Hom ((lift ⟨F, hc, hF⟩).comp C) (lift ⟨F, hc, hF⟩ ∘ X) :=
      ringHom_ext (fun _ ↦ by simp) fun _ ↦ by simp
    rw [he, coe_eval₂Hom]
    refine (mem_grading_iff.1 hx).eval₂_mem (fun r ↦ ?_) fun i ↦ ?_
    · rw [← ZMod.natCast_zmod_val r, RingHom.comp_apply, map_natCast, map_natCast]
      exact SetLike.natCast_mem_graded _ _
    · simpa using h ((i.val : ℕ) + 1)

/-- The coefficient of $`X^{d 0} Y^{d 1}` in the universal formal group law has degree
$`d(0) + d(1) - 1`. -/
theorem coeff_formalGroup_mem_grading (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d formalGroup.toPowerSeries ∈ grading (d.degree - 1) := by
  -- The universal formal group law is classified by the identity, which is graded.
  have h : lift ⟨formalGroup, inferInstance, nsmulSeries_two_formalGroup⟩ = RingHom.id _ :=
    hom_ext (by rw [map_lift, FormalGroup.map_id])
  exact (lift_mem_iff (𝒜 := grading) _).1 (fun _ _ hx ↦ by rwa [h]) d

/-- *The graded universal property of {name}`ExponentTwoLazardRing`*: for a commutative ring
{lean}`A` graded by {lean}`𝒜`, graded ring homomorphisms out of {name}`ExponentTwoLazardRing`
correspond to commutative formal group laws $`F` over {lean}`A` with $`[2]_F = 0` whose coefficient
of every monomial $`X^{d 0} Y^{d 1}` lies in $`\mathcal{A} (d 0 + d 1 - 1)`. A formal group law
corresponds to the homomorphism {name}`TauCeti.ExponentTwoLazardRing.lift` classifying it. -/
def gradedLift :
    {F : FormalGroup A // F.IsComm ∧ F.nsmulSeries 2 = 0 ∧
      ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d F.toPowerSeries ∈ 𝒜 (d.degree - 1)} ≃
      (grading →+*ᵍ 𝒜) where
  toFun F :=
    { toRingHom := lift ⟨F.val, F.property.1, F.property.2.1⟩
      map_mem := fun hx ↦ (lift_mem_iff ⟨F.val, F.property.1, F.property.2.1⟩).2 F.property.2.2 hx }
  invFun φ := ⟨formalGroup.map φ.toRingHom, inferInstance, (lift.symm φ.toRingHom).property.2,
    (lift_mem_iff (lift.symm φ.toRingHom)).1 (by simpa using fun _ _ ↦ φ.map_mem)⟩
  left_inv F := Subtype.ext <| map_lift ⟨F.val, F.property.1, F.property.2.1⟩
  right_inv φ := GradedRingHom.ext fun x ↦
    DFunLike.congr_fun (lift.apply_symm_apply φ.toRingHom) x

/-- The graded homomorphism attached to {lean}`F` is the homomorphism classifying {lean}`F`. -/
@[simp]
theorem toRingHom_gradedLift (F : {F : FormalGroup A // F.IsComm ∧ F.nsmulSeries 2 = 0 ∧
      ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d F.toPowerSeries ∈ 𝒜 (d.degree - 1)}) :
    (gradedLift F).toRingHom = lift ⟨F.val, F.property.1, F.property.2.1⟩ :=
  (rfl)

/-- The graded homomorphism attached to {lean}`F` is, as a function, the homomorphism classifying
{lean}`F`. -/
@[simp]
theorem coe_gradedLift (F : {F : FormalGroup A // F.IsComm ∧ F.nsmulSeries 2 = 0 ∧
      ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d F.toPowerSeries ∈ 𝒜 (d.degree - 1)}) :
    ⇑(gradedLift F) = lift ⟨F.val, F.property.1, F.property.2.1⟩ :=
  (rfl)

/-- The formal group law attached to a graded homomorphism {lean}`φ` is the base change of the
universal formal group law along {lean}`φ`. -/
@[simp]
theorem coe_gradedLift_symm (φ : grading →+*ᵍ 𝒜) :
    (gradedLift.symm φ).val = formalGroup.map φ.toRingHom :=
  (rfl)

end Graded

end ExponentTwoLazardRing

end TauCeti
