/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.RingTheory.FractionalIdeal.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The partial zeta function of an ideal class as a sum over the fundamental cone

Let $`J` be a nonzero integral ideal of a number field $`K`, and let $`\mathfrak{K}` be the ideal
class of $`J^{-1}`. The integral ideals of $`\mathfrak{K}` are the ideals $`\mathfrak{b}` with
$`\mathfrak{b} J` principal, and $`\mathfrak{b} \mapsto \mathfrak{b} J` matches them with the
principal ideals $`(a)` divisible by $`J`, that is with the nonzero $`a \in J` up to units.
Mathlib's fundamental cone is a fundamental domain for the units modulo torsion, so each such ideal
has exactly $`w = \#\mu(K)` generators in the cone. Since
$`N(\mathfrak{b} J) = N(\mathfrak{b}) N(J)` and $`N((a)) = |N(a)|`, the partial zeta function of
$`\mathfrak{K}` is, for $`\operatorname{Re} s > 1`,

$`\zeta(\mathfrak{K}, s) = \sum_{\mathfrak{b} \in \mathfrak{K}} N(\mathfrak{b})^{-s} = N(J)^s / w \cdot \sum_{x \in \sigma(J) \cap \operatorname{cone}} |N(x)|^{-s}`

({forward (full := TauCeti.LFunctions.LSeries_rayClassCoeff_one_eq_tsum_idealSet)}`LSeries_rayClassCoeff_one_eq_tsum_idealSet`),
where $`\sigma(J) \cap \operatorname{cone}` is Mathlib's
{name}`NumberField.mixedEmbedding.fundamentalCone.idealSet` applied to $`K` and $`J`. This is
Neukirch's (5.3)–(5.4): it turns the Dirichlet series of an ideal class into a sum over the points
of a lattice in a fundamental domain for the units, which is the sum that the theta series of that
lattice, integrated over a fundamental domain on the norm-one hypersurface, produces in Hecke's
proof of the functional equation. Here $`\zeta(\mathfrak{K}, s)` is the Dirichlet series of the
class indicator {name (full := TauCeti.LFunctions.rayClassCoeff)}`rayClassCoeff` of $`c` for the
trivial modulus {name (full := TauCeti.GlobalNumberFields.Modulus.one)}`Modulus.one`, the ray
class $`c` of the trivial modulus being the class of $`J^{-1}`.

The restriction to the cone, or to some other fundamental domain for the units, cannot be dropped.
In positive unit rank every nonzero element of an ideal has infinitely many distinct unit multiples
in that ideal, all generating the same principal ideal, so the sum of $`N((a))^{-s}` over all
nonzero $`a` of a nonzero ideal does not converge for any $`s`
({name}`NumberField.Units.not_summable_absNorm_of_rank_pos`). A construction that sums over all the
points of the lattice, such as the radial Mellin transform of the theta series with a single
parameter, therefore cannot produce a partial zeta function once the unit rank is positive.

## Main results

* {forward}`TauCeti.LFunctions.hasSum_norm_cpow_idealLattice_fundamentalCone` and
  {forward}`TauCeti.LFunctions.tsum_absNorm_cpow_eq_mul_tsum_idealLattice_fundamentalCone`: for an
  invertible fractional ideal $`I` and $`\operatorname{Re} s > 1`, the sum of $`|N(x)|^{-s}` over
  the points of $`\operatorname{idealLattice}(K, I)` in $`\operatorname{fundamentalCone}(K)` is
  $`w N(I)^{-s}` times the sum of $`N(\mathfrak{b})^{-s}` over the nonzero integral ideals
  $`\mathfrak{b}` of class $`[I]^{-1}`.
* {forward}`TauCeti.LFunctions.hasSum_norm_cpow_idealSet`: the integral-ideal specialization over
  $`\operatorname{idealSet}(K, J)`.
* {forward}`TauCeti.LFunctions.LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup` and
  {forward}`TauCeti.LFunctions.LSeries_rayClassCoeff_one_eq_tsum`: the Dirichlet series of a
  trivial-modulus ray class as a sum over ideals in its class.
* {forward}`TauCeti.LFunctions.sum_tsum_mk0_eq_dedekindZeta`: the partial zeta functions of the
  ideal classes sum to the Dedekind zeta function.
* {forward}`TauCeti.LFunctions.LSeries_rayClassCoeff_one_eq_tsum_idealSet`: Neukirch's (5.3)–(5.4),
  the Dirichlet series of the class of $`J^{-1}` as a sum over the points of $`J` in the fundamental
  cone.
* {forward}`TauCeti.LFunctions.hasSum_norm_cpow_fundamentalCone_inter_idealLattice`: the same for an
  invertible fractional ideal $`I`, as the sum of $`|N(x)|^{-s}` over the points of the lattice of
  $`I` in the fundamental cone.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, (5.3) and (5.4).
-/

public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units Ideal Submodule TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### Sum over the fundamental-cone points of a fractional-ideal lattice -/

/-- *Sum of $`|N(x)|^{-s}` over the points of an ideal lattice in {lean}`fundamentalCone K`.* For
$`\operatorname{Re} s > 1`, the fundamental-cone lattice sum of an invertible fractional ideal
{lean}`I` is $`w N(I)^{-s}` times the ideal sum over $`[I]^{-1}`. -/
theorem hasSum_norm_cpow_idealLattice_fundamentalCone (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun x : {x : idealLattice K I // (x : mixedSpace K) ∈ fundamentalCone K} ↦
        ((mixedEmbedding.norm (x : mixedSpace K) : ℝ) : ℂ) ^ (-s))
      ((torsionOrder K : ℂ) *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ (-s) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹},
          (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  let F : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹} → ℂ :=
    fun 𝔟 ↦ ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ (-s) *
      (absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s)
  have hFn : Summable fun 𝔟 ↦ ‖F 𝔟‖ := by
    have hsum : Summable fun 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹} ↦
        (absNorm (𝔟.val : Ideal (𝓞 K)) : ℝ) ^ (-s.re) :=
      ((summable_absNorm_rpow_ideal_iff (K := K)).mpr hs).subtype _
    refine (hsum.mul_left ‖((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ (-s)‖).congr fun 𝔟 ↦ ?_
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (absNorm_pos_of_nonZeroDivisors 𝔟.val),
      Complex.neg_re]
  have h1 : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
  have hprod : HasSum
      (fun p : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹} × torsion K ↦
        F p.1 * 1)
      ((∑' 𝔟, F 𝔟) * ∑' _ : torsion K, (1 : ℂ)) := by
    rw [tsum_mul_tsum_of_summable_norm hFn h1]
    exact (summable_mul_of_summable_norm hFn h1).hasSum
  have hval : (torsionOrder K : ℂ) * ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ (-s) *
      (∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹},
        (absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
        (∑' 𝔟, F 𝔟) * ∑' _ : torsion K, (1 : ℂ) := by
    rw [tsum_const, torsionOrder, nsmul_eq_mul, mul_one, tsum_mul_left]
    ring
  rw [hval]
  refine (idealLatticeFundamentalConeEquiv I).hasSum_iff.mp (hprod.congr_fun fun p ↦ ?_)
  rw [Function.comp_apply, coe_idealLatticeFundamentalConeEquiv, norm_unit_smul,
    norm_mixedEmbedding_coneGen, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    Complex.ofReal_ratCast, mul_one]
  simp only [F, mul_comm]

/-- *Ideal-class sum in $`[I]^{-1}` as a sum over
$`\operatorname{idealLattice}(K, I) \cap \operatorname{fundamentalCone}(K)`* for
$`\operatorname{Re} s > 1`, Neukirch (5.3)–(5.4). -/
theorem tsum_absNorm_cpow_eq_mul_tsum_idealLattice_fundamentalCone
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    (∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹},
        (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s /
        (torsionOrder K : ℂ) *
        ∑' x : {x : idealLattice K I // (x : mixedSpace K) ∈ fundamentalCone K},
          ((mixedEmbedding.norm (x : mixedSpace K) : ℝ) : ℂ) ^ (-s) := by
  have hI0 : ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_pos I.ne_zero).ne'
  have hIs : ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ s ≠ 0 := by
    rw [ne_eq, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hI0 h.1
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  rw [(hasSum_norm_cpow_idealLattice_fundamentalCone I hs).tsum_eq, Complex.cpow_neg]
  field_simp

/-! ### The ideals of the class of $`J^{-1}` -/

private theorem tsum_mk0_eq_inv_mk0 (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    (∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk0 J)⁻¹},
        (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))},
        (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  have h (𝔟 : (Ideal (𝓞 K))⁰) :
      ClassGroup.mk0 𝔟 = (ClassGroup.mk0 J)⁻¹ ↔
        IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K))) := by
    rw [eq_inv_iff_mul_eq_one, ← map_mul, ClassGroup.mk0_eq_one_iff (𝔟 * J).property,
      Submonoid.coe_mul]
  exact (Equiv.subtypeEquivRight h).tsum_eq fun 𝔟 ↦ (absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s)

/-- *The sum over the points of {lean}`J` in the fundamental cone.* For $`\operatorname{Re} s > 1`,
the sum of $`|N(x)|^{-s}` over the points $`x` of the fundamental cone that are images of elements
of {lean}`J` (Mathlib's {lean}`idealSet K J`) is $`w N(J)^{-s}` times the sum of
$`N(\mathfrak{b})^{-s}` over the nonzero integral ideals $`\mathfrak{b}` with $`\mathfrak{b} J`
principal, the ideals of the class of $`J^{-1}`; here $`w = \#\mu(K)` is {lean}`torsionOrder K`. -/
theorem hasSum_norm_cpow_idealSet (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦ ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s))
      (torsionOrder K * (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))},
          (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  have h := (idealSetEquivIdealLatticeFundamentalCone K J).hasSum_iff.mpr
    (hasSum_norm_cpow_idealLattice_fundamentalCone (FractionalIdeal.mk0 K J) hs)
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    ClassGroup.mk_mk0, tsum_mk0_eq_inv_mk0 J s] at h
  exact h.congr_fun fun a ↦ by simp

/-! ### The Dirichlet series of an ideal class -/

/-- *The Dirichlet series of a trivial-modulus ray class as a sum over its ideal class.* For
$`\operatorname{Re} s > 1`, the Dirichlet series of a class {lean}`c` of the trivial modulus is the
sum of $`N(\mathfrak{b})^{-s}` over the nonzero integral ideals $`\mathfrak{b}` with
{name}`ClassGroup.mk0` 𝔟 equal to {lean}`oneEquivClassGroup c`. -/
theorem LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup (c : RayClassGroup (Modulus.one K))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s =
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = oneEquivClassGroup c},
        (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  classical
  rw [LSeries_normCoeff K (summable_idealTerm_of_bounded_of_one_lt_re
    (norm_rayClassCoeff_le_one (Modulus.one K) c) hs)]
  refine Eq.symm ((tsum_subtype {𝔟 : (Ideal (𝓞 K))⁰ |
    ClassGroup.mk0 𝔟 = oneEquivClassGroup c}
      fun 𝔟 ↦ (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)).trans (tsum_congr fun 𝔟 ↦ ?_))
  have hcop : (Modulus.one K).IsCoprimeTo (𝔟 : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp <| by
      rw [← integralIdealsPrimeToOneEquiv_symm_apply_coe 𝔟]
      exact (integralIdealsPrimeToOneEquiv.symm 𝔟).property
  have hclass : idealClass (Modulus.one K) ⟨𝔟, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ = c ↔
      ClassGroup.mk0 𝔟 = oneEquivClassGroup c := by
    rw [← oneEquivClassGroup.apply_eq_iff_eq, oneEquivClassGroup_idealClass]
    have heq : (⟨𝔟, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ :
        integralIdealsPrimeTo (Modulus.one K)) = integralIdealsPrimeToOneEquiv.symm 𝔟 :=
      Subtype.ext (integralIdealsPrimeToOneEquiv_symm_apply_coe 𝔟).symm
    rw [heq, Equiv.apply_symm_apply]
  rw [idealTerm_def, rayClassCoeff_apply_of_isCoprimeTo c hcop, Set.indicator_apply]
  by_cases h : ClassGroup.mk0 𝔟 = oneEquivClassGroup c
  · simp [hclass.mpr h, h, Complex.cpow_neg]
  · simp [mt hclass.mp h, h]

/-- *The partial zeta functions of the ideal classes sum to the Dedekind zeta function.* For
$`\operatorname{Re} s > 1`, summing $`\sum_{\mathfrak{b} \in C} N(\mathfrak{b})^{-s}` over the ideal
classes $`C` gives $`\zeta_K(s)`. -/
theorem sum_tsum_mk0_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = C},
      (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) = dedekindZeta K s := by
  have := Fintype.ofFinite (RayClassGroup (Modulus.one K))
  rw [← sum_LSeries_rayClassCoeff_one hs]
  exact (Fintype.sum_equiv oneEquivClassGroup.toEquiv _ _
    fun c ↦ LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup c hs).symm

/-- *The Dirichlet series of an ideal class as a sum over ideals.* For $`\operatorname{Re} s > 1`,
the Dirichlet series of the class {lean}`c` of the trivial modulus, the ideal class of $`J^{-1}`, is
the sum of $`N(\mathfrak{b})^{-s}` over the nonzero integral ideals $`\mathfrak{b}` with
$`\mathfrak{b} J` principal. -/
theorem LSeries_rayClassCoeff_one_eq_tsum {c : RayClassGroup (Modulus.one K)}
    (J : (Ideal (𝓞 K))⁰) (hJ : idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm J) =
      c⁻¹) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s =
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))},
        (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  have hc : oneEquivClassGroup c = (ClassGroup.mk0 J)⁻¹ := by
    rw [← inv_inv c, map_inv, ← hJ, oneEquivClassGroup_idealClass, Equiv.apply_symm_apply]
  rw [LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup c hs, hc, tsum_mk0_eq_inv_mk0 J s]

/-- *The Dirichlet series of an ideal class as a sum over the fundamental cone*, Neukirch (5.3) and
(5.4). For a nonzero integral ideal {lean}`J` whose class is the inverse of the class {lean}`c` of
the trivial modulus, and $`\operatorname{Re} s > 1`,

$`\zeta(c, s) = N(J)^s / w \cdot \sum_{x \in \sigma(J) \cap \operatorname{cone}} |N(x)|^{-s}`,

where the sum runs over the points of Mathlib's fundamental cone that are images of elements of
{lean}`J` and $`w = \#\mu(K)` is {lean}`torsionOrder K`. -/
theorem LSeries_rayClassCoeff_one_eq_tsum_idealSet {c : RayClassGroup (Modulus.one K)}
    (J : (Ideal (𝓞 K))⁰) (hJ : idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm J) =
      c⁻¹) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s =
      (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s / torsionOrder K *
        ∑' a : idealSet K J, ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s) := by
  rw [LSeries_rayClassCoeff_one_eq_tsum J hJ hs, ← tsum_mk0_eq_inv_mk0 J s,
    ← ClassGroup.mk_mk0 K J,
    tsum_absNorm_cpow_eq_mul_tsum_idealLattice_fundamentalCone (FractionalIdeal.mk0 K J) hs,
    FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    ← (idealSetEquivIdealLatticeFundamentalCone K J).tsum_eq]
  simp only [coe_idealSetEquivIdealLatticeFundamentalCone]

/-! ### Fractional ideals -/

/-- *The sum over the points of a fractional ideal in the fundamental cone.* For an invertible
fractional ideal {lean}`I` whose class is the inverse of the class {lean}`c` of the trivial modulus,
and $`\operatorname{Re} s > 1`, the sum of $`|N(x)|^{-s}` over the points $`x` of the lattice of
{lean}`I` in the fundamental cone is $`w N(I)^{-s} \zeta(c, s)`, where $`w = \#\mu(K)` is
{lean}`torsionOrder K`. For a nonzero integral ideal
{name}`LSeries_rayClassCoeff_one_eq_tsum_idealSet` is the corresponding {name}`tsum` identity. -/
theorem hasSum_norm_cpow_fundamentalCone_inter_idealLattice {c : RayClassGroup (Modulus.one K)}
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hI : rayClassMk (Modulus.one K) ((idealsPrimeToEquiv Modulus.support_one).symm I) = c⁻¹)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : ↥(fundamentalCone K ∩ (idealLattice K I : Set (mixedSpace K))) ↦
        ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s))
      (torsionOrder K * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℂ) ^ (-s) *
        LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s) := by
  let e : {x : idealLattice K I // (x : mixedSpace K) ∈ fundamentalCone K} ≃
      ↥(fundamentalCone K ∩ (idealLattice K I : Set (mixedSpace K))) :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x : mixedSpace K ↦ x ∈ idealLattice K I)
      (fun x : mixedSpace K ↦ x ∈ fundamentalCone K)).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm)
  have hc : oneEquivClassGroup c = (ClassGroup.mk K I)⁻¹ := by
    rw [← inv_inv c, map_inv, ← hI, oneEquivClassGroup_rayClassMk, idealsPrimeToEquiv_symm_apply]
  have h := (e.hasSum_iff (f := fun a :
      ↥(fundamentalCone K ∩ (idealLattice K I : Set (mixedSpace K))) ↦
        ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s))).mp
    (hasSum_norm_cpow_idealLattice_fundamentalCone I hs)
  rwa [← hc, ← LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup c hs] at h

end TauCeti.LFunctions
