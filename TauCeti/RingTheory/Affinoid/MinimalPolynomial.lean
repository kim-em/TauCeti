/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.SupSeminorm
public import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.Algebra.Polynomial.AlgebraMap

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal polynomials and the supremum seminorm

Let $`B` be an affinoid algebra over a complete nonarchimedean field $`K`, integral over a
$`K`-algebra $`A`, and let $`f : B` be a root of a monic polynomial
$`p = X^d + \sum_{i < d} a_i X^i` over $`A` which divides every polynomial over $`A` vanishing
at $`f`. Then the supremum seminorm of $`f` is the spectral value of $`p` for the supremum
seminorm of $`A`:

$`|f|\sup = \max_{i < d} |a_i|\sup^{1 / (d - i)}`.

For $`d = 0` both sides vanish, since then $`B = 0`.

The inequality $`\le` holds for every monic equation of $`f`, by
{name}`TauCeti.IsAffinoidAlgebra.supSeminorm_le_iSup_coeff_rpow_of_eval_eq_zero`. For $`\ge`, fix a
classical point $`x` of $`A` and a root $`\alpha` of the reduction of $`p` in an algebraic closure
of $`A / x`. Evaluation at $`\alpha` factors through $`A[f] \cong A[X] / (p)`, and its kernel is a
maximal ideal of $`A[f]` lying under a classical point $`y` of $`B`, at which $`|f(y)| = |\alpha|`.
Taking $`\alpha` of largest absolute value, the coefficients of the reduction satisfy
$`|a_i(x)| \le |f(y)|^{d - i}`, and in particular $`|a_i(x)|^{1 / (d - i)} \le |f|\sup`.

When $`A` is an integrally closed domain and $`B` is a torsion-free algebra, the minimal polynomial
of $`f` over $`A` satisfies these hypotheses. This applies to a finite injective map from a Tate
algebra into an affinoid algebra which is torsion-free over it, possibly with several components
or nilpotents, since Tate algebras are unique factorisation domains and hence integrally closed.
The statement with a divisibility hypothesis also applies without torsion-freeness when an
annihilating polynomial with the required divisibility property is supplied. Nilpotents in $`B`
are retained throughout.

## Main results

* {forward}`TauCeti.IsAffinoidAlgebra.exists_pointNorm_coeff_le_pointNorm_pow`: over each classical
  point $`x` of $`A` lies a classical point $`y` of $`B` with $`|a_i(x)| \le |f(y)|^{d - i}` for all
  $`i`.
* {forward}`TauCeti.IsAffinoidAlgebra.supSeminorm_eq_iSup_coeff_rpow_of_dvd`: $`|f|\sup` is the
  spectral value of a monic polynomial generating the annihilator of $`f`.
* {forward}`TauCeti.IsAffinoidAlgebra.supSeminorm_eq_iSup_minpoly_coeff_rpow`: $`|f|\sup` is the
  spectral value of the minimal polynomial of $`f` over an integrally closed domain.
* {forward}`TauCeti.IsAffinoidAlgebra.supSeminorm_smul_of_isTorsionFree`: scaling $`f` by an element
  $`a` of $`A` whose multiplication scales $`|\cdot|\sup` on $`A` multiplies $`|f|\sup` by
  $`|a|\sup`.

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §3.8.1,
  Proposition 7.
-/

public section

namespace TauCeti.IsAffinoidAlgebra

open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] {B : Type*} [CommRing B] [Algebra K B]
  [Algebra A B] [IsScalarTower K A B]

/-- A root {lean}`α` of {lean}`p` in a field {lean}`Ω` over {lean}`A`, whose kernel on {lean}`A` is
maximal, is the value of {lean}`f` at a classical point of {lean}`B`, provided {lean}`p` divides
every polynomial vanishing at {lean}`f`. -/
private theorem exists_pointNorm_eq_spectralNorm (hB : IsAffinoidAlgebra K B)
    [Algebra.IsIntegral A B] {f : B} {p : A[X]} (hdvd : ∀ q : A[X], aeval f q = 0 → p ∣ q)
    {Ω : Type*} [Field Ω] [Algebra A Ω] [Algebra K Ω] [IsScalarTower K A Ω]
    (hΩ : (RingHom.ker (algebraMap A Ω)).IsMaximal) {α : Ω} (hα : aeval α p = 0) :
    ∃ y : MaximalSpectrum B, pointNorm K y f = spectralNorm K Ω α := by
  -- Evaluation at `α` factors through `S = A[f]`, a quotient of `A[X]` by the annihilator of `f`.
  let S := (aeval (R := A) f).range
  let g : A[X] →ₐ[A] S := (aeval f).rangeRestrict
  have hg : Function.Surjective g := AlgHom.rangeRestrict_surjective _
  have hgval (q : A[X]) : (g q : B) = aeval f q := AlgHom.coe_codRestrict _ _ _ q
  have hker (q : A[X]) (hq : q ∈ RingHom.ker (g : A[X] →+* S)) : aeval α q = 0 := by
    have hfq : aeval f q = 0 := by
      rw [← hgval, show g q = 0 from RingHom.mem_ker.mp hq, ZeroMemClass.coe_zero]
    obtain ⟨r, rfl⟩ := hdvd q hfq
    rw [map_mul, hα, zero_mul]
  let χ : S →ₐ[A] Ω := (Ideal.Quotient.liftₐ (RingHom.ker (g : A[X] →+* S)) (aeval α) hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hg).symm.toAlgHom
  have hχ (q : A[X]) : χ (g q) = aeval α q := by
    have : (Ideal.quotientKerAlgEquivOfSurjective hg).symm (g q) = Ideal.Quotient.mk _ q := by
      rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
    simp only [χ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this]
    exact Ideal.Quotient.lift_mk _ _ _
  -- The kernel of `χ` is a maximal ideal of `S`, since `S` is integral over `A`.
  have : Algebra.IsIntegral A S := ⟨fun s ↦ (isIntegral_algHom_iff S.val Subtype.val_injective).mp
    (Algebra.IsIntegral.isIntegral (R := A) (s : B))⟩
  have hcomap : (RingHom.ker (χ : S →+* Ω)).comap (algebraMap A S) =
      RingHom.ker (algebraMap A Ω) := by
    ext a
    simp [RingHom.mem_ker]
  have := RingHom.ker_isPrime (χ : S →+* Ω)
  have hmax : (RingHom.ker (χ : S →+* Ω)).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A S)
      (fun s ↦ Algebra.IsIntegral.isIntegral (R := A) s) _ (hcomap ▸ hΩ)
  -- It lies under a classical point of `B`, which is integral over `S`.
  have : Algebra.IsIntegral S B := Algebra.IsIntegral.tower_top A
  obtain ⟨y, hy⟩ := hB.maximalSpectrumComap_surjective (S.val.restrictScalars K)
    (fun b ↦ Algebra.IsIntegral.isIntegral (R := S) b) Subtype.val_injective ⟨_, hmax⟩
  refine ⟨y, ?_⟩
  have hfS : f ∈ S := (AlgHom.mem_range _).mpr ⟨X, aeval_X f⟩
  have hfα : χ ⟨f, hfS⟩ = α := by
    rw [← aeval_X (R := A) α, ← hχ X]
    exact congrArg χ (Subtype.ext (by rw [hgval, aeval_X]))
  rw [← hfα, ← AlgHom.restrictScalars_apply K χ,
    ← pointNorm_eq_spectralNorm (x := ⟨_, hmax⟩) le_rfl, ← hy,
    hB.pointNorm_maximalSpectrumComap]
  simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val]

/-- *Coefficients of a minimal equation at a classical point.* Let {lean}`B` be an affinoid algebra
integral over {lean}`A`, and let $`f : B` be a root of a monic polynomial
$`p = X^d + \sum_{i < d} a_i X^i` over {lean}`A` of positive degree dividing every polynomial over
{lean}`A` which vanishes at {lean}`f`. Over each classical point {lean}`x` of {lean}`A` there is a
classical point $`y` of {lean}`B` with $`|a_i(x)| \le |f(y)|^{d - i}` for every $`i`. -/
theorem exists_pointNorm_coeff_le_pointNorm_pow (hB : IsAffinoidAlgebra K B)
    [Algebra.IsIntegral A B] {f : B} {p : A[X]} (hp : p.Monic)
    (hpos : 0 < p.natDegree) (hdvd : ∀ q : A[X], aeval f q = 0 → p ∣ q)
    (x : MaximalSpectrum A) :
    ∃ y : MaximalSpectrum B, ∀ i,
      pointNorm K x (p.coeff i) ≤ pointNorm K y f ^ (p.natDegree - i) := by
  classical
  have := hp.faithfulSMul_of_dvd hpos hdvd
  -- Compute the point norms at `x` in an algebraic closure `Ω` of the residue field.
  let := Ideal.Quotient.field x.asIdeal
  have := hB.finite_quotient_of_isIntegral (IsScalarTower.toAlgHom K A B)
    (fun b ↦ Algebra.IsIntegral.isIntegral (R := A) b) (FaithfulSMul.algebraMap_injective A B)
    x.asIdeal
  let Ω := AlgebraicClosure (A ⧸ x.asIdeal)
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K (A ⧸ x.asIdeal) Ω
  have hker : RingHom.ker (algebraMap A Ω) = x.asIdeal := by
    rw [IsScalarTower.algebraMap_eq A (A ⧸ x.asIdeal) Ω,
      RingHom.ker_comp_of_injective _ (algebraMap (A ⧸ x.asIdeal) Ω).injective,
      Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  -- A root `α` of `p` in `Ω` of largest absolute value is the value of `f` at a classical point
  -- `y` of `B`, and it bounds the coefficients of `p` at `x`.
  set P := p.map (algebraMap A Ω)
  have hP : P.Monic := hp.map _
  have hroots : Multiset.card P.roots = P.natDegree :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hne : P.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hroots, hp.natDegree_map]
    exact hpos
  obtain ⟨α, hαP, hαmax⟩ := P.roots.toFinset.exists_max_image (spectralMulAlgNorm K Ω) hne
  rw [Multiset.mem_toFinset] at hαP
  have hα : aeval α p = 0 := by
    rwa [mem_roots hP.ne_zero, IsRoot, eval_map_algebraMap] at hαP
  obtain ⟨y, hy⟩ := hB.exists_pointNorm_eq_spectralNorm hdvd (hker.symm ▸ x.isMaximal) hα
  refine ⟨y, fun i ↦ ?_⟩
  rw [pointNorm_eq_spectralNorm (ψ := IsScalarTower.toAlgHom K A Ω) hker.ge]
  have hM (β : Ω) (hβ : β ∈ P.roots) : spectralMulAlgNorm K Ω β ≤ pointNorm K y f := by
    rw [hy, ← spectralMulAlgNorm_def]
    exact hαmax β (Multiset.mem_toFinset.mpr hβ)
  have h := hP.apply_coeff_le_pow_of_card_roots (map_one _).le
    (fun a b ↦ by simpa only [spectralMulAlgNorm_def] using isNonarchimedean_spectralNorm a b)
    hroots hM i
  rwa [spectralMulAlgNorm_def, coeff_map, hp.natDegree_map] at h

/-- *The supremum seminorm is the spectral value of a minimal equation.* Let {lean}`B` be an
affinoid algebra integral over {lean}`A`, and let $`f : B` be a root of a monic polynomial
$`p = X^d + \sum_{i < d} a_i X^i` over {lean}`A` dividing every polynomial over {lean}`A` which
vanishes at {lean}`f`. Then $`|f|\sup = \max_{i < d} |a_i|\sup^{1 / (d - i)}`. -/
theorem supSeminorm_eq_iSup_coeff_rpow_of_dvd (hB : IsAffinoidAlgebra K B)
    [Algebra.IsIntegral A B] {p : A[X]} (hp : p.Monic) {f : B} (hf : aeval f p = 0)
    (hdvd : ∀ q : A[X], aeval f q = 0 → p ∣ q) :
    supSeminorm K f =
      ⨆ i : Fin p.natDegree, supSeminorm K (p.coeff i) ^ (1 / (p.natDegree - i : ℝ)) := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · -- A monic equation of degree zero forces `B = 0`.
    have : Subsingleton B := by
      rw [hp.natDegree_eq_zero.mp h0, map_one] at hf
      exact subsingleton_of_zero_eq_one hf.symm
    have : IsEmpty (Fin p.natDegree) := h0 ▸ Fin.isEmpty'
    rw [supSeminorm_eq_zero_of_subsingleton, Real.iSup_of_isEmpty]
  -- A nonzero element of `A` is not divisible by `p`, so `A` embeds into `B`.
  have := hp.faithfulSMul_of_dvd hpos hdvd
  have hcoeff (a : A) : supSeminorm K (algebraMap A B a) = supSeminorm K a :=
    hB.supSeminorm_map_of_isIntegral (IsScalarTower.toAlgHom K A B)
      (fun b ↦ Algebra.IsIntegral.isIntegral (R := A) b) (FaithfulSMul.algebraMap_injective A B) a
  refine le_antisymm ?_ (Real.iSup_le (fun i ↦ ?_) (supSeminorm_nonneg f))
  · have h := hB.supSeminorm_le_iSup_coeff_rpow_of_eval_eq_zero (hp.map (algebraMap A B))
      (f := f) (by rwa [eval_map_algebraMap])
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective A B)] at h
    simpa only [coeff_map, hcoeff] using h
  · have hle : supSeminorm K (p.coeff i) ≤ supSeminorm K f ^ (p.natDegree - i : ℕ) :=
      supSeminorm_le (pow_nonneg (supSeminorm_nonneg f) _) fun x ↦ by
        obtain ⟨y, hy⟩ := hB.exists_pointNorm_coeff_le_pointNorm_pow hp hpos hdvd x
        exact (hy i).trans (pow_le_pow_left₀ (pointNorm_nonneg f)
          (hB.pointNorm_le_supSeminorm y f) _)
    exact (Real.rpow_one_div_natCast_sub_le_iff (supSeminorm_nonneg _) (supSeminorm_nonneg f)
      i.isLt).mpr hle

/-- *The supremum seminorm is the spectral value of the minimal polynomial.* Let {lean}`B` be an
affinoid algebra which is integral and torsion-free over an integrally closed domain {lean}`A`. For
$`f : B` with minimal polynomial $`X^d + \sum_{i < d} a_i X^i` over {lean}`A`,
$`|f|\sup = \max_{i < d} |a_i|\sup^{1 / (d - i)}`. -/
theorem supSeminorm_eq_iSup_minpoly_coeff_rpow (hB : IsAffinoidAlgebra K B) [IsDomain A]
    [IsIntegrallyClosed A] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]
    (f : B) :
    supSeminorm K f = ⨆ i : Fin (minpoly A f).natDegree,
      supSeminorm K ((minpoly A f).coeff i) ^ (1 / ((minpoly A f).natDegree - i : ℝ)) :=
  have hf := Algebra.IsIntegral.isIntegral (R := A) f
  hB.supSeminorm_eq_iSup_coeff_rpow_of_dvd (minpoly.monic hf) (minpoly.aeval A f)
    fun _ ↦ (TauCeti.minpoly.isIntegrallyClosed_dvd_iff_of_isTorsionFree hf).mpr

/-- *Multiplicativity of the supremum seminorm under torsion-free integral scalar
multiplication.* Let {lean}`B` be an affinoid algebra which is integral and torsion-free
over an integrally closed domain {lean}`A`. If right multiplication by $`a : A` scales the supremum
seminorm on {lean}`A` (for instance when {lean}`A` is a Tate algebra), then
$`|a \cdot f|\sup = |a|\sup \cdot |f|\sup` for every $`f : B`. -/
theorem supSeminorm_smul_of_isTorsionFree (hB : IsAffinoidAlgebra K B) [IsDomain A]
    [IsIntegrallyClosed A] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]
    {a : A} (ha : ∀ x : A, supSeminorm K (x * a) = supSeminorm K x * supSeminorm K a)
    (f : B) :
    supSeminorm K (a • f) = supSeminorm K a * supSeminorm K f := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hf : IsIntegral A f := Algebra.IsIntegral.isIntegral (R := A) f
  have hpow (x : A) (n : ℕ) :
      supSeminorm K (x * a ^ n) = supSeminorm K x * supSeminorm K a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ha, ih, mul_assoc, pow_succ]
  set p := minpoly A f
  have hterm (i : Fin p.natDegree) :
      supSeminorm K ((p.scaleRoots a).coeff i) ^ (1 / (p.natDegree - i : ℝ)) =
        supSeminorm K a * supSeminorm K (p.coeff i) ^ (1 / (p.natDegree - i : ℝ)) := by
    have hpos : (0 : ℝ) < (p.natDegree : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr i.isLt)
    rw [coeff_scaleRoots, hpow, Real.mul_rpow (supSeminorm_nonneg _)
      (pow_nonneg (supSeminorm_nonneg _) _), ← Real.rpow_natCast (supSeminorm K a),
      ← Real.rpow_mul (supSeminorm_nonneg _), Nat.cast_sub i.isLt.le,
      mul_one_div_cancel hpos.ne', Real.rpow_one, mul_comm]
  trans (⨆ i : Fin p.natDegree,
    supSeminorm K ((p.scaleRoots a).coeff i) ^ (1 / (p.natDegree - i : ℝ)))
  · rw [hB.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := A) (a • f),
      TauCeti.minpoly.isIntegrallyClosed_smul_of_isTorsionFree ha0 hf]
    exact congrArg
      (fun n ↦ ⨆ i : Fin n, supSeminorm K ((p.scaleRoots a).coeff i) ^ (1 / (n - i : ℝ)))
      (natDegree_scaleRoots p a)
  · rw [hB.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := A) f,
      Real.mul_iSup_of_nonneg (supSeminorm_nonneg a)]
    exact congrArg iSup (funext hterm)

end TauCeti.IsAffinoidAlgebra
