/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TorusAutomorphism
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Basic
public import TauCeti.RingTheory.NovikovSeries.ExpLog
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.FixedPoint
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.RingTheory.NovikovSeries.Averaging
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit zeta function of a linear torus automorphism, refined by torsion labels

Let $`A \in \operatorname{GL}(\iota, \mathbb{Z})` act on the torus
$`\iota \to \operatorname{AddCircle}(p)`, $`p \ne 0`, by $`x \mapsto A \cdot x`, with
$`\det (1 - A^n) \ne 0` for every $`n \ge 1`, and let $`T = \mathbb{Z}^i / (1 - A) \mathbb{Z}^i`, a
finite group with $`|\det (1 - A)|` elements. A point $`y` of period $`n` carries the torsion label
$`\tau_n y \in T` ({name}`Matrix.torsionLabel`). For the mapping torus $`Y_A` of $`A`,
$`H_1(Y_A; \mathbb{Z}) \simeq T \times \mathbb{Z}`, and in these coordinates the class of the closed
orbit through $`y` is $`(\tau_n y, n)`
({name (scope := "TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Torus")}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`);
this file uses the labels as they are defined, and the orbit zeta function indexed by
$`H_1(Y_A; \mathbb{Z})` is deduced from its result in
{module -checked}`TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorusAutomorphism`.
This file computes the orbit zeta function of $`A` with each periodic orbit labelled by its torsion
label and its period, in the Novikov ring $`\operatorname{Nov}(K, T \times \mathbb{Z}, N)` with
$`N(c, n) = n`, over a commutative $`\mathbb{Q}`-algebra $`K`. With the Lefschetz signs
$`\operatorname{sgn} \det (1 - A^n)` of the iterates, the result is

$`\zeta = 1 + P (\zeta_A (e^{0, 1}) - 1)`,    $`P = |T|^{-1} \sum_{c \in T} e^{c, 0}`,

where $`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)` is the univariate zeta function of
$`A` ({forward}`AddCircle.orbitZeta_torsionLabel_eq`). Equivalently, for $`n \ge 1` every torsion
class $`c \in T` receives the same share $`[t^n] \zeta_A / |\det (1 - A)|` of the coefficient of
$`t^n` ({forward}`AddCircle.coeff_orbitZeta_torsionLabel`), while the constant term $`1` stays at
the class $`0`. So the refined zeta function is not the univariate one placed at the class $`0`, and
passing to the torsion labels divides each nonconstant coefficient of $`\zeta_A` evenly among the
classes.

The proof runs through the logarithm.

* *Fixed-point form.* The labels multiply along covers ({name}`Matrix.torsionLabel_mul`) and are
  constant along orbits ({name}`Matrix.torsionLabel_smulVecHom`), so the orbit logarithm is the sum
  of $`\operatorname{sgn} \det (1 - A^n) / n \cdot e^{\tau_n y, n}` over the points $`y` of period
  $`n` ({name}`TauCeti.NovikovSeries.hasSum_single_div_orbitLog`).
* *Equidistribution.* Every class of $`T` is the label of exactly
  $`|\det (1 + A + \cdots + A^{n-1})|` points of period $`n`
  ({name}`Matrix.finsum_comp_torsionLabel`), and
  $`\det (1 - A^n) = \det (1 + A + \cdots + A^{n-1}) \det (1 - A)` ({name}`Matrix.det_one_sub_pow`).
  So the coefficient of the logarithm at $`(c, n)` is $`\det (1 - A^n) / (n |\det (1 - A)|)` for
  every $`c`, and the logarithm is $`P` times the univariate logarithm
  $`\sum \det (1 - A^n) t^n / n` at $`t = e^{0, 1}`.
* *Idempotence.* $`P` is idempotent, so $`\exp(P(a)) = 1 + P(\exp a - 1)`
  ({name}`IsTopologicallyNilpotent.exp_mul_of_isIdempotentElem`,
  {name}`TauCeti.NovikovSeries.exp_finsum_single_mul_ofPowerSeries`).

For Arnold's cat map $`T` is trivial and $`P = 1`. For {forward_lean}`A = !![3, 1; 2, 1]`, with
$`\det A = 1` and $`\det (1 - A) = -2`, the group $`T` has two elements, and each receives half of
every nonconstant coefficient of $`\zeta_A = \det (1 - t A) / (1 - t)^2`.

## Main results

* {forward}`AddCircle.orbitZeta_torsionLabel_eq`: the torsion-labelled orbit zeta function is
  $`1 + P (\zeta_A (e^{0, 1}) - 1)`.
* {forward}`AddCircle.coeff_orbitZeta_torsionLabel`: its coefficient at $`(c, n)`, $`n \ge 1`, is
  $`[t^n] \zeta_A / |\det (1 - A)|`.

## References

* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158.
* M. Hutchings and Y.-J. Lee, _Circle-valued Morse theory and Reidemeister torsion_,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Filter Function TauCeti NovikovSeries
open scoped PowerSeries

namespace AddCircle

variable {p : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The torsion label and the period of a point $`y` of period $`n > 0` of $`x \mapsto A \cdot x`.
-/
private def periodicLabel (hp : p ≠ 0) {A : GL ι ℤ}
    (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
    (q : {q : ℕ × (ι → AddCircle p) // 0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2}) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ :=
  (Matrix.torsionLabel p (A : Matrix ι ι ℤ) q.val.1 (hA _ q.property.1) hp
    ⟨q.val.2, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 q.property.2⟩, q.val.1)

section TorsionZeta

variable (hp : p ≠ 0) {A : GL ι ℤ} (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
  (K : Type*) [CommRing K] [Algebra ℚ K]

/-- $`|S| \operatorname{sgn}(S D) / n = S D / (n |D|)` for $`D \ne 0` and $`n \ne 0`. -/
private theorem natAbs_nsmul_sign_mul_div {S D : ℤ} (hD : D ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    S.natAbs • (((SignType.sign (S * D) : ℤ) : ℚ) / n) = ((S * D : ℤ) : ℚ) / (n * D.natAbs) := by
  have key := Int.sign_mul_natAbs (S * D)
  rw [Int.sign_eq_sign, Int.natAbs_mul] at key
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hD' : (D.natAbs : ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 hD
  rw [nsmul_eq_mul, eq_div_iff (mul_ne_zero hn' hD')]
  conv_rhs => rw [← key]
  push_cast
  field_simp
  push_cast [Nat.cast_natAbs]
  ring

include hA in
/-- The group $`\mathbb{Z}^i / (1 - A) \mathbb{Z}^i` of torsion labels is finite, since
$`\det (1 - A) \ne 0`. The labels take values in the quotient by the additive subgroup underlying
the submodule $`(1 - A) \mathbb{Z}^i`, and the quotient by a submodule is by definition the quotient
by its underlying additive subgroup, so
{name}`Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero` applies as stated. -/
private theorem finite_torsionClasses :
    Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
  Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
    (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))

/-- *Equidistribution in the fixed-point sum.* The points of period $`n > 0`, each contributing
$`\operatorname{sgn} \det (1 - A^n) / n` at its torsion label and period, contribute
$`\det (1 - A^n) / (n |\det (1 - A)|)` at $`(c, n)`, for every torsion class {lean}`c`. -/
private theorem finsum_coeff_single_periodicLabel {n : ℕ} (hn : 0 < n)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    ∑ᶠ q : {q : ℕ × (ι → AddCircle p) // 0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2},
      (single (periodicLabel hp hA q) (algebraMap ℚ K
        ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ q.val.1).det : ℤ) / q.val.1)) :
        NovikovSeries K _ ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))).coeff
        (c, (n : ℤ)) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ) ^ n).det /
        (n * (1 - (A : Matrix ι ι ℤ)).det.natAbs)) := by
  classical
  -- Only the pairs `(n, y)` contribute at `(c, n)`; they are the points of the kernel of `1 - Aⁿ`.
  let e : ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker →
      {q : ℕ × (ι → AddCircle p) // 0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2} :=
    fun y ↦ ⟨(n, y), hn, (isPeriodicPt_generalLinearGroup_smul_iff p A n).2 y.property⟩
  have he : Injective e := fun y y' h ↦ Subtype.ext (congrArg (fun q ↦ q.val.2) h)
  have hsupp : (support fun q : {q : ℕ × (ι → AddCircle p) //
      0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2} ↦
      (single (periodicLabel hp hA q) (algebraMap ℚ K
        ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ q.val.1).det : ℤ) / q.val.1)) :
        NovikovSeries K _ ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))).coeff
        (c, (n : ℤ))) ⊆ Set.range e := by
    rintro ⟨⟨m, y⟩, hm, hy⟩ hq
    obtain rfl : m = n := by
      by_contra hmn
      refine hq (coeff_single_of_ne (fun h ↦ hmn ?_) _)
      have := congrArg Prod.snd h
      simp only [periodicLabel] at this
      omega
    exact ⟨⟨y, (isPeriodicPt_generalLinearGroup_smul_iff p A m).1 hy⟩, rfl⟩
  rw [← Set.indicator_eq_self.2 hsupp, ← finsum_mem_def, finsum_mem_range he]
  -- Each point `y` of period `n` contributes at its torsion label `τₙ y`.
  have hterm (y : ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
      (single (periodicLabel hp hA (e y)) (algebraMap ℚ K
        ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (e y).val.1).det : ℤ) / (e y).val.1)) :
        NovikovSeries K _ ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))).coeff
        (c, (n : ℤ)) =
      if Matrix.torsionLabel p (A : Matrix ι ι ℤ) n (hA n hn) hp y = c then
        algebraMap ℚ K ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ n).det : ℤ) / n) else 0 := by
    rw [coeff_single, Pi.single_apply]
    simp only [periodicLabel, e, Prod.mk.injEq, and_true, eq_comm (a := c)]
  simp only [hterm]
  rw [Matrix.finsum_comp_torsionLabel (A : Matrix ι ι ℤ) n (hA n hn) hp
    (fun c' ↦ if c' = c then
      algebraMap ℚ K ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ n).det : ℤ) / n) else 0),
    finsum_eq_single _ c fun _ h ↦ ite_eq_right h, ite_eq_left rfl, ← map_nsmul]
  congr 1
  -- `|det (1 + ⋯ + Aⁿ⁻¹)| sgn det (1 - Aⁿ) = det (1 - Aⁿ) / |det (1 - A)|`, since
  -- `det (1 - Aⁿ) = det (1 + ⋯ + Aⁿ⁻¹) det (1 - A)`.
  rw [Matrix.det_one_sub_pow]
  exact natAbs_nsmul_sign_mul_div (Matrix.det_one_sub_ne_zero_of_pow (hA n hn)) hn.ne'

variable {κ : Type*} {x : κ → ι → AddCircle p} {d : κ → ℕ}
  (hxd : ∀ i, IsPeriodicPt (fun y ↦ A • y) (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod (fun y ↦ A • y) (x i) = d i)
  (hrep : ∀ y ∈ periodicPts (fun y : ι → AddCircle p ↦ A • y),
    ∃! i, ∃ j, (fun y ↦ A • y)^[j] (x i) = y)

include hmin hrep in
/-- *The torsion-labelled orbit logarithm.* Under the hypotheses of
{forward}`AddCircle.orbitZeta_torsionLabel_eq`, the orbit logarithm is
$`\left(\sum_{c \in T} |\det (1 - A)|^{-1} e^{c, 0}\right) \left(\sum_{n \ge 1} \det (1 - A^n) e^{0, n} / n\right)`.
-/
private theorem orbitLog_torsionLabel_eq :
    orbitLog K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
      (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
        ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
      (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det) =
      (∑ᶠ c, single (c, 0) (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        ofPowerSeries (0, 1) (by simp)
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K)) := by
  have := finite_torsionClasses hA
  have hx : Injective x :=
    injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  have hfin : Tendsto (fun i ↦ (d i : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_cofinite_atTop_of_finite_ptsOfPeriod
      (fun n hn ↦ (finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn)) hx hxd hd)
  -- The fixed-point form of the orbit logarithm, with the labels of `periodicLabel`.
  have hs := hasSum_single_div_orbitLog K hmin hd hrep
    (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
    (γ := fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
      ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
    (fun i ↦ by simp [hd i]) (by simpa using hfin) (periodicLabel hp hA)
    (fun q ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ q.val.1).det)
    (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det) (fun i k j h ↦ ?_)
    fun _ _ _ _ ↦ rfl
  swap
  · -- The `(k + 1)`-fold iterate of the orbit of `x i`, read at `A^j x i`, has label
    -- `(k + 1) • (τ_(d i) (x i), d i)`.
    have hx0 := (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)
    have hx0' := Matrix.ker_smulVecHom_one_sub_pow_le_mul _ (d i) (k + 1) hx0
    -- The iterates of `x ↦ A • x` are those of the map of the torus induced by `A`.
    have hit : (fun y ↦ A • y)^[j] (x i) =
        ((A : Matrix ι ι ℤ).smulVecHom (AddCircle p))^[j] (x i) := by
      rw [funext (generalLinearGroup_smul_eq_smulVecHom p A)]
    refine Prod.ext ((congrArg _ (Subtype.ext hit)).trans
      ((Matrix.torsionLabel_iterate_smulVecHom _ _ (hA _ h.1) hp j hx0'
        (hit ▸ (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 h.2)).trans
        (Matrix.torsionLabel_mul _ (d i) (k + 1) _ hp ⟨x i, hx0⟩))) ?_
    simp [periodicLabel, mul_comm]
  ext ⟨c, n⟩
  rw [coeff_eq_finsum_of_hasSum hs, coeff_finsum_single_mul]
  rcases lt_or_ge 0 n with hn | hn
  · -- By equidistribution, every class `c` receives `det (1 - Aⁿ) / (n |det (1 - A)|)`.
    lift n to ℕ using hn.le
    rw [finsum_coeff_single_periodicLabel hp hA K (by exact_mod_cast hn),
      finsum_coeff_ofPowerSeries, PowerSeries.coeff_mk, Algebra.smul_def, ← mul_assoc,
      ← _root_.map_mul, ← map_intCast (algebraMap ℚ K), ← _root_.map_mul]
    congr 1
    field_simp
  · -- No point has a nonpositive period.
    rw [finsum_eq_zero_of_forall_eq_zero fun q ↦ coeff_single_of_ne
      (fun h ↦ by have := congrArg Prod.snd h; simp [periodicLabel] at this; omega) _]
    rcases hn.lt_or_eq with hn | rfl
    · rw [finsum_eq_zero_of_forall_eq_zero fun c' ↦
        mem_nonnegSubring.1 (ofPowerSeries_mem_nonnegSubring _ _) _ (by simpa using hn), mul_zero]
    · rw [← Nat.cast_zero (R := ℤ), finsum_coeff_ofPowerSeries]
      simp

include hmin hrep in
/-- *The orbit zeta function of a linear torus automorphism, refined by torsion labels.* Let
$`A \in \operatorname{GL}(\iota, \mathbb{Z})` act on the torus {lean}`ι → AddCircle p`, $`p \ne 0`,
with $`\det (1 - A^n) \ne 0` for every $`n \ge 1`, let $`x(i)` be points of least periods $`d(i)`,
one on each periodic orbit of $`x \mapsto A \cdot x`, and let
$`T = \mathbb{Z}^i / (1 - A) \mathbb{Z}^i`. Label the orbit of $`x(i)` by its torsion label and its
period $`(\tau_{d i} (x i), d i) \in T \times \mathbb{Z}`, and its iterates by the Lefschetz signs
$`\operatorname{sgn} \det (1 - A^n)`. Over a commutative $`\mathbb{Q}`-algebra {lean}`K`, the orbit
zeta function in $`\operatorname{Nov}(K, T \times \mathbb{Z}, N)`, $`N(c, n) = n`, is

$`1 + \left(\sum_{c \in T} |\det (1 - A)|^{-1} e^{c, 0}\right) (\zeta_A (e^{0, 1}) - 1)`,

where $`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)` is the univariate zeta function of
{lean}`A`. -/
theorem orbitZeta_torsionLabel_eq :
    orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
        (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
          ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
        (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det) =
      1 + (∑ᶠ c, single (c, 0) (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (0, 1) (by simp) ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) - 1) := by
  have := finite_torsionClasses hA
  -- `|T| = |det (1 - A)|`; as in `finite_torsionClasses`, the quotient by the submodule
  -- `(1 - A) ℤⁱ` is by definition the quotient by its underlying additive subgroup.
  have hcard :
      Nat.card ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) =
        (1 - (A : Matrix ι ι ℤ)).det.natAbs :=
    Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det (1 - (A : Matrix ι ι ℤ))
  rw [orbitZeta_def, orbitLog_torsionLabel_eq hp hA K hxd hd hmin hrep, ← hcard]
  exact exp_finsum_single_mul_ofPowerSeries (by simp)

include hmin hrep in
/-- *Each torsion class receives an equal share.* Under the hypotheses of
{name}`AddCircle.orbitZeta_torsionLabel_eq`, for $`n \ge 1` and every torsion class
$`c \in \mathbb{Z}^i / (1 - A) \mathbb{Z}^i`, the coefficient of the torsion-labelled orbit zeta
function at $`(c, n)` is $`[t^n] \zeta_A / |\det (1 - A)|`, where
$`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`. -/
theorem coeff_orbitZeta_torsionLabel
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) {n : ℕ}
    (hn : 0 < n) :
    (orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
        (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
          ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
        (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det)).coeff (c, (n : ℤ)) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  classical
  have := finite_torsionClasses hA
  -- Off the constant term, the coefficients of `1 + P (ζ_A (e^(0, 1)) - 1)` are those of
  -- `P ζ_A (e^(0, 1))`, and `P` averages them over the torsion classes.
  rw [orbitZeta_torsionLabel_eq hp hA K hxd hd hmin hrep, coeff_add, coeff_finsum_single_mul]
  simp [coeff_one, hn.ne', finsum_coeff_ofPowerSeries]

end TorsionZeta

end AddCircle
