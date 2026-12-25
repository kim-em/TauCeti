/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FiniteOrder
public import TauCeti.NumberTheory.Height.ProjectiveTuple
public import TauCeti.NumberTheory.Height.SInteger
public import TauCeti.NumberTheory.NumberField.Global.Places.Height
public import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
import TauCeti.Analysis.AbsoluteValue.FiniteOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights of S-units and the kernel of the S-logarithmic embedding

Let $`S` be a finite set of finite places of a number field $`K`. The $`S`-logarithmic embedding
{forward}`TauCeti.NumberField.SUnit.logEmbedding` $`S` records the weighted logarithms of an
$`S`-unit at the infinite places other than Mathlib's distinguished place $`w_0`, and its logarithms
at the places of $`S`. The vector of all weighted logarithms of an $`S`-unit, over $`S` and every
infinite place, has $`\mathcal{l}^1` norm twice the logarithmic height, and the product formula
recovers the omitted coordinate at $`w_0` as minus the sum of the kept ones. Hence

$`2 \operatorname{logHeight}_1(x) = \sum_i |\operatorname{logEmbedding}(S, x, i)| + \left|\sum_i \operatorname{logEmbedding}(S, x, i)\right|`,

which compares the height of an $`S`-unit with the $`\mathcal{l}^1` and supremum norms of its image.

As a consequence the kernel of the $`S`-logarithmic embedding is the torsion subgroup of the
$`S`-units: an $`S`-unit with vanishing image has height zero, and by Kronecker's theorem an element
of height zero is a root of unity. This is the $`S`-analogue of Mathlib's
{name}`NumberField.Units.dirichletUnitTheorem.logEmbedding_ker`. By the first isomorphism theorem,
the $`S`-logarithmic embedding is therefore injective on the quotient of the $`S`-units by torsion.

## Main results

* {forward}`TauCeti.NumberField.SUnit.two_mul_logHeight₁_eq_sum_abs_logEmbedding`: the height of an
  $`S`-unit in terms of its $`S`-logarithmic embedding.
* {forward}`TauCeti.NumberField.SUnit.sum_abs_logEmbedding_le_two_mul_logHeight₁` and
  {forward}`TauCeti.NumberField.SUnit.logHeight₁_le_sum_abs_logEmbedding`: the two-sided
  $`\mathcal{l}^1` comparison.
* {forward}`TauCeti.NumberField.SUnit.norm_logEmbedding_le_logHeight₁` and
  {forward}`TauCeti.NumberField.SUnit.logHeight₁_le_mul_norm_logEmbedding`: the supremum-norm
  comparison.
* {forward}`TauCeti.NumberField.SUnit.logHeight₁_eq_zero_iff`: an $`S`-unit has height zero exactly
  when it is torsion.
* {forward}`TauCeti.NumberField.SUnit.logEmbedding_eq_zero_iff` and
  {forward}`TauCeti.NumberField.SUnit.logEmbedding_ker`: the kernel of the $`S`-logarithmic
  embedding is the torsion subgroup of the $`S`-units.
* {forward}`TauCeti.NumberField.SUnit.absoluteLogHeightAff_eq_sum_iSup_log_normAbs`: the absolute
  affine logarithmic height of a tuple of $`S`-units as a finite sum over the places of $`S` and the
  infinite places.
* {forward}`TauCeti.NumberField.SUnit.mul_prod_zpow_ne_zero_and_adicAbv_eq_one`: a root of unity
  times a product of integer powers of elements with absolute value $`1` outside $`S` is nonzero and
  has absolute value $`1` outside $`S`.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press, 2006,
  §1.5 (Kronecker's theorem 1.5.9 and the $`S`-unit theorem 1.5.13).
* Y. Bugeaud and K. Győry, _Bounds for the solutions of unit equations_, Acta Arith. *74*
  (1996), 67–80, §3, formula (12).
-/

public section

open Finset Height IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.Units.dirichletUnitTheorem

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

/-! ### Height zero and torsion -/

section Torsion

variable {S : Set (HeightOneSpectrum (𝓞 K))}

/-- An {lean}`S`-unit has multiplicative height one exactly when it is torsion. -/
@[simp]
theorem mulHeight₁_eq_one_iff (x : S.unit K) :
    mulHeight₁ ((x : Kˣ) : K) = 1 ↔ x ∈ CommGroup.torsion (S.unit K) := by
  rw [Height.mulHeight₁_eq_one_iff, or_iff_right (x : Kˣ).ne_zero, CommGroup.mem_torsion,
    Units.isOfFinOrder_val]
  exact Submonoid.isOfFinOrder_coe

/-- An {lean}`S`-unit has logarithmic height zero exactly when it is torsion. -/
@[simp]
theorem logHeight₁_eq_zero_iff (x : S.unit K) :
    logHeight₁ ((x : Kˣ) : K) = 0 ↔ x ∈ CommGroup.torsion (S.unit K) := by
  rw [Height.logHeight₁_eq_zero_iff, or_iff_right (x : Kˣ).ne_zero, CommGroup.mem_torsion,
    Units.isOfFinOrder_val]
  exact Submonoid.isOfFinOrder_coe

end Torsion

/-! ### Closure under torsion and integer powers -/

/-- A root of unity times a product of integer powers of nonzero elements $`\gamma i` that have
absolute value $`1` at every finite place outside {lean}`S` is nonzero and has absolute value $`1`
at every finite place outside {lean}`S`. -/
theorem mul_prod_zpow_ne_zero_and_adicAbv_eq_one {ι : Type*} [Fintype ι]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {γ : ι → K} (hγ0 : ∀ j, γ j ≠ 0)
    (hγS : ∀ j, ∀ v ∉ S, HeightOneSpectrum.adicAbv K v (γ j) = 1) {ζ : K}
    (hζ : IsOfFinOrder ζ) (z : ι → ℤ) :
    ζ * ∏ i, γ i ^ z i ≠ 0 ∧ ∀ v ∉ S, HeightOneSpectrum.adicAbv K v (ζ * ∏ i, γ i ^ z i) = 1 := by
  refine ⟨mul_ne_zero hζ.isUnit.ne_zero
    (prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hγ0 i)), fun v hv ↦ ?_⟩
  simp [map_zpow₀, hγS _ v hv, AbsoluteValue.map_eq_one_of_isOfFinOrder _ hζ]

/-! ### The height in $`S`-logarithmic coordinates -/

section Height

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

open Classical in
/-- Twice the logarithmic height of an {lean}`S`-unit is the $`\mathcal{l}^1` norm of its
{lean}`S`-logarithmic embedding plus the absolute value of the omitted coordinate, which is the
absolute value of the sum of the kept coordinates. -/
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    2 * logHeight₁ ((x : Kˣ) : K) =
      ∑ i, |logEmbedding S (Additive.ofMul x) i| +
        |∑ i, logEmbedding S (Additive.ofMul x) i| := by
  have hS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      HeightOneSpectrum.adicAbv K v ((x : Kˣ) : K) = 1 := by
    rw [← FinitePlace.norm_embedding, ← FinitePlace.mk_apply]
    exact (Set.mem_unit_iff_finitePlace _ _).mp x.property v (by simpa using hv)
  rw [GlobalNumberFields.two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log S hS,
    sum_logEmbedding, Fintype.sum_sum_type,
    Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ w.mult * |Real.log (w _)|) w₀,
    ← Finset.sum_coe_sort S]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr, abs_mul, abs_neg, Nat.abs_cast,
    FinitePlace.mk_apply, FinitePlace.norm_embedding]
  ring

open Classical in
/-- The $`\mathcal{l}^1` norm of the {lean}`S`-logarithmic embedding of an {lean}`S`-unit is at most
twice its logarithmic height. -/
theorem sum_abs_logEmbedding_le_two_mul_logHeight₁
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ∑ i, |logEmbedding S (Additive.ofMul x) i| ≤ 2 * logHeight₁ ((x : Kˣ) : K) := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding]
  exact le_add_of_nonneg_right (abs_nonneg _)

open Classical in
/-- The logarithmic height of an {lean}`S`-unit is at most the $`\mathcal{l}^1` norm of its
{lean}`S`-logarithmic embedding. -/
theorem logHeight₁_le_sum_abs_logEmbedding (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    logHeight₁ ((x : Kˣ) : K) ≤ ∑ i, |logEmbedding S (Additive.ofMul x) i| := by
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding S x
  have := Finset.abs_sum_le_sum_abs (fun i ↦ logEmbedding S (Additive.ofMul x) i) univ
  linarith

open Classical in
/-- The supremum norm of the {lean}`S`-logarithmic embedding of an {lean}`S`-unit is at most its
logarithmic height. -/
theorem norm_logEmbedding_le_logHeight₁ (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ‖logEmbedding S (Additive.ofMul x)‖ ≤ logHeight₁ ((x : Kˣ) : K) := by
  refine (pi_norm_le_iff_of_nonneg (zero_le_logHeight₁ _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  cases i with
  | inl w =>
    rw [logEmbedding_apply_inl]
    exact InfinitePlace.abs_mult_mul_log_le_logHeight₁ _ _
  | inr v =>
    rw [logEmbedding_apply_inr]
    exact FinitePlace.abs_log_le_logHeight₁ _ _

open Classical in
/-- The logarithmic height of an {lean}`S`-unit is at most {lean}`NumberField.Units.rank K + #S`,
the dimension of the {lean}`S`-logarithmic space, times the supremum norm of its
{lean}`S`-logarithmic embedding. -/
theorem logHeight₁_le_mul_norm_logEmbedding (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    logHeight₁ ((x : Kˣ) : K) ≤
      (NumberField.Units.rank K + #S) * ‖logEmbedding S (Additive.ofMul x)‖ := by
  have hcard : Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) =
      NumberField.Units.rank K + #S := by
    simp [NumberField.Units.rank]
  refine (logHeight₁_le_sum_abs_logEmbedding S x).trans ?_
  calc ∑ i, |logEmbedding S (Additive.ofMul x) i|
      ≤ Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) •
          ‖logEmbedding S (Additive.ofMul x)‖ :=
        Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding S _) i
    _ = (NumberField.Units.rank K + #S) * ‖logEmbedding S (Additive.ofMul x)‖ := by
        rw [hcard, nsmul_eq_mul, Nat.cast_add]

/-! ### The kernel -/

/-- The logarithmic height of an {lean}`S`-unit vanishes exactly when its {lean}`S`-logarithmic
embedding does. -/
theorem logHeight₁_eq_zero_iff_logEmbedding_eq_zero
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    logHeight₁ ((x : Kˣ) : K) = 0 ↔ logEmbedding S (Additive.ofMul x) = 0 := by
  classical
  refine ⟨fun h ↦ norm_le_zero_iff.mp ((norm_logEmbedding_le_logHeight₁ S x).trans_eq h),
    fun h ↦ ?_⟩
  refine le_antisymm ?_ (zero_le_logHeight₁ _)
  simpa [h] using logHeight₁_le_mul_norm_logEmbedding S x

/-- An {lean}`S`-unit lies in the kernel of the {lean}`S`-logarithmic embedding exactly when it is
torsion. This is the {lean}`S`-analogue of
{name}`NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff`. -/
theorem logEmbedding_eq_zero_iff {x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K} :
    logEmbedding S (Additive.ofMul x) = 0 ↔
      x ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) := by
  rw [← logHeight₁_eq_zero_iff_logEmbedding_eq_zero, logHeight₁_eq_zero_iff]

variable {S} in
/-- The {lean}`S`-logarithmic image of {lean}`ζ * ∏ j, γ j ^ z j`, for {lean}`ζ` torsion, is
$`\sum_j z(j) \bullet \ell(\gamma(j))`. -/
theorem logEmbedding_mul_prod_zpow {ι : Type*} [Fintype ι]
    {γ : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    {ζ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hζ : ζ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) (z : ι → ℤ) :
    logEmbedding S (Additive.ofMul (ζ * ∏ j, γ j ^ z j)) =
      ∑ j, z j • logEmbedding S (Additive.ofMul (γ j)) := by
  rw [ofMul_mul, map_add, (logEmbedding_eq_zero_iff S).mpr hζ, zero_add, ofMul_prod, map_sum]
  simp only [ofMul_zpow, map_zsmul]

/-- The kernel of the {lean}`S`-logarithmic embedding is the torsion subgroup of the
{lean}`S`-units. This is the {lean}`S`-analogue of
{name}`NumberField.Units.dirichletUnitTheorem.logEmbedding_ker`. -/
theorem logEmbedding_ker :
    (logEmbedding S).ker =
      (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, ← ofMul_toMul x, logEmbedding_eq_zero_iff]
  simp

end Height

/-! ### The absolute affine height of a tuple of $`S`-units -/

section AffineHeight

open GlobalNumberFields

/-- Every coordinate of a tuple of {lean}`S`-units with the coordinate $`1` prepended is nonzero. -/
theorem cons_one_ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ} (x : Fin n → S.unit K)
    (i : Fin (n + 1)) : Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((x k : Kˣ) : K)) i ≠ 0 :=
  Fin.cases one_ne_zero (fun k ↦ (x k : Kˣ).ne_zero) i

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The absolute affine logarithmic height of a tuple of {lean}`S`-units is the sum over the places
in {lean}`S` and the infinite places of the maximum of zero and the degree-normalized local
logarithms. -/
theorem absoluteLogHeightAff_eq_sum_iSup_log_normAbs {n : ℕ}
    (x : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) = ∑ v : S ⊕ InfinitePlace K,
      ⨆ i : Fin (n + 1), Real.log (normAbs (v.map Subtype.val id)
        (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((x k : Kˣ) : K)) i)) := by
  let y : Fin (n + 1) → K := Fin.cons 1 (fun k ↦ ((x k : Kˣ) : K))
  have hy : ∀ i, y i ≠ 0 := cons_one_ne_zero x
  let f (v : Place K) := ⨆ i, normalizedAbsValue v (y i)
  have hf (v : Place K) : 0 < f v :=
    (normalizedAbsValue_pos v (hy 0)).trans_le
      (le_ciSup (Set.finite_range (fun i ↦ normalizedAbsValue v (y i))).bddAbove 0)
  have hsup (v : Place K) :
      (⨆ i, Real.log (normAbs v (y i))) = Real.log (f v) / Module.finrank ℚ K := by
    simp_rw [normAbs_apply, Real.log_rpow (normalizedAbsValue_pos _ (hy _)), one_div_mul_eq_div]
    symm
    exact Finite.map_iSup_of_monotoneOn (s := Set.Ioi 0)
      (fun _ ha _ _ hab ↦ div_le_div_of_nonneg_right (Real.log_le_log ha hab) (by positivity))
      (fun i ↦ normalizedAbsValue_pos _ (hy i))
  have houtside (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) : f (Sum.inl v) = 1 := by
    have hone (i : Fin (n + 1)) : normalizedAbsValue (Sum.inl v) (y i) = 1 :=
      Fin.cases (map_one _) (fun k ↦ normalizedAbsValue_inl_eq_one_of_notMem S (x k) hv) i
    simp [f, hone]
  rw [absoluteLogHeightAff_eq, Height.logHeight_eq_log_mulHeight,
    mulHeight_eq_finprod_iSup_normalizedAbsValue (Function.ne_iff.mpr ⟨0, hy 0⟩),
    finprod_eq_prod_sum_infinitePlace S f houtside,
    Real.log_prod (fun v _ ↦ (hf (v.map Subtype.val id)).ne'), Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ ↦ (hsup (v.map Subtype.val id)).symm

end AffineHeight

end TauCeti.NumberField.SUnit
