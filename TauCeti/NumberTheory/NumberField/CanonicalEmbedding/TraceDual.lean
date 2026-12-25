/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euclidean dual of an ideal lattice is its trace dual

The mixed space $`\operatorname{mixedSpace}(K) = \mathbb{R}^r_1 \times \mathbb{C}^r_2` of a number
field $`K` carries two pairings: the Euclidean pairing
{forward_lean (ns := TauCeti.NumberField.mixedEmbedding)}`mixedInner`, in which a complex coordinate
counts once and which is positive definite, and the trace form
$`\operatorname{Tr}_{K/\mathbb{Q}} (x y)`, which is defined on $`K` and is not positive at a complex
place. The linear automorphism
{forward (full := TauCeti.NumberField.mixedEmbedding.traceToEuclidean)}`traceToEuclidean` applied to
$`K`, the identity on the real coordinates and $`z \mapsto 2 \operatorname{conj}(z)` on the complex
coordinates, converts one into the other: for $`x, y \in K`,

$`\operatorname{mixedInner}(K, \sigma(x), \operatorname{traceToEuclidean}(K, \sigma(y))) = \operatorname{Tr}_{K/\mathbb{Q}}(x(y))`

({forward (full := TauCeti.NumberField.mixedEmbedding.mixedInner_mixedEmbedding_traceToEuclidean)}`mixedInner_mixedEmbedding_traceToEuclidean`),
where $`\sigma = \operatorname{mixedEmbedding}(K)`.

Consequently the Euclidean dual $`\operatorname{mixedDual}(K, \sigma(I))` of the lattice of a
fractional ideal $`I` is the lattice of its trace dual $`I^\vee`, given by
{name}`FractionalIdeal.dual` over $`\mathbb{Z}` and $`\mathbb{Q}` applied to $`I`, which is
$`(I \mathfrak{d})^{-1}` for the different $`\mathfrak{d}` of $`K` (Mathlib's
{name}`FractionalIdeal.dual_eq_mul_inv`), moved by
{forward (full := TauCeti.NumberField.mixedEmbedding.traceToEuclidean)}`traceToEuclidean` applied to
$`K`
({forward (full := TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice)}`mixedDual_idealLattice`).
One complex coordinate of
{forward (full := TauCeti.NumberField.mixedEmbedding.traceToEuclidean)}`traceToEuclidean` applied to
$`K` has real determinant $`-4`
({forward (full := TauCeti.NumberField.mixedEmbedding.det_traceToEuclidean)}`det_traceToEuclidean`),
so comparing covolumes gives
$`\operatorname{covol}(\sigma(I^\vee)) = 4^{-r_2} \operatorname{covol}(\sigma(I))^{-1}`
({forward (full := TauCeti.NumberField.mixedEmbedding.covolume_idealLattice_dual)}`covolume_idealLattice_dual`).
This is the form in which the dual lattice enters the theta transformation of Hecke's proof of the
functional equation of the Dedekind zeta function.

## Main definitions

* {forward}`TauCeti.NumberField.mixedEmbedding.traceToEuclidean`: the identity on the real
  coordinates and $`z \mapsto 2 \operatorname{conj}(z)` on the complex coordinates of the mixed
  space.

## Main statements

* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInner_mixedEmbedding_traceToEuclidean`:
  $`\operatorname{mixedInner}(K, \sigma(x), \operatorname{traceToEuclidean}(K, \sigma(y))) = \operatorname{Tr}_{K/\mathbb{Q}}(x(y))`.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInner_traceToEuclidean_comm`:
  {forward (full := TauCeti.NumberField.mixedEmbedding.traceToEuclidean)}`traceToEuclidean` applied
  to $`K` is symmetric for {forward_lean (ns := TauCeti.NumberField.mixedEmbedding)}`mixedInner`.
* {forward (full := TauCeti.NumberField.mixedEmbedding.exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast)}`exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast`
  (in the namespace TauCeti.NumberField.mixedEmbedding): a point $`y` of the mixed space whose
  pairings $`\operatorname{mixedInner}(K, y, \operatorname{traceToEuclidean}(K, \sigma(b)))`,
  $`b \in K`, are all rational is $`\sigma a` for some $`a \in K`.
* {forward}`TauCeti.NumberField.mixedEmbedding.normAtPlace_traceToEuclidean`: it multiplies the
  absolute value at $`w` by $`\operatorname{mult}(w)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.det_traceToEuclidean`: its determinant is
  $`(-4)^r_2`.
* {forward}`TauCeti.NumberField.mixedEmbedding.comap_mixedDual_idealLattice`,
  {forward}`TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice`: the Euclidean dual of
  $`\sigma(I)` is $`\operatorname{traceToEuclidean}(K)` applied to $`\sigma(I^\vee)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.idealLatticeEquivMixedDual`: the same identification
  as a bijection $`\sigma(I^\vee) \simeq \operatorname{mixedDual}(K, \sigma(I))`.
* {forward}`TauCeti.NumberField.mixedEmbedding.covolume_idealLattice_dual`:
  $`\operatorname{covol}(\sigma(I^\vee)) = (4^{r_2})^{-1} \cdot \operatorname{covol}(\sigma(I))^{-1}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §5 and Chapter VII, §3.
* grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic PBC), file
  [grh/src/Lib/Adelic/Adeles/StrongApproximation.lean][StrongApproximation]:
  {forward (full := TauCeti.NumberField.mixedEmbedding.exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast)}`exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast`
  adapts the source's corresponding lemma, which is stated for totally complex fields through chosen
  complex embeddings; here it is stated in the mixed space of any number field.

[StrongApproximation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/StrongApproximation.lean
-/

public section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ComplexConjugate nonZeroDivisors

namespace TauCeti.NumberField.mixedEmbedding

variable (K : Type*) [Field K]

/-! ### The change of pairing -/

/-- The linear automorphism of the mixed space that is the identity on the real coordinates and
$`z \mapsto 2 \operatorname{conj}(z)` on the complex coordinates. It carries the trace form of
{lean}`K` to the Euclidean pairing:
$`\operatorname{mixedInner}(K, \sigma(x), \operatorname{traceToEuclidean}(K, \sigma(y))) = \operatorname{Tr}_{K/\mathbb{Q}}(x(y))`
({forward}`mixedInner_mixedEmbedding_traceToEuclidean`). -/
noncomputable def traceToEuclidean : mixedSpace K ≃L[ℝ] mixedSpace K :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr
    (ContinuousLinearEquiv.piCongrRight fun _ ↦
      Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)))

variable {K}

@[simp]
theorem traceToEuclidean_apply_isReal (x : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (traceToEuclidean K x).1 w = x.1 w := by
  simp [traceToEuclidean]

@[simp]
theorem traceToEuclidean_apply_isComplex (x : mixedSpace K)
    (w : {w : InfinitePlace K // IsComplex w}) :
    (traceToEuclidean K x).2 w = 2 * conj (x.2 w) := by
  simp [traceToEuclidean, Units.smul_def, Complex.real_smul]

/-- {lean}`traceToEuclidean K` multiplies the absolute value at each infinite place by its
multiplicity: it fixes the real coordinates and doubles the complex ones. -/
@[simp]
theorem normAtPlace_traceToEuclidean (x : mixedSpace K) (w : InfinitePlace K) :
    normAtPlace w (traceToEuclidean K x) = mult w * normAtPlace w x := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw,
      traceToEuclidean_apply_isReal, mult_isReal ⟨w, hw⟩, Nat.cast_one, one_mul]
  · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw,
      traceToEuclidean_apply_isComplex, mult_isComplex ⟨w, hw⟩, norm_mul, Complex.norm_conj,
      Complex.norm_ofNat, Nat.cast_ofNat]

variable [NumberField K]

open scoped Classical in
/-- *The Euclidean pairing against {name}`traceToEuclidean` is the trace form*: for $`x, y \in K`,
$`\operatorname{mixedInner}(K, \sigma(x), \operatorname{traceToEuclidean}(K, \sigma(y))) = \operatorname{Tr}_{K/\mathbb{Q}}(x(y))`.
-/
theorem mixedInner_mixedEmbedding_traceToEuclidean (x y : K) :
    mixedInner K (mixedEmbedding K x) (traceToEuclidean K (mixedEmbedding K y)) =
      Algebra.trace ℚ K (x * y) := by
  rw [← InfinitePlace.sum_mult_mul_re_embedding_eq_trace, sum_eq_sum_add_sum, mixedInner_def]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
  · rw [mult_isReal, Nat.cast_one, one_mul, ← embedding_of_isReal_apply w.property,
      Complex.ofReal_re,
      map_mul]
    simp
  · simp only [mixedEmbedding_apply_isComplex, traceToEuclidean_apply_isComplex, map_mul,
      Complex.conj_conj, mult_isComplex, Nat.cast_ofNat]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- {lean}`traceToEuclidean K` is symmetric for the Euclidean pairing: both sides are the trace form
$`\sum_{w \text{ real}} x_w y_w + \sum_{w \text{ complex}} 2 \operatorname{Re}(x_w y_w)`. -/
theorem mixedInner_traceToEuclidean_comm (x y : mixedSpace K) :
    mixedInner K x (traceToEuclidean K y) = mixedInner K y (traceToEuclidean K x) := by
  simp only [mixedInner_def, traceToEuclidean_apply_isReal, traceToEuclidean_apply_isComplex,
    map_mul, map_ofNat, Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Classical in
/-- *A point of the mixed space with rational trace pairings against {lean}`K` lies in {lean}`K`*:
if $`\operatorname{mixedInner}(K, y, \operatorname{traceToEuclidean}(K, \sigma(b)))` is rational for
every $`b : K`, then $`y = \sigma a` for some $`a : K`. -/
theorem exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast
    {y : mixedSpace K}
    (h : ∀ b : K, ∃ q : ℚ, mixedInner K y (traceToEuclidean K (mixedEmbedding K b)) = q) :
    ∃ a : K, mixedEmbedding K a = y := by
  set β := latticeBasis K
  set v := integralBasis K
  -- the pairing of `y` against `σ b` is linear in the coordinates of `y` in the basis `σ v`
  have hpair (b : K) : mixedInner K y (traceToEuclidean K (mixedEmbedding K b)) =
      ∑ i, β.repr y i * Algebra.trace ℚ K (v i * b) := by
    rw [← mixedInnerBilin_apply]
    conv_lhs => rw [← β.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      mixedInnerBilin_apply, β, v, latticeBasis_apply, mixedInner_mixedEmbedding_traceToEuclidean]
  -- pairing with the trace dual basis picks out a coordinate, which is therefore rational
  have hrat (j) : ∃ q : ℚ, β.repr y j = q := by
    obtain ⟨q, hq⟩ := h (v.traceDual j)
    refine ⟨q, ?_⟩
    rw [← hq, hpair, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  choose q hq using hrat
  refine ⟨∑ j, q j • v j, ?_⟩
  conv_rhs => rw [← β.sum_repr y]
  simp only [map_sum, map_rat_smul, hq, Rat.cast_smul_eq_qsmul, β, latticeBasis_apply, v]

variable (K)

open scoped Classical in
/-- The determinant of {lean}`traceToEuclidean K` is $`(-4)^r_2`: each complex coordinate
$`z \mapsto 2 \operatorname{conj}(z)` has real determinant $`2^2 \cdot (-1) = -4`. -/
theorem det_traceToEuclidean :
    LinearMap.det (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      (-4) ^ nrComplexPlaces K := by
  have h : (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      LinearMap.prodMap LinearMap.id (LinearMap.pi fun w ↦
        ((2 : ℝ) • Complex.conjAe.toLinearEquiv.toLinearMap) ∘ₗ LinearMap.proj w) := by
    refine LinearMap.ext fun x ↦ ?_
    ext w
    · simp
    · simp [Complex.real_smul]
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi, Finset.prod_const,
    LinearMap.det_smul, Complex.finrank_real_complex, Complex.det_conjAe, Finset.card_univ,
    nrComplexPlaces]
  norm_num

open scoped Classical in
/-- The absolute value of the determinant of {lean}`traceToEuclidean K` is $`4^r_2`. -/
theorem abs_det_traceToEuclidean :
    |LinearMap.det (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K)| =
      4 ^ nrComplexPlaces K := by
  rw [det_traceToEuclidean, abs_pow, abs_neg, abs_of_pos four_pos]

/-! ### The dual of an ideal lattice -/

variable {K}

open scoped Classical in
/-- *The Euclidean dual of an ideal lattice is its trace dual*: pulled back along
{lean}`traceToEuclidean K`, the Euclidean dual $`\operatorname{mixedDual}(K, \sigma(I))` of the
lattice of a fractional ideal {lean}`I` is the lattice $`\sigma(J)` of its trace dual
$`J = I^\vee =` {lean}`FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)`. -/
theorem comap_mixedDual_idealLattice {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    ZLattice.comap ℝ (mixedDual K (idealLattice K I)) (traceToEuclidean K).toLinearMap =
      idealLattice K J := by
  ext y
  simp only [ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv,
    mem_mixedDual, mem_idealLattice]
  constructor
  · intro h
    -- Read the integral pairings of `y` against the basis `σ(β)` of `σ(I)` as the coordinates of
    -- a point of `J` in the trace dual basis `β^∨`.
    let β := basisOfFractionalIdeal K I
    have hβ (i) : β i ∈ (I : Set K) :=
      (mem_span_basisOfFractionalIdeal K).mp (Submodule.subset_span (Set.mem_range_self i))
    choose n hn using fun i ↦ h _ ⟨β i, hβ i, rfl⟩
    refine ⟨∑ i, (n i : ℚ) • β.traceDual i, ?_, ?_⟩
    · have hspan : (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).restrictScalars ℤ = Submodule.span ℤ (Set.range β.traceDual) := by
        rw [FractionalIdeal.coeToSubmodule_dual _ _ I.ne_zero]
        refine Submodule.traceDual_span_of_basis ℤ _ β ?_
        ext x
        simp [β, mem_span_basisOfFractionalIdeal]
      have : ∑ i, (n i : ℚ) • β.traceDual i ∈ Submodule.span ℤ (Set.range β.traceDual) :=
        Submodule.sum_mem _ fun i _ ↦ by
          rw [Int.cast_smul_eq_zsmul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      rw [← hspan] at this
      rwa [SetLike.mem_coe, hJ]
    · refine (traceToEuclidean K).injective
        (eq_of_forall_mixedInner_eq K (fractionalIdealLatticeBasis K I) fun i ↦ ?_)
      rw [fractionalIdealLatticeBasis_apply, mixedInner_mixedEmbedding_traceToEuclidean, hn i]
      simp [Finset.mul_sum, β]
  · rintro ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, hJ, FractionalIdeal.mem_dual I.ne_zero] at hx
    obtain ⟨n, hn⟩ := hx a ha
    refine ⟨n, ?_⟩
    rw [mixedInner_mixedEmbedding_traceToEuclidean, mul_comm, ← Algebra.traceForm_apply, ← hn]
    simp

open scoped Classical in
/-- *The Euclidean dual of an ideal lattice is its trace dual*: the Euclidean dual
$`\operatorname{mixedDual}(K, \sigma(I))` of the lattice of a fractional ideal {lean}`I` is the
image under {lean}`traceToEuclidean K` of the lattice $`\sigma(J)` of its trace dual $`J = I^\vee =`
{lean}`FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)`. -/
theorem mixedDual_idealLattice {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    mixedDual K (idealLattice K I) =
      (idealLattice K J).map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) := by
  rw [← comap_mixedDual_idealLattice hJ, ZLattice.comap]
  exact (Submodule.map_comap_eq_of_surjective
    (f := (traceToEuclidean K).toLinearMap.restrictScalars ℤ) (traceToEuclidean K).surjective
    _).symm

open scoped Classical in
/-- {lean}`traceToEuclidean K` maps the lattice $`\sigma(J)` of the trace dual $`J = I^\vee`
bijectively onto the Euclidean dual $`\operatorname{mixedDual}(K, \sigma(I))` of the lattice of
{lean}`I`. -/
noncomputable def idealLatticeEquivMixedDual {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    idealLattice K J ≃ mixedDual K (idealLattice K I) :=
  (traceToEuclidean K).toEquiv.subtypeEquiv fun y ↦ by
    rw [← comap_mixedDual_idealLattice hJ, ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toEquiv]

open scoped Classical in
@[simp]
theorem coe_idealLatticeEquivMixedDual {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) (y : idealLattice K J) :
    (idealLatticeEquivMixedDual hJ y : mixedSpace K) = traceToEuclidean K y :=
  (rfl)

open scoped Classical in
/-- *The covolume of the trace dual*:
$`\operatorname{covol}(\sigma(J)) = (4^{r_2})^{-1} \cdot \operatorname{covol}(\sigma(I))^{-1}` for
the trace dual $`J = I^\vee =` {lean}`FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)` of a
fractional ideal {lean}`I`. -/
theorem covolume_idealLattice_dual {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    ZLattice.covolume (idealLattice K J) =
      (4 ^ nrComplexPlaces K : ℝ)⁻¹ * (ZLattice.covolume (idealLattice K I))⁻¹ := by
  rw [← comap_mixedDual_idealLattice hJ,
    ZLattice.covolume_comap_continuousLinearEquiv _ (traceToEuclidean K) MeasureTheory.volume,
    abs_det_traceToEuclidean, covolume_mixedDual]

end TauCeti.NumberField.mixedEmbedding
