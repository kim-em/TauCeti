/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.System
public import TauCeti.QuantumGroups.HalfAlgebra.BosonBimodule
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.StringDecomposition

import TauCeti.Algebra.OreExtension.Nilpotent
import TauCeti.QuantumGroups.HalfAlgebra.Serre
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Strings

/-!
# The half algebra as a two-sided boson system

Let `f` be Lusztig's half algebra of a Cartan datum at `q`, where every `qᵢ = q^(dᵢ)` is generic.
Multiplication by the generators on the two sides, the skew derivatives, and Kashiwara's operators
for the left and for the right strings make `f` a `TauCeti.BosonSystem` with parameters `qᵢ⁻¹`. The
operators for the right strings are the conjugates of `halfKashiwaraF` and `halfKashiwaraE` by the
reversal.

The local nilpotence of the skew commutator with `θᵢ` on the kernel of a skew derivative comes from
the quantum Serre relations.

## Main definitions

* `TauCeti.halfBosonSystem`: the system.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒜" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "ρ" => halfReverse (cartanBraiding D q) (cartanBraiding_symm D q)

/-! ### Strings -/

section Strings

variable {i j : ι} (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

include hgen in
/-- To prove a property of all elements of the half algebra it is enough to prove it for the
elements `θᵢ^(n) y` with `Lᵢ y = 0` and for sums. -/
theorem halfString_induction {P : H → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (string : ∀ (n : ℕ) (y : H), halfRemove χ hχ i y = 0 →
      P (quantumDividedPower (q ^ D.symmetrizer i) (θ i) n * y)) (x : H) : P x := by
  obtain ⟨a, rfl⟩ := (halfStringEquiv hgen).surjective x
  induction a using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single n y => rw [halfStringEquiv_single]; exact string n y (mem_halfRemoveKer.1 y.2)

private theorem map_quantumDividedPower_mul {G : Module.End K H} (hG : ∀ x, G (θ i * x) = θ i * G x)
    (n : ℕ) (x : H) : G (quantumDividedPower (q ^ D.symmetrizer i) (θ i) n * x) =
      quantumDividedPower (q ^ D.symmetrizer i) (θ i) n * G x := by
  have h (n : ℕ) : G (θ i ^ n * x) = θ i ^ n * G x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hG, ih, mul_assoc]
  simp only [quantumDividedPower_def, smul_mul_assoc, map_smul, h]

/-- An operator that commutes with left multiplication by `θᵢ` and preserves the kernel of `Lᵢ`
commutes with Kashiwara's raising operator. -/
theorem halfKashiwaraF_comm {G : Module.End K H} (hG : ∀ x, G (θ i * x) = θ i * G x)
    (hL : ∀ x, halfRemove χ hχ i x = 0 → halfRemove χ hχ i (G x) = 0) (x : H) :
    halfKashiwaraF hgen (G x) = G (halfKashiwaraF hgen x) := by
  induction x using halfString_induction hgen with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | string n y hy =>
    rw [map_quantumDividedPower_mul hG, halfKashiwaraF_quantumDividedPower_mul hgen n (hL y hy),
      halfKashiwaraF_quantumDividedPower_mul hgen n hy, map_quantumDividedPower_mul hG]

/-- An operator that commutes with left multiplication by `θᵢ` and preserves the kernel of `Lᵢ`
commutes with Kashiwara's lowering operator. -/
theorem halfKashiwaraE_comm {G : Module.End K H} (hG : ∀ x, G (θ i * x) = θ i * G x)
    (hL : ∀ x, halfRemove χ hχ i x = 0 → halfRemove χ hχ i (G x) = 0) (x : H) :
    halfKashiwaraE hgen (G x) = G (halfKashiwaraE hgen x) := by
  induction x using halfString_induction hgen with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | string n y hy =>
    rw [map_quantumDividedPower_mul hG]
    cases n with
    | zero =>
      rw [quantumDividedPower_zero, one_mul, one_mul,
        (halfKashiwaraE_eq_zero_iff hgen).2 (hL y hy), (halfKashiwaraE_eq_zero_iff hgen).2 hy,
        map_zero]
    | succ n =>
      rw [halfKashiwaraE_quantumDividedPower_succ_mul hgen n (hL y hy),
        halfKashiwaraE_quantumDividedPower_succ_mul hgen n hy, map_quantumDividedPower_mul hG]

/-- For `i ≠ j`, the raising operator at `i` commutes with right multiplication by `θⱼ`. -/
theorem halfKashiwaraF_mul_halfGenerator (hij : i ≠ j) (x : H) :
    halfKashiwaraF hgen (x * θ j) = halfKashiwaraF hgen x * θ j :=
  halfKashiwaraF_comm hgen (G := LinearMap.mulRight K (θ j)) (fun x => mul_assoc _ _ _)
    (fun x hx => by simp [SigmaDerivation.leibniz, hx, hij]) x

/-- For `i ≠ j`, the lowering operator at `i` commutes with right multiplication by `θⱼ`. -/
theorem halfKashiwaraE_mul_halfGenerator (hij : i ≠ j) (x : H) :
    halfKashiwaraE hgen (x * θ j) = halfKashiwaraE hgen x * θ j :=
  halfKashiwaraE_comm hgen (G := LinearMap.mulRight K (θ j)) (fun x => mul_assoc _ _ _)
    (fun x hx => by simp [SigmaDerivation.leibniz, hx, hij]) x

private theorem halfRemoveRight_generator_mul (hij : i ≠ j) (x : H) :
    halfRemoveRight χ hχ j (θ i * x) = θ i * halfRemoveRight χ hχ j x := by
  simp [halfRemoveRight_mul, hij.symm]

/-- For `i ≠ j`, the raising operator at `i` commutes with the right skew derivative at `j`. -/
theorem halfKashiwaraF_halfRemoveRight (hij : i ≠ j) (x : H) :
    halfKashiwaraF hgen (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfKashiwaraF hgen x) :=
  halfKashiwaraF_comm hgen (halfRemoveRight_generator_mul hij)
    (fun x hx => by rw [halfRemove_halfRemoveRight, hx, map_zero]) x

/-- For `i ≠ j`, the lowering operator at `i` commutes with the right skew derivative at `j`. -/
theorem halfKashiwaraE_halfRemoveRight (hij : i ≠ j) (x : H) :
    halfKashiwaraE hgen (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfKashiwaraE hgen x) :=
  halfKashiwaraE_comm hgen (halfRemoveRight_generator_mul hij)
    (fun x hx => by rw [halfRemove_halfRemoveRight, hx, map_zero]) x

/-! ### Homogeneous strings -/

/-- The divided power `θᵢ^(n)` has multidegree `n αᵢ`. -/
theorem quantumDividedPower_mem_halfGradedPiece (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (θ i) n ∈ 𝒜 (single i n) := by
  rw [quantumDividedPower_def]
  refine Submodule.smul_mem _ _ ?_
  have h := SetLike.pow_mem_graded n (halfGenerator_mem_halfGradedPiece χ hχ i)
  rwa [smul_single, smul_eq_mul, mul_one] at h

include hgen in
/-- A linear map that sends every homogeneous string `θᵢ^(n) y` of multidegree `β` into a subspace
sends the whole component of multidegree `β` into it. -/
theorem map_mem_of_forall_homogeneous_string {β : ι →₀ ℕ} {G : Module.End K H} {W : Submodule K H}
    (h : ∀ (n : ℕ) (γ : ι →₀ ℕ) (y : H), single i n + γ = β → y ∈ 𝒜 γ →
      halfRemove χ hχ i y = 0 →
      G (quantumDividedPower (q ^ D.symmetrizer i) (θ i) n * y) ∈ W) {x : H} (hx : x ∈ 𝒜 β) :
    G x ∈ W := by
  have key (x : H) : G (DirectSum.decompose 𝒜 x β) ∈ W := by
    induction x using halfString_induction hgen with
    | zero => simp
    | add x y hx hy =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
      exact add_mem hx hy
    | string n y hy =>
      by_cases hn : single i n ≤ β
      · rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (quantumDividedPower_mem_halfGradedPiece i n) hn]
        refine h n _ _ (add_tsub_cancel_of_le hn) (SetLike.coe_mem _) ?_
        rcases Nat.eq_zero_or_pos ((β - single i n) i) with h0 | h0
        · exact halfRemove_eq_zero_of_mem_halfGradedPiece h0 (SetLike.coe_mem _)
        · have h1 : β - single i n - single i 1 + single i 1 = β - single i n :=
            tsub_add_cancel_of_le (single_le_iff.2 h0)
          rw [← h1, ← decompose_halfRemove, hy]
          simp
      · rw [DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 (quantumDividedPower_mem_halfGradedPiece i n) hn,
          map_zero]
        exact zero_mem _
  simpa [DirectSum.decompose_of_mem_same 𝒜 hx] using key x

/-- Kashiwara's raising operator raises the multidegree by the `i`th unit vector. -/
theorem halfKashiwaraF_mem_halfGradedPiece {β : ι →₀ ℕ} {x : H} (hx : x ∈ 𝒜 β) :
    halfKashiwaraF hgen x ∈ 𝒜 (β + single i 1) := by
  refine map_mem_of_forall_homogeneous_string hgen (fun n γ y hγ hy h0 => ?_) hx
  rw [halfKashiwaraF_quantumDividedPower_mul hgen n h0, ← hγ, add_right_comm, ← single_add]
  exact SetLike.mul_mem_graded (quantumDividedPower_mem_halfGradedPiece i (n + 1)) hy

end Strings

/-! ### Nilpotence of the skew commutator -/

section Nilpotent

variable {i : ι} (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

private theorem halfScale_qCommString (hq : q ^ D.symmetrizer i ≠ 0) (j : ι) (r : ℕ) :
    halfScale χ hχ (χ i) (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) r) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) •
        qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) r := by
  have h : χ i i ^ r * χ i j = (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) := by
    rw [cartanBraiding_self, cartanBraiding_apply, ← pow_mul, add_comm, zpow_add₀ hq]
    norm_cast
  simp only [map_qCommString, halfScale_generator, qCommString_smul, h]

include hgen in
private theorem halfAd_qCommString (j : ι) (r : ℕ) :
    halfAd χ hχ i (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) r) =
      quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) •
        qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) (r + 1) := by
  rw [halfAd_apply, halfScale_qCommString hgen.ne_zero, smul_mul_assoc]
  exact mul_qCommString_sub _ _ (quantumFactorial_ne_zero hgen _)

private theorem halfAd_iterate_smul (n : ℕ) (a : K) (x : H) :
    (halfAd χ hχ i)^[n] (a • x) = a • (halfAd χ hχ i)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, map_smul, ih, Function.iterate_succ_apply]

include hgen in
private theorem halfAd_iterate_qCommString {j : ι} (hij : i ≠ j) (n : ℕ) :
    ∀ r, r + n = D.serreLength i j → (halfAd χ hχ i)^[n]
      (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) r) = 0 := by
  induction n with
  | zero =>
    rintro r rfl
    exact qCommString_halfGenerator_serreLength_eq_zero D q hij (quantumFactorial_ne_zero hgen _)
  | succ n ih =>
    intro r hr
    rw [Function.iterate_succ_apply, halfAd_qCommString hgen, halfAd_iterate_smul,
      ih (r + 1) (by omega), smul_zero]

include hgen in
/-- The skew commutator `x ↦ θᵢ x - σᵢ(x) θᵢ` is locally nilpotent on the kernel of `Rᵢ`. -/
theorem exists_halfAd_iterate_eq_zero {x : H} (hx : halfRemoveRight χ hχ i x = 0) :
    ∃ n, (halfAd χ hχ i)^[n] x = 0 := by
  rw [← mem_halfRemoveRightKer,
    halfRemoveRightKer_eq_adjoin_qCommString fun j _ => quantumFactorial_ne_zero hgen _] at hx
  obtain ⟨n, hn⟩ := (halfAd χ hχ i).exists_iterate_eq_zero_of_mem_adjoin (c := χ i i)
    (fun x => by simp [halfAd_apply, smul_sub]) (by
      rintro _ ⟨j, hij, r, hr, rfl⟩
      refine ⟨D.serreLength i j - r, fun l => ?_⟩
      have h : ∀ l, ∃ a : K, (halfScale χ hχ (χ i))^[l]
          (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) r) =
          a • qCommString (q ^ D.symmetrizer i) (D.cartan i j) (θ i) (θ j) r := by
        intro l
        induction l with
        | zero => exact ⟨1, by simp⟩
        | succ l ih =>
          obtain ⟨a, ha⟩ := ih
          exact ⟨a * _, by rw [Function.iterate_succ_apply', ha, map_smul,
            halfScale_qCommString hgen.ne_zero, smul_smul]⟩
      obtain ⟨a, ha⟩ := h l
      rw [ha, halfAd_iterate_smul, halfAd_iterate_qCommString hgen hij _ r (by omega),
        smul_zero]) hx
  exact ⟨n, hn 0⟩

end Nilpotent

/-- The reversal commutes with diagonal scalings. -/
theorem halfReverse_halfScale (c : ι → K) (x : H) :
    ρ (halfScale χ hχ c x) = halfScale χ hχ c (ρ x) := by
  have hx : x ∈ Algebra.adjoin K (Set.range θ) := by
    rw [adjoin_range_halfGenerator]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, halfReverse_mul, hx, hy]

/-! ### The system -/

section System

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

omit [DecidableEq ι] in
theorem cartanBraiding_self_eq_inv_zpow (i : ι) :
    χ i i = ((q ^ D.symmetrizer i)⁻¹) ^ (-2 : ℤ) := by
  rw [cartanBraiding_self, inv_zpow', neg_neg]
  norm_cast

/-- The conjugate of an operator on the half algebra by the reversal. -/
@[expose] def halfConj (G : Module.End K H) : Module.End K H :=
  (ρ : H →ₗ[K] H) ∘ₗ G ∘ₗ (ρ : H →ₗ[K] H)

@[simp] theorem halfConj_apply (G : Module.End K H) (x : H) : halfConj G x = ρ (G (ρ x)) := rfl

/-- The left action of the boson algebra on the half algebra at the index `i`, with parameter
`qᵢ⁻¹`. -/
@[expose] def halfBoson (i : ι) : BosonBimodule (q ^ D.symmetrizer i)⁻¹ H :=
  halfBosonBimodule χ hχ i (cartanBraiding_self_eq_inv_zpow i)

private theorem dividedLeft_apply {p : K} (hp : IsGenericQuantumParameter p)
    (M : BosonBimodule p H) (n : ℕ) (x : H) :
    M.dividedLeft n x = (quantumFactorial p n)⁻¹ • (M.mulLeft ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [M.dividedLeft_succ hp, ih, map_smul, smul_smul, quantumFactorial_succ, mul_inv, mul_comm,
      pow_succ', mul_apply_eq_comp]

theorem halfBoson_dividedLeft {i : ι} (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (n : ℕ) (x : H) : (halfBoson i).dividedLeft n x =
      quantumDividedPower (q ^ D.symmetrizer i) (θ i) n * x := by
  have h : ((halfBoson (D := D) (q := q) i).mulLeft ^ n) x = θ i ^ n * x := by
    change (LinearMap.mulLeft K (θ i) ^ n) x = _
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
  rw [dividedLeft_apply hi.inv, h, quantumFactorial_inv, quantumDividedPower_def, smul_mul_assoc]

theorem halfBoson_flip_dividedLeft {i : ι} (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (n : ℕ) (x : H) : (halfBoson i).flip.dividedLeft n x =
      x * quantumDividedPower (q ^ D.symmetrizer i) (θ i) n := by
  have h : ((halfBoson (D := D) (q := q) i).flip.mulLeft ^ n) x = x * θ i ^ n := by
    change (LinearMap.mulRight K (θ i) ^ n) x = _
    rw [LinearMap.pow_mulRight, LinearMap.mulRight_apply]
  rw [dividedLeft_apply hi.inv, h, quantumFactorial_inv, quantumDividedPower_def, mul_smul_comm]

theorem isStringOperators_halfBoson {i : ι} (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    (halfBoson i).IsStringOperators (halfKashiwaraF hi) (halfKashiwaraE hi) where
  raise n x hx := by
    rw [halfBoson_dividedLeft hi, halfBoson_dividedLeft hi]
    exact halfKashiwaraF_quantumDividedPower_mul hi n hx
  lower n x hx := by
    rw [halfBoson_dividedLeft hi, halfBoson_dividedLeft hi]
    exact halfKashiwaraE_quantumDividedPower_succ_mul hi n hx
  lower_eq_zero x hx := (halfKashiwaraE_eq_zero_iff hi).2 hx
  removeLeft_sub x := (halfKashiwaraE_eq_zero_iff hi).1 (by
    rw [map_sub, halfKashiwaraE_halfKashiwaraF, sub_self])

private theorem halfReverse_quantumDividedPower (i : ι) (n : ℕ) :
    ρ (quantumDividedPower (q ^ D.symmetrizer i) (θ i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (θ i) n := by
  simp [quantumDividedPower_def]

theorem isStringOperators_halfBoson_flip {i : ι}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    (halfBoson i).flip.IsStringOperators (halfConj (halfKashiwaraF hi))
      (halfConj (halfKashiwaraE hi)) := by
  have hL (x : H) (hx : halfRemoveRight χ hχ i x = 0) : halfRemove χ hχ i (ρ x) = 0 := by
    rw [halfRemove_halfReverse, hx, map_zero]
  refine ⟨fun n x hx => ?_, fun n x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [halfBoson_flip_dividedLeft hi, halfBoson_flip_dividedLeft hi, halfConj_apply, halfReverse_mul,
      halfReverse_quantumDividedPower, halfKashiwaraF_quantumDividedPower_mul hi n (hL x hx),
      halfReverse_mul, halfReverse_halfReverse, halfReverse_quantumDividedPower]
  · rw [halfBoson_flip_dividedLeft hi, halfBoson_flip_dividedLeft hi, halfConj_apply, halfReverse_mul,
      halfReverse_quantumDividedPower, halfKashiwaraE_quantumDividedPower_succ_mul hi n (hL x hx),
      halfReverse_mul, halfReverse_halfReverse, halfReverse_quantumDividedPower]
  · rw [halfConj_apply, (halfKashiwaraE_eq_zero_iff hi).2 (hL x hx), map_zero]
  · have h : halfRemove χ hχ i (ρ x - halfKashiwaraF hi (halfKashiwaraE hi (ρ x))) = 0 :=
      (isStringOperators_halfBoson hi).removeLeft_sub (ρ x)
    change halfRemoveRight χ hχ i _ = 0
    rw [← (halfReverse χ hχ).map_eq_zero_iff, ← halfRemove_halfReverse]
    simpa using h

/-- `x ↦ θᵢ x - σᵢ(x) θᵢ` is locally nilpotent on the kernel of the right skew derivative. -/
theorem isAdNilpotent_halfBoson_flip {i : ι}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    (halfBoson (D := D) (q := q) i).flip.IsAdNilpotent := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_halfAd_iterate_eq_zero hi hx
  refine ⟨n, ?_⟩
  rw [← hn, pow_apply_eq_iterate]
  congr 1
  exact funext fun y => by rw [halfAd_apply]; rfl

/-- `x ↦ x θᵢ - θᵢ σᵢ(x)` is locally nilpotent on the kernel of the left skew derivative. -/
theorem isAdNilpotent_halfBoson {i : ι} (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    (halfBoson (D := D) (q := q) i).IsAdNilpotent := by
  intro x hx
  have hx' : halfRemoveRight χ hχ i (ρ x) = 0 := by
    rw [halfRemoveRight_halfReverse, show halfRemove χ hχ i x = 0 from hx, map_zero]
  obtain ⟨n, hn⟩ := isAdNilpotent_halfBoson_flip hi (ρ x) hx'
  have key (y : H) : ρ ((halfBoson i).ad y) = (halfBoson i).flip.ad (ρ y) := by
    simp [BosonBimodule.ad, BosonBimodule.flip, halfBoson, halfReverse_halfScale]
  have h (n : ℕ) (y : H) : ρ (((halfBoson i).ad ^ n) y) = ((halfBoson i).flip.ad ^ n) (ρ y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, key]
  exact ⟨n, by rw [← (halfReverse χ hχ).map_eq_zero_iff, h, hn]⟩

/-- An operator that commutes with right multiplication by `θⱼ` and with `Rⱼ` commutes with the
operators for the right strings at `j`. -/
theorem comm_halfConj {G : Module.End K H} {j : ι}
    (hj : IsGenericQuantumParameter (q ^ D.symmetrizer j)) (h1 : ∀ x, G (x * θ j) = G x * θ j)
    (h2 : ∀ x, G (halfRemoveRight χ hχ j x) = halfRemoveRight χ hχ j (G x)) (x : H) :
    G (halfConj (halfKashiwaraF hj) x) = halfConj (halfKashiwaraF hj) (G x) ∧
      G (halfConj (halfKashiwaraE hj) x) = halfConj (halfKashiwaraE hj) (G x) := by
  have h3 (y : H) : halfConj G (θ j * y) = θ j * halfConj G y := by simp [h1]
  have h4 (y : H) (hy : halfRemove χ hχ j y = 0) : halfRemove χ hχ j (halfConj G y) = 0 := by
    rw [halfConj_apply, halfRemove_halfReverse, ← h2, halfRemoveRight_halfReverse, hy]
    simp
  constructor
  · have h := congrArg ρ (halfKashiwaraF_comm hj h3 h4 (ρ x))
    simpa using h.symm
  · have h := congrArg ρ (halfKashiwaraE_comm hj h3 h4 (ρ x))
    simpa using h.symm

/-- **The half algebra as a two-sided boson system**, with parameters `qᵢ⁻¹`, at a `q` all of whose
powers `qᵢ = q^(dᵢ)` are generic. -/
@[expose] def halfBosonSystem : BosonSystem ι K H where
  param i := (q ^ D.symmetrizer i)⁻¹
  bimod := halfBoson
  F i := halfKashiwaraF (hgen i)
  E i := halfKashiwaraE (hgen i)
  F' i := halfConj (halfKashiwaraF (hgen i))
  E' i := halfConj (halfKashiwaraE (hgen i))
  piece := 𝒜
  wt i β := -linearCombination ℕ (D.cartan i) β
  u := 1
  ops i := isStringOperators_halfBoson (hgen i)
  flip_ops i := isStringOperators_halfBoson_flip (hgen i)
  nil i := isAdNilpotent_halfBoson (hgen i)
  flip_nil i := isAdNilpotent_halfBoson_flip (hgen i)
  raise_flip_raise {i j} h x := (comm_halfConj (hgen j)
    (halfKashiwaraF_mul_halfGenerator (hgen i) h) (halfKashiwaraF_halfRemoveRight (hgen i) h) x).1
  lower_flip_raise {i j} h x := (comm_halfConj (hgen j)
    (halfKashiwaraE_mul_halfGenerator (hgen i) h) (halfKashiwaraE_halfRemoveRight (hgen i) h) x).1
  flip_lower_raise {i j} h x := ((comm_halfConj (hgen i)
    (halfKashiwaraF_mul_halfGenerator (hgen j) h.symm)
    (halfKashiwaraF_halfRemoveRight (hgen j) h.symm) x).2).symm
  raise_mem {i _ _} hx := halfKashiwaraF_mem_halfGradedPiece (hgen i) hx
  flip_raise_mem {i _ _} hx := halfReverse_mem_halfGradedPiece
    (halfKashiwaraF_mem_halfGradedPiece (hgen i) (halfReverse_mem_halfGradedPiece hx))
  scale_eq {i β x} hx := by
    have h0 := (hgen i).ne_zero
    let ψ : AddChar (ι →₀ ℕ) K :=
      { toFun := fun β => (q ^ D.symmetrizer i)⁻¹ ^ (-linearCombination ℕ (D.cartan i) β)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun β γ => by
          rw [map_add, neg_add, zpow_add₀ (inv_ne_zero h0)] }
    rw [halfGradedPiece_eq_wordSpan] at hx
    exact (halfScale χ hχ (χ i)).apply_eq_smul_of_mem_wordSpan ψ
      (fun j => by simp [ψ, cartanBraiding_apply]) hx
  removeRight_pow hx := halfRemoveRight_pow_eq_zero_of_mem_halfGradedPiece hx
  removeLeft_pow hx := halfRemove_pow_eq_zero_of_mem_halfGradedPiece hx
  wt_zero i := by simp
  wt_add_single i β := by
    rw [map_add, linearCombination_single, D.cartan_apply_self, one_smul]
    ring
  u_mem := SetLike.one_mem_graded _

end System

end TauCeti
