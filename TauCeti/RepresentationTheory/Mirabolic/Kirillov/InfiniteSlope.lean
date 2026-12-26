/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Mirabolic.FiniteVectors
public import TauCeti.RepresentationTheory.Mirabolic.Kirillov.Functions
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.NumberTheory.Padics.AddChar.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Kirillov functions of infinite slope

Let $`X` be a module over a commutative $`\mathbb{Q}_p`-algebra $`K`, let $`t \in K` act locally
nilpotently on $`X`, and let $`\varepsilon` be an additive character of $`\mathbb{Q}_p` with values
in $`K`. The mirabolic group $`P = P(\mathbb{Q}_p)` acts on the functions
$`\varphi : \mathbb{Q}_p^x \to X` by the Kirillov action
$`\left(\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix} \varphi\right)(x) = \varepsilon(b x) e^{t b x} \varphi(a x)`
({name}`Representation.kirillovAction` of {name}`AddChar.kirillovTwist`), read as a representation
over any field $`L` acting on $`X` compatibly with $`K`. This file computes its vectors of infinite
slope ({name}`Representation.infiniteSlope`).

Write $`T_n(x) = \sum_{i < p^n} \varepsilon(i x) e^{t i x}`. The operator
$`\left(\sum_{i < p^n} u(i)\right)^k \operatorname{diag}(p^m, 1)` of the infinite-slope condition
sends $`\varphi` to $`x \mapsto T_n(x)^k \varphi(p^m x)`. Assume that $`\varepsilon` is trivial on
$`\mathbb{Z}_p` and that $`\varepsilon(p^{-1}) - 1` is a unit of $`K`, as for the character of
$`\mathbb{Q}_p` with values in $`L_{\infty} = L(\mu_{p^{\infty}})` attached to a compatible system
of $`p`-power roots of unity. Then $`\varepsilon(z) - 1` is a unit whenever $`\|z\| > 1`
({name}`AddChar.isUnit_sub_one_of_one_lt_norm`). On vectors killed by $`t`, $`T_n(x)` is the scalar
$`\sum_{i < p^n} \varepsilon(i x)`, which is

* $`p^n`, a unit, when $`x \in \mathbb{Z}_p`;
* a unit when $`\|x\| > p^n`, since
  $`(\varepsilon(x) - 1) \sum_{i < p^n} \varepsilon(x)^i = \varepsilon(p^n x) - 1`;
* zero when $`1 < \|x\| \le p^n`, for the same reason

({name}`AddChar.isUnit_sum_range_of_norm_le_one`, {name}`AddChar.isUnit_sum_range_of_lt_norm` and
{name}`AddChar.sum_range_nat_mul_eq_zero_of_one_lt_norm`).

Since $`t` is locally nilpotent, $`T_n(x)` is injective in the first two cases and kills every
vector killed by $`t^k` after $`k` steps in the third. Hence a function of infinite slope vanishes
outside a compact subset of $`\mathbb{Q}_p^x`, and conversely a $`\Gamma`-equivariant function
supported on finitely many shells $`p^j \mathbb{Z}_p^x` has infinite slope. Inside
$`\operatorname{LP}(\mathbb{Q}_p^\times, X)^\Gamma` the vectors of infinite slope are thus exactly
the compactly supported functions $`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma`. This is the
function-side half of the identification of the $`P`-finite vectors of infinite slope of a
representation of $`\operatorname{GL}_2(\mathbb{Q}_p)` with the compactly supported functions of its
Kirillov model.

## Main results

* {forward}`Representation.hasCompactSupport_of_mem_infiniteSlope`: a function
  $`\mathbb{Q}_p^x \to X` of infinite slope has compact support in $`\mathbb{Q}_p^x`. Hence
  ({forward}`Representation.mem_compactKirillovFunctions_of_mem_infiniteSlope`) a
  $`\Gamma`-equivariant function of infinite slope lies in
  $`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma`.
* {forward}`Representation.compactKirillovFunctions_le_infiniteSlope`: every function in
  $`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma` has infinite slope.
* {forward}`Representation.infiniteSlope_inf_kirillovFunctions` and
  {forward}`Representation.mem_infiniteSlope_iff_mem_compactKirillovFunctions`: the functions of
  infinite slope in $`\operatorname{LP}(\mathbb{Q}_p^\times, X)^\Gamma` form
  $`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma`.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), Définition 7.4, Remarque 7.5 and Proposition 7.6.
* P. Colmez, _Représentations de $`\operatorname{GL}_2(\mathbb{Q}_p)` et
  $`(\varphi, \Gamma)`-modules_, Astérisque 330 (2010), §VI.
-/

public section

open Finset Function Multiplicative SemidirectProduct TauCeti

namespace Representation

/-! ### Vectors of infinite slope -/

section InfiniteSlope

variable {p : ℕ} [Fact p.Prime] {L K X : Type*} [Field L] [CommRing K] [Algebra ℚ_[p] K]
  [AddCommGroup X] [Module K X] [Module ℚ X] [Module L X] [LinearMap.CompatibleSMul X X L K]
  {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0) {ε : AddChar ℚ_[p] K}

/-- The infinite-slope operator $`\left(\sum_{i < p^n} u(i)\right)^k \operatorname{diag}(p^m, 1)` of
the Kirillov action of $`\varepsilon(y) e^{t y}` acts on the value at {lean}`x` by $`T_n(x)^k` after
the dilation by $`p^m`. -/
private lemma sum_pow_apply_padicPhi_zpow_apply (n k : ℕ) (m : ℤ) (φ : ℚ_[p]ˣ → X)
    (x : ℚ_[p]ˣ) :
    ((∑ i ∈ range (p ^ n),
      kirillovAction ((ε.kirillovTwist t ht).restrictScalars L) (inl (ofAdd (i : ℚ_[p])))) ^ k)
        (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)
          (AffineGroup.padicPhi p ^ m) φ) x =
      ((∑ i ∈ range (p ^ n), ε.kirillovTwist t ht (ofAdd ((i : ℚ_[p]) * x))) ^ k)
        (φ (padicPrimeUnit p ^ m * x)) := by
  rw [sum_kirillovAction_inl_pow_apply, kirillovAction_padicPhi_zpow_apply,
    pow_apply_eq_iterate, pow_apply_eq_iterate]
  -- The restricted operators have the same underlying functions.
  congr 1
  ext w
  simp [LinearMap.sum_apply]

/-- *A function of infinite slope has compact support in $`\mathbb{Q}_p^x`.* Let {lean}`ε` be
trivial on $`\mathbb{Z}_p` with $`\varepsilon(p^{-1}) - 1` a unit. A function
$`\varphi : \mathbb{Q}_p^x \to X` of infinite slope for the Kirillov action of
$`\varepsilon(y) e^{t y}` vanishes near $`0` and near $`\infty`. -/
theorem hasCompactSupport_of_mem_infiniteSlope (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {φ : ℚ_[p]ˣ → X}
    (hφ : φ ∈ (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope) :
    HasCompactSupport φ := by
  obtain ⟨n, k, m, h⟩ := (mem_infiniteSlope_iff _).1 hφ
  set w : ℚ_[p]ˣ := (padicPrimeUnit p ^ m)⁻¹
  have hw : 0 < ‖(w : ℚ_[p])‖ := norm_pos_iff.2 w.ne_zero
  -- The value at `z` vanishes unless `1 < ‖w z‖ ≤ p^n`.
  have key (z : ℚ_[p]ˣ) (hz : φ z ≠ 0) :
      1 < ‖(w : ℚ_[p])‖ * ‖(z : ℚ_[p])‖ ∧ ‖(w : ℚ_[p])‖ * ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ n := by
    have hx := congr_fun h (w * z)
    rw [sum_pow_apply_padicPhi_zpow_apply, mul_inv_cancel_left, Pi.zero_apply] at hx
    rw [← norm_mul, ← Units.val_mul]
    exact ⟨lt_of_not_ge fun h1 ↦ hz <| AddChar.eq_zero_of_sum_kirillovTwist_pow_apply_eq_zero ht ε
        (ε.isUnit_sum_range_of_norm_le_one hε h1 n) hx,
      le_of_not_gt fun h2 ↦ hz <| AddChar.eq_zero_of_sum_kirillovTwist_pow_apply_eq_zero ht ε
        (ε.isUnit_sum_range_of_lt_norm hε hεp h2) hx⟩
  -- Hence `φ` is supported in the units of a compact annulus.
  refine HasCompactSupport.intro (isCompact_setOf_le_norm_val_le (inv_pos.2 hw)
    (‖(w : ℚ_[p])‖⁻¹ * (p : ℝ) ^ n)) fun z hz ↦ ?_
  by_contra hz'
  exact hz ⟨(inv_le_iff_one_le_mul₀' hw).2 (key z hz').1.le, (le_inv_mul_iff₀ hw).2 (key z hz').2⟩

variable (σ : Representation L ℤ_[p]ˣ X)

/-- *A $`\Gamma`-equivariant function of infinite slope lies in
$`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma`.* -/
theorem mem_compactKirillovFunctions_of_mem_infiniteSlope (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {φ : ℚ_[p]ˣ → X}
    (hφσ : ∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x))
    (hφ : φ ∈ (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope) :
    φ ∈ σ.compactKirillovFunctions :=
  mem_compactKirillovFunctions_iff.2 ⟨hφσ, hasCompactSupport_of_mem_infiniteSlope ht hε hεp hφ⟩

variable {σ}

/-- *Every function in $`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma` has infinite slope* for
the Kirillov action of $`\tau(y) = \varepsilon(y) e^{t y}`, when {lean}`ε` is trivial on
$`\mathbb{Z}_p` with $`\varepsilon(p^{-1}) - 1` a unit and $`\sigma_a \tau(y) = \tau(a y) \sigma_a`.
-/
theorem compactKirillovFunctions_le_infiniteSlope (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1))
    (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((ε.kirillovTwist t ht).restrictScalars L (ofAdd y) v) =
        (ε.kirillovTwist t ht).restrictScalars L (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v)) :
    σ.compactKirillovFunctions ≤
      (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope := by
  intro φ hφ
  obtain ⟨-, hfin⟩ := mem_compactKirillovFunctions_iff_finite.1 hφ
  obtain ⟨lo, hlo⟩ := hfin.bddBelow
  obtain ⟨hi, hhi⟩ := hfin.bddAbove
  -- The finitely many nonzero values `φ (p^j)` are killed by a common power of `t`.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ j : ℤ, t ^ k • φ (padicPrimeUnit p ^ j) = 0 := by
    choose kf hkf using fun j : ℤ ↦ ht (φ (padicPrimeUnit p ^ j))
    refine ⟨hfin.toFinset.sup kf, fun j ↦ ?_⟩
    by_cases hj : φ (padicPrimeUnit p ^ j) = 0
    · rw [hj, smul_zero]
    rw [← Nat.sub_add_cancel (Finset.le_sup (hfin.mem_toFinset.2 hj)), pow_add, mul_smul, hkf,
      smul_zero]
  set ρ := kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)
  set n := (hi + 1 - lo).toNat
  refine (mem_infiniteSlope_iff _).2 ⟨n, k, hi + 1, ?_⟩
  -- The image of `φ` lies in `LP(ℚ_pˣ, X)^Γ`, so it suffices to evaluate it at the powers of `p`.
  have hmem (l : ℕ) {ψ : ℚ_[p]ˣ → X} (hψ : ψ ∈ σ.kirillovFunctions) :
      ((∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ l) ψ ∈ σ.kirillovFunctions := by
    induction l with
    | zero => simpa using hψ
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ ↦ kirillovAction_apply_mem_kirillovFunctions σ h _ ih
  refine ext_of_mem_kirillovFunctions (hmem k (kirillovAction_apply_mem_kirillovFunctions σ h _
    (compactKirillovFunctions_le_kirillovFunctions σ hφ))) (zero_mem _) fun j ↦ ?_
  rw [sum_pow_apply_padicPhi_zpow_apply, ← zpow_add, Pi.zero_apply]
  by_cases hj : φ (padicPrimeUnit p ^ (hi + 1 + j)) = 0
  · rw [hj, map_zero]
  -- `lo ≤ hi + 1 + j ≤ hi`, so `1 < ‖p^j‖ ≤ p^n` and `T_n(p^j)` has vanishing character sum.
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h1 := hlo hj
  have h2 := hhi hj
  have hnorm : ‖((padicPrimeUnit p ^ j : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-j) := by
    rw [Units.val_zpow_eq_zpow_val, coe_padicPrimeUnit, Padic.norm_p_zpow]
  refine AddChar.sum_kirillovTwist_pow_apply_eq_zero ht ε
    (ε.sum_range_nat_mul_eq_zero_of_one_lt_norm hε hεp ?_ ?_) (hk _)
  · rw [hnorm]
    exact one_lt_zpow₀ hp (by omega)
  · rw [hnorm, ← zpow_natCast]
    exact zpow_le_zpow_right₀ hp.le (by omega)

/-- *The functions of infinite slope in $`\operatorname{LP}(\mathbb{Q}_p^\times, X)^\Gamma` form
$`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma`.* Let {lean}`ε` be trivial on $`\mathbb{Z}_p`
with $`\varepsilon(p^{-1}) - 1` a unit, and let $`\sigma_a \tau(y) = \tau(a y) \sigma_a` for
$`\tau(y) = \varepsilon(y) e^{t y}`. -/
theorem infiniteSlope_inf_kirillovFunctions (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1))
    (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((ε.kirillovTwist t ht).restrictScalars L (ofAdd y) v) =
        (ε.kirillovTwist t ht).restrictScalars L (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v)) :
    (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope ⊓
      σ.kirillovFunctions = σ.compactKirillovFunctions :=
  le_antisymm (fun _ hφ ↦ mem_compactKirillovFunctions_of_mem_infiniteSlope ht σ hε hεp
      (mem_kirillovFunctions_iff.1 hφ.2).1 hφ.1)
    (le_inf (compactKirillovFunctions_le_infiniteSlope ht hε hεp h)
      (compactKirillovFunctions_le_kirillovFunctions σ))

/-- *A function in $`\operatorname{LP}(\mathbb{Q}_p^\times, X)^\Gamma` has infinite slope exactly
when it lies in $`\operatorname{LP}_c(\mathbb{Q}_p^\times, X)^\Gamma`.* -/
theorem mem_infiniteSlope_iff_mem_compactKirillovFunctions (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1))
    (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((ε.kirillovTwist t ht).restrictScalars L (ofAdd y) v) =
        (ε.kirillovTwist t ht).restrictScalars L (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v))
    {φ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.kirillovFunctions) :
    φ ∈ (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope ↔
      φ ∈ σ.compactKirillovFunctions := by
  rw [← infiniteSlope_inf_kirillovFunctions ht hε hεp h, Submodule.mem_inf, and_iff_left hφ]

end InfiniteSlope

end Representation
