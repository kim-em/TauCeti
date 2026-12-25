/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The completely bounded norm of a Schur multiplier

Let $`\mu` and $`\nu` be σ-finite measures on $`\alpha` and $`\beta`, with scalars
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. For s-finite measures $`\rho` on $`\gamma` and
$`\sigma` on $`\delta`, such as counting measure on {forward_lean}`Fin m` or on $`\mathbb{N}`, the
*amplified symbol* of $`M \in L^{\infty}(\mu \otimes \nu)` is

$`M_{\rho,\sigma}((x, i), (y, j)) = M(x, y)`,

a class in $`L^{\infty}((\mu \otimes \rho) \otimes (\nu \otimes \sigma))`
({forward}`TauCeti.amplifySymbol`). Since $`(x, i, y, j) \mapsto (x, y)` pushes
$`(\mu \otimes \rho) \otimes (\nu \otimes \sigma)` forward to
$`\rho(\gamma) \sigma(\delta) \cdot (\mu \otimes \nu)`
({name}`MeasureTheory.Measure.map_prodMap_fst_fst`), possibly with
$`\rho(\gamma) \sigma(\delta) = \infty`, the class of $`M_{\rho,\sigma}` depends only on the class
of $`M`, and $`M \mapsto M_{\rho,\sigma}` is a unital algebra homomorphism which preserves the
essential supremum when $`\rho \ne 0` and $`\sigma \ne 0` ({forward}`TauCeti.norm_amplifySymbol`).

For $`m : \mathbb{N}` and counting measure on {forward_lean}`Fin m` this is the symbol
$`M_m(x, i, y, j) = M(x, y)` on {forward_lean}`Ω × Fin m`. Identifying
$`L^2(\mu \otimes \operatorname{count})` with the Hilbert sum of $`m` copies of $`L^2(\mu)`, an
operator becomes an $`m \times m` block matrix of operators, and $`S_{M_m}` applies $`S_M` to every
block; that identification is not made in this file. For $`1 \le p \le \infty` the *completely
bounded $`S_p` norm* of the Schur multiplier is

$`\|S_M\|_{cb,p} = \sup_m \|S_{M_m}\|_p \in [0, \infty]`

({forward}`TauCeti.schurMultiplierCbNorm`), with $`\|S_{M_m}\|_p` the $`S_p` norm
{name}`TauCeti.schurMultiplierNorm` on
$`S_p(L^2(\nu \otimes \operatorname{count}), L^2(\mu \otimes \operatorname{count}))`; the level
$`m = 0` is the zero space and contributes $`0`. As a function of the class of $`M`, it is unchanged
when $`M` is changed on a null set.

* $`\|S_{M_m}(A)\|_p \le \|S_M\|_{cb,p} \|A\|_p` for $`A` of finite $`p`-gauge at every level
  ({forward}`TauCeti.schattenGauge_schurMultiplierOperator_amplifySymbol_le`), and
  $`\|S_M\|_{cb,p} \le c` exactly when $`\|S_{M_m}\|_p \le c` for every $`m`
  ({forward}`TauCeti.schurMultiplierCbNorm_le_iff`).
* $`M \mapsto \|S_M\|_{cb,p}` is a norm with values in $`[0, \infty]`
  ({forward}`TauCeti.schurMultiplierCbNorm_zero`, {forward}`TauCeti.schurMultiplierCbNorm_smul`,
  {forward}`TauCeti.schurMultiplierCbNorm_add_le`,
  {forward}`TauCeti.schurMultiplierCbNorm_eq_zero_iff`), and
  $`\|S_{MN}\|_{cb,p} \le \|S_M\|_{cb,p} \|S_N\|_{cb,p}` in $`[0, \infty]` with no exception
  ({forward}`TauCeti.schurMultiplierCbNorm_mul_le`).
* At $`p = 2` the completely bounded norm is the essential supremum of the symbol,
  $`\|S_M\|_{cb,2} = \|M\|_{\infty}` ({forward}`TauCeti.schurMultiplierCbNorm_two`), as is the norm
  ({name}`TauCeti.schurMultiplierNorm_two`): at every level $`m \ge 1`,
  $`\|S_{M_m}\|_2 = \|M_m\|_{\infty} = \|M\|_{\infty}`.
* When $`L^2(\mu) \ne 0` and $`L^2(\nu) \ne 0`, the constant symbol $`c` has $`\|S_c\|_{cb,p} = |c|`
  ({forward}`TauCeti.schurMultiplierCbNorm_smul_one`); in particular $`\|S_1\|_{cb,p} = 1`
  ({forward}`TauCeti.schurMultiplierCbNorm_one`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. *160* (2011), 71–116, Lemma 1.5, for the completely
  bounded norm of a Schur multiplier through amplified symbols, and its value on $`S_2`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β γ δ 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ} {μ : Measure α} {ν : Measure β}

/-! ### The amplified symbol -/

section Amplify

variable [SFinite ν] (ρ : Measure γ) (σ : Measure δ) [SFinite ρ] [SFinite σ]

/-- The *amplified symbol* $`M_{\rho,\sigma}((x, i), (y, j)) = M(x, y)` of
$`M \in L^{\infty}(\mu \otimes \nu)`, for s-finite measures {lean}`ρ` and {lean}`σ`, as a unital
algebra homomorphism
$`L^{\infty}(\mu \otimes \nu) \to L^{\infty}((\mu \otimes \rho) \otimes (\nu \otimes \sigma))`
({forward}`TauCeti.coeFn_amplifySymbol`). -/
def amplifySymbol :
    Lp 𝕜 ∞ (μ.prod ν) →ₐ[𝕜] Lp 𝕜 ∞ ((μ.prod ρ).prod (ν.prod σ)) :=
  AlgHom.ofLinearMap
    (Lp.compQuasiMeasurePreservingTop 𝕜
      (Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ)).toLinearMap
    (Lp.ext <| by
      have hf := Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ
      filter_upwards [Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf (1 : Lp 𝕜 ∞ (μ.prod ν)),
        coeFn_one (E := 𝕜),
        hf.ae_eq_comp (coeFn_one (E := 𝕜) (μ := μ.prod ν))] with q h₁ h₂ h₃
      simp only [ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.one_apply] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, ← h₃])
    (fun M N ↦ Lp.ext <| by
      have hf := Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ
      have h := Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) (E := 𝕜) hf
      filter_upwards [h (M * N), h M, h N, coeFn_mul (R := 𝕜) _ _,
        hf.ae_eq_comp (coeFn_mul M N)] with q h₁ h₂ h₃ h₄ h₅
      simp only [ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.mul_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
      rw [h₁, h₄, h₂, h₃, h₅])

private theorem amplifySymbol_apply (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ M = Lp.compQuasiMeasurePreservingTop 𝕜
      (Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ) M :=
  (rfl)

/-- *The defining property of the amplified symbol.*
$`M_{\rho,\sigma}((x, i), (y, j)) = M(x, y)` almost everywhere. -/
theorem coeFn_amplifySymbol (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ M =ᵐ[(μ.prod ρ).prod (ν.prod σ)] fun q ↦ M (q.1.1, q.2.1) := by
  rw [amplifySymbol_apply]
  exact Lp.coeFn_compQuasiMeasurePreservingTop _ M

/-- Amplifying a symbol does not increase its essential supremum. -/
theorem norm_amplifySymbol_le (M : Lp 𝕜 ∞ (μ.prod ν)) : ‖amplifySymbol ρ σ M‖ ≤ ‖M‖ := by
  rw [amplifySymbol_apply]
  exact Lp.norm_compQuasiMeasurePreservingTop_le _ M

/-- *The amplified symbol has the same essential supremum*,
$`\|M_{\rho,\sigma}\|_{\infty} = \|M\|_{\infty}`, when $`\rho \ne 0` and $`\sigma \ne 0`. -/
@[simp]
theorem norm_amplifySymbol [NeZero ρ] [NeZero σ] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖amplifySymbol ρ σ M‖ = ‖M‖ := by
  rw [amplifySymbol_apply]
  exact Lp.norm_compQuasiMeasurePreservingTop _
    (mul_ne_zero (NeZero.ne (ρ Set.univ)) (NeZero.ne (σ Set.univ)))
    (Measure.map_prodMap_fst_fst μ ν ρ σ) M

@[simp]
theorem enorm_amplifySymbol [NeZero ρ] [NeZero σ] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖amplifySymbol ρ σ M‖ₑ = ‖M‖ₑ := by
  rw [← ofReal_norm, norm_amplifySymbol, ofReal_norm]

end Amplify

/-! ### The completely bounded norm -/

variable [SigmaFinite μ] [SigmaFinite ν] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The *completely bounded $`S_p` norm* $`\|S_M\|_{cb,p} \in [0, \infty]` of the Schur multiplier
with symbol {lean}`M`: the supremum over $`m` of the $`S_p` norms of the Schur multipliers of the
amplified symbols $`M_m((x, i), (y, j)) = M(x, y)` on {forward_lean}`Ω × Fin m`, with counting
measure on {forward_lean}`Fin m`. -/
def schurMultiplierCbNorm (M : Lp 𝕜 ∞ (μ.prod ν)) : ℝ≥0∞ :=
  ⨆ m : ℕ, schurMultiplierNorm p
    (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M)

theorem schurMultiplierCbNorm_def (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p M = ⨆ m : ℕ, schurMultiplierNorm p
      (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) :=
  (rfl)

variable {p}

/-- Every level is bounded by the completely bounded norm: $`\|S_{M_m}\|_p \le \|S_M\|_{cb,p}`. -/
theorem schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (M : Lp 𝕜 ∞ (μ.prod ν))
    (m : ℕ) :
    schurMultiplierNorm p
        (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) ≤
      schurMultiplierCbNorm p M :=
  le_iSup (fun m : ℕ ↦ schurMultiplierNorm p
    (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M)) m

/-- $`\|S_M\|_{cb,p} \le c` exactly when $`\|S_{M_m}\|_p \le c` at every level $`m`. -/
theorem schurMultiplierCbNorm_le_iff {M : Lp 𝕜 ∞ (μ.prod ν)} {c : ℝ≥0∞} :
    schurMultiplierCbNorm p M ≤ c ↔ ∀ m : ℕ, schurMultiplierNorm p
      (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) ≤ c :=
  iSup_le_iff

/-- *The defining bound.* At every level {lean}`m`, $`\|S_{M_m}(A)\|_p \le \|S_M\|_{cb,p} \|A\|_p`
for {lean}`A` of finite {lean}`p`-gauge. -/
theorem schattenGauge_schurMultiplierOperator_amplifySymbol_le (M : Lp 𝕜 ∞ (μ.prod ν)) {m : ℕ}
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure (Fin m))))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure (Fin m))))}
    (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p (schurMultiplierOperator
        (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M)
        A).toContinuousLinearMap ≤
      schurMultiplierCbNorm p M * schattenGauge p A.toContinuousLinearMap :=
  (schattenGauge_schurMultiplierOperator_le _ hA).trans <|
    mul_le_mul_left (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m) _

@[simp]
theorem schurMultiplierCbNorm_zero : schurMultiplierCbNorm p (0 : Lp 𝕜 ∞ (μ.prod ν)) = 0 := by
  simp [schurMultiplierCbNorm_def]

theorem schurMultiplierCbNorm_smul (c : 𝕜) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (c • M) = ‖c‖ₑ * schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, map_smul, schurMultiplierNorm_smul, ENNReal.mul_iSup]

@[simp]
theorem schurMultiplierCbNorm_neg (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (-M) = schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, map_neg, schurMultiplierNorm_neg]

theorem schurMultiplierCbNorm_add_le (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (M + N) ≤ schurMultiplierCbNorm p M + schurMultiplierCbNorm p N :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦ by
    rw [map_add]
    exact (schurMultiplierNorm_add_le _ _).trans <| add_le_add
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm N m)

/-- *Definiteness.* $`\|S_M\|_{cb,p} = 0` only for $`M = 0`: already the level $`m = 1` vanishes
only for $`M = 0`, since amplification preserves the essential supremum. -/
@[simp]
theorem schurMultiplierCbNorm_eq_zero_iff {M : Lp 𝕜 ∞ (μ.prod ν)} :
    schurMultiplierCbNorm p M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schurMultiplierCbNorm_zero⟩
  have h₁ := nonpos_iff_eq_zero.1 <|
    (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M 1).trans_eq h
  rw [schurMultiplierNorm_eq_zero_iff, ← norm_eq_zero, norm_amplifySymbol, norm_eq_zero] at h₁
  exact h₁

/-- *Products of symbols.* $`\|S_{MN}\|_{cb,p} \le \|S_M\|_{cb,p} \|S_N\|_{cb,p}`, read in
$`[0, \infty]` with no exception. -/
theorem schurMultiplierCbNorm_mul_le (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (M * N) ≤ schurMultiplierCbNorm p M * schurMultiplierCbNorm p N :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦ by
    rw [map_mul]
    exact (schurMultiplierNorm_mul_le _ _).trans <| mul_le_mul'
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm N m)

/-- *The Hilbert–Schmidt endpoint.* $`\|S_M\|_{cb,2} = \|M\|_{\infty}`: at every level $`m \ge 1`,
$`\|S_{M_m}\|_2 = \|M_m\|_{\infty} = \|M\|_{\infty}`. -/
@[simp]
theorem schurMultiplierCbNorm_two (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm 2 M = ‖M‖ₑ := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_) ?_
  · rw [schurMultiplierNorm_two, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_amplifySymbol_le _ _ M)
  · simpa using schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (p := 2) M 1

/-- *The identity multiplier.* When $`L^2(\mu) \ne 0` and $`L^2(\nu) \ne 0`, $`\|S_1\|_{cb,p} = 1`.
-/
@[simp]
theorem schurMultiplierCbNorm_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] :
    schurMultiplierCbNorm p (1 : Lp 𝕜 ∞ (μ.prod ν)) = 1 := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_) ?_
  · rw [map_one, schurMultiplierNorm_def, schurMultiplierOperator_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id]
    exact schattenMapNorm_id_le
  · have : Nontrivial (Lp 𝕜 2 (Measure.count : Measure (Fin 1))) :=
      (nontrivial_Lp_iff (p := 2) ENNReal.ofNat_ne_top).2
        ⟨inferInstance, .univ, .univ, by simp, by simp⟩
    have := nontrivial_Lp_prod (E := 𝕜) (p := 2) (μ := μ) (ν := Measure.count (α := Fin 1))
      ENNReal.ofNat_ne_top
    have := nontrivial_Lp_prod (E := 𝕜) (p := 2) (μ := ν) (ν := Measure.count (α := Fin 1))
      ENNReal.ofNat_ne_top
    simpa using schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (p := p)
      (1 : Lp 𝕜 ∞ (μ.prod ν)) 1

/-- *The constant symbol.* When $`L^2(\mu) \ne 0` and $`L^2(\nu) \ne 0`, the Schur multiplier with
the constant symbol {lean}`c` has $`\|S_c\|_{cb,p} = |c|`. -/
theorem schurMultiplierCbNorm_smul_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] (c : 𝕜) :
    schurMultiplierCbNorm p (c • (1 : Lp 𝕜 ∞ (μ.prod ν))) = ‖c‖ₑ := by
  rw [schurMultiplierCbNorm_smul, schurMultiplierCbNorm_one, mul_one]

end TauCeti
