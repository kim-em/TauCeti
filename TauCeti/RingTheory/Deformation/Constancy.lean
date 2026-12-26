/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.FirstOrder
public import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.Polynomial.Truncated.Derivative
import TauCeti.RingTheory.PowerSeries.Matrix.Jet
import scripts.DocRoles

set_option doc.verso true

/-!
# The constancy criterion for power-series deformations

Let $`K` be a commutative $`\mathbb{Q}`-algebra, $`G` a group with a normal subgroup $`N`, and
$`\rho_{\infty}`, a group homomorphism from $`G` to $`GL_r(K[[t]])`, a representation with constant
determinant reducing to $`\rho_0 : G \to GL_r(K)` modulo $`t`. Write $`B_k = K[t]/(t^{k+1})`
({name}`AdjoinRoot` of $`X^{k+1}`). The _constancy criterion_ of Landesman and Litt says: if for
every $`k \ge 0` and every deformation $`\gamma`, a group homomorphism from $`G` to $`GL_r(B_k)`, of
$`\rho_0` whose restriction to $`N` is constant, the group $`H^1(N, ad^0 \gamma)` has no nonzero
$`G / N`-invariants, then the restriction of $`\rho_{\infty}` to $`N` is conjugate over $`K[[t]]` to
the constant representation $`\rho_0`, by a matrix congruent to the identity modulo $`t`
({forward}`TauCeti.exists_conj_eq_map_C_of_forall_invariants_eq_bot`).

The conjugating matrix is an infinite product $`\cdots (1 + t^3 Z_2) (1 + t^2 Z_1) (1 + t Z_0)` of
corrections with constant $`Z_k`, which converges $`t`-adically. Suppose
$`\rho_{\infty}(m) \equiv \rho_0(m)` modulo $`t^{k+1}` for $`m \in N`, and write
$`\rho_{\infty}(m) \equiv \rho_0(m) + t^{k+1} W(m)` modulo $`t^{k+2}`. Reducing $`\rho_{\infty}`
modulo $`t^{k+1}` gives a deformation $`\gamma` of $`\rho_0` over $`B_k` that is constant on $`N`.
Applying the truncated derivative $`d_{k+1} : B_{k+1} \to B_k[\varepsilon]`,
$`f \mapsto f + \varepsilon f'` ({name}`TauCeti.truncatedDerivative`), to $`\rho_{\infty}` modulo
$`t^{k+2}` gives a first-order deformation of $`\gamma` with constant determinant, whose restriction
to $`N` is $`\gamma + \varepsilon (k + 1) t^k W`. By Lemma 3.1.2 of Landesman–Litt
({name}`TauCeti.DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const`) it is the conjugate of
the constant lift by some $`1 + \varepsilon Y`, so $`(k + 1) t^k W(m) = Y \rho_0(m) - \rho_0(m) Y`
over $`B_k`. Comparing coefficients of $`t^k` gives a constant matrix $`Z` with
$`W(m) = \rho_0(m) Z - Z \rho_0(m)`, and conjugating by $`1 + t^{k+1} Z` makes
$`\rho_{\infty}(m) \equiv \rho_0(m)` modulo $`t^{k+2}`. Each correction is congruent to the identity
modulo $`t^{k+1}`, so the partial products converge.

The hypothesis is stated with the trace-zero adjoint representation $`ad^0 \gamma`, as in
{name}`TauCeti.DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const`. Since the rank is a unit
in the $`\mathbb{Q}`-algebra $`B_k`, $`ad \gamma` is the direct sum of $`ad^0 \gamma` and the
scalars, so this hypothesis is implied by the same one for $`ad \gamma`. It cannot be dropped: the
example file TauCeti.Examples.PowerSeriesDeformation gives a constant-determinant deformation of the
trivial representation of $`\mathbb{Z}` that is not conjugate to a constant one.

## Main results

* {forward}`TauCeti.exists_conj_eq_map_C_of_forall_invariants_eq_bot`: the constancy criterion.

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), arXiv:2205.15352v4, Proposition 3.2.1, pp. 21–23.
-/

public section

open Matrix PowerSeries TrivSqZeroExt groupCohomology TauCeti.groupCohomology
open scoped Polynomial

namespace TauCeti

universe u

variable {K G n : Type u} [CommRing K] [Group G] [Fintype n] [DecidableEq n]

/-- *The first-order analysis.* Let {lean}`ρ` agree with {lean}`ρ₀` on {lean}`N` modulo $`t^{k+1}`.
The truncated derivative of {lean}`ρ` modulo $`t^{k+2}` is a first-order deformation of
$`\gamma = \rho \bmod t^{k+1}` with constant determinant, so by Landesman–Litt's Lemma 3.1.2 its
restriction to {lean}`N` is the conjugate of the constant lift by some $`1 + \varepsilon Y`: the
$`(k + 1)`-jet of $`\rho'` is the commutator of $`Y` with {lean}`ρ₀` on {lean}`N`. -/
private theorem exists_jet_derivative_eq (N : Subgroup G) [N.Normal] (ρ₀ : G →* GL n K)
    (hN : ∀ (k : ℕ) (γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))),
      (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ →
      (∀ g ∈ N, γ g = GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) →
      (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation γ)) 1).invariants = ⊥)
    (ρ : G →* GL n K⟦X⟧) (h₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρ = ρ₀)
    (hdet : ∀ g, (ρ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det) (k : ℕ)
    (hk : ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (ρ g) =
      GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) :
    ∃ Y : Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])), ∀ g ∈ N, ∀ i j,
      jet K (k + 1) (d⁄dX ((ρ g : Matrix n n K⟦X⟧) i j)) =
        (Y * (ρ₀ g : Matrix n n K).map (algebraMap K _) -
            (ρ₀ g : Matrix n n K).map (algebraMap K _) * Y :
          Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) i j := by
  -- `γ` is `ρ` modulo `t^{k+1}`, a deformation of `ρ₀` over `B_k` that is constant on `N`.
  set γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])) :=
    (GeneralLinearGroup.map (jet K (k + 1)).toRingHom).comp ρ
  have hγ₀ : (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ := by
    rw [← h₀]
    ext g i j
    simp [γ]
  -- `σ = d_{k+1} ∘ ρ` is a first-order deformation of `γ` with constant determinant.
  let Φ : K⟦X⟧ →+* DualNumber (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])) :=
    ((truncatedDerivative K k).comp (jet K (k + 1 + 1))).toRingHom
  let σ : DualNumberLift γ := ⟨(GeneralLinearGroup.map Φ).comp ρ, by
    ext g i j
    simp [γ, Φ]⟩
  have hσ : σ.HasConstDet := (DualNumberLift.hasConstDet_iff σ).2 fun g ↦ by
    simp only [σ, γ, MonoidHom.comp_apply, GeneralLinearGroup.val_map_apply]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      hdet]
    simp only [Φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
      truncatedDerivative_jet, derivative_C, map_zero, inr_zero, add_zero]
  obtain ⟨Y, -, hY⟩ :=
    DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const N (hN k γ hγ₀ hk) hσ
  refine ⟨Y, fun g hg i j ↦ ?_⟩
  -- Compare the `ε`-parts of `σ(g)` and of `(1 + εY) γ(g) (1 + εY)⁻¹`.
  have hc := congrFun (congrArg DualNumberLift.cocycleFun hY) ⟨g, hg⟩
  simp only [DualNumberLift.cocycleFun_firstOrderMatrix_smul, DualNumberLift.cocycleFun_const,
    zero_sub, Pi.neg_apply, DualNumberLift.cocycleFun_restrict] at hc
  -- `d₀₁_hom_apply` is the `simps` lemma of `d₀₁`; it applies to `hc` only by `rw`.
  rw [d₀₁_hom_apply] at hc
  simp only [adRepresentation_apply, Function.comp_apply, Subgroup.coe_subtype,
    MonoidHom.comp_apply] at hc
  have h := congrArg (fun M : GL n (DualNumber (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) ↦
      ((M : Matrix n n (DualNumber (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])))) i j).snd)
    (DualNumberLift.toHom_eq_firstOrderMatrix σ g)
  simp only [coe_firstOrderMatrix, snd_dualNumberMatrix_apply, hc, neg_sub, sub_mul, mul_assoc,
    Units.inv_mul, mul_one] at h
  have hγg : (γ g : Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) =
      (ρ₀ g : Matrix n n K).map (algebraMap K _) := by
    rw [← GeneralLinearGroup.val_map_apply, ← hk g hg]
    simp only [γ, MonoidHom.comp_apply]
  rw [← hγg, ← h]
  simp [σ, Φ]

/-- *Comparing coefficients of $`t^k`.* If the $`(k + 1)`-jet of $`\rho'` is the commutator of a
matrix {lean}`Y` over $`B_k` with {lean}`ρ₀`, then $`(k + 1)` times the coefficient matrix $`W` of
$`t^{k+1}` in {lean}`ρ` is the commutator of a constant matrix with {lean}`ρ₀`. -/
private theorem exists_smul_map_coeff_eq (N : Subgroup G) (ρ₀ : G →* GL n K)
    (ρ : G →* GL n K⟦X⟧) (k : ℕ) (Y : Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])))
    (hY : ∀ g ∈ N, ∀ i j, jet K (k + 1) (d⁄dX ((ρ g : Matrix n n K⟦X⟧) i j)) =
      (Y * (ρ₀ g : Matrix n n K).map (algebraMap K _) -
          (ρ₀ g : Matrix n n K).map (algebraMap K _) * Y :
        Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) i j) :
    ∃ Yk : Matrix n n K, ∀ g ∈ N, ((k + 1 : ℕ) : K) • (ρ g : Matrix n n K⟦X⟧).map (coeff (k + 1)) =
      Yk * (ρ₀ g : Matrix n n K) - (ρ₀ g : Matrix n n K) * Yk := by
  -- Lift `Y` to a matrix `Y'` of power series; `Yk` is its coefficient matrix of `t^k`.
  choose Y' hY' using fun i j ↦ jet_surjective (R := K) (N := k + 1) (Y i j)
  refine ⟨(Matrix.of Y').map (coeff k), fun g hg ↦ ?_⟩
  ext i j
  have h := hY g hg i j
  have hR : (Y * (ρ₀ g : Matrix n n K).map (algebraMap K _) -
        (ρ₀ g : Matrix n n K).map (algebraMap K _) * Y :
      Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) i j =
      jet K (k + 1) ((Matrix.of Y' * (ρ₀ g : Matrix n n K).map C -
        (ρ₀ g : Matrix n n K).map C * Matrix.of Y') i j) := by
    simp [Matrix.mul_apply, map_sum, ← hY', jet_C]
  rw [hR, jet_eq_jet_iff] at h
  have := h k k.lt_succ_self
  simp only [coeff_derivative, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.map_apply, map_sub, map_sum, coeff_mul_C, coeff_C_mul] at this
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul]
  rw [← this]
  push_cast
  ring

/-- *The correction.* If {lean}`ρ` agrees with {lean}`ρ₀` on {lean}`N` modulo $`t^{k+1}`, and the
coefficient matrix $`W` of $`t^{k+1}` in {lean}`ρ` satisfies $`W + Z \rho_0 - \rho_0 Z = 0` on
{lean}`N`, then conjugating by $`1 + t^{k+1} Z` makes {lean}`ρ` agree with {lean}`ρ₀` on {lean}`N`
modulo $`t^{k+2}`. -/
private theorem exists_conj_map_jet_eq (N : Subgroup G) (ρ₀ : G →* GL n K)
    (ρ : G →* GL n K⟦X⟧) (k : ℕ)
    (hk : ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (ρ g) =
      GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) (Z : Matrix n n K)
    (hZ : ∀ g ∈ N, (ρ g : Matrix n n K⟦X⟧).map (coeff (k + 1)) + Z * (ρ₀ g : Matrix n n K) -
      (ρ₀ g : Matrix n n K) * Z = 0) :
    ∃ U : GL n K⟦X⟧, GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1 ∧
      ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1 + 1)).toRingHom (U * ρ g * U⁻¹) =
        GeneralLinearGroup.map (algebraMap K _) (ρ₀ g) := by
  have hU : ((1 : Matrix n n K⟦X⟧) + (X ^ (k + 1) : K⟦X⟧) • Z.map C).map constantCoeff = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨glOfMapConstantCoeff _ (hU ▸ isUnit_one), ?_, fun g hg ↦ ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [coe_glOfMapConstantCoeff, h, jet_X_pow_eq_zero_of_le le_rfl]
  -- Modulo `t^{k+2}`, with `a = t^{k+1}`: `U = 1 + a Z`, `ρ = ρ₀ + a W` and `a² = 0`.
  set a := jet K (k + 1 + 1) (X ^ (k + 1)) with ha
  have ha2 : a * a = 0 := by
    rw [ha, ← map_mul, ← pow_add]
    exact jet_X_pow_eq_zero_of_le (by omega)
  have hUa : (glOfMapConstantCoeff _ (hU ▸ isUnit_one) : Matrix n n K⟦X⟧).map (jet K (k + 1 + 1)) =
      1 + a • Z.map (algebraMap K _) := by
    ext i j
    by_cases h : i = j <;> simp [coe_glOfMapConstantCoeff, h, jet_C, a]
  have hρa : (ρ g : Matrix n n K⟦X⟧).map (jet K (k + 1 + 1)) =
      (ρ₀ g : Matrix n n K).map (algebraMap K _) +
        a • ((ρ g : Matrix n n K⟦X⟧).map (coeff (k + 1))).map (algebraMap K _) := by
    ext i j
    have hij : jet K (k + 1 + 1) ((ρ g : Matrix n n K⟦X⟧) i j) = jet K (k + 1 + 1)
        (C ((ρ₀ g : Matrix n n K) i j) +
          X ^ (k + 1) * C (coeff (k + 1) ((ρ g : Matrix n n K⟦X⟧) i j))) := by
      rw [jet_eq_jet_iff]
      intro d hd
      rcases (Nat.lt_succ_iff.1 hd).lt_or_eq with hd | rfl
      · have hk' := (GeneralLinearGroup.ext_iff _ _).1 (hk g hg) i j
        simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AdjoinRoot.algebraMap_eq, ← jet_C] at hk'
        rw [jet_eq_jet_iff.1 hk' d hd]
        simp [show d ≠ k + 1 by omega]
      · simp
    simp [hij, jet_C, a]
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  ext1
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hUa, hρa]
  have hZa := congrArg (fun M : Matrix n n K ↦
    a • (algebraMap K (AdjoinRoot (Polynomial.X ^ (k + 1 + 1) : K[X]))).mapMatrix M) (hZ g hg)
  simp only [map_sub, map_add, map_mul, map_zero, smul_zero, smul_sub, smul_add,
    RingHom.mapMatrix_apply] at hZa
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha2,
    zero_smul, add_zero]
  rw [← sub_eq_zero, ← hZa]
  abel

/-- *The inductive step of the constancy criterion.* If {lean}`ρ` agrees with the constant
representation {lean}`ρ₀` on {lean}`N` modulo $`t^{k+1}`, then conjugating by a matrix congruent to
the identity modulo $`t^{k+1}` makes it agree with {lean}`ρ₀` on {lean}`N` modulo $`t^{k+2}`. -/
private theorem exists_step [Algebra ℚ K] (N : Subgroup G) [N.Normal] (ρ₀ : G →* GL n K)
    (hN : ∀ (k : ℕ) (γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))),
      (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ →
      (∀ g ∈ N, γ g = GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) →
      (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation γ)) 1).invariants = ⊥)
    (ρ : G →* GL n K⟦X⟧) (h₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρ = ρ₀)
    (hdet : ∀ g, (ρ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det) (k : ℕ)
    (hk : ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (ρ g) =
      GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) :
    ∃ U : GL n K⟦X⟧, GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1 ∧
      ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1 + 1)).toRingHom (U * ρ g * U⁻¹) =
        GeneralLinearGroup.map (algebraMap K _) (ρ₀ g) := by
  obtain ⟨Y, hY⟩ := exists_jet_derivative_eq N ρ₀ hN ρ h₀ hdet k hk
  obtain ⟨Yk, hYk⟩ := exists_smul_map_coeff_eq N ρ₀ ρ k Y hY
  -- Divide by `k + 1`: `Z = -(k + 1)⁻¹ Yk` satisfies `W + Z ρ₀ - ρ₀ Z = 0` on `N`.
  set c : K := algebraMap ℚ K (k + 1 : ℚ)⁻¹ with hc_def
  have hc : c * ((k + 1 : ℕ) : K) = 1 := by
    rw [hc_def, ← map_natCast (algebraMap ℚ K), ← map_mul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), map_one]
  refine exists_conj_map_jet_eq N ρ₀ ρ k hk (-(c • Yk)) fun g hg ↦ ?_
  have := congrArg (c • ·) (hYk g hg)
  simp only [smul_smul, hc, one_smul, smul_sub] at this
  rw [this, neg_mul, mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  abel

/-- *The constancy criterion* (Landesman–Litt, Proposition 3.2.1). Let {lean}`K` be a commutative
$`\mathbb{Q}`-algebra, {lean}`N` a normal subgroup of {lean}`G`, and $`\rho`, a group homomorphism
from $`G` to $`GL_r(K[[t]])`, a representation with constant determinant reducing to {lean}`ρ₀`
modulo $`t`. Suppose that for every $`k` and every deformation $`\gamma`, a group homomorphism from
$`G` to $`GL_r(K[t]/(t^{k+1}))`, of {lean}`ρ₀` whose restriction to {lean}`N` is constant,
$`H^1(N, ad^0 \gamma)` has no nonzero $`G / N`-invariants. Then some $`P \in GL_r(K[[t]])` congruent
to the identity modulo $`t` conjugates the restriction of {lean}`ρ` to {lean}`N` to the constant
representation {lean}`ρ₀`. -/
theorem exists_conj_eq_map_C_of_forall_invariants_eq_bot [Algebra ℚ K] (N : Subgroup G)
    [N.Normal] (ρ₀ : G →* GL n K) (ρ : G →* GL n K⟦X⟧)
    (h₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρ = ρ₀)
    (hdet : ∀ g, (ρ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det)
    (hN : ∀ (k : ℕ) (γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))),
      (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ →
      (∀ g ∈ N, γ g = GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) →
      (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation γ)) 1).invariants = ⊥) :
    ∃ P : GL n K⟦X⟧, GeneralLinearGroup.map (constantCoeff (R := K)) P = 1 ∧
      ∀ g ∈ N, P * ρ g * P⁻¹ = GeneralLinearGroup.map C (ρ₀ g) := by
  -- `Good k Q`: `Q ≡ 1` modulo `t`, and `Q ρ Q⁻¹ ≡ ρ₀` on `N` modulo `t^{k+1}`.
  let Good (k : ℕ) (Q : GL n K⟦X⟧) : Prop :=
    GeneralLinearGroup.map (constantCoeff (R := K)) Q = 1 ∧
      ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (Q * ρ g * Q⁻¹) =
        GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)
  -- One step of the recursion: a correction `U ≡ 1` modulo `t^{k+1}` with `Good (k + 1) (U Q)`.
  have step (k : ℕ) (Q : GL n K⟦X⟧) : ∃ U : GL n K⟦X⟧, Good k Q →
      GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1 ∧ Good (k + 1) (U * Q) := by
    by_cases hQ : Good k Q
    · let ρQ : G →* GL n K⟦X⟧ := (MulAut.conj Q).toMonoidHom.comp ρ
      have hρQ₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρQ = ρ₀ := by
        rw [← h₀]
        ext1 g
        simp [ρQ, hQ.1]
      have hρQdet (g : G) : (ρQ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det := by
        simp only [ρQ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Units.val_mul, det_units_conj, hdet]
      obtain ⟨U, hU1, hU⟩ := exists_step N ρ₀ hN ρQ hρQ₀ hρQdet k hQ.2
      refine ⟨U, fun _ ↦ ⟨hU1, ?_, fun g hg ↦ ?_⟩⟩
      · rw [map_mul, map_constantCoeff_eq_one_of_map_jet_eq_one hU1, hQ.1, one_mul]
      · simpa [ρQ, mul_assoc] using hU g hg
    · exact ⟨1, fun h ↦ absurd h hQ⟩
  choose U hU using step
  -- The partial products `P k = U_{k-1} ⋯ U_0` satisfy `Good k (P k)`.
  let P : ℕ → GL n K⟦X⟧ := fun k ↦ Nat.rec (motive := fun _ ↦ GL n K⟦X⟧) 1 (fun k Q ↦ U k Q * Q) k
  have hP0 : P 0 = 1 := rfl
  have hPsucc (k : ℕ) : P (k + 1) = U k (P k) * P k := rfl
  have hP (k : ℕ) : Good k (P k) := by
    induction k with
    | zero =>
      refine ⟨by rw [hP0, map_one], fun g _ ↦ ?_⟩
      rw [hP0, inv_one, mul_one, one_mul, ← h₀]
      ext i j
      simpa [jet_C] using (RingHom.congr_fun jet_one_comp_C_constantCoeff
        ((ρ g : Matrix n n K⟦X⟧) i j)).symm
    | succ k ih => exact hPsucc k ▸ (hU k (P k) ih).2
  obtain ⟨L, hL⟩ := exists_forall_map_jet_eq P fun k ↦ by
    rw [hPsucc, map_mul, (hU k (P k) (hP k)).1, one_mul]
  refine ⟨L, map_constantCoeff_eq_one_of_map_jet_eq_one (k := 0) ?_, fun g hg ↦ ?_⟩
  · rw [hL, hP0, map_one]
  -- Both sides have the same `(k + 1)`-jet for every `k`.
  refine GeneralLinearGroup.ext fun i j ↦ PowerSeries.ext fun k ↦ jet_eq_jet_iff.1 ?_ k
    k.lt_succ_self
  have h := (GeneralLinearGroup.ext_iff _ _).1 ((hP k).2 g hg) i j
  rw [map_mul, map_mul, map_inv, ← hL] at h
  simpa [← map_mul, ← map_inv, jet_C] using h

end TauCeti
