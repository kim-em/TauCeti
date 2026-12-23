/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.HermitianForm
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace identity for the normalized Kähler powers

Let $`J` be an orthogonal almost complex structure on a real inner product space $`V` of dimension
$`2n`, with Kähler form $`\omega(u, w) = \langle J u, w \rangle`, and let $`u_1, \ldots, u_n` be a
basis that is orthonormal for the Hermitian metric of $`J`. For every real two-form $`\alpha`,

$`\alpha \land \omega^{n - 1} / (n - 1)! = \left(\sum_i \alpha(u_i, J u_i)\right) \cdot \omega^n / n!`

({forward}`TauCeti.AlmostComplexStructure.wedge_kahlerPowerForm`), that is,
$`n \alpha \land \omega^{n - 1} = (tr_{\omega} \alpha) \omega^n` with
$`tr_{\omega} \alpha = \sum_i \alpha(u_i, J u_i)`. When $`\alpha` is invariant under $`J`, the sum
is the trace $`\sum_i \operatorname{Re} H_{\alpha}(u_i, u_i)` of its Hermitian form, the sum of the
eigenvalues of $`\alpha` relative to the metric; for $`\alpha = \omega` it is $`n`.

Both sides are forms of top degree, so the left side is its value on the basis
$`(u_1, J u_1, \ldots, u_n, J u_n)` times $`\omega^n / n!`
({name}`TauCeti.AlmostComplexStructure.eq_smul_kahlerPowerForm`). That value is
$`\sum_i \alpha(u_i, J u_i)` by the value of a two-form wedged with a power of $`\omega` on a
symplectic basis ({name}`ContinuousAlternatingMap.pairedWedge_wedgePow_apply_finProdFinEquiv`).

On a complex inner product space $`E` of dimension $`n`, with $`J` multiplication by $`i` and the
real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, a two-form
$`\alpha` of type (1,1) has the eigenvalues $`\lambda[\alpha]` of its Hermitian form $`H_{\alpha}`
relative to the inner product, and their sum is $`\sum_i \alpha(u_i, i u_i)` for any orthonormal
basis $`u` ({name}`ContinuousAlternatingMap.sum_relEigenvalues_hermitianSesqForm`). So the trace
identity reads $`n \alpha \land \omega^{n - 1} = \left(\sum_j \lambda_j[\alpha]\right) \omega^n`
({forward}`TauCeti.AlmostComplexStructure.nsmul_wedge_wedgePow_ofComplexModule`).

## Main results

* {forward}`TauCeti.AlmostComplexStructure.wedge_kahlerPowerForm_apply_complexRealFrame`: the value
  of $`\alpha \land \omega^m / m!` on the frame of $`m + 1` Hermitian-orthonormal vectors is
  $`\sum_i \alpha(u_i, J u_i)`.
* {forward}`TauCeti.AlmostComplexStructure.wedge_kahlerPowerForm`: the trace identity in top degree.
* {forward}`TauCeti.AlmostComplexStructure.wedge_kahlerPowerForm_ofComplexModule`: on a complex
  inner product space,
  $`\alpha \land \omega^{n - 1} / (n - 1)! = \left(\sum_j \lambda_j[\alpha]\right) \cdot \omega^n / n!`
  for $`\alpha` of type (1,1).
* {forward}`TauCeti.AlmostComplexStructure.nsmul_wedge_wedgePow_ofComplexModule`: the same identity
  without the factorials,
  $`n \alpha \land \omega^{n - 1} = \left(\sum_j \lambda_j[\alpha]\right) \omega^n`.

## References

* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), Section 2.
-/

public section

noncomputable section

open Module ContinuousAlternatingMap
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

variable {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- The value of $`\alpha \land \omega^m / m!` on the frame $`(u_0, J u_0, \ldots, u_m, J u_m)` of a
family that is orthonormal for the Hermitian metric of {lean}`J` is $`\sum_i \alpha(u_i, J u_i)`. -/
theorem wedge_kahlerPowerForm_apply_complexRealFrame {m : ℕ} {u : Fin (m + 1) → V}
    (hu : Orthonormal ℝ u) (hJu : ∀ i j, ⟪J (u i), u j⟫ = 0) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedge (J.kahlerPowerForm m) α (J.complexRealFrame u) = ∑ i, α ![u i, J (u i)] := by
  -- The frame vectors `b (i, 0)` and `b (i, 1)` reduce to `u i` and `J (u i)`.
  have h := pairedWedge_wedgePow_apply_finProdFinEquiv (alternatingFormEquiv V 2 J.kahlerForm) α
    (fun p : Fin (m + 1) × Fin 2 ↦ ![u p.1, J (u p.1)] p.2)
    (alternatingFormEquiv_kahlerForm_vecCons_eq_zero hJ hJu)
    (alternatingFormEquiv_kahlerForm_vecCons_apply hJ hu)
    (alternatingFormEquiv_kahlerForm_vecCons_apply_apply_eq_zero hJ hJu)
  rw [wedge_def, kahlerPowerForm_def, pairedWedge_smul_left, smul_apply,
    smul_eq_mul, complexRealFrame_def, h]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- *The trace identity* $`n \alpha \land \omega^{n - 1} = (tr_{\omega} \alpha) \omega^n`,
normalized: on a space of dimension $`2 (m + 1)` with a basis {lean}`u` that is orthonormal for the
Hermitian metric of {lean}`J`,
$`\alpha \land \omega^m / m! = \left(\sum_i \alpha(u_i, J u_i)\right) \cdot \omega^{m + 1} / (m + 1)!`.
-/
theorem wedge_kahlerPowerForm {m : ℕ} (hm : finrank ℝ V = 2 * (m + 1))
    {u : Fin (m + 1) → V} (hu : Orthonormal ℝ u) (hJu : ∀ i j, ⟪J (u i), u j⟫ = 0)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedge (J.kahlerPowerForm m) α = (∑ i, α ![u i, J (u i)]) • J.kahlerPowerForm (m + 1) := by
  rw [eq_smul_kahlerPowerForm hJ hm hu hJu (wedge (J.kahlerPowerForm m) α),
    wedge_kahlerPowerForm_apply_complexRealFrame hJ hu hJu]

omit hJ

section Complex

/-! ### The trace identity through the eigenvalues of a (1,1)-form -/

attribute [local instance] InnerProductSpace.complexToReal

open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {α : E [⋀^Fin 2]→L[ℝ] ℝ} (hα : ∀ u v : E, α ![I • u, I • v] = α ![u, v])
include hα

/-- *The trace identity through eigenvalues*, normalized: on a complex inner product space of
dimension $`m + 1`, with $`\omega` the Kähler form of multiplication by $`i`, a real two-form
{lean}`α` of type (1,1) satisfies
$`\alpha \land \omega^m / m! = \left(\sum_j \lambda_j[\alpha]\right) \cdot \omega^{m + 1} / (m + 1)!`,
where $`\lambda[\alpha]` are the eigenvalues of the Hermitian form $`H_{\alpha}` relative to the
inner product. -/
theorem wedge_kahlerPowerForm_ofComplexModule {m : ℕ} (hm : finrank ℂ E = m + 1) :
    wedge ((ofComplexModule E).kahlerPowerForm m) α =
      (∑ j, (isSymm_hermitianSesqForm hα).relEigenvalues hm j) •
        (ofComplexModule E).kahlerPowerForm (m + 1) := by
  let b : OrthonormalBasis (Fin (m + 1)) ℂ E := (stdOrthonormalBasis ℂ E).reindex (finCongr hm)
  have hbR : Orthonormal ℝ (b : Fin (m + 1) → E) := b.orthonormal.real
  have hm' : finrank ℝ E = 2 * (m + 1) := by rw [finrank_real_of_complex, hm]
  rw [ContinuousAlternatingMap.sum_relEigenvalues_hermitianSesqForm hα hm b,
    wedge_kahlerPowerForm real_inner_ofComplexModule_ofComplexModule hm' hbR
      b.orthonormal.real_inner_ofComplexModule_eq_zero α]
  simp only [ofComplexModule_apply]

/-- *The trace identity through eigenvalues*
$`n \alpha \land \omega^{n - 1} = \left(\sum_j \lambda_j[\alpha]\right) \omega^n` on a complex inner
product space of dimension $`n = m + 1`, for $`\omega` the Kähler form of multiplication by $`i` and
a real two-form {lean}`α` of type (1,1), with $`\lambda[\alpha]` the eigenvalues of $`H_{\alpha}`
relative to the inner product. -/
theorem nsmul_wedge_wedgePow_ofComplexModule {m : ℕ} (hm : finrank ℂ E = m + 1) :
    (m + 1) • wedge ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow m) α =
      (∑ j, (isSymm_hermitianSesqForm hα).relEigenvalues hm j) •
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow (m + 1) := by
  have h := wedge_kahlerPowerForm_ofComplexModule hα hm
  rw [kahlerPowerForm_def, kahlerPowerForm_def, wedge_smul_left, smul_smul] at h
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have h' := congrArg (fun φ ↦ ((m + 1).factorial : ℝ) • φ) h
  simp only [smul_smul, Nat.factorial_succ, Nat.cast_mul] at h'
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  convert h' using 2
  · field_simp
  · field_simp

end Complex

end TauCeti.AlmostComplexStructure
