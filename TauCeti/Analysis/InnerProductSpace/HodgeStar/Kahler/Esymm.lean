/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power
public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.HermitianForm
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Powers of a (1,1)-form wedged with powers of the Kähler form

Let $`E` be a complex inner product space of dimension $`n`, with $`\omega` the Kähler form of
multiplication by $`i` and the real inner product
$`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, and let $`\alpha` be a real two-form
of type (1,1), with eigenvalues $`\lambda[\alpha]` of its Hermitian form $`H_{\alpha}` relative to
the inner product. Then for $`k + l = n`

$`\alpha^k \land \omega^l = \frac{k!\, l!}{n!} \sigma_k(\lambda[\alpha]) \, \omega^n`

({forward}`TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_ofComplexModule`), where
$`\sigma_k` is the $`k`-th elementary symmetric polynomial. This is the form identity
$`\alpha^k \land \omega^{n - k} = \frac{k!\, (n - k)!}{n!} \sigma_k(\lambda[\alpha]) \, \omega^n` of
complex Hessian equations. For $`k = n` it is
$`\alpha^n = \left(\prod_j \lambda_j[\alpha]\right) \omega^n`
({name (scope := "TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.TopPower")}`TauCeti.AlmostComplexStructure.wedgePow_ofComplexModule`),
and for $`k = 1` it is the trace identity
$`n \, \alpha \land \omega^{n - 1} = \left(\sum_j \lambda_j[\alpha]\right) \omega^n`
({name (scope := "TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Trace")}`TauCeti.AlmostComplexStructure.nsmul_wedge_wedgePow_ofComplexModule`).
For $`n = 2` and $`\lambda[\alpha] = (\lambda_1, \lambda_2)` it reads
$`\alpha \land \omega = \frac{\lambda_1 + \lambda_2}{2} \, \omega^2`.

Both sides are forms of top degree, so they are compared on the real frame
$`(u_1, i u_1, \ldots, u_n, i u_n)` of an orthonormal eigenbasis $`u` of $`H_{\alpha}`
({name}`LinearMap.IsSymm.relEigenvectorBasis`), on which $`\omega^n` takes the value $`n!`. On that
frame both $`\alpha` and $`\omega` are diagonal: $`\alpha(u_j, u_k) = \omega(u_j, u_k) = 0`,
$`\alpha(u_j, i u_k) = \lambda_j \delta_{jk}` and $`\omega(u_j, i u_k) = \delta_{jk}`. So
$`\alpha^k \land \omega^l` takes the value $`k!\, l!\, \sigma_k(\lambda[\alpha])` there
({name}`ContinuousAlternatingMap.pairedWedge_wedgePow_wedgePow_apply_finProdFinEquiv`).

The two sides have degrees $`2k + 2l` and $`2n`, so the identity is stated on every tuple of
vectors, with the tuple reindexed along $`2n = 2k + 2l`.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_apply_complexRealFrame`: the
  value $`k!\, l!\, \sigma_k(\lambda[\alpha])` of $`\alpha^k \land \omega^l` on the real frame of
  the eigenbasis.
* {forward}`TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_ofComplexModule`: the form
  identity $`\alpha^k \land \omega^l = \frac{k!\, l!}{n!} \sigma_k(\lambda[\alpha]) \, \omega^n`.

## References

* S. Dinew and S. Kołodziej, _A priori estimates for complex Hessian equations_, Anal. PDE 7
  (2014), read as arXiv:1112.3063v1 (the form identity, lines 33–35).
-/

public section

noncomputable section

open Module ContinuousAlternatingMap Complex

namespace TauCeti.AlmostComplexStructure

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {α : E [⋀^Fin 2]→L[ℝ] ℝ} (hα : ∀ u v : E, α ![I • u, I • v] = α ![u, v])
include hα

/-- On the real frame $`(u_1, i u_1, \ldots, u_n, i u_n)` of the eigenbasis $`u` of $`H_{\alpha}`,
the form $`\alpha^k \land \omega^l`, for $`k + l = n`, takes the value
$`k!\, l!\, \sigma_k(\lambda[\alpha])`. -/
theorem wedge_wedgePow_wedgePow_apply_complexRealFrame {n k l : ℕ} (hn : finrank ℂ E = n)
    (hkl : k + l = n) :
    wedge (α.wedgePow k) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
        ((ofComplexModule E).complexRealFrame
          ((isSymm_hermitianSesqForm hα).relEigenvectorBasis hn) ∘ Fin.cast (by omega)) =
      k.factorial * l.factorial * MvPolynomial.eval
        ((isSymm_hermitianSesqForm hα).relEigenvalues hn) (MvPolynomial.esymm (Fin n) ℝ k) := by
  set u := (isSymm_hermitianSesqForm hα).relEigenvectorBasis hn
  rw [wedge_def, complexRealFrame_def]
  simp only [Function.comp_def, Fin.cast_cast]
  -- The goal is now the lemma's tuple, up to beta-reducing the pair family `b` below and
  -- unfolding the coercion of `ofComplexModule E`.
  exact pairedWedge_wedgePow_wedgePow_apply_finProdFinEquiv α _ hkl
    (fun p : Fin n × Fin 2 ↦ ![u p.1, ofComplexModule E (u p.1)] p.2)
    ((isSymm_hermitianSesqForm hα).relEigenvalues hn) (apply_relEigenvectorBasis_eq_zero hα hn)
    (apply_relEigenvectorBasis_ofComplexModule hα hn)
    (alternatingFormEquiv_kahlerForm_vecCons_eq_zero real_inner_ofComplexModule_ofComplexModule
      u.orthonormal.real_inner_ofComplexModule_eq_zero)
    (alternatingFormEquiv_kahlerForm_vecCons_apply real_inner_ofComplexModule_ofComplexModule
      u.orthonormal.real)

/-- *The form identity*
$`\alpha^k \land \omega^l = \frac{k!\, l!}{n!} \sigma_k(\lambda[\alpha]) \, \omega^n`: on a complex
inner product space of dimension $`n = k + l`, with $`\omega` the Kähler form of multiplication by
$`i`, a real two-form {lean}`α` of type (1,1) satisfies it on every tuple of $`2n` vectors, where
$`\lambda[\alpha]` are the eigenvalues of the Hermitian form $`H_{\alpha}` relative to the inner
product and $`\sigma_k` is the {lean}`k`-th elementary symmetric polynomial. -/
theorem wedge_wedgePow_wedgePow_ofComplexModule {n k l : ℕ} (hn : finrank ℂ E = n)
    (hkl : k + l = n) (v : Fin (2 * n) → E) :
    wedge (α.wedgePow k) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
        (v ∘ Fin.cast (by omega)) =
      (k.factorial * l.factorial / n.factorial * MvPolynomial.eval
        ((isSymm_hermitianSesqForm hα).relEigenvalues hn) (MvPolynomial.esymm (Fin n) ℝ k)) *
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v := by
  set u := (isSymm_hermitianSesqForm hα).relEigenvectorBasis hn
  have huR : Orthonormal ℝ (u : Fin n → E) := u.orthonormal.real
  have hJu := u.orthonormal.real_inner_ofComplexModule_eq_zero
  have hJ := real_inner_ofComplexModule_ofComplexModule (E := E)
  -- The real frame of the eigenbasis is a basis of `E`, indexed by `Fin (2 n)`.
  let B : Basis (Fin (2 * n)) ℝ E := basisOfLinearIndependentOfCardEqFinrank' _
    ((orthonormal_complexRealFrame_iff hJ).2 ⟨huR, hJu⟩).linearIndependent
    (by simp [finrank_real_of_complex, hn])
  have hB : (B : Fin (2 * n) → E) = (ofComplexModule E).complexRealFrame u :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  apply apply_comp_fin_cast_eq_mul_of_apply_basis (by omega) _ _ B
  rw [hB, wedgePow_kahlerForm_apply_complexRealFrame hJ huR hJu,
    wedge_wedgePow_wedgePow_apply_complexRealFrame hα hn hkl]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end TauCeti.AlmostComplexStructure
