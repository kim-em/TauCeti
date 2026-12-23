/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Esymm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.TopPower
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed wedge products of (1,1)-forms with powers of the Kähler form

Let $`E` be a complex inner product space of dimension $`n`, with $`\omega` the Kähler form of
multiplication by $`i` and the real inner product
$`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. For real two-forms $`\alpha` of type
(1,1), let $`\lambda[\alpha]` be the eigenvalues of the Hermitian form $`H_{\alpha}` relative to the
inner product. The function $`\alpha \mapsto \sigma_k(\lambda[\alpha])` is the diagonal of a unique
symmetric multilinear form $`M_k` on (1,1)-forms, its polarization

$`M_k(\alpha_1, \ldots, \alpha_k) = \frac{1}{k!} \sum_{S \subseteq \{1, \ldots, k\}} (-1)^{\#S} \sigma_k(\lambda[\sum_{i \notin S} \alpha_i])`

({forward}`TauCeti.AlmostComplexStructure.mixedEsymm`), and for $`k + l = n` the mixed form identity

$`\alpha_1 \land \cdots \land \alpha_k \land \omega^l = (k! l! / n!) M_k(\alpha_1, \ldots, \alpha_k) \omega^n`

holds ({forward}`TauCeti.AlmostComplexStructure.wedge_wedgeProd_wedgePow_ofComplexModule`). It
reduces to the form identity
$`\alpha^k \land \omega^l = (k! l! / n!) \sigma_k(\lambda[\alpha]) \omega^n` of
{name}`TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_ofComplexModule` by polarization of
the wedge product of two-forms ({name}`ContinuousAlternatingMap.factorial_smul_wedgeProd`):
two-forms commute, so $`k! \alpha_1 \land \cdots \land \alpha_k` is the alternating sum of the
powers $`(\sum_{i \notin S} \alpha_i)^k`.

Since the left side of the mixed identity is multilinear and symmetric in the $`\alpha_i` and
$`\omega^n` does not vanish, $`M_k` is multilinear
({forward}`TauCeti.AlmostComplexStructure.mixedEsymmMultilinear`) and symmetric
({forward}`TauCeti.AlmostComplexStructure.mixedEsymm_comp_perm`), with diagonal
$`M_k(\alpha, \ldots, \alpha) = \sigma_k(\lambda[\alpha])`
({forward}`TauCeti.AlmostComplexStructure.mixedEsymm_const`). For $`k > n` it vanishes. Expanding
$`\sigma_k(\lambda[\beta + t \alpha]) = M_k(\beta + t \alpha, \ldots, \beta + t \alpha)` by
multilinearity gives the derivative
$`\frac{d}{dt} \sigma_k(\lambda[\beta + t \alpha]) \big|_{t = 0} = k M_k(\alpha, \beta, \ldots, \beta)`
({forward}`TauCeti.AlmostComplexStructure.hasDerivAt_esymm_relEigenvalues_add_smul_cons`), the form
of $`M_k` that Gårding's mixed inequality uses.

## Main definitions

The real (1,1)-forms are the subspace {name}`TauCeti.AlmostComplexStructure.realOneOneForms` of
$`E`.

* {forward}`TauCeti.AlmostComplexStructure.mixedEsymm`: the polarization $`M_k` of
  $`\sigma_k \circ \lambda`.
* {forward}`TauCeti.AlmostComplexStructure.mixedEsymmMultilinear`: $`M_k` as a multilinear form.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.wedge_wedgeProd_wedgePow_ofComplexModule`: the mixed form
  identity.
* {forward}`TauCeti.AlmostComplexStructure.mixedEsymm_const`:
  $`M_k(\alpha, \ldots, \alpha) = \sigma_k(\lambda[\alpha])`.
* {forward}`TauCeti.AlmostComplexStructure.mixedEsymm_comp_perm`: $`M_k` is symmetric.
* {forward}`TauCeti.AlmostComplexStructure.hasDerivAt_esymm_relEigenvalues_add_smul_cons`: $`M_k` as
  a directional derivative of $`\sigma_k \circ \lambda`.

## References

* S. Dinew and S. Kołodziej, _A priori estimates for complex Hessian equations_, Anal. PDE 7
  (2014), read as arXiv:1112.3063v1 (the form identity and its mixed version, lines 33–35).
-/

public section

noncomputable section

open Module ContinuousAlternatingMap Complex Finset

open scoped Finset

namespace TauCeti.AlmostComplexStructure

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The polarization $`M_k(\alpha_1, \ldots, \alpha_k)` of
$`\alpha \mapsto \sigma_k(\lambda[\alpha])` on real (1,1)-forms, where $`\lambda[\alpha]` are the
eigenvalues of the Hermitian form $`H_{\alpha}` relative to the inner product and $`\sigma_k` is the
{lean}`k`-th elementary symmetric polynomial:
$`M_k(\alpha_1, \ldots, \alpha_k) = \frac{1}{k!} \sum_{S \subseteq \{1, \ldots, k\}} (-1)^{\#S} \sigma_k(\lambda[\sum_{i \notin S} \alpha_i])`.
-/
def mixedEsymm {n k : ℕ} (hn : finrank ℂ E = n) (α : Fin k → realOneOneForms E) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S *
    MvPolynomial.eval
      ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (∑ i ∈ Sᶜ, α i))).relEigenvalues hn)
      (MvPolynomial.esymm (Fin n) ℝ k)

/-- Unfolding lemma for {name}`mixedEsymm`: the polarization formula
$`M_k(\alpha_1, \ldots, \alpha_k) = \frac{1}{k!} \sum_{S \subseteq \{1, \ldots, k\}} (-1)^{\#S} \sigma_k(\lambda[\sum_{i \notin S} \alpha_i])`.
-/
theorem mixedEsymm_def {n k : ℕ} (hn : finrank ℂ E = n) (α : Fin k → realOneOneForms E) :
    mixedEsymm hn α = (k.factorial : ℝ)⁻¹ * ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S *
      MvPolynomial.eval
        ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (∑ i ∈ Sᶜ, α i))).relEigenvalues
          hn)
        (MvPolynomial.esymm (Fin n) ℝ k) :=
  (rfl)

/-- $`M_k` vanishes for $`k > n`, since then $`\sigma_k` vanishes on $`\mathbb{R}^n`. -/
theorem mixedEsymm_eq_zero_of_lt {n k : ℕ} (hn : finrank ℂ E = n) (hnk : n < k)
    (α : Fin k → realOneOneForms E) : mixedEsymm hn α = 0 := by
  simp [mixedEsymm_def, MvPolynomial.esymm_eq_zero_of_card_lt (σ := Fin n) (by simpa using hnk)]

/-- *The mixed form identity*
$`\alpha_1 \land \cdots \land \alpha_k \land \omega^l = (k! l! / n!) M_k(\alpha_1, \ldots, \alpha_k) \omega^n`:
on a complex inner product space of dimension $`n = k + l`, with $`\omega` the Kähler form of
multiplication by $`i`, real two-forms $`\alpha_1, \ldots, \alpha_k` of type (1,1) satisfy it on
every tuple of {lean}`2 * n` vectors, where $`M_k` is the polarization of
$`\alpha \mapsto \sigma_k(\lambda[\alpha])`. -/
theorem wedge_wedgeProd_wedgePow_ofComplexModule {n k l : ℕ} (hn : finrank ℂ E = n)
    (hkl : k + l = n) (α : Fin k → realOneOneForms E) (v : Fin (2 * n) → E) :
    wedge (wedgeProd fun i ↦ (α i : E [⋀^Fin 2]→L[ℝ] ℝ))
        ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
        (v ∘ Fin.cast (by omega)) =
      (k.factorial * l.factorial / n.factorial * mixedEsymm hn α) *
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hw : (wedgeProd fun i ↦ (α i : E [⋀^Fin 2]→L[ℝ] ℝ)) = (k.factorial : ℝ)⁻¹ •
      ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S •
        wedgePow ((∑ i ∈ Sᶜ, α i : realOneOneForms E) : E [⋀^Fin 2]→L[ℝ] ℝ) k := by
    simp only [Submodule.coe_sum]
    rw [← factorial_smul_wedgeProd even_two, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [hw, wedge_smul_left, wedge_sum_left, smul_apply,
    sum_apply]
  simp only [wedge_smul_left, smul_apply,
    wedge_wedgePow_wedgePow_ofComplexModule
      (realOneOneForms_apply_I_smul (∑ i ∈ _ᶜ, α i)) hn hkl v, mixedEsymm_def,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- For $`k \le n`, a scalar {lean}`a` is $`M_k(\alpha_1, \ldots, \alpha_k)` once
$`\alpha_1 \land \cdots \land \alpha_k \land \omega^{n - k}` is $`(k! (n - k)! / n!) a \omega^n`;
with the mixed form identity, this transfers identities between wedge products to $`M_k`. -/
private theorem mixedEsymm_eq_of_forall_wedge {n k : ℕ} (hn : finrank ℂ E = n) (hkn : k ≤ n)
    {α : Fin k → realOneOneForms E} {a : ℝ}
    (h : ∀ v : Fin (2 * n) → E,
      wedge (wedgeProd fun i ↦ (α i : E [⋀^Fin 2]→L[ℝ] ℝ))
          ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow (n - k))
          (v ∘ Fin.cast (by omega)) =
        (k.factorial * (n - k).factorial / n.factorial * a) *
          (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) :
    mixedEsymm hn α = a := by
  have hc : (k.factorial * (n - k).factorial / n.factorial : ℝ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hc (eq_of_forall_mul_wedgePow_kahlerForm hn fun v ↦ ?_)
  rw [← h v, wedge_wedgeProd_wedgePow_ofComplexModule hn (by omega)]

omit [FiniteDimensional ℂ E] in
/-- Coercing an updated family of (1,1)-forms updates the family of coerced forms. -/
private theorem coe_update {k : ℕ} (α : Fin k → realOneOneForms E) (i : Fin k)
    (z : realOneOneForms E) :
    (fun j ↦ (Function.update α i z j : E [⋀^Fin 2]→L[ℝ] ℝ)) =
      Function.update (fun j ↦ (α j : E [⋀^Fin 2]→L[ℝ] ℝ)) i z :=
  Function.comp_update Subtype.val α i z

/-- $`M_k(\alpha_1, \ldots, \alpha_k)`, scaled by $`k! l! / n!` for $`k + l = n`, is the value of
$`\alpha_1 \land \cdots \land \alpha_k \land \omega^l` measured against $`\omega^n`; so $`M_k` is
determined by the wedge product of the $`\alpha_i`. -/
theorem mixedEsymm_eq_of_wedgeProd_eq {n k : ℕ} (hn : finrank ℂ E = n)
    {α β : Fin k → realOneOneForms E}
    (h : (wedgeProd fun i ↦ (α i : E [⋀^Fin 2]→L[ℝ] ℝ)) =
      wedgeProd fun i ↦ (β i : E [⋀^Fin 2]→L[ℝ] ℝ)) :
    mixedEsymm hn α = mixedEsymm hn β := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [mixedEsymm_eq_zero_of_lt hn hnk, mixedEsymm_eq_zero_of_lt hn hnk]
  exact mixedEsymm_eq_of_forall_wedge hn hkn fun v ↦ by
    rw [h, wedge_wedgeProd_wedgePow_ofComplexModule hn (by omega)]

/-- *The diagonal of $`M_k`*: $`M_k(\alpha, \ldots, \alpha) = \sigma_k(\lambda[\alpha])`. -/
@[simp]
theorem mixedEsymm_const {n k : ℕ} (hn : finrank ℂ E = n) (α : realOneOneForms E) :
    mixedEsymm hn (fun _ : Fin k ↦ α) =
      MvPolynomial.eval
        ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn)
        (MvPolynomial.esymm (Fin n) ℝ k) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [mixedEsymm_eq_zero_of_lt hn hnk,
      MvPolynomial.esymm_eq_zero_of_card_lt (σ := Fin n) (by simpa using hnk), _root_.map_zero]
  exact mixedEsymm_eq_of_forall_wedge hn hkn fun v ↦ by
    rw [wedgeProd_const,
      wedge_wedgePow_wedgePow_ofComplexModule (realOneOneForms_apply_I_smul α) hn (by omega)]

/-- *Symmetry of $`M_k`*: permuting its arguments does not change its value. -/
theorem mixedEsymm_comp_perm {n k : ℕ} (hn : finrank ℂ E = n) (α : Fin k → realOneOneForms E)
    (σ : Equiv.Perm (Fin k)) : mixedEsymm hn (α ∘ σ) = mixedEsymm hn α :=
  mixedEsymm_eq_of_wedgeProd_eq hn
    (wedgeProd_comp_perm even_two (fun i ↦ (α i : E [⋀^Fin 2]→L[ℝ] ℝ)) σ)

/-- $`M_k` is additive in each argument. -/
theorem mixedEsymm_update_add {n k : ℕ} (hn : finrank ℂ E = n) (α : Fin k → realOneOneForms E)
    (i : Fin k) (x y : realOneOneForms E) :
    mixedEsymm hn (Function.update α i (x + y)) =
      mixedEsymm hn (Function.update α i x) + mixedEsymm hn (Function.update α i y) := by
  rcases lt_or_ge n k with hnk | hkn
  · simp only [mixedEsymm_eq_zero_of_lt hn hnk, add_zero]
  have hkl : k + (n - k) = n := by omega
  exact mixedEsymm_eq_of_forall_wedge hn hkn fun v ↦ by
    rw [coe_update, Submodule.coe_add, wedgeProd_update_add, wedge_add_left,
      add_apply, ← coe_update, ← coe_update,
      wedge_wedgeProd_wedgePow_ofComplexModule hn hkl,
      wedge_wedgeProd_wedgePow_ofComplexModule hn hkl, mul_add, add_mul]

/-- $`M_k` is homogeneous in each argument. -/
theorem mixedEsymm_update_smul {n k : ℕ} (hn : finrank ℂ E = n) (α : Fin k → realOneOneForms E)
    (i : Fin k) (c : ℝ) (x : realOneOneForms E) :
    mixedEsymm hn (Function.update α i (c • x)) = c * mixedEsymm hn (Function.update α i x) := by
  rcases lt_or_ge n k with hnk | hkn
  · simp only [mixedEsymm_eq_zero_of_lt hn hnk, mul_zero]
  exact mixedEsymm_eq_of_forall_wedge hn hkn fun v ↦ by
    rw [coe_update, Submodule.coe_smul, wedgeProd_update_smul, wedge_smul_left,
      smul_apply, smul_eq_mul, ← coe_update,
      wedge_wedgeProd_wedgePow_ofComplexModule hn (by omega), mul_left_comm (_ / _) c,
      mul_assoc c]

/-- $`M_{m+1}` is additive in its first argument. -/
theorem mixedEsymm_cons_add {n m : ℕ} (hn : finrank ℂ E = n) (x y : realOneOneForms E)
    (α : Fin m → realOneOneForms E) :
    mixedEsymm hn (Fin.cons (x + y) α) =
      mixedEsymm hn (Fin.cons x α) + mixedEsymm hn (Fin.cons y α) := by
  simpa only [Fin.update_cons_zero] using mixedEsymm_update_add hn (Fin.cons x α) 0 x y

/-- $`M_{m+1}` is homogeneous in its first argument. -/
theorem mixedEsymm_cons_smul {n m : ℕ} (hn : finrank ℂ E = n) (c : ℝ) (x : realOneOneForms E)
    (α : Fin m → realOneOneForms E) :
    mixedEsymm hn (Fin.cons (c • x) α) = c * mixedEsymm hn (Fin.cons x α) := by
  simpa only [Fin.update_cons_zero] using mixedEsymm_update_smul hn (Fin.cons x α) 0 c x

/-- The polarization $`M_k` of $`\alpha \mapsto \sigma_k(\lambda[\alpha])`, as a multilinear form on
real (1,1)-forms. -/
def mixedEsymmMultilinear {n : ℕ} (hn : finrank ℂ E = n) (k : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ realOneOneForms E) ℝ where
  toFun := mixedEsymm hn
  map_update_add' α i x y := by
    convert mixedEsymm_update_add hn α i x y
  map_update_smul' α i c x := by
    rw [RingHom.id_apply, smul_eq_mul]
    convert mixedEsymm_update_smul hn α i c x

@[simp]
theorem mixedEsymmMultilinear_apply {n : ℕ} (hn : finrank ℂ E = n) {k : ℕ}
    (α : Fin k → realOneOneForms E) : mixedEsymmMultilinear hn k α = mixedEsymm hn α := (rfl)

/-- The directional derivative of $`\sigma_k \circ \lambda` at {lean}`β` in the direction {lean}`α`
is $`\sum_i M_k(\beta, \ldots, \beta, \alpha, \beta, \ldots, \beta)`, with {lean}`α` in the $`i`-th
slot: $`\sigma_k(\lambda[\beta + t \alpha])` is the polynomial
$`\sum_{S \subseteq \{1, \ldots, k\}} t^{\#S} M_k(\alpha \text{ on } S, \beta \text{ off } S)` in
$`t`. -/
theorem hasDerivAt_esymm_relEigenvalues_add_smul {n k : ℕ} (hn : finrank ℂ E = n)
    (α β : realOneOneForms E) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval
        ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (β + t • α))).relEigenvalues hn)
        (MvPolynomial.esymm (Fin n) ℝ k))
      (∑ i : Fin k, mixedEsymm hn (Function.update (fun _ ↦ β) i α)) 0 := by
  -- Pull `M_k` back along `(a, b) ↦ a β + b α` to a multilinear form on the
  -- finite-dimensional space `ℝ × ℝ`, where it is automatically continuous.
  let L : ℝ × ℝ →ₗ[ℝ] realOneOneForms E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight β + (LinearMap.snd ℝ ℝ ℝ).smulRight α
  let g := (mixedEsymmMultilinear hn k).compLinearMap fun _ ↦ L
  let G : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ :=
    ⟨g, g.continuous_of_finiteDimensional⟩
  have hG (x : Fin k → ℝ × ℝ) : G x = mixedEsymm hn (L ∘ x) := rfl
  have hline : HasDerivAt (fun t : ℝ ↦ fun _ : Fin k ↦ ((1 : ℝ), t))
      (fun _ ↦ ((0 : ℝ), (1 : ℝ))) 0 :=
    hasDerivAt_pi.2 fun _ ↦ (hasDerivAt_const _ _).prodMk (hasDerivAt_id 0)
  convert (G.hasFDerivAt _).comp_hasDerivAt (0 : ℝ) hline using 1
  · funext t
    simp [hG, Function.comp_def, L]
  · rw [ContinuousMultilinearMap.linearDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hG, Function.comp_update]
    simp [Function.comp_def, L]

/-- *$`M_k` as a derivative*: $`(m + 1) M_{m+1}(\alpha, \beta, \ldots, \beta)` is the derivative of
$`t \mapsto \sigma_{m+1}(\lambda[\beta + t \alpha])` at $`0`, by symmetry of $`M_{m+1}`. -/
theorem hasDerivAt_esymm_relEigenvalues_add_smul_cons {n m : ℕ} (hn : finrank ℂ E = n)
    (α β : realOneOneForms E) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval
        ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (β + t • α))).relEigenvalues hn)
        (MvPolynomial.esymm (Fin n) ℝ (m + 1)))
      ((m + 1) * mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β)) 0 := by
  convert hasDerivAt_esymm_relEigenvalues_add_smul (k := m + 1) hn α β using 1
  have hi (i : Fin (m + 1)) : mixedEsymm hn (Function.update (fun _ ↦ β) i α) =
      mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) := by
    rw [← mixedEsymm_comp_perm hn _ (Equiv.swap 0 i)]
    congr 1
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
      simp [Equiv.swap_apply_right, Function.update_of_ne hj0.symm]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
      simp [Equiv.swap_apply_of_ne_of_ne hj0 hji, Function.update_of_ne hji]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end TauCeti.AlmostComplexStructure
