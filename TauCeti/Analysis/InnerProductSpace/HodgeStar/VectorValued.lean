/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Analysis.InnerProductSpace.Comass
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector-valued forms: Hodge star, pairing and self-duality

Let $`E` be a finite-dimensional oriented real inner product space and $`V` a real vector space. A
$`V`-valued $`k`-form on $`E` is recorded here as a linear map $`F` from $`\bigwedge^k E` to $`V` on
the $`k`-vectors of $`E`; its coefficients in a frame $`(e_i)` are
$`F (e_{i_1} \land \cdots \land e_{i_k})`. Continuous alternating maps of $`k` vectors of $`E` with
values in $`V` correspond to these linear maps through
{name}`exteriorPower.continuousAlternatingMapLinearEquiv`. The typical $`V` is the Lie algebra
$`\mathfrak{g}` of a compact structure group, carrying an $`\operatorname{Ad}`-invariant inner
product given as a bilinear form $`B` on $`V`: the curvature of a connection is a
$`\mathfrak{g}`-valued two-form.

* The *Hodge star* {forward}`Orientation.vectorFormHodgeStar` acts on $`V`-valued forms by
  precomposition with the inverse of the Hodge star of $`\bigwedge^l E`. On real-valued forms it is
  the Hodge star of forms {name}`Orientation.formHodgeStar`
  ({forward}`Orientation.vectorFormHodgeStar_continuousAlternatingMapLinearEquiv`), and it commutes
  with every linear map $`V \to W` ({forward}`Orientation.vectorFormHodgeStar_comp`), so it is the
  Hodge star applied to each coefficient.
* The *pairing* {forward}`LinearMap.BilinForm.vectorFormInner` applied to $`B` and $`k` is
  $`\langle F, G\rangle = \sum_i B(F(c_i), G(c_i))` for any orthonormal basis $`(c_i)` of
  $`\bigwedge^k E` ({forward}`LinearMap.BilinForm.vectorFormInner_eq_sum`). In an orthonormal frame
  of $`E` it is $`\sum_{i_1 < \cdots < i_k} B (F_I, G_I)`
  ({forward}`LinearMap.BilinForm.vectorFormInner_eq_sum_powersetCard`), so for two-forms
  $`|F|^2 = \sum_{j < k} \langle F_{jk}, F_{jk}\rangle`. For real-valued forms it is the inner
  product of forms {name}`TauCeti.alternatingFormInner`.

In an even middle degree $`k + k = \dim E`, for instance two-forms in dimension four, the star is an
involution, self-adjoint for every pairing. A form splits as $`F = F^+ + F^-` into its self-dual
part $`F^+ = (F + \star F) / 2` and anti-self-dual part $`F^- = (F - \star F) / 2`, which are
orthogonal, so $`|F|^2 = |F^+|^2 + |F^-|^2`. The density $`\langle F, \star F\rangle` is
$`|F^+|^2 - |F^-|^2`. For forms $`X \alpha` and $`Y \beta` with real-valued $`\alpha`, $`\beta` it
is $`B(X, Y)` times the coefficient of $`\alpha \land \beta` on a positively oriented orthonormal
frame ({forward}`Orientation.vectorFormInner_smulRight_vectorFormHodgeStar_smulRight`); by
bilinearity $`\langle F, \star F\rangle` is therefore the density $`\star\langle F \wedge F\rangle`
of the wedge square of $`F` paired by $`B`, the integrand of the characteristic number of a
curvature form. When $`B` is positive semidefinite this gives the pointwise *Bogomol'nyi inequality*
$`|\star\langle F \wedge F\rangle| \le |F|^2`, with equality, for $`B` positive definite, exactly
when $`F` is self-dual or anti-self-dual. A linear map $`T : V \to W`, such as
$`\operatorname{Ad}(g)` on $`\mathfrak{g}`, commutes with $`\star` and with both projections, and
preserves the pairing when it preserves $`B`; reversing the orientation exchanges $`F^+` and $`F^-`.

## Main definitions

* {forward}`Orientation.vectorFormHodgeStar`: the Hodge star of $`V`-valued forms.
* {forward}`LinearMap.BilinForm.vectorFormInner`: the pairing of $`V`-valued forms induced by a
  bilinear form on $`V`.
* {forward}`Orientation.vectorFormSelfDualPart`, {forward}`Orientation.vectorFormAntiSelfDualPart`:
  the maps $`F \mapsto (F \pm \star F) / 2`.

## Main results

* {forward}`Orientation.vectorFormInner_vectorFormHodgeStar`: the Hodge star preserves the pairing.
* {forward}`Orientation.vectorFormInner_vectorFormHodgeStar_left`: in an even middle degree it is
  self-adjoint.
* {forward}`Orientation.vectorFormAntiSelfDualPart_eq_zero_iff`,
  {forward}`Orientation.vectorFormSelfDualPart_eq_zero_iff`: $`F^- = 0 \iff \star F = F` and
  $`F^+ = 0 \iff \star F = -F`.
* {forward}`Orientation.vectorFormInner_eq_add`:
  $`\langle F, G\rangle = \langle F^+, G^+\rangle + \langle F^-, G^-\rangle`.
* {forward}`Orientation.vectorFormInner_vectorFormHodgeStar_right_eq_sub`:
  $`\langle F, \star G\rangle = \langle F^+, G^+\rangle - \langle F^-, G^-\rangle`.
* {forward}`Orientation.abs_vectorFormInner_vectorFormHodgeStar_le`: the Bogomol'nyi inequality
  $`|\langle F, \star F\rangle| \le \langle F, F\rangle`, and
  {forward}`Orientation.abs_vectorFormInner_vectorFormHodgeStar_eq_iff`: its equality case.
* {forward}`Orientation.vectorFormSelfDualPart_neg_orientation`: reversing the orientation exchanges
  the two parts.
* {forward}`LinearMap.BilinForm.vectorFormInner_two_eq_sum_fin_four`: the pairing of two-forms in a
  {lean}`Fin 4` frame, $`\langle F, G\rangle = \sum_{i < j} B (F_{ij}, G_{ij})`, and
  {forward}`Orientation.vectorFormInner_vectorFormHodgeStar_fin_four`: $`\langle F, \star G\rangle`
  in a positive {lean}`Fin 4` frame.
* {forward}`Orientation.apply_ιMulti_two_of_vectorFormHodgeStar_eq_self`,
  {forward}`Orientation.apply_ιMulti_two_of_vectorFormHodgeStar_eq_neg`: in a positive {lean}`Fin 4`
  frame a self-dual or anti-self-dual two-form is determined by $`F_{01}`, $`F_{02}` and $`F_{03}`.

## References

* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. Roy. Soc. London Ser. A 362 (1978), 425–461.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 1.31 (the
  computation $`\star\langle F \wedge F\rangle = |F^+|^2 - |F^-|^2`).
* S.-J. Oh and D. Tataru, _The Yang–Mills heat flow and the caloric gauge_, Astérisque 436
  (2022), arXiv:1709.08599, Lemma 6.9 (the self-dual splitting and the Bogomol'nyi inequality).
* E. B. Bogomol'nyi, _The stability of classical solutions_, Sov. J. Nucl. Phys. 24 (1976)
  (the Bogomol'nyi inequality).
-/

public section

noncomputable section

open Module exteriorPower Set
open scoped RealInnerProductSpace

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

namespace LinearMap.BilinForm

open TauCeti

/-! ### The pairing of vector-valued forms -/

/-- The pairing $`\langle F, G\rangle = \sum_i B(F(c_i), G(c_i))` of {lean}`V`-valued
{lean}`k`-forms $`F, G`, linear maps from $`\bigwedge^k E` to $`V`, induced by a bilinear form
{lean}`B` on {lean}`V`, where $`(c_i)` is any orthonormal basis of $`\bigwedge^k E`
({forward}`LinearMap.BilinForm.vectorFormInner_eq_sum`): the metric trace of the bilinear form
$`B (F \cdot) (G \cdot)` on $`\bigwedge^k E`. In an orthonormal frame of {lean}`E` it is the sum of
{lean}`B` over the coefficients with increasing indices
({forward}`LinearMap.BilinForm.vectorFormInner_eq_sum_powersetCard`). -/
def vectorFormInner (B : LinearMap.BilinForm ℝ V) (k : ℕ) :
    LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V) :=
  LinearMap.mk₂ ℝ (fun F G ↦ BilinMap.metricTrace (B.compl₁₂ F G))
    (fun _ _ _ ↦ by
      rw [← map_add]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.add_apply, map_add])
    (fun _ _ _ ↦ by
      rw [← map_smul]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, map_smul])
    (fun _ _ _ ↦ by
      rw [← map_add]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.add_apply, map_add])
    (fun _ _ _ ↦ by
      rw [← map_smul]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, map_smul])

variable {B : LinearMap.BilinForm ℝ V} {k : ℕ}

/-- The pairing is the metric trace of the bilinear form $`B (F \cdot) (G \cdot)` on
$`\bigwedge^k E`. -/
theorem vectorFormInner_apply (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G = BilinMap.metricTrace (B.compl₁₂ F G) :=
  (rfl)

/-- *The pairing in an orthonormal basis* $`(c_i)` of $`\bigwedge^k E`:
$`\langle F, G\rangle = \sum_i B(F(c_i), G(c_i))`. -/
theorem vectorFormInner_eq_sum {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k E))
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G = ∑ i, B (F (c i)) (G (c i)) := by
  rw [vectorFormInner_apply, BilinMap.metricTrace_eq_sum _ c]
  simp

/-- *The pairing in an orthonormal frame* $`(e_i)` of {lean}`E` indexed by a linear order:
$`\langle F, G\rangle = \sum B(F(e_{i_1} \wedge \cdots \wedge e_{i_k}), G(e_{i_1} \wedge \cdots \wedge e_{i_k}))`,
the sum running over the increasing {lean}`k`-tuples $`i_1 < \cdots < i_k`. For two-forms with
coefficients $`F_{jk}` this is $`\sum_{j < k} B(F_{jk}, G_{jk})`. -/
theorem vectorFormInner_eq_sum_powersetCard {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G = ∑ s : powersetCard ι k,
      B (F (ιMulti ℝ k (b ∘ powersetCard.ofFinEmbEquiv.symm s)))
        (G (ιMulti ℝ k (b ∘ powersetCard.ofFinEmbEquiv.symm s))) := by
  rw [vectorFormInner_eq_sum (b.exteriorPower k)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, basis_apply,
    ιMulti_family, OrthonormalBasis.coe_toBasis]

/-- *The pairing of two-forms in a frame*: for an orthonormal basis {lean}`e` indexed by
{lean}`Fin 4`, $`\langle F, G\rangle = \sum_{i < j} B (F (e_i \land e_j), G (e_i \land e_j))`. -/
theorem vectorFormInner_two_eq_sum_fin_four (B : LinearMap.BilinForm ℝ V)
    (e : OrthonormalBasis (Fin 4) ℝ E) (F G : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    vectorFormInner B 2 F G =
      B (F (ιMulti ℝ 2 ![e 0, e 1])) (G (ιMulti ℝ 2 ![e 0, e 1])) +
        B (F (ιMulti ℝ 2 ![e 0, e 2])) (G (ιMulti ℝ 2 ![e 0, e 2])) +
        B (F (ιMulti ℝ 2 ![e 0, e 3])) (G (ιMulti ℝ 2 ![e 0, e 3])) +
        B (F (ιMulti ℝ 2 ![e 1, e 2])) (G (ιMulti ℝ 2 ![e 1, e 2])) +
        B (F (ιMulti ℝ 2 ![e 1, e 3])) (G (ιMulti ℝ 2 ![e 1, e 3])) +
        B (F (ιMulti ℝ 2 ![e 2, e 3])) (G (ιMulti ℝ 2 ![e 2, e 3])) := by
  rw [vectorFormInner_eq_sum e.wedgeTwoBasis]
  simp [Fin.sum_univ_six]

/-- The pairing of $`T \circ F` and $`T \circ G` for a linear map $`T : V \to W` is the pairing of
{lean}`F` and {lean}`G` for the pulled-back form $`B (T \cdot) (T \cdot)`. In particular a linear
map preserving the bilinear forms preserves the pairing. -/
@[simp]
theorem vectorFormInner_comp_comp (B : LinearMap.BilinForm ℝ W) (T : V →ₗ[ℝ] W)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (T ∘ₗ F) (T ∘ₗ G) = vectorFormInner (B.compl₁₂ T T) k F G := by
  simp [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E))]

/-- The pairing of the decomposable forms $`X f` and $`Y g`, with $`f, g` real-valued and
$`X, Y \in V`, is $`B(X, Y)` times the pairing of {lean}`f` and {lean}`g`. -/
theorem vectorFormInner_smulRight_smulRight (f g : ⋀[ℝ]^k E →ₗ[ℝ] ℝ) (X Y : V) :
    vectorFormInner B k (f.smulRight X) (g.smulRight Y) =
      B X Y * vectorFormInner (LinearMap.mul ℝ ℝ) k f g := by
  simp only [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E)), LinearMap.smulRight_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.mul_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For the real-valued forms $`\langle\!\langle \omega, \cdot \rangle\!\rangle` and
$`\langle\!\langle \eta, \cdot \rangle\!\rangle` defined by {lean}`k`-vectors, the pairing for the
product of real numbers is {lean}`⟪ω, η⟫`. -/
@[simp]
theorem vectorFormInner_mul_innerₗ_innerₗ (ω η : ⋀[ℝ]^k E) :
    vectorFormInner (LinearMap.mul ℝ ℝ) k (innerₗ (⋀[ℝ]^k E) ω) (innerₗ (⋀[ℝ]^k E) η) =
      ⟪ω, η⟫ := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  rw [vectorFormInner_eq_sum c, ← c.sum_inner_mul_inner ω η]
  simp [real_inner_comm η]

/-- The pairing of the decomposable forms $`X \langle\!\langle \omega, \cdot \rangle\!\rangle` and
$`Y \langle\!\langle \eta, \cdot \rangle\!\rangle`, with $`\omega, \eta` {lean}`k`-vectors and
$`X, Y \in V`, is $`B(X, Y) \langle\!\langle \omega, \eta \rangle\!\rangle`. -/
theorem vectorFormInner_smulRight_innerₗ_smulRight_innerₗ (ω η : ⋀[ℝ]^k E) (X Y : V) :
    vectorFormInner B k ((innerₗ (⋀[ℝ]^k E) ω).smulRight X) ((innerₗ (⋀[ℝ]^k E) η).smulRight Y) =
      B X Y * ⟪ω, η⟫ := by
  rw [vectorFormInner_smulRight_smulRight, vectorFormInner_mul_innerₗ_innerₗ]

/-- For real-valued forms, read as linear maps on $`\bigwedge^k E`, the pairing for the product of
real numbers is the inner product of forms {name}`TauCeti.alternatingFormInner`. -/
@[simp]
theorem vectorFormInner_mul_continuousAlternatingMapLinearEquiv
    (α β : E [⋀^Fin k]→L[ℝ] ℝ) :
    vectorFormInner (LinearMap.mul ℝ ℝ) k (continuousAlternatingMapLinearEquiv ℝ E k ℝ α)
        (continuousAlternatingMapLinearEquiv ℝ E k ℝ β) =
      alternatingFormInner E k α β := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv E k).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv E k).surjective β
  rw [continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv]
  exact vectorFormInner_mul_innerₗ_innerₗ a b

/-- The pairing is symmetric when {lean}`B` is. -/
theorem isSymm_vectorFormInner (hB : B.IsSymm) :
    (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).IsSymm :=
  ⟨fun F G ↦ by simp only [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E)), hB.eq (F _)]⟩

/-- The pairing is nonnegative when {lean}`B` is. -/
theorem isNonneg_vectorFormInner (hB : B.IsNonneg) :
    (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).IsNonneg :=
  ⟨fun F ↦ by
    rw [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E))]
    exact Finset.sum_nonneg fun _ _ ↦ hB.nonneg _⟩

/-- The pairing is definite when {lean}`B` is positive definite: $`\langle F, F\rangle = 0` only for
$`F = 0`. -/
theorem vectorFormInner_self_eq_zero (hB : B.toQuadraticMap.PosDef) {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    vectorFormInner B k F F = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  have hnonneg (X : V) : 0 ≤ B X X := hB.nonneg X
  rw [vectorFormInner_eq_sum c, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnonneg _] at h
  refine c.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
  exact hB.anisotropic _ (h i (Finset.mem_univ i))

/-- The pairing is positive definite when {lean}`B` is. -/
theorem posDef_vectorFormInner (hB : B.toQuadraticMap.PosDef) :
    (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).toQuadraticMap.PosDef :=
  fun F hF ↦ lt_of_le_of_ne ((isNonneg_vectorFormInner ⟨hB.nonneg⟩).nonneg F)
    (Ne.symm ((vectorFormInner_self_eq_zero hB).not.mpr hF))

end LinearMap.BilinForm

namespace Orientation

open TauCeti LinearMap.BilinForm

variable {n : ℕ} [_i : Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))

/-! ### The Hodge star of vector-valued forms -/

/-- The Hodge star of {lean}`V`-valued forms, {lean}`k`-forms to {lean}`l`-forms for
{lean}`k + l = finrank ℝ E`: a form $`F` from $`\bigwedge^k E` to $`V` is sent to
$`F \circ \star^{-1}`. On real-valued forms it is the Hodge star of forms
({forward}`Orientation.vectorFormHodgeStar_continuousAlternatingMapLinearEquiv`), and it commutes
with linear maps of the values ({forward}`Orientation.vectorFormHodgeStar_comp`), so it acts
coefficientwise. -/
def vectorFormHodgeStar {k l : ℕ} (hkl : k + l = finrank ℝ E) :
    (⋀[ℝ]^k E →ₗ[ℝ] V) ≃ₗ[ℝ] ⋀[ℝ]^l E →ₗ[ℝ] V :=
  (o.hodgeStar hkl).arrowCongr (LinearEquiv.refl ℝ V)

variable {k l : ℕ}

/-- The Hodge star of {lean}`F` evaluates on an {lean}`l`-vector {lean}`x` as $`F(\star^{-1} x)`. -/
@[simp]
theorem vectorFormHodgeStar_apply (hkl : k + l = finrank ℝ E) (F : ⋀[ℝ]^k E →ₗ[ℝ] V)
    (x : ⋀[ℝ]^l E) : o.vectorFormHodgeStar hkl F x = F ((o.hodgeStar hkl).symm x) := by
  simp [vectorFormHodgeStar]

/-- The inverse Hodge star of an {lean}`l`-form {lean}`G` evaluates on a {lean}`k`-vector {lean}`y`
as $`G(\star y)`. -/
@[simp]
theorem vectorFormHodgeStar_symm_apply (hkl : k + l = finrank ℝ E) (G : ⋀[ℝ]^l E →ₗ[ℝ] V)
    (y : ⋀[ℝ]^k E) : (o.vectorFormHodgeStar hkl).symm G y = G (o.hodgeStar hkl y) := by
  simp [vectorFormHodgeStar]

/-- The Hodge star of {lean}`V`-valued forms commutes with every linear map $`T : V \to W` of the
values. -/
@[simp]
theorem vectorFormHodgeStar_comp (hkl : k + l = finrank ℝ E) (T : V →ₗ[ℝ] W)
    (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkl (T ∘ₗ F) = T ∘ₗ o.vectorFormHodgeStar hkl F := by
  ext x
  simp

/-- The Hodge star of a decomposable form $`X f`, with {lean}`f` real-valued, is $`X \star f`. -/
@[simp]
theorem vectorFormHodgeStar_smulRight (hkl : k + l = finrank ℝ E) (f : ⋀[ℝ]^k E →ₗ[ℝ] ℝ)
    (X : V) :
    o.vectorFormHodgeStar hkl (f.smulRight X) = (o.vectorFormHodgeStar hkl f).smulRight X := by
  refine LinearMap.ext fun x ↦ ?_
  simp

/-- The Hodge star of the real-valued form $`\langle\!\langle \omega, \cdot \rangle\!\rangle`
defined by a {lean}`k`-vector {lean}`ω` is $`\langle\!\langle \star\omega, \cdot \rangle\!\rangle`.
-/
@[simp]
theorem vectorFormHodgeStar_innerₗ (hkl : k + l = finrank ℝ E) (ω : ⋀[ℝ]^k E) :
    o.vectorFormHodgeStar hkl (innerₗ (⋀[ℝ]^k E) ω) = innerₗ (⋀[ℝ]^l E) (o.hodgeStar hkl ω) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [vectorFormHodgeStar_apply, innerₗ_apply_apply, innerₗ_apply_apply,
    ← o.inner_hodgeStar_hodgeStar hkl, LinearEquiv.apply_symm_apply]

/-- The pairing of the decomposable form $`X \langle\!\langle \omega, \cdot \rangle\!\rangle` with
the Hodge star of $`Y \langle\!\langle \eta, \cdot \rangle\!\rangle` is
$`B(X, Y) \langle\!\langle \omega, \star\eta \rangle\!\rangle`. -/
theorem vectorFormInner_smulRight_innerₗ_vectorFormHodgeStar_smulRight_innerₗ
    (B : LinearMap.BilinForm ℝ V) (hkl : k + l = finrank ℝ E) (ω : ⋀[ℝ]^l E) (η : ⋀[ℝ]^k E)
    (X Y : V) :
    vectorFormInner B l ((innerₗ (⋀[ℝ]^l E) ω).smulRight X)
        (o.vectorFormHodgeStar hkl ((innerₗ (⋀[ℝ]^k E) η).smulRight Y)) =
      B X Y * ⟪ω, o.hodgeStar hkl η⟫ := by
  rw [vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ,
    vectorFormInner_smulRight_innerₗ_smulRight_innerₗ]

/-- On real-valued forms, read as linear maps on $`\bigwedge^k E`, the Hodge star of vector-valued
forms is the Hodge star of forms. -/
@[simp]
theorem vectorFormHodgeStar_continuousAlternatingMapLinearEquiv (hkl : k + l = finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    o.vectorFormHodgeStar hkl (continuousAlternatingMapLinearEquiv ℝ E k ℝ α) =
      continuousAlternatingMapLinearEquiv ℝ E l ℝ (o.formHodgeStar hkl α) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv E k).surjective α
  rw [formHodgeStar_alternatingFormEquiv, continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    continuousAlternatingMapLinearEquiv_alternatingFormEquiv]
  exact o.vectorFormHodgeStar_innerₗ hkl a

/-- Reversing the orientation negates the Hodge star of vector-valued forms. -/
@[simp]
theorem vectorFormHodgeStar_neg_orientation (hkl : k + l = finrank ℝ E)
    (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    (-o).vectorFormHodgeStar hkl F = -o.vectorFormHodgeStar hkl F := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : ((-o).hodgeStar hkl).symm x = -(o.hodgeStar hkl).symm x := by
    rw [LinearEquiv.symm_apply_eq, hodgeStar_neg_orientation, map_neg, neg_neg,
      LinearEquiv.apply_symm_apply]
  simp [hx]

/-- *The Hodge star preserves the pairing* of vector-valued forms. -/
@[simp]
theorem vectorFormInner_vectorFormHodgeStar (B : LinearMap.BilinForm ℝ V)
    (hkl : k + l = finrank ℝ E) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B l (o.vectorFormHodgeStar hkl F) (o.vectorFormHodgeStar hkl G) =
      vectorFormInner B k F G := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  rw [vectorFormInner_eq_sum (c.map (o.hodgeStarIsometry hkl)), vectorFormInner_eq_sum c]
  simp [hodgeStarIsometry_apply]

/-! ### The even middle degree -/

section Even

variable (hk : Even k) (hkk : k + k = finrank ℝ E)
include hk

/-- In an even middle degree the Hodge star of vector-valued forms is precomposition with $`\star`.
-/
theorem vectorFormHodgeStar_apply_of_even (F : ⋀[ℝ]^k E →ₗ[ℝ] V) (x : ⋀[ℝ]^k E) :
    o.vectorFormHodgeStar hkk F x = F (o.hodgeStar hkk x) := by
  rw [vectorFormHodgeStar_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq, o.hodgeStar_hodgeStar_of_even hk]

/-- In an even middle degree the Hodge star of vector-valued forms is an involution. -/
@[simp]
theorem vectorFormHodgeStar_vectorFormHodgeStar_of_even (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkk (o.vectorFormHodgeStar hkk F) = F := by
  refine LinearMap.ext fun x ↦ ?_
  rw [o.vectorFormHodgeStar_apply_of_even hk, o.vectorFormHodgeStar_apply_of_even hk,
    o.hodgeStar_hodgeStar_of_even hk]

/-- In an even middle degree the Hodge star is self-adjoint for every pairing:
$`\langle \star F, G\rangle = \langle F, \star G\rangle`. -/
theorem vectorFormInner_vectorFormHodgeStar_left (B : LinearMap.BilinForm ℝ V)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (o.vectorFormHodgeStar hkk F) G =
      vectorFormInner B k F (o.vectorFormHodgeStar hkk G) := by
  conv_lhs => rw [← o.vectorFormHodgeStar_vectorFormHodgeStar_of_even hk hkk G]
  exact o.vectorFormInner_vectorFormHodgeStar B hkk F _

/-- *The density of the wedge square on decomposable forms*: for real-valued forms {lean}`α`,
{lean}`β`, vectors $`X, Y \in V` and a positively oriented orthonormal basis {lean}`b`, in an even
middle degree,
$`\langle X \alpha, \star(Y \beta)\rangle = B(X, Y) (\alpha \wedge \beta)(b_1, \ldots, b_n)`. So
$`\langle F, \star G\rangle` is the coefficient on {lean}`b` of the wedge of $`F` and $`G` paired by
{lean}`B`. -/
theorem vectorFormInner_smulRight_vectorFormHodgeStar_smulRight (B : LinearMap.BilinForm ℝ V)
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : b.toBasis.orientation = o)
    (α β : E [⋀^Fin k]→L[ℝ] ℝ) (X Y : V) :
    vectorFormInner B k ((continuousAlternatingMapLinearEquiv ℝ E k ℝ α).smulRight X)
        (o.vectorFormHodgeStar hkk ((continuousAlternatingMapLinearEquiv ℝ E k ℝ β).smulRight Y)) =
      B X Y * α.wedge β (b ∘ finCongr (hkk.trans _i.out)) := by
  rw [vectorFormHodgeStar_smulRight, vectorFormInner_smulRight_smulRight,
    vectorFormHodgeStar_continuousAlternatingMapLinearEquiv,
    vectorFormInner_mul_continuousAlternatingMapLinearEquiv,
    o.wedge_apply_orthonormalBasis hk hkk b hb]

/-! ### Self-dual and anti-self-dual parts -/

omit hk

/-- The *self-dual part* $`F^+ = (F + \star F) / 2` of a middle-degree vector-valued form. -/
def vectorFormSelfDualPart : (⋀[ℝ]^k E →ₗ[ℝ] V) →ₗ[ℝ] ⋀[ℝ]^k E →ₗ[ℝ] V :=
  (2⁻¹ : ℝ) • (LinearMap.id + (o.vectorFormHodgeStar hkk).toLinearMap)

/-- The *anti-self-dual part* $`F^- = (F - \star F) / 2` of a middle-degree vector-valued form. -/
def vectorFormAntiSelfDualPart : (⋀[ℝ]^k E →ₗ[ℝ] V) →ₗ[ℝ] ⋀[ℝ]^k E →ₗ[ℝ] V :=
  (2⁻¹ : ℝ) • (LinearMap.id - (o.vectorFormHodgeStar hkk).toLinearMap)

/-- The self-dual part is $`F^+ = (F + \star F) / 2`. -/
theorem vectorFormSelfDualPart_apply (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk F = (2⁻¹ : ℝ) • (F + o.vectorFormHodgeStar hkk F) :=
  (rfl)

/-- The anti-self-dual part is $`F^- = (F - \star F) / 2`. -/
theorem vectorFormAntiSelfDualPart_apply (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk F = (2⁻¹ : ℝ) • (F - o.vectorFormHodgeStar hkk F) :=
  (rfl)

/-- The self-dual part of the decomposable form $`X \langle\!\langle \omega, \cdot \rangle\!\rangle`
is $`X \langle\!\langle (\omega + \star\omega) / 2, \cdot \rangle\!\rangle`. -/
theorem vectorFormSelfDualPart_smulRight_innerₗ (ω : ⋀[ℝ]^k E) (X : V) :
    o.vectorFormSelfDualPart hkk ((innerₗ (⋀[ℝ]^k E) ω).smulRight X) =
      (innerₗ (⋀[ℝ]^k E) ((2⁻¹ : ℝ) • (ω + o.hodgeStar hkk ω))).smulRight X := by
  rw [vectorFormSelfDualPart_apply, vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    innerₗ_apply_apply, real_inner_smul_left, inner_add_left]
  module

/-- The anti-self-dual part of the decomposable form
$`X \langle\!\langle \omega, \cdot \rangle\!\rangle` is
$`X \langle\!\langle (\omega - \star\omega) / 2, \cdot \rangle\!\rangle`. -/
theorem vectorFormAntiSelfDualPart_smulRight_innerₗ (ω : ⋀[ℝ]^k E) (X : V) :
    o.vectorFormAntiSelfDualPart hkk ((innerₗ (⋀[ℝ]^k E) ω).smulRight X) =
      (innerₗ (⋀[ℝ]^k E) ((2⁻¹ : ℝ) • (ω - o.hodgeStar hkk ω))).smulRight X := by
  rw [vectorFormAntiSelfDualPart_apply, vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
    innerₗ_apply_apply, real_inner_smul_left, inner_sub_left]
  module

/-- A middle-degree form is the sum of its self-dual and anti-self-dual parts, $`F = F^+ + F^-`. -/
@[simp]
theorem vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk F + o.vectorFormAntiSelfDualPart hkk F = F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply]
  module

/-- The difference of the two parts is the Hodge star, $`F^+ - F^- = \star F`. -/
@[simp]
theorem vectorFormSelfDualPart_sub_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk F - o.vectorFormAntiSelfDualPart hkk F =
      o.vectorFormHodgeStar hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply]
  module

/-- The anti-self-dual part vanishes exactly when the form is self-dual:
$`F^- = 0 \iff \star F = F`. -/
theorem vectorFormAntiSelfDualPart_eq_zero_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormAntiSelfDualPart hkk F = 0 ↔ o.vectorFormHodgeStar hkk F = F := by
  rw [vectorFormAntiSelfDualPart_apply, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero),
    sub_eq_zero, eq_comm]

/-- The self-dual part vanishes exactly when the form is anti-self-dual:
$`F^+ = 0 \iff \star F = -F`. -/
theorem vectorFormSelfDualPart_eq_zero_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormSelfDualPart hkk F = 0 ↔ o.vectorFormHodgeStar hkk F = -F := by
  rw [vectorFormSelfDualPart_apply, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero),
    add_eq_zero_iff_eq_neg']

/-- A form equals its self-dual part exactly when it is self-dual: $`F^+ = F \iff \star F = F`. -/
theorem vectorFormSelfDualPart_eq_self_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormSelfDualPart hkk F = F ↔ o.vectorFormHodgeStar hkk F = F := by
  rw [← vectorFormAntiSelfDualPart_eq_zero_iff]
  nth_rw 2 [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F]
  exact left_eq_add

/-- A form equals its anti-self-dual part exactly when it is anti-self-dual:
$`F^- = F \iff \star F = -F`. -/
theorem vectorFormAntiSelfDualPart_eq_self_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormAntiSelfDualPart hkk F = F ↔ o.vectorFormHodgeStar hkk F = -F := by
  rw [← vectorFormSelfDualPart_eq_zero_iff]
  nth_rw 2 [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F]
  exact right_eq_add

include hk

/-- The self-dual part is self-dual, $`\star F^+ = F^+`. -/
@[simp]
theorem vectorFormHodgeStar_vectorFormSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkk (o.vectorFormSelfDualPart hkk F) =
      o.vectorFormSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, map_smul, map_add,
    o.vectorFormHodgeStar_vectorFormHodgeStar_of_even hk, add_comm]

/-- The anti-self-dual part is anti-self-dual, $`\star F^- = -F^-`. -/
@[simp]
theorem vectorFormHodgeStar_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkk (o.vectorFormAntiSelfDualPart hkk F) =
      -o.vectorFormAntiSelfDualPart hkk F := by
  rw [vectorFormAntiSelfDualPart_apply, map_smul, map_sub,
    o.vectorFormHodgeStar_vectorFormHodgeStar_of_even hk, ← smul_neg, neg_sub]

/-- The self-dual part of a self-dual part is itself, $`(F^+)^+ = F^+`. -/
@[simp]
theorem vectorFormSelfDualPart_vectorFormSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk (o.vectorFormSelfDualPart hkk F) =
      o.vectorFormSelfDualPart hkk F :=
  (o.vectorFormSelfDualPart_eq_self_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk F)

/-- The anti-self-dual part of a self-dual part vanishes, $`(F^+)^- = 0`. -/
@[simp]
theorem vectorFormAntiSelfDualPart_vectorFormSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk (o.vectorFormSelfDualPart hkk F) = 0 :=
  (o.vectorFormAntiSelfDualPart_eq_zero_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk F)

/-- The anti-self-dual part of an anti-self-dual part is itself, $`(F^-)^- = F^-`. -/
@[simp]
theorem vectorFormAntiSelfDualPart_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk (o.vectorFormAntiSelfDualPart hkk F) =
      o.vectorFormAntiSelfDualPart hkk F :=
  (o.vectorFormAntiSelfDualPart_eq_self_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk F)

/-- The self-dual part of an anti-self-dual part vanishes, $`(F^-)^+ = 0`. -/
@[simp]
theorem vectorFormSelfDualPart_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk (o.vectorFormAntiSelfDualPart hkk F) = 0 :=
  (o.vectorFormSelfDualPart_eq_zero_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk F)

/-- A self-dual form and an anti-self-dual form are orthogonal for every pairing. -/
theorem vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq (B : LinearMap.BilinForm ℝ V)
    {F G : ⋀[ℝ]^k E →ₗ[ℝ] V} (hF : o.vectorFormHodgeStar hkk F = F)
    (hG : o.vectorFormHodgeStar hkk G = -G) : vectorFormInner B k F G = 0 := by
  have h := o.vectorFormInner_vectorFormHodgeStar_left hk hkk B F G
  rw [hF, hG, map_neg] at h
  linarith

/-- An anti-self-dual form and a self-dual form are orthogonal for every pairing. -/
theorem vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq_neg (B : LinearMap.BilinForm ℝ V)
    {F G : ⋀[ℝ]^k E →ₗ[ℝ] V} (hF : o.vectorFormHodgeStar hkk F = -F)
    (hG : o.vectorFormHodgeStar hkk G = G) : vectorFormInner B k F G = 0 := by
  have h := o.vectorFormInner_vectorFormHodgeStar_left hk hkk B F G
  rw [hF, hG, map_neg, LinearMap.neg_apply] at h
  linarith

/-- The self-dual part of {lean}`F` is orthogonal to the anti-self-dual part of {lean}`G`. -/
@[simp]
theorem vectorFormInner_vectorFormSelfDualPart_vectorFormAntiSelfDualPart
    (B : LinearMap.BilinForm ℝ V) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (o.vectorFormSelfDualPart hkk F) (o.vectorFormAntiSelfDualPart hkk G) =
      0 :=
  o.vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq hk hkk B
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk F)
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk G)

/-- The anti-self-dual part of {lean}`F` is orthogonal to the self-dual part of {lean}`G`. -/
@[simp]
theorem vectorFormInner_vectorFormAntiSelfDualPart_vectorFormSelfDualPart
    (B : LinearMap.BilinForm ℝ V) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (o.vectorFormAntiSelfDualPart hkk F) (o.vectorFormSelfDualPart hkk G) =
      0 :=
  o.vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq_neg hk hkk B
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk F)
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk G)

/-- *The self-dual splitting is orthogonal*:
$`\langle F, G\rangle = \langle F^+, G^+\rangle + \langle F^-, G^-\rangle`; in particular
$`|F|^2 = |F^+|^2 + |F^-|^2`. -/
theorem vectorFormInner_eq_add (B : LinearMap.BilinForm ℝ V) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G =
      vectorFormInner B k (o.vectorFormSelfDualPart hkk F) (o.vectorFormSelfDualPart hkk G) +
        vectorFormInner B k (o.vectorFormAntiSelfDualPart hkk F)
          (o.vectorFormAntiSelfDualPart hkk G) := by
  conv_lhs => rw [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F,
    ← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk G]
  simp only [map_add, LinearMap.add_apply,
    o.vectorFormInner_vectorFormSelfDualPart_vectorFormAntiSelfDualPart hk,
    o.vectorFormInner_vectorFormAntiSelfDualPart_vectorFormSelfDualPart hk]
  ring

/-- *The density of the wedge square through the self-dual splitting*:
$`\langle F, \star G\rangle = \langle F^+, G^+\rangle - \langle F^-, G^-\rangle`; in particular
$`\star\langle F \wedge F\rangle = \langle F, \star F\rangle = |F^+|^2 - |F^-|^2`. -/
theorem vectorFormInner_vectorFormHodgeStar_right_eq_sub (B : LinearMap.BilinForm ℝ V)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F (o.vectorFormHodgeStar hkk G) =
      vectorFormInner B k (o.vectorFormSelfDualPart hkk F) (o.vectorFormSelfDualPart hkk G) -
        vectorFormInner B k (o.vectorFormAntiSelfDualPart hkk F)
          (o.vectorFormAntiSelfDualPart hkk G) := by
  conv_lhs => rw [← o.vectorFormSelfDualPart_sub_vectorFormAntiSelfDualPart hkk G,
    ← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F]
  simp only [map_add, map_sub, LinearMap.add_apply,
    o.vectorFormInner_vectorFormSelfDualPart_vectorFormAntiSelfDualPart hk,
    o.vectorFormInner_vectorFormAntiSelfDualPart_vectorFormSelfDualPart hk]
  ring

/-- *The pointwise Bogomol'nyi inequality* $`|\star\langle F \wedge F\rangle| \le |F|^2`: for a
positive semidefinite {lean}`B`, $`|\langle F, \star F\rangle| \le \langle F, F\rangle`. -/
theorem abs_vectorFormInner_vectorFormHodgeStar_le {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsNonneg) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    |vectorFormInner B k F (o.vectorFormHodgeStar hkk F)| ≤ vectorFormInner B k F F := by
  have h₁ := (isNonneg_vectorFormInner (k := k) (E := E) hB).nonneg (o.vectorFormSelfDualPart hkk F)
  have h₂ := (isNonneg_vectorFormInner (k := k) (E := E) hB).nonneg
    (o.vectorFormAntiSelfDualPart hkk F)
  rw [o.vectorFormInner_vectorFormHodgeStar_right_eq_sub hk hkk,
    o.vectorFormInner_eq_add hk hkk B F F, abs_le]
  constructor <;> linarith

/-- *The equality case of the Bogomol'nyi inequality*: for a positive definite {lean}`B`,
$`|\langle F, \star F\rangle| = \langle F, F\rangle` exactly when {lean}`F` is anti-self-dual
($`F^+ = 0`) or self-dual ($`F^- = 0`). -/
theorem abs_vectorFormInner_vectorFormHodgeStar_eq_iff {B : LinearMap.BilinForm ℝ V}
    (hB : B.toQuadraticMap.PosDef) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    |vectorFormInner B k F (o.vectorFormHodgeStar hkk F)| = vectorFormInner B k F F ↔
      o.vectorFormSelfDualPart hkk F = 0 ∨ o.vectorFormAntiSelfDualPart hkk F = 0 := by
  have hB' : (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).IsNonneg :=
    isNonneg_vectorFormInner ⟨hB.nonneg⟩
  have h₁ := hB'.nonneg (o.vectorFormSelfDualPart hkk F)
  have h₂ := hB'.nonneg (o.vectorFormAntiSelfDualPart hkk F)
  rw [o.vectorFormInner_vectorFormHodgeStar_right_eq_sub hk hkk,
    o.vectorFormInner_eq_add hk hkk B F F,
    ← vectorFormInner_self_eq_zero hB (F := o.vectorFormSelfDualPart hkk F),
    ← vectorFormInner_self_eq_zero hB (F := o.vectorFormAntiSelfDualPart hkk F)]
  constructor
  · intro h
    rcases (abs_eq (add_nonneg h₁ h₂)).mp h with h | h
    · right
      linarith
    · left
      linarith
  · rintro (h | h) <;> rw [h]
    · rw [zero_sub, zero_add, abs_neg, abs_of_nonneg h₂]
    · rw [sub_zero, add_zero, abs_of_nonneg h₁]

omit hk

/-- The self-dual part commutes with every linear map of the values, such as $`\operatorname{Ad}(g)`
on a Lie algebra. -/
@[simp]
theorem vectorFormSelfDualPart_comp (T : V →ₗ[ℝ] W) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk (T ∘ₗ F) = T ∘ₗ o.vectorFormSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormSelfDualPart_apply, vectorFormHodgeStar_comp,
    LinearMap.comp_smul, LinearMap.comp_add]

/-- The anti-self-dual part commutes with every linear map of the values, such as
$`\operatorname{Ad}(g)` on a Lie algebra. -/
@[simp]
theorem vectorFormAntiSelfDualPart_comp (T : V →ₗ[ℝ] W) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk (T ∘ₗ F) = T ∘ₗ o.vectorFormAntiSelfDualPart hkk F := by
  rw [vectorFormAntiSelfDualPart_apply, vectorFormAntiSelfDualPart_apply, vectorFormHodgeStar_comp,
    LinearMap.comp_smul, LinearMap.comp_sub]

/-- Reversing the orientation turns the self-dual part into the anti-self-dual part. -/
@[simp]
theorem vectorFormSelfDualPart_neg_orientation (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    (-o).vectorFormSelfDualPart hkk F = o.vectorFormAntiSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply,
    vectorFormHodgeStar_neg_orientation, ← sub_eq_add_neg]

/-- Reversing the orientation turns the anti-self-dual part into the self-dual part. -/
@[simp]
theorem vectorFormAntiSelfDualPart_neg_orientation (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    (-o).vectorFormAntiSelfDualPart hkk F = o.vectorFormSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply,
    vectorFormHodgeStar_neg_orientation, sub_neg_eq_add]

end Even

end Orientation

/-! ### Two-forms in a four-dimensional frame -/

namespace Orientation

open LinearMap.BilinForm

variable [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {e : OrthonormalBasis (Fin 4) ℝ E} (he : e.toBasis.orientation = o)
include he

/-- *The pairing with a Hodge star in a positive frame*: for a positively oriented orthonormal basis
{lean}`e` in dimension four, with $`F_{ij} = F (e_i \land e_j)`, $`\langle F, \star G\rangle` is
$`B (F_{01}, G_{23}) - B (F_{02}, G_{13}) + B (F_{03}, G_{12}) + B (F_{12}, G_{03}) - B (F_{13}, G_{02}) + B (F_{23}, G_{01})`.
-/
theorem vectorFormInner_vectorFormHodgeStar_fin_four (B : LinearMap.BilinForm ℝ V)
    (F G : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    vectorFormInner B 2 F (o.vectorFormHodgeStar hkl G) =
      B (F (ιMulti ℝ 2 ![e 0, e 1])) (G (ιMulti ℝ 2 ![e 2, e 3])) -
        B (F (ιMulti ℝ 2 ![e 0, e 2])) (G (ιMulti ℝ 2 ![e 1, e 3])) +
        B (F (ιMulti ℝ 2 ![e 0, e 3])) (G (ιMulti ℝ 2 ![e 1, e 2])) +
        B (F (ιMulti ℝ 2 ![e 1, e 2])) (G (ιMulti ℝ 2 ![e 0, e 3])) -
        B (F (ιMulti ℝ 2 ![e 1, e 3])) (G (ιMulti ℝ 2 ![e 0, e 2])) +
        B (F (ιMulti ℝ 2 ![e 2, e 3])) (G (ιMulti ℝ 2 ![e 0, e 1])) := by
  simp only [B.vectorFormInner_two_eq_sum_fin_four e, o.vectorFormHodgeStar_apply_of_even even_two,
    o.hodgeStar_ιMulti_zero_one hkl he, o.hodgeStar_ιMulti_zero_two hkl he,
    o.hodgeStar_ιMulti_zero_three hkl he, o.hodgeStar_ιMulti_one_two hkl he,
    o.hodgeStar_ιMulti_one_three hkl he, o.hodgeStar_ιMulti_two_three hkl he, map_neg]
  ring

/-- *The coefficients of a self-dual form in a positive frame*: for a positively oriented
orthonormal basis {lean}`e` in dimension four and $`\star\omega = \omega`,
$`\omega_{23} = \omega_{01}`, $`\omega_{13} = -\omega_{02}` and $`\omega_{12} = \omega_{03}`, where
$`\omega_{ij} = \omega (e_i \land e_j)`. -/
theorem apply_ιMulti_two_of_vectorFormHodgeStar_eq_self {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V}
    (hω : o.vectorFormHodgeStar hkl ω = ω) :
    ω (ιMulti ℝ 2 ![e 2, e 3]) = ω (ιMulti ℝ 2 ![e 0, e 1]) ∧
      ω (ιMulti ℝ 2 ![e 1, e 3]) = -ω (ιMulti ℝ 2 ![e 0, e 2]) ∧
      ω (ιMulti ℝ 2 ![e 1, e 2]) = ω (ιMulti ℝ 2 ![e 0, e 3]) := by
  have h (x : ⋀[ℝ]^2 E) : ω (o.hodgeStar hkl x) = ω x := by
    rw [← o.vectorFormHodgeStar_apply_of_even even_two hkl, hω]
  refine ⟨?_, ?_, ?_⟩
  · rw [← o.hodgeStar_ιMulti_zero_one hkl he, h]
  · rw [← neg_neg (ιMulti ℝ 2 ![e 1, e 3]), ← o.hodgeStar_ιMulti_zero_two hkl he, map_neg, h]
  · rw [← o.hodgeStar_ιMulti_zero_three hkl he, h]

/-- *The coefficients of an anti-self-dual form in a positive frame*: for a positively oriented
orthonormal basis {lean}`e` in dimension four and $`\star F = -F`, $`F_{23} = -F_{01}`,
$`F_{13} = F_{02}` and $`F_{12} = -F_{03}`, where $`F_{ij} = F (e_i \land e_j)`. -/
theorem apply_ιMulti_two_of_vectorFormHodgeStar_eq_neg {F : ⋀[ℝ]^2 E →ₗ[ℝ] V}
    (hF : o.vectorFormHodgeStar hkl F = -F) :
    F (ιMulti ℝ 2 ![e 2, e 3]) = -F (ιMulti ℝ 2 ![e 0, e 1]) ∧
      F (ιMulti ℝ 2 ![e 1, e 3]) = F (ιMulti ℝ 2 ![e 0, e 2]) ∧
      F (ιMulti ℝ 2 ![e 1, e 2]) = -F (ιMulti ℝ 2 ![e 0, e 3]) := by
  have h (x : ⋀[ℝ]^2 E) : F (o.hodgeStar hkl x) = -F x := by
    rw [← o.vectorFormHodgeStar_apply_of_even even_two hkl, hF, LinearMap.neg_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← o.hodgeStar_ιMulti_zero_one hkl he, h]
  · rw [← neg_neg (ιMulti ℝ 2 ![e 1, e 3]), ← o.hodgeStar_ιMulti_zero_two hkl he, map_neg, h,
      neg_neg]
  · rw [← o.hodgeStar_ιMulti_zero_three hkl he, h]

/-- *The pairing of a self-dual form with itself in a positive frame*: for a positively oriented
orthonormal basis {lean}`e` in dimension four and $`\star\omega = \omega`,
$`\langle\omega, \omega\rangle = 2 (B (\omega_{01}, \omega_{01}) + B (\omega_{02}, \omega_{02}) + B (\omega_{03}, \omega_{03}))`.
-/
theorem vectorFormInner_self_of_vectorFormHodgeStar_eq_self (B : LinearMap.BilinForm ℝ V)
    {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hω : o.vectorFormHodgeStar hkl ω = ω) :
    vectorFormInner B 2 ω ω =
      2 * (B (ω (ιMulti ℝ 2 ![e 0, e 1])) (ω (ιMulti ℝ 2 ![e 0, e 1])) +
        B (ω (ιMulti ℝ 2 ![e 0, e 2])) (ω (ιMulti ℝ 2 ![e 0, e 2])) +
        B (ω (ιMulti ℝ 2 ![e 0, e 3])) (ω (ιMulti ℝ 2 ![e 0, e 3]))) := by
  obtain ⟨h23, h13, h12⟩ := o.apply_ιMulti_two_of_vectorFormHodgeStar_eq_self hkl he hω
  rw [B.vectorFormInner_two_eq_sum_fin_four e, h23, h13, h12]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  ring

end Orientation
