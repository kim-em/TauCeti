/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.NoOppositeCovectors
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convolution.ConeDecay
import TauCeti.Analysis.Distribution.TestFunction.FourierAtom
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Normed.Module.OppositeCones
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of distributions under the wave front condition

Two distributions cannot be multiplied in general: the product $`\delta_0 \cdot \delta_0` has no
meaning. Hörmander's criterion (Hörmander I, Theorem 8.2.10) says that the product of $`S` and $`T`
exists near a point $`x` when no covector $`(x, \xi)` of the wave front set of $`S` is the negative
of a covector $`(x, -\xi)` of the wave front set of $`T`. The reason is the convolution formula
$`(\varphi^2 S T)^\wedge = (\varphi S)^\wedge * (\varphi T)^\wedge` for a cutoff $`\varphi`: the
localized Fourier transform $`\eta \mapsto S(\varphi e_\eta)` decays rapidly away from the
directions of the wave front set of $`S` over the support of $`\varphi`, that of $`T` away from the
directions of $`\operatorname{WF}(T)`, and the condition says that in every direction $`\eta` one of
the two factors $`S(\varphi e_\eta)` and $`T (\varphi e_{-\eta})` decays rapidly.

The wave front condition and its Fourier estimates are developed in
{module}`TauCeti.Analysis.Distribution.WaveFrontSet.Product.NoOppositeCovectors`. This file
constructs the product $`\varphi^2 S T` of the cut-off distributions and glues these into the
product $`S T` on $`\Omega`. Write $`\operatorname{NoOppositeCovectorsOn}(S, T, K)`
({name}`Distribution.NoOppositeCovectorsOn`) when there are no covectors $`(x, \xi)` of
$`\operatorname{WF}(S)` and $`(y, -\xi)` of $`\operatorname{WF}(T)` over points $`x, y \in K`. If
this holds over the support of $`\varphi`, then {forward}`Distribution.cutoffProduct` applied to S,
T, φ and h is the distribution

$`\psi \mapsto \int S(\varphi e_\eta)\, T(\psi \varphi e_{-\eta})\, d\eta`,

with $`e_\eta(x) = \mathbf{e}(-\langle x, \eta \rangle)` and $`\eta \mapsto T(\varphi e_\eta)` the
localized Fourier transform {name}`Distribution.localFourier`. The integral converges absolutely
({name}`Distribution.NoOppositeCovectorsOn.exists_integrable_and_norm_integral_le`), with a bound by
finitely many derivatives of $`\psi`, so that
{forward (full := Distribution.cutoffProduct)}`cutoffProduct` is continuous. The pointwise condition
of Hörmander implies the uniform one on a neighbourhood
({name}`Distribution.exists_mem_nhds_noOppositeCovectorsOn`), and a distribution without wave front
set over $`K` satisfies it against every other distribution
({name}`Distribution.noOppositeCovectorsOn_of_forall_notMem_waveFrontSet_right`), for instance a
smooth function ({name}`Distribution.noOppositeCovectorsOn_of_apply_eq_integral_right`).

The product extends multiplication by smooth functions in either factor: if $`T` coincides near the
support of $`\varphi` with a smooth function $`g`, then $`\varphi^2 S T` is the distribution
$`\psi \mapsto S(\psi \varphi^2 g)`
({forward}`Distribution.cutoffProduct_apply_of_apply_eq_integral_right`), and symmetrically in $`S`
({forward}`Distribution.cutoffProduct_apply_of_apply_eq_integral_left`). Both rest on Fourier
inversion for cut-off distributions,
$`\int \mathcal{F}^-(f)(\eta)\, T(\varphi e_\eta)\, d\eta = T(\varphi f)`
({name}`Distribution.integral_fourierInv_mul_localFourier`). For the point mass, the condition fails
at its point in every positive dimension
({name}`Distribution.not_noOppositeCovectorsOn_delta_delta`), so $`\delta_0 \cdot \delta_0` is not
covered.

The wave front set of the product lies in the sums of the frequencies of the factors. Writing
$`\Sigma_K(S)` for the frequencies of $`\operatorname{WF}(S)` over $`K`, pooled over all points of
$`K`,

$`\operatorname{WF}(\varphi^2 S T) \subseteq \operatorname{supp}(\varphi) \times ((\Sigma_K(S) \cup \{0\}) + (\Sigma_K(T) \cup \{0\}))`,
with $`K = \operatorname{supp}(\varphi)`

({forward}`Distribution.waveFrontSet_cutoffProduct_subset`). This is a cut-off analogue of Hörmander
I, Theorem 8.2.10, and its proof follows Hörmander's; it is not pointwise, since the frequencies of
$`\operatorname{WF}(S)` and $`\operatorname{WF}(T)` added here may come from different points of
$`\operatorname{supp}(\varphi)`. The pointwise bound for the glued product is deduced from it below.

The proof starts from the convolution formula
$`(\chi \varphi^2 S T)^\wedge(\zeta) = \int S(\varphi e_\eta)\, T(\chi \varphi e_{\zeta - \eta})\, d\eta`
({forward}`Distribution.localFourier_cutoffProduct`). Thicken $`\Sigma_K(S)` and $`\Sigma_K(T)` to
open cones $`U_1` and $`U_2`, off which the two factors decay rapidly
({name}`TauCeti.exists_cones_of_notMem_add`). If $`\zeta` lies in a small cone around a frequency
outside the sum, then for each $`\eta` at most one of $`\eta \in U_1` and $`\zeta - \eta \in U_2`
holds, and the decaying factor is evaluated at a frequency comparable to $`\zeta`, so the
convolution decays ({name}`TauCeti.exists_one_add_norm_pow_mul_norm_integral_mul_le`). This rests on
the fact that $`\Sigma_K(S)` and $`\Sigma_K(T)`, together with $`0`, are closed
({name}`Distribution.isClosed_insert_zero_image_snd_waveFrontSet_inter`) cones without opposite
directions, so that their sum is closed
({name}`TauCeti.isClosed_add_of_forall_neg_mem_imp_eq_zero`). The same bound holds with any such
closed cones in place of $`\Sigma_K(S)` and $`\Sigma_K(T)`
({forward}`Distribution.waveFrontSet_cutoffProduct_subset_of_cones`). This is a cut-off analogue,
with one pair of cones over all of $`\operatorname{supp}(\varphi)`, of Brouder, Dang and Hélein,
Theorem 6.1, whose cones are taken at each point.

The cut-off products glue to the product $`S T` on all of $`\Omega`. The key identity moves a
Schwartz multiplier $`a` from one factor to the other,
$`\int S(a \varphi e_\eta)\, T(g e_{-\eta})\, d\eta = \int S(\varphi e_\eta)\, T(a g e_{-\eta})\, d\eta`
({forward}`Distribution.NoOppositeCovectorsOn.integral_localFourier_mul_localFourier_neg_eq`):
writing $`a` as the Fourier integral of $`\mathcal{F}^- a` on both sides gives the same absolutely
convergent double integral. Hence on a test function $`\psi` supported where $`\varphi = 1`, the
value $`(\varphi^2 S T) \psi` is $`\int S(\chi e_\eta)\, T(\psi e_{-\eta})\, d\eta` for any real
cutoff $`\chi` equal to one on $`\operatorname{tsupport}(\psi)` and supported where $`\varphi = 1`
({forward}`Distribution.cutoffProduct_apply_eq_integral`), and so does not depend on $`\varphi`
({forward}`Distribution.cutoffProduct_congr`). If Hörmander's condition holds at every point, the
local products glue ({name}`Distribution.existsUnique_gluing`) to the product
{forward}`Distribution.product` of $`S` and $`T`,
characterized by agreeing with $`\varphi^2 S T` where $`\varphi = 1`
({forward}`Distribution.product_apply_of_eventuallyEq_one`, {forward}`Distribution.eq_product_iff`).

The wave front set of the glued product obeys Hörmander's pointwise bound

$`\operatorname{WF}(S T) \subseteq \{(x, \xi + \eta) \mid \xi \in \Sigma_x(S) \cup \{0\}, \eta \in \Sigma_x(T) \cup \{0\}\}`

({forward}`Distribution.waveFrontSet_product_subset`), where both frequencies now come from the same
point $`x`. Near $`x` the product is a cut-off product $`\varphi^2 S T`, and the cut-off bound
applies with $`\operatorname{supp}(\varphi)` small: the frequencies of $`\operatorname{WF}(S)` over
points near $`x` stay close to the directions of $`\Sigma_x(S)`
({name}`Distribution.eventually_forall_mem_waveFrontSet_imp_mem`), and likewise for $`T`, so a
frequency $`\zeta` off the pointwise sum is also off the sum pooled over a small neighbourhood of
$`x`, by the cone geometry of {name}`TauCeti.exists_cones_of_notMem_add`. In particular the product
is smooth wherever both factors are ({forward}`Distribution.singularSupport_product_subset`).

## Main declarations

* {forward}`Distribution.cutoffProduct` applied to S, T, φ and h: the product $`\varphi^2 S T`, with
  {forward (full := Distribution.cutoffProduct_apply)}`cutoffProduct_apply`.
* {forward}`Distribution.cutoffProduct_add_left`, {forward}`Distribution.cutoffProduct_smul_left`,
  {forward}`Distribution.cutoffProduct_add_right`, {forward}`Distribution.cutoffProduct_smul_right`:
  bilinearity.
* {forward}`Distribution.dsupport_cutoffProduct_subset`: the support lies in
  $`\operatorname{supp}(\varphi) \cap \operatorname{supp}(T)`.
* {forward}`Distribution.cutoffProduct_apply_of_apply_eq_integral_right`,
  {forward}`Distribution.cutoffProduct_apply_of_apply_eq_integral_left`: agreement with
  multiplication by a smooth function.
* {forward}`Distribution.complexPairing_cutoffProduct`,
  {forward}`Distribution.localFourier_cutoffProduct`: the product on complex test functions, and its
  localized Fourier transforms as convolutions.
* {forward}`Distribution.waveFrontSet_cutoffProduct_subset_of_cones`,
  {forward}`Distribution.waveFrontSet_cutoffProduct_subset`: the wave front set of the product.
* {forward}`Distribution.NoOppositeCovectorsOn.integral_localFourier_mul_localFourier_neg_eq`: a
  Schwartz multiplier moves across the product integral.
* {forward}`Distribution.cutoffProduct_apply_eq_integral`,
  {forward}`Distribution.cutoffProduct_congr`: where $`\varphi = 1`, the product $`\varphi^2 S T`
  does not depend on $`\varphi`.
* {forward}`Distribution.product` applied to S, T and h: the product of $`S` and $`T` under
  Hörmander's condition at every point, with
  {forward (full := Distribution.product_apply_of_eventuallyEq_one)}`product_apply_of_eventuallyEq_one`
  and the characterization {forward (full := Distribution.eq_product_iff)}`eq_product_iff`.
* {forward}`Distribution.product_add_left`, {forward}`Distribution.product_smul_left`,
  {forward}`Distribution.product_add_right`, {forward}`Distribution.product_smul_right`:
  bilinearity.
* {forward}`Distribution.cutoffProduct_comm`, {forward}`Distribution.product_comm`: commutativity.
* {forward}`Distribution.dsupport_product_subset`: the support lies in
  $`\operatorname{supp}(S) \cap \operatorname{supp}(T)`.
* {forward}`Distribution.product_apply_of_apply_eq_integral_right`,
  {forward}`Distribution.product_apply_of_apply_eq_integral_left`,
  {forward}`Distribution.ofFun_product`, {forward}`Distribution.product_ofFun`: the product with a
  smooth function is multiplication by that function.
* {forward}`Distribution.smulLeftCLMOfContDiffOn_product`,
  {forward}`Distribution.product_smulLeftCLMOfContDiffOn`: multiplying either factor by a smooth
  function multiplies the product by it, $`(g S) T = g (S T) = S (g T)`.
* {forward}`Distribution.waveFrontSet_product_subset`: Hörmander's pointwise bound for the wave
  front set of the product.
* {forward}`Distribution.singularSupport_product_subset`: the singular support of $`S T` lies in the
  union of the singular supports of $`S` and $`T`.
* {forward}`Distribution.mapCLM_conj_product`: conjugation commutes with the product.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.10 and its proof (the product of distributions and its wave front
  set); the cut-off bounds are non-pointwise analogues, and the bound for the glued product is
  Hörmander's.
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1,
  whose cone form is followed here with one pair of cones over the support of the cutoff.
-/

public section

noncomputable section

open Complex Filter Function Metric Set TopologicalSpace TestFunction MeasureTheory Module
open scoped Distributions Topology FourierTransform ContDiff SchwartzMap Pointwise NNReal
open scoped RealInnerProductSpace

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {S S' T T' : 𝓓'(Ω, ℂ)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The product -/

/-- The integrand $`\eta \mapsto S(\varphi e_\eta)\, T(\psi \varphi e_{-\eta})` of the product
$`\varphi^2 S T` is integrable. -/
private theorem NoOppositeCovectorsOn.integrable_localFourier_mul_localFourier_smulLeftCLM
    {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ)) (ψ : 𝓓(Ω, ℝ)) :
    Integrable fun η ↦
      S.localFourier φ η * T.localFourier (TestFunction.smulLeftCLM _ _ _ ⇑ψ φ) (-η) :=
  h.integrable_localFourier_mul_localFourier (tsupport_smulLeftCLM_subset_right _ φ)

/-- On real test functions $`\psi` supported in a compact set {lean}`K`, the integral
$`\int S(\varphi e_\eta)\, T(\psi \varphi e_{-\eta})\, d\eta` defining $`\varphi^2 S T` is bounded
by finitely many of the seminorms of $`\psi`. -/
private theorem NoOppositeCovectorsOn.exists_norm_integral_le_seminorm {φ : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ (r : ℕ) (C : ℝ≥0), ∀ f : 𝓓_{K}(E, ℝ), ‖∫ η, S.localFourier φ η *
      T.localFourier (TestFunction.smulLeftCLM _ _ _ ⇑(ofSupportedIn hK f) φ) (-η)‖ ≤
        C * (Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) f := by
  obtain ⟨r, C, hC0, hC⟩ := h.exists_integrable_and_norm_integral_le
  obtain ⟨A, hA0, hA⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff r
  refine ⟨r, (C * (2 ^ r * A)).toNNReal, fun f ↦ ?_⟩
  set M := (Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) f
  -- The derivatives of `f` of order at most `r` are bounded by `M`, so those of `f φ` are
  -- bounded by `2 ^ r M A`.
  have hM : ∀ i ≤ r, ∀ y ∈ tsupport φ,
      ‖iteratedFDeriv ℝ i (fun z ↦ ((ofSupportedIn hK f z : ℝ) : ℂ)) y‖ ≤ M := fun i hi y _ ↦ by
    rw [show (fun z ↦ ((ofSupportedIn hK f z : ℝ) : ℂ)) = ofRealLI ∘ f from
        funext fun z ↦ by simp [coe_ofSupportedIn],
      ofRealLI.norm_iteratedFDeriv_comp_left f.contDiff.contDiffAt (mod_cast le_top)]
    exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
      (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 hi))
  have hbound := (hC _ (tsupport_smulLeftCLM_subset_right _ φ) _
    (TestFunction.norm_iteratedFDeriv_smulLeftCLM_le (ofSupportedIn hK f).contDiff φ subset_rfl
      (apply_nonneg _ _) hM hA)).2
  rw [Real.coe_toNNReal _ (by positivity)]
  exact hbound.trans_eq (by ring)

/-- *The product of cut-off distributions* $`\varphi^2 S T`, for distributions {lean}`S` and
{lean}`T` without opposite covectors over the support of the cutoff {lean}`φ` (Hörmander I, Theorem
8.2.10): the distribution

$`\psi \mapsto \int S(\varphi e_\eta)\, T(\psi \varphi e_{-\eta})\, d\eta`,

where $`\eta \mapsto S(\varphi e_\eta)` is the localized Fourier transform. When {lean}`T` is a
smooth function $`g` near the support of {lean}`φ`, it is $`\psi \mapsto S(\psi \varphi^2 g)`, and
symmetrically in {lean}`S`. -/
def cutoffProduct (S T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (h : NoOppositeCovectorsOn S T (tsupport φ)) :
    𝓓'(Ω, ℂ) :=
  let Λ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℂ :=
    { toFun ψ := ∫ η, S.localFourier φ η *
        T.localFourier (TestFunction.smulLeftCLM _ _ _ ⇑ψ φ) (-η)
      map_add' ψ₁ ψ₂ := by
        rw [FunLike.coe_add, TestFunction.smulLeftCLM_add ψ₁.contDiff ψ₂.contDiff]
        simp only [_root_.add_apply, localFourier_add_cutoff, mul_add]
        exact integral_add (h.integrable_localFourier_mul_localFourier_smulLeftCLM ψ₁)
          (h.integrable_localFourier_mul_localFourier_smulLeftCLM ψ₂)
      map_smul' c ψ := by
        rw [FunLike.coe_smul, TestFunction.smulLeftCLM_smul ψ.contDiff c]
        simp only [_root_.smul_apply, ← Complex.coe_smul, localFourier_smul_cutoff,
          RingHom.id_apply, mul_left_comm _ (c : ℂ)]
        exact integral_const_mul _ _ }
  TestFunction.mkCLM ℝ Λ (map_add Λ) (map_smul Λ) fun K hK ↦ by
    obtain ⟨r, C, hC⟩ := h.exists_norm_integral_le_seminorm hK
    -- The seminorm inequality, evaluated at `f`, is `hC f` after unfolding `Λ`.
    exact WithSeminorms.continuous_normedSpace_rng ℂ
      (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) (Λ ∘ₗ (ofSupportedInCLM ℝ hK).toLinearMap)
      ⟨Finset.Iic r, C, fun f ↦ hC f⟩

/-- The value of the product $`\varphi^2 S T` on a test function {lean}`ψ`:
$`\int S(\varphi e_\eta)\, T(\psi \varphi e_{-\eta})\, d\eta`. -/
theorem cutoffProduct_apply (φ : 𝓓(Ω, ℂ)) (h : NoOppositeCovectorsOn S T (tsupport φ))
    (ψ : 𝓓(Ω, ℝ)) :
    S.cutoffProduct T φ h ψ =
      ∫ η, S.localFourier φ η * T.localFourier (TestFunction.smulLeftCLM _ _ _ ⇑ψ φ) (-η) :=
  (rfl)

/-- The product $`\varphi^2 S T` is additive in {lean}`S`. -/
theorem cutoffProduct_add_left {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (h' : NoOppositeCovectorsOn S' T (tsupport φ)) :
    (S + S').cutoffProduct T φ (h.add_left h') =
      S.cutoffProduct T φ h + S'.cutoffProduct T φ h' := by
  ext ψ
  simp only [cutoffProduct_apply, add_apply, localFourier_add, add_mul]
  exact integral_add (h.integrable_localFourier_mul_localFourier_smulLeftCLM ψ)
    (h'.integrable_localFourier_mul_localFourier_smulLeftCLM ψ)

/-- The product $`\varphi^2 S T` is complex-linear in {lean}`S`. -/
theorem cutoffProduct_smul_left {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (c : ℂ) : (c • S).cutoffProduct T φ (h.smul_left c) = c • S.cutoffProduct T φ h := by
  ext ψ
  simp only [cutoffProduct_apply, smul_apply, localFourier_smul, mul_assoc,
    smul_eq_mul]
  exact integral_const_mul _ _

/-- The product $`\varphi^2 S T` is additive in {lean}`T`. -/
theorem cutoffProduct_add_right {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (h' : NoOppositeCovectorsOn S T' (tsupport φ)) :
    S.cutoffProduct (T + T') φ (h.add_right h') =
      S.cutoffProduct T φ h + S.cutoffProduct T' φ h' := by
  ext ψ
  simp only [cutoffProduct_apply, add_apply, localFourier_add, mul_add]
  exact integral_add (h.integrable_localFourier_mul_localFourier_smulLeftCLM ψ)
    (h'.integrable_localFourier_mul_localFourier_smulLeftCLM ψ)

/-- The product $`\varphi^2 S T` is complex-linear in {lean}`T`. -/
theorem cutoffProduct_smul_right {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (c : ℂ) : S.cutoffProduct (c • T) φ (h.smul_right c) = c • S.cutoffProduct T φ h := by
  ext ψ
  simp only [cutoffProduct_apply, smul_apply, localFourier_smul,
    mul_left_comm _ c, smul_eq_mul]
  exact integral_const_mul _ _

/-- *The support of the product.* The product $`\varphi^2 S T` is supported in the support of
{lean}`φ` and in the support of {lean}`T`. -/
theorem dsupport_cutoffProduct_subset {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ)) :
    dsupport (S.cutoffProduct T φ h) ⊆ tsupport φ ∩ dsupport T := by
  have hc : IsClosed (tsupport (φ : E → ℂ) ∩ dsupport T) :=
    (isClosed_tsupport _).inter isClosed_dsupport
  -- A test function supported off this set makes the cutoff `ψ φ` vanish on the support of `T`.
  have hvan : IsVanishingOn (S.cutoffProduct T φ h) (tsupport φ ∩ dsupport T)ᶜ := fun ψ hψ ↦ by
    have hdis : Disjoint (tsupport (TestFunction.smulLeftCLM _ _ _ ⇑ψ φ)) (dsupport T) :=
      disjoint_left.2 fun x hx hxT ↦ by
        have hx' := TestFunction.tsupport_smulLeftCLM_subset _ φ hx
        exact hψ hx'.1 ⟨hx'.2, hxT⟩
    simp [cutoffProduct_apply, localFourier_eq_zero_of_disjoint_dsupport hdis]
  have h' := (hvan.disjoint_dsupport hc.isOpen_compl).subset_compl_left
  rwa [compl_compl] at h'

/-! ### Agreement with multiplication by smooth functions -/

/-- If {lean}`T` coincides with a function {lean}`g` smooth on an open set {lean}`U` containing the
support of {lean}`φ`, then $`\varphi g` is a Schwartz function $`f` and
$`T (\varphi e_{-\eta}) = \mathcal{F}^- f \eta`. -/
private theorem exists_schwartzMap_localFourier_neg_eq_fourierInv {U : Set E} (hU : IsOpen U)
    {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hT : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → T χ = ∫ y, χ y • g y) {φ : 𝓓(Ω, ℂ)}
    (hφU : tsupport φ ⊆ U) :
    ∃ f : 𝓢(E, ℂ), (∀ y, f y = φ y * g y) ∧ ∀ η, T.localFourier φ (-η) = 𝓕⁻ f η := by
  have hfc : HasCompactSupport fun y ↦ φ y * g y := φ.hasCompactSupport.mul_right
  have hfd : ContDiff ℝ ∞ fun y ↦ φ y * g y := by
    simpa [mul_comm] using (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hg
      φ.contDiff.contDiffOn hU hφU
  have hf := hfc.toSchwartzMap_toFun hfd
  refine ⟨hfc.toSchwartzMap hfd, hf, fun η ↦ ?_⟩
  rw [localFourier_eq_fourier (hg.continuousOn.locallyIntegrableOn hU.measurableSet) hT hφU,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, funext hf]

/-- *The product with a smooth function, on the right.* If {lean}`T` coincides with a function
{lean}`g` smooth on an open set {lean}`U` containing the support of {lean}`φ`, then $`\varphi^2 S T`
is the distribution $`\psi \mapsto S(\psi \varphi^2 g)`: the product extends multiplication of
{lean}`S` by smooth functions. -/
theorem cutoffProduct_apply_of_apply_eq_integral_right {U : Set E} (hU : IsOpen U) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) (hT : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → T χ = ∫ y, χ y • g y)
    {φ : 𝓓(Ω, ℂ)} (hφU : tsupport φ ⊆ U) (h : NoOppositeCovectorsOn S T (tsupport φ))
    (ψ : 𝓓(Ω, ℝ)) {χ : 𝓓(Ω, ℂ)} (hχ : ∀ x, χ x = ψ x * φ x ^ 2 * g x) :
    S.cutoffProduct T φ h ψ = S.complexPairing χ := by
  rw [cutoffProduct_apply]
  set φ' := TestFunction.smulLeftCLM _ _ _ ⇑ψ φ
  have hφ'U : tsupport φ' ⊆ U := (tsupport_smulLeftCLM_subset_right _ φ).trans hφU
  -- `ψ φ g` is a Schwartz function `f`, and `T (ψ φ e_(-η)) = 𝓕⁻ f η`.
  obtain ⟨f, hf, hT'⟩ := exists_schwartzMap_localFourier_neg_eq_fourierInv hU hg hT hφ'U
  simp only [hT', mul_comm (S.localFourier φ _)]
  rw [integral_fourierInv_mul_localFourier, cutoffTempered_apply]
  intro x
  rw [hχ, hf]
  simp only [φ', TestFunction.smulLeftCLM_apply_apply ψ.contDiff, Complex.real_smul]
  ring

/-- *The product with a smooth function, on the left.* If {lean}`S` coincides with a function
{lean}`g` smooth on an open set {lean}`U` containing the support of {lean}`φ`, then $`\varphi^2 S T`
is the distribution $`\psi \mapsto T(\psi \varphi^2 g)`: the product extends multiplication of
{lean}`T` by smooth functions. -/
theorem cutoffProduct_apply_of_apply_eq_integral_left {U : Set E} (hU : IsOpen U) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) (hS : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → S χ = ∫ y, χ y • g y)
    {φ : 𝓓(Ω, ℂ)} (hφU : tsupport φ ⊆ U) (h : NoOppositeCovectorsOn S T (tsupport φ))
    (ψ : 𝓓(Ω, ℝ)) {χ : 𝓓(Ω, ℂ)} (hχ : ∀ x, χ x = ψ x * φ x ^ 2 * g x) :
    S.cutoffProduct T φ h ψ = T.complexPairing χ := by
  -- `φ g` is a Schwartz function `f`, and `S (φ e_η) = 𝓕⁻ f (-η)`.
  obtain ⟨f, hf, hS''⟩ := exists_schwartzMap_localFourier_neg_eq_fourierInv hU hg hS hφU
  have hS' (η : E) : S.localFourier φ η = 𝓕⁻ f (-η) := by
    simpa using hS'' (-η)
  simp only [cutoffProduct_apply, hS']
  rw [← integral_neg_eq_self]
  simp only [neg_neg]
  rw [integral_fourierInv_mul_localFourier, cutoffTempered_apply]
  · intro x
    rw [hχ, hf]
    simp only [TestFunction.smulLeftCLM_apply_apply ψ.contDiff, Complex.real_smul]
    ring

/-! ### The localized Fourier transform of the product -/

/-- The product $`\varphi^2 S T` paired with a complex test function {lean}`f`:
$`\int S(\varphi e_\eta)\, T(f \varphi e_{-\eta})\, d\eta`. -/
theorem complexPairing_cutoffProduct {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (f : 𝓓(Ω, ℂ)) :
    (S.cutoffProduct T φ h).complexPairing f = ∫ η, S.localFourier φ η *
      T.localFourier (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff f) (-η) := by
  set f₁ := postcompCLM (𝕜 := ℝ) reCLM f
  set f₂ := postcompCLM (𝕜 := ℝ) imCLM f
  rw [complexPairing_apply, cutoffProduct_apply, cutoffProduct_apply, ← integral_const_mul,
    ← integral_add (h.integrable_localFourier_mul_localFourier
      (tsupport_smulLeftCLM_subset_right _ φ))
      ((h.integrable_localFourier_mul_localFourier
      (tsupport_smulLeftCLM_subset_right _ φ)).const_mul I)]
  congr 1
  ext η
  rw [mul_left_comm I, ← mul_add, ← localFourier_smul_cutoff, ← localFourier_add_cutoff]
  congr 2
  ext x
  rw [_root_.add_apply, _root_.smul_apply, TestFunction.smulLeftCLM_apply_apply f₁.contDiff,
    TestFunction.smulLeftCLM_apply_apply f₂.contDiff]
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', f₁, f₂, postcompCLM_apply,
    Function.comp_apply, reCLM_apply, imCLM_apply, Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← re_add_im (f x)]
  ring

/-- *The localized Fourier transform of the product is a convolution.* For a cutoff {lean}`χ`, the
Fourier transform of $`\chi \varphi^2 S T` is the convolution of the Fourier transforms of
$`\varphi S` and $`\chi \varphi T`:

$`(\chi \varphi^2 S T)^\wedge(\zeta) = \int S(\varphi e_\eta)\, T(\chi \varphi e_{\zeta - \eta})\, d\eta`.
-/
theorem localFourier_cutoffProduct {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (χ : 𝓓(Ω, ℂ)) (ζ : E) :
    (S.cutoffProduct T φ h).localFourier χ ζ = ∫ η, S.localFourier φ η *
      T.localFourier (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff χ) (ζ - η) := by
  rw [localFourier_def, complexPairing_cutoffProduct]
  congr 1
  ext η
  congr 1
  rw [localFourier_def]
  refine (localFourier_eq T _ fun x ↦ ?_).symm
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    TauCeti.fourierAtom_eq_fourierChar]
  rw [show -⟪x, ζ - η⟫ = -⟪x, ζ⟫ + -⟪x, -η⟫ by rw [inner_sub_right, inner_neg_right]; ring,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-! ### The wave front set of the product -/

/-- The product $`\varphi^2 S T` is microlocally smooth at $`(x, \zeta)` whenever
$`\zeta \notin \Gamma_1 + \Gamma_2`, for closed cones $`\Gamma_1 \ni 0` and $`\Gamma_2 \ni 0`
without opposite nonzero vectors containing the frequencies of the wave front sets of {lean}`S` and
{lean}`T` over the support of {lean}`φ`. -/
private theorem isMicrolocallySmoothAt_cutoffProduct_of_notMem_add {φ : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) {Γ₁ Γ₂ : Set E} (h₁ : IsClosed Γ₁)
    (h₂ : IsClosed Γ₂) (h0₁ : (0 : E) ∈ Γ₁) (h0₂ : (0 : E) ∈ Γ₂)
    (hc₁ : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ₁, t • ξ ∈ Γ₁) (hc₂ : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ₂, t • ξ ∈ Γ₂)
    (hopp : ∀ ξ ∈ Γ₁, -ξ ∈ Γ₂ → ξ = 0)
    (hS : ∀ x ∈ tsupport φ, ∀ ξ, (x, ξ) ∈ S.waveFrontSet → ξ ∈ Γ₁)
    (hT : ∀ x ∈ tsupport φ, ∀ ξ, (x, ξ) ∈ T.waveFrontSet → ξ ∈ Γ₂) {x ζ : E} (hx : x ∈ Ω)
    (hζ : ζ ∉ Γ₁ + Γ₂) : (S.cutoffProduct T φ h).IsMicrolocallySmoothAt x ζ := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hcU₁, hcU₂, Γ, hΓ, hζΓ, hΓc, c, hc, hgeom⟩ :=
    TauCeti.exists_cones_of_notMem_add h₁ h₂ h0₁ h0₂ hc₁ hc₂ hopp hζ
  -- A cutoff at `x`, and the localized Fourier transforms of `φ S` and of `χ φ T`.
  obtain ⟨χ, -, hχx⟩ := exists_tsupport_subset_apply_eq (n := ⊤) Filter.univ_mem hx (1 : ℂ)
  set ψ := bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff χ
  have hψ : tsupport ψ ⊆ tsupport φ := by
    simp only [ψ, bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact tsupport_mul_subset_right
  obtain ⟨A, kS, hA⟩ := exists_norm_localFourier_le S φ
  obtain ⟨B, kT, hB⟩ := exists_norm_localFourier_le T ψ
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  have hpow {k k' : ℕ} (hk : k ≤ k') (η : E) : (1 + ‖η‖) ^ k ≤ (1 + ‖η‖) ^ k' :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg η)) hk
  -- They decay off `U₁` and `U₂`, where there is no wave front set.
  have hdS : Disjoint (tsupport φ ×ˢ U₁ᶜ) S.waveFrontSet := disjoint_left.2 fun p hp hwf ↦
    hp.2 (hsub₁ ⟨hS p.1 hp.1 p.2 hwf, (mem_waveFrontSet_iff.1 hwf).2.1⟩)
  have hdT : Disjoint (tsupport ψ ×ˢ U₂ᶜ) T.waveFrontSet := disjoint_left.2 fun p hp hwf ↦
    hp.2 (hsub₂ ⟨hT p.1 (hψ hp.1) p.2 hwf, (mem_waveFrontSet_iff.1 hwf).2.1⟩)
  refine isMicrolocallySmoothAt_iff.2 ⟨χ, by simp [hχx], Γ, hΓ, hζΓ, hΓc, fun M ↦ ?_⟩
  simp_rw [localFourier_cutoffProduct]
  exact TauCeti.exists_one_add_norm_pow_mul_norm_integral_mul_le (k := max kS kT) hA0 hB0
    (fun η ↦ (hA η).trans (mul_le_mul_of_nonneg_left (hpow (le_max_left _ _) η) hA0))
    (fun θ ↦ (hB θ).trans (mul_le_mul_of_nonneg_left (hpow (le_max_right _ _) θ) hB0))
    (fun N ↦ exists_forall_one_add_norm_pow_mul_norm_localFourier_le_of_disjoint
      hU₁.isClosed_compl hcU₁ hdS N)
    (fun N ↦ exists_forall_one_add_norm_pow_mul_norm_localFourier_le_of_disjoint
      hU₂.isClosed_compl hcU₂ hdT N) hc hgeom M

/-- *The wave front set of a cut-off product, for closed cones.* Let {lean}`Γ₁` and {lean}`Γ₂` be
closed sets of frequencies, closed under multiplication by positive reals and without opposite
nonzero vectors, containing the frequencies of the wave front sets of {lean}`S` and of {lean}`T` at
all points of the support of {lean}`φ`. Then the frequencies of the wave front set of
$`\varphi^2 S T` lie in {lean}`(Γ₁ ∪ {0}) + (Γ₂ ∪ {0})`, that is, in {lean}`Γ₁`, in {lean}`Γ₂` or in
$`\Gamma_1 + \Gamma_2`. This is a cut-off analogue, with one pair of cones over the whole support of
{lean}`φ`, of the pointwise cone form in Brouder, Dang and Hélein, Theorem 6.1; the proof follows
that of Hörmander I, Theorem 8.2.10. -/
theorem waveFrontSet_cutoffProduct_subset_of_cones {φ : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) {Γ₁ Γ₂ : Set E} (h₁ : IsClosed Γ₁)
    (h₂ : IsClosed Γ₂) (hc₁ : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ₁, t • ξ ∈ Γ₁)
    (hc₂ : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ₂, t • ξ ∈ Γ₂) (hopp : ∀ ξ ∈ Γ₁, -ξ ∈ Γ₂ → ξ = 0)
    (hS : ∀ x ∈ tsupport φ, ∀ ξ, (x, ξ) ∈ S.waveFrontSet → ξ ∈ Γ₁)
    (hT : ∀ x ∈ tsupport φ, ∀ ξ, (x, ξ) ∈ T.waveFrontSet → ξ ∈ Γ₂) :
    (S.cutoffProduct T φ h).waveFrontSet ⊆ tsupport φ ×ˢ (insert 0 Γ₁ + insert 0 Γ₂) := by
  rintro ⟨x, ζ⟩ hp
  obtain ⟨hx, -, hns⟩ := mem_waveFrontSet_iff.1 hp
  refine ⟨(dsupport_cutoffProduct_subset h (waveFrontSet_subset_dsupport _ hp).1).1,
    by_contra fun hζ ↦ hns ?_⟩
  -- Adjoin `0` to both cones.
  exact isMicrolocallySmoothAt_cutoffProduct_of_notMem_add h
    (insert_eq (0 : E) Γ₁ ▸ isClosed_singleton.union h₁)
    (insert_eq (0 : E) Γ₂ ▸ isClosed_singleton.union h₂) (mem_insert _ _) (mem_insert _ _)
    (TauCeti.forall_smul_mem_insert_zero hc₁) (TauCeti.forall_smul_mem_insert_zero hc₂)
    (TauCeti.forall_neg_mem_insert_zero_imp_eq_zero hopp)
    (fun x hx ξ hwf ↦ mem_insert_of_mem _ (hS x hx ξ hwf))
    (fun x hx ξ hwf ↦ mem_insert_of_mem _ (hT x hx ξ hwf)) hx hζ

/-- *The wave front set of a cut-off product.* If {lean}`S` and {lean}`T` have no opposite covectors
over the support of {lean}`φ`, the wave front set of $`\varphi^2 S T` lies over the support of
{lean}`φ`, with frequencies $`\xi + \eta` where $`\xi` is $`0` or a frequency of
$`\operatorname{WF}(S)` over the support of {lean}`φ`, and $`\eta` is $`0` or a frequency of
$`\operatorname{WF}(T)` over the support of {lean}`φ`. The frequencies $`\xi` and $`\eta` are pooled
over the support of {lean}`φ` and may come from different points, so this is a cut-off,
non-pointwise analogue of Hörmander I, Theorem 8.2.10, proved along the lines of Hörmander's proof.
-/
theorem waveFrontSet_cutoffProduct_subset {φ : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) :
    (S.cutoffProduct T φ h).waveFrontSet ⊆ tsupport φ ×ˢ
      (insert 0 (Prod.snd '' (S.waveFrontSet ∩ tsupport φ ×ˢ univ)) +
        insert 0 (Prod.snd '' (T.waveFrontSet ∩ tsupport φ ×ˢ univ))) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  -- The frequencies of `WF(R)` over the support of `φ` form a cone, and those of `S` and `T` have
  -- no opposite nonzero vectors.
  have hcone (R : 𝓓'(Ω, ℂ)) : ∀ t : ℝ, 0 < t →
      ∀ ξ ∈ Prod.snd '' (R.waveFrontSet ∩ tsupport φ ×ˢ univ),
        t • ξ ∈ Prod.snd '' (R.waveFrontSet ∩ tsupport φ ×ˢ univ) := by
    rintro t ht _ ⟨⟨x, ξ⟩, ⟨hwf, hx, -⟩, rfl⟩
    exact ⟨(x, t • ξ), ⟨(smul_mem_waveFrontSet_iff ht).2 hwf, hx, mem_univ _⟩, rfl⟩
  have hopp : ∀ ξ ∈ Prod.snd '' (S.waveFrontSet ∩ tsupport φ ×ˢ univ),
      -ξ ∈ Prod.snd '' (T.waveFrontSet ∩ tsupport φ ×ˢ univ) → ξ = 0 := by
    rintro _ ⟨⟨x, ξ⟩, ⟨hwf, hx, -⟩, rfl⟩ ⟨⟨y, ξ'⟩, ⟨hwf', hy, -⟩, hξ'eq⟩
    exact (noOppositeCovectorsOn_iff.1 h x hx y hy ξ hwf (by simpa [← hξ'eq] using hwf')).elim
  have hsub := waveFrontSet_cutoffProduct_subset_of_cones h
    (isClosed_insert_zero_image_snd_waveFrontSet_inter hK φ.tsupport_subset S)
    (isClosed_insert_zero_image_snd_waveFrontSet_inter hK φ.tsupport_subset T)
    (TauCeti.forall_smul_mem_insert_zero (hcone S)) (TauCeti.forall_smul_mem_insert_zero (hcone T))
    (TauCeti.forall_neg_mem_insert_zero_imp_eq_zero hopp)
    (fun x hx ξ hwf ↦ mem_insert_of_mem _ ⟨(x, ξ), ⟨hwf, hx, mem_univ _⟩, rfl⟩)
    (fun x hx ξ hwf ↦ mem_insert_of_mem _ ⟨(x, ξ), ⟨hwf, hx, mem_univ _⟩, rfl⟩)
  simpa only [insert_idem] using hsub

/-! ### Independence of the cutoff -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- If {lean}`S` and {lean}`T` have no opposite covectors over the support of
$`\varphi \supseteq \operatorname{supp}(g)`, then $`S(\varphi e_\eta)\, T(g e_{\zeta - \eta})`
decays rapidly in $`\eta` and grows at most polynomially in $`\zeta`. -/
private theorem NoOppositeCovectorsOn.exists_one_add_norm_pow_mul_localFourier_sub_le
    {φ g : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ)) (hg : tsupport g ⊆ tsupport φ)
    (N : ℕ) : ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ζ η : E,
      (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier g (ζ - η)‖) ≤ C * (1 + ‖ζ‖) ^ r := by
  -- `T (g e_(ζ - η))` is `T` applied to the modulated cutoff `(g e_ζ) e_(-η)`, whose derivatives
  -- grow polynomially in `ζ`, and the decay of
  -- `NoOppositeCovectorsOn.exists_forall_one_add_norm_pow_mul_le` is uniform over such cutoffs.
  obtain ⟨r, C, hC0, hC⟩ := h.exists_forall_one_add_norm_pow_mul_le N
  obtain ⟨A, hA0, hA⟩ := exists_forall_norm_iteratedFDeriv_bilinLeftCLM_fourierAtom_le g r
  refine ⟨r, C * A * (2 * Real.pi) ^ r, by positivity, fun ζ η ↦ ?_⟩
  set gζ := bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom ζ) g
  have hgζ : T.localFourier g (ζ - η) = T.localFourier gζ (-η) := by
    rw [localFourier_bilinLeftCLM_fourierAtom, sub_eq_add_neg]
  -- `(1 + 2π ‖ζ‖) ^ r ≤ (2π) ^ r (1 + ‖ζ‖) ^ r`, since `2π ≥ 1`.
  have hpi : (1 + 2 * Real.pi * ‖ζ‖) ^ r ≤ (2 * Real.pi) ^ r * (1 + ‖ζ‖) ^ r := by
    rw [← mul_pow]
    gcongr
    nlinarith [Real.two_le_pi, norm_nonneg ζ]
  rw [hgζ]
  calc (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier gζ (-η)‖)
      ≤ C * (A * (1 + 2 * Real.pi * ‖ζ‖) ^ r) :=
        hC gζ ((tsupport_mul_subset_left (f := (g : E → ℂ))).trans hg) _ (hA ζ) η
    _ ≤ C * (A * ((2 * Real.pi) ^ r * (1 + ‖ζ‖) ^ r)) := by gcongr
    _ = C * A * (2 * Real.pi) ^ r * (1 + ‖ζ‖) ^ r := by ring

/-- The integrand of {forward}`NoOppositeCovectorsOn.integral_localFourier_mul_localFourier_neg_eq`,
as a function of $`(\zeta, \eta)`, is integrable for every Schwartz function {lean}`b`. -/
theorem NoOppositeCovectorsOn.integrable_mul_localFourier_mul_localFourier
    {φ g : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ)) (hg : tsupport g ⊆ tsupport φ)
    (b : 𝓢(E, ℂ)) :
    Integrable (fun p : E × E ↦
      b p.1 * (S.localFourier φ p.2 * T.localFourier g (p.1 - p.2))) (volume.prod volume) := by
  -- The decay of the Schwartz function `b` in `ζ` beats the polynomial growth of
  -- `S (φ e_η) T (g e_(ζ - η))` in `ζ`, which decays rapidly in `η`.
  set d := finrank ℝ E + 1
  obtain ⟨r, C, hC0, hC⟩ := h.exists_one_add_norm_pow_mul_localFourier_sub_le hg d
  set M := 2 ^ (r + d) * (Finset.Iic (r + d, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) b
  have hM (ζ : E) : (1 + ‖ζ‖) ^ (r + d) * ‖b ζ‖ ≤ M := by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r + d, 0)) le_rfl
      le_rfl b ζ
  have hint : Integrable (fun η : E ↦ ((1 + ‖η‖) ^ d)⁻¹) := by
    refine (integrable_one_add_norm (E := E) (r := d) (by simp [d])).congr
      (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hcont : Continuous (fun p : E × E ↦
      b p.1 * (S.localFourier φ p.2 * T.localFourier g (p.1 - p.2))) :=
    (b.continuous.comp continuous_fst).mul (((S.continuous_localFourier φ).comp continuous_snd).mul
      ((T.continuous_localFourier g).comp (continuous_fst.sub continuous_snd)))
  refine ((hint.mul_prod hint).const_mul (M * C)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  obtain ⟨ζ, η⟩ := p
  have h1 : ‖S.localFourier φ η‖ * ‖T.localFourier g (ζ - η)‖ ≤
      C * (1 + ‖ζ‖) ^ r * ((1 + ‖η‖) ^ d)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), mul_comm]
    exact hC ζ η
  have h2 : ‖b ζ‖ * (1 + ‖ζ‖) ^ r ≤ M * ((1 + ‖ζ‖) ^ d)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), mul_assoc, ← pow_add, mul_comm]
    exact hM ζ
  simp only [norm_mul]
  calc ‖b ζ‖ * (‖S.localFourier φ η‖ * ‖T.localFourier g (ζ - η)‖)
      ≤ ‖b ζ‖ * (C * (1 + ‖ζ‖) ^ r * ((1 + ‖η‖) ^ d)⁻¹) := by gcongr
    _ = C * ((1 + ‖η‖) ^ d)⁻¹ * (‖b ζ‖ * (1 + ‖ζ‖) ^ r) := by ring
    _ ≤ C * ((1 + ‖η‖) ^ d)⁻¹ * (M * ((1 + ‖ζ‖) ^ d)⁻¹) := by gcongr
    _ = M * C * (((1 + ‖ζ‖) ^ d)⁻¹ * ((1 + ‖η‖) ^ d)⁻¹) := by ring

/-- *Moving a multiplier across the product integral.* If {lean}`S` and {lean}`T` have no opposite
covectors over the support of {lean}`φ`, {lean}`g` is a cutoff supported in the support of
{lean}`φ`, and {lean}`a` is a Schwartz function, then

$`\int S(a \varphi e_\eta)\, T(g e_{-\eta})\, d\eta = \int S(\varphi e_\eta)\, T(a g e_{-\eta})\, d\eta`.

Both sides are the pairing of $`\varphi S` with $`g T` multiplied by {lean}`a`, formally
$`\int a \varphi g S T`. -/
theorem NoOppositeCovectorsOn.integral_localFourier_mul_localFourier_neg_eq
    {φ g φa ga : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (hg : tsupport g ⊆ tsupport φ) (a : 𝓢(E, ℂ)) (hφa : ∀ x, φa x = a x * φ x)
    (hga : ∀ x, ga x = a x * g x) :
    ∫ η, S.localFourier φa η * T.localFourier g (-η) =
      ∫ η, S.localFourier φ η * T.localFourier ga (-η) := by
  -- Write `a` as the Fourier integral of `𝓕⁻ a` (`integral_fourierInv_mul_localFourier_add`) on
  -- either side and exchange the order of integration.
  set F : E × E → ℂ := fun p ↦
    𝓕⁻ a p.1 * (S.localFourier φ p.2 * T.localFourier g (p.1 - p.2))
  have hF : Integrable F (volume.prod volume) :=
    h.integrable_mul_localFourier_mul_localFourier hg (𝓕⁻ a)
  have hG : Integrable (fun p : E × E ↦ F (p.1, p.1 + p.2)) (volume.prod volume) :=
    ((measurePreserving_prod_add volume volume).integrable_comp hF.aestronglyMeasurable).2 hF
  -- Integrating `F` first in `ζ` gives the right side.
  have hR : ∫ η, S.localFourier φ η * T.localFourier ga (-η) = ∫ η, ∫ ζ, F (ζ, η) := by
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [← integral_fourierInv_mul_localFourier_add T g a hga (-η), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [F, sub_eq_neg_add]
    ring
  -- Integrating `F` first in `η`, after the shift `η = ζ + ν`, gives the left side.
  have hL : ∫ η, S.localFourier φa η * T.localFourier g (-η) = ∫ ζ, ∫ ν, F (ζ, ζ + ν) := by
    rw [integral_integral_swap hG]
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    dsimp only
    rw [← integral_fourierInv_mul_localFourier_add S φ a hφa ν, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [F, sub_add_cancel_left, add_comm ν ζ]
    ring
  rw [hL, hR, ← integral_integral_swap (f := fun ζ η ↦ F (ζ, η)) hF]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  exact integral_add_left_eq_self (μ := volume) (fun η ↦ F (ζ, η)) ζ

/-- *The product $`\varphi^2 S T` where $`\varphi = 1`.* If {lean}`φ` is one on the support of a
real cutoff {lean}`χ`, and {lean}`χ` is one on the support of {lean}`ψ`, then
$`(\varphi^2 S T) \psi = \int S(\chi e_\eta)\, T(\psi e_{-\eta})\, d\eta`. The right side does not
involve {lean}`φ`. -/
theorem cutoffProduct_apply_eq_integral {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    {ψ χ : 𝓓(Ω, ℝ)} (hφχ : ∀ x ∈ tsupport χ, φ x = 1) (hχψ : ∀ x ∈ tsupport ψ, χ x = 1) :
    S.cutoffProduct T φ h ψ = ∫ η, S.localFourier (postcompCLM (𝕜 := ℝ) ofRealCLM χ) η *
      T.localFourier (postcompCLM (𝕜 := ℝ) ofRealCLM ψ) (-η) := by
  have hψχ : tsupport ψ ⊆ tsupport χ := fun x hx ↦
    subset_tsupport _ (by simp [hχψ x hx] : χ x ≠ 0)
  rw [cutoffProduct_apply]
  refine (h.integral_localFourier_mul_localFourier_neg_eq ?_
    (toSchwartzMapCLM ℂ (postcompCLM (𝕜 := ℝ) ofRealCLM χ)) (fun x ↦ ?_) (fun x ↦ ?_)).symm
  · refine (tsupport_postcompCLM_subset _ ψ).trans
      (hψχ.trans fun x hx ↦ subset_tsupport _ ?_)
    simp [hφχ x hx]
  · by_cases hx : x ∈ tsupport χ
    · simp [hφχ x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ tsupport ψ
    · simp [hχψ x hx, hφχ x (hψχ hx), ψ.contDiff]
    · simp [image_eq_zero_of_notMem_tsupport hx, ψ.contDiff]

/-- *Independence of the cutoff.* The products $`\varphi^2 S T` and $`\varphi'^2 S T` agree on a
test function {lean}`ψ` if both cutoffs are one near the support of {lean}`ψ`. -/
theorem cutoffProduct_congr {φ φ' : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (h' : NoOppositeCovectorsOn S T (tsupport φ')) {ψ : 𝓓(Ω, ℝ)}
    (hφ : (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1) (hφ' : (φ' : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1) :
    S.cutoffProduct T φ h ψ = S.cutoffProduct T φ' h' ψ := by
  obtain ⟨χ, -, hχψ, hχ⟩ := ψ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) (hφ.and hφ')
  rw [cutoffProduct_apply_eq_integral h (fun _ hx ↦ (subset_of_mem_nhdsSet hχ hx).1)
      hχψ.self_of_nhdsSet,
    cutoffProduct_apply_eq_integral h' (fun _ hx ↦ (subset_of_mem_nhdsSet hχ hx).2)
      hχψ.self_of_nhdsSet]

/-- *The cut-off product is commutative.* -/
theorem cutoffProduct_comm {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ)) :
    T.cutoffProduct S φ h.symm = S.cutoffProduct T φ h := by
  ext ψ
  -- Moving the multiplier `ψ` from the second cutoff to the first, and substituting `η ↦ -η`,
  -- exchanges the two factors.
  have hψφ (x : E) : TestFunction.smulLeftCLM _ _ _ ⇑ψ φ x =
      toSchwartzMapCLM ℂ (postcompCLM (𝕜 := ℝ) ofRealCLM ψ) x * φ x := by
    simp [ψ.contDiff]
  rw [cutoffProduct_apply, cutoffProduct_apply,
    ← h.integral_localFourier_mul_localFourier_neg_eq subset_rfl _ hψφ hψφ, ← integral_neg_eq_self]
  simp only [neg_neg, mul_comm]

/-! ### The product -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Near a point satisfying Hörmander's condition there is a cutoff equal to one on an open
neighbourhood of the point, over whose support {lean}`S` and {lean}`T` have no opposite covectors.
-/
private theorem exists_eqOn_one_noOppositeCovectorsOn {x : E} (hx : x ∈ Ω)
    (h : NoOppositeCovectorsOn S T {x}) :
    ∃ (U : Opens E) (φ : 𝓓(Ω, ℂ)), x ∈ U ∧ U ≤ Ω ∧ EqOn φ 1 U ∧
      NoOppositeCovectorsOn S T (tsupport φ) := by
  obtain ⟨W, hW, hWc⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 h)
  obtain ⟨φ, V, hV, hxV, hφV, hφW⟩ := exists_eqOn_one_tsupport_subset (𝕜 := ℂ) hW hx
  exact ⟨⟨V ∩ Ω, hV.inter Ω.isOpen⟩, φ, ⟨hxV, hx⟩, fun y hy ↦ hy.2, hφV.mono inter_subset_left,
    hWc.mono hφW⟩

/-- The cutoff products $`\varphi^2 S T` glue to a distribution which agrees with $`\varphi^2 S T`
on the test functions $`\psi` such that $`\varphi = 1` near the support of $`\psi`. -/
private theorem exists_forall_apply_eq_cutoffProduct (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    ∃ P : 𝓓'(Ω, ℂ), ∀ ⦃φ : 𝓓(Ω, ℂ)⦄ (hφ : NoOppositeCovectorsOn S T (tsupport φ))
      ⦃ψ : 𝓓(Ω, ℝ)⦄, (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1 → P ψ = S.cutoffProduct T φ hφ ψ := by
  choose U φ hxU hUΩ hφ1 hφc using fun x : Ω ↦
    exists_eqOn_one_noOppositeCovectorsOn x.property (h x)
  have hcov : ⨆ x, U x = Ω := le_antisymm (iSup_le hUΩ) fun y hy ↦ by
    rw [← SetLike.mem_coe, Opens.coe_iSup, mem_iUnion]
    exact ⟨⟨y, hy⟩, hxU _⟩
  -- The local products `φ_x² S T` agree on overlaps by independence of the cutoff.
  obtain ⟨P, hP, -⟩ := existsUnique_gluing (T := fun x ↦
    (ContinuousLinearMap.toUniformConvergenceCLM _ ℂ _).symm (S.cutoffProduct T (φ x) (hφc x)) ∘L
      (monoCLM ℝ : 𝓓(U x, ℝ) →L[ℝ] 𝓓(Ω, ℝ))) hcov fun x y ψ ↦ by
    have hmono (z : Ω) (hz : U x ⊓ U y ≤ U z) :
        (monoCLM ℝ (monoCLM ℝ ψ : 𝓓(U z, ℝ)) : 𝓓(Ω, ℝ)) = monoCLM ℝ ψ :=
      TestFunction.ext fun t ↦ by simp [hz, hUΩ z, hz.trans (hUΩ z)]
    have hsupp : tsupport (monoCLM ℝ ψ : 𝓓(Ω, ℝ)) ⊆ (U x : Set E) ∩ U y := by
      simpa [(inf_le_left : U x ⊓ U y ≤ U x).trans (hUΩ x)] using ψ.tsupport_subset
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toUniformConvergenceCLM_symm_apply,
      ContinuousLinearMap.toUniformConvergenceCLM_symm_apply, hmono x inf_le_left,
      hmono y inf_le_right]
    exact cutoffProduct_congr _ _
      ((hφ1 x).eventuallyEq_of_mem ((U x).isOpen.mem_nhdsSet.2 (hsupp.trans inter_subset_left)))
      ((hφ1 y).eventuallyEq_of_mem ((U y).isOpen.mem_nhdsSet.2 (hsupp.trans inter_subset_right)))
  set P' : 𝓓'(Ω, ℂ) := ContinuousLinearMap.toUniformConvergenceCLM _ ℂ _ P
  have hPx (x : Ω) (ψ : 𝓓(Ω, ℝ)) (hψ : tsupport ψ ⊆ U x) :
      P' ψ = S.cutoffProduct T (φ x) (hφc x) ψ := by
    obtain ⟨ψ', rfl⟩ := exists_monoCLM_eq_of_tsupport_subset ℝ (hUΩ x) hψ
    simpa [P'] using DFunLike.congr_fun (hP x) ψ'
  -- On an open set where `φ = 1`, the glued distribution is `φ² S T` near every point.
  refine ⟨P', fun φ' hφ' ψ hφ'ψ ↦ ?_⟩
  obtain ⟨V, hV, hψV, hφ'V⟩ := mem_nhdsSet_iff_exists.1 hφ'ψ
  have hvan : IsVanishingOn (P' - S.cutoffProduct T φ' hφ') V :=
    isVanishingOn_of_forall_inter _ (fun x ↦ (U x).isOpen) hxU hV fun x χ hχ ↦ by
      have hm : (U x : Set E) ∩ V ∈ 𝓝ˢ (tsupport χ) := ((U x).isOpen.inter hV).mem_nhdsSet.2 hχ
      rw [sub_apply, hPx x χ (hχ.trans inter_subset_left),
        cutoffProduct_congr (hφc x) hφ' (((hφ1 x).mono inter_subset_left).eventuallyEq_of_mem hm)
          (Filter.mem_of_superset hm fun y hy ↦ hφ'V hy.2), sub_self]
  rw [← sub_eq_zero, ← sub_apply]
  exact hvan ψ hψV

/-- *The product of distributions* (Hörmander I, Theorem 8.2.10). If at every point $`x` no covector
$`(x, \xi)` of the wave front set of {lean}`S` is opposite to a covector $`(x, -\xi)` of the wave
front set of {lean}`T`, the product $`S T` is the distribution which agrees with the cut-off product
$`\varphi^2 S T` on the test functions $`\psi` such that $`\varphi = 1` near the support of $`\psi`,
for every cutoff $`\varphi` over whose support {lean}`S` and {lean}`T` have no opposite covectors
({forward}`Distribution.product_apply_of_eventuallyEq_one`). It is characterized by this property
({forward}`Distribution.eq_product_iff`), and it extends multiplication by smooth functions in
either factor. -/
def product (S T : 𝓓'(Ω, ℂ)) (h : ∀ x, NoOppositeCovectorsOn S T {x}) : 𝓓'(Ω, ℂ) :=
  (exists_forall_apply_eq_cutoffProduct h).choose

/-- *The product agrees with the cut-off products.* On a test function {lean}`ψ` such that
$`\varphi = 1` near the support of {lean}`ψ`, the product $`S T` is $`(\varphi^2 S T) \psi`. -/
theorem product_apply_of_eventuallyEq_one (h : ∀ x, NoOppositeCovectorsOn S T {x})
    {φ : 𝓓(Ω, ℂ)} (hφ : NoOppositeCovectorsOn S T (tsupport φ)) {ψ : 𝓓(Ω, ℝ)}
    (hφψ : (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1) :
    S.product T h ψ = S.cutoffProduct T φ hφ ψ :=
  (exists_forall_apply_eq_cutoffProduct h).choose_spec hφ hφψ

/-- *Characterization of the product.* A distribution {lean}`P` is the product $`S T` exactly when
every point $`x \in \Omega` has an open neighbourhood $`U` and a cutoff $`\varphi` equal to one on
$`U`, over whose support {lean}`S` and {lean}`T` have no opposite covectors, such that {lean}`P`
agrees with $`\varphi^2 S T` on the test functions supported in $`U`. -/
theorem eq_product_iff (h : ∀ x, NoOppositeCovectorsOn S T {x}) {P : 𝓓'(Ω, ℂ)} :
    P = S.product T h ↔ ∀ x ∈ Ω, ∃ (φ : 𝓓(Ω, ℂ)) (hφ : NoOppositeCovectorsOn S T (tsupport φ))
      (U : Set E), IsOpen U ∧ x ∈ U ∧ EqOn φ 1 U ∧
        ∀ ψ : 𝓓(Ω, ℝ), tsupport ψ ⊆ U → P ψ = S.cutoffProduct T φ hφ ψ := by
  refine ⟨fun hP x hx ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨U, φ, hxU, -, hφU, hφ⟩ := exists_eqOn_one_noOppositeCovectorsOn hx (h x)
    exact ⟨φ, hφ, U, U.isOpen, hxU, hφU, fun ψ hψ ↦ hP ▸ product_apply_of_eventuallyEq_one h hφ
      (hφU.eventuallyEq_of_mem (U.isOpen.mem_nhdsSet.2 hψ))⟩
  · have hzero := AddMonoidHom.eq_zero_of_locally_vanishing
      (AddMonoidHom.ofClass P - AddMonoidHom.ofClass (S.product T h)) fun x hx ↦ by
        obtain ⟨φ, hφ, U, hU, hxU, hφU, hPU⟩ := hP x hx
        refine ⟨U, hU, hxU, fun ψ hψ ↦ ?_⟩
        simp [hPU ψ hψ, product_apply_of_eventuallyEq_one h hφ
          (hφU.eventuallyEq_of_mem (hU.mem_nhdsSet.2 hψ))]
    ext ψ
    simpa [sub_eq_zero] using DFunLike.congr_fun hzero ψ

/-- A distribution {lean}`P` is the product $`S T` if every cutoff $`\varphi` over whose support the
pairs $`(S_1, T_1)` and $`(S_2, T_2)` have no opposite covectors is a cutoff for {lean}`S` and
{lean}`T` such that {lean}`P` agrees with $`\varphi^2 S T` on the test functions $`\psi` with
$`\varphi = 1` near the support of $`\psi`. -/
private theorem eq_product_of_forall_cutoffProduct {S₁ T₁ S₂ T₂ : 𝓓'(Ω, ℂ)}
    (h₁ : ∀ x, NoOppositeCovectorsOn S₁ T₁ {x}) (h₂ : ∀ x, NoOppositeCovectorsOn S₂ T₂ {x})
    (h : ∀ x, NoOppositeCovectorsOn S T {x}) {P : 𝓓'(Ω, ℂ)}
    (hP : ∀ ⦃φ : 𝓓(Ω, ℂ)⦄, NoOppositeCovectorsOn S₁ T₁ (tsupport φ) →
      NoOppositeCovectorsOn S₂ T₂ (tsupport φ) → ∃ hφ : NoOppositeCovectorsOn S T (tsupport φ),
        ∀ ⦃ψ : 𝓓(Ω, ℝ)⦄, (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1 → P ψ = S.cutoffProduct T φ hφ ψ) :
    P = S.product T h := by
  refine (eq_product_iff h).2 fun x hx ↦ ?_
  obtain ⟨W₁, hW₁, hWc₁⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h₁ x))
  obtain ⟨W₂, hW₂, hWc₂⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h₂ x))
  obtain ⟨φ, U, hU, hxU, hφU, hφW⟩ := exists_eqOn_one_tsupport_subset (𝕜 := ℂ)
    (inter_mem hW₁ hW₂) hx
  obtain ⟨hφ, hPφ⟩ := hP (hWc₁.mono (hφW.trans inter_subset_left))
    (hWc₂.mono (hφW.trans inter_subset_right))
  exact ⟨φ, hφ, U, hU, hxU, hφU, fun ψ hψ ↦ hPφ (hφU.eventuallyEq_of_mem (hU.mem_nhdsSet.2 hψ))⟩

/-- The product is additive in the first factor. -/
theorem product_add_left (h : ∀ x, NoOppositeCovectorsOn S T {x})
    (h' : ∀ x, NoOppositeCovectorsOn S' T {x}) :
    (S + S').product T (fun x ↦ (h x).add_left (h' x)) = S.product T h + S'.product T h' := by
  refine (eq_product_of_forall_cutoffProduct h h' _ fun φ hφ hφ' ↦
    ⟨hφ.add_left hφ', fun ψ hφψ ↦ ?_⟩).symm
  rw [add_apply, product_apply_of_eventuallyEq_one h hφ hφψ,
    product_apply_of_eventuallyEq_one h' hφ' hφψ, cutoffProduct_add_left hφ hφ', add_apply]

/-- The product is additive in the second factor. -/
theorem product_add_right (h : ∀ x, NoOppositeCovectorsOn S T {x})
    (h' : ∀ x, NoOppositeCovectorsOn S T' {x}) :
    S.product (T + T') (fun x ↦ (h x).add_right (h' x)) = S.product T h + S.product T' h' := by
  refine (eq_product_of_forall_cutoffProduct h h' _ fun φ hφ hφ' ↦
    ⟨hφ.add_right hφ', fun ψ hφψ ↦ ?_⟩).symm
  rw [add_apply, product_apply_of_eventuallyEq_one h hφ hφψ,
    product_apply_of_eventuallyEq_one h' hφ' hφψ, cutoffProduct_add_right hφ hφ', add_apply]

/-- The product is complex-linear in the first factor. -/
theorem product_smul_left (h : ∀ x, NoOppositeCovectorsOn S T {x}) (c : ℂ) :
    (c • S).product T (fun x ↦ (h x).smul_left c) = c • S.product T h := by
  refine (eq_product_of_forall_cutoffProduct h h _ fun φ hφ _ ↦
    ⟨hφ.smul_left c, fun ψ hφψ ↦ ?_⟩).symm
  rw [smul_apply, product_apply_of_eventuallyEq_one h hφ hφψ, cutoffProduct_smul_left hφ c,
    smul_apply]

/-- The product is complex-linear in the second factor. -/
theorem product_smul_right (h : ∀ x, NoOppositeCovectorsOn S T {x}) (c : ℂ) :
    S.product (c • T) (fun x ↦ (h x).smul_right c) = c • S.product T h := by
  refine (eq_product_of_forall_cutoffProduct h h _ fun φ hφ _ ↦
    ⟨hφ.smul_right c, fun ψ hφψ ↦ ?_⟩).symm
  rw [smul_apply, product_apply_of_eventuallyEq_one h hφ hφψ, cutoffProduct_smul_right hφ c,
    smul_apply]

/-- *The product is commutative.* -/
theorem product_comm (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    T.product S (fun x ↦ (h x).symm) = S.product T h :=
  eq_product_of_forall_cutoffProduct h h h fun _ hφ _ ↦ ⟨hφ, fun _ hφψ ↦ by
    rw [product_apply_of_eventuallyEq_one _ hφ.symm hφψ, cutoffProduct_comm]⟩

/-- If the products $`\varphi^2 S T` vanish on $`U \cap W` for every cutoff $`\varphi` equal to one
on an open set $`U`, then the product $`S T` vanishes on {lean}`W`. -/
private theorem isVanishingOn_product (h : ∀ x, NoOppositeCovectorsOn S T {x}) {W : Set E}
    (hW : IsOpen W)
    (hloc : ∀ ⦃φ : 𝓓(Ω, ℂ)⦄ (hφ : NoOppositeCovectorsOn S T (tsupport φ)) ⦃U : Set E⦄,
      IsOpen U → EqOn φ 1 U → IsVanishingOn (S.cutoffProduct T φ hφ) (U ∩ W)) :
    IsVanishingOn (S.product T h) W := by
  choose U φ hxU _ hφ1 hφc using fun x : Ω ↦
    exists_eqOn_one_noOppositeCovectorsOn x.property (h x)
  refine isVanishingOn_of_forall_inter _ (fun x ↦ (U x).isOpen) hxU hW fun x χ hχ ↦ ?_
  rw [product_apply_of_eventuallyEq_one h (hφc x) (((hφ1 x).mono
    inter_subset_left).eventuallyEq_of_mem (((U x).isOpen.inter hW).mem_nhdsSet.2 hχ))]
  exact hloc (hφc x) (U x).isOpen (hφ1 x) χ hχ

/-- *The support of the product.* The product $`S T` is supported in the intersection of the
supports of {lean}`S` and {lean}`T`. -/
theorem dsupport_product_subset (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    dsupport (S.product T h) ⊆ dsupport S ∩ dsupport T := by
  -- Off the support of `S`, `φ² S T` is `∫ S (χ e_η) T (ψ e_(-η)) dη` with `χ` supported off the
  -- support of `S`, where `S (χ e_η) = 0`.
  have hS : IsVanishingOn (S.product T h) (dsupport S)ᶜ :=
    isVanishingOn_product h isClosed_dsupport.isOpen_compl fun φ hφ U hU hφU ψ hψ ↦ by
      obtain ⟨χ, -, hχψ, hχU⟩ := ψ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
        ((hU.inter isClosed_dsupport.isOpen_compl).mem_nhdsSet.2 hψ)
      have hχ := subset_of_mem_nhdsSet hχU
      have hdis : Disjoint (tsupport (postcompCLM (𝕜 := ℝ) ofRealCLM χ)) (dsupport S) :=
        disjoint_compl_left.mono_left ((tsupport_postcompCLM_subset _ _).trans
          (hχ.trans inter_subset_right))
      rw [cutoffProduct_apply_eq_integral hφ (fun x hx ↦ hφU (hχ hx).1) fun x hx ↦
        hχψ.self_of_nhdsSet x hx]
      simp [localFourier_eq_zero_of_disjoint_dsupport hdis]
  have hT : IsVanishingOn (S.product T h) (dsupport T)ᶜ :=
    isVanishingOn_product h isClosed_dsupport.isOpen_compl fun φ hφ U _ _ ψ hψ ↦
      map_eq_zero_of_disjoint_dsupport _ ((disjoint_compl_left.mono_left
        (hψ.trans inter_subset_right)).mono_right ((dsupport_cutoffProduct_subset hφ).trans
          inter_subset_right))
  refine subset_inter ?_ ?_
  · simpa using (hS.disjoint_dsupport isClosed_dsupport.isOpen_compl).subset_compl_left
  · simpa using (hT.disjoint_dsupport isClosed_dsupport.isOpen_compl).subset_compl_left

/-- *The product with a smooth function, on the right.* If {lean}`T` coincides with a function
{lean}`g` smooth on an open set {lean}`U`, then on the test functions {lean}`ψ` supported in
{lean}`U` the product $`S T` is $`S(\psi g)`. -/
theorem product_apply_of_apply_eq_integral_right (h : ∀ x, NoOppositeCovectorsOn S T {x})
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hT : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → T χ = ∫ y, χ y • g y) {ψ : 𝓓(Ω, ℝ)}
    (hψU : tsupport ψ ⊆ U) {χ : 𝓓(Ω, ℂ)} (hχ : ∀ x, χ x = ψ x * g x) :
    S.product T h ψ = S.complexPairing χ := by
  obtain ⟨φ, hφ1, hφU⟩ := exists_eventually_eq_one_tsupport_subset (𝕜 := ℂ)
    ψ.hasCompactSupport.isCompact (hU.mem_nhdsSet.2 hψU) ψ.tsupport_subset
  have hφ : NoOppositeCovectorsOn S T (tsupport φ) :=
    noOppositeCovectorsOn_of_apply_eq_integral_right hU hg hT hφU
  rw [product_apply_of_eventuallyEq_one h hφ hφ1,
    cutoffProduct_apply_of_apply_eq_integral_right hU hg hT hφU hφ ψ
      fun x ↦ ?_]
  by_cases hx : x ∈ tsupport ψ
  · simp [hχ, hφ1.self_of_nhdsSet x hx]
  · simp [hχ, image_eq_zero_of_notMem_tsupport hx]

/-- *The product with a smooth function, on the left.* If {lean}`S` coincides with a function
{lean}`g` smooth on an open set {lean}`U`, then on the test functions {lean}`ψ` supported in
{lean}`U` the product $`S T` is $`T(\psi g)`. -/
theorem product_apply_of_apply_eq_integral_left (h : ∀ x, NoOppositeCovectorsOn S T {x})
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hS : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → S χ = ∫ y, χ y • g y) {ψ : 𝓓(Ω, ℝ)}
    (hψU : tsupport ψ ⊆ U) {χ : 𝓓(Ω, ℂ)} (hχ : ∀ x, χ x = ψ x * g x) :
    S.product T h ψ = T.complexPairing χ := by
  obtain ⟨φ, hφ1, hφU⟩ := exists_eventually_eq_one_tsupport_subset (𝕜 := ℂ)
    ψ.hasCompactSupport.isCompact (hU.mem_nhdsSet.2 hψU) ψ.tsupport_subset
  have hφ : NoOppositeCovectorsOn S T (tsupport φ) :=
    noOppositeCovectorsOn_of_apply_eq_integral_left hU hg hS hφU
  rw [product_apply_of_eventuallyEq_one h hφ hφ1,
    cutoffProduct_apply_of_apply_eq_integral_left hU hg hS hφU hφ ψ
      fun x ↦ ?_]
  by_cases hx : x ∈ tsupport ψ
  · simp [hχ, hφ1.self_of_nhdsSet x hx]
  · simp [hχ, image_eq_zero_of_notMem_tsupport hx]

/-- *The product with a smooth function, on the left, in closed form.* The product of the function
{lean}`g`, real and smooth on {lean}`Ω`, with a distribution {lean}`T` is the multiple $`g T` of
{lean}`T`. -/
theorem ofFun_product {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (h : ∀ x, NoOppositeCovectorsOn (ofFun Ω (fun y ↦ (g y : ℂ)) volume ⊤) T {x}) :
    (ofFun Ω (fun y ↦ (g y : ℂ)) volume ⊤).product T h = smulLeftCLMOfContDiffOn hg T := by
  have hgc : ContDiffOn ℝ ∞ (fun y ↦ (g y : ℂ)) Ω := ofRealCLM.contDiff.comp_contDiffOn hg
  ext ψ
  rw [product_apply_of_apply_eq_integral_left h Ω.isOpen hgc
      (fun χ _ ↦ ofFun_apply (hgc.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet))
      ψ.tsupport_subset (χ := postcompCLM (𝕜 := ℝ) ofRealCLM
        (TestFunction.smulLeftCLMOfContDiffOn hg ψ))
        fun x ↦ by simp [TestFunction.smulLeftCLMOfContDiffOn_apply, mul_comm],
    complexPairing_postcompCLM_ofRealCLM, smulLeftCLMOfContDiffOn_apply]

/-- *The product with a smooth function, on the right, in closed form.* The product of a
distribution {lean}`T` with the function {lean}`g`, real and smooth on {lean}`Ω`, is the multiple
$`g T` of {lean}`T`. -/
theorem product_ofFun {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (h : ∀ x, NoOppositeCovectorsOn T (ofFun Ω (fun y ↦ (g y : ℂ)) volume ⊤) {x}) :
    T.product (ofFun Ω (fun y ↦ (g y : ℂ)) volume ⊤) h = smulLeftCLMOfContDiffOn hg T := by
  rw [← product_comm h, ofFun_product hg]

/-- *The product with a multiple.* Multiplying the first factor by a function {lean}`g`, real and
smooth on {lean}`Ω`, multiplies the product by {lean}`g`: $`(g S) T = g (S T)`. -/
theorem smulLeftCLMOfContDiffOn_product {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    (smulLeftCLMOfContDiffOn hg S).product T (fun x ↦ (h x).smulLeftCLMOfContDiffOn_left hg) =
      smulLeftCLMOfContDiffOn hg (S.product T h) := by
  -- Near each point the cut-off products differ by moving the multiplier `g` from `S` to the test
  -- function (`NoOppositeCovectorsOn.integral_localFourier_mul_localFourier_neg_eq`).
  refine ((eq_product_iff _).2 fun x hx ↦ ?_).symm
  obtain ⟨φ, hφ, U, hU, hxU, hφU, hPU⟩ := (eq_product_iff h).1 rfl x hx
  refine ⟨φ, hφ.smulLeftCLMOfContDiffOn_left hg, U, hU, hxU, hφU, fun ψ hψ ↦ ?_⟩
  -- A Schwartz function `a`, equal to `g` on the support of `φ`, carries `g` across the product.
  obtain ⟨χ, -, hχ1, -⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) univ_mem
  set a : 𝓢(E, ℂ) := toSchwartzMapCLM ℂ
    (TestFunction.smulLeftCLMOfContDiffOn hg (postcompCLM (𝕜 := ℝ) ofRealCLM χ))
  have ha (y : E) (hy : φ y ≠ 0) : a y = g y := by
    simp [a, toSchwartzMapCLM_apply, TestFunction.smulLeftCLMOfContDiffOn_apply,
      hχ1.self_of_nhdsSet y (subset_tsupport _ hy)]
  have hgψ : tsupport (TestFunction.smulLeftCLMOfContDiffOn hg ψ : E → ℝ) ⊆ U :=
    (tsupport_smulLeftCLMOfContDiffOn_subset hg ψ).trans (inter_subset_right.trans hψ)
  rw [smulLeftCLMOfContDiffOn_apply, hPU _ hgψ, cutoffProduct_apply, cutoffProduct_apply]
  simp only [localFourier_smulLeftCLMOfContDiffOn]
  refine (hφ.integral_localFourier_mul_localFourier_neg_eq
    (tsupport_smulLeftCLM_subset_right _ φ) a (fun y ↦ ?_) (fun y ↦ ?_)).symm
  · by_cases hy : φ y = 0
    · simp [TestFunction.smulLeftCLMOfContDiffOn_apply, hy]
    · simp [TestFunction.smulLeftCLMOfContDiffOn_apply, ha y hy, Complex.real_smul]
  · by_cases hy : φ y = 0
    · simp [hy, ψ.contDiff, (TestFunction.smulLeftCLMOfContDiffOn hg ψ).contDiff]
    · simp [TestFunction.smulLeftCLMOfContDiffOn_apply, ha y hy, Complex.real_smul, mul_assoc,
        ψ.contDiff, (TestFunction.smulLeftCLMOfContDiffOn hg ψ).contDiff]

/-- *The product with a multiple, on the right.* Multiplying the second factor by a function
{lean}`g`, real and smooth on {lean}`Ω`, multiplies the product by {lean}`g`: $`S (g T) = g (S T)`.
-/
theorem product_smulLeftCLMOfContDiffOn {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    S.product (smulLeftCLMOfContDiffOn hg T) (fun x ↦ (h x).smulLeftCLMOfContDiffOn_right hg) =
      smulLeftCLMOfContDiffOn hg (S.product T h) := by
  rw [← product_comm, smulLeftCLMOfContDiffOn_product hg fun x ↦ (h x).symm, product_comm]

/-! ### The wave front set of the product -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- If {lean}`ζ` is not a sum $`\xi + \eta` with $`\xi` either $`0` or a frequency of
$`\operatorname{WF}(S)` at {lean}`x`, and $`\eta` either $`0` or a frequency of
$`\operatorname{WF}(T)` at {lean}`x`, and {lean}`S` and {lean}`T` have no opposite covectors at
{lean}`x`, then the same holds with the frequencies of $`\operatorname{WF}(S)` and
$`\operatorname{WF}(T)` pooled over a neighbourhood of {lean}`x`. -/
private theorem exists_mem_nhds_notMem_add {x ζ : E} (hx : x ∈ Ω)
    (h : NoOppositeCovectorsOn S T {x})
    (hζ : ζ ∉ insert 0 {ξ | (x, ξ) ∈ S.waveFrontSet} + insert 0 {η | (x, η) ∈ T.waveFrontSet}) :
    ∃ V ∈ 𝓝 x, ζ ∉ insert 0 (Prod.snd '' (S.waveFrontSet ∩ V ×ˢ univ)) +
      insert 0 (Prod.snd '' (T.waveFrontSet ∩ V ×ˢ univ)) := by
  -- The frequencies at `x`, with `0`, form closed cones without opposite nonzero vectors.
  have hfib (R : 𝓓'(Ω, ℂ)) :
      Prod.snd '' (R.waveFrontSet ∩ {x} ×ˢ univ) = {ξ | (x, ξ) ∈ R.waveFrontSet} := by
    ext ξ
    simp
  have hcl (R : 𝓓'(Ω, ℂ)) : IsClosed (insert 0 {ξ | (x, ξ) ∈ R.waveFrontSet}) := by
    simpa [hfib R] using isClosed_insert_zero_image_snd_waveFrontSet_inter isCompact_singleton
      (singleton_subset_iff.2 hx) R
  have hcone (R : 𝓓'(Ω, ℂ)) : ∀ t : ℝ, 0 < t → ∀ ξ ∈ insert 0 {ξ | (x, ξ) ∈ R.waveFrontSet},
      t • ξ ∈ insert 0 {ξ | (x, ξ) ∈ R.waveFrontSet} :=
    TauCeti.forall_smul_mem_insert_zero fun t ht ξ hξ ↦ (smul_mem_waveFrontSet_iff ht).2 hξ
  have hopp := TauCeti.forall_neg_mem_insert_zero_imp_eq_zero (Γ₁ := {ξ | (x, ξ) ∈ S.waveFrontSet})
    (Γ₂ := {ξ | (x, ξ) ∈ T.waveFrontSet})
    fun ξ hξ hξ' ↦ (noOppositeCovectorsOn_singleton_iff.1 h ξ hξ hξ').elim
  obtain ⟨U₁, U₂, hU₁, hU₂, hΓU₁, hΓU₂, hcU₁, hcU₂, Γ, -, hζΓ, -, c, hc, hgeom⟩ :=
    TauCeti.exists_cones_of_notMem_add (hcl S) (hcl T) (mem_insert _ _) (mem_insert _ _)
      (hcone S) (hcone T) hopp hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact hζ ⟨0, mem_insert _ _, 0, mem_insert _ _, add_zero 0⟩
  -- Near `x`, the frequencies of `WF(S)` lie in `U₁` and those of `WF(T)` in `U₂`.
  have hS := eventually_forall_mem_waveFrontSet_imp_mem hx hU₁ hcU₁ fun ξ hξ ↦
    hΓU₁ ⟨mem_insert_of_mem _ hξ, (mem_waveFrontSet_iff.1 hξ).2.1⟩
  have hT := eventually_forall_mem_waveFrontSet_imp_mem hx hU₂ hcU₂ fun ξ hξ ↦
    hΓU₂ ⟨mem_insert_of_mem _ hξ, (mem_waveFrontSet_iff.1 hξ).2.1⟩
  refine ⟨_, hS.and hT, ?_⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  have ha' : a = 0 ∨ a ∈ U₁ := ha.imp_right <| by
    rintro ⟨⟨y, ξ⟩, ⟨hwf, ⟨hy, -⟩, -⟩, rfl⟩
    exact hy ξ hwf
  have hb' : b = 0 ∨ b ∈ U₂ := hb.imp_right <| by
    rintro ⟨⟨y, ξ⟩, ⟨hwf, ⟨-, hy⟩, -⟩, rfl⟩
    exact hy ξ hwf
  -- A summand in `U₁` or `U₂` forces the other summand to be comparable to the sum.
  have hsmall : ¬ c * ‖a + b‖ ≤ 0 := (mul_pos hc (norm_pos_iff.2 hζ0)).not_ge
  rcases ha' with rfl | ha'
  · rcases hb' with rfl | hb'
    · exact hζ0 (add_zero 0)
    · exact hsmall (by simpa using ((hgeom _ hζΓ 0).2 (by simpa using hb')))
  · have hgeom' := (hgeom _ hζΓ a).1 ha'
    rw [add_sub_cancel_left] at hgeom'
    rcases hb' with rfl | hb'
    · exact hsmall (by simpa using hgeom'.2)
    · exact hgeom'.1 hb'

/-- *The wave front set of a product* (Hörmander I, Theorem 8.2.10). If at every point no covector
$`(x, \xi)` of the wave front set of {lean}`S` is opposite to a covector $`(x, -\xi)` of the wave
front set of {lean}`T`, then every covector $`(x, \zeta)` of the wave front set of the product
$`S T` is a sum $`\zeta = \xi + \eta`, where $`\xi` is $`0` or a frequency of
$`\operatorname{WF}(S)` at $`x`, and $`\eta` is $`0` or a frequency of $`\operatorname{WF}(T)` at
$`x`. Unlike {name}`Distribution.waveFrontSet_cutoffProduct_subset`, both frequencies come from the
same point $`x`. -/
theorem waveFrontSet_product_subset (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    (S.product T h).waveFrontSet ⊆ {p | p.2 ∈ insert 0 {ξ | (p.1, ξ) ∈ S.waveFrontSet} +
      insert 0 {η | (p.1, η) ∈ T.waveFrontSet}} := by
  rintro ⟨x, ζ⟩ hp
  have hx := (mem_waveFrontSet_iff.1 hp).1
  by_contra hζ
  obtain ⟨V, hV, hζV⟩ := exists_mem_nhds_notMem_add hx (h x) hζ
  -- Near `x`, the product is a cut-off product `φ² S T` with `φ` supported in `V`, whose wave
  -- front set is controlled by the frequencies over `V`.
  obtain ⟨W, hW, hWc⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h x))
  obtain ⟨φ, U, hU, hxU, hφU, hφVW⟩ := exists_eqOn_one_tsupport_subset (𝕜 := ℂ)
    (inter_mem hV hW) hx
  have hφ : NoOppositeCovectorsOn S T (tsupport φ) := hWc.mono (hφVW.trans inter_subset_right)
  set U' : Opens E := ⟨U ∩ Ω, hU.inter Ω.isOpen⟩
  have hU' : U' ≤ Ω := fun y hy ↦ hy.2
  have hres : (restrictCLM (S.product T h) : 𝓓'(U', ℂ)) =
      restrictCLM (S.cutoffProduct T φ hφ) := by
    ext ψ
    rw [restrictCLM_apply, restrictCLM_apply]
    refine product_apply_of_eventuallyEq_one h hφ (hφU.eventuallyEq_of_mem (hU.mem_nhdsSet.2 ?_))
    simpa [hU'] using ψ.tsupport_subset.trans inter_subset_left
  have hpφ : (x, ζ) ∈ (S.cutoffProduct T φ hφ).waveFrontSet := by
    have hmem : (x, ζ) ∈ (S.product T h).waveFrontSet ∩ (U' : Set E) ×ˢ univ :=
      ⟨hp, ⟨hxU, hx⟩, mem_univ _⟩
    rw [waveFrontSet_inter_eq_of_restrictCLM_eq hU' hres] at hmem
    exact hmem.1
  have hsub : tsupport φ ×ˢ (univ : Set E) ⊆ V ×ˢ univ :=
    prod_mono (hφVW.trans inter_subset_left) subset_rfl
  exact hζV (add_subset_add
    (insert_subset_insert (image_mono (inter_subset_inter_right _ hsub)))
    (insert_subset_insert (image_mono (inter_subset_inter_right _ hsub)))
    (waveFrontSet_cutoffProduct_subset hφ hpφ).2)

/-- *The singular support of a product.* The product $`S T` is smooth wherever both {lean}`S` and
{lean}`T` are: its singular support lies in the union of theirs. -/
theorem singularSupport_product_subset (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    (S.product T h).singularSupport ⊆ S.singularSupport ∪ T.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet, ← fst_image_waveFrontSet]
  rintro _ ⟨⟨x, ζ⟩, hp, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := waveFrontSet_product_subset h hp
  -- The frequency `ζ = a + b` is nonzero, so `a` or `b` is a frequency of a wave front set.
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact ((mem_waveFrontSet_iff.1 hp).2.1 (by simpa using hab.symm)).elim
    · exact Or.inr ⟨(x, b), hb, rfl⟩
  · exact Or.inl ⟨(x, a), ha, rfl⟩

/-- *The product commutes with complex conjugation*: the conjugate of $`S T` is the product of the
conjugates of {lean}`S` and {lean}`T`. In particular the product of two real distributions is real.
-/
theorem mapCLM_conj_product (h : ∀ x, NoOppositeCovectorsOn S T {x}) :
    mapCLM conjCLE.toContinuousLinearMap (S.product T h) =
      (mapCLM conjCLE.toContinuousLinearMap S).product (mapCLM conjCLE.toContinuousLinearMap T)
        (fun x ↦ (h x).mapCLM_conj) := by
  refine (eq_product_iff _).2 fun x hx ↦ ?_
  -- Near `x`, compute both sides with a real cutoff `φ`, which conjugation fixes.
  obtain ⟨W, hW, hWc⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h x))
  obtain ⟨χ, U, hU, hxU, hχU, hχW⟩ := exists_eqOn_one_tsupport_subset (𝕜 := ℝ) (n := ⊤) hW hx
  set φ : 𝓓(Ω, ℂ) := postcompCLM (𝕜 := ℝ) ofRealCLM χ
  have hφ : NoOppositeCovectorsOn S T (tsupport φ) :=
    hWc.mono ((tsupport_postcompCLM_subset _ χ).trans hχW)
  have hφU : EqOn φ 1 U := fun y hy ↦ by simp [φ, hχU hy]
  refine ⟨φ, hφ.mapCLM_conj, U, hU, hxU, hφU, fun ψ hψ ↦ ?_⟩
  have hφc : postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap φ = φ := by
    ext y
    simp [φ]
  have hψφc : postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap
      (TestFunction.smulLeftCLM _ _ _ ⇑ψ φ) = TestFunction.smulLeftCLM _ _ _ ⇑ψ φ := by
    ext y
    simp [φ, ψ.contDiff]
  -- Conjugation turns `∫ S (φ e_η) T (ψ φ e_(-η)) dη` into the same integral at `-η`.
  rw [mapCLM_apply, product_apply_of_eventuallyEq_one h hφ
      (hφU.eventuallyEq_of_mem (hU.mem_nhdsSet.2 hψ)),
    cutoffProduct_apply, cutoffProduct_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    ← integral_conj, ← integral_neg_eq_self]
  simp only [localFourier_conj, hφc, hψφc, neg_neg, map_mul]

end Distribution
