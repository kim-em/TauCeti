/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Rescaling
public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
import TauCeti.Analysis.Complex.Wirtinger.NewtonIdentities
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal Cauchy–Riemann operator of a complex normal line and its moment defects

Let $`C` be a pseudoholomorphic curve with complex normal line, read in coordinates
$`(z, w) \in V \times \mathbb{C}` in which $`C` is the zero section, the curve has the complex
structure of $`V` and the normal fibre that of $`\mathbb{C}`: the almost complex structure $`J`
satisfies $`J(z, 0)(v, 0) = (i v, 0)` and $`J(z, 0)(0, n) = (0, i n)`. The normal linearization
$`J_N` = {name}`TauCeti.normalLinearization` applied to $`J` is the limit of the normally dilated
structures, and its block $`V \to \mathbb{C}` is real linear in $`w`. It is complex antilinear in
$`v`, because $`J_N^2 = -1`, so it has the form

$`J_N(z, w)(v, 0) = (i v, 2 i (\nu(v) w + \mu(v) \bar w))`,  $`J_N(z, w) (0, n) = (0, i n)`

for two $`(0,1)`-forms $`\nu` and $`\mu` ({forward}`TauCeti.exists_normalLinearization_apply_eq`),
determined by $`J` ({forward}`TauCeti.eq_and_eq_of_normalLinearization_apply_eq`). These are the
coefficients of the normal Cauchy–Riemann operator $`D_C = \bar\partial + \nu W + \mu \bar W`: the
graph of a section $`s` has complex-linear tangent spaces for $`J_N` at $`z` exactly when
$`\bar\partial s + s \nu + \bar s \mu = 0` at $`z`
({forward}`TauCeti.normalLinearization_prod_eq_iff_conjWirtingerDeriv_add_add`).

In Taubes's analysis of Seiberg–Witten solutions concentrating along $`C`, the rescaled cutoff
curvature form $`T` on $`V \times \mathbb{C}` has normal slices $`\mu_z`, moments
$`M_k = \int w^k \, d\mu_z` and mixed moments $`Q_\ell = \int w^\ell \bar w \, d\mu_z`
({name}`TauCeti.sliceMoment`), and the Newton coefficients of the moments nearly solve the equation
of the elementary symmetric functions of $`m` solutions of $`D_C` with the remainders driven by the
defects

$`E_k = \bar\partial M_k + k M_k \nu + k Q_{k-1} \mu`

({name}`TauCeti.conjWirtingerDeriv_add_eq_sum_of_newton`). For a closed form $`T` with compact
support in the fibre, $`E_k` is the fibre integral of $`k w^{k-1} dw \land T^-`, where $`T^-` is the
part of $`T` anti-invariant under $`J_N`
({forward}`TauCeti.conjWirtingerDeriv_sliceMoment_pow_add_add_apply_normalLinearization`): the
coefficients $`\nu` and $`\mu` are absorbed exactly, and the defects measure only the failure of
$`T` to have type $`(1,1)` for $`J_N`.

*A change of normal frame.* In the normal frame $`W' = g W`, for $`g` real differentiable and
nonvanishing near the base point, the form $`T` reads as
{name}`TauCeti.normalFramePullback` applied to $`y \mapsto g(y)^{-1}` and $`T`, and the frame
laws below take as the new coefficients of $`D_C` the values $`\nu - g^{-1} \bar\partial g` and
$`(g / \bar g) \mu`. For a one-dimensional base $`V = \mathbb{C}` and scalar coefficients,
this coefficient law is
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ChartChange")}`TauCeti.isJHolomorphicOn_prodMk_fst_mul_normalModelStructure`.
The moments then become $`g^k M_k` ({name}`TauCeti.sliceMoment_normalFramePullback_inv_pow`), so the
Newton coefficients become $`g^j b_j`
({forward}`TauCeti.newtonCoeff_sliceMoment_normalFramePullback_inv`), the defects become $`g^k E_k`
({forward}`TauCeti.conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul`),
and their Newton combinations $`A_j = \sum_{k=1}^j (-1)^{k-1} b_{j-k} E_k / k` become $`g^j A_j`
({forward}`TauCeti.sum_smul_conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul`).
The equation of the Newton coefficients of the moments is therefore the same in every normal frame,
up to the factor $`g^j`.

## Main results

* {forward}`TauCeti.exists_normalLinearization_apply_eq`: the normal linearization in the
  coordinates of a complex normal line, through the $`(0,1)`-forms $`\nu` and $`\mu`, which are
  unique ({forward}`TauCeti.eq_and_eq_of_normalLinearization_apply_eq`).
* {forward}`TauCeti.normalLinearization_prod_eq_iff_conjWirtingerDeriv_add_add`: the
  $`J_N`-holomorphic graphs are the solutions of $`\bar\partial s + s \nu + \bar s \mu = 0`.
* {forward}`TauCeti.conjWirtingerDeriv_sliceMoment_pow_add_add_apply_normalLinearization`: the
  moment defects $`E_k` as fibre integrals of the part of $`T` anti-invariant under $`J_N`.
* {forward}`TauCeti.newtonCoeff_sliceMoment_normalFramePullback_inv`,
  {forward}`TauCeti.conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul`,
  {forward}`TauCeti.sum_smul_conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul`:
  the frame laws of the Newton coefficients of the moments, of the moment defects and of their
  Newton combinations.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

noncomputable section

open Complex Filter Finset Topology
open scoped ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {J : V × ℂ → V × ℂ →L[ℝ] V × ℂ} {z : V}

/-- *The normal linearization along a curve with a complex normal line.* Suppose that at the point
$`(z, 0)` of the zero section of $`V \times \mathbb{C}` the almost complex structure {lean}`J` is
multiplication by $`i` on both factors, and that $`J^2 = -1` near $`(z, 0)`. Then there are
$`(0,1)`-forms $`\nu` and $`\mu` on {lean}`V` with

$`J_N(z, w)(v, 0) = (i v, 2 i (\nu(v) w + \mu(v) \bar w))`

for the normal linearization $`J_N`, at every point $`w` of the normal fibre. -/
theorem exists_normalLinearization_apply_eq (hJ₀ : ∀ v, J (z, 0) (v, 0) = (I • v, 0))
    (hJ₁ : ∀ n, J (z, 0) (0, n) = (0, I * n)) (hJ₂ : ∀ᶠ q in 𝓝 (z, 0), ∀ u, J q (J q u) = -u) :
    ∃ ν μ : V →L⋆[ℂ] ℂ, ∀ w v,
      normalLinearization J (z, w) (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)) := by
  -- The block `V → ℂ` of `J_N(z, w)`.
  set A : ℂ → V →L[ℝ] ℂ := fun w ↦
    ContinuousLinearMap.snd ℝ V ℂ ∘L fderiv ℝ J (z, 0) (0, w) ∘L ContinuousLinearMap.inl ℝ V ℂ
  have hA (w : ℂ) (v : V) : normalLinearization J (z, w) (v, 0) = (I • v, A w v) := by
    simp [A, hJ₀]
  -- `J_N² = -1` makes the block complex antilinear in `v`.
  have hanti (w : ℂ) (v : V) : A w (I • v) = -(I * A w v) := by
    have h := normalLinearization_apply_normalLinearization_apply (p := (z, w))
      (fun v ↦ by simp [hJ₀]) hJ₂ (v, 0)
    rw [hA, normalLinearization_apply_mk, hA, hJ₁] at h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.snd_neg, neg_zero] at h₂
    linear_combination h₂
  -- The block is real linear in the normal coordinate `w = re w + i im w`.
  have hlin (w : ℂ) (v : V) : A w v = w.re * A 1 v + w.im * A I v := by
    have hw : ((0 : V), w) = w.re • ((0 : V), (1 : ℂ)) + w.im • ((0 : V), I) := by
      refine Prod.ext (by simp) ?_
      simpa [mul_comm] using (re_add_im w).symm
    simp only [A, ContinuousLinearMap.comp_apply, hw, map_add, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, real_smul]
  set νR : V →L[ℝ] ℂ := (4 : ℝ)⁻¹ • (-(I • A 1) - A I)
  set μR : V →L[ℝ] ℂ := (4 : ℝ)⁻¹ • (-(I • A 1) + A I)
  have hν (v : V) : νR.complexAntilinearPart v = (-(I * A 1 v) - A I v) / 4 := by
    simp only [ContinuousLinearMap.complexAntilinearPart_apply, νR, smul_apply, sub_apply,
      neg_apply, hanti, real_smul, smul_eq_mul]
    push_cast
    linear_combination ((I * A 1 v + A I v) / 8) * I_sq
  have hμ (v : V) : μR.complexAntilinearPart v = (-(I * A 1 v) + A I v) / 4 := by
    simp only [ContinuousLinearMap.complexAntilinearPart_apply, μR, smul_apply, add_apply,
      neg_apply, hanti, real_smul, smul_eq_mul]
    push_cast
    linear_combination ((I * A 1 v - A I v) / 8) * I_sq
  refine ⟨νR.complexAntilinearPart, μR.complexAntilinearPart, fun w v ↦ ?_⟩
  rw [hA, hν, hμ, hlin w v, RCLike.conj_eq_re_sub_im w]
  refine Prod.ext rfl ?_
  linear_combination (A 1 v * w.re + A I v * w.im) * I_sq -
    (I * (I * A 1 v + A I v) / 2) * re_add_im w

/-- *The $`(0,1)`-forms of the normal linearization are unique*: two pairs $`(\nu, \mu)` and
$`(\nu', \mu')` describing $`J_N(z, w) (v, 0)` as in
{name}`TauCeti.exists_normalLinearization_apply_eq` are equal. -/
theorem eq_and_eq_of_normalLinearization_apply_eq {ν μ ν' μ' : V →L⋆[ℂ] ℂ}
    (h : ∀ w v,
      normalLinearization J (z, w) (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (h' : ∀ w v,
      normalLinearization J (z, w) (v, 0) = (I • v, 2 * I * (ν' v * w + μ' v * conj w))) :
    ν = ν' ∧ μ = μ' := by
  have hw (w : ℂ) (v : V) : ν v * w + μ v * conj w = ν' v * w + μ' v * conj w := by
    have h₂ := congrArg Prod.snd ((h w v).symm.trans (h' w v))
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) h₂
  -- Evaluate at `w = 1` and `w = i`.
  have h₁ (v : V) := hw 1 v
  have hI (v : V) := hw I v
  simp only [map_one, mul_one, conj_I] at h₁ hI
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
  · linear_combination (h₁ v - I * hI v) / 2 + ((ν v - ν' v - (μ v - μ' v)) / 2) * I_sq
  · linear_combination (h₁ v + I * hI v) / 2 + ((μ v - μ' v - (ν v - ν' v)) / 2) * I_sq

/-- *The holomorphic graphs of the normal linearization solve the normal Cauchy–Riemann equation.*
Suppose that $`J(z, 0)` acts on the normal fibre by multiplication by $`i` and that {lean}`ν` and
{lean}`μ` are the $`(0,1)`-forms of the normal linearization $`J_N` at {lean}`z`
({name}`TauCeti.exists_normalLinearization_apply_eq`). For a section $`s : V \to \mathbb{C}`, the
derivative $`v \mapsto (v, ds(z) v)` of its graph is complex linear from {lean}`V` to
$`J_N(z, s(z))` exactly when $`\bar\partial s + s \nu + \bar s \mu = 0` at {lean}`z`. So {lean}`ν`
and {lean}`μ` are the coefficients of the normal Cauchy–Riemann operator
$`D_C = \bar\partial + \nu W + \mu \bar W`. -/
theorem normalLinearization_prod_eq_iff_conjWirtingerDeriv_add_add {ν μ : V →L⋆[ℂ] ℂ}
    (hJ₁ : ∀ n, J (z, 0) (0, n) = (0, I * n))
    (hνμ : ∀ w v,
      normalLinearization J (z, w) (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (s : V → ℂ) :
    (∀ v, normalLinearization J (z, s z) (v, fderiv ℝ s z v) = (I • v, fderiv ℝ s z (I • v))) ↔
      conjWirtingerDeriv s z + s z • ν + conj (s z) • μ = 0 := by
  have hsplit (v : V) : normalLinearization J (z, s z) (v, fderiv ℝ s z v) =
      (I • v, 2 * I * (ν v * s z + μ v * conj (s z)) + I * fderiv ℝ s z v) := by
    rw [normalLinearization_apply_mk, hνμ, hJ₁]
    simp
  simp only [hsplit, Prod.mk.injEq, true_and]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, conjWirtingerDeriv_apply]
    linear_combination (-(I / 2)) * h v +
      (ν v * s z + μ v * conj (s z) + fderiv ℝ s z v / 2) * I_sq
  · intro h v
    have hv := congrArg (fun L : V →L⋆[ℂ] ℂ ↦ L v) h
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, conjWirtingerDeriv_apply] at hv
    linear_combination (2 * I) * hv - fderiv ℝ s z (I • v) * I_sq

/-- *The moment defects for the normal linearization.* Let {lean}`T` be a $`C^1` two-form on
$`V \times \mathbb{C}` vanishing over the complement of a compact set {lean}`K` and closed at every
point of the fibre over {lean}`z`, with normal slices $`\mu_z`, moments $`M_k = \int w^k \, d\mu_z`
and mixed moments $`Q_\ell = \int w^\ell \bar w \, d\mu_z`. Suppose that $`J(z, 0)` acts on the
normal fibre by multiplication by $`i`, and that {lean}`ν` and {lean}`μ` are the $`(0,1)`-forms of
the normal linearization $`J_N` at {lean}`z` ({name}`TauCeti.exists_normalLinearization_apply_eq`),
the coefficients of the normal Cauchy–Riemann operator $`D_C = \bar\partial + \nu W + \mu \bar W`.
Then the defects of the moment equations of $`D_C`,

$`E_k = \bar\partial M_k + k M_k \nu + k Q_{k-1} \mu`,

are the fibre integrals of $`k w^{k-1} dw \land T^-`, where
$`T^-(u, u') = (T(u, u') - T(J_N u, J_N u')) / 2` is the part of {lean}`T` anti-invariant under
$`J_N`:

$`E_k(v) = \int k w^{k-1} (i T^-(z, w)((v, 0), \partial_x) - T^-(z, w)((v, 0), \partial_y)) \, dw`.
-/
theorem conjWirtingerDeriv_sliceMoment_pow_add_add_apply_normalLinearization {K : Set ℂ}
    {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hdT : ∀ w, extDeriv T (z, w) = 0) {ν μ : V →L⋆[ℂ] ℂ}
    (hJ₁ : ∀ n, J (z, 0) (0, n) = (0, I * n))
    (hνμ : ∀ w v,
      normalLinearization J (z, w) (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (k : ℕ) (v : V) :
    (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν +
        (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ) v =
      ∫ w, (k : ℂ) * w ^ (k - 1) *
        (I * ((T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![normalLinearization J (z, w) (v, 0),
            normalLinearization J (z, w) (0, 1)]) / 2 : ℝ) -
          ((T (z, w) ![(v, 0), (0, I)] - T (z, w) ![normalLinearization J (z, w) (v, 0),
            normalLinearization J (z, w) (0, I)]) / 2 : ℝ)) :=
  conjWirtingerDeriv_sliceMoment_pow_add_add_apply hK hTc hT hdT ν μ hνμ
    (fun w n ↦ by rw [normalLinearization_apply_zero_mk, hJ₁]) k v

/-! ### A change of normal frame -/

section Frame

variable {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {g : V → ℂ} {x : V}

/-- *Newton coefficients in a new normal frame.* In the normal frame $`W' = g W`, with {lean}`g`
real differentiable at {lean}`x` and {lean}`g x ≠ 0`, a two-form {lean}`T` on $`V \times \mathbb{C}`
reads as {lean}`TauCeti.normalFramePullback (fun y ↦ (g y)⁻¹) T`, and the Newton coefficients $`b_j`
of its moments over {lean}`x` become $`(g x)^j b_j`: the polynomial $`P_x` they define has its roots
multiplied by {lean}`g x`. -/
theorem newtonCoeff_sliceMoment_normalFramePullback_inv (hg : DifferentiableAt ℝ g x)
    (hgx : g x ≠ 0) (j : ℕ) :
    newtonCoeff (fun k ↦ sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k) x) j =
      g x ^ j * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) x) j := by
  simp only [sliceMoment_normalFramePullback_inv_pow T hg hgx]
  exact newtonCoeff_pow_mul _ _ j

/-- *The frame law of the moment defects of a two-form.* Let {lean}`g` be real differentiable and
nonzero near {lean}`x`, and read a two-form {lean}`T` on $`V \times \mathbb{C}` in the normal frame
$`W' = g W`, as $`T'` = {lean}`TauCeti.normalFramePullback (fun y ↦ (g y)⁻¹) T`. In the new frame
the normal operator $`D_C = \bar\partial + \nu W + \mu \bar W` is taken with the coefficients
$`\nu - g^{-1} \bar\partial g` and $`(g / \bar g) \mu`; for a one-dimensional base $`V = \mathbb{C}`
and scalar coefficients, this is the coefficient law of
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ChartChange")}`TauCeti.isJHolomorphicOn_prodMk_fst_mul_normalModelStructure`.
The defect $`E_k = \bar\partial M_k + k M_k \nu + k Q_{k-1} \mu` of the moment equation of order
{lean}`k`, computed from the moments of $`T'` with the new coefficients, is $`(g x)^k` times the
defect computed from the moments of {lean}`T` with the old ones. -/
theorem conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ g y ≠ 0) {k : ℕ}
    (hM : DifferentiableAt ℝ (sliceMoment T (· ^ k)) x) (ν μ : V →L⋆[ℂ] ℂ) :
    conjWirtingerDeriv (sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k)) x +
        (k * sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k) x) •
          (ν - (g x)⁻¹ • conjWirtingerDeriv g x) +
        (k * sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T)
          (fun w ↦ w ^ (k - 1) * conj w) x) • ((g x / conj (g x)) • μ) =
      g x ^ k • (conjWirtingerDeriv (sliceMoment T (· ^ k)) x +
        (k * sliceMoment T (· ^ k) x) • ν +
        (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) x) • μ) := by
  obtain ⟨hgx, hgx₀⟩ := hg.self_of_nhds
  have hM' : sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k) =ᶠ[𝓝 x]
      fun y ↦ g y ^ k * sliceMoment T (· ^ k) y :=
    hg.mono fun y hy ↦ sliceMoment_normalFramePullback_inv_pow T hy.1 hy.2 k
  rw [hM'.conjWirtingerDeriv_eq, hM'.eq_of_nhds,
    sliceMoment_normalFramePullback_inv_pow_mul_conj T hgx hgx₀]
  exact conjWirtingerDeriv_pow_mul_add_add_eq_pow_smul hgx hgx₀ hM k ν μ _

/-- *The frame law of the Newton combination of the moment defects.* In the normal frame
$`W' = g W`, as in
{name}`TauCeti.conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul`, the
combination $`A_j = \sum_{k=1}^j (-1)^{k-1} b_{j-k} E_k / k` of the moment defects of a two-form,
with $`b_i` the Newton coefficients of its moments, is multiplied by $`(g x)^j`. So the remainder of
the equation $`\bar\partial b_j + j \nu b_j + \mu \sum_{k=1}^{j} (-1)^{k-1} b_{j-k} Q_{k-1} = A_j`
of {name}`TauCeti.conjWirtingerDeriv_add_eq_sum_of_newton` transforms like $`b_j`, and its pointwise
norm is multiplied by $`\|g(x)\|^j`. -/
theorem sum_smul_conjWirtingerDeriv_sliceMoment_normalFramePullback_inv_pow_add_add_eq_pow_smul
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ g y ≠ 0) {j : ℕ}
    (hM : ∀ k ∈ Icc 1 j, DifferentiableAt ℝ (sliceMoment T (· ^ k)) x) (ν μ : V →L⋆[ℂ] ℂ) :
    ∑ k ∈ Icc 1 j, ((-1) ^ (k - 1) * newtonCoeff
          (fun i ↦ sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ i) x) (j - k) / k) •
        (conjWirtingerDeriv (sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k)) x +
          (k * sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k) x) •
            (ν - (g x)⁻¹ • conjWirtingerDeriv g x) +
          (k * sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T)
            (fun w ↦ w ^ (k - 1) * conj w) x) • ((g x / conj (g x)) • μ)) =
      g x ^ j • ∑ k ∈ Icc 1 j, ((-1) ^ (k - 1) *
          newtonCoeff (fun i ↦ sliceMoment T (· ^ i) x) (j - k) / k) •
        (conjWirtingerDeriv (sliceMoment T (· ^ k)) x + (k * sliceMoment T (· ^ k) x) • ν +
          (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) x) • μ) := by
  obtain ⟨hgx, hgx₀⟩ := hg.self_of_nhds
  refine (sum_congr rfl fun k _ ↦ ?_).trans
    (sum_smul_conjWirtingerDeriv_pow_mul_add_add_eq_pow_smul
      (b := fun i y ↦ newtonCoeff (fun k ↦ sliceMoment T (· ^ k) y) i) hgx hgx₀ hM ν μ
      (fun ℓ ↦ sliceMoment T (fun w ↦ w ^ ℓ * conj w) x))
  have hM' : sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k) =ᶠ[𝓝 x]
      fun y ↦ g y ^ k * sliceMoment T (· ^ k) y :=
    hg.mono fun y hy ↦ sliceMoment_normalFramePullback_inv_pow T hy.1 hy.2 k
  rw [newtonCoeff_sliceMoment_normalFramePullback_inv hgx hgx₀, hM'.conjWirtingerDeriv_eq,
    hM'.eq_of_nhds, sliceMoment_normalFramePullback_inv_pow_mul_conj T hgx hgx₀]

end Frame

end TauCeti
