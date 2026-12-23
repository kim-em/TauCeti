/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.InteriorRegularity
import TauCeti.Analysis.Calculus.FDeriv.RowDivergence
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Antisymmetric
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Improved regularity for parabolic equations with nonsymmetric principal coefficients

Let $`\Omega \subseteq \mathbb{R}^n` be open and let
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` have coefficients independent of
time, with $`a` uniformly elliptic on $`\Omega` but not necessarily symmetric, and $`b`, $`c`
bounded and measurable. Let $`u` be a weak solution of

$`\partial_t u + L u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, $`u(t_0) = u_0`,

with $`F \in L^2(t_0, t_1; L^2(\Omega))` and $`u_0 \in H^1_0(\Omega)`. Write $`a_s = (a + a^T) / 2`
for the symmetric part of $`a` ({name}`TauCeti.PDE.coefficientSymmetricPart`), so that
$`a - a_s = (a - a^T) / 2` is its antisymmetric part. This file proves the improved regularity of
Evans, §7.1.3, Theorem 5, without assuming $`a` symmetric, when $`a - a_s` is Lipschitz on
$`\Omega`:

* $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`, and $`u` has a representative continuous on
  $`[t_0, t_1]` with values in $`H^1_0(\Omega)` starting at $`u_0`, so
  $`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`
  ({forward}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith`);
* if moreover $`a_s` is locally Lipschitz on $`\Omega`, then
  $`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`: on every open $`V` whose closure is compact
  and contained in $`\Omega`, $`u \in L^2(t_0, t_1; H^2(V))`
  ({forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith`).

Both hypotheses hold for $`a` Lipschitz on $`\Omega`. For $`a` symmetric on $`\Omega` the first is
trivial ($`a - a_s = 0`), and the statements reduce to
{name}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm` and
{name}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm`, the $`H^2` one still requiring
$`a` locally Lipschitz. As there, no regularity of $`\partial\Omega`, no boundedness of $`\Omega`
and no sign condition on $`c` is needed.

The same holds for coefficients depending on time,
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`,
when $`a` is Lipschitz in time, $`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|`
(as when $`\partial_t a` is bounded), every $`a(t, \cdot) - a_s(t, \cdot)` is Lipschitz on $`\Omega`
with one constant, and $`b`, $`c` are bounded and jointly measurable:

* $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))` and $`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`
  ({forward (full := TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith_of_lipschitz)}`exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith_of_lipschitz`);
* if moreover every $`a_s(t, \cdot)` is locally Lipschitz on $`\Omega`, uniformly in time, then
  $`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`
  ({forward (full := TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith_of_lipschitz)}`exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith_of_lipschitz`).

These are the time-dependent theorems
{name}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz` and
{name}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz` without the symmetry
of $`a`.

## The argument

The second energy estimate, which gives $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`, tests the
equation against $`\partial_t u`, and it needs the symmetry of the principal part:
$`\int a \nabla u \cdot \nabla \partial_t u` is
$`\frac{1}{2} \frac{d}{dt} \int a \nabla u \cdot \nabla u` only for symmetric $`a`. The
antisymmetric part $`K = a - a_s` is a drift: for $`K` with Lipschitz entries and bounded row
divergence $`g_i = \sum_j \partial_j K_{ij}`,
$`\int K \nabla u \cdot \nabla v = \int \langle g, \nabla u \rangle v` on
$`H^1(\Omega) \times H^1_0(\Omega)` ({name}`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg`).
Rademacher's theorem gives $`g` almost everywhere, and the Lipschitz constant $`L` of $`K` bounds it
by $`n^2 L`. So $`u` is a weak solution of the equation with the symmetric principal coefficient
$`a_s`, which is uniformly elliptic with the same constants, the bounded drift $`b + g` and the same
$`c` ({name}`TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart`), and the theorems for
symmetric coefficients apply to it.

For coefficients depending on time the drift $`g(t, x)` must moreover be jointly measurable in
$`(t, x)`, which the theorems for symmetric coefficients require of the drift. The antisymmetric
part $`a - a_s` is Lipschitz in time almost everywhere in space, hence everywhere in $`\Omega` by
its continuity in space, so it is continuous on $`[t_0, t_1] \times \Omega`, and extended by $`0` it
is jointly measurable. Its row divergence is then represented by a jointly measurable field, the
limit of difference quotients in the coordinate directions
({name}`TauCeti.exists_stronglyMeasurable_uncurry_eq_sum_fderiv`), which is the row divergence of
$`a(t, \cdot) - a_s(t, \cdot)` wherever that is differentiable, so almost everywhere in $`\Omega`
for every $`t`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1.3, Theorem 5, stated there for
  smooth, time-independent, symmetric coefficients and a smooth boundary; this file removes the
  symmetry assumption.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal Topology ENNReal Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {t₀ t₁ lam Lam beta gamma : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section TimeIndependent

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- *Time regularity for the parabolic Dirichlet problem with a nonsymmetric principal coefficient*
(Evans, §7.1.3, Theorem 5). Let the coefficients of
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be independent of time, with
{lean}`a` measurable and uniformly elliptic on $`\Omega`, its antisymmetric part
$`a - a_s = (a - a^T) / 2` Lipschitz on $`\Omega` in the operator norm of the bilinear forms, and
{lean}`b`, {lean}`c` bounded and measurable. Let {lean}`u` be a weak solution of
$`\partial_t u + L u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`, whose
continuous $`L^2(\Omega)`-valued representative starts at $`u_0 \in H^1_0(\Omega)`. Then
$`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`: the $`L^2(\Omega)`-valued map $`t \mapsto u(t)` has
a weak time derivative $`d \in L^2(t_0, t_1; L^2(\Omega))`, which represents {lean}`u'` through the
$`L^2(\Omega)` pairing, and {lean}`u` has a representative continuous on $`[t_0, t_1]` with values
in $`H^1_0(\Omega)` that starts at {lean}`u₀`; in particular
$`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`. No regularity of $`\partial\Omega`, no continuity of the
symmetric part of {lean}`a`, no boundedness of $`\Omega` and no sign condition on {lean}`c` is
needed. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      ∃ v : ℝ → W1p0 mu Omega 2, ContinuousOn v (Icc t₀ t₁) ∧
        u =ᵐ[volume.restrict (Ioo t₀ t₁)] v ∧ v t₀ = u₀ := by
  have hS : AEStronglyMeasurable (fun x => coefficientSymmetricPart (a x)) (mu.restrict Omega) :=
    ha.coefficientSymmetricPart
  obtain ⟨g, hgm, hgb, -, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart hS hell hL hb hc hb_bound hc_bound
  exact exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm hS (hb.add hgm) hc
    hell.coefficientSymmetricPart (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x))
    (fun x hx => (norm_add_le (b x) (g x)).trans (add_le_add (hb_bound x hx) (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀

/-- *Interior $`H^2` regularity in space for the parabolic Dirichlet problem with a nonsymmetric
principal coefficient* (Evans, §7.1.3, Theorem 5, in its interior form). Let the coefficients of
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be independent of time, with
{lean}`a` uniformly elliptic on $`\Omega`, its symmetric part $`a_s = (a + a^T) / 2` locally
Lipschitz on $`\Omega` and its antisymmetric part $`a - a_s` Lipschitz on $`\Omega`, both in the
operator norm of the bilinear forms, as when {lean}`a` is Lipschitz on $`\Omega`, and {lean}`b`,
{lean}`c` bounded and measurable. Let {lean}`u` be a weak solution of $`\partial_t u + L u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. Then $`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`: on every open
{lean}`V` whose closure is compact and contained in $`\Omega` there is a family
$`t \mapsto U(t) \in W^{2,2}(V)` in $`L^2(t_0, t_1)` whose first-order part is the restriction of
$`u(t)` to {lean}`V` for almost every $`t`. No regularity of $`\partial\Omega`, no boundedness of
$`\Omega` and no sign condition on {lean}`c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (coefficientSymmetricPart (a x)))
    {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) := by
  obtain ⟨g, hgm, hgb, -, hform⟩ := exists_energyFormH1_eq_coefficientSymmetricPart
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet) hell hL hb hc hb_bound hc_bound
  exact exists_memLp_lowerOrder_eq_restrictL_of_isSymm hell.coefficientSymmetricPart hK
    (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x)) (hb.add hgm) hc
    (fun x hx => (norm_add_le (b x) (g x)).trans (add_le_add (hb_bound x hx) (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀ hV hVΩ

end TimeIndependent

section TimeDependent

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- A bound $`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|` for the time
increments of {lean}`a` holds for those of its symmetric part. -/
private theorem coefficientSymmetricPart_lipschitz {L : ℝ}
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) :
    ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((coefficientSymmetricPart (a t x) - coefficientSymmetricPart (a s x)) *ᵥ ξ)| ≤
        L * |t - s| * ‖η‖ * ‖ξ‖ := fun s hs t ht => (hLip s hs t ht).mono fun x hx η ξ => by
  rw [← coefficientSymmetricPart_sub]
  exact abs_dotProduct_coefficientSymmetricPart_mulVec_le hx η ξ

omit [DecidableEq ι] in
/-- If {lean}`a` is Lipschitz in time almost everywhere in space and every
$`a(t, \cdot) - a_s(t, \cdot)` is {lean}`N`-Lipschitz on $`\Omega`, then each entry of the
antisymmetric part $`a - a_s` is continuous on $`[t_0, t_1] \times \Omega`. -/
private theorem continuousOn_sub_coefficientSymmetricPart_apply {L : ℝ} {N : ℝ≥0}
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (i j : ι) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι =>
      (a p.1 p.2 - coefficientSymmetricPart (a p.1 p.2)) i j)
      (Icc t₀ t₁ ×ˢ (Omega : Set (EuclideanSpace ℝ ι))) := by
  classical
  set K : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun t x => (a t x - coefficientSymmetricPart (a t x)) i j
  have hKN (t : ℝ) (ht : t ∈ Icc t₀ t₁) : LipschitzOnWith N (K t) Omega :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm (hN t ht) i j
  -- In time, `|K(t, x) - K(s, x)| ≤ L |t - s|`, first almost everywhere, then on `Ω` by continuity.
  have htime : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      |K t x - K s x| ≤ L * |t - s| := by
    intro s hs t ht
    have hae : ∀ᵐ x ∂mu.restrict Omega, |K t x - K s x| ≤ L * |t - s| := by
      filter_upwards [hLip s hs t ht] with x hx
      have hent (k l : ι) : |(a t x - a s x) k l| ≤ L * |t - s| := by
        simpa using hx (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
      have hKst : K t x - K s x = ((a t x - a s x) i j - (a t x - a s x) j i) / 2 := by
        simp only [K, Matrix.sub_apply, coefficientSymmetricPart_apply]
        ring
      rw [hKst, abs_div, abs_two]
      linarith [abs_sub ((a t x - a s x) i j) ((a t x - a s x) j i), hent i j, hent j i]
    exact ContinuousOn.le_of_ae_le (μ := mu) Omega.isOpen
      ((hKN t ht).continuousOn.sub (hKN s hs).continuousOn).abs continuousOn_const hae
  -- Continuous in space and uniformly Lipschitz in time, `K` is jointly continuous.
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p => K p.1 p.2) L.toNNReal
    (fun t ht => (hKN t ht).continuousOn) fun x hx =>
      LipschitzOnWith.of_dist_le' fun t ht s hs => by
        rw [Real.dist_eq, Real.dist_eq]
        exact htime s hs t ht x hx

/-- Under the hypotheses of {name}`continuousOn_sub_coefficientSymmetricPart_apply`, the row
divergence $`g_i = \sum_j \partial_j (a - a_s)_{ij}` of the antisymmetric part of $`a(t, \cdot)` has
a representative jointly measurable in $`(t, x)`, bounded on $`[t_0, t_1] \times \Omega` by
$`n^2 N`, and equal to the row divergence almost everywhere in $`\Omega` at every time of
$`[t_0, t_1]`. -/
private theorem exists_stronglyMeasurable_uncurry_eq_sum_fderiv_sub_coefficientSymmetricPart
    {L : ℝ} {N : ℝ≥0}
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) :
    ∃ g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, StronglyMeasurable (Function.uncurry g) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖g t x‖ ≤ Fintype.card ι ^ 2 * N) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, ∀ i, g t x i = ∑ j,
        fderiv ℝ (fun y => (a t y - coefficientSymmetricPart (a t y)) i j) x
          (EuclideanSpace.single j 1) := by
  classical
  set K : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
    fun t x => a t x - coefficientSymmetricPart (a t x)
  set D : Set (ℝ × EuclideanSpace ℝ ι) := Icc t₀ t₁ ×ˢ (Omega : Set (EuclideanSpace ℝ ι))
  -- Extended by `0` off `[t₀, t₁] × Ω`, the antisymmetric part is jointly measurable.
  set K' : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
    fun t x => D.piecewise (fun p => K p.1 p.2) 0 (t, x)
  have hK'm (i j : ι) : Measurable fun p : ℝ × EuclideanSpace ℝ ι => K' p.1 p.2 i j := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ ι => K' p.1 p.2 i j) =
        D.piecewise (fun p => K p.1 p.2 i j) 0 := by
      ext p
      by_cases hp : p ∈ D <;> simp [K', Set.piecewise, hp]
    rw [hfun]
    exact ContinuousOn.measurable_piecewise
      (continuousOn_sub_coefficientSymmetricPart_apply hN hLip i j) continuousOn_const
      (measurableSet_Icc.prod Omega.isOpen.measurableSet)
  obtain ⟨g, hgm, hgdiff, hgb⟩ := exists_stronglyMeasurable_uncurry_eq_sum_fderiv hK'm
  have hK' : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), K' t x = K t x :=
    fun t ht x hx => Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod ht hx)
  have hKij (t : ℝ) (ht : t ∈ Icc t₀ t₁) (i j : ι) : LipschitzOnWith N (fun x => K t x i j) Omega :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm (hN t ht) i j
  have hloc (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : EuclideanSpace ℝ ι) (hx : x ∈ Omega) (i j : ι) :
      (fun y => K' t y i j) =ᶠ[𝓝 x] fun y => K t y i j :=
    Filter.eventuallyEq_of_mem (Omega.isOpen.mem_nhds hx) fun y hy => by simp only [hK' t ht y hy]
  refine ⟨g, hgm, fun t ht x hx => hgb t x (Omega.isOpen.mem_nhds hx) fun i j =>
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_, fun t ht => ?_⟩
  · simpa only [hK' t ht y hy, hK' t ht z hz] using (hKij t ht i j).dist_le_mul y hy z hz
  -- By Rademacher's theorem, `g(t, ·)` is the row divergence of `K(t, ·)` almost everywhere.
  have hdiff : ∀ᵐ x ∂mu, ∀ i j, x ∈ (Omega : Set (EuclideanSpace ℝ ι)) →
      DifferentiableWithinAt ℝ (fun y => K t y i j) Omega x := by
    simpa only [ae_all_iff] using fun i j => (hKij t ht i j).ae_differentiableWithinAt_of_mem
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem Omega.isOpen.measurableSet]
    with x hx hxΩ i
  rw [hgdiff t x fun i j => ((hx i j hxΩ).differentiableAt
    (Omega.isOpen.mem_nhds hxΩ)).congr_of_eventuallyEq (hloc t ht x hxΩ i j)]
  exact Finset.sum_congr rfl fun j _ => by rw [(hloc t ht x hxΩ i j).fderiv_eq]

/-- *The antisymmetric part of a time-dependent principal coefficient is a jointly measurable
drift.* Let {lean}`a` be uniformly elliptic on $`\Omega` at every time of $`[t_0, t_1]`, with
measurable symmetric part, Lipschitz in time almost everywhere in space, and with antisymmetric part
$`a - a_s` {lean}`N`-Lipschitz on $`\Omega` at every time; let {lean}`b`, {lean}`c` be bounded by
$`\beta`, $`\gamma` and jointly measurable. There is a jointly measurable field $`g` such that
$`b + g` is bounded by $`\beta + n^2 N` and every weak solution {lean}`u` of
$`\partial_t u + L(t) u = F` is one of the equation with coefficients $`(a_s, b + g, c)`: at almost
every time the energy form of $`(a, b, c)` on $`H^1(\Omega) \times H^1_0(\Omega)` is that of
$`(a_s, b + g, c)`. -/
private theorem exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz {L : ℝ} {N : ℝ≥0}
    (hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ) :
    ∃ g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, StronglyMeasurable (Function.uncurry g) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖(b + g) t x‖ ≤ beta + Fintype.card ι ^ 2 * N) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v + energyFormH1 (fun x => coefficientSymmetricPart (a t x)) ((b + g) t) (c t)
          (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = ⟪F t, W1p0.valueL v⟫_ℝ := by
  obtain ⟨g, hgm, hgbound, hgdiv⟩ :=
    exists_stronglyMeasurable_uncurry_eq_sum_fderiv_sub_coefficientSymmetricPart hN hLip
  refine ⟨g, hgm, ?_, ?_⟩
  · filter_upwards [hb_bound, ae_restrict_mem measurableSet_Ioo] with t hbt ht x hx
    exact (norm_add_le (b t x) (g t x)).trans
      (add_le_add (hbt x hx) (hgbound t (Ioo_subset_Icc_self ht) x hx))
  filter_upwards [heq, ae_restrict_mem measurableSet_Ioo, hb.prodMk_left, hc.prodMk_left, hb_bound,
    hc_bound] with t hequ ht hbt hct hbt' hct' v
  have htI : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
  obtain ⟨g₀, -, -, hg₀, hform₀⟩ := exists_energyFormH1_eq_coefficientSymmetricPart (hS t htI)
    (hell t htI) (hN t htI) hbt hct hbt' hct'
  have hbg : b t + g₀ =ᵐ[mu.restrict Omega] (b + g) t :=
    (hgdiv t htI).mono fun x hx => by ext i; simp [hg₀, hx i]
  rw [← hequ v]
  congr 1
  exact ((hform₀ (u t) v).trans (energyFormH1_congr_ae .rfl hbg .rfl _ _)).symm

/-- *Time regularity for the parabolic Dirichlet problem with a time-dependent nonsymmetric
principal coefficient* (Evans, §7.1.3, Theorem 5). Let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`,
where for every $`t \in [t_0, t_1]` the principal coefficient $`a(t, \cdot)` is measurable and
uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda`, not necessarily symmetric, its
antisymmetric part $`a(t, \cdot) - a_s(t, \cdot) = (a(t, \cdot) - a(t, \cdot)^T) / 2` is
{lean}`N`-Lipschitz on $`\Omega` in the operator norm of the bilinear forms, and {lean}`a` is
Lipschitz in time with constant {lean}`L`:
$`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|` for almost every $`x \in \Omega`,
as when $`\partial_t a` is bounded by {lean}`L`. Let {lean}`b` and {lean}`c` be jointly measurable
on $`(t_0, t_1) \times \Omega`, with $`\|b(t, \cdot)\| \le \beta` and $`|c(t, \cdot)| \le \gamma` on
$`\Omega` for almost every $`t`. Let {lean}`u` be a weak solution of $`\partial_t u + L(t) u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. Then $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`: the
$`L^2(\Omega)`-valued map $`t \mapsto u(t)` has a weak time derivative
$`d \in L^2(t_0, t_1; L^2(\Omega))`, which represents {lean}`u'` through the $`L^2(\Omega)` pairing;
and $`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`. No regularity of $`\partial\Omega`, no continuity of
the symmetric part of {lean}`a` in space, no boundedness of $`\Omega` and no sign condition on
{lean}`c` is needed. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith_of_lipschitz
    {L : ℝ} {N : ℝ≥0}
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      MemLp u ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  have hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega) :=
    fun t ht => (ha t ht).coefficientSymmetricPart
  obtain ⟨g, hgm, hgb, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz hS hell hN hLip hb hc hb_bound
      hc_bound heq
  exact exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz hS
    (fun t ht => (hell t ht).coefficientSymmetricPart)
    (fun t _ => ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a t x))
    (coefficientSymmetricPart_lipschitz hLip) (b := b + g) (hb.add hgm.aestronglyMeasurable) hc
    hgb hc_bound hF h hu hu' hform hw hae h₀

/-- *Interior $`H^2` regularity in space for the parabolic Dirichlet problem with a time-dependent
nonsymmetric principal coefficient* (Evans, §7.1.3, Theorem 5, in its interior form). Let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`,
where for every $`t \in [t_0, t_1]` the principal coefficient $`a(t, \cdot)` is uniformly elliptic
on $`\Omega`, not necessarily symmetric, its antisymmetric part $`a(t, \cdot) - a_s(t, \cdot)` is
{lean}`N`-Lipschitz on $`\Omega`, its symmetric part
$`a_s(t, \cdot) = (a(t, \cdot) + a(t, \cdot)^T) / 2` is locally Lipschitz on $`\Omega` uniformly in
time (every point of $`\Omega` has a neighbourhood on which every $`a_s(t, \cdot)` is
$`K`-Lipschitz, for one $`K`), both in the operator norm of the bilinear forms, as when {lean}`a` is
Lipschitz in space uniformly in time, and {lean}`a` is {lean}`L`-Lipschitz in time. Let {lean}`b`,
{lean}`c` be bounded and jointly measurable. Let {lean}`u` be a weak solution of
$`\partial_t u + L(t) u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`, whose
continuous $`L^2(\Omega)`-valued representative starts at $`u_0 \in H^1_0(\Omega)`. Then
$`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`: on every open {lean}`V` whose closure is compact
and contained in $`\Omega` there is a family $`t \mapsto U(t) \in W^{2,2}(V)` in $`L^2(t_0, t_1)`
whose first-order part is the restriction of $`u(t)` to {lean}`V` for almost every $`t`. No
regularity of $`\partial\Omega`, no boundedness of $`\Omega` and no sign condition on {lean}`c` is
needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith_of_lipschitz {L : ℝ} {N : ℝ≥0}
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hK : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, ∀ t ∈ Icc t₀ t₁,
      LipschitzOnWith K (fun y => matrixBilinearForm (coefficientSymmetricPart (a t y))) s)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) := by
  -- Each `aₛ(t, ·)` is locally Lipschitz, hence continuous and measurable, on `Ω`.
  have hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega) :=
    fun t ht => (continuousOn_of_continuousOn_matrixBilinearForm (LocallyLipschitzOn.continuousOn
      fun x hx => let ⟨K, s, hs, hKs⟩ := hK x hx
        ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hKs t ht⟩)).aestronglyMeasurable
      Omega.isOpen.measurableSet
  obtain ⟨g, hgm, hgb, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz hS hell hN hLip hb hc hb_bound
      hc_bound heq
  exact exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz
    (fun t ht => (hell t ht).coefficientSymmetricPart) hK
    (fun t _ => ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a t x))
    (coefficientSymmetricPart_lipschitz hLip) (b := b + g) (hb.add hgm.aestronglyMeasurable) hc
    hgb hc_bound hF h hu hu' hform hw hae h₀ hV hVΩ

end TimeDependent

end PDE

end TauCeti
