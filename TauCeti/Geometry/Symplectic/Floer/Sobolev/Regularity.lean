/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.CauchyRiemann
public import TauCeti.Analysis.Sobolev.Strip.CauchyRiemann
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import TauCeti.Analysis.Sobolev.Cylinder.Periodization
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of Floer cylinders, and of Floer strips in the interior, in $`W^{1,p}`

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`J_z` a family of almost
complex structures on $`V` and $`K = Ks\, ds + Kt\, dt` a Hamiltonian perturbation, all of period
one in $`t`. The Floer equation on the cylinder $`\mathbb{R} \times S^1` is

$`\partial_s u - X_{Ks}(u) + J(z, u)(\partial_t u - X_{Kt}(u)) = 0`,

the zero set of {name}`TauCeti.SymplecticForm.floerOperator`. In the transversality and gluing
arguments of Floer theory its solutions are sought near a reference map $`w` of the cylinder, as
$`u = w + \xi` with an increment $`x = (\xi, \xi_s, \xi_t)` in the Sobolev space
$`W^{1,p}(\mathbb{R} \times S^1, V)`, $`p > 2` ({name}`TauCeti.CylinderSobolev.W1p`), whose value
has the continuous representative {name}`TauCeti.CylinderSobolev.continuousValue` applied to $`p`
and $`x`. Such a $`u` solves the Floer equation when

$`\partial_s w + \xi_s - X_{Ks}(u) + J(z, u)(\partial_t w + \xi_t - X_{Kt}(u)) = 0`

almost everywhere on the strip $`\mathbb{R} \times [0, 1]`. This file shows that $`u` is then as
regular as the data: if $`w`, $`J` are of class $`C^{\mathcal{l}}` and $`Ks`, $`Kt` of class
$`C^{\mathcal{l}+1}`, $`\mathcal{l} \ge 1`, then $`u` is of class $`C^{\mathcal{l}}`
({forward}`TauCeti.SymplecticForm.contDiff_add_continuousValue_of_ae_floer`), in particular smooth
for smooth data, and that it then solves the Floer equation at every point
({forward}`TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floer`). The Floer
equation is the quasilinear equation $`\partial s u + A(z, u) \partial t u + G(z, u) = 0` with
$`A = J` and $`G = -X_{Ks} - J X_{Kt}`, so this is
{name}`TauCeti.CylinderSobolev.contDiff_add_continuousValue_of_ae_eq_zero`.

Conversely, a classical solution $`u'` of period one in $`t` is a weak solution of this form around
any differentiable reference map $`w` of period one in $`t`, as soon as $`u' - w` defines an element
of $`W^{1,p}`: if $`x \in W^{1,p}` has the jet of $`u' - w` almost everywhere on the strip, its
continuous representative is $`u' - w` and $`w + x` solves the Floer equation weakly
({forward}`TauCeti.SymplecticForm.ae_floer_add_of_floerOperator_eq_zero`). If $`u' - w` is $`C^2`
with $`\|\operatorname{jet}(u' - w)(s, t)\| \le g(s)` and $`g \in L^p(\mathbb{R})`, such an $`x`
exists, of norm at most $`\|g\|_{L^p}`
({forward}`TauCeti.SymplecticForm.exists_norm_le_ae_floer_add_of_floerOperator_eq_zero`). This is
how classical Floer cylinders that are pointwise close to a reference map, such as a pre-glued map,
enter the Newton iteration and the gluing theorems.

*Floer strips.* On the strip $`\mathbb{R} \times [0, 1]`, increments are sought in the Sobolev space
$`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` with boundary values in subspaces $`F_0` and $`F_1`
({name}`TauCeti.StripSobolev.W1p`), whose value has the continuous representative
{name}`TauCeti.StripSobolev.continuousValueIccExtend` applied to $`F_0`, $`F_1`, $`p` and $`x`. No
periodicity in $`t` is assumed here. A
weak solution $`u = w + \xi` of the Floer equation, with $`J(z, u z)^2 = -1`, is of class
$`C^{\mathcal{l}}` on the open strip $`\mathbb{R} \times (0, 1)` when $`w` and $`J` are of class
$`C^{\mathcal{l}}` and $`Ks`, $`Kt` of class $`C^{\mathcal{l}+1}` there
({forward}`TauCeti.SymplecticForm.contDiffOn_add_continuousValueIccExtend_of_ae_floer`). This is
interior regularity, which does not use the boundary conditions; regularity up to the boundary is
not claimed.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on the $`W^{1,p}` setting of the Floer equation.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Appendix B.4,
  on elliptic bootstrapping.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure jet jet_apply)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Floer cylinders in $`W^{1,p}` are regular.* Let $`2 < p < \infty` and
$`1 \le \mathcal{l} \le \infty`, let {lean}`w` and the family of complex structures {lean}`J` be of
class $`C^{\mathcal{l}}` and the Hamiltonians {lean}`Ks`, {lean}`Kt` of class $`C^{\mathcal{l}+1}`,
jointly in all variables, all of period one in $`t`. If $`x = (\xi, \xi_s, \xi_t) \in W^{1,p}` and
$`u = w + \xi`, with $`\xi` its continuous representative, satisfies $`J(z, u z)^2 = -1` and the
Floer equation $`\partial_s w + \xi_s - X_{Ks}(u) + J(z, u)(\partial_t w + \xi_t - X_{Kt}(u)) = 0`
almost everywhere on the strip, then $`u` is of class $`C^{\mathcal{l}}` on the plane. -/
theorem contDiff_add_continuousValue_of_ae_floer (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ContDiff ℝ ℓ fun y : (ℝ × ℝ) × V ↦ J y.1 y.2)
    (hKs : ContDiff ℝ (ℓ + 1) (Function.uncurry Ks))
    (hKt : ContDiff ℝ (ℓ + 1) (Function.uncurry Kt))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) {w : ℝ × ℝ → V} (hw : ContDiff ℝ ℓ w)
    (hwper : ∀ s t, w (s, t + 1) = w (s, t)) (x : CylinderSobolev.W1p V p)
    (hJ2 : ∀ᵐ z ∂stripMeasure,
      J z (w z + continuousValue p x z) * J z (w z + continuousValue p x z) = -1)
    (h : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p x z) +
        J z (w z + continuousValue p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p x z)) = 0) :
    ContDiff ℝ ℓ fun z ↦ w z + continuousValue p x z := by
  have hXs := ω.contDiff_hamiltonianVectorField_uncurry (n := ℓ) hKs
  have hXt := ω.contDiff_hamiltonianVectorField_uncurry (n := ℓ) hKt
  refine contDiff_add_continuousValue_of_ae_eq_zero hp hpt hℓ hw hwper hJ
    (G := fun z v ↦ -ω.hamiltonianVectorField (Ks z) v - J z v (ω.hamiltonianVectorField (Kt z) v))
    (hXs.neg.sub (hJ.clm_apply hXt)) hJper (fun s t ↦ by simp [hKsper, hKtper, hJper]) x hJ2 ?_
  filter_upwards [h] with z hz
  rw [← hz, map_sub]
  abel

/-- *Floer cylinders in $`W^{1,p}` are classical solutions.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.contDiff_add_continuousValue_of_ae_floer`, the $`C^{\mathcal{l}}` map
$`u = w + \xi` solves the Floer equation
$`\partial_s u - X_{Ks}(u) + J(z, u)(\partial_t u - X_{Kt}(u)) = 0` at every point of the plane. -/
theorem floerOperator_add_continuousValue_eq_zero_of_ae_floer (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ContDiff ℝ ℓ fun y : (ℝ × ℝ) × V ↦ J y.1 y.2)
    (hKs : ContDiff ℝ (ℓ + 1) (Function.uncurry Ks))
    (hKt : ContDiff ℝ (ℓ + 1) (Function.uncurry Kt))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) {w : ℝ × ℝ → V} (hw : ContDiff ℝ ℓ w)
    (hwper : ∀ s t, w (s, t + 1) = w (s, t)) (x : CylinderSobolev.W1p V p)
    (hJ2 : ∀ᵐ z ∂stripMeasure,
      J z (w z + continuousValue p x z) * J z (w z + continuousValue p x z) = -1)
    (h : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p x z) +
        J z (w z + continuousValue p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p x z)) = 0) (z : ℝ × ℝ) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p x z) z = 0 := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  set ξ := continuousValue p x
  set u : ℝ × ℝ → V := fun z ↦ w z + ξ z
  have hu : ContDiff ℝ 1 u :=
    (ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ hJ hKs hKt hJper hKsper hKtper hw hwper
      x hJ2 h).of_le hℓ'
  have hw1 : ContDiff ℝ 1 w := hw.of_le hℓ'
  have hξ : ContDiff ℝ 1 ξ := by
    have hξu : (ξ : ℝ × ℝ → V) = fun z ↦ u z - w z := funext fun z ↦ by simp [u]
    rw [hξu]
    exact hu.sub hw1
  have huper (s t : ℝ) : u (s, t + 1) = u (s, t) := by
    simp [u, ξ, hwper, continuousValue_add_one hp hpt]
  -- The classical derivative of `ξ` is its weak derivative `D`, whose components are `ξ_s`, `ξ_t`
  -- almost everywhere on the strip.
  obtain ⟨D, hD, -, -, hDx⟩ := exists_hasWeakFDerivOn_continuousValue hp hpt x
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hDeq : fderiv ℝ ξ =ᵐ[volume] D := by
    simpa using (hξ.contDiffOn.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⊤)).ae_eq hD
  have hstrip : ∀ᵐ z ∂stripMeasure, ω.floerOperator J Ks Kt u z = 0 := by
    filter_upwards [h, hDx, ae_restrict_of_ae hDeq] with z hz hDz hDe
    rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
      fderiv_fun_add (hw1.differentiable one_ne_zero z) (hξ.differentiable one_ne_zero z),
      add_apply, add_apply, hDe, hDz.1, hDz.2]
    refine Eq.trans ?_ hz
    simp only [u, ξ]
  -- The Floer operator of the `C¹` map `u` is continuous and of period one in `t`.
  have hFc : Continuous (ω.floerOperator J Ks Kt u) := by
    have hd := hu.continuous_fderiv one_ne_zero
    have hpt' : Continuous fun z : ℝ × ℝ ↦ (z, u z) := continuous_id.prodMk hu.continuous
    have hXs := (ω.contDiff_hamiltonianVectorField_uncurry (n := ℓ) hKs).continuous
    have hXt := (ω.contDiff_hamiltonianVectorField_uncurry (n := ℓ) hKt).continuous
    refine funext (floerOperator_def ω J Ks Kt u) ▸ ?_
    exact ((hd.clm_apply continuous_const).sub (hXs.comp hpt')).add
      ((hJ.continuous.comp hpt').clm_apply ((hd.clm_apply continuous_const).sub (hXt.comp hpt')))
  have hFper (s t : ℝ) :
      ω.floerOperator J Ks Kt u (s, t + 1) = ω.floerOperator J Ks Kt u (s, t) := by
    have hj := jet_add_one_of_periodic huper s t
    simp only [StripSobolev.jet_apply, Prod.mk.injEq] at hj
    simp only [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq, hj.1, hj.2.1,
      hj.2.2, hJper, hKsper, hKtper]
  -- Almost everywhere on the strip, hence on the plane by periodicity, hence everywhere.
  have hvol := ae_of_ae_stripMeasure_of_periodic (fun s t ↦ by rw [hFper]) hstrip
  exact congrFun ((hFc.ae_eq_iff_eq volume continuous_const).1 hvol) z

/-- *Classical Floer cylinders are weak solutions.* Let $`2 < p < \infty`, let {lean}`w` and
{lean}`u'` be differentiable maps of period one in $`t`, and let
$`\xi \in W^{1,p}(\mathbb{R} \times S^1, V)` have the jet of $`u' - w` almost everywhere on the
strip. If {lean}`u'` solves the Floer equation
$`\partial s u' - X_{K_s}(u') + J(u') (\partial t u' - X_{K_t}(u')) = 0` on the strip
$`\mathbb{R} \times [0, 1]`, then $`w + \xi` solves it weakly, with the continuous representative of
{lean}`ξ` and its weak derivatives. -/
theorem ae_floer_add_of_floerOperator_eq_zero (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w u' : ℝ × ℝ → V}
    (hw : Differentiable ℝ w) (hu' : Differentiable ℝ u') (hwp : ∀ s t, w (s, t + 1) = w (s, t))
    (hup : ∀ s t, u' (s, t + 1) = u' (s, t))
    (hF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J Ks Kt u' z = 0)
    {ξ : CylinderSobolev.W1p V p}
    (hξ : (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u' - w)) :
    ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p ξ z) +
        J z (w z + continuousValue p ξ z)
          (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p ξ z)) = 0 := by
  -- The continuous representative of `ξ` is `u' - w`.
  have hcv : ⇑(continuousValue p ξ) = u' - w :=
    coe_continuousValue_eq_of_ae_eq_jet hp hpt (hu'.continuous.sub hw.continuous)
      (fun s t ↦ by simp only [Pi.sub_apply, hup, hwp]) ξ hξ
  filter_upwards [hξ, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzS
  have h := hF z hzS
  rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq] at h
  rw [hcv, hz, jet_apply, fderiv_sub (hu' z) (hw z)]
  simpa only [Pi.sub_apply, sub_apply, add_sub_cancel] using h

/-- *Classical Floer cylinders within a pointwise bound are weak solutions in a $`W^{1,p}` ball.*
Let $`2 < p < \infty`, let {lean}`w` and {lean}`u'` be maps of period one in $`t`, with {lean}`w`
differentiable and $`u' - w` of class $`C^2`, and let {lean}`u'` solve the Floer equation on the
strip. If the jet of $`u' - w` is bounded by $`\|\operatorname{jet}(u' - w)(s, t)\| \le g(s)` for
$`t \in [0, 1]`, with $`g \in L^p(\mathbb{R})`, then $`u' = w + \xi` for some
$`\xi \in W^{1,p}(\mathbb{R} \times S^1, V)` of norm at most $`\|g\|_{L^p}`, whose continuous
representative is $`u' - w`, and $`w + \xi` solves the Floer equation weakly. -/
theorem exists_norm_le_ae_floer_add_of_floerOperator_eq_zero (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w u' : ℝ × ℝ → V}
    (hw : Differentiable ℝ w) (hd : ContDiff ℝ 2 (u' - w))
    (hwp : ∀ s t, w (s, t + 1) = w (s, t)) (hup : ∀ s t, u' (s, t + 1) = u' (s, t))
    (hF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J Ks Kt u' z = 0) {g : ℝ → ℝ}
    (hg : MemLp g p volume) (hug : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖jet (u' - w) (s, t)‖ ≤ g s) :
    ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ (eLpNorm g p volume).toReal ∧
      ⇑(continuousValue p ξ) = u' - w ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + continuousValue p ξ z) +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + continuousValue p ξ z)) = 0 := by
  have hper (s t : ℝ) : (u' - w) (s, t + 1) = (u' - w) (s, t) := by
    simp only [Pi.sub_apply, hup, hwp]
  obtain ⟨hj, hmem, hnorm⟩ := exists_mem_W1p_norm_le hpt hd hper hg hug
  have hξ : ((⟨_, hmem⟩ : CylinderSobolev.W1p V p) : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      jet (u' - w) := hj.coeFn_toLp
  have hu' : Differentiable ℝ u' := by
    simpa only [sub_add_cancel] using (hd.differentiable two_ne_zero).add hw
  exact ⟨⟨_, hmem⟩, hnorm, coe_continuousValue_eq_of_ae_eq_jet hp hpt hd.continuous hper _ hξ,
    ae_floer_add_of_floerOperator_eq_zero ω hp hpt hw hu' hwp hup hF hξ⟩

/-! ### Floer strips -/

/-- *Floer strips in $`W^{1,p}` are regular in the interior.* Let $`2 < p < \infty` and
$`\mathcal{l} \le \infty`, let {lean}`w` be of class $`C^{\mathcal{l}}` on the open strip
$`\mathbb{R} \times (0, 1)`, and let the family of complex structures {lean}`J` be of class
$`C^{\mathcal{l}}` and the Hamiltonians {lean}`Ks`, {lean}`Kt` of class $`C^{\mathcal{l}+1}`,
jointly in $`(z, x)` for $`z` in the open strip. If
$`x = (\xi, \xi_s, \xi_t) \in W^{1,p}_F(\mathbb{R} \times [0, 1], V)` and $`u = w + \xi`, with
$`\xi` its continuous representative, satisfies $`J(z, u z)^2 = -1` and the Floer equation
$`\partial_s w + \xi_s - X_{Ks}(u) + J(z, u)(\partial_t w + \xi_t - X_{Kt}(u)) = 0` almost
everywhere on the strip, then $`u` is of class $`C^{\mathcal{l}}` on the open strip. -/
theorem contDiffOn_add_continuousValueIccExtend_of_ae_floer (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {ℓ : ℕ∞} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ J y.1 y.2) ((univ ×ˢ Ioo 0 1) ×ˢ univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (Function.uncurry Ks) ((univ ×ˢ Ioo 0 1) ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (Function.uncurry Kt) ((univ ×ˢ Ioo 0 1) ×ˢ univ))
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ ℓ w (univ ×ˢ Ioo 0 1)) {F₀ F₁ : Submodule ℝ V}
    (x : StripSobolev.W1p F₀ F₁ p)
    (hJ2 : ∀ᵐ z ∂stripMeasure, J z (w z + StripSobolev.continuousValueIccExtend F₀ F₁ p x z) *
      J z (w z + StripSobolev.continuousValueIccExtend F₀ F₁ p x z) = -1)
    (h : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (Ks z)
            (w z + StripSobolev.continuousValueIccExtend F₀ F₁ p x z) +
        J z (w z + StripSobolev.continuousValueIccExtend F₀ F₁ p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (Kt z)
              (w z + StripSobolev.continuousValueIccExtend F₀ F₁ p x z)) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + StripSobolev.continuousValueIccExtend F₀ F₁ p x z)
      (univ ×ˢ Ioo 0 1) := by
  -- `contDiffOn_uncurry_floerZerothOrder` takes `J` in the form `uncurry J`.
  have hJ' : ContDiffOn ℝ ℓ (Function.uncurry J) ((univ ×ˢ Ioo 0 1) ×ˢ univ) := by
    rwa [Function.uncurry_def]
  refine StripSobolev.contDiffOn_add_continuousValueIccExtend_of_ae_eq_zero hp hpt hw hJ
    (G := ω.floerZerothOrder J Ks Kt)
    (ω.contDiffOn_uncurry_floerZerothOrder (isOpen_univ.prod isOpen_Ioo) hJ' hKs hKt) x hJ2 ?_
  filter_upwards [h] with z hz
  rw [← hz, floerZerothOrder_def, map_sub]
  abel

end TauCeti.SymplecticForm
