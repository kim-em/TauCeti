/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.ScalarOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence of the curvature at a solution of the large-parameter equations

On a symplectic four-manifold Taubes writes the Seiberg–Witten equations perturbed by $`r \omega`
for the normalized spinor $`\chi` and a connection $`A_0 + 2 i \theta` on the determinant line,
whose spin connection is the twisted connection $`\nabla' = \nabla + \theta \otimes J`
({name}`CovariantDerivative.smulRightOneForm`), with $`\nabla` the spin connection of the reference
connection $`A_0` and $`J` the multiplication by $`i`. The equations are the Dirac equation
$`D' \chi = 0` and the curvature equation, which prescribes the self-dual part of $`d\theta`:

$`d\theta + \star d\theta = (r / 4) \sigma_\chi + \zeta`.

Here $`\sigma_\chi(u, w) = \langle \chi, c(u) c(w) J \chi \rangle` is the Clifford two-form of
$`\chi` ({name}`TauCeti.cliffordTwoForm`), which is $`4 q(\chi)` read on two-forms, and the field
$`\zeta` of bilinear forms collects the terms that do not involve $`\chi`: in Taubes's equation
$`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta` with $`\Psi = \sqrt{r} \chi`, read on real
forms as in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation`, it
is $`\eta - (r / 4) \omega`.

Bounds on divergences $`\sum_i (\nabla_{e_i} R)(\cdot, e_i)` of curvatures, there of the projected
connections, are hypotheses of the differentiated Weitzenböck inequalities behind Taubes's gradient
bound
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock")}`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`).
This file computes that divergence for the twisted connection $`\nabla'`. The covariant derivative
of the curvature is not controlled by the equations, but its divergence is. In dimension four the
divergence of the twisted curvature is that of $`\nabla` plus the contraction
$`\sum_i (\nabla^T_{e_i} (d\theta + \star d\theta))(\cdot, e_i)` times $`J`
({name}`CovariantDerivative.IsMetricCompatible`
{forward (full := TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul)}`sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`).
Since $`d\theta + \star d\theta` is alternating, this contraction is minus its divergence
$`\sum_i (\nabla^T_{e_i} (d\theta + \star d\theta))(e_i, \cdot)`, and at a solution of the Dirac
equation the divergence of $`\sigma_{\chi}` is the current $`2 \langle \nabla' \chi, J \chi \rangle`
({name}`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`),
which involves only the first derivative of $`\chi`. So, at a point $`x` with an orthonormal basis
$`(e_i)`, $`\sum_i (\nabla'_{e_i} R')(a, e_i) s` is

$`\sum_i (\nabla_{e_i} R)(a, e_i) s + \left(\sum_i (\nabla^T_{e_i} \zeta)(a, e_i) - (r / 2) \langle \nabla'_a \chi, J \chi \rangle\right) J s`

({forward}`TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`),
and the divergence of the twisted curvature is bounded by that of $`\nabla`, the contraction
$`\sum_i (\nabla^T_{e_i} \zeta)(a, e_i)` and $`(|r| / 2) \|J\| \|\nabla'_a \chi\| \|\chi\|`
({forward}`TauCeti.SeibergWitten.norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le`).
Where $`|\chi|` is bounded, as under Taubes's normalization $`|\chi|^2 \le 1 + O(1 / r)`, and the
divergence of $`R` and the contraction of $`\nabla^T \zeta` are $`O(r)`, this is a bound of the
shape $`O(r (|\nabla' \chi| + 1))` on the divergence of the curvature of $`\nabla'`. The field
$`\zeta` is not assumed alternating, so its contraction in the second slot need not be minus its
divergence.

## Main results

* {forward}`TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`:
  the divergence of the curvature of the twisted spin connection at a solution.
* {forward}`TauCeti.SeibergWitten.norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le`: its
  bound by the first derivative of the spinor.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Module
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative covT ∞]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  (hT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT) (ht : covT.torsion = 0)
  (hcov : cov.IsMetricCompatible) {x : M} (hcomp : cov.IsCliffordCompatibleAt covT c x)
  (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hskew : ∀ (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcl : ∀ y (v : TangentSpace I y) (s : V y), c y v (c y v s) = -⟪v, v⟫ • s)
  (hJskew : ∀ y (s t : V y), ⟪J y s, t⟫ = -⟪s, J y t⟫)
  (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ y, cov.hom cov J y = 0) {χ : Π y : M, V y} (hχ : MDiffAt (T% χ) x)
  (hD : (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
  {B ζ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
  (hB : ∀ y u w, B y u w = mextDeriv θ.val y ![u, w])
  (hσd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
      (cliffordTwoForm c J χ y)) x)
  (hζd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (ζ y)) x)
  [Fact (finrank ℝ (TangentSpace I x) = 4)] (o : Orientation ℝ (TangentSpace I x) (Fin 4))
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
  {e : ι → Π y : M, TangentSpace I y} (he : ∀ i, MDiffAt (T% (e i)) x) (hb : ∀ i, e i x = b i)
  (hon : ∀ i j, (fun y ↦ ⟪e i y, e j y⟫) =ᶠ[𝓝 x] fun _ ↦ ⟪b i, b j⟫) (r : ℝ)
  (hBζ : ∀ᶠ y in 𝓝 x, ∀ i j, B y (e i y) (e j y) +
    (2⁻¹ : ℝ) • ∑ k, ∑ l, o.volumeForm ![b i, b j, b k, b l] • B y (e k y) (e l y) =
      r / 4 * cliffordTwoForm c J χ y (e i y) (e j y) + ζ y (e i y) (e j y))
include hT ht hcov hcomp hcd hskew hcl hJskew hJc hJp hχ hD hB hσd hζd he hb hon hBζ

/-- *The divergence of the curvature at a solution of the large-parameter equations.* Let $`\nabla`
be a smooth metric connection on a bundle of Clifford modules, compatible at {lean}`x` with the
Clifford multiplication {lean}`c` and a smooth metric-compatible torsion-free connection $`\nabla^T`
on the tangent bundle, and let {lean}`J` be a smooth parallel field of skew-adjoint endomorphisms
commuting with {lean}`c` at {lean}`x`. Let {lean}`χ` solve the Dirac equation of
$`\nabla' = \nabla + \theta \otimes J` at {lean}`x`, and suppose that near {lean}`x`, in a local
frame $`(e_k)` with constant inner products and value an orthonormal basis $`(b_k)` of the oriented
four-dimensional $`T_x M`, the curvature equation
$`d\theta + \star d\theta = (r / 4) \sigma_\chi + \zeta` holds, with $`\sigma_{\chi}` the Clifford
two-form of {lean}`χ`. Then $`\sum_i (\nabla'_{b_i} R')(a, b_i) s` is

$`\sum_i (\nabla_{b_i} R)(a, b_i) s + \left(\sum_i (\nabla^T_{b_i} \zeta)(a, b_i) - (r / 2) \langle \nabla'_a \chi, J \chi \rangle\right) J s`.

The fields $`B = d\theta`, $`\sigma_{\chi}` and {lean}`ζ` are read as fields of bilinear forms. -/
theorem sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul
    (a : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x (b i) a (b i) s =
      ∑ i, cov.derivCurvatureTensor covT x (b i) a (b i) s +
        (∑ i, covT.derivBilinearTensor ζ x a (b i) (b i) -
          r / 2 * ⟪(cov.addOneForm (smulRightOneForm θ J)) χ x a, J x (χ x)⟫) • J x s := by
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set σ := cliffordTwoForm c J χ
  set Q : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := (r / 4) • σ + ζ
  have hσs : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (((r / 4) • σ) y)) x :=
    hσd.smul_const_section
  have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (Q y)) x :=
    mdifferentiableAt_add_section hσs hζd
  rw [hT.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul cov ht θ hJs hJp hB hQd
    o b he hb hon (hBζ.mono fun y hy i j ↦ by rw [hy i j]; simp [Q, σ]) a s]
  congr 2
  -- The derivative of `Q` splits into those of `σ` and `ζ`.
  have hQ (v u w : TangentSpace I x) : covT.derivBilinearTensor Q x u w v =
      r / 4 * covT.derivBilinearTensor σ x u w v + covT.derivBilinearTensor ζ x u w v := by
    rw [← bilinear_apply _ hQd, ← bilinear_apply _ hσd, ← bilinear_apply _ hζd,
      covT.bilinear.isCovariantDerivativeOnUniv.add hσs hζd,
      covT.bilinear.isCovariantDerivativeOnUniv.smul_const _ hσd]
    simp
  -- `σ` is alternating, so the sum is minus its divergence, the current of `χ`.
  have hdiv : ∑ i, covT.derivBilinearTensor σ x a (b i) (b i) =
      -(2 * ⟪cov' χ x a, J x (χ x)⟫) := by
    have hcov' : cov'.IsMetricCompatible := hcov.addOneForm_smulRightOneForm θ hJskew
    have hcomp' : cov'.IsCliffordCompatibleAt covT c x :=
      (isCliffordCompatibleAt_iff _ _ _).2 fun Y t hY ht' v ↦
        addOneForm_smulRightOneForm_clifford_apply θ hJc
          ((isCliffordCompatibleAt_iff _ _ _).1 hcomp hY ht' v)
    have hJd := (hJs x).mdifferentiableAt (by simp)
    have hJpar : cov'.hom cov' J x = 0 := by
      rw [hom_addOneForm_smulRightOneForm cov θ J hJd rfl]
      exact hJp x
    rw [← divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero covT hcov' hcomp' hχ
      hcd hJd hJpar hskew (hcl x) (hJskew x) hJc a hD,
      divergenceBilinearTensor_apply_eq_sum covT _ b a, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covT.derivBilinearTensor_apply_anticomm
      (fun y v w ↦ cliffordTwoForm_apply_swap (hcl y) (hJskew y) w v), neg_apply]
  simp only [hQ, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv]
  ring

/-- *The bound on the divergence of the curvature at a solution of the large-parameter equations.*
Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`, the
divergence of the curvature of the twisted spin connection $`\nabla'` is bounded by that of
$`\nabla`, the contraction $`\sum_i (\nabla^T_{b_i} \zeta)(a, b_i)` and the first derivative of
{lean}`χ`: $`\left\|\sum_i (\nabla'_{b_i} R')(a, b_i) s\right\|` is at most

$`\left\|\sum_i (\nabla_{b_i} R)(a, b_i) s\right\| + \left(\left|\sum_i (\nabla^T_{b_i} \zeta)(a, b_i)\right| + (|r| / 2) \|J\| \|\nabla'_a \chi\| \|\chi\|\right) \|J s\|`.
-/
theorem norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le
    (a : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ‖∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x (b i) a (b i) s‖ ≤
      ‖∑ i, cov.derivCurvatureTensor covT x (b i) a (b i) s‖ +
        (|∑ i, covT.derivBilinearTensor ζ x a (b i) (b i)| +
          |r| / 2 * ‖J x‖ * ‖(cov.addOneForm (smulRightOneForm θ J)) χ x a‖ * ‖χ x‖) *
            ‖J x s‖ := by
  rw [sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul hT ht hcov hcomp hcd hskew
    hcl hJskew hJc θ hJs hJp hχ hD hB hσd hζd o b he hb hon r hBζ a s]
  refine (norm_add_le _ _).trans ?_
  gcongr
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  refine (abs_sub _ _).trans ?_
  gcongr
  rw [abs_mul, abs_div, abs_two, mul_assoc, mul_assoc]
  gcongr
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm ‖J x‖, mul_assoc]
  gcongr
  simpa [mul_comm] using (J x).le_opNorm (χ x)

end TauCeti.SeibergWitten
