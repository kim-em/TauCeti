/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's identity $`D_{A_0} u_0 = 0` and the projected Dirac equation on a manifold

Let $`X` be a Riemannian four-manifold with an almost complex structure $`J` and Kähler form
$`\omega(a, b) = \langle J a, b\rangle`, and let $`V` be a bundle of Clifford modules with Clifford
multiplication $`c`, multiplication by $`i` given by a parallel field $`J_V`, and a metric
connection $`\nabla` compatible with $`c` and with a metric connection $`\nabla^T` on $`TX`, torsion
free at the point considered, such as the Levi-Civita connection. Taubes's canonical spinor is a
unit section $`u_0` of the canonical line of $`W^+`, the $`-2i`-eigenline of $`c_2(\omega)`, and the
canonical connection $`A_0` is the one for which $`\nabla_{A_0} u_0` has no component along the
complex line $`\mathbb{C} u_0`, the connection
$`\nabla' = \nabla - \langle J_V u_0, \nabla u_0\rangle \otimes J_V` adapted to $`u_0`
({name}`CovariantDerivative.unitSectionConnection`). This file proves Taubes's identity

$`D_{A_0} u_0 = 0`  where $`d\omega = 0`

for the Dirac operator $`D_{A_0} = \sum_k c(e_k) \nabla'_{e_k}`
({name}`CovariantDerivative.diracOperator`), as a statement about actual covariant derivatives of
sections of $`V` and of $`TX`
({forward}`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`). The pointwise
algebra is {name}`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero`,
which takes the derivatives of $`u_0` and of $`\omega` as data; here they are produced from the
bundle data.

*The canonical line in vector form.* On a positive half-spinor $`u`, the eigenvalue equation
$`c_2(\omega) u = -2i u` is equivalent to the identity $`c(J v) u = i c(v) u` for every tangent
vector $`v` ({name}`TauCeti.AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply` and its
converse
{name}`TauCeti.AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply`).
The vector form involves Clifford multiplication by vectors only, so it is differentiated by the
Leibniz rule of a Clifford-compatible connection alone: along $`w`, with $`\theta = \nabla^T_w J`,

$`c(\theta a) u + c(J a) \nabla_w u = J_V c(a) \nabla_w u`.

* *Back to two-forms.* Expanding $`c_2` in an orthonormal frame,
  $`2 c_2(x) z = \sum_j c(e_j) c(A e_j) z` when $`x` represents $`\langle A \cdot, \cdot\rangle`
  ({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.OrthonormalBasis")}`CliffordAlgebra.two_smul_bivectorExterior_apply_eq_sum`),
  the differentiated vector identity gives the differentiated eigenvalue equation
  $`c_2(\Theta) u + c_2(\omega) \psi = -2i \psi`, where $`\Theta` represents
  $`\langle \theta \cdot, \cdot\rangle` and $`\psi = \nabla_w u`
  ({name (full := TauCeti.AlmostComplexStructure.bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq)}`bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq`
  in {name}`TauCeti.AlmostComplexStructure`).
* *Chirality.* Since $`\omega` is self-dual, $`c_2(\omega)` kills $`W^-`, so a solution $`\psi` of
  that equation is a positive half-spinor
  ({name}`CliffordAlgebra.mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq`): no parallel
  chirality element is assumed.
* *The derivatives of $`J` and $`\omega`.* Since $`J^2 = -1`, $`\nabla^T_w J` anticommutes with $`J`
  ({name}`CovariantDerivative.hom_apply_apply_anticomm`), and for a metric $`\nabla^T` the covariant
  derivative of $`\omega` is $`(\nabla^T_w \omega)(a, b) = \langle (\nabla^T_w J) a, b\rangle`
  ({name}`CovariantDerivative.IsMetricCompatible.continuousAlternatingMap_apply_eq_inner_hom_apply`).
  At a torsion-free point the alternating sum of $`\nabla^T \omega` is $`d\omega`
  ({name}`CovariantDerivative.twoVectorAlternatingSum_eq_mextDeriv`).
* *The adapted connection.* $`\nabla'_w u_0` is orthogonal to $`u_0` and to $`J_V u_0`
  ({name}`CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero`,
  {name}`CovariantDerivative.inner_unitSectionConnection_apply_self_apply_eq_zero`), and it still
  satisfies the differentiated vector identity.

Read at the point in a Clifford frame $`(\tau, \kappa)` of a model Clifford module, carrying $`c` to
the model Clifford multiplication, $`J_V` to $`i` and $`J` to a model complex structure with a
positively oriented unitary frame, these are the hypotheses of the pointwise algebra
({name}`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq`). No integrability of
$`J` is used: only the alternation $`d\omega` of the intrinsic torsion $`\nabla^T \omega` enters.

*The projected Dirac equation.* Taubes writes a positive spinor as $`\alpha u_0 + \beta`, with
$`\alpha` a complex function and $`\beta` a section, and the connection on $`V` as
$`\nabla'' = \nabla' + b \otimes J_V` for a real one-form $`b`, so that
$`\nabla'' (\alpha u_0) = (d\alpha + i b \alpha) u_0 + \alpha \nabla' u_0`. With $`D_{A_0} u_0 = 0`,
the Dirac equation $`D_{\nabla''} (\alpha u_0 + \beta) = 0` reads
$`\sum_k c(e_k) (d\alpha + i b \alpha)(e_k) u_0 = -D_{\nabla''} \beta`, and Clifford multiplication
on the canonical line sees only the complex-antilinear part $`\bar\partial_b \alpha` of
$`d\alpha + i b \alpha`
({name}`TauCeti.SeibergWitten.two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero`).
Hence $`2 \|\bar\partial_b \alpha\| = \|D_{\nabla''} \beta\|` at every point where
$`D_{A_0} u_0 = 0`
({forward}`TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero`),
and $`\|\bar\partial_b \alpha\| \le |\nabla'' \beta|`, with
$`|\nabla'' \beta|^2 = \sum_k \|\nabla''_{e_k} \beta\|^2` in any orthonormal frame
({forward}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`). These use
Taubes's identity only through its conclusion, which it supplies at a point where $`d\omega = 0`:
{forward}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero`.
This is the pointwise input $`|\bar\partial_a \alpha| \le c (|\nabla\beta| + |\beta|)` of Taubes's
$`L^2` bound on $`\bar\partial_a \alpha`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.L2Bounds")}`TauCeti.SeibergWitten.integral_norm_sq_le_of_norm_le_mul_add_norm`),
with $`c = 1`. For fields on a flat chart with the connection $`d + i b` the same bound is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Canonical.FlatChart")}`TauCeti.SeibergWitten.norm_covariantDBar_le_of_flatDirac_eq_zero`;
here the covariant derivatives are those of an arbitrary metric Clifford connection on a bundle over
a manifold.

*The canonical component.* When the reference connection $`\nabla` is itself adapted to $`u` at $`x`
and $`D_\nabla u = 0` there, the canonical component of a spinor $`\chi` is $`P \chi = \alpha u` for
the projection $`P s = \langle u, s\rangle u + \langle J_V u, s\rangle J_V u` onto $`\mathbb{C} u`.
For $`\nabla' = \nabla + \theta \otimes J_V` its derivative is
$`\nabla'(P \chi) = (d\alpha + i \theta \alpha) u + \alpha \nabla u`
({forward}`TauCeti.SeibergWitten.covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero`), whose
squared Hilbert–Schmidt norm is at most
$`8 n |d\alpha + i \theta \alpha|^2 + 8 n |\nabla P|^2 |\chi|^2` in dimension $`n`
({forward}`TauCeti.SeibergWitten.innerCovariantDerivative_le_of_phaseForm_eq_zero`), and a solution
of $`D_{\nabla'} \chi = 0` has
$`|\bar\partial_\theta \alpha|^2 \le \langle \nabla'\beta, \nabla'\beta\rangle` for
$`\beta = \chi - P \chi`
({forward}`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero`). For
an arbitrary reference connection $`\nabla`, with adapted connection $`\nabla'` and
$`\nabla'' = \nabla' + b \otimes J_V`, the derivative
$`\nabla''(\alpha u) = (d\alpha + i b \alpha) u + \alpha \nabla'u` has squared Hilbert–Schmidt norm
at most $`2 n |d\alpha + i b \alpha|^2 + 2 n |\nabla'u|^2 |\alpha|^2`
({forward}`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`).

The construction of the spinor bundle, of $`u_0` and of the spin connection of $`A_0` of an actual
$`\mathrm{Spin}^c` structure is not done here: the statements are for an abstract Clifford module
bundle with a unit section on its canonical line, as in
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation")}`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`.

## Main results

* {forward}`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`:
  $`D_{A_0} u_0 = 0` at a point where $`d\omega = 0`, for the connection adapted to a unit section
  $`u_0` of the canonical line.
* {forward}`TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero`:
  the projected Dirac equation $`2 \|\bar\partial_b \alpha\| = \|D \beta\|` for a solution
  $`\alpha u_0 + \beta` of the Dirac equation, where $`D_{A_0} u_0 = 0`.
* {forward}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`: the
  resulting bound $`\|\bar\partial_b \alpha\| \le |\nabla\beta|`, and its Hilbert–Schmidt form
  $`\|\bar\partial_b \alpha\|^2 \le \langle \nabla''\beta, \nabla''\beta\rangle`
  ({forward}`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero`).
* The same bound at a point where $`d\omega = 0`, from Taubes's identity, is
  {forward}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero`
* {forward}`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero`: the
  same bound $`|\bar\partial_\theta \alpha|^2 \le \langle \nabla'\beta, \nabla'\beta\rangle` for the
  canonical decomposition $`\chi = P \chi + \beta`.
* {forward}`TauCeti.SeibergWitten.innerCovariantDerivative_le_of_phaseForm_eq_zero`: the bound on
  the derivative of the canonical component $`P \chi`.
* {forward}`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`: the bound on the
  derivative of $`\alpha u` for the twisted adapted connection $`\nabla''`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 2.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Bundle CliffordAlgebra FiberBundle Filter Module _root_.exteriorPower
open scoped RealInnerProductSpace InnerProductSpace Topology

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} {o : Orientation ℝ U (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) [FiniteDimensional ℂ W] {e : OrthonormalBasis (Fin 4) ℝ U}
  {J₀ : AlmostComplexStructure U}
  (hkl : 2 + 2 = finrank ℝ U) (h₀ : J₀ (e 0) = e 1) (h₂ : J₀ (e 2) = e 3)
  (he : e.toBasis.orientation = o)

/-! ### The identity on a manifold -/

section Manifold

open scoped ContDiff _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {cov : _root_.CovariantDerivative I F V}
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}

/-- *The derivative of the canonical-line identity.* If $`c(J v) u = J c(v) u` near {lean}`x`, for a
connection compatible with {lean}`c` and the connection on $`TM`, with {lean}`J` parallel at
{lean}`x`, then at {lean}`x` $`c((\nabla_w J) a) u + c(J a) \nabla_w u = J c(a) \nabla_w u`. -/
private theorem apply_hom_apply_add_apply_eq
    (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c y (JT y v) (u y) = J y (c y v (u y))) (w a : TangentSpace I x) :
    c x (covT.hom covT JT x w a) (u x) + c x (JT x a) (cov u x w) = J x (c x a (cov u x w)) := by
  set Y := extend E a
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E a
  have hJY : MDiffAt (T% fun y ↦ JT y (Y y)) x := hJT.clm_bundle_apply hY
  have h0 : cov (fun y ↦ c y (JT y (Y y)) (u y)) x = cov (fun y ↦ J y (c y (Y y) (u y))) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem (hcd hJY hu)
      (hcan.mono fun y hy ↦ hy (Y y))
  have h := congrArg (fun L ↦ L w) h0
  beta_reduce at h
  rw [hcomp.leibniz hJY hu w,
    CovariantDerivative.covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJs (hcd hY hu)
      hJpar w, hcomp.leibniz hY hu w,
    CovariantDerivative.covariantDerivative_clm_apply covT covT hJT hY w] at h
  simp only [Y, extend_apply_self, map_add, add_apply] at h
  rw [hcan.self_of_nhds] at h
  linear_combination (norm := module) h

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- *The covariant derivative of a closed Kähler form, read through an isometry.* For a metric
connection $`\nabla^T` torsion free at {lean}`x` and a two-form
$`\varphi(a, b) = \langle J a, b\rangle` near {lean}`x` closed at {lean}`x`, the two-vectors
$`\Theta v` reading $`\nabla^T_v \varphi` through {lean}`τ` represent
$`\langle (\nabla^T_v J) \cdot, \cdot\rangle` and have vanishing alternating sums. -/
private theorem exists_inner_ιMulti_eq_and_twoVectorAlternatingSum_eq_zero
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪JT y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) :
    ∃ Θ : U → ⋀[ℝ]^2 U,
      (∀ v a b, ⟪Θ v, ιMulti ℝ 2 ![a, b]⟫ = ⟪τ (covT.hom covT JT x (τ.symm v) (τ.symm a)), b⟫) ∧
        ∀ a b c, twoVectorAlternatingSum Θ a b c = 0 := by
  set Θ : U → ⋀[ℝ]^2 U := fun v ↦ (TauCeti.alternatingFormEquiv U 2).symm
    ((covT.continuousAlternatingMap (Fin 2) (CovariantDerivative.trivial ℝ) φ x
      (τ.symm v)).compContinuousLinearMap
        (τ.symm.toContinuousLinearEquiv : U →L[ℝ] TangentSpace I x)) with hΘ_def
  have hΘ' (v a b : U) : ⟪Θ v, ιMulti ℝ 2 ![a, b]⟫ =
      covT.continuousAlternatingMap (Fin 2) (CovariantDerivative.trivial ℝ) φ x (τ.symm v)
        ![τ.symm a, τ.symm b] := by
    rw [hΘ_def, TauCeti.inner_alternatingFormEquiv_symm_ιMulti,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> simp
  refine ⟨Θ, fun v a b ↦ ?_, fun a b c ↦ ?_⟩
  · rw [hΘ', hcovT.continuousAlternatingMap_apply_eq_inner_hom_apply hJT hφ hφJ,
      ← τ.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  · rw [covT.twoVectorAlternatingSum_eq_mextDeriv htor hφ (fun a ↦ τ.symm a)
      (fun a b c ↦ hΘ' a b c), hdφ]
    simp

include hQ hkl h₀ h₂ he in
/-- *Taubes's identity $`D_{A_0} u_0 = 0` on a manifold.* Let $`\nabla` be a metric connection on a
bundle {lean}`V` with Clifford multiplication {lean}`c`, compatible at {lean}`x` with {lean}`c` and
a metric connection $`\nabla^T` on $`TX` torsion free at {lean}`x`, and let $`J_V` be multiplication
by $`i`, parallel at {lean}`x`. Let {lean}`J` be an almost complex structure, with Kähler form
$`\varphi(a, b) = \langle J a, b\rangle` near {lean}`x` closed at {lean}`x`, and let {lean}`u` be a
section of unit length near {lean}`x` with $`c(J v) u = J_V c(v) u`, the canonical line written with
vectors. Read {lean}`x` in a Clifford frame $`(\tau, \kappa)` of a model Clifford module, in which
{lean}`c` is the model Clifford multiplication, $`J_V` is $`i`, {lean}`J` is a model complex
structure {lean}`J₀` with a positively oriented unitary frame {lean}`e`, and {lean}`u x` is a
positive half-spinor. Then the Dirac operator of the connection adapted to {lean}`u`
({name}`CovariantDerivative.unitSectionConnection`) vanishes on {lean}`u` at {lean}`x`: this is
$`D_{A_0} u_0 = 0` for Taubes's canonical spinor $`u_0` and canonical connection $`A_0`. -/
theorem diracOperator_unitSectionConnection_self_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hcov : cov.IsMetricCompatible)
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0) (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    (hJT₂ : ∀ y, (JT y).comp (JT y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪JT y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c y (JT y v) (u y) = J y (c y v (u y)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ) :
    (cov.unitSectionConnection J u).diracOperator c u x = 0 := by
  have hux : ‖u x‖ = 1 := hu₁.self_of_nhds
  have hJux : ‖J x (u x)‖ = 1 := by
    rw [← κ.norm_map, hκJ, norm_smul, κ.norm_map, hux]
    simp
  set u₀ := κ (u x)
  -- The model data at `x`.
  set ψ : U → W := fun v ↦ κ (cov.unitSectionConnection J u u x (τ.symm v)) with hψ_def
  set θ : U → U →ₗ[ℝ] U := fun v ↦
    (τ.toLinearEquiv.toLinearMap.comp
      ((covT.hom covT JT x (τ.symm v) : TangentSpace I x →L[ℝ] TangentSpace I x) :
        TangentSpace I x →ₗ[ℝ] TangentSpace I x)).comp τ.symm.toLinearEquiv.toLinearMap
  have hθ (v a : U) : θ v a = τ (covT.hom covT JT x (τ.symm v) (τ.symm a)) := by
    simp [θ]
  -- The derivatives of the almost complex structure and of the Kähler form, read in the model.
  have hτsJ (a : U) : τ.symm (J₀ a) = JT x (τ.symm a) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hτJ, LinearIsometryEquiv.apply_symm_apply]
  have hθJ (v a : U) : θ v (J₀ a) = -J₀ (θ v a) := by
    rw [hθ, hθ, hτsJ, CovariantDerivative.hom_apply_apply_anticomm hJT hJT₂, map_neg, hτJ]
  obtain ⟨Θ, hΘ, hdΘ⟩ := exists_inner_ιMulti_eq_and_twoVectorAlternatingSum_eq_zero hcovT htor hJT
    hφ hφJ hdφ τ
  simp only [← hθ] at hΘ
  -- The canonical line and the derivative of its defining identity, read in the model.
  have hJu₀ (a : U) : ρ (ι Q (J₀ a)) u₀ = Complex.I • ρ (ι Q a) u₀ := by
    have h := congrArg κ (hcan.self_of_nhds (τ.symm a))
    rwa [hκc, hκJ, hκc, hτJ, LinearIsometryEquiv.apply_symm_apply] at h
  have hψ (v a : U) :
      ρ (ι Q (θ v a)) u₀ + ρ (ι Q (J₀ a)) (ψ v) = Complex.I • ρ (ι Q a) (ψ v) := by
    have h := congrArg κ
      (apply_hom_apply_add_apply_eq hcomp hcd hJs hJpar hJT hu hcan (τ.symm v) (τ.symm a))
    rw [map_add, hκc, hκc, hκJ, hκc, hτJ, LinearIsometryEquiv.apply_symm_apply, ← hθ] at h
    simp only [hψ_def, CovariantDerivative.unitSectionConnection_apply, map_sub,
      LinearMap.map_smul_of_tower, hκJ, map_smul]
    linear_combination (norm := module)
      h - ((⟪J x (u x), cov u x (τ.symm v)⟫ : ℝ) * Complex.I) • hJu₀ a
  -- `∇'_w u` is orthogonal to `u` and to `J_V u`, so `ψ w` is Hermitian orthogonal to `u₀`.
  have hψu₀ (v : U) : ⟪u₀, ψ v⟫_ℂ = 0 := inner_map_map_eq_zero_of_isometry κ hκJ
    (CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero J u hcov
      (inner_apply_eq_neg_inner_apply_of_isometry κ hκJ) hu hu₁ _)
    (cov.inner_unitSectionConnection_apply_self_apply_eq_zero J u hJux _)
  have hmodel := sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq hQ hkl h₀ h₂ he hρ hW hu₀
    (by rw [κ.norm_map, hux]) hJu₀ hθJ hΘ hdΘ hψ hψu₀
  apply κ.injective
  rw [CovariantDerivative.map_diracOperator_eq_sum _ c τ κ (fun v s ↦ ρ (ι Q v) s) hκc u e,
    map_zero, ← hmodel]

/-! ### The projected Dirac equation on a manifold -/

section ProjectedDirac

/-! The projected Dirac equation uses only first derivatives, so it holds on a $`C^1` manifold. -/

omit [IsManifold I 2 M]
variable [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- *The covariant derivative of $`\alpha u_0 + \beta`.* For the connection
$`\nabla'' = \nabla' + b \otimes J_V`, with $`\nabla'` adapted to {lean}`u` and $`J_V` parallel for
$`\nabla` at {lean}`x` and squaring to $`-1` there, the covariant derivative of $`\alpha u + \beta`,
$`\alpha = f + i g`, is $`(d\alpha + i b \alpha) u + \alpha \nabla' u + \nabla'' \beta` at
{lean}`x`, where a complex number $`z` acts by
$`z s = \operatorname{Re} z \cdot s + \operatorname{Im} z \cdot J_V s`. -/
theorem covariantDerivative_smul_add_smul_add_apply_eq
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJJ : ∀ s, J x (J x s) = -s) {u : Π y : M, V y}
    (hu : MDiffAt (T% u) x) {cov' : _root_.CovariantDerivative I F V}
    {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (w : TangentSpace I x) :
    cov' (f • u + g • (fun y ↦ J y (u y)) + β) x w =
      ((L w).re • u x + (L w).im • J x (u x)) +
        (f x • cov.unitSectionConnection J u u x w +
          g x • J x (cov.unitSectionConnection J u u x w)) + cov' β x w := by
  set cov₁ := cov.unitSectionConnection J u
  -- `J_V` is parallel for the adapted connection at `x`.
  have hJu : MDiffAt (T% (fun y ↦ J y (u y))) x := hJs.clm_bundle_apply hu
  have hcov₁J : cov₁ (fun y ↦ J y (u y)) x w = J x (cov₁ u x w) := by
    simp only [cov₁, CovariantDerivative.unitSectionConnection_apply,
      CovariantDerivative.covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJs hu hJpar w,
      map_sub, map_smul]
  have hfu : MDiffAt (T% (f • u)) x := hf.smul_section hu
  have hgJu : MDiffAt (T% (g • fun y ↦ J y (u y))) x := hg.smul_section hJu
  rw [hcov', hcov' β, cov₁.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section hfu
    hgJu) hβ, cov₁.isCovariantDerivativeOnUniv.add hfu hgJu]
  simp only [add_apply, Pi.add_apply, Pi.smul_apply', map_add, map_smul,
    cov₁.isCovariantDerivativeOnUniv.leibniz_apply hu hf,
    cov₁.isCovariantDerivativeOnUniv.leibniz_apply hJu hg, hcov₁J, hJJ, hL]
  module

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
include hQ h₀ h₂ in
/-- *The projected Dirac equation on a manifold.* Let {lean}`u` be a unit vector of the canonical
line at {lean}`x`, $`c(J v) u = J_V c(v) u`, read in a Clifford frame $`(\tau, \kappa)` as in
{name}`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, and assume
$`D_{\nabla'} u = 0` at {lean}`x` for the connection $`\nabla'` adapted to {lean}`u`, as Taubes's
identity $`D_{A_0} u_0 = 0` gives where $`d\omega = 0`. Let $`\nabla''` be $`\nabla'` twisted at
{lean}`x` by a real covector {lean}`b`, $`\nabla''_w \sigma = \nabla'_w \sigma + b(w) J_V \sigma`,
as for the spin connection of $`A_0 + 2 i b`. Write a spinor as $`\alpha u_0 + \beta`, with
$`\alpha = f + i g` and $`\alpha u_0 = f u_0 + g J_V u_0`. If it solves the Dirac equation
$`D_{\nabla''} (\alpha u_0 + \beta) = 0` at {lean}`x`, then the complex-antilinear part {lean}`D` of
the covariant derivative $`L = d\alpha + i b \alpha` of $`\alpha`, $`D(w) = (L(w) + i L(J(w))) / 2`,
satisfies $`2 \|D\| = \|D_{\nabla''} \beta\|` at {lean}`x`: this is the norm form of Taubes's
identity $`\sqrt{2}\, \bar\partial_b \alpha = -D_{\nabla''} \beta`. -/
theorem two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c x (JT x v) (u x) = J x (c x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hD₀ : (cov.unitSectionConnection J u).diracOperator c u x = 0)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2) :
    2 * ‖D‖ = ‖cov'.diracOperator c β x‖ := by
  set u₀ := κ (u x)
  have hJJ : ∀ s, J x (J x s) = -s := apply_apply_eq_neg_of_isometry κ hκJ
  -- A complex multiple `z • s = Re z • s + Im z • J_V s`, read through `κ`.
  have hκz (z : ℂ) (s : V x) : κ (z.re • s + z.im • J x s) = z • κ s := by
    rw [map_add, map_smul, map_smul, hκJ]
    conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul]
  -- The Dirac operator of any connection, read in the model frame `e`.
  have hDe (cov'' : _root_.CovariantDerivative I F V) (σ : Π y : M, V y) :
      κ (cov''.diracOperator c σ x) = ∑ k, ρ (ι Q (e k)) (κ (cov'' σ x (τ.symm (e k)))) :=
    CovariantDerivative.map_diracOperator_eq_sum _ c τ κ (fun v s ↦ ρ (ι Q v) s) hκc σ e
  -- The Dirac equation, read in the model frame `e`.
  set α : ℂ := ⟨f x, g x⟩
  have hκα (s : V x) : κ (f x • s + g x • J x s) = α • κ s := hκz α s
  set w : Fin 4 → W := fun k ↦ α • κ (cov.unitSectionConnection J u u x (τ.symm (e k))) +
    κ (cov' β x (τ.symm (e k)))
  have hdirac' : ∑ k, ρ (ι Q (e k)) (L (τ.symm (e k)) • u₀ + w k) = 0 := by
    rw [← map_zero κ, ← hdirac, hDe]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariantDerivative_smul_add_smul_add_apply_eq hJs hJpar hJJ hu hcov' hf hg hβ hL,
      map_add κ, map_add κ, hκz, hκα, add_assoc]
  -- The model identity, with the canonical line cut out by `J₀`.
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hJu₀ (a : U) : ρ (ι Q (J₀ a)) u₀ = Complex.I • ρ (ι Q a) u₀ := by
    have h := congrArg κ (hcan (τ.symm a))
    rwa [hκc, hκJ, hκc, hτJ, LinearIsometryEquiv.apply_symm_apply] at h
  have hτsJ (a : U) : τ.symm (J₀ a) = JT x (τ.symm a) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hτJ, LinearIsometryEquiv.apply_symm_apply]
  have hP : cliffordProjection o ρ J₀.kahlerForm ⟨u₀, hu₀⟩ = ⟨u₀, hu₀⟩ :=
    (cliffordProjection_kahlerForm_apply_eq_self_iff hQ hJ).2 hJu₀
  set Lτ : U →L[ℝ] ℂ := L.comp τ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq := two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero hQ hJ e
    (L := fun v ↦ L (τ.symm v)) (D := D.comp τ.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (g₁ := (InnerProductSpace.toDual ℝ U).symm (Complex.reCLM.comp Lτ))
    (p := (InnerProductSpace.toDual ℝ U).symm (Complex.imCLM.comp Lτ))
    (fun v ↦ by simp [Lτ]) (fun v ↦ by simp [Lτ]) hρ hP (fun v ↦ by simp [hD, hτsJ]) hdirac'
  -- The `u₀`-part of the remainder is `α D_{A₀} u₀`, which vanishes by hypothesis.
  have hD₁ := congrArg κ hD₀
  rw [hDe, map_zero] at hD₁
  have hsum : ∑ k, ρ (ι Q (e k)) (w k) = κ (cov'.diracOperator c β x) := by
    simp only [w, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hDe, hD₁,
      smul_zero, zero_add]
  rw [hsum, κ.norm_map, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] at heq
  simpa [u₀, hu₁] using heq

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
include hQ h₀ h₂ in
/-- *$`|\bar\partial_b \alpha| \le |\nabla\beta|` on a manifold.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero`, among
them $`D_{A_0} u_0 = 0` at {lean}`x`, the complex-antilinear part {lean}`D` of the covariant
derivative $`d\alpha + i b \alpha` of $`\alpha` is bounded by the covariant derivative of {lean}`β`:
$`\|D\| \le \left(\sum_k \|\nabla''_{e'_k} \beta\|^2\right)^{1/2}` for every orthonormal frame
{lean}`e'` of the tangent space at {lean}`x`. -/
theorem norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c x (JT x v) (u x) = J x (c x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hD₀ : (cov.unitSectionConnection J u).diracOperator c u x = 0)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) :
    ‖D‖ ≤ √(∑ k, ‖cov' β x (e' k)‖ ^ 2) := by
  have heq := two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs
    hJpar hu hu₁ hcan τ κ hκc hκJ hτJ hu₀ hD₀ hcov' hf hg hβ hdirac hL hD
  -- Each `c(e'ₖ)` is an isometry, and Cauchy–Schwarz bounds `∑ₖ ‖∇''_{e'ₖ} β‖` by `2 |∇''β|`.
  have hy := norm_sum_ι_apply_le_sqrt_card_mul_sqrt hQ hρ (e'.map τ)
    (fun k ↦ κ (cov' β x (e' k)))
  rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq two_pos.le] at hy
  simp only [OrthonormalBasis.map_apply, κ.norm_map, ← hκc, ← map_sum,
    ← CovariantDerivative.diracOperator_eq_sum] at hy
  linarith

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
include hQ h₀ h₂ in
/-- *$`|\bar\partial_b \alpha|^2 \le |\nabla\beta|^2` on a manifold, with the Hilbert–Schmidt norm.*
Under the hypotheses of
{name}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`, the
complex-antilinear part {lean}`D` of the covariant derivative $`d\alpha + i b \alpha` of $`\alpha`
satisfies $`\|D\|^2 \le \langle \nabla''\beta, \nabla''\beta\rangle` at {lean}`x`, the squared
Hilbert–Schmidt norm of $`\nabla''\beta` ({name}`CovariantDerivative.innerCovariantDerivative`). -/
theorem norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c x (JT x v) (u x) = J x (c x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hD₀ : (cov.unitSectionConnection J u).diracOperator c u x = 0)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2) :
    ‖D‖ ^ 2 ≤ cov'.innerCovariantDerivative β β x := by
  have h := norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs hJpar hu hu₁
    hcan τ κ hκc hκJ hτJ hu₀ hD₀ hcov' hf hg hβ hdirac hL hD (e.map τ.symm)
  have hsum : cov'.innerCovariantDerivative β β x = ∑ k, ‖cov' β x (e.map τ.symm k)‖ ^ 2 := by
    simp only [cov'.innerCovariantDerivative_eq_sum β β x (e.map τ.symm),
      real_inner_self_eq_norm_sq]
  rw [hsum, ← Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖cov' β x (e.map τ.symm k)‖)]
  exact pow_le_pow_left₀ (norm_nonneg D) h 2

/-! ### The canonical component of a spinor -/

section CanonicalComponent

open CovariantDerivative

omit [FiniteDimensional ℂ W] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- *The covariant derivative of the canonical component.* Let $`\nabla` be a connection with
{lean}`J` parallel at {lean}`x` and squaring to $`-1` there, adapted at {lean}`x` to a section
{lean}`u` ($`\nabla u \perp J u`), let {lean}`P` be the projection onto $`\mathbb{C} u`, and let
$`\nabla' = \nabla + \theta \otimes J`. For a section $`\chi` differentiable at {lean}`x`, write
$`P \chi = f u + g J u` with $`\alpha = f + i g`, $`f = \langle u, \chi\rangle`,
$`g = \langle J u, \chi\rangle`, and let $`L = d\alpha + i \theta \alpha`. Then
$`\nabla'_w (P \chi) = L(w) u + \alpha \nabla_w u` at {lean}`x`, where a complex number $`z` acts by
$`z s = \operatorname{Re} z \cdot s + \operatorname{Im} z \cdot J s`. -/
theorem covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJJ : ∀ s, J x (J x s) = -s) {u : Π x : M, V x}
    (hu : MDiffAt (T% u) x) {P : Π x : M, V x →L[ℝ] V x}
    (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
    (hphase : cov.phaseForm J u x = 0) (θ : SmoothForm I M ℝ 1) {σ : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
    (w : TangentSpace I x) :
    cov.addOneForm (smulRightOneForm θ J) (fun y ↦ P y (σ y)) x w =
      ((L w).re • u x + (L w).im • J x (u x)) +
        (⟪u x, σ x⟫ • cov u x w + ⟪J x (u x), σ x⟫ • J x (cov u x w)) := by
  set f : M → ℝ := fun y ↦ ⟪u y, σ y⟫
  set g : M → ℝ := fun y ↦ ⟪J y (u y), σ y⟫
  have hφ : (fun y ↦ P y (σ y)) = f • u + g • (fun y ↦ J y (u y)) + fun _ ↦ 0 := by
    funext y
    simp [hPu, f, g]
  have hL' (w : TangentSpace I x) : L w =
      ⟨mvfderiv I f x w - SmoothForm.degreeOneEquiv θ x w * g x,
        mvfderiv I g x w + SmoothForm.degreeOneEquiv θ x w * f x⟩ := by
    rw [hL, SmoothForm.degreeOneEquiv_apply_apply_vec]
  -- `∇'` is `∇ + θ ⊗ J`, with `∇` its own adapted connection at `x`.
  rw [hφ, covariantDerivative_smul_add_smul_add_apply_eq hJs hJpar hJJ hu
    (addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_add_of_phaseForm_eq_zero cov J u θ
      hphase) (MDifferentiableAt.inner_bundle hu hσ)
    (MDifferentiableAt.inner_bundle (hJs.clm_bundle_apply hu) hσ)
    (mdifferentiableAt_zeroSection ..) hL' w,
    unitSectionConnection_apply_of_phaseForm_eq_zero _ J u hphase, ← Pi.zero_def,
    (cov.addOneForm (smulRightOneForm θ J)).zero]
  simp

omit [FiniteDimensional ℂ W]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- *The covariant derivative of the canonical component, in norm.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero`, for a metric
connection $`\nabla`, a unit section {lean}`u` and a field {lean}`J` of skew-adjoint endomorphisms,
in squared Hilbert–Schmidt norm,

$`|\nabla'(P \chi)|^2 \le 8 n |L|^2 + 8 n |\nabla P|^2 |\chi|^2`

at {lean}`x`, for $`n` the dimension of {lean}`M`, with $`|L|` and $`|\nabla P|` operator norms,
since $`\nabla u = (\nabla P) u`
({name}`CovariantDerivative.IsMetricCompatible.norm_le_norm_hom_of_phaseForm_eq_zero`). -/
theorem innerCovariantDerivative_le_of_phaseForm_eq_zero
    (hcov : cov.IsMetricCompatible)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJ : ∀ y (a b : V y), ⟪J y a, b⟫ = -⟪a, J y b⟫)
    (hJJ : ∀ s, J x (J x s) = -s) {u : Π x : M, V x} (hu : MDiffAt (T% u) x)
    (hu₁ : ∀ x, ‖u x‖ = 1) {P : Π x : M, V x →L[ℝ] V x}
    (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (P y)) x)
    (hphase : cov.phaseForm J u x = 0) (θ : SmoothForm I M ℝ 1) {σ : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩) :
    (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun y ↦ P y (σ y))
        (fun y ↦ P y (σ y)) x ≤
      8 * finrank ℝ E * ‖L‖ ^ 2 + 8 * finrank ℝ E * ‖cov.hom cov P x‖ ^ 2 * ‖σ x‖ ^ 2 := by
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hJn := norm_apply_of_skew_of_sq_neg_id (hJ x) hJJ
  have hdu := hcov.norm_le_norm_hom_of_phaseForm_eq_zero J u hJ hu hu₁ hPu hP hphase
  have hf : |⟪u x, σ x⟫| ≤ ‖σ x‖ := by simpa [hu₁ x] using abs_real_inner_le_norm (u x) (σ x)
  have hg : |⟪J x (u x), σ x⟫| ≤ ‖σ x‖ := by
    simpa [hJn, hu₁ x] using abs_real_inner_le_norm (J x (u x)) (σ x)
  -- `|∇'_w (P χ)| ≤ 2 |L| |w| + 2 |∇P| |χ| |w|`.
  have hop : ‖cov' (fun y ↦ P y (σ y)) x‖ ≤ 2 * ‖L‖ + 2 * (‖cov.hom cov P x‖ * ‖σ x‖) := by
    refine (cov' _ x).opNorm_le_bound (by positivity) fun w ↦ ?_
    have huw : ‖cov u x w‖ ≤ ‖cov.hom cov P x‖ * ‖w‖ :=
      ((cov u x).le_opNorm w).trans (by gcongr)
    rw [covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero hJs hJpar hJJ hu hPu hphase θ hσ hL]
    calc _ ≤ ‖(L w).re • u x + (L w).im • J x (u x)‖ +
          ‖⟪u x, σ x⟫ • cov u x w + ⟪J x (u x), σ x⟫ • J x (cov u x w)‖ :=
          norm_add_le _ _
      _ ≤ (|(L w).re| + |(L w).im|) +
          (|⟪u x, σ x⟫| * ‖cov u x w‖ + |⟪J x (u x), σ x⟫| * ‖cov u x w‖) := by
        gcongr
        · refine (norm_add_le _ _).trans ?_
          simp [norm_smul, hu₁ x, hJn]
        · refine (norm_add_le _ _).trans ?_
          simp [norm_smul, hJn]
      _ ≤ (‖L w‖ + ‖L w‖) + (‖σ x‖ * ‖cov u x w‖ + ‖σ x‖ * ‖cov u x w‖) := by
        gcongr
        exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]
      _ ≤ (‖L‖ * ‖w‖ + ‖L‖ * ‖w‖) +
          (‖σ x‖ * (‖cov.hom cov P x‖ * ‖w‖) + ‖σ x‖ * (‖cov.hom cov P x‖ * ‖w‖)) := by
        gcongr <;> exact L.le_opNorm w
      _ = _ := by ring
  exact (cov'.innerCovariantDerivative_self_le_of_norm_le_add _ x hop).trans_eq (by ring)

omit [FiniteDimensional ℂ W]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- *The covariant derivative of $`\alpha u`, in norm.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.covariantDerivative_smul_add_smul_add_apply_eq`, let {lean}`u x` be a
unit vector and {lean}`J` skew-adjoint at {lean}`x`. For the connection $`\nabla''` equal at
{lean}`x` to $`\nabla' + b \otimes J`, with $`\nabla'` the connection adapted to {lean}`u`, the
derivative of $`\alpha u = f u + g J u` satisfies, in squared Hilbert–Schmidt norm,

$`|\nabla''(\alpha u)|^2 \le 2 n |L|^2 + 2 n |\nabla'u|^2 |\alpha u|^2`

at {lean}`x`, for $`n` the dimension of {lean}`M` and the operator norms $`|L|` and $`|\nabla'u|`:
the two summands of $`\nabla''_w (\alpha u) = L(w) u + \alpha \nabla'_w u` have norms $`|L(w)|` and
$`|\alpha| |\nabla'_w u|`. -/
theorem innerCovariantDerivative_smul_add_smul_le
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJ : ∀ a b : V x, ⟪J x a, b⟫ = -⟪a, J x b⟫)
    (hJJ : ∀ s, J x (J x s) = -s) {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩) :
    cov'.innerCovariantDerivative (f • u + g • fun y ↦ J y (u y))
        (f • u + g • fun y ↦ J y (u y)) x ≤
      2 * finrank ℝ E * ‖L‖ ^ 2 + 2 * finrank ℝ E * ‖cov.unitSectionConnection J u u x‖ ^ 2 *
        ‖(f • u + g • fun y ↦ J y (u y)) x‖ ^ 2 := by
  set du := cov.unitSectionConnection J u u x
  set φ : Π y : M, V y := f • u + g • fun y ↦ J y (u y)
  -- `s` and `J s` are orthogonal of the same norm.
  have hnorm := norm_smul_add_smul_apply_sq_of_skew_of_sq_neg_id hJ hJJ
  have hφx : ‖φ x‖ ^ 2 = f x ^ 2 + g x ^ 2 := by
    simp only [φ, Pi.add_apply, Pi.smul_apply']
    rw [hnorm, hu₁, one_pow, mul_one]
  -- `∇''_w (α u) = L(w) u + α ∇'_w u`: the formula for `α u + β` at `β = 0`.
  have hφ (w : TangentSpace I x) : cov' φ x w =
      ((L w).re • u x + (L w).im • J x (u x)) + (f x • du w + g x • J x (du w)) := by
    have h := covariantDerivative_smul_add_smul_add_apply_eq hJs hJpar hJJ hu hcov' hf hg
      (mdifferentiableAt_zeroSection ..) hL w
    rw [← Pi.zero_def, add_zero, cov'.zero] at h
    simp only [Pi.zero_apply, zero_apply, add_zero] at h
    exact h
  -- The two summands of `∇''_w (α u)` have norms `|L(w)|` and `|α| |∇'_w u|`.
  have hop : ‖cov' φ x‖ ≤ ‖L‖ + ‖du‖ * ‖φ x‖ := by
    refine (cov' φ x).opNorm_le_bound (by positivity) fun w ↦ ?_
    have h₁ : ‖(L w).re • u x + (L w).im • J x (u x)‖ = ‖L w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm, hu₁, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    have h₂ : ‖f x • du w + g x • J x (du w)‖ = ‖φ x‖ * ‖du w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hnorm, mul_pow, hφx]
    rw [hφ]
    calc _ ≤ ‖L w‖ + ‖φ x‖ * ‖du w‖ := (norm_add_le _ _).trans_eq (by rw [h₁, h₂])
      _ ≤ ‖L‖ * ‖w‖ + ‖φ x‖ * (‖du‖ * ‖w‖) := by gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  exact (cov'.innerCovariantDerivative_self_le_of_norm_le_add φ x hop).trans_eq (by ring)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
include hQ h₀ h₂ in
/-- *The projected Dirac equation for the canonical decomposition*:
$`|\bar\partial_a \alpha| \le |\nabla'\beta|` at {lean}`x`. Under the hypotheses of
{name}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`, let the
reference connection $`\nabla` be adapted to {lean}`u` at {lean}`x` with $`D_\nabla u = 0` there,
let {lean}`P` be the projection onto $`\mathbb{C} u`, and let $`\chi` solve the Dirac equation of
$`\nabla' = \nabla + \theta \otimes J` at {lean}`x`. Write
$`\alpha = \langle u, \chi\rangle + i \langle J u, \chi\rangle`, let
$`L = d\alpha + i \theta \alpha` be its covariant derivative and {lean}`D` the complex-antilinear
part of {lean}`L`. Then $`|D|^2 \le \langle \nabla'\beta, \nabla'\beta\rangle` at {lean}`x`, for the
Hilbert–Schmidt norm of the derivative of $`\beta = \chi - P \chi`. -/
theorem norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c x (JT x v) (u x) = J x (c x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hphase : cov.phaseForm J u x = 0) (hD₀ : cov.diracOperator c u x = 0)
    {P : Π y : M, V y →L[ℝ] V y}
    (hPu : ∀ y s, P y s = ⟪u y, s⟫ • u y + ⟪J y (u y), s⟫ • J y (u y))
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (θ : SmoothForm I M ℝ 1) {σ : Π y : M, V y} (hσ : MDiffAt (T% σ) x)
    (hD : (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
    (hDL : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2) :
    ‖D‖ ^ 2 ≤ (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
      (fun y ↦ σ y - P y (σ y)) (fun y ↦ σ y - P y (σ y)) x := by
  have hβ : MDiffAt (T% (fun y ↦ σ y - P y (σ y))) x :=
    mdifferentiableAt_sub_section hσ (hP.clm_bundle_apply hσ)
  -- `∇` agrees with its adapted connection at `x`, so `D_∇ u = 0` is `D_{A₀} u₀ = 0` there.
  have hD₀' : (cov.unitSectionConnection J u).diracOperator c u x = 0 := by
    simp [diracOperator_unitSectionConnection, hphase, hD₀, LinearIsometryEquiv.map_zero]
  have hsplit : (fun y ↦ ⟪u y, σ y⟫) • u + (fun y ↦ ⟪J y (u y), σ y⟫) • (fun y ↦ J y (u y)) +
      (fun y ↦ σ y - P y (σ y)) = σ := by
    funext y
    simp [hPu]
  exact norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs hJpar hu
    hu₁ hcan τ κ hκc hκJ hτJ hu₀ hD₀'
    (addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_add_of_phaseForm_eq_zero cov J u θ
      hphase) (MDifferentiableAt.inner_bundle hu hσ)
    (MDifferentiableAt.inner_bundle (hJs.clm_bundle_apply hu) hσ) hβ
    (by rw [hsplit]; exact hD) (L := L)
    (fun w ↦ by rw [hL, SmoothForm.degreeOneEquiv_apply_apply_vec]) hDL

end CanonicalComponent

end ProjectedDirac

include hQ hkl h₀ h₂ he in
/-- *On an almost Kähler manifold $`|\bar\partial_b \alpha| \le |\nabla\beta|`.* Under the
hypotheses of {name}`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, at a
point where $`d\omega = 0`, Taubes's identity $`D_{A_0} u_0 = 0` supplies the hypothesis of
{name}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`: for a solution
$`\alpha u_0 + \beta` of $`D_{\nabla''} (\alpha u_0 + \beta) = 0`, the complex-antilinear part
{lean}`D` of $`d\alpha + i b \alpha` satisfies
$`\|D\| \le \left(\sum_k \|\nabla''_{e'_k} \beta\|^2\right)^{1/2}` for every orthonormal frame
{lean}`e'` of the tangent space at {lean}`x`. -/
theorem norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hcov : cov.IsMetricCompatible)
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0) (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    (hJT₂ : ∀ y, (JT y).comp (JT y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪JT y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c y (JT y v) (u y) = J y (c y v (u y)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) :
    ‖D‖ ≤ √(∑ k, ‖cov' β x (e' k)‖ ^ 2) :=
  norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs hJpar hu
    hu₁.self_of_nhds hcan.self_of_nhds τ κ hκc hκJ hτJ hu₀
    (diracOperator_unitSectionConnection_self_eq_zero hQ hkl h₀ h₂ he hρ hW hcov hcovT htor hcomp
      hcd hJs hJpar hJT hJT₂ hφ hφJ hdφ hu hu₁ hcan τ κ hκc hκJ hτJ hu₀)
    hcov' hf hg hβ hdirac hL hD e'

end Manifold

end TauCeti.SeibergWitten
