/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projected connection on the complex line of a unit section

Let $`V` be a real vector bundle with fibre inner products and a field $`J` of skew-adjoint complex
structures, so that $`V` is a Hermitian bundle with multiplication by $`i` given by $`J`, and let
$`u` be a section of unit vectors. The orthogonal projection onto the complex line
$`\mathbb{C} u = \mathbb{R} u \oplus \mathbb{R} J u` is

$`P(s) = \langle u, s \rangle u + \langle J u, s \rangle J u`.

For a connection $`\nabla`, the projected connection $`\nabla^P`
({name}`CovariantDerivative.projected`) restricts to a connection on this line. This file computes
it in the frame $`(u, J u)`. If $`\nabla` is metric and $`\nabla (J u) = J \nabla u`, then

$`\nabla^P u = \theta \otimes J u`,   $`\nabla^P (J u) = -\theta \otimes u`

({forward}`CovariantDerivative.projected_apply_self_of_apply_eq_inner_smul_add`,
{forward}`CovariantDerivative.projected_apply_apply_self_of_apply_eq_inner_smul_add`), where
$`\theta(v) = \langle J u, \nabla_v u \rangle` is the phase form of $`u`
({name}`CovariantDerivative.phaseForm`). Hence, writing a section of the line as $`\alpha u` with
$`\alpha = f + i g`, that is $`f u + g J u`,

$`\nabla^P_v (f u + g J u) = (df(v) - g \theta(v)) u + (dg(v) + f \theta(v)) J u`

({forward}`CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`): in the
frame $`u` the line carries the connection $`d + i \theta`, and
$`\nabla^P (\alpha u) = (d\alpha + i \theta \alpha) u`. In particular
$`|\nabla^P_v (\alpha u)| = |d\alpha(v) + i \theta(v) \alpha|`
({forward}`CovariantDerivative.norm_projected_smul_add_smul_apply_sq_of_apply_eq_inner_smul_add`),
and the Hilbert–Schmidt norm of $`\nabla^P (\alpha u)` is that of $`d\alpha + i \theta \alpha`
({forward}`CovariantDerivative.innerCovariantDerivative_projected_smul_add_smul_of_apply_eq_inner_smul_add`).

*Taubes's canonical connection.* In Taubes's analysis of the Seiberg–Witten equations on a
symplectic four-manifold, $`u = u_0` is the canonical spinor spanning the trivial summand of
$`W^+ = \mathbb{C} \oplus K^{-1}`, and a solution is written $`\psi = \alpha u_0 + \beta`; its two
components satisfy a coupled system for the projected connection
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.System")}`TauCeti.SeibergWitten.roughLaplacian_projected_sub_smul_eq_canonical`).
The canonical connection $`A_0` is the connection adapted to $`u_0`
({name}`CovariantDerivative.unitSectionConnection`), whose phase form vanishes. So the projected
connection of the canonical connection makes $`u_0` and $`J u_0` parallel
({forward}`CovariantDerivative.projected_unitSectionConnection_apply_self_eq_zero`,
{forward}`CovariantDerivative.projected_unitSectionConnection_apply_apply_self_eq_zero`): on the
canonical line, $`A_0` is the trivial connection in the frame $`u_0`. For the spin connection of
$`A_0 + 2 i b`, the twist $`\nabla' + b \otimes J` of the adapted connection $`\nabla'`, the phase
form of $`u_0` is $`b`, so that $`\nabla^P u_0 = b \otimes J u_0` and
$`\nabla^P (J u_0) = -b \otimes u_0`
({forward}`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_self`,
{forward}`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_apply_self`), and

$`\nabla^P (\alpha u_0) = (d\alpha + i b \alpha) u_0 = (\nabla_b \alpha) u_0`

({forward}`CovariantDerivative.projected_addOneForm_unitSectionConnection_smul_add_smul_apply`): the
canonical component of the projected connection is the covariant derivative $`\nabla_a \alpha` of
the coefficient $`\alpha`, for the connection $`a = i b` on the twisting line, the form in which
Taubes states his bounds. For the canonical connection itself the projected rough Laplacian on the
canonical line is the scalar Laplacian of the coefficients,
$`(\nabla^P)^* \nabla^P (f u_0 + g J u_0) = -(\Delta f) u_0 - (\Delta g) J u_0`
({forward}`CovariantDerivative.roughLaplacian_projected_unitSectionConnection_smul_add_smul`), with
the Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}`. For the spin
connection of $`A_0 + 2 i b` it is the magnetic Laplacian of the coefficient, which turns the
equation of the canonical component of Taubes's projected system into a scalar equation for
$`\alpha`.

*The magnetic Laplacian.* For the twisted connection $`\nabla'' = \nabla' + b \otimes J`, the frame
rotates along the metric dual $`b^\sharp` of $`b`: $`{\nabla''}^P_v u_0 = b(v) J u_0` and
$`{\nabla''}^P_v (J u_0) = -b(v) u_0`. The rough Laplacian of such a rotating pair is
$`\|b^\sharp\|^2 u_0 - (\operatorname{div} b^\sharp) J u_0`
({name}`CovariantDerivative.roughLaplacian_eq_of_apply_eq_inner_smul`, a case of
{name}`CovariantDerivative.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul`), and
with the Leibniz rule this gives the projected rough Laplacian on the canonical line,

$`({\nabla''}^P)^* {\nabla''}^P (f u_0 + g J u_0) = (-\Delta f + 2\, dg(b^\sharp) + (\operatorname{div} b^\sharp) g + |b^\sharp|^2 f) u_0`
$`{} + (-\Delta g - 2\, df(b^\sharp) - (\operatorname{div} b^\sharp) f + |b^\sharp|^2 g) J u_0`

({forward}`CovariantDerivative.roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul`,
which needs only a $`C^1` metric on the tangent bundle). In complex notation
$`({\nabla''}^P)^* {\nabla''}^P (\alpha u_0) = (\nabla_b^* \nabla_b \alpha) u_0`, where
$`\nabla_b^* \nabla_b \alpha = -\Delta \alpha - 2 i\, d\alpha(b^\sharp) - i (\operatorname{div} b^\sharp) \alpha + |b^\sharp|^2 \alpha`
is the magnetic Laplacian of the connection $`\nabla_b = d + i b` on the coefficient. So on the
canonical line the projected rough Laplacian of the twisted connection is a scalar operator on the
coefficient $`\alpha`, the form in which Taubes uses the canonical component of the projected
equations.

## Main results

* {forward}`CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`: the
  projected connection on $`\mathbb{C} u` is $`d + i \theta` in the frame $`u`.
* {forward}`CovariantDerivative.innerCovariantDerivative_projected_smul_add_smul_of_apply_eq_inner_smul_add`:
  its Hilbert–Schmidt norm.
* {forward}`CovariantDerivative.projected_unitSectionConnection_apply_self_eq_zero`: the projected
  connection of the adapted connection makes $`u` parallel.
* {forward}`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_self`,
  {forward}`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_apply_self`: for
  the adapted connection twisted by $`b \otimes J`, $`\nabla^P u = b \otimes J u` and
  $`\nabla^P (J u) = -b \otimes u`.
* {forward}`CovariantDerivative.projected_addOneForm_unitSectionConnection_smul_add_smul_apply`: for
  the adapted connection twisted by $`b \otimes J`, the projected connection on $`\mathbb{C} u` is
  $`d + i b`.
* {forward}`CovariantDerivative.roughLaplacian_projected_unitSectionConnection_smul_add_smul`: the
  projected rough Laplacian of the adapted connection on $`\mathbb{C} u` is the scalar Laplacian.
* {forward}`CovariantDerivative.roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul`:
  for the adapted connection twisted by $`b \otimes J`, the projected rough Laplacian on
  $`\mathbb{C} u` is the magnetic Laplacian of $`d + i b` on the coefficients.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §2.
* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. II, Interscience,
  1969, Chapter VII, §1 (connections induced on subbundles).
-/

public section

open Bundle FiberBundle Filter TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {J P : Π x : M, V x →L[ℝ] V x} {u : Π x : M, V x}

omit [TopologicalSpace M] in
/-- A skew-adjoint complex structure {lean}`J` keeps a section {lean}`u` of unit vectors of unit
length. -/
private theorem norm_apply_self_eq_one
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1) (x : M) :
    ‖J x (u x)‖ = 1 := by
  rw [TauCeti.norm_apply_of_skew_of_sq_neg_id (hJ x) (hJJ x), hu₁]

/-! ### The projected connection in the frame $`(u, J u)` -/

section FirstOrder

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} {x : M}

/-- *The projected connection on a unit section.* If $`\nabla` is metric and {lean}`P` is the
projection onto the complex line $`\mathbb{C} u` of a section {lean}`u` of unit vectors, then
$`\nabla^P_v u = \theta(v) J u`, where $`\theta(v) = \langle J u, \nabla_v u \rangle` is the phase
form of {lean}`u`. -/
theorem projected_apply_self_of_apply_eq_inner_smul_add (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b)) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (v : TangentSpace I x) :
    cov.projected P u x v = cov.phaseForm J u x v • J x (u x) := by
  have h₀ : inner ℝ (u x) (cov u x v) = 0 := by
    rw [real_inner_comm]
    exact hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hu (.of_forall hu₁) v
  -- The projection onto `ℂ u` fixes `u`, since `⟪J u, u⟫ = 0`.
  have hPu (y : M) : P y (u y) = u y := by
    rw [hP, real_inner_self_eq_norm_sq, hu₁, TauCeti.inner_apply_self_eq_zero_of_skew (hJ y)]
    simp
  rw [cov.projected_apply_of_apply_eq_self hPu hPd hu v, hP, h₀, phaseForm_apply, zero_smul,
    zero_add]

/-- *The projected connection on $`J u`.* If $`\nabla` is metric, $`\nabla (J u) = J \nabla u` at
{lean}`x` and {lean}`P` is the projection onto the complex line $`\mathbb{C} u` of a section
{lean}`u` of unit vectors, then $`\nabla^P_v (J u) = -\theta(v) u`, where
$`\theta(v) = \langle J u, \nabla_v u \rangle` is the phase form of {lean}`u`. -/
theorem projected_apply_apply_self_of_apply_eq_inner_smul_add (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) (v : TangentSpace I x) :
    cov.projected P (fun y ↦ J y (u y)) x v = -cov.phaseForm J u x v • u x := by
  have h₀ : inner ℝ (u x) (cov u x v) = 0 := by
    rw [real_inner_comm]
    exact hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hu (.of_forall hu₁) v
  -- The projection onto `ℂ u` fixes `J u`, since `J` is an isometry and `⟪u, J u⟫ = 0`.
  have hPJu (y : M) : P y (J y (u y)) = J y (u y) := by
    rw [hP, real_inner_self_eq_norm_sq, norm_apply_self_eq_one hJ hJJ hu₁,
      TauCeti.inner_self_apply_eq_zero_of_skew (hJ y)]
    simp
  rw [cov.projected_apply_of_apply_eq_self hPJu hPd hJu v, hcomm, hP,
    TauCeti.inner_apply_apply_of_skew_of_sq_neg_id (hJ x) (hJJ x), h₀, phaseForm_apply,
    hJ x (u x) (cov u x v)]
  simp

/-- *The projected connection on the line of a unit section.* If $`\nabla` is metric,
$`\nabla (J u) = J \nabla u` at {lean}`x` and {lean}`P` is the projection onto the complex line
$`\mathbb{C} u` of a section {lean}`u` of unit vectors, then for functions {lean}`f`, {lean}`g`
differentiable at {lean}`x`,

$`\nabla^P_v (f u + g J u) = (df(v) - g \theta(v)) u + (dg(v) + f \theta(v)) J u`,

where $`\theta(v) = \langle J u, \nabla_v u \rangle` is the phase form of {lean}`u`. In complex
notation, with $`\alpha = f + i g`, this is $`\nabla^P (\alpha u) = (d\alpha + i \theta \alpha) u`:
in the frame {lean}`u` the projected connection on $`\mathbb{C} u` is $`d + i \theta`. -/
theorem projected_smul_add_smul_apply_of_apply_eq_inner_smul_add (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    cov.projected P (f • u + g • fun y ↦ J y (u y)) x v =
      (mvfderiv I f x v - g x * cov.phaseForm J u x v) • u x +
        (mvfderiv I g x v + f x * cov.phaseForm J u x v) • J x (u x) := by
  have hfu : MDiffAt (T% (f • u)) x := hf.smul_section hu
  have hgJu : MDiffAt (T% (g • fun y ↦ J y (u y))) x := hg.smul_section hJu
  have hcovP := (cov.projected P).isCovariantDerivativeOnUniv
  rw [hcovP.add hfu hgJu, add_apply, hcovP.leibniz_apply hu hf, hcovP.leibniz_apply hJu hg,
    projected_apply_self_of_apply_eq_inner_smul_add hcov hJ hu₁ hP hPd hu,
    projected_apply_apply_self_of_apply_eq_inner_smul_add hcov hJ hJJ hu₁ hP hPd hu hJu hcomm]
  module

/-- *The norm of the projected connection on the line of a unit section.* Under the
hypotheses of {name}`CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`,
$`|\nabla^P_v (f u + g J u)|^2 = (df(v) - g \theta(v))^2 + (dg(v) + f \theta(v))^2`, that is
$`|\nabla^P_v (\alpha u)| = |d\alpha(v) + i \theta(v) \alpha|` for $`\alpha = f + i g`. -/
theorem norm_projected_smul_add_smul_apply_sq_of_apply_eq_inner_smul_add
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    ‖cov.projected P (f • u + g • fun y ↦ J y (u y)) x v‖ ^ 2 =
      (mvfderiv I f x v - g x * cov.phaseForm J u x v) ^ 2 +
        (mvfderiv I g x v + f x * cov.phaseForm J u x v) ^ 2 := by
  rw [projected_smul_add_smul_apply_of_apply_eq_inner_smul_add hcov hJ hJJ hu₁ hP hPd hu hJu
    hcomm hf hg, ← real_inner_self_eq_norm_sq]
  have hJu₀ : inner ℝ (u x) (J x (u x)) = 0 := TauCeti.inner_self_apply_eq_zero_of_skew (hJ x) _
  have hJu₁ : inner ℝ (J x (u x)) (J x (u x)) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_apply_self_eq_one hJ hJJ hu₁, one_pow]
  have hu₁' : inner ℝ (u x) (u x) = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hJu₀,
    real_inner_comm (u x) (J x (u x)), hJu₁, hu₁']
  ring

/-- *The Hilbert–Schmidt norm of the projected connection on the line of a unit section.* Under the
hypotheses of {name}`CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`,
in every orthonormal basis $`e_i` of the tangent space,
$`|\nabla^P (f u + g J u)|^2 = \sum_i ((df(e_i) - g \theta(e_i))^2 + (dg(e_i) + f \theta(e_i))^2)`,
the squared Hilbert–Schmidt norm of $`d\alpha + i \theta \alpha` for $`\alpha = f + i g`. -/
theorem innerCovariantDerivative_projected_smul_add_smul_of_apply_eq_inner_smul_add
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.projected P).innerCovariantDerivative (f • u + g • fun y ↦ J y (u y))
        (f • u + g • fun y ↦ J y (u y)) x =
      ∑ i, ((mvfderiv I f x (b i) - g x * cov.phaseForm J u x (b i)) ^ 2 +
        (mvfderiv I g x (b i) + f x * cov.phaseForm J u x (b i)) ^ 2) := by
  rw [innerCovariantDerivative_eq_sum _ _ _ x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq,
    norm_projected_smul_add_smul_apply_sq_of_apply_eq_inner_smul_add hcov hJ hJJ hu₁ hP hPd hu
      hJu hcomm hf hg]

end FirstOrder

/-! ### Taubes's canonical connection on the canonical line -/

section Adapted

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} {x : M}

/-- *The adapted connection makes {lean}`u` parallel on its line.* For the connection $`\nabla'`
adapted to a section {lean}`u` of unit vectors ({name}`CovariantDerivative.unitSectionConnection`)
of a metric connection $`\nabla`, the projected connection of the projection onto $`\mathbb{C} u`
has $`{\nabla'}^P u = 0`. For Taubes's canonical spinor $`u_0` this says that $`u_0` is parallel on
the canonical line for the canonical connection $`A_0`. -/
theorem projected_unitSectionConnection_apply_self_eq_zero (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) :
    (cov.unitSectionConnection J u).projected P u x = 0 := by
  ext v
  rw [projected_apply_self_of_apply_eq_inner_smul_add (hcov.unitSectionConnection J u hJ) hJ hu₁
    hP hPd hu, cov.phaseForm_unitSectionConnection J u (norm_apply_self_eq_one hJ hJJ hu₁ x)]
  simp

/-- *The adapted connection makes $`J u` parallel on the line of {lean}`u`.* For the connection
$`\nabla'` adapted to a section {lean}`u` of unit vectors of a metric connection $`\nabla` with
$`\nabla (J u) = J \nabla u` at {lean}`x`, the projected connection of the projection onto
$`\mathbb{C} u` has $`{\nabla'}^P (J u) = 0`. -/
theorem projected_unitSectionConnection_apply_apply_self_eq_zero (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) :
    (cov.unitSectionConnection J u).projected P (fun y ↦ J y (u y)) x = 0 := by
  ext v
  rw [projected_apply_apply_self_of_apply_eq_inner_smul_add (hcov.unitSectionConnection J u hJ)
    hJ hJJ hu₁ hP hPd hu hJu (fun w ↦ cov.unitSectionConnection_apply_comm J u (hcomm w)),
    cov.phaseForm_unitSectionConnection J u (norm_apply_self_eq_one hJ hJJ hu₁ x)]
  simp

/-- *The twisted adapted connection on a unit section.* Let $`\nabla'` be the connection adapted to
a section {lean}`u` of unit vectors of a metric connection $`\nabla`, and
$`\nabla'' = \nabla' + b \otimes J` its twist by a real one-form {lean}`b`. Then the projected
connection of $`\nabla''` on the line $`\mathbb{C} u` has $`{\nabla''}^P_v u = b(v) J u`. -/
theorem projected_addOneForm_unitSectionConnection_apply_self (hcov : cov.IsMetricCompatible)
    (b : SmoothForm I M ℝ 1) (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P u x v =
      b.val x ![v] • J x (u x) := by
  rw [projected_apply_self_of_apply_eq_inner_smul_add
    ((hcov.unitSectionConnection J u hJ).addOneForm_smulRightOneForm b hJ) hJ hu₁ hP hPd hu,
    cov.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection J u b
      (norm_apply_self_eq_one hJ hJJ hu₁ x)]

/-- *The twisted adapted connection on $`J u`.* Under the hypotheses of
{name}`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_self`, if moreover
$`\nabla (J u) = J \nabla u` at {lean}`x`, then $`{\nabla''}^P_v (J u) = -b(v) u`. -/
theorem projected_addOneForm_unitSectionConnection_apply_apply_self
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P
        (fun y ↦ J y (u y)) x v =
      -b.val x ![v] • u x := by
  rw [projected_apply_apply_self_of_apply_eq_inner_smul_add
    ((hcov.unitSectionConnection J u hJ).addOneForm_smulRightOneForm b hJ) hJ hJJ hu₁ hP hPd hu
    hJu (fun w ↦ (cov.unitSectionConnection J u).addOneForm_smulRightOneForm_apply_comm b J
      (cov.unitSectionConnection_apply_comm J u (hcomm w))),
    cov.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection J u b
      (norm_apply_self_eq_one hJ hJJ hu₁ x)]

/-- *Taubes's projected connection on the canonical line.* Let $`\nabla'` be the connection adapted
to a section {lean}`u` of unit vectors of a metric connection $`\nabla` with
$`\nabla (J u) = J \nabla u` at {lean}`x`, and $`\nabla'' = \nabla' + b \otimes J` its twist by a
real one-form {lean}`b`, the spin connection of $`A_0 + 2 i b` when $`\nabla'` is that of Taubes's
canonical connection $`A_0`. Then the projected connection of $`\nabla''` on the line
$`\mathbb{C} u` is $`d + i b` in the frame {lean}`u`:

$`{\nabla''}^P_v (f u + g J u) = (df(v) - g b(v)) u + (dg(v) + f b(v)) J u`,

that is $`{\nabla''}^P (\alpha u) = (\nabla_b \alpha) u` with
$`\nabla_b \alpha = d\alpha + i b \alpha` and $`\alpha = f + i g`. -/
theorem projected_addOneForm_unitSectionConnection_smul_add_smul_apply
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P
        (f • u + g • fun y ↦ J y (u y)) x v =
      (mvfderiv I f x v - g x * b.val x ![v]) • u x +
        (mvfderiv I g x v + f x * b.val x ![v]) • J x (u x) := by
  rw [projected_smul_add_smul_apply_of_apply_eq_inner_smul_add
    ((hcov.unitSectionConnection J u hJ).addOneForm_smulRightOneForm b hJ) hJ hJJ hu₁ hP hPd hu
    hJu (fun w ↦ (cov.unitSectionConnection J u).addOneForm_smulRightOneForm_apply_comm b J
      (cov.unitSectionConnection_apply_comm J u (hcomm w))) hf hg,
    cov.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection J u b
      (norm_apply_self_eq_one hJ hJJ hu₁ x)]

end Adapted

/-! ### The rough Laplacian on the canonical line -/

section Laplacian

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I 1 F V]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- *The projected rough Laplacian of the adapted connection on the line of a unit section.* Let
$`\nabla'` be the connection adapted to a smooth section {lean}`u` of unit vectors of a smooth
metric connection $`\nabla` with $`\nabla (J u) = J \nabla u`, and {lean}`P` the projection onto
$`\mathbb{C} u`. Since $`{\nabla'}^P` makes {lean}`u` and $`J u` parallel, its rough Laplacian, for
the Levi-Civita connection, on a section of $`\mathbb{C} u` is the scalar Laplacian of the
coefficients:

$`({\nabla'}^P)^* {\nabla'}^P (f u + g J u) = -(\Delta f) u - (\Delta g) J u`,

with the Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}`. For
Taubes's canonical spinor $`u_0` and canonical connection $`A_0`, this is
$`(\nabla^P)^* \nabla^P (\alpha u_0) = -(\Delta \alpha) u_0`. -/
theorem roughLaplacian_projected_unitSectionConnection_smul_add_smul
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hu : CMDiff ∞ (T% u)) (hcomm : ∀ x v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v))
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    haveI := cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu
    haveI := ContMDiffCovariantDerivative.projected (cov.unitSectionConnection J u) hPs
    ((cov.unitSectionConnection J u).projected P).roughLaplacian (leviCivitaConnection I M)
        (f • u + g • fun y ↦ J y (u y)) x =
      -TauCeti.Manifold.laplaceBeltrami I f x • u x -
        TauCeti.Manifold.laplaceBeltrami I g x • J x (u x) := by
  have := cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu
  have := ContMDiffCovariantDerivative.projected (cov.unitSectionConnection J u) hPs
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hJs.clm_bundle_apply hu
  have hPd (y : M) := hPs.mdifferentiableAt (n := ∞) (by simp) (x := y)
  have h₀ : (cov.unitSectionConnection J u).projected P u = 0 := funext fun y ↦
    projected_unitSectionConnection_apply_self_eq_zero hcov hJ hJJ hu₁ hP (hPd y)
      (hu.mdifferentiableAt (by simp))
  have h₁ : (cov.unitSectionConnection J u).projected P (fun y ↦ J y (u y)) = 0 := funext fun y ↦
    projected_unitSectionConnection_apply_apply_self_eq_zero hcov hJ hJJ hu₁ hP (hPd y)
      (hu.mdifferentiableAt (by simp)) (hJu.mdifferentiableAt (by simp)) (hcomm y)
  rw [roughLaplacian_add _ _ (hf.smul_section hu) (hg.smul_section hJu),
    roughLaplacian_smul _ hf hu, roughLaplacian_smul _ hg hJu,
    roughLaplacian_eq_zero_of_apply_eq_zero _ _ hu h₀,
    roughLaplacian_eq_zero_of_apply_eq_zero _ _ hJu h₁, h₀, h₁]
  simp only [Pi.zero_apply, smul_zero, zero_apply, sub_zero, zero_sub]
  module

/-- *Taubes's magnetic Laplacian on the canonical line.* Let $`\nabla'` be the connection adapted to
a smooth section {lean}`u` of unit vectors of a smooth metric connection $`\nabla` with
$`\nabla (J u) = J \nabla u`, $`\nabla'' = \nabla' + b \otimes J` its twist by a smooth real
one-form {lean}`b`, the spin connection of $`A_0 + 2 i b` when $`\nabla'` is that of Taubes's
canonical connection $`A_0`, and {lean}`P` the projection onto $`\mathbb{C} u`. With $`b^\sharp` the
metric dual of {lean}`b`, the rough Laplacian of the projected connection, for the Levi-Civita
connection of a $`C^1` metric, is

$`({\nabla''}^P)^* {\nabla''}^P (f u + g J u) = (-\Delta f + 2\, dg(b^\sharp) + (\operatorname{div} b^\sharp) g + |b^\sharp|^2 f) u`
$`{} + (-\Delta g - 2\, df(b^\sharp) - (\operatorname{div} b^\sharp) f + |b^\sharp|^2 g) J u`,

with the Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}`. In
complex notation, with $`\alpha = f + i g`, this is
$`({\nabla''}^P)^* {\nabla''}^P (\alpha u) = (\nabla_b^* \nabla_b \alpha) u` for the magnetic
Laplacian
$`\nabla_b^* \nabla_b \alpha = -\Delta \alpha - 2 i\, d\alpha(b^\sharp) - i (\operatorname{div} b^\sharp) \alpha + |b^\sharp|^2 \alpha`
of the connection $`\nabla_b = d + i b` on the coefficient, the operator of Taubes's equation for
the coefficient $`\alpha` of a solution. -/
theorem roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hu : CMDiff ∞ (T% u)) (hcomm : ∀ x v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v))
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu) b hJs
    haveI := ContMDiffCovariantDerivative.projected
      ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)) hPs
    (((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P).roughLaplacian
        (leviCivitaConnection I M) (f • u + g • fun y ↦ J y (u y)) x =
      (-TauCeti.Manifold.laplaceBeltrami I f x +
          2 * mvfderiv I g x (RoughForm.metricDual b.val x) +
          TauCeti.Manifold.divergence I (RoughForm.metricDual b.val) x * g x +
          ‖RoughForm.metricDual b.val x‖ ^ 2 * f x) • u x +
        (-TauCeti.Manifold.laplaceBeltrami I g x -
          2 * mvfderiv I f x (RoughForm.metricDual b.val x) -
          TauCeti.Manifold.divergence I (RoughForm.metricDual b.val) x * f x +
          ‖RoughForm.metricDual b.val x‖ ^ 2 * g x) • J x (u x) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu) b hJs
  have := ContMDiffCovariantDerivative.projected
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)) hPs
  set C := ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P
  set Y := RoughForm.metricDual b.val
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hJs.clm_bundle_apply hu
  have hud (y : M) : MDiffAt (T% u) y := hu.mdifferentiableAt (by simp)
  have hJud (y : M) : MDiffAt (T% (fun y ↦ J y (u y))) y := hJu.mdifferentiableAt (by simp)
  have hPd (y : M) := hPs.mdifferentiableAt (n := ∞) (by simp) (x := y)
  -- The frame `(u, J u)` rotates along `b♯`: `∇''ᴾ_v u = b(v) J u` and `∇''ᴾ_v (J u) = -b(v) u`.
  have hCu (y : M) (v : TangentSpace I y) : C u y v = inner ℝ (Y y) v • J y (u y) := by
    rw [RoughForm.inner_metricDual]
    exact projected_addOneForm_unitSectionConnection_apply_self hcov b hJ hJJ hu₁ hP (hPd y)
      (hud y) v
  have hCJu (y : M) (v : TangentSpace I y) :
      C (fun y ↦ J y (u y)) y v = -(inner ℝ (Y y) v • u y) := by
    rw [RoughForm.inner_metricDual, ← neg_smul]
    exact projected_addOneForm_unitSectionConnection_apply_apply_self hcov b hJ hJJ hu₁ hP (hPd y)
      (hud y) (hJud y) (hcomm y) v
  -- For a `C¹` metric, the metric dual of the smooth form `b` is a `C¹` vector field.
  have hY : MDiffAt (T% Y) x := by
    have : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hb : IsSmoothForm I 1 b.val := b.isSmoothForm.of_le (by simp)
    exact (hb.contMDiff_metricDual x).mdifferentiableAt (by simp)
  have h₁ := C.roughLaplacian_eq_of_apply_eq_inner_smul hu (hJud x) hY hCu (hCJu x)
  have h₂ := C.roughLaplacian_eq_of_apply_eq_inner_smul (τ := -u) hJu
    (mdifferentiableAt_neg_section (hud x)) hY
    (fun y v ↦ by rw [hCJu, Pi.neg_apply, smul_neg])
    (fun v ↦ by rw [C.isCovariantDerivativeOnUniv.neg (hud x), neg_apply, hCu])
  rw [roughLaplacian_add _ _ (hf.smul_section hu) (hg.smul_section hJu),
    roughLaplacian_smul _ hf hu, roughLaplacian_smul _ hg hJu, h₁, h₂, hCu, hCJu,
    TauCeti.Manifold.inner_mgradient_right, TauCeti.Manifold.inner_mgradient_right]
  simp only [Pi.neg_apply]
  module

end Laplacian

end CovariantDerivative
