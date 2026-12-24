/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The connection induced on the summands of a splitting

Let $`\nabla` be a connection on a vector bundle $`V` and $`P` a field of endomorphisms of $`V`. The
*projected connection* is

$`\nabla^P \sigma = \nabla \sigma + (\nabla P)(\sigma - 2 P \sigma)`

({forward}`CovariantDerivative.projected`), with $`\nabla P` the covariant derivative of $`P` for
the connection induced on $`\operatorname{End}(V)`. When $`P` is a field of projections, $`P^2 = P`,
it splits $`V` into the image $`P V` and the kernel $`(1 - P) V`, and $`\nabla^P` is the direct sum
of the connections $`P \circ \nabla` and $`(1 - P) \circ \nabla` induced on the two summands:

* on a section $`\sigma` of the image, $`P \sigma = \sigma`, it is
  $`\nabla^P \sigma = P (\nabla \sigma)`
  ({forward}`CovariantDerivative.projected_apply_of_apply_eq_self`), and on a section of the kernel,
  $`P \sigma = 0`, it is $`\nabla^P \sigma = \nabla \sigma - P (\nabla \sigma)`
  ({forward}`CovariantDerivative.projected_apply_of_apply_eq_zero`); so $`\nabla^P` preserves both
  summands ({forward}`CovariantDerivative.apply_projected_apply_of_apply_eq_self`,
  {forward}`CovariantDerivative.apply_projected_apply_of_apply_eq_zero`). These two identities hold
  for every differentiable $`P`. The complementary field $`1 - P` has the same projected connection
  ({forward}`CovariantDerivative.projected_one_sub`), so each statement on the kernel of $`P` is the
  corresponding statement on the image of $`1 - P`.
* if $`\nabla` is metric and $`P` is self-adjoint, so is the orthogonal splitting, and $`\nabla^P`
  is metric ({forward}`CovariantDerivative.IsMetricCompatible.projected`).
* if $`P` is an orthogonal projection, $`\nabla^P` and $`\nabla` differ by at most $`3 |\nabla P|`
  ({forward}`CovariantDerivative.norm_hom_apply_sub_two_smul_le`), so
  $`\|\nabla_v s\| \le (|\nabla^P s| + 3 |\nabla P| \|s\|) \|v\|`
  ({forward}`CovariantDerivative.norm_apply_le_sqrt_innerCovariantDerivative_projected_add`).

The difference $`\nabla^P - \nabla` is of order zero but not zero: when the splitting is not
parallel, the second fundamental forms $`P (\nabla P) (1 - P)` and $`(1 - P) (\nabla P) P` of the
two summands couple them. They enter the second covariant derivatives of sections of the summands
only through terms of order zero. Differentiating $`P^2 = P` gives
$`(\nabla_v P) P = (1 - P) (\nabla_v P)` ({forward}`CovariantDerivative.hom_apply_apply_eq_sub`), so
that $`P (\nabla_v P) P = 0`, and for $`P \sigma = \sigma`

$`{\nabla^P}^2 \sigma(u, v) = P (\nabla^2 \sigma(u, v) + (\nabla_u P)(\nabla_v P) \sigma)`,

while
$`{\nabla^P}^2 \sigma(u, v) = (1 - P) (\nabla^2 \sigma(u, v) + (\nabla_u P)(\nabla_v P) \sigma)` for
$`P \sigma = 0`
({forward}`CovariantDerivative.secondCovariantDerivative_projected_of_apply_eq_self`,
{forward}`CovariantDerivative.secondCovariantDerivative_projected_of_apply_eq_zero`). Taking traces,
the rough Laplacian of $`\nabla^P` on a section of a summand is the projection of the rough
Laplacian of $`\nabla` up to the term of order zero
$`\sum_i (\nabla_{e_i} P)(\nabla_{e_i} P) \sigma`
({forward}`CovariantDerivative.roughLaplacian_projected_of_apply_eq_self`,
{forward}`CovariantDerivative.roughLaplacian_projected_of_apply_eq_zero`).

On a symplectic four-manifold, Taubes splits the positive spinors of the canonical
$`\operatorname{Spin}^c` structure into the canonical line and its complement. The almost Kähler
metric need not be Kähler, so the splitting is not parallel, and the projected connection is the one
in which the two components of a solution of the Seiberg–Witten equations satisfy a coupled system
of Ginzburg–Landau type.

## Main definitions

* {forward}`CovariantDerivative.projected`: the connection $`\nabla + (\nabla P)(1 - 2P)`.

## Main results

* {forward}`CovariantDerivative.projected_apply_of_apply_eq_self`,
  {forward}`CovariantDerivative.projected_apply_of_apply_eq_zero`: $`\nabla^P` is $`P \nabla` on the
  image of $`P` and $`(1 - P) \nabla` on its kernel.
* {forward}`CovariantDerivative.projected_one_sub`: $`P` and $`1 - P` have the same projected
  connection.
* {forward}`CovariantDerivative.projected_apply_add_hom_apply_of_apply_eq_self`,
  {forward}`CovariantDerivative.projected_apply_sub_hom_apply_of_apply_eq_zero`: the second
  fundamental forms, $`\nabla \sigma = \nabla^P \sigma + (\nabla P) \sigma` on the image of $`P` and
  $`\nabla \sigma = \nabla^P \sigma - (\nabla P) \sigma` on its kernel.
* {forward}`CovariantDerivative.ContMDiffCovariantDerivative.projected`,
  {forward}`CovariantDerivative.IsMetricCompatible.projected`: $`\nabla^P` is smooth for smooth
  $`P`, and metric for a metric $`\nabla` and a field of orthogonal projections $`P`.
* {forward}`CovariantDerivative.roughLaplacian_projected_of_apply_eq_self`,
  {forward}`CovariantDerivative.roughLaplacian_projected_of_apply_eq_zero`: the rough Laplacian of
  $`\nabla^P` on the two summands.
* {forward}`CovariantDerivative.norm_hom_apply_sub_two_smul_le`,
  {forward}`CovariantDerivative.norm_apply_le_sqrt_innerCovariantDerivative_projected_add`: for a
  field of orthogonal projections, $`\nabla^P` and $`\nabla` differ by at most $`3 |\nabla P|`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. II, Interscience,
  1969, Chapter VII, §1 (connections induced on subbundles and second fundamental forms).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Algebraic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) {P : Π x : M, V x →L[ℝ] V x}

section FirstOrder

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- The endomorphism-valued one-form $`(\nabla P)(1 - 2P)` of the projected connection, with the
tangent direction in the last argument. -/
private def projectedForm (P : Π x : M, V x →L[ℝ] V x) (x : M) :
    V x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  letI (y : M) : IsNormableSpace ℝ (TangentSpace I y) := instIsNormableSpaceTangentSpace I y
  (cov.hom cov P x).flip - (2 : ℝ) • ((cov.hom cov P x).flip ∘L P x)

private theorem projectedForm_apply (x : M) (a : V x) (v : TangentSpace I x) :
    projectedForm cov P x a v = cov.hom cov P x v a - (2 : ℝ) • cov.hom cov P x v (P x a) :=
  (rfl)

/-- The *projected connection* $`\nabla^P \sigma = \nabla \sigma + (\nabla P)(\sigma - 2 P \sigma)`
of a connection $`\nabla` and a field of endomorphisms {lean}`P`. For a field of projections it
preserves the image and the kernel of {lean}`P`, and is $`P \circ \nabla` on the image and
$`(1 - P) \circ \nabla` on the kernel
({forward}`CovariantDerivative.projected_apply_of_apply_eq_self`,
{forward}`CovariantDerivative.projected_apply_of_apply_eq_zero`). -/
def projected (P : Π x : M, V x →L[ℝ] V x) : _root_.CovariantDerivative I F V :=
  cov.addOneForm (projectedForm cov P)

/-- The projected connection is
$`\nabla^P \sigma = \nabla \sigma + (\nabla P) \sigma - 2 (\nabla P)(P \sigma)`. -/
theorem projected_apply (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.projected P σ x v =
      cov σ x v + cov.hom cov P x v (σ x) - (2 : ℝ) • cov.hom cov P x v (P x (σ x)) := by
  rw [projected, addOneForm_apply, add_apply, projectedForm_apply]
  abel

/-- The projected connections of {lean}`P` and of the complementary field $`1 - P` agree. -/
@[simp] theorem projected_one_sub : cov.projected (1 - P) = cov.projected P := by
  rw [projected, projected]
  congr 1
  ext x a v
  simp only [projectedForm_apply, hom_one_sub, neg_apply, Pi.sub_apply, Pi.one_apply, sub_apply,
    one_apply_eq_self, map_sub]
  module

/-- *The derivative of a field of projections.* Differentiating $`P^2 = P` gives
$`(\nabla_v P)(P a) = (\nabla_v P) a - P ((\nabla_v P) a)`, that is
$`(\nabla P) P = (1 - P)(\nabla P)`. In particular $`P (\nabla P) P = 0`
({forward}`CovariantDerivative.apply_hom_apply_apply_eq_zero`). -/
theorem hom_apply_apply_eq_sub (hPP : ∀ y a, P y (P y a) = P y a) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (v : TangentSpace I x) (a : V x) :
    cov.hom cov P x v (P x a) = cov.hom cov P x v a - P x (cov.hom cov P x v a) := by
  have hs := mdifferentiableAt_extend I F a
  have hPs := hP.clm_bundle_apply hs
  have h := hom_apply cov cov hP hPs v
  rw [show (fun y ↦ P y (P y (extend F a y))) = fun y ↦ P y (extend F a y) from
      funext fun y ↦ hPP y _, covariantDerivative_clm_apply cov cov hP hs v,
    extend_apply_self] at h
  rw [h, map_add, hPP]
  abel

/-- For a field of projections, $`P (\nabla_v P) P = 0`. -/
theorem apply_hom_apply_apply_eq_zero (hPP : ∀ y a, P y (P y a) = P y a) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (v : TangentSpace I x) (a : V x) :
    P x (cov.hom cov P x v (P x a)) = 0 := by
  rw [cov.hom_apply_apply_eq_sub hPP hP, map_sub, hPP, sub_self]

/-- *The projected connection on the image of {lean}`P`.* If $`P \sigma = \sigma`, then
$`\nabla^P \sigma = P (\nabla \sigma)`. This needs neither $`P^2 = P` nor a metric. -/
theorem projected_apply_of_apply_eq_self {σ : Π x : M, V x} (hPσ : ∀ y, P y (σ y) = σ y)
    {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov.projected P σ x v = P x (cov σ x v) := by
  have h := covariantDerivative_clm_apply cov cov hP hσ v
  rw [show (fun y ↦ P y (σ y)) = σ from funext hPσ] at h
  rw [projected_apply, hPσ, eq_sub_of_add_eq' h.symm]
  module

/-- *The projected connection on the kernel of {lean}`P`.* If $`P \sigma = 0`, then
$`\nabla^P \sigma = \nabla \sigma - P (\nabla \sigma)`. This needs neither $`P^2 = P` nor a metric.
-/
theorem projected_apply_of_apply_eq_zero {σ : Π x : M, V x} (hPσ : ∀ y, P y (σ y) = 0) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov.projected P σ x v = cov σ x v - P x (cov σ x v) := by
  have h1 := (TauCeti.contMDiff_id_endomorphism (I := I) (F₁ := F) (V := V)
    (n := ∞)).mdifferentiableAt (by simp) (x := x)
  rw [← projected_one_sub, cov.projected_apply_of_apply_eq_self (P := 1 - P) (by simp [hPσ])
    (mdifferentiableAt_sub_section h1 hP) hσ]
  simp

/-- For a field of projections, $`\nabla_v P` maps the kernel of {lean}`P` into its image. -/
theorem apply_hom_apply_eq_self_of_apply_eq_zero (hPP : ∀ y a, P y (P y a) = P y a) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (v : TangentSpace I x) {a : V x} (ha : P x a = 0) :
    P x (cov.hom cov P x v a) = cov.hom cov P x v a := by
  have h := cov.hom_apply_apply_eq_sub hPP hP v a
  rw [ha, map_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- For a field of projections, $`(\nabla_u P)(\nabla_v P)` maps the image of {lean}`P` into itself:
$`\nabla_v P` maps the image into the kernel, and $`\nabla_u P` maps the kernel into the image. -/
theorem apply_hom_apply_hom_apply_eq_self_of_apply_eq_self (hPP : ∀ y a, P y (P y a) = P y a)
    {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (u v : TangentSpace I x) {a : V x} (ha : P x a = a) :
    P x (cov.hom cov P x u (cov.hom cov P x v a)) = cov.hom cov P x u (cov.hom cov P x v a) := by
  refine cov.apply_hom_apply_eq_self_of_apply_eq_zero hPP hP u ?_
  have h := cov.hom_apply_apply_eq_sub hPP hP v a
  rw [ha] at h
  rw [← sub_eq_self, ← h]

/-- For a field of projections, $`(\nabla_u P)(\nabla_v P)` commutes with {lean}`P`: it preserves
both the image and the kernel of {lean}`P`. -/
theorem hom_apply_hom_apply_apply_eq_apply_hom_apply_hom_apply
    (hPP : ∀ y a, P y (P y a) = P y a) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (u v : TangentSpace I x) (a : V x) :
    cov.hom cov P x u (cov.hom cov P x v (P x a)) =
      P x (cov.hom cov P x u (cov.hom cov P x v a)) := by
  rw [cov.hom_apply_apply_eq_sub hPP hP v a, map_sub,
    cov.hom_apply_apply_eq_sub hPP hP u (cov.hom cov P x v a), sub_sub_cancel]

/-- *The second fundamental form of the image of {lean}`P`.* If $`P \sigma = \sigma` at {lean}`x`,
then $`\nabla \sigma = \nabla^P \sigma + (\nabla P) \sigma` at {lean}`x`. -/
theorem projected_apply_add_hom_apply_of_apply_eq_self {σ : Π x : M, V x} {x : M}
    (hPσ : P x (σ x) = σ x) (v : TangentSpace I x) :
    cov.projected P σ x v + cov.hom cov P x v (σ x) = cov σ x v := by
  rw [projected_apply, hPσ]
  module

/-- *The second fundamental form of the kernel of {lean}`P`.* If $`P \sigma = 0` at {lean}`x`, then
$`\nabla \sigma = \nabla^P \sigma - (\nabla P) \sigma` at {lean}`x`. -/
theorem projected_apply_sub_hom_apply_of_apply_eq_zero {σ : Π x : M, V x} {x : M}
    (hPσ : P x (σ x) = 0) (v : TangentSpace I x) :
    cov.projected P σ x v - cov.hom cov P x v (σ x) = cov σ x v := by
  rw [projected_apply, hPσ, map_zero, smul_zero, sub_zero, add_sub_cancel_right]

/-- *The projected connection preserves the image of a field of projections.* -/
theorem apply_projected_apply_of_apply_eq_self (hPP : ∀ y a, P y (P y a) = P y a)
    {σ : Π x : M, V x} (hPσ : ∀ y, P y (σ y) = σ y) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    P x (cov.projected P σ x v) = cov.projected P σ x v := by
  rw [cov.projected_apply_of_apply_eq_self hPσ hP hσ, hPP]

/-- *The projected connection preserves the kernel of a field of projections.* -/
theorem apply_projected_apply_of_apply_eq_zero (hPP : ∀ y a, P y (P y a) = P y a)
    {σ : Π x : M, V x} (hPσ : ∀ y, P y (σ y) = 0) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    P x (cov.projected P σ x v) = 0 := by
  rw [cov.projected_apply_of_apply_eq_zero hPσ hP hσ, map_sub, hPP, sub_self]

end FirstOrder

/-! ### Smoothness and second covariant derivatives on the two summands -/

section Smooth

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]

/-- The projected connection of a smooth field of endomorphisms and a smooth connection is
smooth. -/
theorem ContMDiffCovariantDerivative.projected [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞]
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y))) :
    ContMDiffCovariantDerivative (cov.projected P) ∞ := by
  let _ (x : M) : IsNormableSpace ℝ (TangentSpace I x) := instIsNormableSpaceTangentSpace I x
  refine ContMDiffCovariantDerivative.addOneForm inferInstance ?_
  have hflip : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
        (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) x (cov.hom cov P x).flip) :=
    (contMDiff_hom cov cov hP).clm_bundle_flip
  exact hflip.sub_section ((hflip.clm_bundle_comp hP).const_smul_section)

section Second

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a)
include hP hPP

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- *Two projected derivatives on the image of {lean}`P`.* For a smooth field of projections
{lean}`P`, a smooth section {lean}`σ` with $`P \sigma = \sigma` and a smooth vector field {lean}`Y`,
$`\nabla^P_u (\nabla^P_Y \sigma) = P (\nabla_u (\nabla_Y \sigma) + (\nabla_u P)(\nabla_{Y(x)} P) \sigma)`.
-/
theorem projected_apply_projected_apply_of_apply_eq_self {σ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) (u : TangentSpace I x) :
    cov.projected P (fun y ↦ cov.projected P σ y (Y y)) x u =
      P x (cov (fun y ↦ cov σ y (Y y)) x u + cov.hom cov P x u (cov.hom cov P x (Y x) (σ x))) := by
  have hPd (y : M) := hP.mdifferentiable (by simp) y
  -- The derivative `∇_Y σ` and its projection `∇ᴾ_Y σ = P (∇_Y σ)` are smooth.
  have hτ : CMDiff ∞ (T% fun y ↦ cov σ y (Y y)) := cov.contMDiff_apply hY (by simpa using hσ)
  have hψ : (fun y ↦ cov.projected P σ y (Y y)) = fun y ↦ P y (cov σ y (Y y)) :=
    funext fun y ↦ cov.projected_apply_of_apply_eq_self hPσ (hPd y)
      (hσ.mdifferentiable (by simp) y) (Y y)
  have hPτ : CMDiff ∞ (T% fun y ↦ P y (cov σ y (Y y))) := hP.clm_bundle_apply hτ
  rw [hψ, cov.projected_apply_of_apply_eq_self (fun y ↦ hPP y _) (hPd x)
      (hPτ.mdifferentiable (by simp) x),
    covariantDerivative_clm_apply cov cov (hPd x) (hτ.mdifferentiable (by simp) x)]
  -- `∇_v σ = (∇_v P) σ + P (∇_v σ)`, and `P (∇_u P) P = 0`.
  have hσv := covariantDerivative_clm_apply cov cov (hPd x) (hσ.mdifferentiable (by simp) x) (Y x)
  rw [show (fun y ↦ P y (σ y)) = σ from funext hPσ] at hσv
  have h0 := cov.apply_hom_apply_apply_eq_zero hPP (hPd x) u (cov σ x (Y x))
  conv_lhs => rw [hσv]
  simp only [map_add, hPP, h0]
  abel

/-- *The second covariant derivative of the projected connection on the image of {lean}`P`.* For a
smooth field of projections {lean}`P` and a smooth section {lean}`σ` with $`P \sigma = \sigma`,
$`{\nabla^P}^2 \sigma(u, v) = P (\nabla^2 \sigma(u, v) + (\nabla_u P)(\nabla_v P) \sigma)`. -/
theorem secondCovariantDerivative_projected_of_apply_eq_self {σ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y) (x : M) (u v : TangentSpace I x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).secondCovariantDerivative covT σ x u v =
      P x (cov.secondCovariantDerivative covT σ x u v +
        cov.hom cov P x u (cov.hom cov P x v (σ x))) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [secondCovariantDerivative_apply _ covT hσ x hY u,
    cov.projected_apply_projected_apply_of_apply_eq_self hP hPP hσ hPσ hY,
    cov.projected_apply_of_apply_eq_self hPσ (hP.mdifferentiable (by simp) x)
      (hσ.mdifferentiable (by simp) x),
    secondCovariantDerivative_apply cov covT hσ x hY u]
  simp only [map_add, map_sub]
  abel

/-- *The second covariant derivative of the projected connection on the kernel of {lean}`P`.* For a
smooth field of projections {lean}`P` and a smooth section {lean}`σ` with $`P \sigma = 0`,
$`{\nabla^P}^2 \sigma(u, v) = (1 - P) (\nabla^2 \sigma(u, v) + (\nabla_u P)(\nabla_v P) \sigma)`. -/
theorem secondCovariantDerivative_projected_of_apply_eq_zero {σ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = 0) (x : M) (u v : TangentSpace I x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).secondCovariantDerivative covT σ x u v =
      cov.secondCovariantDerivative covT σ x u v +
          cov.hom cov P x u (cov.hom cov P x v (σ x)) -
        P x (cov.secondCovariantDerivative covT σ x u v +
          cov.hom cov P x u (cov.hom cov P x v (σ x))) := by
  have h := cov.secondCovariantDerivative_projected_of_apply_eq_self (P := 1 - P) covT
    (TauCeti.contMDiff_id_endomorphism.sub_section hP) (fun y a ↦ by simp [hPP]) hσ
    (by simp [hPσ]) x u v
  simpa only [projected_one_sub, hom_one_sub, neg_apply, map_neg, neg_neg, Pi.sub_apply,
    Pi.one_apply, sub_apply, one_apply_eq_self] using h

/-- *The rough Laplacian of the projected connection on the image of {lean}`P`.* For a smooth field
of projections {lean}`P`, a smooth section {lean}`σ` with $`P \sigma = \sigma` and an orthonormal
basis $`e_i`,
$`{\nabla^P}^* \nabla^P \sigma = P (\nabla^* \nabla \sigma) - \sum_i P ((\nabla_{e_i} P)(\nabla_{e_i} P) \sigma)`.
-/
theorem roughLaplacian_projected_of_apply_eq_self [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).roughLaplacian covT σ x =
      P x (cov.roughLaplacian covT σ x) -
        ∑ i, P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (σ x))) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  rw [roughLaplacian_eq_sum _ covT σ x b, roughLaplacian_eq_sum cov covT σ x b]
  simp only [cov.secondCovariantDerivative_projected_of_apply_eq_self covT hP hPP hσ hPσ,
    map_add, Finset.sum_add_distrib, map_neg, map_sum]
  abel

/-- *The rough Laplacian of the projected connection on the kernel of {lean}`P`.* For a smooth field
of projections {lean}`P`, a smooth section {lean}`σ` with $`P \sigma = 0` and an orthonormal basis
$`e_i`,
$`{\nabla^P}^* \nabla^P \sigma = (1 - P)(\nabla^* \nabla \sigma) - \sum_i (1 - P)((\nabla_{e_i} P)(\nabla_{e_i} P) \sigma)`.
-/
theorem roughLaplacian_projected_of_apply_eq_zero [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = 0) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).roughLaplacian covT σ x =
      cov.roughLaplacian covT σ x - P x (cov.roughLaplacian covT σ x) -
        ∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (σ x)) -
          P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (σ x)))) := by
  have h := cov.roughLaplacian_projected_of_apply_eq_self (P := 1 - P) covT
    (TauCeti.contMDiff_id_endomorphism.sub_section hP) (fun y a ↦ by simp [hPP]) hσ
    (by simp [hPσ]) x b
  simpa only [projected_one_sub, hom_one_sub, neg_apply, map_neg, neg_neg, Pi.sub_apply,
    Pi.one_apply, sub_apply, one_apply_eq_self] using h

end Second

end Smooth

end Algebraic

/-! ### Metric compatibility -/

section Metric

variable [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} {P : Π x : M, V x →L[ℝ] V x}

/-- *The projected connection of a field of orthogonal projections is metric.* If $`\nabla` is
metric and {lean}`P` is a differentiable field of self-adjoint projections, then $`\nabla^P` is
metric. -/
theorem IsMetricCompatible.projected (hcov : cov.IsMetricCompatible)
    (hP : ∀ x, MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPadj : ∀ x a b, inner ℝ (P x a) b = inner ℝ a (P x b))
    (hPP : ∀ y a, P y (P y a) = P y a) :
    (cov.projected P).IsMetricCompatible := by
  refine (hcov.addOneForm_iff (projectedForm cov P)).2 fun x X u v ↦ ?_
  -- `∇_X P` is self-adjoint, and `(∇_X P) P = (1 - P)(∇_X P)`.
  have hsa (a b : V x) : inner ℝ (cov.hom cov P x X a) b = inner ℝ a (cov.hom cov P x X b) :=
    hcov.inner_hom_eq (hP x) (Filter.Eventually.of_forall hPadj) X a b
  simp only [projectedForm_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hsa u v, hsa (P x u) v, hPadj x u, cov.hom_apply_apply_eq_sub hPP (hP x) X v,
    inner_sub_right]
  ring

end Metric

section Norm

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : _root_.CovariantDerivative I F V) {P : Π x : M, V x →L[ℝ] V x} {x : M}

/-- *$`\nabla^P` and $`\nabla` differ by at most $`3 |\nabla P|`.* If {lean}`P` is an orthogonal
projection at {lean}`x`, the difference $`(\nabla_v P)(w - 2 P w)` between the projected connection
and $`\nabla` has norm at most $`3 \|\nabla P\| \|v\| \|w\|`. -/
theorem norm_hom_apply_sub_two_smul_le (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, inner ℝ (P x u) w = inner ℝ u (P x w)) (v : TangentSpace I x)
    (w : V x) :
    ‖cov.hom cov P x v w - (2 : ℝ) • cov.hom cov P x v (P x w)‖ ≤
      3 * ‖cov.hom cov P x‖ * ‖v‖ * ‖w‖ := by
  have hp := ContinuousLinearMap.isSymmetricProjection_of_apply hPP hPadj
  have hv := (cov.hom cov P x).le_opNorm v
  calc _ ≤ ‖cov.hom cov P x v w‖ + ‖(2 : ℝ) • cov.hom cov P x v (P x w)‖ := norm_sub_le _ _
    _ ≤ ‖cov.hom cov P x‖ * ‖v‖ * ‖w‖ + 2 * (‖cov.hom cov P x‖ * ‖v‖ * ‖w‖) := by
        rw [norm_smul, Real.norm_two]
        gcongr
        · exact ((cov.hom cov P x v).le_opNorm w).trans (by gcongr)
        · exact ((cov.hom cov P x v).le_opNorm _).trans
            (mul_le_mul hv (hp.norm_apply_le w) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- *The covariant derivative is controlled by the projected one.* If {lean}`P` is an orthogonal
projection at {lean}`x`, then $`\|\nabla_v s\| \le (|\nabla^P s| + 3 \|\nabla P\| \|s\|) \|v\|`,
where $`|\nabla^P s|` is the Hilbert–Schmidt norm of the covariant derivative of {lean}`s` for the
projected connection. -/
theorem norm_apply_le_sqrt_innerCovariantDerivative_projected_add [FiniteDimensional ℝ E]
    (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, inner ℝ (P x u) w = inner ℝ u (P x w)) (s : Π y : M, V y)
    (v : TangentSpace I x) :
    ‖cov s x v‖ ≤ (√((cov.projected P).innerCovariantDerivative s s x) +
      3 * ‖cov.hom cov P x‖ * ‖s x‖) * ‖v‖ := by
  have heq : cov s x v = cov.projected P s x v -
      (cov.hom cov P x v (s x) - (2 : ℝ) • cov.hom cov P x v (P x (s x))) := by
    rw [cov.projected_apply]
    abel
  rw [heq]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ √((cov.projected P).innerCovariantDerivative s s x) * ‖v‖ +
        3 * ‖cov.hom cov P x‖ * ‖v‖ * ‖s x‖ :=
      add_le_add ((cov.projected P).norm_apply_le_sqrt_innerCovariantDerivative s x v)
        (cov.norm_hom_apply_sub_two_smul_le hPP hPadj v (s x))
    _ = _ := by ring

end Norm

end CovariantDerivative
