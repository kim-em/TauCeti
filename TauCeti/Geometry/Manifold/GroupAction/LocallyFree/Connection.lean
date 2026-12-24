/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Connection forms of locally free actions

Let a finite-dimensional real Lie group $`G` act smoothly on a finite-dimensional manifold $`M`, and
suppose the action is *locally free*: every isotropy algebra
$`\mathfrak{g}_x = \{\xi \mid \xi_M(x) = 0\}` is trivial, so that each orbit map
$`\xi \mapsto \xi_M(x)` is injective. For a free and proper action the connection forms of the
bundle of orbits, read on $`M`, are $`\mathfrak{g}`-valued one-forms $`A` with $`A(\xi_M) = -\xi`
and $`(a \bullet \cdot)^* A = \operatorname{Ad}(a) \circ A`
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection")}`ProperSMul.orbitConnectionForm_apply_fundamentalVectorField`,
{name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection")}`ProperSMul.mpullback_smul_orbitConnectionForm`).
A locally free action need not admit a principal bundle of orbits, but this file constructs
one-forms with the same two properties directly from a Riemannian metric.

Fix a smooth Riemannian metric $`\langle \cdot, \cdot \rangle` on $`M`. At each point $`x`, the
*Gram form* $`\Gamma_x(\xi, \eta) = \langle\xi_M(x), \eta_M(x)\rangle` is an inner product on
$`\mathfrak{g}`, since $`\xi \mapsto \xi_M(x)` is injective. The one-form
{forward}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm` sends a tangent vector $`v` at
$`x` to $`-\zeta`, where $`\zeta` is the unique element of $`\mathfrak{g}` with
$`\Gamma_x(\zeta, \eta) = \langle v, \eta_M(x)\rangle` for all $`\eta`: so $`\zeta_M(x)` is the
orthogonal projection of $`v` onto the orbit tangent space $`\mathfrak{g} \cdot x`. Equivalently,
$`A_x(v) = \xi` exactly when $`v + \xi_M(x)` is orthogonal to $`\mathfrak{g} \cdot x`
({forward}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_eq_iff`). Hence

* $`A(\xi_M) = -\xi`
  ({forward}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_fundamentalVectorField`),
  and its kernel at $`x` is the orthogonal complement of $`\mathfrak{g} \cdot x`, the horizontal
  space ({forward}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_eq_zero_iff`);
* if $`G` acts by isometries, then $`(a \bullet \cdot)^* A = \operatorname{Ad}(a) \circ A`
  ({forward}`Bundle.ContMDiffRiemannianMetric.mpullback_smul_locallyFreeConnectionForm`), since $`a`
  carries $`\xi_M` to $`(\operatorname{Ad}_a \xi)_M`
  ({name}`TauCeti.mfderiv_smul_fundamentalVectorField`) and preserves orthogonality. For a central
  element, for instance any element of a torus, $`A` is then invariant
  ({forward}`Bundle.ContMDiffRiemannianMetric.mpullback_smul_locallyFreeConnectionForm_of_mem_center`).

The form is smooth because the Gram forms $`\langle(\cdot)_M, (\cdot)_M\rangle` and the pairings
$`\langle V, (\cdot)_M\rangle` with a smooth vector field $`V` are smooth families of maps on the
finite-dimensional $`\mathfrak{g}`, since their values $`\langle\xi_M, \eta_M\rangle` and
$`\langle V, \eta_M\rangle` are smooth functions ({name}`TauCeti.contMDiffAt_clm_apply`), and
inversion of continuous linear equivalences is smooth ({name}`contDiffAt_map_inverse`).

A compact Lie group acting smoothly on a σ-compact Hausdorff manifold preserves some smooth metric
({name}`TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv`). So a locally free smooth action of
a compact Lie group has a one-form $`A` with $`A(\xi_M) = -\xi` and
$`(a \bullet \cdot)^* A = \operatorname{Ad}(a) \circ A`
({forward}`TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`). For
the right action $`z \cdot k = k^{-1} \cdot z`, whose fundamental vector fields are $`-\xi_M`, this
is a connection form in the convention $`A(\xi_{\mathrm{right}}) = \xi`. This applies in particular
to a torus acting locally freely on a regular level of a moment map, where such an invariant
connection enters the Duistermaat–Heckman variation formula.

## Main definitions

* {forward}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm` applied to $`g` and $`h`:
  the connection form of a locally free action defined by orthogonal projection onto the orbits for
  the metric $`g`.

## Main results

All but the last are in the namespace {name}`Bundle.ContMDiffRiemannianMetric`.

* {forward (full := Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_eq_iff)}`locallyFreeConnectionForm_apply_eq_iff`:
  $`A_x(v) = \xi` exactly when $`v + \xi_M(x)` is orthogonal to the orbit through $`x`.
* {forward (full := Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_fundamentalVectorField)}`locallyFreeConnectionForm_apply_fundamentalVectorField`:
  $`A(\xi_M) = -\xi`.
* {forward (full := Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_eq_zero_iff)}`locallyFreeConnectionForm_apply_eq_zero_iff`:
  the kernel of $`A_x` is the orthogonal complement of the orbit tangent space.
* {forward (full := Bundle.ContMDiffRiemannianMetric.mpullback_smul_locallyFreeConnectionForm)}`mpullback_smul_locallyFreeConnectionForm`:
  if $`a \in G` acts by an isometry, $`(a \bullet \cdot)^* A = \operatorname{Ad}(a) \circ A`.
* {forward (full := Bundle.ContMDiffRiemannianMetric.mpullback_smul_locallyFreeConnectionForm_of_mem_center)}`mpullback_smul_locallyFreeConnectionForm_of_mem_center`:
  if a central element acts by an isometry, $`A` is invariant under it.
* {forward}`TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`: a
  locally free smooth action of a compact Lie group has a connection form.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §1 (connection forms).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman
  theorem).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  (g : ContMDiffRiemannianMetric I' ∞ E' (fun x : M ↦ TangentSpace I' x))

namespace TauCeti

/-! ### The pointwise construction -/

variable (I G I') in
/-- The orbit map $`\xi \mapsto \xi_M(x)` at {lean}`x`, as a continuous linear map from the Lie
algebra. -/
private def orbitEval (x : M) : E →L[ℝ] E' :=
  -- `GroupLieAlgebra I G` and `TangentSpace I' x` are definitionally the model spaces `E` and
  -- `E'`; the ascription reads `InfinitesimalAction.eval` as a linear map between them.
  LinearMap.toContinuousLinearMap
    (show E →ₗ[ℝ] E' from (InfinitesimalAction.fundamental I G I' M).eval x)

private theorem orbitEval_apply (x : M) (ξ : E) :
    orbitEval I G I' x ξ = fundamentalVectorField (G := G) (I := I) I' ξ x :=
  ((InfinitesimalAction.fundamental I G I' M).eval_apply x ξ).trans
    (congrFun (InfinitesimalAction.fundamental_apply ξ) x)

variable (I G) in
/-- The pairing $`v \mapsto (\eta \mapsto \langle v, \eta_M(x)\rangle)` of tangent vectors at
{lean}`x` with the fundamental vector fields there. -/
private def orbitPairing (x : M) : E' →L[ℝ] E →L[ℝ] ℝ :=
  -- `TangentSpace I' x` is definitionally the model fibre `E'`; the ascription reads the metric
  -- at `x` as a bilinear form on `E'`.
  (show E' →L[ℝ] E' →L[ℝ] ℝ from g.inner x).bilinearComp (ContinuousLinearMap.id ℝ E')
    (orbitEval I G I' x)

variable (I G) in
/-- The Gram form $`\Gamma_x(\xi, \eta) = \langle\xi_M(x), \eta_M(x)\rangle` of the fundamental
vector fields at {lean}`x`. -/
private def orbitGram (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (orbitPairing I G g x).comp (orbitEval I G I' x)

private theorem orbitPairing_apply (x : M) (v : TangentSpace I' x) (η : E) :
    orbitPairing I G g x v η = g.inner x v (fundamentalVectorField (G := G) (I := I) I' η x) := by
  rw [← orbitEval_apply]
  -- Both sides are now `g.inner x v (orbitEval I G I' x η)`, by unfolding `orbitPairing`.
  rfl

private theorem orbitGram_apply (x : M) (ξ η : E) :
    orbitGram I G g x ξ η = g.inner x (fundamentalVectorField (G := G) (I := I) I' ξ x)
      (fundamentalVectorField (G := G) (I := I) I' η x) := by
  rw [← orbitPairing_apply, ← orbitEval_apply]
  -- Both sides are now `orbitPairing I G g x (orbitEval I G I' x ξ) η`, by unfolding `orbitGram`.
  rfl

/-- At a point where the orbit map is injective, the Gram form is injective. -/
private theorem orbitGram_injective {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    Injective (orbitGram I G g x) := by
  refine (injective_iff_map_eq_zero (orbitGram I G g x)).2 fun ξ hξ ↦
    (injective_iff_map_eq_zero ((InfinitesimalAction.fundamental I G I' M).eval x)).1
      ((InfinitesimalAction.isotropy_eq_bot_iff _ x).1 hx) ξ ?_
  have hξξ : g.inner x (fundamentalVectorField (G := G) (I := I) I' ξ x)
      (fundamentalVectorField (G := G) (I := I) I' ξ x) = 0 := by
    rw [← orbitGram_apply]
    exact congrArg (· ξ) hξ
  -- `orbitEval` is `InfinitesimalAction.eval` read on the model spaces.
  change orbitEval I G I' x ξ = 0
  rw [orbitEval_apply]
  by_contra hne
  exact (g.pos x _ hne).ne' hξξ

/-- At a point where the action is locally free, the Gram form as a continuous linear
equivalence between {lean}`E` and its continuous dual. -/
private def orbitGramEquiv {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  (LinearMap.linearEquivOfInjective (orbitGram I G g x : E →ₗ[ℝ] E →L[ℝ] ℝ)
    (orbitGram_injective g hx) ContinuousLinearMap.dual_finrank_eq.symm).toContinuousLinearEquiv

private theorem coe_orbitGramEquiv {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    (orbitGramEquiv g hx : E →L[ℝ] E →L[ℝ] ℝ) = orbitGram I G g x :=
  ContinuousLinearMap.ext fun ξ ↦ by
    simp [orbitGramEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearMap.linearEquivOfInjective_apply]

variable (I G) in
/-- The value at {lean}`x` of the connection form:
$`v \mapsto -\Gamma_x^{-1} \langle v, (\cdot)_M(x)\rangle`. -/
private def connectionFormAt (x : M) : E' →L[ℝ] E :=
  -((orbitGram I G g x).inverse.comp (orbitPairing I G g x))

private theorem connectionFormAt_apply_eq_neg_inverse (x : M) (v : TangentSpace I' x) :
    connectionFormAt I G g x v = -(orbitGram I G g x).inverse (orbitPairing I G g x v) :=
  (rfl)

private theorem connectionFormAt_apply {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (v : E') :
    connectionFormAt I G g x v = -(orbitGramEquiv g hx).symm (orbitPairing I G g x v) := by
  rw [connectionFormAt, ← coe_orbitGramEquiv g hx, ContinuousLinearMap.inverse_equiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

/-- *The pointwise characterization.* At a point where the action is locally free, $`A_x(v) = \xi`
exactly when $`\langle v, \eta_M(x)\rangle + \Gamma_x(\xi, \eta) = 0` for every $`\eta`. -/
private theorem connectionFormAt_eq_iff {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (v : E') (ξ : E) :
    connectionFormAt I G g x v = ξ ↔
      ∀ η, orbitPairing I G g x v η + orbitGram I G g x ξ η = 0 := by
  rw [connectionFormAt_apply g hx, neg_eq_iff_eq_neg, ← coe_orbitGramEquiv g hx,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq, eq_comm,
    ContinuousLinearMap.ext_iff]
  refine forall_congr' fun η ↦ ?_
  rw [map_neg, neg_apply, neg_eq_iff_add_eq_zero, add_comm]

/-! ### Smoothness -/

/-- The fundamental vector fields are smooth. -/
private theorem contMDiffAt_orbitEval (ξ : E) (x₀ : M) :
    ContMDiffAt I' I'.tangent ∞ (fun y ↦ (⟨y, orbitEval I G I' y ξ⟩ : TangentBundle I' M)) x₀ := by
  simp_rw [orbitEval_apply]
  exact contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ x₀

/-- The Gram form is a smooth function of the point. -/
private theorem contMDiffAt_orbitGram (x₀ : M) :
    ContMDiffAt I' 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (orbitGram I G g) x₀ :=
  contMDiffAt_clm_apply.2 fun ξ ↦ contMDiffAt_clm_apply.2 fun η ↦ by
    simp_rw [orbitGram_apply, ← orbitEval_apply]
    exact g.contMDiffAt_inner (contMDiffAt_orbitEval ξ x₀) (contMDiffAt_orbitEval η x₀)

/-- The pairing of a smooth vector field with the fundamental vector fields is smooth. -/
private theorem contMDiffAt_orbitPairing {x₀ : M} {V : ∀ y : M, TangentSpace I' y}
    (hV : ContMDiffAt I' I'.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I' M)) x₀) :
    ContMDiffAt I' 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun y ↦ orbitPairing I G g y (V y)) x₀ :=
  contMDiffAt_clm_apply.2 fun η ↦ by
    simp_rw [orbitPairing_apply, ← orbitEval_apply]
    exact g.contMDiffAt_inner hV (contMDiffAt_orbitEval η x₀)

variable (I G) in
/-- The value at {lean}`x` of the connection form, as an alternating one-form on tangent vectors. -/
private def connectionFormValue (x : M) : TangentSpace I' x [⋀^Fin 1]→L[ℝ] E :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I' x) E (0 : Fin 1)
    -- `TangentSpace I' x` is definitionally the model fibre `E'`; the ascription reads the
    -- linear map on `E'` as one on tangent vectors at `x`.
    (show TangentSpace I' x →L[ℝ] E from (connectionFormAt I G g x : E' →L[ℝ] E))

/-- The value of the connection form at {lean}`x` evaluates through its single vector. -/
private theorem connectionFormValue_apply (x : M) (v : Fin 1 → TangentSpace I' x) :
    connectionFormValue I G g x v = connectionFormAt I G g x (v 0) :=
  (rfl)

/-- For a locally free action, the pointwise connection forms make up a smooth one-form. -/
private theorem isSmoothForm_connectionFormValue
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    IsSmoothForm I' ∞ (connectionFormValue I G g) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  set e := trivializationAt E' (TangentSpace I' : M → Type _) x₀
  -- The local vector field `y ↦ e⁻¹ (v 0)`, constant in the trivialization, is smooth.
  have hV : ContMDiffAt I' I'.tangent ∞
      (fun y ↦ (⟨y, e.symmL ℝ y (v 0)⟩ : TangentBundle I' M)) x₀ :=
    (e.contMDiffOn_section_symmL subset_rfl (contMDiffOn_const (c := v 0))).contMDiffAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E' _ x₀))
  -- The inverse of the Gram form is smooth near `x₀`, where the Gram form is invertible.
  have hinv : ContMDiffAt I' 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞
      (fun y ↦ (orbitGram I G g y).inverse) x₀ :=
    (contMDiffAt_orbitGram g (I := I) (G := G) x₀).clm_inverse
      ⟨orbitGramEquiv g (h x₀), coe_orbitGramEquiv g (h x₀)⟩
  have hP := contMDiffAt_orbitPairing g (I := I) (G := G) hV
  exact ((hinv.clm_apply hP).neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (connectionFormValue_apply g y _).trans
      (connectionFormAt_apply_eq_neg_inverse g y _))

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

/-! ### The connection form -/

/-- *The connection form of a locally free action.* For a smooth action of a Lie group {lean}`G` on
{lean}`M` with trivial isotropy algebras and a smooth Riemannian metric {lean}`g` on {lean}`M`, the
$`\mathfrak{g}`-valued one-form sending $`v` at $`x` to $`-\zeta`, where $`\zeta_M(x)` is the
orthogonal projection of $`v` onto the orbit tangent space $`\mathfrak{g} \cdot x`. It takes the
value $`-\xi` on $`\xi_M`
({forward}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm_apply_fundamentalVectorField`),
and when {lean}`G` acts by isometries it transforms by $`\operatorname{Ad}`
({forward}`Bundle.ContMDiffRiemannianMetric.mpullback_smul_locallyFreeConnectionForm`). -/
def locallyFreeConnectionForm
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    SmoothForm I' M E 1 :=
  ⟨connectionFormValue I G g, (isSmoothForm_connectionFormValue g h).mem_smoothBundleForms⟩

variable {g} {h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥}

private theorem locallyFreeConnectionForm_val_apply (x : M) (v : TangentSpace I' x) :
    (locallyFreeConnectionForm g h).val x ![v] = connectionFormAt I G g x v :=
  connectionFormValue_apply g x ![v]

/-- *The connection form is orthogonal projection onto the orbits.* $`A_x(v) = \xi` exactly when
$`v + \xi_M(x)` is orthogonal to every fundamental vector field at {lean}`x`, that is, when
$`-\xi_M(x)` is the orthogonal projection of {lean}`v` onto the orbit tangent space. -/
theorem locallyFreeConnectionForm_apply_eq_iff (x : M) (v : TangentSpace I' x)
    (ξ : GroupLieAlgebra I G) :
    (locallyFreeConnectionForm g h).val x ![v] = ξ ↔
      ∀ η : GroupLieAlgebra I G,
        g.inner x (v + fundamentalVectorField I' ξ x) (fundamentalVectorField I' η x) = 0 := by
  rw [locallyFreeConnectionForm_val_apply]
  refine (connectionFormAt_eq_iff g (h x) v ξ).trans (forall_congr' fun η ↦ ?_)
  rw [orbitPairing_apply, orbitGram_apply (E := E) g x ξ η, map_add, add_apply]

/-- *The connection form takes the value $`-\xi` on $`\xi_M`.* -/
@[simp]
theorem locallyFreeConnectionForm_apply_fundamentalVectorField (x : M)
    (ξ : GroupLieAlgebra I G) :
    (locallyFreeConnectionForm g h).val x ![fundamentalVectorField I' ξ x] = -ξ := by
  refine (locallyFreeConnectionForm_apply_eq_iff x _ (-ξ)).2 fun η ↦ ?_
  rw [fundamentalVectorField_neg, Pi.neg_apply, add_neg_cancel, map_zero,
    zero_apply]

/-- *The horizontal space is the orthogonal complement of the orbit.* The connection form vanishes
on {lean}`v` exactly when {lean}`v` is orthogonal to every fundamental vector field at {lean}`x`. -/
theorem locallyFreeConnectionForm_apply_eq_zero_iff (x : M) (v : TangentSpace I' x) :
    (locallyFreeConnectionForm g h).val x ![v] = 0 ↔
      ∀ η : GroupLieAlgebra I G, g.inner x v (fundamentalVectorField I' η x) = 0 := by
  refine (locallyFreeConnectionForm_apply_eq_iff x v 0).trans ?_
  rw [fundamentalVectorField_zero]
  simp only [Pi.zero_apply, add_zero]

/-- *The connection form transforms by $`\operatorname{Ad}` under isometries.* If $`a \in G` acts by
an isometry of {lean}`g`, then $`(a \bullet \cdot)^* A = \operatorname{Ad}(a) \circ A`. -/
theorem mpullback_smul_locallyFreeConnectionForm (a : G)
    (hg : ∀ (x : M) (v w : TangentSpace I' x),
      g.inner (a • x) (mfderiv I' I' (a • ·) x v) (mfderiv I' I' (a • ·) x w) = g.inner x v w) :
    SmoothForm.mpullback (fun x : M ↦ a • x) (ContMDiffSMul.contMDiff_const_smul (I := I) a)
        (locallyFreeConnectionForm g h) =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a)
        (locallyFreeConnectionForm g h) := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.mpullback_apply_one,
    SmoothForm.coe_mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a)]
  refine Eq.trans ?_ (RoughForm.mapCoeff_apply (F := E) (G := E)
    (Lie.adjointContinuousLinearMap (I := I) a) _ x _).symm
  set ξ : GroupLieAlgebra I G := (locallyFreeConnectionForm g h).val x ![v 0] with hξ
  refine (locallyFreeConnectionForm_apply_eq_iff (h := h) (a • x) _
    (Lie.adjointContinuousLinearMap (I := I) a ξ)).2 fun η ↦ ?_
  -- Write `η = Ad_a (Ad_{a⁻¹} η)` and move both fundamental vector fields back to `x`.
  have hη := (Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := I) a η).symm
  rw [hη, ← mfderiv_smul_fundamentalVectorField, ← mfderiv_smul_fundamentalVectorField, ← map_add,
    hg]
  exact (locallyFreeConnectionForm_apply_eq_iff x (v 0) ξ).1 hξ.symm _

/-- *The connection form is invariant under central isometries.* If a central element {lean}`a` of
{lean}`G` acts by an isometry of {lean}`g`, then its adjoint action is trivial, so
$`(a \bullet \cdot)^* A = A`. This applies to every element of a commutative group, such as a torus.
-/
theorem mpullback_smul_locallyFreeConnectionForm_of_mem_center {a : G}
    (ha : a ∈ Subgroup.center G)
    (hg : ∀ (x : M) (v w : TangentSpace I' x),
      g.inner (a • x) (mfderiv I' I' (a • ·) x v) (mfderiv I' I' (a • ·) x w) = g.inner x v w) :
    SmoothForm.mpullback (fun x : M ↦ a • x) (ContMDiffSMul.contMDiff_const_smul (I := I) a)
        (locallyFreeConnectionForm g h) = locallyFreeConnectionForm g h := by
  rw [mpullback_smul_locallyFreeConnectionForm a hg,
    Lie.adjointContinuousLinearMap_eq_id_of_mem_center ha]
  exact LinearMap.congr_fun (SmoothForm.mapCoeff_id (F := E)) _

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open Bundle.ContMDiffRiemannianMetric

/-- *Locally free actions of compact Lie groups have connection forms.* If a compact Lie group
{lean}`G` acts smoothly on a σ-compact Hausdorff manifold {lean}`M` with trivial isotropy algebras,
then {lean}`M` carries a $`\mathfrak{g}`-valued one-form $`A` with
$`(a \bullet \cdot)^* A = \operatorname{Ad}(a) \circ A` for every $`a \in G` and $`A(\xi_M) = -\xi`
for every $`\xi \in \mathfrak{g}`. It is the connection form of a {lean}`G`-invariant metric
({name}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`). -/
theorem exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    [CompactSpace G] [T2Space M] [SigmaCompactSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ A : SmoothForm I' M E 1,
      (∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) ∧
      ∀ (x : M) (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T1Space G := I.t1Space G
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun x : M ↦ TangentSpace I' x)
  -- Haar averaging needs the action to be `C^(n + 1)` for a `C^n` metric; for `n = ∞` this is
  -- smoothness.
  have : ContMDiffSMul I I' (∞ + 1) G M := by
    rwa [ENat.coe_top_add_one]
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_mfderiv (G := G) (n := ⊤) I g₀
  exact ⟨g.locallyFreeConnectionForm h, fun a ↦ mpullback_smul_locallyFreeConnectionForm a (hg a),
    locallyFreeConnectionForm_apply_fundamentalVectorField⟩

end TauCeti
