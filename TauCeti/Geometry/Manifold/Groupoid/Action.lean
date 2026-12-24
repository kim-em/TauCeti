/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action
public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.Groupoid.Fibers
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth actions of Lie groupoids

Let $`\Gamma \rightrightarrows M` be a Lie groupoid ({name}`TauCeti.IsLieGroupoid` applied to $`I`,
$`J` and $`C`, with objects $`C` and total arrows $`\Gamma =` {name}`Quiver.Total` $`C`), with
source $`s` and target $`t`, and let $`p : X \to C` be a smooth map from a finite-dimensional
boundaryless manifold, the _anchor_ (or moment map). An algebraic left action of $`C` on $`p`
({name}`TauCeti.GroupoidAction` of $`C` and $`p`) lets an arrow $`g` act on the points $`x` with
$`s(g) = p(x)`, so it is a map on the fibre product

$`\Gamma \times_{s, p} X = \{(g, x) \mid s(g) = p(x)\}`.

Since $`s` is a submersion, it is transverse to $`p` whether or not $`p` is a submersion, and this
*action domain* is an embedded submanifold of $`\Gamma \times X` of dimension
$`\dim \Gamma + \dim X - \dim M` ({forward}`TauCeti.IsLieGroupoid.actionDomainChartedSpace`), with
the universal property of the fibre product
({forward}`TauCeti.IsLieGroupoid.contMDiff_actionDomain_iff`). Its projection to $`X` is a
submersion ({forward}`TauCeti.IsLieGroupoid.isSubmersion_snd_actionDomain`), and so is its
projection to $`\Gamma` when $`p` is a submersion
({forward}`TauCeti.IsLieGroupoid.isSubmersion_fst_actionDomain`).

The action is *smooth* ({forward}`TauCeti.IsLieGroupoidAction` applied to $`I`, $`J`, $`K` and $`p`)
when its anchor is smooth and the action map $`(g, x) \mapsto g \cdot x` is smooth on the action
domain. Then acting by arrows that depend smoothly on a parameter on points that depend smoothly on
it gives points that depend smoothly on it ({forward}`ContMDiff.groupoidAct`,
{forward}`ContMDiffOn.groupoidAct`). In particular the orbit map $`g \mapsto g \cdot x` is smooth on
the source fibre $`s^{-1}(p(x))` ({forward}`TauCeti.IsLieGroupoidAction.contMDiff_act_sourceFiber`);
its differential at the unit is the infinitesimal action $`a \mapsto a_X(x)` of the Lie algebroid
({forward}`TauCeti.IsLieGroupoidAction.infinitesimalAction`), which the anchor $`p` carries to the
image $`\operatorname{dt}(a)` of $`a` under the anchor of the Lie algebroid
({forward}`TauCeti.IsLieGroupoidAction.mfderiv_infinitesimalAction`). The fibres of the anchor over
its regular values are embedded submanifolds, and an arrow $`f : m \longrightarrow n` between two
regular values, for instance any arrow when the anchor is a submersion, transports the fibre over
$`m` to the fibre over $`n` by a diffeomorphism, with inverse the transport along $`f^{-1}`
({forward}`TauCeti.IsLieGroupoidAction.fiberDiffeomorph`).

The basic examples:

* a Lie groupoid acts smoothly on its target map by composition
  ({forward}`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalRight`), the action whose isotropy
  quotients are the orbits of the groupoid;
* a Lie groupoid acts smoothly on its source map by composing before an arrow with the inverse
  ({forward}`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalLeft`);
* a Lie groupoid acts smoothly on its objects along the identity map, an arrow sending its source
  to its target ({forward}`TauCeti.IsLieGroupoid.isLieGroupoidAction_id`);
* an action of a Lie group $`G` on a manifold is an action of the one-object Lie groupoid
  {forward_lean}`CategoryTheory.SingleObj G` on the constant map to its object, and it is smooth as
  a groupoid action exactly when it is smooth as a group action
  ({forward}`TauCeti.OneObjectGroupoid.isLieGroupoidAction_iff_contMDiffSMul`).

These are the actions along whose moment maps symplectic groupoids act, and whose isotropy quotients
$`p^{-1}(\xi) / \Gamma_{\xi}` ({name}`TauCeti.GroupoidAction.IsotropyQuotient`) carry the reduced
spaces of groupoid reduction.

## Main definitions

* {forward}`TauCeti.IsLieGroupoid.actionDomainChartedSpace`: the manifold structure on the action
  domain $`\Gamma \times_{s, p} X`.
* {forward}`TauCeti.IsLieGroupoidAction`: a smooth action of a Lie groupoid on a smooth map.
* {forward}`TauCeti.IsLieGroupoidAction.infinitesimalAction`: the infinitesimal action of the Lie
  algebroid at a point.
* {forward}`TauCeti.IsLieGroupoidAction.fiberDiffeomorph`: the diffeomorphism between two regular
  fibres of the anchor induced by an arrow.

## Main results

* {forward}`TauCeti.IsLieGroupoid.contMDiff_actionDomain_iff`: the universal property of the action
  domain.
* {forward}`ContMDiff.groupoidAct`: smooth families of arrows act smoothly on smooth families of
  points.
* {forward}`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalRight`: a Lie groupoid acts smoothly on
  its target map.
* {forward}`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalLeft`: a Lie groupoid acts smoothly on
  its source map.
* {forward}`TauCeti.IsLieGroupoid.isLieGroupoidAction_id`: a Lie groupoid acts smoothly on its
  objects.
* {forward}`TauCeti.IsLieGroupoidAction.isSmoothEmbedding_graph`: the graph
  $`(g, x) \mapsto (g, x, g \cdot x)` of a smooth action is a smooth embedding.
* {forward}`TauCeti.IsLieGroupoidAction.mfderiv_infinitesimalAction`: $`dp(a_X(x)) = dt(a)`.
* {forward}`TauCeti.IsLieGroupoidAction.range_mfderiv_coe_fiber`: the tangent space of a regular
  fibre of the anchor is the kernel of its differential.
* {forward}`TauCeti.OneObjectGroupoid.isLieGroupoidAction_iff_contMDiffSMul`: smooth actions of
  {forward_lean}`CategoryTheory.SingleObj G` are the smooth actions of the Lie group $`G`.

## References

* K. C. H. Mackenzie, _General Theory of Lie Groupoids and Lie Algebroids_, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6.
* I. Moerdijk and J. Mrčun, _Introduction to Foliations and Lie Groupoids_, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.3.
* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4.
-/

public section

noncomputable section

open CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]

/-! ### The action domain -/

namespace IsLieGroupoid

variable {p : X → C} (hp : ContMDiff K I ∞ p)

omit [FiniteDimensional ℝ EX] [K.Boundaryless] [IsManifold K ∞ X] in
/-- The source map, a submersion, is transverse to every map $`p : X \to C`; this is the
transversality behind the manifold structure on the action domain. -/
theorem transverse_source_anchor (q : Quiver.Total C × X) :
    (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) q.1).range ⊔
      (((tangentSpaceCast I (p q.2) q.1.left).toContinuousLinearMap).comp
        (mfderiv K I p q.2)).range = ⊤ :=
  transverse_of_isSubmersion_left (by simp) (isSubmersion_source (I := I) (J := J) (C := C)) q

/-- The smooth manifold atlas on the *action domain* $`\Gamma \times_{s, p} X`, the pairs $`(g, x)`
of an arrow and a point over its source, constructed as the transverse fibre product of the source
map, a submersion, and the smooth map {lean}`p`. -/
@[expose, instance_reducible]
def actionDomainChartedSpace :
    ChartedSpace (Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
      {q : Quiver.Total C × X // q.1.left = p q.2} :=
  transverseFiberProductChartedSpace (n := ∞) (by simp) (contMDiff_source I J C) hp
    (fun q _ ↦ transverse_source_anchor I J q)

/-- The action domain is a smooth manifold of dimension $`\dim \Gamma + \dim X - \dim M`. -/
theorem isManifold_actionDomain :
    letI := actionDomainChartedSpace I J hp
    IsManifold 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) ∞
      {q : Quiver.Total C × X // q.1.left = p q.2} :=
  isManifold_transverseFiberProduct (n := ∞) (by simp) (contMDiff_source I J C) hp
    (fun q _ ↦ transverse_source_anchor I J q)

/-- The inclusion of the action domain into $`\Gamma \times X` is a smooth embedding. -/
theorem isSmoothEmbedding_coe_actionDomain :
    letI := actionDomainChartedSpace I J hp
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
      (J.prod K) ∞ (Subtype.val : {q : Quiver.Total C × X // q.1.left = p q.2} →
        Quiver.Total C × X) :=
  isSmoothEmbedding_coe_transverseFiberProduct (n := ∞) (by simp) (contMDiff_source I J C) hp
    (fun q _ ↦ transverse_source_anchor I J q)

/-- The projection from the action domain to {lean}`X` is a smooth submersion, since the source map
is one. -/
theorem isSubmersion_snd_actionDomain :
    letI := actionDomainChartedSpace I J hp
    Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K ∞
      (fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦ q.val.2) :=
  isSubmersion_snd_transverseFiberProduct (n := ∞) (by simp) (contMDiff_source I J C) hp
    (fun q _ ↦ transverse_source_anchor I J q)
    (isSubmersion_source (I := I) (J := J) (C := C))

/-- The projection from the action domain to the arrows is a smooth submersion when the anchor
{lean}`p` is one. -/
theorem isSubmersion_fst_actionDomain (hps : Manifold.IsSubmersion K I ∞ p) :
    letI := actionDomainChartedSpace I J hp
    Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J ∞
      (fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦ q.val.1) :=
  isSubmersion_fst_transverseFiberProduct (n := ∞) (by simp) (contMDiff_source I J C) hp
    (fun q _ ↦ transverse_source_anchor I J q) hps

/-- *The universal property of the action domain, on a set.* A map into the action domain is $`C^n`
on a set, for $`n \le \infty`, exactly when its arrow and its point are $`C^n` functions of the
parameter on that set. -/
theorem contMDiffOn_actionDomain_iff {EY HY Y : Type*} [NormedAddCommGroup EY]
    [NormedSpace ℝ EY] [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y]
    [ChartedSpace HY Y] {n : ℕ∞ω} (hn : n ≤ ∞)
    {f : Y → {q : Quiver.Total C × X // q.1.left = p q.2}} {s : Set Y} :
    letI := actionDomainChartedSpace I J hp
    ContMDiffOn L 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) n f s ↔
      ContMDiffOn L J n (fun y ↦ (f y).val.1) s ∧ ContMDiffOn L K n (fun y ↦ (f y).val.2) s := by
  let := actionDomainChartedSpace I J hp
  have := isManifold_actionDomain I J hp
  rw [((isSmoothEmbedding_coe_actionDomain I J hp).of_le hn).contMDiffOn_iff_comp,
    contMDiffOn_prod_iff]
  rfl

/-- *The universal property of the action domain.* A map into the action domain is $`C^n`, for
$`n \le \infty`, exactly when its arrow and its point are $`C^n` functions of the parameter. -/
theorem contMDiff_actionDomain_iff {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : Y → {q : Quiver.Total C × X // q.1.left = p q.2}} :
    letI := actionDomainChartedSpace I J hp
    ContMDiff L 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) n f ↔
      ContMDiff L J n (fun y ↦ (f y).val.1) ∧ ContMDiff L K n (fun y ↦ (f y).val.2) := by
  let := actionDomainChartedSpace I J hp
  simp only [← contMDiffOn_univ]
  exact contMDiffOn_actionDomain_iff I J hp hn

end IsLieGroupoid

/-! ### Smooth actions -/

variable (K) in
/-- A *smooth action* of the Lie groupoid {lean}`C` on the map $`p : X \to C`: an algebraic action
({lean}`TauCeti.GroupoidAction C p`) whose anchor {lean}`p` is smooth and whose action map
$`(g, x) \mapsto g \cdot x` is smooth on the action domain $`\Gamma \times_{s, p} X`, with its
fibre-product manifold structure {name}`TauCeti.IsLieGroupoid.actionDomainChartedSpace`. -/
class IsLieGroupoidAction (p : X → C) [GroupoidAction C p] : Prop where
  /-- The anchor of a smooth action is smooth. -/
  contMDiff_anchor : ContMDiff K I ∞ p
  /-- The action map is smooth on the action domain. -/
  contMDiff_act :
    letI := IsLieGroupoid.actionDomainChartedSpace I J contMDiff_anchor
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K ∞
      fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
        GroupoidAction.act q.val.1 q.val.2 q.property

/-- An action is smooth as soon as its anchor is smooth and its action map is the restriction to
the action domain of a smooth map on $`\Gamma \times X`. -/
theorem isLieGroupoidAction_of_eq {p : X → C} [GroupoidAction C p] (hp : ContMDiff K I ∞ p)
    {Φ : Quiver.Total C × X → X} (hΦ : ContMDiff (J.prod K) K ∞ Φ)
    (h : ∀ q : {q : Quiver.Total C × X // q.1.left = p q.2},
      GroupoidAction.act q.val.1 q.val.2 q.property = Φ q.val) :
    IsLieGroupoidAction I J K p where
  contMDiff_anchor := hp
  contMDiff_act := by
    let := IsLieGroupoid.actionDomainChartedSpace I J hp
    simp only [h]
    exact hΦ.comp (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff

/-- *Smooth families act smoothly, on a set.* For a smooth action, if the arrows $`a(y)` and the
points $`x(y)` with $`s(a(y)) = p(x(y))` are $`C^n` functions of the parameter $`y` on a set, for
$`n \le \infty`, then so is $`a y \cdot x y`. -/
theorem _root_.ContMDiffOn.groupoidAct {p : X → C} [GroupoidAction C p]
    [IsLieGroupoidAction I J K p] {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    {n : ℕ∞ω} (hn : n ≤ ∞) {s : Set Y} {a : Y → Quiver.Total C} {x : Y → X}
    (ha : ContMDiffOn L J n a s) (hx : ContMDiffOn L K n x s) (h : ∀ y, (a y).left = p (x y)) :
    ContMDiffOn L K n (fun y ↦ GroupoidAction.act (a y) (x y) (h y)) s := by
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hq := (IsLieGroupoid.contMDiffOn_actionDomain_iff I J hp hn
    (f := fun y ↦ ⟨(a y, x y), h y⟩)).2 ⟨ha, hx⟩
  exact ((IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := p)).of_le
    hn).comp_contMDiffOn hq

/-- *Smooth families act smoothly.* For a smooth action, if the arrows $`a(y)` and the points
$`x(y)` with $`s(a(y)) = p(x(y))` are $`C^n` functions of the parameter $`y`, for $`n \le \infty`,
then so is $`a y \cdot x y`. -/
theorem _root_.ContMDiff.groupoidAct {p : X → C} [GroupoidAction C p]
    [IsLieGroupoidAction I J K p] {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    {n : ℕ∞ω} (hn : n ≤ ∞) {a : Y → Quiver.Total C} {x : Y → X} (ha : ContMDiff L J n a)
    (hx : ContMDiff L K n x) (h : ∀ y, (a y).left = p (x y)) :
    ContMDiff L K n fun y ↦ GroupoidAction.act (a y) (x y) (h y) :=
  contMDiffOn_univ.1 ((contMDiffOn_univ.2 ha).groupoidAct I J hn (contMDiffOn_univ.2 hx) h)

namespace IsLieGroupoidAction

variable {p : X → C} [GroupoidAction C p] [IsLieGroupoidAction I J K p]

/-- *The orbit map on a source fibre is smooth.* For a point {lean}`x`, the map
$`g \mapsto g \cdot x` is smooth on the source fibre $`s^{-1}(p(x))`, with its regular-fibre
manifold structure. -/
theorem contMDiff_act_sourceFiber (x : X) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K ∞
      fun g : {g : Quiver.Total C // g.left = p x} ↦ GroupoidAction.act g.val x g.property := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  exact (IsLieGroupoid.isSmoothEmbedding_coe_sourceFiber I J (p x)).contMDiff.groupoidAct I J
    le_rfl contMDiff_const _

/-- The graph $`(g, x) \mapsto (g, x, g \cdot x)` of a smooth action is smooth on the action domain.
-/
theorem contMDiff_graph :
    letI := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_anchor (I := I) (J := J) (K := K)
      (p := p))
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) (J.prod (K.prod K)) ∞
      (GroupoidAction.graph (p := p)) := by
  have hp := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff
  rw [funext GroupoidAction.graph_apply]
  exact hemb.fst.prodMk (hemb.snd.prodMk (contMDiff_act (I := I) (J := J) (K := K) (p := p)))

/-- *The graph of a smooth action is a smooth embedding* $`(g, x) \mapsto (g, x, g \cdot x)` of the
action domain into $`\Gamma \times X \times X`: followed by the projection to $`\Gamma \times X`, it
is the inclusion of the action domain. -/
theorem isSmoothEmbedding_graph :
    letI := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_anchor (I := I) (J := J) (K := K)
      (p := p))
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
      (J.prod (K.prod K)) ∞ (GroupoidAction.graph (p := p)) := by
  have hp := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have := IsLieGroupoid.isManifold_actionDomain I J hp
  have hemb := IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp
  have hgr := contMDiff_graph I J (K := K) (p := p)
  -- The projection `(g, x, y) ↦ (g, x)` recovers the inclusion of the action domain.
  let π : Quiver.Total C × X × X → Quiver.Total C × X := fun e ↦ (e.1, e.2.1)
  have hπ : ContMDiff (J.prod (K.prod K)) (J.prod K) ∞ π :=
    contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
  have hcomp : π ∘ GroupoidAction.graph (p := p) = Subtype.val :=
    funext fun q ↦ by simp [π]
  refine ⟨hgr.isImmersion_of_injective_mfderiv (by simp) fun q ↦ ?_,
    Topology.IsEmbedding.of_comp hgr.continuous hπ.continuous (hcomp ▸ hemb.isEmbedding)⟩
  have hinj := hemb.isImmersion.mfderiv_injective (by simp) q
  rw [← hcomp, mfderiv_comp q ((hπ _).mdifferentiableAt (by simp))
    ((hgr q).mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-! ### The infinitesimal action -/

variable (K p) in
/-- The *infinitesimal action* at {lean}`x` of the Lie algebroid at {lean}`p x`: the differential at
the unit $`1_{p x}` of the orbit map $`g \mapsto g \cdot x` on the source fibre $`s^{-1}(p x)`. The
tangent space of the source fibre at the unit is the fibre $`\ker ds` of the Lie algebroid at
{lean}`p x` ({name}`TauCeti.IsLieGroupoid.range_mfderiv_coe_sourceFiber`), and the orbit map sends
the unit to $`1_{p x} \cdot x = x` ({name}`TauCeti.GroupoidAction.act_unit`), so the differential is
read in $`T_x X`. The value at $`a` is the velocity at $`\varepsilon = 0` of
$`g_{\varepsilon} \cdot x` for every smooth path $`g_{\varepsilon}` in the source fibre with
$`g_0 = 1_{p x}` and velocity $`a`. -/
def infinitesimalAction (x : X) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = p x}) →L[ℝ]
      TangentSpace K x :=
  letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  (tangentSpaceCast K (GroupoidAction.act ⟨p x, p x, 𝟙 (p x)⟩ x rfl) x :
      TangentSpace K (GroupoidAction.act ⟨p x, p x, 𝟙 (p x)⟩ x rfl) →L[ℝ] TangentSpace K x).comp
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K
      (fun g : {g : Quiver.Total C // g.left = p x} ↦ GroupoidAction.act g.val x g.property)
      ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩)

omit [FiniteDimensional ℝ EX] [K.Boundaryless] [IsManifold K ∞ X] [IsLieGroupoidAction I J K p] in
/-- The infinitesimal action is the differential of the orbit map at the unit, moved from the
tangent space at $`1_{p x} \cdot x` to the equal tangent space at {lean}`x`. -/
theorem infinitesimalAction_apply (x : X)
    (v : letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = p x})) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    infinitesimalAction I J K p x v =
      tangentSpaceCast K (GroupoidAction.act ⟨p x, p x, 𝟙 (p x)⟩ x rfl) x
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K
          (fun g : {g : Quiver.Total C // g.left = p x} ↦ GroupoidAction.act g.val x g.property)
          ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ v) :=
  (rfl)

/-- *The infinitesimal action covers the anchor.* The anchor {lean}`p` carries the infinitesimal
action of $`a` at {lean}`x` to the image $`\operatorname{dt}(a)` of $`a` under the anchor of the Lie
algebroid, the differential of the target map on the source fibre: $`dp(a_X(x)) = dt(a)`. This is
the differential of $`p(g \cdot x) = t(g)`. -/
@[simp]
theorem mfderiv_infinitesimalAction (x : X)
    (v : letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = p x})) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    mfderiv K I p x (infinitesimalAction I J K p x v) =
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun g : {g : Quiver.Total C // g.left = p x} ↦ g.val.right)
        ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ v := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  have hp := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  have horbit := ((contMDiff_act_sourceFiber I J (K := K) x) ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩
    ).mdifferentiableAt (by simp)
  -- `p ∘ (g ↦ g · x)` is the target map on the source fibre.
  have hcomp : (p ∘ fun g : {g : Quiver.Total C // g.left = p x} ↦
      GroupoidAction.act g.val x g.property) =ᶠ[nhds ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩]
      fun g ↦ g.val.right :=
    Filter.Eventually.of_forall fun g ↦ GroupoidAction.p_act g.val x g.property
  rw [infinitesimalAction_apply, ← tangentSpaceCast_self (mfderiv K I p x _)]
  -- Move the base point from `x` to `1_{p x} · x = x`, transporting `dp` back to `T_{p x} M`.
  refine (apply_eq_of_tangentSpaceCast (fun y (w : TangentSpace K y) ↦
    tangentSpaceCast I (p y) (p x) (mfderiv K I p y w)) (GroupoidAction.act_unit x).symm
    ((tangentSpaceCast_trans (GroupoidAction.act_unit x) (GroupoidAction.act_unit x).symm _).trans
      (tangentSpaceCast_self _))).trans ?_
  rw [← mfderiv_comp_apply _ ((hp _).mdifferentiableAt (by simp)) horbit, hcomp.mfderiv_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact (tangentSpaceCast_trans (GroupoidAction.p_act _ x rfl).symm
    (GroupoidAction.p_act _ x rfl) _).trans (tangentSpaceCast_self _)

/-! ### Transport between regular fibres -/

/-- The smooth manifold atlas on the fibre {lean}`{x | p x = m}` of the anchor over a regular value
{lean}`m`, constructed by {name}`TauCeti.regularFiberChartedSpace`. -/
@[expose, instance_reducible]
def fiberChartedSpace {m : C} (hm : IsRegularValue K I p m) :
    ChartedSpace (Fin (finrank ℝ EX - finrank ℝ E) → ℝ) {x : X // p x = m} :=
  regularFiberChartedSpace (m := ∞) (by simp)
    (contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    BoundarylessManifold.isInteriorPoint hm

/-- The fibre of the anchor over a regular value is a smooth manifold of dimension
$`\dim X - \dim M`. -/
theorem isManifold_fiber {m : C} (hm : IsRegularValue K I p m) :
    letI := fiberChartedSpace I J hm
    IsManifold 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞ {x : X // p x = m} :=
  isManifold_regularFiber (m := ∞) (by simp)
    (contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    BoundarylessManifold.isInteriorPoint hm

/-- The inclusion of the fibre of the anchor over a regular value is a smooth embedding. -/
theorem isSmoothEmbedding_coe_fiber {m : C} (hm : IsRegularValue K I p m) :
    letI := fiberChartedSpace I J hm
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K ∞
      (Subtype.val : {x : X // p x = m} → X) :=
  isSmoothEmbedding_coe_regularFiber (m := ∞) (by simp)
    (contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    BoundarylessManifold.isInteriorPoint hm

/-- The tangent image of the inclusion of the fibre of the anchor over a regular value is the
kernel of the differential of the anchor: $`T_x(p^{-1}(m)) = \ker dp_x`. -/
theorem range_mfderiv_coe_fiber {m : C} (hm : IsRegularValue K I p m) (x : {x : X // p x = m}) :
    letI := fiberChartedSpace I J hm
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val x).range =
      (mfderiv K I p x.val).ker :=
  range_mfderiv_coe_regularFiber (m := ∞) (by simp)
    (contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    BoundarylessManifold.isInteriorPoint hm x

/-- The transport $`x \mapsto f \cdot x` along an arrow $`f : m \longrightarrow n` is smooth between
the fibres of the anchor over two regular values {lean}`m` and {lean}`n`. -/
theorem contMDiff_fiberMap {m n : C} (f : m ⟶ n) (hm : IsRegularValue K I p m)
    (hn : IsRegularValue K I p n) :
    letI := fiberChartedSpace I J hm
    letI := fiberChartedSpace I J hn
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞ (GroupoidAction.fiberMap (p := p) f) := by
  let := fiberChartedSpace I J hm
  let := fiberChartedSpace I J hn
  have := isManifold_fiber I J hm
  have := isManifold_fiber I J hn
  refine ((isSmoothEmbedding_coe_fiber I J hn).contMDiff_iff_comp).2 ?_
  -- The transport is the action of the constant arrow `f` on the points of the fibre over `m`.
  have h : Subtype.val ∘ GroupoidAction.fiberMap (p := p) f =
      fun x : {x : X // p x = m} ↦ GroupoidAction.act ⟨m, n, f⟩ x.val x.property.symm :=
    funext fun x ↦ GroupoidAction.coe_fiberMap f x
  rw [h]
  exact contMDiff_const.groupoidAct I J le_rfl (isSmoothEmbedding_coe_fiber I J hm).contMDiff _

/-- *Arrows act by diffeomorphisms between regular fibres.* For a smooth action, the transport
$`x \mapsto f \cdot x` along an arrow $`f : m \longrightarrow n` between two regular values of the
anchor {lean}`p` is a diffeomorphism from the fibre of {lean}`p` over {lean}`m` onto the fibre over
{lean}`n`; its inverse is the transport along $`f^{-1}`. Every value of a submersive anchor is
regular. -/
def fiberDiffeomorph {m n : C} (f : m ⟶ n) (hm : IsRegularValue K I p m)
    (hn : IsRegularValue K I p n) :
    letI := fiberChartedSpace I J hm
    letI := fiberChartedSpace I J hn
    {x : X // p x = m} ≃ₘ^∞⟮𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)⟯ {x : X // p x = n} :=
  letI := fiberChartedSpace I J hm
  letI := fiberChartedSpace I J hn
  { toFun := GroupoidAction.fiberMap f
    invFun := GroupoidAction.fiberMap (inv f)
    left_inv := GroupoidAction.fiberMap_inv_fiberMap f
    right_inv := GroupoidAction.fiberMap_fiberMap_inv f
    contMDiff_toFun := contMDiff_fiberMap I J f hm hn
    contMDiff_invFun := contMDiff_fiberMap I J (inv f) hn hm }

@[simp]
theorem fiberDiffeomorph_apply {m n : C} (f : m ⟶ n) (hm : IsRegularValue K I p m)
    (hn : IsRegularValue K I p n) (x : {x : X // p x = m}) :
    letI := fiberChartedSpace I J hm
    letI := fiberChartedSpace I J hn
    fiberDiffeomorph I J f hm hn x = GroupoidAction.fiberMap f x :=
  (rfl)

@[simp]
theorem fiberDiffeomorph_symm_apply {m n : C} (f : m ⟶ n) (hm : IsRegularValue K I p m)
    (hn : IsRegularValue K I p n) (x : {x : X // p x = n}) :
    letI := fiberChartedSpace I J hm
    letI := fiberChartedSpace I J hn
    (fiberDiffeomorph I J f hm hn).symm x = GroupoidAction.fiberMap (inv f) x :=
  (rfl)

end IsLieGroupoidAction

/-! ### Examples -/

namespace IsLieGroupoid

/-- *A Lie groupoid acts smoothly on its target map* by composition: the arrow $`g` sends an
arrow $`a` with target $`s(g)` to $`a \gg g`. -/
instance isLieGroupoidAction_totalRight :
    IsLieGroupoidAction I J J (Quiver.Total.right : Quiver.Total C → C) where
  contMDiff_anchor := contMDiff_target I J C
  contMDiff_act := by
    let := actionDomainChartedSpace I J (contMDiff_target I J C)
    have hemb := (isSmoothEmbedding_coe_actionDomain I J (contMDiff_target I J C)).contMDiff
    simpa only [GroupoidAction.act_totalRight] using
      hemb.snd.totalComp I J C le_rfl hemb.fst fun q ↦ q.property.symm

/-- *A Lie groupoid acts smoothly on the sources of its arrows* by composing before them with
the inverse: the arrow $`k` sends an arrow $`a` with source $`s(k)` to $`k^{-1} \gg a`. -/
instance isLieGroupoidAction_totalLeft :
    IsLieGroupoidAction I J J (Quiver.Total.left : Quiver.Total C → C) where
  contMDiff_anchor := contMDiff_source I J C
  contMDiff_act := by
    let := actionDomainChartedSpace I J (contMDiff_source I J C)
    have hemb := (isSmoothEmbedding_coe_actionDomain I J (contMDiff_source I J C)).contMDiff
    have hinv : ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J ∞
        fun q : {q : Quiver.Total C × Quiver.Total C // q.1.left = q.2.left} ↦
          (⟨q.val.1.right, q.val.1.left, inv q.val.1.hom⟩ : Quiver.Total C) :=
      (contMDiff_inverse (I := I) (J := J) (C := C)).comp hemb.fst
    simpa only [GroupoidAction.act_totalLeft] using
      hinv.totalComp I J C le_rfl hemb.snd fun q ↦ q.property

/-- *A Lie groupoid acts smoothly on its objects* along the identity map: an arrow sends its
source to its target. -/
instance isLieGroupoidAction_id : IsLieGroupoidAction I J I (id : C → C) :=
  isLieGroupoidAction_of_eq I J contMDiff_id ((contMDiff_target I J C).comp contMDiff_fst)
    fun q ↦ GroupoidAction.act_id q.val.1 q.val.2 q.property

end IsLieGroupoid

namespace OneObjectGroupoid

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [SecondCountableTopology G] (Z : Type*) [TopologicalSpace Z] [ChartedSpace HX Z]
  [IsManifold K ∞ Z] [MulAction G Z]

/-- *Smooth actions of a one-object Lie groupoid are smooth group actions.* An action of a Lie group
{lean}`G` on a manifold {lean}`Z` is smooth as an action of the one-object Lie groupoid
{lean}`SingleObj G` on the constant map to its object exactly when $`(g, z) \mapsto g \cdot z` is
smooth. -/
theorem isLieGroupoidAction_iff_contMDiffSMul :
    IsLieGroupoidAction 𝓘(ℝ, Unit) IG K (fun _ : Z ↦ SingleObj.star G) ↔
      ContMDiffSMul IG K ∞ G Z := by
  -- The arrows of `SingleObj G` are the elements of `G`, through `arrowDiffeomorph`.
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ?_⟩
  · -- Pair each `(g, z)` with the arrow of `g`, a point of the action domain, and act.
    have hp := h.contMDiff_anchor
    let := IsLieGroupoid.actionDomainChartedSpace 𝓘(ℝ, Unit) IG hp
    let ι : G × Z → {q : Quiver.Total (SingleObj G) × Z // q.1.left = SingleObj.star G} :=
      fun q ↦ ⟨((arrowDiffeomorph IG ∞ G).symm q.1, q.2), rfl⟩
    have hι : ContMDiff (IG.prod K)
        𝓘(ℝ, Fin (finrank ℝ EG + finrank ℝ EX - finrank ℝ Unit) → ℝ) ∞ ι :=
      (IsLieGroupoid.contMDiff_actionDomain_iff 𝓘(ℝ, Unit) IG hp le_rfl).2
        ⟨(arrowDiffeomorph IG ∞ G).symm.contMDiff.comp contMDiff_fst, contMDiff_snd⟩
    refine (h.contMDiff_act.comp hι).congr fun q ↦ ?_
    simp [ι]
  · refine isLieGroupoidAction_of_eq 𝓘(ℝ, Unit) IG contMDiff_const
      (Φ := fun q ↦ arrowDiffeomorph IG ∞ G q.1 • q.2)
      (((arrowDiffeomorph IG ∞ G).contMDiff.comp contMDiff_fst).smul contMDiff_snd) fun q ↦ ?_
    simp

/-- A smooth action of a Lie group {lean}`G` is a smooth action of the one-object Lie groupoid
{lean}`SingleObj G` on the constant map to its object. -/
instance isLieGroupoidAction [ContMDiffSMul IG K ∞ G Z] :
    IsLieGroupoidAction 𝓘(ℝ, Unit) IG K (fun _ : Z ↦ SingleObj.star G) :=
  (isLieGroupoidAction_iff_contMDiffSMul IG G Z).2 inferInstance

end OneObjectGroupoid

end TauCeti
