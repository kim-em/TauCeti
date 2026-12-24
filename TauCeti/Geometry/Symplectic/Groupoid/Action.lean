/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Symplectic.Groupoid
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic actions of symplectic groupoids

Let $`\Gamma \rightrightarrows M` be a Lie groupoid ({name}`TauCeti.IsLieGroupoid` for $`I`, $`J`,
$`C`, with objects $`C` and total arrows $`\Gamma` = {name}`Quiver.Total` $`C`), with source $`s`
and target $`t`, carrying a two-form $`\Omega`, and let it act smoothly
({name}`TauCeti.IsLieGroupoidAction` for $`I`, $`J`, $`K`, $`p`) along a smooth map
$`\mu : X \to M`, the moment map, on a manifold $`X` with a two-form $`\sigma`. The action map
$`(g, x) \mapsto g \cdot x` is defined on the action domain
$`\Gamma \times_{s, \mu} X = \{(g, x) \mid s(g) = \mu(x)\}`, a manifold
({name}`TauCeti.IsLieGroupoid.actionDomainChartedSpace`). The form $`\sigma` is *multiplicative* for
the action ({forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction`) when

$`\operatorname{act}^* \sigma = \operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma`
on $`\Gamma \times_{s, \mu} X`,

with both projections taken from the same fibre product. A *symplectic action* of a symplectic
groupoid $`(\Gamma, \Omega)` on a symplectic manifold $`(X, \sigma)`
({forward}`TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction`) is a smooth action for which $`\sigma`
is multiplicative. This is the notion of Crainic, Fernandes and Mărcut (Definition 14.38). Its
moment map is equivariant, $`\mu(g \cdot x) = t(g)`, as for every groupoid action
({name}`TauCeti.GroupoidAction.p_act`).

* *Pointwise and along families.* Multiplicativity says that
  $`\sigma(d\operatorname{act}\,\xi, d\operatorname{act}\,\eta) = \Omega(d\operatorname{pr}_{\Gamma}\,\xi, d\operatorname{pr}_{\Gamma}\,\eta) + \sigma(d\operatorname{pr}_X\,\xi, d\operatorname{pr}_X\,\eta)`
  for tangent vectors $`\xi`, $`\eta` of the action domain
  ({forward}`TauCeti.SmoothTwoForm.isMultiplicativeAction_iff`). Consequently, for smooth families
  of arrows $`a(y)` and points $`x(y)` with $`s(a(y)) = \mu(x(y))`, the family $`a(y) \cdot x(y)`
  pulls $`\sigma` back to $`a^* \Omega + x^* \sigma`
  ({forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.eval₂_mfderiv_groupoidAct`).
* *The graph is Lagrangian.* The graph $`(g, x) \mapsto (g, x, g \cdot x)` of the action
  ({name}`TauCeti.GroupoidAction.graph`) is a smooth embedding of the action domain into
  $`\Gamma \times X \times X` ({name}`TauCeti.IsLieGroupoidAction.isSmoothEmbedding_graph`), and the
  form $`\Omega \oplus \sigma \oplus (-\sigma)` pulls back along it to
  $`\operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma - \operatorname{act}^* \sigma`
  ({forward}`TauCeti.SmoothTwoForm.mpullback_graph_prod_twistedProd`). So $`\sigma` is
  multiplicative exactly when the graph is isotropic, and, for a nondegenerate multiplicative
  $`\Omega` and a nondegenerate $`\sigma`, exactly when the graph is a Lagrangian embedding
  ({forward}`TauCeti.SmoothTwoForm.isMultiplicativeAction_iff_isLagrangianEmbedding_graph`): by the
  dimension count $`\dim \Gamma = 2 \dim M` of a symplectic groupoid, the action domain has half the
  dimension of $`\Gamma \times X \times X`.
* *Left multiplication.* A Lie groupoid acts on its target map by composition,
  $`g \cdot a = a \gg g` ({name}`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalRight`). For this
  action, with $`\sigma = \Omega`, the action map is the groupoid multiplication and the two
  projections are the projections of the composable pairs, so $`\Omega` is multiplicative for the
  action exactly when it is a multiplicative form
  ({forward}`TauCeti.SmoothTwoForm.isMultiplicativeAction_totalRight_iff`). Hence every symplectic
  groupoid acts symplectically on itself by left multiplication along its target map
  ({forward}`TauCeti.SmoothTwoForm.isSymplecticGroupoidAction_totalRight_iff`).
* *The action on the objects.* A Lie groupoid acts on its objects along the identity map, an arrow
  sending its source to its target ({name}`TauCeti.IsLieGroupoid.isLieGroupoidAction_id`). Every
  two-form $`\sigma` on the objects is multiplicative for this action and the coboundary
  $`t^* \sigma - s^* \sigma`
  ({forward}`TauCeti.SmoothTwoForm.isMultiplicativeAction_id_mpullback_target_sub_mpullback_source`).
  For the pair groupoid of a symplectic manifold $`(M, \sigma)`, whose form is this coboundary, this
  is a symplectic action on $`(M, \sigma)` with the identity as moment map
  ({forward}`TauCeti.PairGroupoid.isSymplecticGroupoidAction_id`).

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction` σ Ω I μ:
  $`\operatorname{act}^* \sigma = \operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma`
  on the action domain.
* {forward}`TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction` Ω σ I μ: a symplectic action of the
  symplectic groupoid $`(\Gamma, \Omega)` on the symplectic manifold $`(X, \sigma)`.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Definition 14.38 and Example 14.39.
* K. Mikami and A. Weinstein, _Moments and reduction for symplectic groupoids_, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]

/-! ### Multiplicative forms for an action -/

/-- A two-form {lean}`σ` on {lean}`X` is *multiplicative* for a smooth action of a Lie groupoid with
a two-form {lean}`Ω` on its arrows, along the moment map $`\mu : X \to C`, when
$`\operatorname{act}^* \sigma = \operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma`
on the action domain $`\Gamma \times_{s, \mu} X`, where $`\operatorname{act}(g, x) = g \cdot x` and
$`pr_{\Gamma}`, $`pr_X` are the two projections. -/
def IsMultiplicativeAction (σ : SmoothTwoForm K X) (Ω : SmoothTwoForm J (Quiver.Total C))
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ C] [IsLieGroupoid I J C]
    (μ : X → C) [GroupoidAction C μ] [IsLieGroupoidAction I J K μ] : Prop :=
  letI := IsLieGroupoid.actionDomainChartedSpace I J
    (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
  haveI := IsLieGroupoid.isManifold_actionDomain I J
    (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
  SmoothForm.mpullback
      (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
        GroupoidAction.act q.val.1 q.val.2 q.property)
      (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ)) σ =
    SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
        (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
          (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))).contMDiff.fst
        Ω +
      SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
        (IsLieGroupoid.isSubmersion_snd_actionDomain I J
          (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))).contMDiff σ

/-- A *symplectic action* of the symplectic groupoid $`(\Gamma, \Omega)` on the symplectic manifold
$`(X, \sigma)`, along the moment map $`\mu : X \to C`: a smooth action for which {lean}`σ` is
multiplicative,
$`\operatorname{act}^* \sigma = \operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma`
on the action domain. -/
structure IsSymplecticGroupoidAction (Ω : SmoothTwoForm J (Quiver.Total C))
    (σ : SmoothTwoForm K X) (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ C]
    [IsLieGroupoid I J C] (μ : X → C) [GroupoidAction C μ] [IsLieGroupoidAction I J K μ] :
    Prop where
  /-- The acting groupoid is a symplectic groupoid. -/
  isSymplecticGroupoid : Ω.IsSymplecticGroupoid I
  /-- The form on the space acted on is symplectic. -/
  isSymplectic : σ.IsSymplectic
  /-- The form on the space acted on is multiplicative for the action. -/
  isMultiplicativeAction : σ.IsMultiplicativeAction Ω I μ

variable {Ω : SmoothTwoForm J (Quiver.Total C)} {σ : SmoothTwoForm K X} {μ : X → C}
  [GroupoidAction C μ] [IsLieGroupoidAction I J K μ]

/-- *Multiplicativity for an action, unfolded.* -/
theorem isMultiplicativeAction_iff_mpullback :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      SmoothForm.mpullback
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
            GroupoidAction.act q.val.1 q.val.2 q.property)
          (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ)) σ =
        SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
            (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
              (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
                (p := μ))).contMDiff.fst Ω +
          SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
            (IsLieGroupoid.isSubmersion_snd_actionDomain I J
              (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
                (p := μ))).contMDiff σ :=
  Iff.rfl

/-- *Multiplicativity for an action, pointwise.* The form {lean}`σ` is multiplicative for the action
exactly when
$`\sigma(d\operatorname{act}\,\xi, d\operatorname{act}\,\eta) = \Omega(d\operatorname{pr}_{\Gamma}\,\xi, d\operatorname{pr}_{\Gamma}\,\eta) + \sigma(d\operatorname{pr}_X\,\xi, d\operatorname{pr}_X\,\eta)`
for all tangent vectors $`\xi`, $`\eta` of the action domain. -/
theorem isMultiplicativeAction_iff :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      ∀ (q : {q : Quiver.Total C × X // q.1.left = μ q.2})
        (ξ η : TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) q),
        σ.eval₂ (GroupoidAction.act q.val.1 q.val.2 q.property)
            (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
              (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
                GroupoidAction.act q.val.1 q.val.2 q.property) q ξ)
            (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
              (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
                GroupoidAction.act q.val.1 q.val.2 q.property) q η) =
          Ω.eval₂ q.val.1
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1) q ξ)
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1) q η) +
            σ.eval₂ q.val.2
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2) q ξ)
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2) q η) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  rw [isMultiplicativeAction_iff_mpullback, SmoothBundleForm.ext_eval₂_iff]
  simp only [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback]

/-- *Multiplicativity for an action along families.* If {lean}`σ` is multiplicative for the action
and $`a(y)`, $`x(y)` are $`C^1` families of arrows and points with $`s(a(y)) = \mu(x(y))`, then the
family $`a(y) \cdot x(y)` pulls {lean}`σ` back to $`a^* \Omega + x^* \sigma`:
$`\sigma(d(a \cdot x) v, d(a \cdot x) w) = \Omega(da v, da w) + \sigma(dx v, dx w)`. -/
theorem IsMultiplicativeAction.eval₂_mfderiv_groupoidAct (h : σ.IsMultiplicativeAction Ω I μ)
    {F G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {L : ModelWithCorners ℝ F G} [TopologicalSpace Y] [ChartedSpace G Y]
    {a : Y → Quiver.Total C} {x : Y → X} (ha : ContMDiff L J 1 a) (hx : ContMDiff L K 1 x)
    (hax : ∀ y, (a y).left = μ (x y)) (y : Y) (v w : TangentSpace L y) :
    σ.eval₂ (GroupoidAction.act (a y) (x y) (hax y))
        (mfderiv L K (fun y ↦ GroupoidAction.act (a y) (x y) (hax y)) y v)
        (mfderiv L K (fun y ↦ GroupoidAction.act (a y) (x y) (hax y)) y w) =
      Ω.eval₂ (a y) (mfderiv L J a y v) (mfderiv L J a y w) +
        σ.eval₂ (x y) (mfderiv L K x y v) (mfderiv L K x y w) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  -- The family factors through the action domain by `φ y = (a y, x y)`.
  let φ : Y → {q : Quiver.Total C × X // q.1.left = μ q.2} := fun y ↦ ⟨(a y, x y), hax y⟩
  have hφ := ((IsLieGroupoid.contMDiff_actionDomain_iff I J hμ (by simp) (f := φ)).2
    ⟨ha, hx⟩ y).mdifferentiableAt one_ne_zero
  have hact := ((IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ))
    (φ y)).mdifferentiableAt (by simp)
  have hp₁ := ((IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hμ).contMDiff.fst
    (φ y)).mdifferentiableAt (by simp)
  have hp₂ := ((IsLieGroupoid.isSubmersion_snd_actionDomain I J hμ).contMDiff
    (φ y)).mdifferentiableAt (by simp)
  have key := isMultiplicativeAction_iff.1 h (φ y)
    (mfderiv L 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y v)
    (mfderiv L 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y w)
  -- Each of `a · x`, `a` and `x` is the composite of `φ` with `act`, `pr_Γ` or `pr_X`.
  rwa [← mfderiv_comp_apply y hact hφ, ← mfderiv_comp_apply y hact hφ,
    ← mfderiv_comp_apply y hp₁ hφ, ← mfderiv_comp_apply y hp₁ hφ,
    ← mfderiv_comp_apply y hp₂ hφ, ← mfderiv_comp_apply y hp₂ hφ] at key

/-! ### The graph of the action -/

/-- *The graph pulls back $`\Omega \oplus \sigma \oplus (-\sigma)` to the defect of
multiplicativity.* Along the graph $`(g, x) \mapsto (g, x, g \cdot x)`, the form
$`\Omega \oplus \sigma \oplus (-\sigma)` on $`\Gamma \times X \times X`, the product of {lean}`Ω`
with the twisted product of {lean}`σ` with itself, pulls back to
$`\operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma - \operatorname{act}^* \sigma`.
-/
theorem mpullback_graph_prod_twistedProd :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    SmoothForm.mpullback (GroupoidAction.graph (p := μ))
        (IsLieGroupoidAction.contMDiff_graph I J (K := K) (p := μ))
        (prod Ω (twistedProd σ σ)) =
      SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
          (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
            (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
              (p := μ))).contMDiff.fst Ω +
        SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
          (IsLieGroupoid.isSubmersion_snd_actionDomain I J
            (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
              (p := μ))).contMDiff σ -
        SmoothForm.mpullback
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
            GroupoidAction.act q.val.1 q.val.2 q.property)
          (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ)) σ := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  -- The three components of the graph are `pr_Γ`, `pr_X` and the action map.
  have e₁ : Prod.fst ∘ GroupoidAction.graph (p := μ) = fun q ↦ q.val.1 :=
    funext fun q ↦ by simp
  have e₂ : (Prod.fst ∘ Prod.snd) ∘ GroupoidAction.graph (p := μ) = fun q ↦ q.val.2 :=
    funext fun q ↦ by simp
  have e₃ : (Prod.snd ∘ Prod.snd) ∘ GroupoidAction.graph (p := μ) =
      fun q ↦ GroupoidAction.act q.val.1 q.val.2 q.property :=
    funext fun q ↦ by simp
  simp only [prod_def, twistedProd_def, map_add, map_sub, SmoothForm.mpullback_mpullback, e₁, e₂,
    e₃]
  rw [add_sub_assoc]

/-- *Multiplicativity is isotropy of the graph.* The form {lean}`σ` is multiplicative for the action
exactly when the graph $`(g, x) \mapsto (g, x, g \cdot x)` pulls
$`\Omega \oplus \sigma \oplus (-\sigma)` back to zero. -/
theorem isMultiplicativeAction_iff_mpullback_graph_eq_zero :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      SmoothForm.mpullback (GroupoidAction.graph (p := μ))
        (IsLieGroupoidAction.contMDiff_graph I J (K := K) (p := μ))
        (prod Ω (twistedProd σ σ)) = 0 := by
  rw [isMultiplicativeAction_iff_mpullback, mpullback_graph_prod_twistedProd, sub_eq_zero,
    eq_comm]

/-- *The graph of a symplectic action is Lagrangian.* For a nondegenerate multiplicative form
{lean}`Ω` on the arrows and a nondegenerate form {lean}`σ` on {lean}`X`, the form {lean}`σ` is
multiplicative for the action exactly when the graph $`(g, x) \mapsto (g, x, g \cdot x)` is a
Lagrangian embedding of the action domain into $`\Gamma \times X \times X` with the form
$`\Omega \oplus \sigma \oplus (-\sigma)`. -/
theorem isMultiplicativeAction_iff_isLagrangianEmbedding_graph
    (hΩ : Ω.IsMultiplicative I) (hΩnd : Ω.IsNondegenerate) (hσ : σ.IsNondegenerate) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      (hΩnd.prod (hσ.twistedProd hσ)).IsLagrangianEmbedding
        𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
        (GroupoidAction.graph (p := μ)) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  have hemb := IsLieGroupoidAction.isSmoothEmbedding_graph I J (K := K) (p := μ)
  rw [IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb,
    isMultiplicativeAction_iff_mpullback_graph_eq_zero,
    ← IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero (hσ := hΩnd.prod (hσ.twistedProd hσ))]
  refine ⟨fun h ↦ IsNondegenerate.isLagrangianMap_iff_forall.2 fun q ↦ ?_,
    fun h ↦ h.isIsotropicMap⟩
  -- The action domain has half the dimension of `Γ × X × X`, since `dim Γ = 2 dim M`.
  have : Nonempty C := ⟨q.val.1.left⟩
  have hdim := hΩ.finrank_eq_two_mul hΩnd
  refine IsNondegenerate.isLagrangianMap_iff_forall.1
    (h.isLagrangianMap_of_finrank (hemb.isImmersion.mfderiv_injective (by simp)) ?_) q
  simp only [finrank_fin_fun, finrank_prod]
  omega

/-- A symplectic action of a symplectic groupoid has a Lagrangian graph
$`(g, x) \mapsto (g, x, g \cdot x)` in $`\Gamma \times X \times X` with the form
$`\Omega \oplus \sigma \oplus (-\sigma)`. -/
theorem IsSymplecticGroupoidAction.isLagrangianEmbedding_graph
    (h : IsSymplecticGroupoidAction Ω σ I μ) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    (h.isSymplecticGroupoid.isSymplectic.isNondegenerate.prod
      (h.isSymplectic.isNondegenerate.twistedProd
        h.isSymplectic.isNondegenerate)).IsLagrangianEmbedding
        𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
        (GroupoidAction.graph (p := μ)) :=
  (isMultiplicativeAction_iff_isLagrangianEmbedding_graph
    h.isSymplecticGroupoid.isMultiplicative h.isSymplecticGroupoid.isSymplectic.isNondegenerate
    h.isSymplectic.isNondegenerate).1 h.isMultiplicativeAction

/-! ### Left multiplication -/

/-- *The left action of a groupoid on itself.* For the action of a Lie groupoid on its target map by
composition, $`g \cdot a = a \gg g`, a two-form {lean}`Ω` on the arrows is multiplicative for the
action exactly when it is a multiplicative form: the action map is the groupoid multiplication, read
on the composable pairs $`(a, g)`. -/
theorem isMultiplicativeAction_totalRight_iff :
    Ω.IsMultiplicativeAction Ω I (Quiver.Total.right : Quiver.Total C → C) ↔
      Ω.IsMultiplicative I := by
  have ht := IsLieGroupoid.contMDiff_target I J C
  let := IsLieGroupoid.actionDomainChartedSpace I J ht
  let := IsLieGroupoid.composablePairsChartedSpace I J C
  have := IsLieGroupoid.isManifold_composablePairs I J C
  refine ⟨fun h ↦ isMultiplicative_iff.2 fun q ξ η ↦ ?_, fun h ↦
    isMultiplicativeAction_iff.2 fun q ξ η ↦ ?_⟩
  · -- On the composable pairs `(a, b)`, the arrow `b` acts on `a` by `a ≫ b`.
    have hp₁ := (IsLieGroupoid.isSubmersion_fst_composablePairs I J C).contMDiff.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hp₂ := (IsLieGroupoid.isSubmersion_snd_composablePairs I J C).contMDiff.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
    have key := h.eval₂_mfderiv_groupoidAct hp₂ hp₁
      (fun q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦ q.property.symm)
      q ξ η
    -- The action map `(b, a) ↦ b · a` is `a ≫ b`, at the point and as a function.
    have hc : (fun q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        GroupoidAction.act q.val.2 q.val.1 q.property.symm) =
        fun q ↦ q.val.1.comp q.val.2 q.property :=
      funext fun q ↦ GroupoidAction.act_totalRight _ _ _
    rw [GroupoidAction.act_totalRight, hc] at key
    exact key.trans (add_comm _ _)
  · -- On the action domain `(g, a)`, the action map is `a ≫ g`.
    have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J ht).contMDiff
    have key := h.eval₂_mfderiv_of_comp_eq (hemb.snd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (hemb.fst.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (fun q : {q : Quiver.Total C × Quiver.Total C // q.1.left = q.2.right} ↦ q.property.symm)
      (fun q ↦ (GroupoidAction.act_totalRight q.val.1 q.val.2 q.property).symm) q ξ η
    exact key.trans (add_comm _ _)

/-- *Every symplectic groupoid acts symplectically on itself.* The left action of a Lie groupoid on
its target map by composition, $`g \cdot a = a \gg g`, with the form {lean}`Ω` on both sides, is a
symplectic action exactly when $`(\Gamma, \Omega)` is a symplectic groupoid. -/
theorem isSymplecticGroupoidAction_totalRight_iff :
    IsSymplecticGroupoidAction Ω Ω I (Quiver.Total.right : Quiver.Total C → C) ↔
      Ω.IsSymplecticGroupoid I :=
  ⟨fun h ↦ h.isSymplecticGroupoid, fun h ↦
    ⟨h, h.isSymplectic, isMultiplicativeAction_totalRight_iff.2 h.isMultiplicative⟩⟩

/-! ### The action on the objects -/

/-- *The action on the objects.* For the action of a Lie groupoid on its objects along the identity
map, an arrow sending its source to its target, every two-form {lean}`σ` on the objects is
multiplicative for the coboundary $`t^* \sigma - s^* \sigma`: on the action domain the action map is
$`t \circ pr_{\Gamma}` and $`s \circ pr_{\Gamma} = pr_C`. -/
theorem isMultiplicativeAction_id_mpullback_target_sub_mpullback_source (σ : SmoothTwoForm I C) :
    σ.IsMultiplicativeAction
      (SmoothForm.mpullback Quiver.Total.right (IsLieGroupoid.contMDiff_target I J C) σ -
        SmoothForm.mpullback Quiver.Total.left (IsLieGroupoid.contMDiff_source I J C) σ)
      I (id : C → C) := by
  let := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_id (I := I) (n := ∞) (M := C))
  have := IsLieGroupoid.isManifold_actionDomain I J (contMDiff_id (I := I) (n := ∞) (M := C))
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
    (contMDiff_id (I := I) (n := ∞) (M := C))).contMDiff
  have ht := IsLieGroupoid.contMDiff_target I J C
  have hs := IsLieGroupoid.contMDiff_source I J C
  rw [isMultiplicativeAction_iff_mpullback, map_sub,
    SmoothForm.mpullback_mpullback_of_comp_eq hemb.fst ht
      (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := I) (p := (id : C → C)))
      contMDiff_id (funext fun q ↦ (GroupoidAction.act_id q.val.1 q.val.2 q.property).symm),
    SmoothForm.mpullback_mpullback_of_comp_eq hemb.fst hs hemb.snd contMDiff_id
      (funext fun q ↦ q.property)]
  simp only [SmoothForm.mpullback_id, LinearMap.id_apply, sub_add_cancel]

/-- *The pair groupoid acts symplectically on its objects.* For a symplectic form {lean}`σ` on
{lean}`M`, the pair groupoid of {lean}`M`, a symplectic groupoid for the twisted product
$`\operatorname{pr}_1^* \sigma - \operatorname{pr}_2^* \sigma` on its arrows $`M \times M` in
(target, source) coordinates, acts symplectically on its objects, carrying {lean}`σ`, along the
identity map: the arrow $`(y, x)` sends $`x` to $`y`. -/
theorem _root_.TauCeti.PairGroupoid.isSymplecticGroupoidAction_id {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    IsSymplecticGroupoidAction
      (SmoothForm.mpullback (PairGroupoid.arrowDiffeomorph I ∞ M)
        (PairGroupoid.arrowDiffeomorph I ∞ M).contMDiff (twistedProd σ σ))
      (SmoothForm.mpullback (PairGroupoid.objectDiffeomorph I ∞ M)
        (PairGroupoid.objectDiffeomorph I ∞ M).contMDiff σ)
      I (id : Codiscrete M → Codiscrete M) where
  isSymplecticGroupoid :=
    PairGroupoid.isSymplecticGroupoid_mpullback_arrowDiffeomorph_twistedProd hσ
  isSymplectic :=
    ((PairGroupoid.objectDiffeomorph I ∞ M).isLocalDiffeomorph.isSymplectic_mpullback_iff
      (PairGroupoid.objectDiffeomorph I ∞ M).surjective).2 hσ
  isMultiplicativeAction := by
    -- In `(target, source)` coordinates, the form is `t^* σ - s^* σ` for `σ` read on the objects.
    have ho := (PairGroupoid.objectDiffeomorph I ∞ M).contMDiff
    rw [twistedProd_def, map_sub,
      SmoothForm.mpullback_mpullback_of_comp_eq (PairGroupoid.arrowDiffeomorph I ∞ M).contMDiff
        contMDiff_fst (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M)) ho
        (funext fun a ↦ by simp),
      SmoothForm.mpullback_mpullback_of_comp_eq (PairGroupoid.arrowDiffeomorph I ∞ M).contMDiff
        contMDiff_snd (IsLieGroupoid.contMDiff_source I (I.prod I) (Codiscrete M)) ho
        (funext fun a ↦ by simp)]
    exact isMultiplicativeAction_id_mpullback_target_sub_mpullback_source _

end SmoothTwoForm

end TauCeti
