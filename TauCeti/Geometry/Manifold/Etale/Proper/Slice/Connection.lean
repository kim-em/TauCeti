/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.LeftAction
public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import scripts.DocRoles

set_option doc.verso true

/-!
# The connection of a slice presentation

Let a Lie group $`G` act smoothly on the left on $`M`, and let $`\sigma : X \to M` be a smooth map,
a family of slices. The arrows $`h : x \longrightarrow y` of the pullback of the action groupoid
$`G \ltimes M` along $`\sigma`, the elements with $`h \cdot \sigma x = \sigma y`, act on the trivial
principal bundle $`P = X \times G` by $`(x, t) \mapsto (y, h t)`, and the map
$`\pi(x, t) = t^{-1} \cdot \sigma x` from $`P` to $`M` ({name}`TauCeti.sliceBundleMap`) is invariant
under the arrows and turns the right action $`(x, t) \cdot k = (x, t k)` into
$`z \mapsto k^{-1} \cdot z`. This file transports connections from $`M` to $`P`.

Let $`A` be a $`\mathfrak{g}`-valued one-form on $`M` with $`A(\xi_M) = -\xi` and
$`(a \cdot {-})^* A = \operatorname{Ad}(a) \circ A`, such as the connection form of a $`G`-invariant
metric for a locally free action
({name}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`). Its pullback $`\pi^* A`
({forward}`TauCeti.sliceConnectionForm`) is

* a *principal connection* on $`P`: read on the charted total space of the trivial bundle
  {forward_lean}`Bundle.Trivial X G`, it is a connection form
  ({forward}`TauCeti.isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`), since $`\pi`
  reverses the action
  ({name}`TauCeti.PrincipalBundle.isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul`);
* *invariant under the arrows*. A local section of the arrows near $`x` is a pair of maps
  $`\tau : X \to X` and $`b : X \to G` with $`b(x') \cdot \sigma(x') = \sigma(\tau(x'))` near $`x`;
  it acts near $`(x, t)` by $`\psi(x', t') = (\tau x', b x' t')`, with $`\pi \circ \psi = \pi`, so
  $`\pi^* A` is invariant under $`\psi`
  ({forward}`TauCeti.sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq`). When the slice map
  $`(h, y) \mapsto h \cdot \sigma y` is a local diffeomorphism, every arrow
  $`h : x \longrightarrow y` lies on such a local section, with $`\tau` and $`b` smooth at $`x`
  ({name (full := CategoryTheory.InducedCategory.exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul)}`exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul`
  in the namespace {name}`CategoryTheory.InducedCategory`), whose action sends $`(x, t)` to the
  image $`(y, h t)` of $`(x, t)` under the arrow and preserves $`\pi^* A` there
  ({forward}`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`). More generally $`\pi^* A` is
  invariant under every map $`\psi` with $`\pi \circ \psi = \pi` near a point
  ({forward}`TauCeti.sliceConnectionForm_apply_mfderiv_of_eventuallyEq`).

On the unit section $`x \mapsto (x, 1)` it restricts to the pullback $`\sigma^* A`
({forward}`TauCeti.mpullback_prodMk_one_sliceConnectionForm`).

When a compact Lie group acts locally freely on a σ-compact manifold, such a form $`A` exists, the
connection form of an invariant metric, so the bundle of every smooth family of slices carries a
principal connection
({forward}`TauCeti.exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`), which is
invariant under the arrows when the slice map $`(h, y) \mapsto h \cdot \sigma y` is a local
diffeomorphism ({forward}`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`). This applies to a
torus acting on a locally free level of a moment map, where $`A` is supplied by
{name (full := TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg)}`exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`
in the namespace
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap")}`TauCeti.SmoothTwoForm.IsMomentMap`
and is moreover invariant, since the adjoint action of a torus is trivial.

## Main definitions

* {forward}`TauCeti.sliceConnectionForm`: the pullback $`\pi^* A` of a $`\mathfrak{g}`-valued
  one-form on $`M` along $`\pi(x, t) = t^{-1} \cdot \sigma x`.

## Main results

* {forward}`TauCeti.isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`: $`\pi^* A` is a
  principal connection on the trivial bundle $`X \times G`.
* {forward}`TauCeti.sliceConnectionForm_apply_mfderiv_of_eventuallyEq`: $`\pi^* A` is invariant
  under every map commuting with $`\pi` near a point.
* {forward}`TauCeti.sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq`: $`\pi^* A` is
  invariant under the action of local sections of the arrows that are differentiable at a point.
* {forward}`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`: when the slice map is a local
  diffeomorphism, every arrow acts through a local section of the arrows preserving $`\pi^* A`.
* {forward}`TauCeti.exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`: for a
  locally free action of a compact Lie group, the bundle of every family of slices carries a
  principal connection $`\pi^* A`.

## References

* I. Moerdijk and J. Mrčun, _Introduction to foliations and Lie groupoids_, Sections 5.3 and 5.4
  (étale groupoids of locally free actions and their bisections).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman
  theorem).
-/

public section

noncomputable section

open Bundle Filter MulOpposite TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]
  {σ : X → M}

variable (I G σ) in
/-- The *connection of a slice presentation*: for a smooth family of slices $`\sigma : X \to M` and
a $`\mathfrak{g}`-valued one-form {lean}`A` on {lean}`M`, the pullback $`\pi^* A` to the principal
bundle $`X \times G` along $`\pi(x, t) = t^{-1} \cdot \sigma x` ({name}`TauCeti.sliceBundleMap`).
When $`A(\xi_M) = -\xi` and $`(a \cdot {-})^* A = \operatorname{Ad}(a) \circ A`, it is a principal
connection ({forward}`TauCeti.isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`).
Independently of these conditions on {lean}`A`, it is invariant under the arrows when the slice map
$`(h, y) \mapsto h \cdot \sigma y` is a local diffeomorphism
({forward}`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`). -/
def sliceConnectionForm (hσ : ContMDiff J I' ∞ σ) (A : SmoothForm I' M E 1) :
    SmoothForm (J.prod I) (X × G) E 1 :=
  SmoothForm.mpullback (sliceBundleMap σ) (contMDiff_sliceBundleMap hσ) A

variable (hσ : ContMDiff J I' ∞ σ) (A : SmoothForm I' M E 1)

/-- The slice connection is the pullback of {lean}`A` along $`\pi(x, t) = t^{-1} \cdot \sigma x`. -/
theorem sliceConnectionForm_def :
    sliceConnectionForm I G σ hσ A =
      SmoothForm.mpullback (sliceBundleMap σ) (contMDiff_sliceBundleMap hσ) A :=
  (rfl)

/-- The slice connection evaluates {lean}`A` on the image of a tangent vector under $`\pi`. -/
theorem sliceConnectionForm_apply (q : X × G) (v : TangentSpace (J.prod I) q) :
    (sliceConnectionForm I G σ hσ A).val q ![v] =
      A.val (sliceBundleMap σ q) ![mfderiv (J.prod I) I' (sliceBundleMap σ) q v] :=
  SmoothForm.mpullback_apply_one _ _ A q v

/-- *The unit section.* Along $`x \mapsto (x, 1)`, the slice connection pulls back to $`\sigma^* A`.
-/
theorem mpullback_prodMk_one_sliceConnectionForm :
    SmoothForm.mpullback (fun x : X ↦ (x, (1 : G))) (contMDiff_id.prodMk contMDiff_const)
        (sliceConnectionForm I G σ hσ A) = SmoothForm.mpullback σ hσ A := by
  rw [sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ sliceBundleMap_mk_one x) A

/-! ### Invariance under the arrows -/

/-- *Invariance under maps commuting with $`\pi`.* If {lean}`ψ` is differentiable at {lean}`q` and
$`\pi \circ \psi = \pi` near {lean}`q`, then the slice connection at {lean}`ψ q`, evaluated on the
image of {lean}`v` under $`d\psi`, is its value at {lean}`q` on {lean}`v`. This is
{name}`TauCeti.SmoothForm.mpullback_apply_mfderiv_of_eventuallyEq` for the pullback along $`\pi`. -/
theorem sliceConnectionForm_apply_mfderiv_of_eventuallyEq {ψ : X × G → X × G} {q : X × G}
    (hψ : MDifferentiableAt (J.prod I) (J.prod I) ψ q)
    (hψπ : sliceBundleMap σ ∘ ψ =ᶠ[𝓝 q] sliceBundleMap σ) (v : TangentSpace (J.prod I) q) :
    (sliceConnectionForm I G σ hσ A).val (ψ q) ![mfderiv (J.prod I) (J.prod I) ψ q v] =
      (sliceConnectionForm I G σ hσ A).val q ![v] := by
  rw [sliceConnectionForm_def, ← SmoothForm.mpullback_apply_mfderiv_of_eventuallyEq _
    (contMDiff_sliceBundleMap hσ) A hψ hψπ ![v], Matrix.vec_single_eq_const,
    Matrix.vec_single_eq_const]

/-- *Invariance under local sections of the arrows.* Let $`\tau : X \to X` and $`b : X \to G` be
differentiable at {lean}`x` with $`b(x') \cdot \sigma(x') = \sigma(\tau(x'))` near {lean}`x`, so
that the arrows of the slice presentation labelled $`b(x')` from $`x'` to $`\tau x'` are defined
near {lean}`x`. Their action $`\psi(x', t') = (\tau x', b x' t')` on $`X \times G` preserves the
slice connection at $`(x, t)`.
-/
theorem sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq {τ : X → X} {b : X → G} {x : X}
    (hτ : MDifferentiableAt J J τ x) (hb : MDifferentiableAt J I b x)
    (hbσ : ∀ᶠ x' in 𝓝 x, b x' • σ x' = σ (τ x')) (t : G) (v : TangentSpace (J.prod I) (x, t)) :
    (sliceConnectionForm I G σ hσ A).val (τ x, b x * t)
        ![mfderiv (J.prod I) (J.prod I) (fun q : X × G ↦ (τ q.1, b q.1 * q.2)) (x, t) v] =
      (sliceConnectionForm I G σ hσ A).val (x, t) ![v] := by
  refine sliceConnectionForm_apply_mfderiv_of_eventuallyEq (ψ := fun q : X × G ↦
    (τ q.1, b q.1 * q.2)) hσ A ?_ ?_ v
  · exact (hτ.comp (x, t) mdifferentiableAt_fst).prodMk
      ((contMDiff_mul I ∞).mdifferentiableAt (by simp) |>.comp (x, t)
        ((hb.comp (x, t) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd))
  · -- `(b x' t')⁻¹ • σ (τ x') = t'⁻¹ • b x'⁻¹ • σ (τ x') = t'⁻¹ • σ x'` near `(x, t)`.
    filter_upwards [continuousAt_fst.preimage_mem_nhds hbσ] with q hq
    rw [Function.comp_apply, sliceBundleMap_mk, sliceBundleMap_apply, ← hq, mul_inv_rev,
      mul_smul, inv_smul_smul]

/-- *The arrows preserve the slice connection.* If the slice map $`(h, y) \mapsto h \cdot \sigma y`
is a smooth local diffeomorphism $`G \times X \to M`, every arrow $`a : x \longrightarrow y` extends
to maps $`\tau : X \to X` and $`b : X \to G` smooth at $`x` with
$`b(x') \cdot \sigma(x') = \sigma(\tau(x'))` near $`x`. Their action
$`\psi(x', t') = (\tau x', b x' t')` sends each $`(x, t)` to the image of $`(x, t)` under {lean}`a`,
and the slice connection at that image, evaluated on the image of $`v` under $`d\psi`, is its value
at $`(x, t)` on $`v`. -/
theorem exists_sliceConnectionForm_act_apply_mfderiv
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (a : Quiver.Total (CategoryTheory.InducedCategory (CategoryTheory.ActionCategory G M)
      fun x : X ↦ CategoryTheory.ActionCategory.objEquiv G M (σ x))) :
    ∃ (τ : X → X) (b : X → G), ContMDiffAt J J ∞ τ a.left ∧ ContMDiffAt J I ∞ b a.left ∧
      (∀ᶠ x' in 𝓝 a.left, b x' • σ x' = σ (τ x')) ∧
      ∀ (q : X × G) (h : a.left = q.1),
        (τ q.1, b q.1 * q.2) = GroupoidAction.act (p := sliceBundleProj G σ) a q h ∧
        ∀ v : TangentSpace (J.prod I) q,
          (sliceConnectionForm I G σ hσ A).val (GroupoidAction.act (p := sliceBundleProj G σ) a q h)
              ![mfderiv (J.prod I) (J.prod I) (fun q : X × G ↦ (τ q.1, b q.1 * q.2)) q v] =
            (sliceConnectionForm I G σ hσ A).val q ![v] := by
  obtain ⟨τ, b, hτ, hb, hbσ, hτa, hba⟩ :=
    CategoryTheory.InducedCategory.exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul hΦ a
  refine ⟨τ, b, hτ, hb, hbσ, fun ⟨x, t⟩ h ↦ ?_⟩
  obtain rfl : a.left = x := h
  have hact : (τ a.left, b a.left * t) =
      GroupoidAction.act (p := sliceBundleProj G σ) a (a.left, t) rfl := by
    rw [GroupoidAction.act_inducedActionCategoryProd, hτa, hba]
  refine ⟨hact, fun v ↦ ?_⟩
  rw [← hact]
  exact sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq hσ A
    (hτ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) hbσ t v

/-! ### The principal connection -/

/-- *The slice connection is a principal connection.* If $`A(\xi_M) = -\xi` and
$`(a \cdot {-})^* A = \operatorname{Ad}(a) \circ A`, then the slice connection, read on the charted
total space of the trivial principal bundle {lean}`Bundle.Trivial X G` with {lean}`G` acting by
right multiplication, is a connection form. -/
theorem isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm
    (hAξ : ∀ (y : M) (ξ : GroupLieAlgebra I G), A.val y ![fundamentalVectorField I' ξ y] = -ξ)
    (hAg : ∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) :
    IsConnectionForm (SmoothForm.mpullback (ManifoldTotalSpace.diffeomorphProd ∞ X G J I)
      (ManifoldTotalSpace.diffeomorphProd ∞ X G J I).contMDiff
      (sliceConnectionForm I G σ hσ A)) := by
  set d := ManifoldTotalSpace.diffeomorphProd ∞ X G J I
  rw [sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  refine isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul hAξ hAg _ fun z g ↦ ?_
  -- The right action of `g` multiplies the fibre coordinate by `g` and fixes the base point.
  have hd : d (op g • z) = ((d z).1, (d z).2 * g) := by
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial X G)).surjective z
    rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.diffeomorphProd_homeomorph,
      ManifoldTotalSpace.diffeomorphProd_homeomorph]
    exact Prod.ext rfl (op_smul_eq_mul g p.snd)
  rw [Function.comp_apply, Function.comp_apply, hd, sliceBundleMap_mk_mul]

/-! ### Locally free actions -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *Slice presentations of locally free actions carry principal connections.* If a compact Lie
group {lean}`G` acts smoothly on a σ-compact Hausdorff manifold {lean}`M` with trivial isotropy
algebras, then {lean}`M` carries a $`\mathfrak{g}`-valued one-form $`A` with
$`(a \cdot {-})^* A = \operatorname{Ad}(a) \circ A`, whose slice connection is a principal
connection on the trivial bundle $`X \times G` of every smooth family of slices $`\sigma : X \to M`.
When moreover the slice map $`(h, y) \mapsto h \cdot \sigma y` is a local diffeomorphism, this
connection is invariant under the arrows by
{name}`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`. -/
theorem exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace G] [T2Space M]
    [SigmaCompactSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ A : SmoothForm I' M E 1,
      (∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
          (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) ∧
      ∀ hσ : ContMDiff J I' ∞ σ,
        IsConnectionForm (SmoothForm.mpullback (ManifoldTotalSpace.diffeomorphProd ∞ X G J I)
          (ManifoldTotalSpace.diffeomorphProd ∞ X G J I).contMDiff
          (sliceConnectionForm I G σ hσ A)) := by
  obtain ⟨A, hAg, hAξ⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg h
  exact ⟨A, hAg, fun hσ ↦
    isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm hσ A hAξ hAg⟩

end TauCeti
