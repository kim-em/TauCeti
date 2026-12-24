/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
public import TauCeti.Geometry.Manifold.VectorBundle.LinearAction
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The connector of an invariant connection is equivariant

Let a group $`G` act on a manifold $`B`, and on a vector bundle $`E \to B` by fibrewise linear
isomorphisms $`\Phi g y : E (g^{-1} \cdot y) \simeq L E y` covering this action
({name}`TauCeti.LinearBundleAction`), so that $`g` moves a section $`\sigma` to
$`y \mapsto \Phi g y (\sigma (g^{-1} \cdot y))`, and $`g^{-1}` acts on the total space by

$`a_g : v \mapsto (\Phi g (\pi v))^{-1} v`, a vector over $`y` going to a vector over
$`g^{-1} \cdot y`.

Let $`\nabla` be a covariant derivative on $`E` invariant under $`g`:
$`\nabla (g \cdot \sigma) y = \Phi g y \circ \nabla \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`
for sections $`\sigma` differentiable at $`g^{-1} \cdot y`. This is the invariance of the Haar
averages of connections over a compact group
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage")}`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`).

The connector $`K` of $`\nabla` ({name}`IsCovariantDerivativeOn.connector`) is then equivariant
({forward}`TauCeti.LinearBundleAction.connector_mfderiv_inv_smul`): for a tangent vector $`\xi` of
the total space at $`w`,

$`K_{a_g w} (d(a_g)_w \xi) = (\Phi g (\pi w))^{-1} (K_w \xi)`.

Both sides are continuous linear maps of $`\xi`, and the connector is characterized by its values on
derivatives of sections and on vertical vectors ({name}`IsCovariantDerivativeOn.eq_connector_iff`).
On the derivative $`d\sigma\, u` of a section through $`w`, the map $`a_g` carries $`\sigma` to the
section $`g^{-1} \cdot \sigma` read at $`g^{-1} \cdot y`, so by the chain rule the left side is the
covariant derivative of $`g^{-1} \cdot \sigma`, which invariance identifies with
$`(\Phi g y)^{-1} (\nabla_u \sigma)`. On a vertical line $`r \mapsto w + r \cdot b`, the map $`a_g`
is linear on fibres, so it carries the line to the vertical line
$`r \mapsto a_g w + r \cdot (\Phi g y)^{-1} b`, on which the connector is $`(\Phi g y)^{-1} b`.

Thus the horizontal spaces of an invariant connection, the kernels of its connector, are carried to
each other by the action, and every construction from the connector alone, such as the minimal
coupling form of a symplectic vector bundle
({module -checked}`TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle.Invariant`), inherits the
invariance.

## Main results

* {forward}`TauCeti.LinearBundleAction.mfderiv_inv_smul_mfderiv_totalSpaceMk_add_smul`: the action
  carries the velocity of a vertical line to the velocity of the image line.
* {forward}`TauCeti.LinearBundleAction.connector_mfderiv_inv_smul`: the connector of a connection
  invariant under $`g` intertwines the action of $`g^{-1}` on the total space with the fibre maps
  $`(\Phi g y)^{-1}`.

## References

* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §11.11 (the connector of a linear connection) and §17 (naturality of connections).
* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB 1 B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle 1 F E IB]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G B]
  (Φ : LinearBundleAction 𝕜 F E G)
  {cov : (Π x : B, E x) → (Π x : B, TangentSpace IB x →L[𝕜] E x)} {U : Set B}

omit [CompleteSpace 𝕜] [IsManifold IB 1 B] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul 𝕜 (E x)] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F E IB] in
/-- *The action maps vertical vectors to vertical vectors.* If $`g^{-1}` acts on the total space by
$`a_g : v \mapsto (\Phi g (\pi v))^{-1} v`, differentiably at a vector {lean}`b` over {lean}`x`,
then $`a_g` carries the velocity of the vertical line $`r \mapsto b + r \cdot c` at $`r = 0` to the
velocity of the vertical line $`r \mapsto (\Phi g x)^{-1} b + r \cdot (\Phi g x)^{-1} c`, since
$`a_g` is linear on the fibres. -/
theorem mfderiv_inv_smul_mfderiv_totalSpaceMk_add_smul {g : G} {x : B} {b : E x}
    (hΦ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      (fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
      ⟨x, b⟩) (c : E x) :
    mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
        (fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
        ⟨x, b⟩
        (mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun r : 𝕜 ↦ TotalSpace.mk' F x (b + r • c)) 0 (1 : 𝕜)) =
      mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F))
        (fun r : 𝕜 ↦ TotalSpace.mk' F (g⁻¹ • x) ((Φ g x).symm b + r • (Φ g x).symm c)) 0
        (1 : 𝕜) := by
  have hline : (fun v : TotalSpace F E ↦
        TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd)) ∘
          (fun r : 𝕜 ↦ TotalSpace.mk' F x (b + r • c)) =
        fun r : 𝕜 ↦ TotalSpace.mk' F (g⁻¹ • x) ((Φ g x).symm b + r • (Φ g x).symm c) := by
    funext r
    simp only [Function.comp_apply, map_add, map_smul]
  have h0 : TotalSpace.mk' F x (b + (0 : 𝕜) • c) = ⟨x, b⟩ := by simp
  -- The velocity `1` lives in the tangent space `𝕜` of `𝕜` at `0`; the chain rule is applied as a
  -- term, since rewriting at it fails the type-correctness check at reducible transparency.
  exact (mfderiv_comp_apply_of_eq 0 hΦ
    (Manifold.hasMFDerivAt_totalSpaceMk_add_smul x b c).mdifferentiableAt h0 (1 : 𝕜)).symm.trans
    (congrArg (fun f ↦ mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) f 0 (1 : 𝕜)) hline)

/-- The connector of a connection invariant under {lean}`g`, on the image under $`a_g` of the
derivative of a section {lean}`σ` at {lean}`x`: it is $`(\Phi g x)^{-1} (\nabla_u \sigma)`. -/
private theorem connector_mfderiv_inv_smul_mfderiv_section
    (hΦ : ∀ g : G, MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
    (hcov : IsCovariantDerivativeOn F cov U) (g : G)
    (hinv : ∀ {σ : Π x : B, E x} {y : B}, MDiffAt (T% σ) (g⁻¹ • y) →
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) ∘L cov σ (g⁻¹ • y) ∘L
          mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y)
    {x : B} (hgx : g⁻¹ • x ∈ U) {σ : Π x : B, E x} (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace IB x) :
    Φ g x (hcov.connector (TotalSpace.mk' F (g⁻¹ • x) ((Φ g x).symm (σ x)))
        (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
          (fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
          ⟨x, σ x⟩ (mfderiv IB (IB.prod 𝓘(𝕜, F)) (T% σ) x u))) =
      cov σ x u := by
  -- `a_g` carries `σ` to the section `τ = g⁻¹ • σ`, read at the points `g⁻¹ • z`.
  set τ : Π z : B, E z := fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))
  have hτ : MDiffAt (T% τ) (g⁻¹ • x) := Φ.mdifferentiableAt_inv_smul_section hΦ g hσ
  have hcomp : (fun v : TotalSpace F E ↦
      TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd)) ∘ (T% σ) =
        (T% τ) ∘ fun z : B ↦ g⁻¹ • z := by
    funext z
    simp only [Function.comp_apply, τ, Φ.map_inv_eq_symm]
  rw [← mfderiv_comp_apply x (hΦ g _) hσ, hcomp,
    mfderiv_comp_apply x hτ (Φ.mdifferentiable_inv_smul (hΦ g) x)]
  -- `a_g w = (Φ g x)⁻¹ (σ x)` is the value of `τ` at `g⁻¹ • x`, where the connector sends the
  -- derivative of `τ` to its covariant derivative.
  have hconn : ∀ v : E (g⁻¹ • x), τ (g⁻¹ • x) = v → ∀ X : TangentSpace IB (g⁻¹ • x),
      hcov.connector ⟨g⁻¹ • x, v⟩ (mfderiv IB (IB.prod 𝓘(𝕜, F)) (T% τ) (g⁻¹ • x) X) =
        cov τ (g⁻¹ • x) X := by
    rintro v rfl X
    exact hcov.connector_mfderiv hgx hτ X
  rw [hconn _ (Φ.map_inv_eq_symm g σ x)]
  -- Moving `τ` forward by `g` gives `σ` back, and invariance of `∇` concludes.
  have hστ : (fun z ↦ Φ g z (τ (g⁻¹ • z))) = σ := funext fun z ↦ Φ.map_map_inv g σ z
  conv_rhs => rw [← hστ, hinv hτ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- *The connector of an invariant connection is equivariant.* Let every element {lean}`g` of
{lean}`G` act differentiably on the total space, through $`a_g : v \mapsto (\Phi g (\pi v))^{-1} v`,
and let $`\nabla` be invariant under one such {lean}`g`:
$`\nabla (g \cdot \sigma) y = \Phi g y \circ \nabla \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`
for every section $`\sigma` differentiable at $`g^{-1} \cdot y`. Then at a point {lean}`w` of the
total space over $`y`, with $`y` and $`g^{-1} \cdot y` in the set where $`\nabla` is a covariant
derivative, the connector $`K` of $`\nabla` satisfies
$`K_{a_g w} (d(a_g)_w \xi) = (\Phi g y)^{-1} (K_w \xi)`. -/
theorem connector_mfderiv_inv_smul
    (hΦ : ∀ g : G, MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
    (hcov : IsCovariantDerivativeOn F cov U) (g : G)
    (hinv : ∀ {σ : Π x : B, E x} {y : B}, MDiffAt (T% σ) (g⁻¹ • y) →
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) ∘L cov σ (g⁻¹ • y) ∘L
          mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y)
    {w : TotalSpace F E} (hw : w.proj ∈ U) (hgw : g⁻¹ • w.proj ∈ U)
    (ξ : TangentSpace (IB.prod 𝓘(𝕜, F)) w) :
    hcov.connector (TotalSpace.mk' F (g⁻¹ • w.proj) ((Φ g w.proj).symm w.snd))
        (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
          (fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
          w ξ) =
      (Φ g w.proj).symm (hcov.connector w ξ) := by
  obtain ⟨x, b⟩ := w
  -- The candidate `Φ g x ∘ K_(a_g w) ∘ d(a_g)_w` is the connector at `w`: it has the values of the
  -- connector on derivatives of sections and on vertical vectors.
  suffices hK : (Φ g x : E (g⁻¹ • x) →L[𝕜] E x) ∘L
      hcov.connector (TotalSpace.mk' F (g⁻¹ • x) ((Φ g x).symm b)) ∘L
        mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
          (fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
          ⟨x, b⟩ = hcov.connector ⟨x, b⟩ by
    rw [← hK]
    exact ((Φ g x).symm_apply_apply _).symm
  refine (hcov.eq_connector_iff hw).2 ⟨fun σ hσ hσb u ↦ ?_, fun c ↦ ?_⟩
  · dsimp only at hσb hσ u
    subst hσb
    exact Φ.connector_mfderiv_inv_smul_mfderiv_section hΦ hcov g hinv hgw hσ u
  · -- The velocity `1` lives in the tangent space `𝕜` of `𝕜` at `0`, so the composite is unfolded
    -- by unification rather than by rewriting.
    exact (congrArg
      (fun X ↦ Φ g x (hcov.connector (TotalSpace.mk' F (g⁻¹ • x) ((Φ g x).symm b)) X))
      (Φ.mfderiv_inv_smul_mfderiv_totalSpaceMk_add_smul (hΦ g ⟨x, b⟩) c)).trans
      ((congrArg (Φ g x) (hcov.connector_mfderiv_add_smul (g⁻¹ • x) ((Φ g x).symm b)
        ((Φ g x).symm c))).trans ((Φ g x).apply_symm_apply c))

end LinearBundleAction

end TauCeti
