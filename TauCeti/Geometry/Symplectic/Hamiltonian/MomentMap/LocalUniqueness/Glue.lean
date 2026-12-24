/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Twist
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Automorphism
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing local isomorphisms of symplectic toric manifolds over the polytope

Let a torus $`G` act on two symplectic manifolds $`(M_1, \sigma_1)` and $`(M_2, \sigma_2)` with
moment maps $`\mu_1` and $`\mu_2`, where $`M_1` is a symplectic toric manifold: compact, connected,
with an effective action and $`\dim M_1 = 2 \dim G`. Call a map $`\Phi : M_1 \to M_2` a _local
isomorphism over_ an open set $`U \subseteq \mathfrak{g}^*` when at every point of $`\mu_1^{-1}(U)`
it is smooth, pulls $`\sigma_2` back to $`\sigma_1`, commutes with the action and satisfies
$`\mu_2 \circ \Phi = \mu_1`. Delzant's classification proves uniqueness by building local
isomorphisms over the pieces of a cover of the moment polytope
$`\Delta = \operatorname{conv} \mu_1(M_1)` and gluing them. This file proves the gluing step for two
pieces whose overlap meets the interior of $`\Delta` in a star-convex set. The overlap may meet the
boundary of $`\Delta`, as the overlaps of the pieces around the faces of $`\Delta` do.

*Comparison over the overlap.* Let $`\Phi` be a local isomorphism over $`U`, and let $`\Psi` be a
partial diffeomorphism which is one on its source. If $`W \subseteq U` is open,
$`W \cap \operatorname{interior}(\Delta)` is star-convex, and the target of $`\Psi` contains
$`\mu_2^{-1}(W)`, then $`\Psi^{-1} \circ \Phi` is an automorphism of $`M_1` over $`W`. Such an
automorphism is a moment twist $`x \mapsto \exp(k(\mu_1(x))) \cdot x` ({name}`TauCeti.momentTwist`)
by the gradient $`k` of a smooth function $`F` on $`W`, by the classification of automorphisms
({name (full := TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range)}`exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range`,
in the namespace {name}`TauCeti.SmoothTwoForm.HamiltonianTorusData`). So
$`\Phi = \Psi \circ \varphi_k` over $`W`
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eqOn_comp_momentTwist`).

*Cutting off the twist.* Multiplying $`F` by a smooth function which is $`1` near a closed subset
$`K \subseteq W` and vanishes outside a closed subset of $`W` gives a function on all of
$`\mathfrak{g}^*` whose gradient $`k'` is smooth, equal to $`k` near $`K` and zero outside a closed
subset of $`W` ({name}`TauCeti.exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed`, in
{module}`TauCeti.Analysis.Calculus.DifferentialForm.Gradient`). Its moment twist $`\varphi_k'` is
defined on all of $`M_1`, preserves $`\sigma_1` and $`\mu_1`, commutes with the action, agrees with
$`\varphi_k` over $`K` and is the identity off $`\mu_1^{-1}(W)`.

*The gluing.* Let $`\Psi` also be a local isomorphism over $`V`, with $`W = U \cap V`, and let
$`A \subseteq U` and $`B \subseteq V` be closed. Shrink $`U` and $`V` to open neighbourhoods $`A'`
of $`A` and $`B'` of $`B` with closures in $`U` and $`V`, and take $`K = cl A' \cap cl B'`. The map
$`\Theta` equal to $`\Phi` over $`A'` and to $`\Psi \circ \varphi_k'` elsewhere is, near every point
over $`A' \cup B'`, equal to $`\Phi` or to $`\Psi \circ \varphi_k'`, since the two agree over
$`A' \cap B' \subseteq K`. Hence $`\Theta` is a local isomorphism over the neighbourhood
$`A' \cup B'` of $`A \cup B` which equals $`\Phi` near $`A` and $`\Psi` near $`B \setminus U`
({forward (full := TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_gluing_of_starConvex_inter_interior_convexHull_range)}`exists_gluing_of_starConvex_inter_interior_convexHull_range`,
in the namespace {name}`TauCeti.SmoothTwoForm.HamiltonianTorusData`).

The star-convexity of $`W \cap \operatorname{interior}(\Delta)` is what makes the comparison a
single twist over all of $`W`: near each point of $`W` the automorphism is a twist, and the local
twists are matched to one twist over the connected free part
$`W \cap \operatorname{interior}(\Delta)`. For instance, two pieces which are convex neighbourhoods
of points of $`\Delta` have a convex overlap, whose intersection with
$`\operatorname{interior}(\Delta)` is convex.

## Main results

* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eqOn_comp_momentTwist`: a
  local isomorphism $`\Phi` over $`W` and a partial diffeomorphism $`\Psi` which is one on its
  source, with target containing $`\mu_2^{-1}(W)`, differ by a moment twist by a gradient over an
  open set $`W` meeting the interior of the polytope in a star-convex set.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_eqOn_eqOn_of_eqOn_inter`: two maps
  which are local isomorphisms over open sets $`P` and $`Q` of $`\mathfrak{g}^*` and agree over
  $`P \cap Q` glue to a local isomorphism over $`P \cup Q`.
* {forward (full := TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_gluing_of_starConvex_inter_interior_convexHull_range)}`exists_gluing_of_starConvex_inter_interior_convexHull_range`,
  in the namespace {name}`TauCeti.SmoothTwoForm.HamiltonianTorusData`: a local isomorphism $`\Phi`
  over $`U` and a partial diffeomorphism $`\Psi` which is one on its source, with source containing
  $`\mu_1^{-1}(V)` and target containing $`\mu_2^{-1}(U \cap V)`, where $`U \cap V` meets the
  interior of the polytope in a star-convex set, glue to a local isomorphism over a neighbourhood of
  any closed sets $`A \subseteq U` and $`B \subseteq V`.

## References

* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 28–29.
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Gluing local isomorphisms of symplectic toric manifolds -/

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
  [MulAction G M₂]
  {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *Two local isomorphisms differ by a moment twist.* Let a torus {lean}`G` act smoothly and
effectively on a compact connected symplectic manifold $`(M_1, \sigma_1)` without boundary,
preserving {lean}`σ₁`, with moment map {lean}`μ₁` and $`\dim M_1 = 2 \dim G`, and let {lean}`W` be
an open set of $`\mathfrak{g}^*` meeting the interior of its moment polytope in a star-convex set;
{lean}`W` may meet the boundary of the polytope. Let $`\Phi : M_1 \to M_2` be smooth,
{lean}`G`-equivariant, pull {lean}`σ₂` back to {lean}`σ₁` and satisfy $`\mu_2 \circ \Phi = \mu_1`
over {lean}`W`, and let {lean}`Ψ` be a partial diffeomorphism with these properties on its source,
whose target contains $`\mu_2^{-1}(W)`. Then there are smooth $`k : \mathfrak{g}^* \to \mathfrak{g}`
and $`F` on {lean}`W` with $`dF_c = (b \mapsto b(k(c)))` such that
$`\Phi(x) = \Psi(\exp(k(\mu_1(x))) \cdot x)` over {lean}`W`. -/
theorem exists_hasFDerivAt_eqOn_comp_momentTwist (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    {W : Set (StrongDual ℝ E)} (hW : IsOpen W) {c₀ : StrongDual ℝ E}
    (hWc : StarConvex ℝ c₀ (W ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E))))) {Φ : M₁ → M₂}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ x)
    (hΦσ : σ₁.IsSymplecticMapOn σ₂ Φ
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W))
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W → μ₂ (Φ x) = μ₁ x)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨt : (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hΨσ : σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k W ∧
      ContDiffOn ℝ ∞ F W ∧
      (∀ c ∈ W, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (Ψ ∘ momentTwist I G μ₁ k)
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W) := by
  -- Over `W`, `Φ` lands in the target of `Ψ`, so `K = Ψ⁻¹ ∘ Φ` is an automorphism of `M₁`.
  have hri {y : M₂} (hy : y ∈ Ψ.target) : Ψ (Ψ.symm y) = y := Ψ.right_inv hy
  have hli {x : M₁} (hx : x ∈ Ψ.source) : Ψ.symm (Ψ x) = x := Ψ.left_inv hx
  have ht {x : M₁} (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W) :
      Φ x ∈ Ψ.target :=
    hΨt (by simpa only [mem_preimage, hμΦ x hx] using hx)
  have hs {x : M₁} (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W) :
      Ψ.symm (Φ x) ∈ Ψ.source :=
    Ψ.map_target (ht hx)
  have hd {x : M₁} (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W) :
      MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) Ψ.symm (Φ x) :=
    Ψ.symm.mdifferentiableAt (by simp) (ht hx)
  -- `K` is symplectic, as a composite of `Φ` with the inverse of the symplectic `Ψ`.
  have hKσ : σ₁.IsSymplecticMapOn σ₁ (Ψ.symm ∘ Φ)
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W) :=
    (Ψ.isSymplecticMapOn_symm hΨσ (by simp)).comp hΦσ (fun _ hx ↦ ht hx) (fun _ hx ↦ hd hx)
      fun x hx ↦ (hΦ x hx).mdifferentiableAt (by simp)
  -- `K` is equivariant: `Ψ⁻¹` is equivariant on the target, since `Ψ` is on the source.
  have hKg (x : M₁) (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W)
      (g : G) : (Ψ.symm ∘ Φ) (g • x) = g • (Ψ.symm ∘ Φ) x := by
    simp only [comp_apply]
    obtain ⟨hgs, hgΨ⟩ := hΨg g _ (hs hx)
    rw [hri (ht hx)] at hgΨ
    rw [hΦg x hx, ← hgΨ, hli hgs]
  obtain ⟨k, F, hk, hFs, hF, hEq⟩ :=
    h₁.exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range hσ₁ hdim₁
      hW hWc
      (Φ := Ψ.symm ∘ Φ)
      (fun x hx ↦ (Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds (ht hx))).comp x
        (hΦ x hx)) (fun _ hx ↦ hKσ.apply hx) hKg
      (fun x hx ↦ by rw [comp_apply, ← hμΨ _ (hs hx), hri (ht hx), hμΦ x hx])
  refine ⟨k, F, hk, hFs, hF, fun x hx ↦ ?_⟩
  rw [comp_apply, ← hEq hx, comp_apply, hri (ht hx)]

omit [CompactSpace G] [PreconnectedSpace G] [T2Space M₁] [CompactSpace M₁]
  [PreconnectedSpace M₁] [FaithfulSMul G M₁] [MulAction G M₂] in
/-- A partial diffeomorphism {lean}`Ψ` pulling {lean}`σ₂` back to {lean}`σ₁`, composed with the
moment twist of a smooth gradient {lean}`k` on all of $`\mathfrak{g}^*`, is smooth and pulls
{lean}`σ₂` back to {lean}`σ₁` at every $`x` whose twist lies in the source of {lean}`Ψ`. -/
private theorem contMDiffAt_comp_momentTwist_and_isSymplecticMapOn
    (h₁ : σ₁.HamiltonianTorusData μ₁) (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨσ : σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source)
    {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hF : ∀ c, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    (∀ x ∈ momentTwist I G μ₁ k ⁻¹' Ψ.source,
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ (Ψ ∘ momentTwist I G μ₁ k) x) ∧
      σ₁.IsSymplecticMapOn σ₂ (Ψ ∘ momentTwist I G μ₁ k) (momentTwist I G μ₁ k ⁻¹' Ψ.source) := by
  have hT (x : M₁) : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (momentTwist I G μ₁ k) x :=
    contMDiffAt_momentTwist (n := ⊤)
      h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.contMDiffAt hk.contDiffAt
  refine ⟨fun x hx ↦ (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx)).comp x (hT x),
    hΨσ.comp (SmoothTwoForm.isSymplecticMapOn_iff.2 fun x _ ↦
      h₁.eval₂_mfderiv_momentTwist_of_hasFDerivAt (Eventually.of_forall hF)
        (hk.differentiable (by simp) _)) (fun _ hx ↦ hx)
      (fun _ hx ↦ Ψ.mdifferentiableAt (by simp) hx)
      fun x _ ↦ (hT x).mdifferentiableAt (by simp)⟩

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [PreconnectedSpace G]
  [T2Space M₁] [CompactSpace M₁] [PreconnectedSpace M₁] [FaithfulSMul G M₁] in
/-- Two maps {lean}`Φ₁` and {lean}`Φ₂` which are smooth, pull {lean}`σ₂` back to {lean}`σ₁`, commute
with the action and intertwine the moment maps over open sets {lean}`P` and {lean}`Q` of
$`\mathfrak{g}^*`, and agree over $`P \cap Q`, glue to a map with these properties over $`P \cup Q`,
equal to {lean}`Φ₁` over {lean}`P` and to {lean}`Φ₂` over {lean}`Q \ P`. -/
theorem exists_eqOn_eqOn_of_eqOn_inter (h₁ : σ₁.HamiltonianTorusData μ₁)
    {P Q : Set (StrongDual ℝ E)} (hP : IsOpen P) {Φ₁ Φ₂ : M₁ → M₂}
    (hΦ₁ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ P →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ₁ x ∧ (∀ g : G, Φ₁ (g • x) = g • Φ₁ x) ∧ μ₂ (Φ₁ x) = μ₁ x)
    (hΦ₁σ : σ₁.IsSymplecticMapOn σ₂ Φ₁
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' P))
    (hQ : IsOpen Q)
    (hΦ₂ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ Q →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ₂ x ∧ (∀ g : G, Φ₂ (g • x) = g • Φ₂ x) ∧ μ₂ (Φ₂ x) = μ₁ x)
    (hΦ₂σ : σ₁.IsSymplecticMapOn σ₂ Φ₂
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' Q))
    (hagree : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ P →
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ Q → Φ₁ x = Φ₂ x) :
    ∃ Θ : M₁ → M₂, (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ P ∪ Q →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x ∧ (∀ g : G, Θ (g • x) = g • Θ x) ∧ μ₂ (Θ x) = μ₁ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Θ
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' (P ∪ Q)) ∧
      EqOn Θ Φ₁ ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' P) ∧
      EqOn Θ Φ₂
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' (Q \ P)) := by
  classical
  set p : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x) with hp
  have hpc : Continuous p := h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  have hpg (g : G) (x : M₁) : p (g • x) = p x := by simp only [hp, h₁.apply_smul_eq]
  set Θ : M₁ → M₂ := fun x ↦ if p x ∈ P then Φ₁ x else Φ₂ x with hΘ
  -- Near a point over `P`, `Θ = Φ₁`; near a point over `Q \ P`, `Θ = Φ₂`, as `Φ₁ = Φ₂` over
  -- `P ∩ Q`.
  have hloc (x : M₁) (hx : p x ∈ P ∪ Q) :
      (Θ =ᶠ[𝓝 x] Φ₁ ∧ p x ∈ P) ∨ (Θ =ᶠ[𝓝 x] Φ₂ ∧ p x ∈ Q) := by
    by_cases hxP : p x ∈ P
    · exact .inl ⟨eventually_of_mem (hpc.continuousAt.preimage_mem_nhds (hP.mem_nhds hxP))
        fun y (hy : p y ∈ P) ↦ by simp only [hΘ, hy, ↓reduceIte], hxP⟩
    refine .inr ⟨eventually_of_mem (hpc.continuousAt.preimage_mem_nhds
      (hQ.mem_nhds (hx.resolve_left hxP))) fun y (hy : p y ∈ Q) ↦ ?_, hx.resolve_left hxP⟩
    by_cases hyP : p y ∈ P
    · simp only [hΘ, hyP, ↓reduceIte, hagree y hyP hy]
    · simp only [hΘ, hyP, ↓reduceIte]
  refine ⟨Θ, fun x hx ↦ ⟨?_, fun g ↦ ?_, ?_⟩,
    SmoothTwoForm.isSymplecticMapOn_iff.2 fun x (hx : p x ∈ P ∪ Q) v w ↦ ?_,
    fun x (hx : p x ∈ P) ↦ by simp only [hΘ, hx, ↓reduceIte],
    fun x (hx : p x ∈ Q \ P) ↦ by simp only [hΘ, hx.2, ↓reduceIte]⟩
  · rcases hloc x hx with ⟨hE, hxP⟩ | ⟨hE, hxQ⟩
    exacts [(hΦ₁ x hxP).1.congr_of_eventuallyEq hE, (hΦ₂ x hxQ).1.congr_of_eventuallyEq hE]
  -- Equivariance and the moment map are pointwise, and `g • x` lies over the same point as `x`.
  · by_cases hxP : p x ∈ P
    · simp only [hΘ, hpg, hxP, ↓reduceIte, (hΦ₁ x hxP).2.1]
    · simp only [hΘ, hpg, hxP, ↓reduceIte, (hΦ₂ x (hx.resolve_left hxP)).2.1]
  · by_cases hxP : p x ∈ P
    · simp only [hΘ, hxP, ↓reduceIte, (hΦ₁ x hxP).2.2]
    · simp only [hΘ, hxP, ↓reduceIte, (hΦ₂ x (hx.resolve_left hxP)).2.2]
  · rcases hloc x hx with ⟨hE, hxP⟩ | ⟨hE, hxQ⟩ <;> rw [hE.mfderiv_eq, hE.eq_of_nhds]
    exacts [hΦ₁σ.apply hxP v w, hΦ₂σ.apply hxQ v w]

/-- *Gluing two local isomorphisms of a symplectic toric manifold.* Let a torus {lean}`G` act
smoothly and effectively on a compact connected symplectic manifold $`(M_1, \sigma_1)` without
boundary, preserving {lean}`σ₁`, with moment map {lean}`μ₁` and $`\dim M_1 = 2 \dim G`. Let
{lean}`U` and {lean}`V` be open subsets of $`\mathfrak{g}^*` whose intersection meets the interior
of the moment polytope in a star-convex set; the intersection may meet the boundary of the polytope.
Let $`\Phi : M_1 \to M_2` be smooth, {lean}`G`-equivariant, pull {lean}`σ₂` back to {lean}`σ₁` and
satisfy $`\mu_2 \circ \Phi = \mu_1` over {lean}`U`, and let {lean}`Ψ` be a partial diffeomorphism
with these properties on its source, which contains $`\mu_1^{-1}(V)`, and whose target contains
$`\mu_2^{-1}(U \cap V)`.

Then for closed sets $`A \subseteq U` and $`B \subseteq V` there is a map $`\Theta : M_1 \to M_2`
with these properties over an open neighbourhood $`O` of $`A \cup B` which equals {lean}`Φ` over an
open neighbourhood $`O_A` of {lean}`A` and {lean}`Ψ` over an open neighbourhood $`O_B` of
{lean}`B \ U`. -/
theorem exists_gluing_of_starConvex_inter_interior_convexHull_range
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) {U V : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hV : IsOpen V) {c₀ : StrongDual ℝ E}
    (hUVc : StarConvex ℝ c₀ (U ∩ V ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E))))) {Φ : M₁ → M₂}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ x)
    (hΦσ : σ₁.IsSymplecticMapOn σ₂ Φ
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' U))
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U → μ₂ (Φ x) = μ₁ x)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨs : (fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' V ⊆ Ψ.source)
    (hΨt : (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' (U ∩ V) ⊆
      Ψ.target)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hΨσ : σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) {A B : Set (StrongDual ℝ E)} (hA : IsClosed A)
    (hB : IsClosed B) (hAU : A ⊆ U) (hBV : B ⊆ V) :
    ∃ (Θ : M₁ → M₂) (O O_A O_B : Set (StrongDual ℝ E)), IsOpen O ∧ A ∪ B ⊆ O ∧ IsOpen O_A ∧
      A ⊆ O_A ∧ IsOpen O_B ∧ B \ U ⊆ O_B ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O →
        ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Θ
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' O) ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O →
        ∀ g : G, Θ (g • x) = g • Θ x) ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O → μ₂ (Θ x) = μ₁ x) ∧
      EqOn Θ Φ ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' O_A) ∧
      EqOn Θ Ψ ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' O_B) := by
  set p : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  -- Over `U ∩ V`, `Φ = Ψ ∘ φ_k` for the gradient `k` of a smooth `F`.
  obtain ⟨k, F, hk, -, hF, hEq⟩ := h₁.exists_hasFDerivAt_eqOn_comp_momentTwist hσ₁ hdim₁
    (hU.inter hV) hUVc (fun x hx ↦ hΦ x hx.1) (hΦσ.mono fun _ hx ↦ hx.1)
    (fun x hx ↦ hΦg x hx.1) (fun x hx ↦ hμΦ x hx.1) Ψ hΨt hΨg hΨσ hμΨ
  -- Shrink `U` and `V` to neighbourhoods `A'` of `A` and `B'` of `B`, and cut `k` off to a
  -- gradient `k'` on `𝔤*` equal to `k` over `cl A' ∩ cl B'` and to `0` off a closed `D ⊆ U ∩ V`.
  obtain ⟨A', hA', hAA', hA'U⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨B', hB', hBB', hB'V⟩ := normal_exists_closure_subset hB hV hBV
  obtain ⟨k', F', N, D, -, hKN, hD, hDW, hk', hF', hkN, hk'D⟩ :=
    exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed (hU.inter hV)
      (isClosed_closure.inter isClosed_closure) (inter_subset_inter hA'U hB'V) hk hF
  set T := momentTwist I G μ₁ k'
  have hTapp (x : M₁) :
      T x = mulInvariantExp (I := I) (G := G) (k' (p x) : GroupLieAlgebra I G) • x :=
    momentTwist_apply μ₁ k' x
  have hpT (x : M₁) : p (T x) = p x :=
    congrArg LinearMap.toContinuousLinearMap (apply_momentTwist_eq h₁.apply_smul_eq k' x)
  have hTs {x : M₁} (hx : p x ∈ V) : T x ∈ Ψ.source := hΨs (mem_preimage.2 ((hpT x).symm ▸ hx))
  have hTg (g : G) (x : M₁) : T (g • x) = g • T x := momentTwist_smul h₁.apply_smul_eq k' g x
  obtain ⟨hΨT, hΨTσ⟩ := contMDiffAt_comp_momentTwist_and_isSymplecticMapOn h₁ Ψ hΨσ hk' hF'
  -- `Φ` over `A'` and `Ψ ∘ T` over `B'` agree over `A' ∩ B'`, so they glue.
  obtain ⟨Θ, hΘ, hΘσ, hΘA, hΘB⟩ := exists_eqOn_eqOn_of_eqOn_inter h₁ hA' (Φ₁ := Φ) (Φ₂ := Ψ ∘ T)
    (fun x hx ↦ ⟨hΦ x (hA'U (subset_closure hx)), hΦg x (hA'U (subset_closure hx)),
      hμΦ x (hA'U (subset_closure hx))⟩) (hΦσ.mono fun _ hx ↦ hA'U (subset_closure hx)) hB'
    (fun x hx ↦ ⟨hΨT x (hTs (hB'V (subset_closure hx))),
      fun g ↦ by rw [comp_apply, comp_apply, hTg, (hΨg g _ (hTs (hB'V (subset_closure hx)))).2],
      by rw [comp_apply, hμΨ _ (hTs (hB'V (subset_closure hx))),
        apply_momentTwist_eq h₁.apply_smul_eq]⟩)
    (hΨTσ.mono fun _ hx ↦ hTs (hB'V (subset_closure hx)))
    (fun x hxA hxB ↦ by
      rw [hEq ⟨hA'U (subset_closure hxA), hB'V (subset_closure hxB)⟩, comp_apply, comp_apply,
        momentTwist_apply, hTapp, hkN (hKN ⟨subset_closure hxA, subset_closure hxB⟩)])
  refine ⟨Θ, A' ∪ B', A', B' ∩ (closure A')ᶜ ∩ Dᶜ, hA'.union hB', union_subset_union hAA' hBB',
    hA', hAA', (hB'.inter isClosed_closure.isOpen_compl).inter hD.isOpen_compl,
    fun c hc ↦ ⟨⟨hBB' hc.1, fun h ↦ hc.2 (hA'U h)⟩, fun h ↦ hc.2 (hDW h).1⟩,
    fun x hx ↦ (hΘ x hx).1, hΘσ, fun x hx ↦ (hΘ x hx).2.1, fun x hx ↦ (hΘ x hx).2.2, hΘA,
    fun x hx ↦ ?_⟩
  -- Off `cl A'` and off `D`, `Θ = Ψ ∘ T` and `T` is the identity.
  rw [hΘB ⟨hx.1.1, fun h ↦ hx.1.2 (subset_closure h)⟩, comp_apply]
  exact congrArg Ψ (momentTwist_apply_of_eq_zero (hk'D _ hx.2))

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
