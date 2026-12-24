/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Model
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Curves over the covers of a torus in its normal line are graphs of twisted solutions

Let $`C = \mathbb{C} / L` be an embedded square-zero pseudoholomorphic torus, with normal line the
flat line {forward_lean}`N = TauCeti.FlatLine ψ` of a unitary character $`\psi : L \to S^1`, normal
Cauchy–Riemann operator $`D v = \bar\partial v + \nu v + \mu \operatorname{conj}(v)` on the cover
$`\mathbb{C}`, and the almost complex structure $`J_N` of the normal model on $`N`
({name}`TauCeti.FlatLine.smoothNormalModelStructure`). In Taubes's analysis of a torus that a limit
of Seiberg–Witten solutions covers with multiplicity, a component of the limiting $`J_N`-cycle that
is not vertical is an embedded torus covering $`C` without branching (the theorem
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Basic")}`TauCeti.RiemannSurface.FiniteHolomorphicMap.isCoveringMap_and_genus_eq_one_and_singularity_eq_zero`).
Read on the universal cover $`\mathbb{C}` of that torus, it is a $`C^1` map $`u : \mathbb{C} \to N`
lying over the projection $`\mathbb{C} \to C`, $`\operatorname{proj}(u(z)) = [z]`, and periodic
along the lattice $`\Lambda' \subseteq L` of the cover. This file shows that such a curve is the
graph of a solution of $`D v = 0` on the cover, so that the nondegeneracy of the normal operator on
the finite covers of $`C` excludes it.

* *The fibre coordinate is a solution.* The fibre coordinate $`v(z)` of $`u(z)` over the lift $`z`
  of its base point ({name}`TauCeti.FlatLine.fiberCoord`) is as regular as $`u`
  ({name}`TauCeti.FlatLine.contDiff_fiberCoord_self`), and $`u(z) = [(z, v(z))]`. Since the orbit
  projection $`\mathbb{C} \times \mathbb{C} \to N` is a pseudoholomorphic local diffeomorphism, the
  graph $`[(z, v(z))]` is $`J_N`-holomorphic at $`z` exactly when the graph $`(z, v(z))` is
  $`J_N`-holomorphic in $`\mathbb{C} \times \mathbb{C}`
  ({name}`TauCeti.FlatLine.isPseudoholomorphicAt_mk_comp_iff`), that is when
  $`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` at $`z`
  ({forward}`TauCeti.FlatLine.isPseudoholomorphicAt_mk_graph_iff`). So $`u` is $`J_N`-holomorphic
  exactly when $`v` lies in the space {forward_lean}`TauCeti.contDiffCauchyRiemannKernel ν μ` of
  $`C^1` solutions ({forward}`TauCeti.FlatLine.forall_isPseudoholomorphicAt_iff_fiberCoord_mem`).
* *Periodicity becomes twisted periodicity.* Moving the lift by a lattice vector $`\gamma`
  multiplies the fibre coordinate by the holonomy $`\psi \gamma`, so $`u` is periodic along
  $`\Lambda'` exactly when $`v (z + \gamma) = \psi \gamma v z` for $`\gamma \in \Lambda'`
  ({name}`TauCeti.FlatLine.fiberCoord_add`, {name}`TauCeti.FlatLine.mk_add_mul`): $`v` is a section
  of the normal line pulled back to the cover $`\mathbb{C} / \Lambda'`, in the kernel of the normal
  operator of that cover.
* *The torus branch.* If the normal operator of the cover $`\mathbb{C} / \Lambda'` is nondegenerate,
  that is if every $`C^1` solution $`v` with $`v (z + \gamma) = \psi \gamma v z` for
  $`\gamma \in \Lambda'` vanishes, then every such curve lies on the zero section:
  $`u(z) = [(z, 0)]` ({forward}`TauCeti.FlatLine.apply_eq_mk_zero_of_isPseudoholomorphicAt`).
  Conversely, the graph of a twisted solution is $`J_N`-holomorphic
  ({forward}`TauCeti.FlatLine.isPseudoholomorphicAt_mk_graph_of_mem`), lies over the projection
  ({name}`TauCeti.FlatLine.proj_mk`), and is periodic along $`\Lambda'`
  ({name}`TauCeti.FlatLine.mk_add_mul`).

This nondegeneracy of the normal operators of the finite covers of $`C` is Taubes's nondegeneracy
condition on tori in the Gromov count (Taubes, *Counting pseudo-holomorphic submanifolds in
dimension 4*, below); for the untwisted realizations $`W^{1,p} \to L^p` on a torus, the kernel is
the space of $`C^1` periodic solutions
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator")}`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`).
A curve from a Riemann surface covering $`C` is reduced to this case, through its lift to the plane,
in {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Curve`
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Curve")}`TauCeti.FlatLine.exists_eq_mk_zero_of_isCoveringMap`).

## Main results

* {forward}`TauCeti.FlatLine.isPseudoholomorphicAt_mk_graph_iff`: the graph of $`v` in the flat line
  is $`J_N`-holomorphic at $`z` exactly when
  $`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` at $`z`.
* {forward}`TauCeti.FlatLine.forall_isPseudoholomorphicAt_iff_fiberCoord_mem`: a $`C^1` map lying
  over the projection is $`J_N`-holomorphic exactly when its fibre coordinate solves $`D v = 0`.
* {forward}`TauCeti.FlatLine.apply_eq_mk_zero_of_isPseudoholomorphicAt`: if the normal operator of
  the cover $`\mathbb{C} / \Lambda'` is nondegenerate, a $`J_N`-curve over that cover lies on the
  zero section.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893 (the nondegeneracy of the normal operators of the covers of a torus).
-/

public section

noncomputable section

open Complex ComplexConjugate Function
open scoped Manifold ContDiff

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle} {ν μ : ℂ → ℂ} [DiscreteTopology L]

/-! ### Graphs in the flat line -/

variable (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
  (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z)

/-- *Graphs in the flat line are $`J_N`-holomorphic exactly at the solutions.* For a map
$`v : \mathbb{C} \to \mathbb{C}` differentiable at {lean}`z`, the graph $`w \mapsto [(w, v w)]` in
the flat line is pseudoholomorphic at {lean}`z`, from the standard structure of $`\mathbb{C}` to the
normal model structure, exactly when $`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` at
{lean}`z`. -/
theorem isPseudoholomorphicAt_mk_graph_iff {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
        (smoothNormalModelStructure hν hμ hνL hμL)
        (fun w ↦ (Quotient.mk _ (w, v w) : FlatLine ψ)) z ↔
      conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 := by
  -- The graph in `ℂ × ℂ` is `J_N`-holomorphic exactly at the solutions.
  have hgraph : IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (TauCeti.smoothNormalModelStructure hν hμ) (fun w ↦ (w, v w)) z ↔
      conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 := by
    rw [isPseudoholomorphicAt_iff_isJHolomorphicAt,
      funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _),
      funext (almostComplexStructureAt_smoothNormalModelStructure hν hμ),
      isJHolomorphicAt_graph_normalModelStructure_iff, and_iff_right hv]
  rw [← hgraph]
  -- The orbit projection is a pseudoholomorphic local diffeomorphism.
  exact isPseudoholomorphicAt_mk_comp_iff hν hμ hνL hμL
    (differentiableAt_id.prodMk hv).mdifferentiableAt

/-- *The graph of a solution is a $`J_N`-curve.* For a $`C^1` solution {lean}`v` of
$`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0`, the graph $`z \mapsto [(z, v z)]` in the
flat line is pseudoholomorphic everywhere; it lies over the projection
$`\mathbb{C} \to \mathbb{C} / L`, and is periodic along every lattice vector $`\gamma` with
$`v (z + \gamma) = \psi \gamma v z` ({name}`TauCeti.FlatLine.mk_add_mul`). -/
theorem isPseudoholomorphicAt_mk_graph_of_mem {v : ℂ → ℂ}
    (hv : v ∈ contDiffCauchyRiemannKernel ν μ) (z : ℂ) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (smoothNormalModelStructure hν hμ hνL hμL)
      (fun w ↦ (Quotient.mk _ (w, v w) : FlatLine ψ)) z := by
  rw [mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel] at hv
  exact (isPseudoholomorphicAt_mk_graph_iff hν hμ hνL hμL (hv.1.1 z)).2 (hv.1.2 z)

/-! ### Curves over the projection -/

/-- *A map over the projection is a $`J_N`-curve exactly when its fibre coordinate is a solution.*
Let $`u : \mathbb{C} \to N` be $`C^1` and lie over the projection $`\mathbb{C} \to \mathbb{C} / L`.
Then {lean}`u` is pseudoholomorphic everywhere, from the standard structure of $`\mathbb{C}` to the
normal model structure of the flat line, exactly when its fibre coordinate
$`v(z) = \operatorname{fiberCoord}(z, u(z))` is a $`C^1` solution of
$`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0`; and $`u(z) = [(z, v(z))]`
({name}`TauCeti.FlatLine.mk_fiberCoord`). -/
theorem forall_isPseudoholomorphicAt_iff_fiberCoord_mem {u : ℂ → FlatLine ψ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 u)
    (hb : ∀ z, proj (u z) = Quotient.mk (AddAction.orbitRel L ℂ) z) :
    (∀ z, IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (smoothNormalModelStructure hν hμ hνL hμL) u z) ↔
      (fun z ↦ fiberCoord z (u z)) ∈ contDiffCauchyRiemannKernel ν μ := by
  have hv := contDiff_fiberCoord_self hu hb
  have hd : Differentiable ℝ fun z ↦ fiberCoord z (u z) := hv.differentiable one_ne_zero
  -- `u` is the graph of its fibre coordinate.
  have hu' : u = fun z ↦ (Quotient.mk _ (z, fiberCoord z (u z)) : FlatLine ψ) :=
    funext fun z ↦ (mk_fiberCoord (hb z)).symm
  rw [mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel, and_iff_right hd,
    and_iff_left hv]
  conv_lhs => rw [hu']
  exact forall_congr' fun z ↦ isPseudoholomorphicAt_mk_graph_iff hν hμ hνL hμL (hd z)

/-- *$`J_N`-curves over a nondegenerate cover lie on the zero section.* Let $`\Lambda' \subseteq L`
be a sublattice, so that $`\mathbb{C} / \Lambda'` covers the torus $`\mathbb{C} / L`, and let
$`u : \mathbb{C} \to N` be a $`C^1` $`J_N`-holomorphic map lying over the projection
$`\mathbb{C} \to \mathbb{C} / L` and periodic along {lean}`Λ'`: the lift to the plane of a curve
$`\mathbb{C} / \Lambda' \to N` lying over the covering map. Suppose that the normal operator of the
cover is nondegenerate: every $`C^1` solution $`v` of
$`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` with $`v (z + \gamma) = \psi \gamma v z`
for $`\gamma \in \Lambda'`, a section of the normal line pulled back to $`\mathbb{C} / \Lambda'`,
vanishes. Then {lean}`u` lies on the zero section, $`u(z) = [(z, 0)]`: its fibre coordinate is such
a solution. -/
theorem apply_eq_mk_zero_of_isPseudoholomorphicAt {Λ' : Submodule ℤ ℂ} (hΛ : Λ' ≤ L)
    {u : ℂ → FlatLine ψ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 u)
    (hhol : ∀ z, IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (smoothNormalModelStructure hν hμ hνL hμL) u z)
    (hb : ∀ z, proj (u z) = Quotient.mk (AddAction.orbitRel L ℂ) z)
    (hper : ∀ γ ∈ Λ', ∀ z, u (z + γ) = u z)
    (hgap : ∀ v ∈ contDiffCauchyRiemannKernel ν μ,
      (∀ γ (hγ : γ ∈ Λ'), ∀ z, v (z + γ) = ψ ⟨γ, hΛ hγ⟩ * v z) → v = 0) (z : ℂ) :
    u z = Quotient.mk _ (z, 0) := by
  have h0 := hgap _ ((forall_isPseudoholomorphicAt_iff_fiberCoord_mem hν hμ hνL hμL hu hb).1 hhol)
    fun γ hγ z ↦ (congrArg (fiberCoord _) (hper γ hγ z)).trans (fiberCoord_add (hb z) ⟨γ, hΛ hγ⟩)
  rw [← mk_fiberCoord (hb z), congrFun h0 z, Pi.zero_apply]

end FlatLine

end TauCeti
