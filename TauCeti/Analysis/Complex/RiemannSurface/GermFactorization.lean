/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.ChartedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic factorization of germs of maps out of Riemann surfaces

Let $`u_0 : X \to N` and $`u_1 : Y \to N` be maps from Riemann surfaces, complex manifolds modelled
on $`\mathbb{C}`, to a type $`N`. The germ of $`u_1` at $`b` _factors holomorphically through_ the
germ of $`u_0` at $`a`
({forward_lean (ns := TauCeti.RiemannSurface)}`GermFactorsThrough u₁ b u₀ a`) when there is a map
$`\varphi : Y \to X`, holomorphic near $`b`, with $`\varphi b = a` and
$`u_1 = u_0 \circ \varphi` near $`b`. No condition is imposed on $`\varphi` away from $`b`, and
$`\varphi` need not be locally invertible: the germ of $`\zeta \mapsto \zeta^2` at $`0` factors
through the germ of the identity at $`0`, but not conversely.

For a single map $`u : X \to N` the relation
{forward_lean (ns := TauCeti.RiemannSurface)}`GermFactorsThrough u ζ u z` says that the branches of
$`u` at $`z` and at $`\zeta` differ by a holomorphic change of source coordinate. On the points
where a pseudoholomorphic curve $`u` is immersed this is the equivalence relation $`\Gamma_0` from
which the factorization of $`u` through a simple curve is built (McDuff–Salamon, Proposition 2.5.1);
the properties of $`\Gamma_0` that use the Cauchy–Riemann equation are in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface`. This file contains the
part that holds for maps into any type.

## Main declarations

* {forward}`TauCeti.RiemannSurface.GermFactorsThrough`: the germ of $`u_1` at $`b` factors
  holomorphically through the germ of $`u_0` at $`a`.
* {forward}`TauCeti.RiemannSurface.GermFactorsThrough.refl`,
  {forward}`TauCeti.RiemannSurface.GermFactorsThrough.trans`: the relation is reflexive and
  transitive.
* {forward}`TauCeti.RiemannSurface.GermFactorsThrough.apply_eq`: related points have the same value.
* {forward}`TauCeti.RiemannSurface.GermFactorsThrough.exists_eventually_germFactorsThrough`: a
  factorization $`u_1 = u_0 \circ \varphi` near $`b` relates every point $`y` near $`b` to
  $`\varphi y`.
* {forward}`TauCeti.RiemannSurface.GermFactorsThrough.eventually_exists_germFactorsThrough`: the
  points near $`b` are related to points of any given neighbourhood of $`a`.
* {forward}`TauCeti.RiemannSurface.GermFactorsThrough.eq_of_dense`: if no point of a dense set has
  its germ factoring through the germ of $`u` at another point, then no point does.
* {forward}`TauCeti.RiemannSurface.exists_apply_ne_of_forall_germFactorsThrough_imp_eq`: a map from
  a nontrivial Riemann surface whose germs factor through no germ at another point is not constant.
* {forward}`TauCeti.RiemannSurface.GermFactorsThrough.eventually_mem_image`,
  {forward}`TauCeti.RiemannSurface.GermFactorsThrough.frequently_mem_image`: if the germ of $`u_1`
  at $`b` factors through the germ of $`u_0` at $`a`, then every point near $`b` is mapped by $`u_1`
  into the image under $`u_0` of any given neighbourhood of $`a`; in particular such points
  accumulate at $`b`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 2.5.1.
-/

public section

open Set Filter Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X Y Z N : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The germ of {lean}`u₁` at {lean}`b` _factors holomorphically through_ the germ of {lean}`u₀` at
{lean}`a` when there is a map $`\varphi`, holomorphic near {lean}`b`, with $`\varphi b = a` and
$`u_1 = u_0 \circ \varphi` near {lean}`b`. -/
def GermFactorsThrough (u₁ : Y → N) (b : Y) (u₀ : X → N) (a : X) : Prop :=
  ∃ φ : Y → X, φ b = a ∧ (∀ᶠ y in 𝓝 b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧ u₁ =ᶠ[𝓝 b] u₀ ∘ φ

variable {u₀ : X → N} {u₁ : Y → N} {u₂ : Z → N} {a : X} {b : Y} {c : Z}

/-- Unfold {name}`TauCeti.RiemannSurface.GermFactorsThrough`. -/
theorem germFactorsThrough_iff :
    GermFactorsThrough u₁ b u₀ a ↔ ∃ φ : Y → X, φ b = a ∧
      (∀ᶠ y in 𝓝 b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧ u₁ =ᶠ[𝓝 b] u₀ ∘ φ :=
  Iff.rfl

/-- If the germ of {lean}`u₁` at {lean}`b` factors through the germ of {lean}`u₀` at {lean}`a`, then
{lean}`u₁ b = u₀ a`. -/
theorem GermFactorsThrough.apply_eq (h : GermFactorsThrough u₁ b u₀ a) : u₁ b = u₀ a := by
  obtain ⟨φ, hφb, -, hφu⟩ := h
  rw [hφu.self_of_nhds, Function.comp_apply, hφb]

/-- Every germ factors through itself, by the identity. -/
theorem GermFactorsThrough.refl (u : X → N) (a : X) : GermFactorsThrough u a u a :=
  ⟨id, rfl, .of_forall fun _ ↦ mdifferentiableAt_id, .rfl⟩

/-- The set {lean}`{x | GermFactorsThrough u a u x}` is {lean}`({a} : Set X)` exactly when the germ
of {lean}`u` at {lean}`a` factors holomorphically through the germ of {lean}`u` at no point other
than {lean}`a`. -/
theorem setOf_germFactorsThrough_eq_singleton_iff {u : X → N} {a : X} :
    {x | GermFactorsThrough u a u x} = {a} ↔ ∀ x, GermFactorsThrough u a u x → x = a :=
  eq_singleton_iff_unique_mem.trans (and_iff_right (.refl u a))

/-- Holomorphic factorizations of germs compose. -/
theorem GermFactorsThrough.trans (h₂₁ : GermFactorsThrough u₂ c u₁ b)
    (h₁₀ : GermFactorsThrough u₁ b u₀ a) : GermFactorsThrough u₂ c u₀ a := by
  obtain ⟨ψ, hψc, hψd, hψu⟩ := h₂₁
  obtain ⟨φ, hφb, hφd, hφu⟩ := h₁₀
  -- `ψ` is continuous at `c` and sends it to `b`, so it pulls back the properties near `b`.
  have ht : Tendsto ψ (𝓝 c) (𝓝 b) := hψc ▸ hψd.self_of_nhds.continuousAt.tendsto
  refine ⟨φ ∘ ψ, by rw [Function.comp_apply, hψc, hφb], ?_, ?_⟩
  · filter_upwards [hψd, ht.eventually hφd] with z hz hφz
    exact hφz.comp z hz
  · filter_upwards [hψu, ht.eventually hφu] with z hz hφz
    rw [hz]
    exact hφz

/-- A holomorphic factorization of germs propagates to nearby points: if the germ of {lean}`u₁` at
{lean}`b` factors through the germ of {lean}`u₀` at {lean}`a`, then there is a map $`\varphi`,
holomorphic at {lean}`b` with $`\varphi b = a`, such that for every $`y` near {lean}`b` the germ of
{lean}`u₁` at $`y` factors through the germ of {lean}`u₀` at $`\varphi y`. -/
theorem GermFactorsThrough.exists_eventually_germFactorsThrough
    (h : GermFactorsThrough u₁ b u₀ a) :
    ∃ φ : Y → X, φ b = a ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ b ∧
      ∀ᶠ y in 𝓝 b, GermFactorsThrough u₁ y u₀ (φ y) := by
  obtain ⟨φ, hφb, hφd, hφu⟩ := h
  refine ⟨φ, hφb, hφd.self_of_nhds, ?_⟩
  filter_upwards [hφd.eventually_nhds, hφu.eventually_nhds] with y hyd hyu
  exact ⟨φ, rfl, hyd, hyu⟩

/-- If the germ of {lean}`u₁` at {lean}`b` factors through the germ of {lean}`u₀` at {lean}`a`, then
for every $`y` near {lean}`b` the germ of {lean}`u₁` at $`y` factors through the germ of {lean}`u₀`
at some point of any given neighbourhood of {lean}`a`. -/
theorem GermFactorsThrough.eventually_exists_germFactorsThrough
    (h : GermFactorsThrough u₁ b u₀ a) {s : Set X} (hs : s ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 b, ∃ x ∈ s, GermFactorsThrough u₁ y u₀ x := by
  obtain ⟨φ, hφb, hφc, hφ⟩ := h.exists_eventually_germFactorsThrough
  filter_upwards [hφ, hφc.continuousAt.preimage_mem_nhds (hφb ▸ hs)] with y hy hφy
  exact ⟨φ y, hφy, hy⟩

/-- *Branch degree one on a dense set gives branch degree one everywhere.* Let $`u : X \to N` be a
map from a Hausdorff Riemann surface, and let {lean}`s` be a dense set of points of {lean}`X` at
each of which the germ of {lean}`u` factors holomorphically through the germ of {lean}`u` at no
other point. Then the germ of {lean}`u` at any point {lean}`z` factors holomorphically through the
germ of {lean}`u` at no other point. -/
theorem GermFactorsThrough.eq_of_dense [T2Space X] {u : X → N} {s : Set X} (hs : Dense s)
    (hd : ∀ z ∈ s, ∀ ζ, GermFactorsThrough u z u ζ → ζ = z)
    {z ζ : X} (h : GermFactorsThrough u z u ζ) : ζ = z := by
  by_contra hne
  -- A factorization `u = u ∘ φ` near `z` with `φ z = ζ` relates each `w` near `z` to `φ w`.
  obtain ⟨φ, hφz, hφc, hφr⟩ := h.exists_eventually_germFactorsThrough
  -- Since `φ z = ζ ≠ z`, also `φ w ≠ w` for `w` near `z`.
  obtain ⟨U, V, hU, hV, hζU, hzV, hUV⟩ := t2_separation hne
  have hφU : ∀ᶠ w in 𝓝 z, φ w ∈ U := hφc.continuousAt.preimage_mem_nhds (hφz ▸ hU.mem_nhds hζU)
  -- Some such `w` lies in `s`, where it can only be related to itself.
  obtain ⟨w, hws, hwr, hwU, hwV⟩ := (mem_closure_iff_frequently.1 (hs.closure_eq ▸ mem_univ z)
    |>.and_eventually (hφr.and (hφU.and (hV.mem_nhds hzV)))).exists
  rw [hd w hws (φ w) hwr] at hwU
  exact disjoint_left.1 hUV hwU hwV

/-- A map from a Riemann surface with two points, whose germ at a point factors holomorphically
through its germ at no other point, is not constant: the germs of a constant map all factor
through each other by constant changes of coordinate. -/
theorem exists_apply_ne_of_forall_germFactorsThrough_imp_eq [Nontrivial X] {u : X → N}
    (hd : ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z) : ∃ x₁ x₂, u x₁ ≠ u x₂ := by
  by_contra! h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (hd b a (germFactorsThrough_iff.2 ⟨fun _ ↦ a, rfl,
    .of_forall fun _ ↦ mdifferentiableAt_const, .of_forall fun y ↦ h y a⟩))

/-- If the germ of {lean}`u₁` at {lean}`b` factors through the germ of {lean}`u₀` at {lean}`a`, then
near {lean}`b` the map {lean}`u₁` takes its values in the image under {lean}`u₀` of any
neighbourhood of {lean}`a`. -/
theorem GermFactorsThrough.eventually_mem_image (h : GermFactorsThrough u₁ b u₀ a) {s : Set X}
    (hs : s ∈ 𝓝 a) : ∀ᶠ y in 𝓝 b, u₁ y ∈ u₀ '' s := by
  obtain ⟨φ, hφb, hφd, hφu⟩ := h
  have ht : Tendsto φ (𝓝 b) (𝓝 a) := hφb ▸ hφd.self_of_nhds.continuousAt.tendsto
  filter_upwards [hφu, ht.eventually hs] with y hy hφy
  exact ⟨φ y, hφy, hy.symm⟩

/-- If the germ of {lean}`u₁` at {lean}`b` factors through the germ of {lean}`u₀` at {lean}`a`, then
the points $`y \ne b` with $`u_1 y` in the image under {lean}`u₀` of a given neighbourhood of
{lean}`a` accumulate at {lean}`b`. -/
theorem GermFactorsThrough.frequently_mem_image (h : GermFactorsThrough u₁ b u₀ a) {s : Set X}
    (hs : s ∈ 𝓝 a) : ∃ᶠ y in 𝓝[≠] b, u₁ y ∈ u₀ '' s := by
  -- A Riemann surface has no isolated points.
  have : PerfectSpace Y := ChartedSpace.perfectSpace (H := ℂ)
  have : (𝓝[≠] b).NeBot := perfectSpace_iff_forall_not_isolated.1 this b
  exact ((h.eventually_mem_image hs).filter_mono nhdsWithin_le_nhds).frequently

end TauCeti.RiemannSurface
