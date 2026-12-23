/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.TangentCircle
public import TauCeti.AlgebraicTopology.Sphere.TwoFieldFamily
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.LoopSpace
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.MappingSpace.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Double loops of a sphere swept by tangent circles

Let $`u` be a unit vector of a real inner product space $`E` of dimension $`n + 1`, with unit sphere
$`S^n`, and let $`v` be a unit vector of the hyperplane $`u\bot`. For a point $`p` of the unit
sphere $`S_{u\bot}` of $`u\bot` orthogonal to $`v`, the points of $`S_{u\bot}` orthogonal to $`v`
form the equator $`\Sigma = E_{u\bot,p,v}` through $`p`, a sphere of dimension $`n - 2`.
Barraud–Damian–Humilière–Oancea (Example 6.20) attach to each $`q \in \Sigma` a double loop
$`\sigma(q)` of $`S^n` at $`p`, through the composite

$`\Sigma = E_{u\bot,p,v} \to \Omega_p S_{u\bot} \to \Omega_p \Omega_p S^n`

of the map $`\varphi_{u\bot,v}`, which sends $`q` to the circle of $`S_{u\bot}` through $`p` tangent
to $`v` and through $`q`, and the loop map of $`\varphi_{E,u}`, which sends a point $`w` of the
equator $`S_{u\bot}` of $`S^n` to the circle of $`S^n` through $`p` tangent to $`u` and through $`w`
({name}`TauCeti.tangentCircleLoop`, {forward}`TauCeti.tangentCircleDoubleLoop`). Explicitly,

$`\sigma(q)(s)(t) = \operatorname{tangentCircle}(p, u, \operatorname{tangentCircle}(p, v, q, 2\pi s), 2\pi t)`.

The paper applies this construction at every point $`p` of a sphere $`S^{4k-1}`, with $`u` and $`v`
two pointwise orthonormal tangent vector fields (two of the quaternionic fields
{name (scope := "TauCeti.Geometry.Sphere.Quaternion")}`TauCeti.quaternionFrame`, say), to obtain a
family of two-spheres in $`S^n` fibred over $`S^n`, a map from its total space to
$`\operatorname{Map}(S^2, S^n)` ({name}`TauCeti.twoFieldSphereFamily`); this file treats the fibre
over one point.

The main result is Proposition 6.21 of the same paper, for $`n \ge 3`: the map
$`\sigma : \Sigma \to \Omega^2S^n` induces an isomorphism
$`\sigma_* : H_{n-2}(\Sigma; \mathbb{Z}) \cong H_{n-2}(\Omega^2S^n; \mathbb{Z})`
({forward}`TauCeti.isIso_singularHomologyFunctor_map_tangentCircleDoubleLoop`). Both groups are
infinite cyclic, so $`\sigma_*` sends the fundamental class of $`\Sigma` to a generator of
$`H_{n-2}(\Omega^2S^n; \mathbb{Z})`.

The same holds for the fibres of the fibred family. Over a point $`x` of $`S^n`, the fibre
$`\Sigma_x` is the equator through $`x` orthogonal to $`v(x)` in the unit sphere of $`(u x)\bot`,
and on the square the restriction $`\Sigma_x \to \operatorname{Map}_*(S^2, S^n)` of the family is
the family of double loops above for the unit vectors $`u(x)` and $`v(x)`, read in the homeomorphism
$`\operatorname{Map}_*(S^2, S^n) \simeq_{t} \Omega^2S^n` with the first cube coordinate as the outer
loop parameter. So it also induces an isomorphism on $`H_{n-2}(-; \mathbb{Z})`
({forward}`TauCeti.isIso_singularHomologyFunctor_map_twoFieldSphereFamilyFiber`): the fibre class of
the family generates $`H_{n-2}(\operatorname{Map}_*(S^2, S^n); \mathbb{Z}) \cong \mathbb{Z}` over
every point. At a single point $`x_0`, any two orthonormal vectors orthogonal to $`x_0` give such an
equator through $`x_0`, so $`H_{n-2}(\operatorname{Map}_*(S^2, S^n); \mathbb{Z})` is infinite cyclic
at every base point ({forward}`TauCeti.nonempty_iso_singularHomology_basedMap_sphere`).

The proof reads through $`\sigma` a generalized loop $`c` of $`\Sigma` that is a homeomorphism off
the boundary of its cube. Under the loop-space shifts
$`\pi_{n-2}(\Omega^2S^n) \cong \pi_{n-1}(\Omega S^n) \cong \pi_n(S^n)`
({name}`HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph`) the class of
$`\sigma \circ c` becomes the class of the cube $`(y, s, t) \mapsto \sigma(c y)(s)(t)`, which is, up
to the order of the cube coordinates, the family of circles through the circles through the points
of $`c` ({name}`TauCeti.tangentCircleGenLoop`, applied twice). That cube is again a homeomorphism
off the boundary, so its class generates $`\pi_n(S^n)`. Both loop-space shifts preserve generating
Hurewicz classes ({name}`HomotopyGroup.isIso_hurewicz_genLoopLoopHomeomorph_iff`, from the Hurewicz
theorem for $`S^n` and the Hurewicz criterion for the loop spaces $`\Omega S^n` and $`\Omega^2S^n`,
which in degree one, for $`n = 3`, uses that the fundamental group of a loop space is commutative),
so the Hurewicz class of $`\sigma \circ c` generates $`H_{n-2}(\Omega^2S^n; \mathbb{Z})`, while that
of $`c` generates $`H_{n-2}(\Sigma; \mathbb{Z})`.

## Main declarations

* {forward}`TauCeti.tangentCircleDoubleLoop`, applied to the unit-norm hypotheses for $`u`, $`v`
  and a base point $`p`: the family $`\sigma : \Sigma \to \Omega_p \Omega_p S^n` of Example 6.20.
* {forward}`TauCeti.isIso_singularHomologyFunctor_map_tangentCircleDoubleLoop`: $`\sigma_*` is an
  isomorphism $`H_{n-2}(\Sigma; \mathbb{Z}) \cong H_{n-2}(\Omega^2S^n; \mathbb{Z})`.
* {forward}`TauCeti.isIso_singularHomologyFunctor_map_twoFieldSphereFamilyFiber`: over every point
  $`x`, the restriction $`\Sigma_x \to \operatorname{Map}_*(S^2, S^n)` of the family of two-spheres
  of two orthonormal tangent fields is an isomorphism on $`H_{n-2}(-; \mathbb{Z})`.
* {forward}`TauCeti.nonempty_iso_singularHomology_basedMap_sphere`:
  $`H_{n-2}(\operatorname{Map}_*(S^2, S^n); \mathbb{Z}) \cong \mathbb{Z}` at every base point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Definition 6.14, Example 6.20
  and Proposition 6.21.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Real Set
open scoped RealInnerProductSpace Topology unitInterval Topology.Homotopy

namespace TauCeti

section DoubleLoop

/-! ### The double loops $`\sigma` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E} {v : (ℝ ∙ u)ᗮ}

/-- *The double loops of Barraud–Damian–Humilière–Oancea, Example 6.20.* For unit vectors {lean}`u`
of {lean}`E` and {lean}`v` of $`u\bot`, and a point {lean}`p₀` of the equator $`\Sigma` of the unit
sphere of $`u\bot` orthogonal to {lean}`v`, the map $`\sigma : \Sigma \to \Omega_p \Omega_p S^n`
composing $`\varphi_{u\bot,v} : \Sigma \to \Omega_p S_{u\bot}` with the loop map of
$`\varphi_{E,u} : S_{u\bot} \to \Omega_p S^n`, where $`S_{u\bot}` is the equator of $`S^n`
orthogonal to {lean}`u`:
$`\sigma(q)(s)(t) = \operatorname{tangentCircle}(p_0, u, \operatorname{tangentCircle}(p_0, v, q, 2\pi s), 2\pi t)`
({forward}`TauCeti.coe_tangentCircleDoubleLoop_apply`). Since $`\varphi_{E,u}` sends {lean}`p₀` to
the constant loop, $`\sigma(q)` is a double loop based at the constant loop. -/
def tangentCircleDoubleLoop (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p₀ : sphereEquator v) :
    C(sphereEquator v, Ω (Ω (sphere (0 : E) 1)
      (orthogonalSphereToEquator u (p₀ : sphere (0 : (ℝ ∙ u)ᗮ) 1) : sphere (0 : E) 1))
        (Path.refl _)) where
  toFun q := (((tangentCircleLoop hv p₀ q).map (orthogonalSphereToEquator u).continuous).map
    (tangentCircleLoop hu (orthogonalSphereToEquator u p₀)).continuous).cast
      (tangentCircleLoop_self hu _).symm (tangentCircleLoop_self hu _).symm
  continuous_toFun := by
    have h : Continuous fun x : sphereEquator v × I =>
        tangentCircleLoop hu (orthogonalSphereToEquator u p₀)
          (orthogonalSphereToEquator u (tangentCircleLoop hv p₀ x.1 x.2)) :=
      (tangentCircleLoop hu _).continuous.comp ((orthogonalSphereToEquator u).continuous.comp
        (Path.continuous_uncurry_iff.2 (tangentCircleLoop hv p₀).continuous))
    exact Path.continuous_uncurry_iff.1 (h.congr fun _ => rfl)

/-- The loop $`\sigma(q)(s)` is the circle of $`S^n` through {lean}`p₀` tangent to {lean}`u` and
through the point at time {lean}`s` of the circle of the unit sphere of $`u\bot` through {lean}`p₀`
tangent to {lean}`v` and through {lean}`q`. -/
theorem tangentCircleDoubleLoop_apply (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p₀ q : sphereEquator v)
    (s : I) :
    tangentCircleDoubleLoop hu hv p₀ q s = tangentCircleLoop hu (orthogonalSphereToEquator u p₀)
      (orthogonalSphereToEquator u (tangentCircleLoop hv p₀ q s)) :=
  (rfl)

@[simp]
theorem coe_tangentCircleDoubleLoop_apply (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p₀ q : sphereEquator v)
    (s t : I) :
    (tangentCircleDoubleLoop hu hv p₀ q s t : E) =
      tangentCircle (((p₀ : sphere (0 : (ℝ ∙ u)ᗮ) 1) : (ℝ ∙ u)ᗮ) : E) u
        ((tangentCircle ((p₀ : sphere (0 : (ℝ ∙ u)ᗮ) 1) : (ℝ ∙ u)ᗮ) v
          ((q : sphere (0 : (ℝ ∙ u)ᗮ) 1) : (ℝ ∙ u)ᗮ) (2 * π * s) : (ℝ ∙ u)ᗮ) : E) (2 * π * t) := by
  simp [tangentCircleDoubleLoop_apply]

/-- The double loop of the base point is the constant double loop. -/
@[simp]
theorem tangentCircleDoubleLoop_self (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p₀ : sphereEquator v) :
    tangentCircleDoubleLoop hu hv p₀ p₀ = Path.refl _ := by
  refine Path.ext (funext fun s => Path.ext (funext fun t => Subtype.ext ?_))
  simp

/-! ### The class of the double loops -/

/-- Under the two loop-space shifts, a generalized loop {lean}`c` of $`\Sigma` read through the
double loops $`\sigma` becomes the circles through the circles through the points of {lean}`c`, with
the cube coordinates reordered by {name}`GenLoop.congr` along the permutation of {lean}`Fin (k + 3)`
sending $`0`, $`1` and $`j + 2` to $`k + 2`, $`k + 1` and $`j`. -/
private theorem genLoopLoopHomeomorph_map_tangentCircleDoubleLoop (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {p₀ : sphereEquator v} {k : ℕ} (c : Ω^ (Fin (k + 1)) (sphereEquator v) p₀) :
    GenLoop.genLoopLoopHomeomorph _ (k + 2) (GenLoop.genLoopLoopHomeomorph _ (k + 1)
      (GenLoop.map (tangentCircleDoubleLoop hu hv p₀) (tangentCircleDoubleLoop_self hu hv p₀) c)) =
      GenLoop.congr _ ((Equiv.swap 0 1).trans
          ((Fin.last (k + 2)).cycleRange.symm.trans (Fin.last (k + 2)).cycleRange.symm))
        (tangentCircleGenLoop hu (GenLoop.map (orthogonalSphereToEquator u) rfl
          (tangentCircleGenLoop hv c))) := by
  set e : Fin (k + 3) ≃ Fin (k + 3) := (Equiv.swap 0 1).trans
    ((Fin.last (k + 2)).cycleRange.symm.trans (Fin.last (k + 2)).cycleRange.symm)
  have he₀ : e 0 = Fin.last _ := by simp [e, Fin.ext_iff]
  have he₁ : e (0 : Fin (k + 2)).succ = (Fin.last _).castSucc := by
    simp [e, Fin.ext_iff, Fin.coe_sub_one]
  have he₂ (j : Fin (k + 1)) : e j.succ.succ = j.castSucc.castSucc := by
    simp [e, Equiv.swap_apply_of_ne_of_ne, Fin.succ_succ_ne_one]
  refine GenLoop.ext _ _ fun w => ?_
  rw [GenLoop.genLoopLoopHomeomorph_apply, GenLoop.genLoopLoopHomeomorph_apply,
    GenLoop.map_apply, tangentCircleDoubleLoop_apply, GenLoop.congr_apply,
    tangentCircleGenLoop_apply, GenLoop.map_apply, tangentCircleGenLoop_apply]
  simp only [Fin.tail_def, he₀, he₁, he₂]

/-- If a generalized loop {lean}`c` of $`\Sigma` covers $`\Sigma` off its base point and identifies
only points of the boundary of its cube, then so does the cube of $`S^n` that the two loop-space
shifts attach to {lean}`c` read through the double loops $`\sigma`: it is the circles through the
circles through the points of {lean}`c`, up to the order of the coordinates. -/
private theorem bijective_toSphere_genLoopLoopHomeomorph_map_tangentCircleDoubleLoop
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {p₀ : sphereEquator v} {k : ℕ}
    (c : Ω^ (Fin (k + 1)) (sphereEquator v) p₀)
    (hcs : ∀ q, q ≠ p₀ → ∃ y, c y = q)
    (hci : ∀ y z, c y = c z → y = z ∨ y ∈ Cube.boundary (Fin (k + 1)) ∧
      z ∈ Cube.boundary (Fin (k + 1))) :
    Function.Bijective (GenLoop.toSphere (GenLoop.genLoopLoopHomeomorph _ (k + 2)
      (GenLoop.genLoopLoopHomeomorph _ (k + 1) (GenLoop.map (tangentCircleDoubleLoop hu hv p₀)
        (tangentCircleDoubleLoop_self hu hv p₀) c)))) := by
  -- The circles `c₁` of the unit sphere of `u⊥` through the points of `c`, read in the equator
  -- `c₂` of `Sⁿ`; the cube is the circles of `Sⁿ` through the points of `c₂`, reordered.
  set c₁ := tangentCircleGenLoop hv c
  have hc₁i : ∀ y z, c₁ y = c₁ z →
      y = z ∨ y ∈ Cube.boundary (Fin (k + 2)) ∧ z ∈ Cube.boundary (Fin (k + 2)) :=
    fun _ _ h ↦ eq_or_of_tangentCircleGenLoop_eq hv c hcs hci h
  have hc₁s := surjective_tangentCircleGenLoop hv c hcs
  set c₂ := GenLoop.map (orthogonalSphereToEquator u) rfl c₁
  have hc₂s : ∀ q, q ≠ orthogonalSphereToEquator u p₀ → ∃ y, c₂ y = q := fun q _ ↦ by
    obtain ⟨q', rfl⟩ := surjective_orthogonalSphereToEquator u q
    obtain ⟨y, rfl⟩ := hc₁s q'
    exact ⟨y, GenLoop.map_apply _ _ _ _⟩
  have hc₂i : ∀ y z, c₂ y = c₂ z →
      y = z ∨ y ∈ Cube.boundary (Fin (k + 2)) ∧ z ∈ Cube.boundary (Fin (k + 2)) :=
    fun y z h ↦ hc₁i y z (injective_orthogonalSphereToEquator u (by
      rwa [GenLoop.map_apply, GenLoop.map_apply] at h))
  rw [genLoopLoopHomeomorph_map_tangentCircleDoubleLoop hu hv c]
  generalize (Equiv.swap (0 : Fin (k + 3)) 1).trans
    ((Fin.last (k + 2)).cycleRange.symm.trans (Fin.last (k + 2)).cycleRange.symm) = e
  -- Reordering the cube coordinates along `e` preserves the boundary of the cube.
  refine ⟨(GenLoop.injective_toSphere_iff _).2 fun y z h ↦ ?_,
    (GenLoop.surjective_toSphere_iff _).2 fun q ↦ ?_⟩
  · rw [GenLoop.congr_apply, GenLoop.congr_apply] at h
    rcases eq_or_of_tangentCircleGenLoop_eq hu c₂ hc₂s hc₂i h with h | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · exact Or.inl (funext fun i ↦ by simpa using congrFun h (e.symm i))
    · exact Or.inr ⟨⟨e i, hi⟩, ⟨e j, hj⟩⟩
  · obtain ⟨y, rfl⟩ := surjective_tangentCircleGenLoop hu c₂ hc₂s q
    refine ⟨fun i ↦ y (e.symm i), ?_⟩
    simp only [GenLoop.congr_apply, Equiv.symm_apply_apply, c₂, c₁]

/-- *The double loops generate the homology of the double loop space* (Proposition 6.21 of
Barraud–Damian–Humilière–Oancea). For a unit vector {lean}`u` of a real inner product space
{lean}`E` of dimension $`n + 1 \ge 4`, a unit vector {lean}`v` of $`u\bot` and a point {lean}`p₀` of
the equator $`\Sigma` of the unit sphere of $`u\bot` orthogonal to {lean}`v`, the family of double
loops $`\sigma : \Sigma \to \Omega^2S^n` of Example 6.20 induces an isomorphism
$`\sigma_* : H_{n-2}(\Sigma; \mathbb{Z}) \cong H_{n-2}(\Omega^2S^n; \mathbb{Z})`. As $`\Sigma` is a
sphere of dimension $`n - 2`, this says that $`\sigma_*` sends the fundamental class of $`\Sigma` to
a generator of $`H_{n-2}(\Omega^2S^n; \mathbb{Z}) \cong \mathbb{Z}`. -/
theorem isIso_singularHomologyFunctor_map_tangentCircleDoubleLoop {m : ℕ}
    (hE : Module.finrank ℝ E = m + 4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p₀ : sphereEquator v) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (tangentCircleDoubleLoop hu hv p₀))) := by
  let R := ModuleCat.of ℤ ℤ
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  have hV : Module.finrank ℝ (ℝ ∙ u)ᗮ = m + 3 := by
    have : Fact (Module.finrank ℝ E = m + 3 + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton hu0
  -- A generalized loop `c` of `Σ` that is a homeomorphism off the boundary of its cube.
  obtain ⟨c, hcs, hci⟩ := exists_genLoop_sphereEquator hv0 (k := m + 1) hV p₀
  have hc : IsIso (GenLoop.hurewicz R c) := GenLoop.isIso_hurewicz_of_forall_ne R hcs hci
  -- Read through `σ` and the loop-space shifts, `c` becomes a cube `Q` of `Sⁿ` that is again a
  -- homeomorphism off the boundary.
  set γ := GenLoop.map (tangentCircleDoubleLoop hu hv p₀) (tangentCircleDoubleLoop_self hu hv p₀) c
  set Q := GenLoop.genLoopLoopHomeomorph _ (m + 2) (GenLoop.genLoopLoopHomeomorph _ (m + 1) γ)
  have hQiso : IsIso (GenLoop.hurewicz R Q) := GenLoop.isIso_hurewicz_of_bijective_toSphere R
    (bijective_toSphere_genLoopLoopHomeomorph_map_tangentCircleDoubleLoop hu hv c hcs hci)
  -- Connectivity of `Sⁿ`, for the Hurewicz theorem.
  have hS (x : sphere (0 : E) 1) :
      ∀ k < m + 1 + 2, Subsingleton (HomotopyGroup (Fin k) (sphere (0 : E) 1) x) :=
    fun k hk ↦ subsingleton_homotopyGroup_sphere_of_lt (n := m + 3) hE (by simpa using hk) x
  -- The loop-space shifts from `Ω²Sⁿ` to `ΩSⁿ` and from `ΩSⁿ` to `Sⁿ` preserve generating Hurewicz
  -- classes, so the Hurewicz class of `γ` generates.
  have hγ := (HomotopyGroup.isIso_hurewicz_genLoopLoopHomeomorph_iff (n := m)
    (fun k hk ↦ (subsingleton_homotopyGroup_loopSpace_iff _ k).2 (hS _ (k + 1) (by omega))) γ).1
    ((HomotopyGroup.isIso_hurewicz_genLoopLoopHomeomorph_iff (n := m + 1) (hS _) _).1 hQiso)
  rw [GenLoop.hurewicz_map] at hγ
  exact IsIso.of_isIso_comp_left (GenLoop.hurewicz R c) _

/-- For $`a = x`, the double loops of $`S^n` at {lean}`a` are the based maps
$`(S^2, \mathrm{north}) \to (S^n, x)`, through the homeomorphism
$`\operatorname{Map}_*(S^2, S^n) \simeq_{t} \Omega^2S^n`. $`\Omega^{[2]} X` is $`\Omega(\Omega X)`
by definition ({name (full := TauCeti.BasedTopologicalSpace.iteratedLoopSpace)}`iteratedLoopSpace`
unfolds via {name (full := TauCeti.BasedTopologicalSpace.loopSpace)}`loopSpace` iterated twice), so
the inverse of the homeomorphism $`\operatorname{Map}_*(S^2, S^n) \simeq_{t} \Omega^{[2]} S^n` is a
homeomorphism out of the nested loop space up to this unfolding. -/
private def doubleLoopBasedMapHomeomorph {a x : sphere (0 : E) 1} (ha : a = x) :
    Ω (Ω (sphere (0 : E) 1) a) (Path.refl a) ≃ₜ
      BasedMap Sphere2 (sphere (0 : E) 1) Sphere2.north x :=
  (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2
    ⟨sphere (0 : E) 1, a⟩ Sphere2.north).symm.trans
      ((Homeomorph.refl _).subtype fun f ↦ by rw [ha]; rfl)

end DoubleLoop

/-! ### The two-spheres over a point of a sphere with two orthonormal tangent fields -/

section TwoFieldFamily

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : sphere (0 : E) 1 → E}
  (h : ∀ x : sphere (0 : E) 1, Orthonormal ℝ ![(x : E), u x, v x])
  (hu : Continuous u) (hv : Continuous v)

/-- On the square, the based two-sphere over {lean}`x` of the point $`(x, q)` of the fibre is the
double loop $`\sigma(q)` of {name}`TauCeti.tangentCircleDoubleLoop` for the unit vectors {lean}`u x`
and {lean}`v x`, read with the first cube coordinate as the loop parameter of the loop of loops. -/
private theorem twoFieldSphereFamilyFiber_sphereCollapse (x : sphere (0 : E) 1)
    (huv : ⟪v x, u x⟫ = 0) (hux : ‖u x‖ = 1)
    (hvx : ‖(⟨v x, Submodule.mem_orthogonal_singleton_iff_inner_left.2 huv⟩ : (ℝ ∙ u x)ᗮ)‖ = 1)
    (p₀ q : sphereEquator
      (⟨v x, Submodule.mem_orthogonal_singleton_iff_inner_left.2 huv⟩ : (ℝ ∙ u x)ᗮ))
    (hp₀ : (((p₀ : sphere (0 : (ℝ ∙ u x)ᗮ) 1) : (ℝ ∙ u x)ᗮ) : E) = x) (y : I^(Fin 2)) :
    (twoFieldSphereFamilyFiber h hu hv x (twoFieldEquatorsFiberHomeomorph huv q)).val
        (sphereCollapse 2 Sphere2.north y) =
      tangentCircleDoubleLoop hux hvx p₀ q (y 0) (y 1) := by
  apply Subtype.ext
  rw [coe_twoFieldSphereFamilyFiber_apply, coe_twoFieldSphereFamily_sphereCollapse,
    coe_tangentCircleDoubleLoop_apply, Submodule.coe_tangentCircle]
  simp [hp₀]

/-- *The two-spheres over a point generate the homology of the double loop space* (Proposition 6.21
of Barraud–Damian–Humilière–Oancea, for the fibred family of Example 6.20). Let {lean}`u`, {lean}`v`
be continuous tangent vector fields on the unit sphere $`S^n` of a real inner product space of
dimension $`n + 1 \ge 5`, orthonormal at every point. Over every point {lean}`x`, the family of
two-spheres $`\sigma` restricts to the fibre $`\Sigma_x \cong S^{n-2}` as a map
$`\Sigma_x \to \operatorname{Map}_*(S^2, S^n)` into the based mapping space, which is the double
loop space of $`S^n`. This map induces an isomorphism
$`H_{n-2}(\Sigma_x; \mathbb{Z}) \cong H_{n-2}(\operatorname{Map}_*(S^2, S^n); \mathbb{Z})`, so it
sends the fundamental class of $`\Sigma_x` to a generator of
$`H_{n-2}(\Omega^2S^n; \mathbb{Z}) \cong \mathbb{Z}`. -/
theorem isIso_singularHomologyFunctor_map_twoFieldSphereFamilyFiber {m : ℕ}
    (hE : Module.finrank ℝ E = m + 5) (x : sphere (0 : E) 1) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (twoFieldSphereFamilyFiber h hu hv x))) := by
  -- The unit vectors `u x` and `v x`, and the point `x` of the fibre over `x`.
  have huv : ⟪v x, u x⟫ = 0 := by simpa using (h x).inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)
  have hux : ‖u x‖ = 1 := by simpa using (h x).norm_eq_one 1
  have hvx : ‖(⟨v x, Submodule.mem_orthogonal_singleton_iff_inner_left.2 huv⟩ :
      (ℝ ∙ u x)ᗮ)‖ = 1 := by simpa using (h x).norm_eq_one 2
  set e := twoFieldEquatorsFiberHomeomorph huv
  set p₀ := e.symm ⟨⟨(x, x), mk_self_mem_twoFieldEquators (h x)⟩, rfl⟩
  have hp₀ : (((p₀ : sphere (0 : (ℝ ∙ u x)ᗮ) 1) : (ℝ ∙ u x)ᗮ) : E) = x :=
    coe_twoFieldEquatorsFiberHomeomorph_symm_apply huv _
  -- The double loops at the base point `a = x` of `tangentCircleDoubleLoop` are the based maps
  -- `(S², north) → (Sⁿ, x)`, through the generalized loops of the cube `I²`.
  set a := (orthogonalSphereToEquator (u x) p₀ : sphere (0 : E) 1)
  have ha : a = x := Subtype.ext (by simp [a, hp₀])
  let B := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2
    ⟨sphere (0 : E) 1, a⟩ Sphere2.north
  let Φ := doubleLoopBasedMapHomeomorph ha
  have hsq : (twoFieldSphereFamilyFiber h hu hv x).comp e.toContinuousMap =
      Φ.toContinuousMap.comp (tangentCircleDoubleLoop hux hvx p₀) := by
    ext q z : 3
    obtain ⟨y, rfl⟩ := sphereCollapse_surjective 2 Sphere2.north z
    refine (twoFieldSphereFamilyFiber_sphereCollapse h hu hv x huv hux hvx p₀ q hp₀ y).trans ?_
    -- Read through `Map_*(S², Sⁿ) ≃ₜ Ω^[2] Sⁿ`, the double loop `σ(q)` is the cube loop `σ(q)`.
    -- The nested loop `σ(q)` is an element of `Ω^[2] Sⁿ` by the same definitional unfolding.
    have hγ := (congrArg (BasedTopologicalSpace.iteratedLoopSpaceHomeomorph 2 _)
      (B.apply_symm_apply (tangentCircleDoubleLoop hux hvx p₀ q))).symm.trans
      (BasedTopologicalSpace.iteratedLoopSpaceHomeomorph_basedMapSphereHomeomorphIteratedLoopSpace
        2 ⟨sphere (0 : E) 1, a⟩ Sphere2.north _)
    exact ((BasedTopologicalSpace.iteratedLoopSpaceHomeomorph_two_apply _ _ y).symm.trans
      (DFunLike.congr_fun hγ y)).trans (basedMapSphereHomeomorph_apply ..)
  -- So the fibre map is the double loops of `tangentCircleDoubleLoop` up to homeomorphisms.
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)
  have hσ := isIso_singularHomologyFunctor_map_tangentCircleDoubleLoop hE hux hvx p₀
  have hcomp : (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) e).hom ≫
      TopCat.ofHom (twoFieldSphereFamilyFiber h hu hv x) =
      TopCat.ofHom (tangentCircleDoubleLoop hux hvx p₀) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) Φ).hom := by
    ext q : 1
    exact DFunLike.congr_fun hsq q
  have : IsIso (F.map ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) e).hom ≫
      TopCat.ofHom (twoFieldSphereFamilyFiber h hu hv x))) := by
    rw [hcomp, F.map_comp]
    infer_instance
  rw [F.map_comp] at this
  exact IsIso.of_isIso_comp_left
    (F.map (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) e).hom) _

end TwoFieldFamily

/-! ### The homology of the based mapping space $`\operatorname{Map}_*(S^2, S^n)` in degree $`n - 2`
-/

section BasedMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *The homology of $`\operatorname{Map}_*(S^2, S^n)` in degree $`n - 2` is infinite cyclic* (a
consequence of Proposition 6.21 of Barraud–Damian–Humilière–Oancea). For the unit sphere $`S^n` of a
real inner product space of dimension $`n + 1 \ge 4` and every point {lean}`x₀` of it, the integral
homology $`H_{n-2}(\operatorname{Map}_*(S^2, S^n); \mathbb{Z})` of the maps
$`(S^2, \mathrm{north}) \to (S^n, x_0)` is isomorphic to $`\mathbb{Z}`. -/
theorem nonempty_iso_singularHomology_basedMap_sphere {m : ℕ} (hE : Module.finrank ℝ E = m + 4)
    (x₀ : sphere (0 : E) 1) :
    Nonempty (ModuleCat.of ℤ (ULift.{0} ℤ) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (BasedMap Sphere2 (sphere (0 : E) 1) Sphere2.north x₀))) := by
  have : Fact (Module.finrank ℝ E = m + 3 + 1) := ⟨hE⟩
  -- Unit vectors `u` and `v` orthogonal to each other and to `x₀`.
  have hx₀ : (x₀ : E) ≠ 0 := ne_zero_of_mem_unit_sphere x₀
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (m + 3) hx₀
  let u : E := b 0
  have hu : ‖u‖ = 1 := b.orthonormal.1 0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have hux : ⟪(x₀ : E), u⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b 0).property
  let v : (ℝ ∙ u)ᗮ := ⟨b 1, Submodule.mem_orthogonal_singleton_iff_inner_right.2
    (b.orthonormal.2 (by simp : (0 : Fin (m + 3)) ≠ 1))⟩
  have hv : ‖v‖ = 1 := b.orthonormal.1 1
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  -- The point `x₀` of the equator `Σ` of the unit sphere of `u⊥` orthogonal to `v`.
  let p₀ : sphereEquator v :=
    ⟨⟨⟨x₀, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hux⟩, by simp⟩, by
      rw [mem_sphereEquator, Submodule.coe_inner]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b 1).property⟩
  -- The double loops `σ : Σ → Ω²Sⁿ`, read in the based mapping space through `Φ`.
  let Φ := doubleLoopBasedMapHomeomorph
    (Subtype.ext (coe_orthogonalSphereToEquator u _) : (orthogonalSphereToEquator u
      (p₀ : sphere (0 : (ℝ ∙ u)ᗮ) 1) : sphere (0 : E) 1) = x₀)
  -- Proposition 6.21, with the coefficients `ℤ` replaced by `ULift ℤ`.
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R
  let φ : ModuleCat.of ℤ ℤ ≅ R := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.symm
  have hσ : IsIso (F.map (TopCat.ofHom (tangentCircleDoubleLoop hu hv p₀))) :=
    (NatIso.isIso_map_iff ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).mapIso φ) _).1
      (isIso_singularHomologyFunctor_map_tangentCircleDoubleLoop hE hu hv p₀)
  -- A generalized loop `c` of `Σ` that is a homeomorphism off the boundary of its cube; its
  -- Hurewicz class generates `Hₙ₋₂(Σ; ℤ)`.
  have hV : Module.finrank ℝ (ℝ ∙ u)ᗮ = m + 1 + 2 :=
    Submodule.finrank_orthogonal_span_singleton hu0
  obtain ⟨c, hcs, hci⟩ := exists_genLoop_sphereEquator hv0 (k := m + 1) hV p₀
  have hc := GenLoop.isIso_hurewicz_of_forall_ne R hcs hci
  exact ⟨asIso (GenLoop.hurewicz R c ≫ F.map (TopCat.ofHom (tangentCircleDoubleLoop hu hv p₀)) ≫
    F.map (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) Φ).hom)⟩

end BasedMap

end TauCeti
