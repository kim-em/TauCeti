/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Distance
import scripts.DocRoles

set_option doc.verso true

/-!
# The flat circle

The flat circle $`S^1 = \mathbb{R} / \mathbb{Z}` is the flat torus {lean}`TauCeti.FlatTorus 1`. This
file reads it through the projection $`\pi : \mathbb{R} \to S^1`
({forward}`TauCeti.FlatTorus.circleMk`), the projection of the flat torus composed with the
identification of $`\mathbb{R}` with $`\mathbb{R}^1`. Two reals have the same image exactly when
they differ by an integer ({forward}`TauCeti.FlatTorus.circleMk_eq_circleMk_iff`), and the distance
of $`S^1` is the distance of $`\mathbb{R}` up to translations by integers: $`\pi` does not increase
distances ({forward}`TauCeti.FlatTorus.dist_circleMk_circleMk_le`), and every point $`b` of $`S^1`
lifts to a real at distance $`d(\pi t, b)` from any given real $`t`
({forward}`TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`). As a topological space the flat
circle is the unit circle {name}`Circle` of $`\mathbb{C}`, through the homeomorphism induced by
$`t \mapsto \exp(2\pi i t)` ({forward}`TauCeti.FlatTorus.homeomorphCircle`).

## Main definitions

* {forward}`TauCeti.FlatTorus.circleMk`: the projection $`\mathbb{R} \to \mathbb{R} / \mathbb{Z}`
  onto the flat circle.
* {forward}`TauCeti.FlatTorus.circleMkMap`: the projection as a continuous map.
* {forward}`TauCeti.FlatTorus.homeomorphCircle`: the homeomorphism of the flat circle with the unit
  circle {name}`Circle`, induced by $`t \mapsto \exp(2\pi i t)`.

## Main results

* {forward}`TauCeti.FlatTorus.circleMk_eq_circleMk_iff`: two reals have the same image exactly when
  they differ by an integer.
* {forward}`TauCeti.FlatTorus.dist_circleMk_circleMk_le`: the projection does not increase
  distances.
* {forward}`TauCeti.FlatTorus.dist_circleMk_circleMk_of_abs_sub_le`: it is isometric on pairs at
  distance at most $`1 / 2`.
* {forward}`TauCeti.FlatTorus.eq_of_circleMk_eq_of_abs_sub_lt_one`: it is injective on pairs at
  distance less than $`1`.
* {forward}`TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`: the distance of the flat circle is
  attained by lifts.
* {forward}`TauCeti.FlatTorus.isCoveringMap_circleMk`: the projection is a covering map, hence a
  quotient map ({forward}`TauCeti.FlatTorus.isQuotientMap_circleMk`); so is its bundled form
  ({forward}`TauCeti.FlatTorus.isCoveringMap_circleMkMap`,
  {forward}`TauCeti.FlatTorus.isQuotientMap_circleMkMap`).
* {forward}`TauCeti.FlatTorus.sub_eq_sub_of_circleMk_comp_eq_circleMk_comp`: two lifts of the same
  map out of a preconnected space have the same displacements.
* {forward}`TauCeti.FlatTorus.homeomorphCircle_circleMk`: the homeomorphism with {name}`Circle`
  sends $`\pi t` to $`\exp(2\pi i t)`, and its inverse sends $`\exp(2\pi i t)` back to $`\pi t`
  ({forward}`TauCeti.FlatTorus.homeomorphCircle_symm_exp`).

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings) and Chapter 6 (lengths and distances).
-/

public section

noncomputable section

open Function

namespace TauCeti.FlatTorus

/-- The projection $`\mathbb{R} \to \mathbb{R} / \mathbb{Z}` onto the flat circle. -/
def circleMk (t : ℝ) : FlatTorus 1 :=
  mk (EuclideanSpace.single 0 t)

theorem circleMk_def (t : ℝ) : circleMk t = mk (EuclideanSpace.single 0 t) :=
  (rfl)

@[fun_prop]
theorem continuous_circleMk : Continuous circleMk :=
  continuous_mk.comp (Isometry.of_dist_eq fun s t ↦
    PiLp.dist_single_same 2 (fun _ : Fin 1 ↦ ℝ) 0 s t).continuous

/-- The projection $`\pi : \mathbb{R} \to S^1` as a continuous map. -/
def circleMkMap : C(ℝ, FlatTorus 1) :=
  ⟨circleMk, continuous_circleMk⟩

@[simp]
theorem coe_circleMkMap : ⇑circleMkMap = circleMk :=
  (rfl)

theorem circleMk_surjective : Surjective circleMk := fun b ↦ by
  obtain ⟨x, rfl⟩ := mk_surjective b
  exact ⟨x 0, congrArg mk (PiLp.unique_single x).symm⟩

/-- Two reals have the same image in the flat circle exactly when they differ by an integer. -/
theorem circleMk_eq_circleMk_iff {s t : ℝ} : circleMk s = circleMk t ↔ ∃ k : ℤ, s = t + k := by
  rw [circleMk, circleMk, mk_eq_mk_iff, ← PiLp.single_sub, mem_lattice_iff]
  constructor
  · rintro h
    obtain ⟨k, hk⟩ := h 0
    exact ⟨k, by simpa [sub_eq_iff_eq_add'] using hk⟩
  · rintro ⟨k, rfl⟩ i
    exact ⟨k, by rw [Subsingleton.elim i 0]; simp⟩

@[simp]
theorem circleMk_add_intCast (t : ℝ) (k : ℤ) : circleMk (t + k) = circleMk t :=
  circleMk_eq_circleMk_iff.2 ⟨k, rfl⟩

@[simp]
theorem circleMk_sub_intCast (t : ℝ) (k : ℤ) : circleMk (t - k) = circleMk t := by
  rw [sub_eq_add_neg, ← Int.cast_neg, circleMk_add_intCast]

/-- The projection onto the flat circle does not increase distances. -/
theorem dist_circleMk_circleMk_le (s t : ℝ) : dist (circleMk s) (circleMk t) ≤ |s - t| := by
  simpa [circleMk, Real.dist_eq] using dist_mk_mk_le (EuclideanSpace.single (0 : Fin 1) s)
    (EuclideanSpace.single (0 : Fin 1) t)

/-- Two reals at distance less than $`1` with the same image in the flat circle are equal. -/
theorem eq_of_circleMk_eq_of_abs_sub_lt_one {s t : ℝ} (h : circleMk s = circleMk t)
    (hst : |s - t| < 1) : s = t := by
  obtain ⟨k, rfl⟩ := circleMk_eq_circleMk_iff.1 h
  rw [add_sub_cancel_left] at hst
  have hk : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
  rw [hk, Int.cast_zero, add_zero]

/-- *The projection onto the flat circle is isometric on pairs at distance at most $`1 / 2`.* -/
theorem dist_circleMk_circleMk_of_abs_sub_le {s t : ℝ} (h : |s - t| ≤ 1 / 2) :
    dist (circleMk s) (circleMk t) = |s - t| := by
  have hd : dist (EuclideanSpace.single (0 : Fin 1) s) (EuclideanSpace.single (0 : Fin 1) t) =
      |s - t| := by
    rw [PiLp.dist_single_same, Real.dist_eq]
  rw [circleMk, circleMk, dist_mk_mk_of_dist_le (hd ▸ h), hd]

/-- *The distance of the flat circle is attained by lifts.* Every point {lean}`b` of the flat circle
lifts to a real $`s` at distance $`d(\pi t, b)` from {lean}`t`. -/
theorem exists_circleMk_eq_and_abs_sub_eq (t : ℝ) (b : FlatTorus 1) :
    ∃ s : ℝ, circleMk s = b ∧ |s - t| = dist (circleMk t) b := by
  obtain ⟨u, rfl⟩ := circleMk_surjective b
  obtain ⟨z, hz, htz⟩ := exists_mk_eq_and_dist_eq (EuclideanSpace.single (0 : Fin 1) t)
    (EuclideanSpace.single (0 : Fin 1) u)
  have hz0 : z = EuclideanSpace.single 0 (z 0) := PiLp.unique_single z
  refine ⟨z 0, ?_, ?_⟩
  · rw [circleMk_def, ← hz0]
    exact hz
  · have hz' : dist (EuclideanSpace.single (0 : Fin 1) t) z = |z 0 - t| := by
      conv_lhs => rw [hz0]
      rw [PiLp.dist_single_same, Real.dist_eq, abs_sub_comm]
    exact hz'.symm.trans htz

/-- *The projection $`\mathbb{R} \to S^1` is a covering map*: it is the projection of the flat torus
$`\mathbb{R}^1 \to \mathbb{R}^1 / \mathbb{Z}^1` composed with the identification of $`\mathbb{R}`
with $`\mathbb{R}^1`. -/
theorem isCoveringMap_circleMk : IsCoveringMap circleMk := by
  set e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.homeomorph 2 fun _ : Fin 1 ↦ ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)).symm
  have he : circleMk = mk ∘ e := funext fun t ↦ by
    rw [circleMk_def, Function.comp_apply]
    congr 1
    ext i
    rw [Subsingleton.elim i 0, PiLp.single_apply, ite_eq_left rfl]
    -- The inverse of `PiLp.homeomorph` is `WithLp.toLp`, inverse to `ofLp` by definition.
    rfl
  rw [he]
  exact isCoveringMap_mk.comp_homeomorph e

/-- The projection $`\mathbb{R} \to S^1` is a quotient map, being a surjective covering map. -/
theorem isQuotientMap_circleMk : Topology.IsQuotientMap circleMk :=
  isCoveringMap_circleMk.isQuotientMap circleMk_surjective

/-- The bundled projection $`\mathbb{R} \to S^1` is a covering map. -/
theorem isCoveringMap_circleMkMap : IsCoveringMap circleMkMap := by
  rw [coe_circleMkMap]
  exact isCoveringMap_circleMk

/-- The bundled projection $`\mathbb{R} \to S^1` is a quotient map. -/
theorem isQuotientMap_circleMkMap : Topology.IsQuotientMap circleMkMap := by
  rw [coe_circleMkMap]
  exact isQuotientMap_circleMk

/-- *Two lifts to $`\mathbb{R}` of the same map into the flat circle have the same displacements*:
on a preconnected space, two continuous $`f, g : X \to \mathbb{R}` with $`\pi \circ f = \pi \circ g`
differ by a constant integer, by uniqueness of lifts through the covering $`\pi`. -/
theorem sub_eq_sub_of_circleMk_comp_eq_circleMk_comp {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : circleMk ∘ f = circleMk ∘ g) (x y : X) : f y - f x = g y - g x := by
  obtain ⟨c, hc⟩ := circleMk_eq_circleMk_iff.1 (congrFun h x)
  have hfg : f = fun z ↦ g z + c := isCoveringMap_circleMk.eq_of_comp_eq hf
    (hg.add continuous_const) (h.trans (funext fun z ↦ (circleMk_add_intCast (g z) c).symm)) x hc
  rw [hfg]
  ring

/-! ### The flat circle is the unit circle -/

/-- *The flat circle is the unit circle*: $`S^1 = \mathbb{R} / \mathbb{Z}` is homeomorphic to the
unit circle {name}`Circle` of $`\mathbb{C}`, the image $`\pi t` of $`t \in \mathbb{R}` going to
$`\exp(2\pi i t)` ({forward}`TauCeti.FlatTorus.homeomorphCircle_circleMk`). It is the circle
coordinate of the lattice quotient ({name}`Module.Basis.orbitRelQuotientLatticeEquiv`) for the
standard basis of $`\mathbb{Z}`, followed by the homeomorphism {name}`AddCircle.homeomorphCircle` of
$`\mathbb{R} / \mathbb{Z}` with {name}`Circle`. -/
def homeomorphCircle : FlatTorus 1 ≃ₜ Circle :=
  ((latticeBasis 1).orbitRelQuotientLatticeEquiv.toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) UnitAddCircle)).trans (AddCircle.homeomorphCircle one_ne_zero)

/-- The homeomorphism $`S^1 \simeq_{t} \operatorname{Circle}` sends the image of {lean}`t` to
$`\exp(2\pi i t)`. -/
@[simp]
theorem homeomorphCircle_circleMk (t : ℝ) :
    homeomorphCircle (circleMk t) = Circle.exp (2 * Real.pi * t) := by
  rw [circleMk_def, mk_def]
  -- `homeomorphCircle` is a composite of three homeomorphisms, the first one stated on the orbit
  -- space `AddAction.orbitRel.Quotient (lattice 1) ℝ¹` that `FlatTorus 1` unfolds to. Unfolding
  -- `homeomorphCircle` by `rw` or `simp only` keeps the point typed in `FlatTorus 1`; the result
  -- is not type-correct at the `implicit` transparency of `rw`, so `Homeomorph.trans_apply` does
  -- not rewrite it. `change` restates the application at the orbit space.
  change ((latticeBasis 1).orbitRelQuotientLatticeEquiv.toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) UnitAddCircle)).trans (AddCircle.homeomorphCircle one_ne_zero)
    (_root_.Quotient.mk _ (EuclideanSpace.single 0 t)) = _
  simp [ContinuousAddEquiv.toHomeomorph_eq_ofClass,
    Module.Basis.orbitRelQuotientLatticeEquiv_apply_mk, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]

/-- The inverse of the homeomorphism $`S^1 \simeq_{t} \operatorname{Circle}` sends $`\exp(2\pi i t)`
to the image of {lean}`t`. -/
@[simp]
theorem homeomorphCircle_symm_exp (t : ℝ) :
    homeomorphCircle.symm (Circle.exp (2 * Real.pi * t)) = circleMk t := by
  rw [Homeomorph.symm_apply_eq, homeomorphCircle_circleMk]

end TauCeti.FlatTorus
