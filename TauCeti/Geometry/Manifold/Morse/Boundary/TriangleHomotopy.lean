/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.TriangleBase
public import TauCeti.Geometry.Manifold.Morse.Boundary.DegreeOneHomotopy
import TauCeti.Data.Set.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod-two triangle homotopy of a composition of continuations

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
Morse–Smale pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them. Continuations
$`f_0 \rightsquigarrow f_1`, $`f_1 \rightsquigarrow f_2` and $`f_0 \rightsquigarrow f_2` along
fields $`V_{01}`, $`V_{12}` and $`V_{02}` on $`M \times \mathbb{R}` give mod-two continuation maps
$`F_{01}`, $`F_{12}` and $`F_{02}` ({name}`TauCeti.morseContinuationMap`). The composite
$`F_{12} \circ F_{01}` and the direct map $`F_{02}` are compared through a field $`W` on
$`M \times \mathbb{R}^2` over the ordered triangle $`0 \le v \le u \le 1`
({name}`TauCeti.triangleBase`). Its base component is the field $`(a(u), a(v))` of the
ordered-triangle base, with $`a(t) = C t (1 - t^2)`, and its three faces carry the three
continuations: the edge $`v = 0` carries $`V_{01}`, the edge $`u = 1` carries $`V_{12}`, and the
diagonal $`u = v` carries $`V_{02}`. The statements below use no relation between $`W` and the three
fields, so they take all four as independent fields. The vertices $`(p, (0, 0))`, $`(q, (1, 0))` and
$`(r, (1, 1))`, for critical points $`p` of $`f_0`, $`q` of $`f_1` and $`r` of $`f_2`, are critical
points of index $`\operatorname{ind}(p) + 2`, $`\operatorname{ind}(q) + 1` and
$`\operatorname{ind}(r)`.

*The triangle homotopy.* When the base component of $`W` is the field of the ordered-triangle base,
a trajectory of $`W` from $`(p, (0, 0))` to $`(r, (1, 1))` runs over a source-to-sink orbit of the
base, whose coordinates are two translates of one increasing orbit of the interval base; so $`u + v`
increases from $`0` to $`2` along it, and the trajectory is recorded by its point on the level
$`u + v = 1` of the triangle ({forward}`TauCeti.morseTriangleSlice`). These trajectories are rigid
up to translation when $`\operatorname{ind}(r) = \operatorname{ind}(p) + 1`, and the homotopy
$`H`, the map {name}`TauCeti.morseDegreeOneMap` of $`f_0` and $`f_2` applied to the slices
{forward}`TauCeti.morseTriangleSlice` of $`W`, of degree $`+1`, counts them modulo two. As for the
continuation map, the definitions take no hypothesis on $`W`; they are the trajectory counts only
when the slices are finite, which is expected for admissible fields under the transversality
condition, and is not proved here.

*The ends of the one-dimensional triangle trajectory spaces.* When
$`\operatorname{ind}(r) = \operatorname{ind}(p)`, the trajectories of $`W` from $`(p, (0, 0))` to
$`(r, (1, 1))` are expected to form a one-dimensional space with four kinds of ends:

* breaking at the source ({name}`TauCeti.morseSourceBrokenDegreeOneSet` of the triangle slices): a
  trajectory of $`X_0` from $`p` to a critical point $`p'` of index $`\operatorname{ind}(p) - 1`,
  followed by a triangle trajectory from $`p'` to $`r`;
* breaking at the target ({name}`TauCeti.morseTargetBrokenDegreeOneSet` of the triangle slices): a
  triangle trajectory from $`p` to a critical point $`r'` of index $`\operatorname{ind}(p) + 1`,
  followed by a trajectory of $`X_2` from $`r'` to $`r`;
* breaking at the corner $`(1, 0)` ({forward}`TauCeti.morseCornerBrokenTriangleSet`), the limit of
  the base orbits whose orbit parameter tends to $`\infty`: a continuation trajectory of $`V_{01}`
  from $`(p, 0)` to $`(q', 1)` followed by one of $`V_{12}` from $`(q', 0)` to $`(r, 1)`;
* the diagonal, the base orbit of orbit parameter $`0`: a continuation trajectory of $`V_{02}` from
  $`(p, 0)` to $`(r, 1)`.

When the slices are finite, these four sets count the $`r`-coefficients of $`H \circ \partial_0`,
$`\partial_2 \circ H`, $`F_{12} \circ F_{01}` and $`F_{02}` applied to $`p`. So the triangle
identity $`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} + F_{02}` holds exactly
when, between any two critical points of equal index, the four kinds of ends are evenly many in
total ({forward}`TauCeti.morseBoundary_comp_morseDegreeOneMap_morseTriangleSlice_add_eq_iff`). This
is the algebraic half of the composition theorem for continuation maps; the geometric half, that
these four sets are the ends of compact one-dimensional manifolds with boundary, needs the
compactification and gluing of the triangle trajectory spaces and is not proved here.

*The chain homotopy.* When $`F_{01}` and $`F_{12}` are chain maps and the triangle identity holds,
$`F_{02}` is a chain map as well ({name}`LinearMap.comp_eq_comp_of_comp_add_comp_eq_add`), and the
graded homotopy ({name}`TauCeti.morseDegreeOneMapAt`) is a chain homotopy from the composite
continuation morphism to the direct one ({forward}`TauCeti.morseTriangleHomotopy`). By
{name}`Homotopy.homologyMap_eq`, the composite and the direct continuation then induce the same map
on mod-two Morse homology.

*Product fields.* The homotopy of a product field $`(X(x), Y(b))` on $`M \times \mathbb{R}^2`, for a
Morse–Smale pseudo-gradient $`X` adapted to $`f`, vanishes
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseDegreeOneMap_morseTriangleSlice_prodVectorField)}`morseDegreeOneMap_morseTriangleSlice_prodVectorField`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`): its trajectories project to
trajectories of $`X`, which lower the index. With the constant continuation field on the three
faces, whose continuation maps are the identity
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseContinuationMap_constantContinuationField`),
the triangle identity then reads $`0 = id \circ id + id`, which holds over {lean}`ZMod 2`.

## Main declarations

* {forward}`TauCeti.morseTriangleSlice`: the points on the level $`u + v = 1` of the triangle
  trajectories from $`(p, (0, 0))` to $`(r, (1, 1))`.
* {forward}`TauCeti.morseCornerBrokenTriangleSet`: the triangle trajectories broken at the corner.
* {forward}`TauCeti.morseContinuationMap_morseContinuationMap_single_apply`: the coefficients of
  $`F_{12} \circ F_{01}` count triangle trajectories broken at the corner modulo two.
* {forward}`TauCeti.morseBoundary_comp_morseDegreeOneMap_morseTriangleSlice_add_eq_iff`: the
  triangle identity holds exactly when the ends of the triangle trajectory spaces are evenly many.
* {forward}`TauCeti.morseTriangleHomotopy`: the chain homotopy from the composite continuation
  morphism to the direct one.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2, Lemma 4.3 (the composition of continuation maps is
  chain homotopic to the continuation map of the concatenated path).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open CategoryTheory Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section Definitions

variable {f₀ f₂ : M → ℝ}
  {W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z}

/-- The points on the level $`u + v = 1` of the ordered triangle $`0 \le v \le u \le 1` of the
trajectories of a vector field {lean}`W` on $`M \times \mathbb{R}^2` from $`(p, (0, 0))` to
$`(r, (1, 1))`: the points $`z = (x, (u, v))` with $`(u, v)` in the triangle and $`u + v = 1` such
that an integral curve of {lean}`W` through $`z` at time $`0` tends to $`(p, (0, 0))` at $`-\infty`
and to $`(r, (1, 1))` at $`+\infty`. When the base component of {lean}`W` is the field of the
ordered-triangle base, $`u + v` increases along every such trajectory, so it crosses this level
once. -/
def morseTriangleSlice
    (W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z)
    (p r : M) : Set (M × WithLp 2 (ℝ × ℝ)) :=
  {z | z.2 ∈ triangleBase ∧ z.2.fst + z.2.snd = 1 ∧
    ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧ γ 0 = z ∧
      Tendsto γ atBot (𝓝 (p, WithLp.toLp 2 (0, 0))) ∧
        Tendsto γ atTop (𝓝 (r, WithLp.toLp 2 (1, 1)))}

/-- Membership in the slice of the triangle trajectories. -/
@[simp]
theorem mem_morseTriangleSlice {p r : M} {z : M × WithLp 2 (ℝ × ℝ)} :
    z ∈ morseTriangleSlice W p r ↔
      z.2 ∈ triangleBase ∧ z.2.fst + z.2.snd = 1 ∧
        ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧ γ 0 = z ∧
          Tendsto γ atBot (𝓝 (p, WithLp.toLp 2 (0, 0))) ∧
            Tendsto γ atTop (𝓝 (r, WithLp.toLp 2 (1, 1))) :=
  Iff.rfl

end Definitions

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z}
  {V₀₁ V₁₂ V₀₂ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}

/-! ### Triangle trajectories broken at the corner -/

section Corner

variable (f₀ f₁ f₂ V₀₁ V₁₂) in
/-- The triangle trajectories from {lean}`p` to {lean}`r` broken at the corner $`(1, 0)` of the
triangle: triples $`(q', z_1, z_2)` of a critical point $`q'` of {lean}`f₁` whose Morse index equals
those of {lean}`p` and of {lean}`r`, a point $`z_1` on the middle level of the continuation
trajectories of {lean}`V₀₁` from $`(p, 0)` to $`(q', 1)`, and a point $`z_2` on the middle level of
those of {lean}`V₁₂` from $`(q', 0)` to $`(r, 1)`. -/
def morseCornerBrokenTriangleSet (p r : M) : Set (criticalPoints 𝓘(ℝ, E) f₁ × M × M) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₂ r ∧
    x.2.1 ∈ morseContinuationSlice V₀₁ p x.1 ∧ x.2.2 ∈ morseContinuationSlice V₁₂ x.1 r}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Membership in the set of triangle trajectories broken at the corner. -/
@[simp]
theorem mem_morseCornerBrokenTriangleSet {p r : M} {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M} :
    x ∈ morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₂ r ∧
          x.2.1 ∈ morseContinuationSlice V₀₁ p x.1 ∧ x.2.2 ∈ morseContinuationSlice V₁₂ x.1 r :=
  Iff.rfl

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

omit [FiniteDimensional ℝ E] [T2Space M] in
include hf₁ in
/-- *Finitely many triangle trajectories broken at the corner*, when the continuation slices of
{lean}`V₀₁` out of {lean}`p` and those of {lean}`V₁₂` into {lean}`r` between critical points of
equal index are finite. -/
theorem finite_morseCornerBrokenTriangleSet (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₂)
    (hV₀₁ : ∀ q' : criticalPoints 𝓘(ℝ, E) f₁,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q' →
        (morseContinuationSlice V₀₁ p q').Finite)
    (hV₁₂ : ∀ q' : criticalPoints 𝓘(ℝ, E) f₁,
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        (morseContinuationSlice V₁₂ q' r).Finite) :
    (morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r).Finite := by
  have := hf₁.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hV₀₁ hV₁₂

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- *$`F_{12} \circ F_{01}` counts triangle trajectories broken at the corner.* When they are
finitely many, the {lean}`r`-coefficient of the composite of the continuation maps along {lean}`V₀₁`
and {lean}`V₁₂` applied to {lean}`p` is the number of pairs of a continuation trajectory of
{lean}`V₀₁` from {lean}`p` and one of {lean}`V₁₂` into {lean}`r` through a common critical point of
{lean}`f₁`, modulo two. -/
theorem morseContinuationMap_morseContinuationMap_single_apply (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₂)
    (hfin : (morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r).Finite) :
    morseContinuationMap f₁ hf₂ V₁₂ (morseContinuationMap f₀ hf₁ V₀₁ (Finsupp.single p 1)) r =
      ((morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r).ncard : ZMod 2) := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  rw [morseContinuationMap_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _,
    morseCornerBrokenTriangleSet]
  -- Sort the broken trajectories by their intermediate critical point `q'`.
  refine (natCast_ncard_setOf_and_and_mem_and_mem
    (P := fun q' : criticalPoints 𝓘(ℝ, E) f₁ ↦
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q')
    (Q := fun q' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (A := (morseContinuationSlice V₀₁ p ·)) (B := (morseContinuationSlice V₁₂ · r))
    (fun q' hind ↦ ?_) (fun q' hind ↦ ?_) (fun _ ↦ morseContinuationCoeff_eq_ncard)
    (fun _ ↦ morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne) hfin).symm
  · rw [morseContinuationMap_single_apply, one_mul, morseContinuationCoeff_eq_ncard hind]
  · rw [morseContinuationMap_single_apply, one_mul,
      morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne hind]

end Corner

/-! ### The triangle identity and the chain homotopy -/

section Homotopy

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (h₁ : hX₁.IsMorseSmale)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

include h₀ hf₀ h₂ in
/-- *The triangle identity holds exactly when the ends of the triangle trajectory spaces come in
pairs.* When the triangle slices between critical points whose indices differ by one and the
continuation slices of {lean}`V₀₁` and {lean}`V₁₂` between critical points of equal index are
finite, the mod-two triangle homotopy $`H` satisfies
$`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} + F_{02}` exactly when, between any
critical point $`p` of {lean}`f₀` and any critical point $`r` of {lean}`f₂` of the same index, the
triangle trajectories broken at the source, at the target and at the corner, together with the
continuation trajectories of {lean}`V₀₂` along the diagonal, are evenly many in total. -/
theorem morseBoundary_comp_morseDegreeOneMap_morseTriangleSlice_add_eq_iff
    (hW : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 →
        (morseTriangleSlice W p r).Finite)
    (hV₀₁ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
        (morseContinuationSlice V₀₁ p q).Finite)
    (hV₁₂ : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        (morseContinuationSlice V₁₂ q r).Finite) :
    h₂.morseBoundary hf₂ ∘ₗ morseDegreeOneMap f₀ hf₂ (morseTriangleSlice W) +
        morseDegreeOneMap f₀ hf₂ (morseTriangleSlice W) ∘ₗ h₀.morseBoundary hf₀ =
      morseContinuationMap f₁ hf₂ V₁₂ ∘ₗ morseContinuationMap f₀ hf₁ V₀₁ +
        morseContinuationMap f₀ hf₂ V₀₂ ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
          Even ((morseSourceBrokenDegreeOneSet f₂ (morseTriangleSlice W) hX₀ p r).ncard +
            (morseTargetBrokenDegreeOneSet f₀ (morseTriangleSlice W) hX₂ p r).ncard +
              (morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r).ncard +
                (morseContinuationSlice V₀₂ p r).ncard) := by
  -- The corner and the diagonal count the further ends.
  rw [morseBoundary_comp_morseDegreeOneMap_add_eq_iff h₀ hf₀ h₂ hf₂ hW (N := fun p r ↦
    (morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r).ncard +
      (morseContinuationSlice V₀₂ p r).ncard) fun p r ↦ ?_]
  · simp only [add_assoc]
  rw [LinearMap.add_apply, LinearMap.comp_apply, add_apply,
    morseContinuationMap_morseContinuationMap_single_apply hf₁ hf₂ p r
      (finite_morseCornerBrokenTriangleSet hf₁ p r (hV₀₁ p) (hV₁₂ · r)),
    morseContinuationMap_single_apply, one_mul]
  split_ifs with hind
  · rw [morseContinuationCoeff_eq_ncard hind, Nat.cast_add]
  · -- Between critical points of different index there are no corner-broken trajectories.
    have hK : morseCornerBrokenTriangleSet f₀ f₁ f₂ V₀₁ V₁₂ p r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseCornerBrokenTriangleSet] at hx; omega)
    rw [hK, ncard_empty, Nat.cast_zero, zero_add,
      morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne hind]

/-- *The triangle homotopy.* When the continuation maps $`F_{01}` and $`F_{12}` commute with the
Morse boundaries and the mod-two triangle homotopy $`H` of {lean}`W` satisfies
$`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} + F_{02}`, the graded triangle
homotopy is a chain homotopy from the composite of the continuation morphisms of $`F_{01}` and
$`F_{12}` to the continuation morphism of $`F_{02}`. So the composite and the direct continuation
induce the same map on mod-two Morse homology ({name}`Homotopy.homologyMap_eq`). -/
noncomputable def morseTriangleHomotopy
    (hcomm₀₁ : h₁.morseBoundary hf₁ ∘ₗ morseContinuationMap f₀ hf₁ V₀₁ =
      morseContinuationMap f₀ hf₁ V₀₁ ∘ₗ h₀.morseBoundary hf₀)
    (hcomm₁₂ : h₂.morseBoundary hf₂ ∘ₗ morseContinuationMap f₁ hf₂ V₁₂ =
      morseContinuationMap f₁ hf₂ V₁₂ ∘ₗ h₁.morseBoundary hf₁)
    (hH : h₂.morseBoundary hf₂ ∘ₗ morseDegreeOneMap f₀ hf₂ (morseTriangleSlice W) +
        morseDegreeOneMap f₀ hf₂ (morseTriangleSlice W) ∘ₗ h₀.morseBoundary hf₀ =
      morseContinuationMap f₁ hf₂ V₁₂ ∘ₗ morseContinuationMap f₀ hf₁ V₀₁ +
        morseContinuationMap f₀ hf₂ V₀₂) :
    Homotopy
      (morseContinuationHom h₀ hf₀ h₁ hf₁ hcomm₀₁ ≫ morseContinuationHom h₁ hf₁ h₂ hf₂ hcomm₁₂)
      (morseContinuationHom h₀ hf₀ h₂ hf₂
        (LinearMap.comp_eq_comp_of_comp_add_comp_eq_add (h₀.morseBoundary_comp_morseBoundary hf₀)
          (h₂.morseBoundary_comp_morseBoundary hf₂)
          (LinearMap.comp_comp_eq_comp_comp_of_comp_eq hcomm₁₂.symm hcomm₀₁) hH)) :=
  morseDegreeOneHomotopy h₀ hf₀ h₂ hf₂ _
    (φAt := fun n ↦ morseContinuationMapAt f₁ hf₂ V₁₂ n ∘ₗ morseContinuationMapAt f₀ hf₁ V₀₁ n)
    (fun n ↦ by
      rw [HomologicalComplex.comp_f, morseContinuationHom_f, morseContinuationHom_f]
      exact (ModuleCat.ofHom_comp _ _).symm)
    (fun _ _ ↦ by
      rw [LinearMap.comp_apply, mapDomain_morseContinuationMapAt, mapDomain_morseContinuationMapAt,
        LinearMap.comp_apply])
    (LinearMap.comp_comp_eq_comp_comp_of_comp_eq hcomm₁₂.symm hcomm₀₁) hH

/-- The components of the triangle homotopy are the graded triangle homotopies. -/
@[simp]
theorem morseTriangleHomotopy_hom
    (hcomm₀₁ : h₁.morseBoundary hf₁ ∘ₗ morseContinuationMap f₀ hf₁ V₀₁ =
      morseContinuationMap f₀ hf₁ V₀₁ ∘ₗ h₀.morseBoundary hf₀)
    (hcomm₁₂ : h₂.morseBoundary hf₂ ∘ₗ morseContinuationMap f₁ hf₂ V₁₂ =
      morseContinuationMap f₁ hf₂ V₁₂ ∘ₗ h₁.morseBoundary hf₁)
    (hH : h₂.morseBoundary hf₂ ∘ₗ morseDegreeOneMap f₀ hf₂ (morseTriangleSlice W) +
        morseDegreeOneMap f₀ hf₂ (morseTriangleSlice W) ∘ₗ h₀.morseBoundary hf₀ =
      morseContinuationMap f₁ hf₂ V₁₂ ∘ₗ morseContinuationMap f₀ hf₁ V₀₁ +
        morseContinuationMap f₀ hf₂ V₀₂) (i j : ℕ) :
    (morseTriangleHomotopy h₀ hf₀ h₁ hf₁ h₂ hf₂ hcomm₀₁ hcomm₁₂ hH).hom i j =
      ModuleCat.ofHom (morseDegreeOneMapAt f₀ hf₂ (morseTriangleSlice W) i j) :=
  morseDegreeOneHomotopy_hom h₀ hf₀ h₂ hf₂ _ _ _ _ hH i j

end Homotopy

/-! ### Product fields -/

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

include h hf in
/-- *Product fields have no triangle trajectories raising the index.* Under the Morse–Smale
condition, for every field {lean}`Y` on $`\mathbb{R}^2`, the product field $`(X(x), Y(b))` on
$`M \times \mathbb{R}^2` has no trajectory from $`(p, (0, 0))` to $`(r, (1, 1))` when
$`\operatorname{ind}(p) < \operatorname{ind}(r)`: its space component is a trajectory of {lean}`X`
from {lean}`p` to {lean}`r`, which lowers the index. -/
theorem morseTriangleSlice_prodVectorField_eq_empty
    (Y : (b : WithLp 2 (ℝ × ℝ)) → TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) b) {p r : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p < manifoldMorseIndex 𝓘(ℝ, E) f r) :
    morseTriangleSlice (Manifold.prodVectorField X Y) p r = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, hγ, _, hp, hr⟩ ↦
    (h.manifoldMorseIndex_le_of_isMIntegralCurve_prodVectorField hf hγ hp hr).not_gt hind

include h hf in
/-- *The triangle homotopy of a product field vanishes.* Under the Morse–Smale condition, for every
field {lean}`Y` on $`\mathbb{R}^2`, the mod-two triangle homotopy of the product field
$`(X(x), Y(b))` on $`M \times \mathbb{R}^2` is zero. -/
@[simp]
theorem morseDegreeOneMap_morseTriangleSlice_prodVectorField
    (Y : (b : WithLp 2 (ℝ × ℝ)) → TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) b) :
    morseDegreeOneMap f hf (morseTriangleSlice (Manifold.prodVectorField X Y)) = 0 :=
  morseDegreeOneMap_eq_zero_of_slice_eq_empty hf fun _ _ hind ↦
    h.morseTriangleSlice_prodVectorField_eq_empty hf Y (by omega)

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti
