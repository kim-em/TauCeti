/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Diagonal
public import TauCeti.Geometry.Symplectic.BottSamelson.FixedMoment
import scripts.DocRoles

set_option doc.verso true

/-!
# The moment map of the word $`121` Bott–Samelson variety

Let $`P_0 = \operatorname{span}(e_0, e_1) \subseteq \mathbb{C}^3`
({forward}`TauCeti.BottSamelson.initialPlane`). The Bott–Samelson variety of the word $`121` in the
flag variety of $`\mathbb{C}^3` is the incidence variety

$`X = \{(L_1, P, L) \mid L_1 \subseteq P_0,\ L_1 \subseteq P,\ L \subseteq P\}`

of lines $`L_1, L` and planes $`P` of $`\mathbb{C}^3`, a smooth projective threefold. The torus
$`T = (S^1)^3` acts on $`\mathbb{C}^3` diagonally, preserves $`P_0`, and so acts on $`X`.
Identifying lines and planes with their orthogonal projectors $`\Pi_V`, that is with coadjoint
orbits of $`U(3)`, the moment map of this action for the weights $`a, b, c` of the
Kirillov–Kostant–Souriau forms of the three factors is the diagonal of the Hermitian matrix
$`a \Pi_{L_1} + b \Pi_P + c \Pi_L`:

$`\mu(L_1, P, L) = a \operatorname{diag}(\Pi_{L_1}) + b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)`

({forward}`TauCeti.BottSamelson.moment`, built on {name}`Submodule.projectorDiagonal`). This file
works with this map on triples of subspaces directly; no symplectic form enters the statements.

The torus-fixed points of $`X` are eight triples of coordinate subspaces, and their moment values
are the rows of {name}`TauCeti.BottSamelson.fixedMoment`; both facts are proved in
{module -checked}`TauCeti.Geometry.Symplectic.BottSamelson.FixedFlag`.

For nonnegative weights $`a, b, c`, every value of $`\mu` lies in the hexagon
{name}`TauCeti.BottSamelson.momentPolygon`, the convex hull of these eight values
({forward}`TauCeti.BottSamelson.moment_mem_convexHull`). The diagonal entries of a projector lie in
$`[0, 1]` and sum to its rank, which gives the trace and the first five bounds, and the third
diagonal entry of $`\Pi_{L_1}` vanishes because $`L_1 \subseteq P_0`, which gives $`z \le b + c`.
This is one inclusion of the description of the image of $`\mu` as the hexagon; the other one, that
every point of the hexagon is a moment value, is proved in
{module -checked}`TauCeti.Geometry.Symplectic.BottSamelson.Image`.

## Main definitions

* {forward}`TauCeti.BottSamelson.initialPlane`: the coordinate plane
  $`P_0 = \operatorname{span}(e_0, e_1)`.
* {forward}`TauCeti.BottSamelson.moment`: the weighted diagonal
  $`a \operatorname{diag}(\Pi_{L_1}) + b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)`.

## Main results

* {forward}`TauCeti.BottSamelson.sum_moment`: on $`X`, the coordinates of $`\mu` sum to
  $`a + 2b + c`.
* {forward}`TauCeti.BottSamelson.moment_mem_momentPolygon`,
  {forward}`TauCeti.BottSamelson.moment_mem_convexHull`: for nonnegative weights, every moment value
  lies in the hexagon, the convex hull of the eight fixed values.

## References

* L. Escobar, _Brick manifolds and toric varieties of brick polytopes_, Electron. J. Combin. 23
  (2016), §3.2 and §4.1 (Bott–Samelson varieties inside products of Grassmannians).
* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15;
  V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513 (the convexity theorem).
-/

public section

noncomputable section

namespace TauCeti.BottSamelson

open Module Set Submodule

/-! ### The weighted moment map -/

/-- The coordinate plane $`P_0 = \operatorname{span}(e_0, e_1)` of $`\mathbb{C}^3` containing the
first line of a point of the Bott–Samelson variety of the word $`121`. -/
def initialPlane : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  span ℂ {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}

/-- The plane $`P_0` is the coordinate subspace of the coordinates $`0` and $`1`. -/
theorem initialPlane_eq_span_image :
    initialPlane =
      span ℂ ((fun i ↦ EuclideanSpace.single i (1 : ℂ)) '' ({0, 1} : Set (Fin 3))) := by
  rw [initialPlane, image_pair]

/-- The diagonal of the projector onto $`P_0` is $`(1, 1, 0)`. -/
@[simp]
theorem projectorDiagonal_initialPlane : initialPlane.projectorDiagonal = ![1, 1, 0] := by
  rw [initialPlane_eq_span_image, projectorDiagonal_span_single]
  ext i
  fin_cases i <;> simp

@[simp]
theorem finrank_initialPlane : finrank ℂ initialPlane = 2 := by
  rw [initialPlane_eq_span_image, ← Finset.coe_pair, finrank_span_image_single]
  rfl

/-- A vector lies in $`P_0` exactly when its third coordinate vanishes. -/
@[simp]
theorem mem_initialPlane_iff {v : EuclideanSpace ℂ (Fin 3)} : v ∈ initialPlane ↔ v 2 = 0 := by
  rw [initialPlane, mem_span_pair]
  refine ⟨?_, fun h ↦ ⟨v 0, v 1, ?_⟩⟩
  · rintro ⟨x, y, rfl⟩
    simp
  · ext i
    fin_cases i <;> simp [h]

/-- The third diagonal entry of the projector onto a subspace of $`P_0` vanishes, since the third
basis vector is orthogonal to $`P_0`. -/
theorem projectorDiagonal_two_eq_zero_of_le_initialPlane
    {U : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (h : U ≤ initialPlane) :
    U.projectorDiagonal 2 = 0 := by
  refine (projectorDiagonal_eq_zero_iff _).2 (orthogonal_le h ?_)
  rw [← projectorDiagonal_eq_zero_iff, projectorDiagonal_initialPlane]
  simp

/-- The weighted moment map
$`\mu(L_1, P, L) = a \operatorname{diag}(\Pi_{L_1}) + b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)`
of the diagonal torus on triples of subspaces of $`\mathbb{C}^3`, the diagonal of the Hermitian
matrix $`a \Pi_{L_1} + b \Pi_P + c \Pi_L`. -/
def moment (a b c : ℝ) (L₁ P L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) : Fin 3 → ℝ :=
  a • L₁.projectorDiagonal + b • P.projectorDiagonal + c • L.projectorDiagonal

section Moment

variable (a b c : ℝ) (L₁ P L : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))

/-- The moment map as the weighted sum of the three projector diagonals, as functions. -/
theorem moment_def :
    moment a b c L₁ P L =
      a • L₁.projectorDiagonal + b • P.projectorDiagonal + c • L.projectorDiagonal := (rfl)

@[simp]
theorem moment_apply (i : Fin 3) :
    moment a b c L₁ P L i =
      a * L₁.projectorDiagonal i + b * P.projectorDiagonal i + c * L.projectorDiagonal i := (rfl)

/-- The moment map is additive in the weights. -/
theorem moment_add (a' b' c' : ℝ) :
    moment (a + a') (b + b') (c + c') L₁ P L = moment a b c L₁ P L + moment a' b' c' L₁ P L := by
  ext i
  simp only [moment_apply, Pi.add_apply]
  ring

/-- The moment map is homogeneous in the weights. -/
theorem moment_mul (r : ℝ) : moment (r * a) (r * b) (r * c) L₁ P L = r • moment a b c L₁ P L := by
  ext i
  simp only [moment_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- At the weight $`a = 0` the moment map forgets the first line: it is the moment map
$`b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)` of the flag $`(L, P)`. -/
@[simp]
theorem moment_zero_left :
    moment 0 b c L₁ P L = b • P.projectorDiagonal + c • L.projectorDiagonal := by
  simp [moment_def]

variable {L₁ P L}

/-- On triples of a line, a plane and a line, the coordinates of the moment map sum to
$`a + 2b + c`, the trace of $`a \Pi_{L_1} + b \Pi_P + c \Pi_L`. -/
theorem sum_moment (hL₁ : finrank ℂ L₁ = 1) (hP : finrank ℂ P = 2) (hL : finrank ℂ L = 1) :
    ∑ i, moment a b c L₁ P L i = a + 2 * b + c := by
  simp only [moment_apply, Finset.sum_add_distrib, ← Finset.mul_sum, sum_projectorDiagonal, hL₁,
    hP, hL]
  ring

end Moment

/-! ### The moment hexagon -/

/-- Every moment value of the Bott–Samelson variety of the word $`121` lies in the hexagon, for
nonnegative weights. The incidences $`L_1 \subseteq P` and $`L \subseteq P` are not needed. -/
theorem moment_mem_momentPolygon {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {L₁ P L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hL₁ : finrank ℂ L₁ = 1)
    (hP : finrank ℂ P = 2) (hL : finrank ℂ L = 1) (h : L₁ ≤ initialPlane) :
    moment a b c L₁ P L ∈ momentPolygon a b c := by
  have h₂ := projectorDiagonal_two_eq_zero_of_le_initialPlane h
  have hsum := sum_moment a b c hL₁ hP hL
  rw [Fin.sum_univ_three] at hsum
  have h0 := fun i ↦ L₁.projectorDiagonal_nonneg i
  have h1 := fun i ↦ P.projectorDiagonal_nonneg i
  have h2 := fun i ↦ L.projectorDiagonal_nonneg i
  have h3 := fun i ↦ L₁.projectorDiagonal_le_one i
  have h4 := fun i ↦ P.projectorDiagonal_le_one i
  have h5 := fun i ↦ L.projectorDiagonal_le_one i
  have hnn (i : Fin 3) : 0 ≤ moment a b c L₁ P L i := by
    simp only [moment_apply]
    have := h0 i; have := h1 i; have := h2 i; positivity
  refine mem_momentPolygon.2 ⟨hsum, hnn 0, hnn 1, hnn 2, ?_, ?_, ?_⟩ <;> simp only [moment_apply]
  · nlinarith [mul_le_mul_of_nonneg_left (h3 0) ha, mul_le_mul_of_nonneg_left (h4 0) hb,
      mul_le_mul_of_nonneg_left (h5 0) hc]
  · nlinarith [mul_le_mul_of_nonneg_left (h3 1) ha, mul_le_mul_of_nonneg_left (h4 1) hb,
      mul_le_mul_of_nonneg_left (h5 1) hc]
  · rw [h₂, mul_zero, zero_add]
    nlinarith [mul_le_mul_of_nonneg_left (h4 2) hb, mul_le_mul_of_nonneg_left (h5 2) hc]

/-- For nonnegative weights, every moment value of the Bott–Samelson variety of the word $`121`
lies in the convex hull of the eight rows of {name}`fixedMoment`. -/
theorem moment_mem_convexHull {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {L₁ P L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hL₁ : finrank ℂ L₁ = 1)
    (hP : finrank ℂ P = 2) (hL : finrank ℂ L = 1) (h : L₁ ≤ initialPlane) :
    moment a b c L₁ P L ∈ convexHull ℝ (range (fixedMoment a b c)) := by
  rw [convexHull_range_fixedMoment ha hb hc]
  exact moment_mem_momentPolygon ha hb hc hL₁ hP hL h

end TauCeti.BottSamelson
