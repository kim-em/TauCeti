/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.CiarletElement
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Nodes
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrange finite element

The Lagrange element of degree $`k` on a simplex $`K` with vertices $`v_0, \ldots, v_d` in
{forward_lean}`EuclideanSpace ℝ ι` is the finite element in the sense of Ciarlet whose shape
functions are the polynomial functions of total degree at most $`k` and whose degrees of freedom are
the evaluations at the Lagrange nodes $`a_{\alpha} = \sum_i \frac{\alpha_i}{k} v_i`, for the
multi-indices $`\alpha` of length $`d + 1` and sum $`k`.

The results below assume that $`K` spans {forward_lean}`EuclideanSpace ℝ ι`, which holds for every
$`d`-simplex in {forward_lean}`EuclideanSpace ℝ (Fin d)` ({name}`Affine.Simplex.affineSpan_eq_top`).
The Lagrange basis function of the node $`a_{\alpha}` is, in the barycentric coordinates
$`\lambda_i` of $`K`,
$`\theta_{\alpha} = \prod_i \prod_{0 \le j < \alpha_i} \frac{k \lambda_i - j}{\alpha_i - j}`. It is
a polynomial function of degree at most $`k`, equal to $`1` at $`a_{\alpha}` and to $`0` at every
other node: at the node $`a_{\beta}` the factor $`j = \beta_i` vanishes as soon as
$`\beta_i < \alpha_i`, and two distinct multi-indices of the same degree always differ in this way
at some entry. The number of nodes $`\binom{k + d}{d}` is the dimension of the shape functions, so
the element is unisolvent for every degree $`k`, including $`k = 0`, where the single node is the
origin and the shape functions are the constants.

Moreover $`\theta_{\alpha}` vanishes wherever $`\lambda_i = 0` for an $`i` with $`\alpha_i \ne 0`.
Writing a shape function in this basis shows that a shape function vanishing at the nodes whose
multi-index vanishes outside a face vanishes on the whole affine span of that face. For $`0 < k`
these are exactly the nodes lying on that face
({name}`Affine.Simplex.node_mem_closedInterior_face_iff`), which is what makes the Lagrange elements
of positive degree on adjacent cells of a conforming mesh glue into continuous functions. At
$`k = 0` the single multi-index vanishes outside every face, but its node is the origin, so the
hypothesis is not a geometric condition on the face; it then forces the shape function to vanish.

For positive degree, Lagrange interpolation commutes with injective affine maps of a
finite-dimensional {forward_lean}`EuclideanSpace ℝ ι`: the nodes of the image simplex are the images
of the nodes ({name}`Affine.Simplex.node_map`), and polynomial functions of degree at most $`k` are
preserved and reflected by precomposition with an injective affine self-map
({name}`TauCeti.comp_affineMap_mem_polynomialsDegLE_iff_of_injective`). This is the affine
equivalence that transfers interpolation estimates from a reference simplex to every simplex. At
degree zero the single node is the origin for every simplex and the statement fails, for instance
for a translation.

## Main definitions

* {forward_lean}`Affine.Simplex.lagrangeElement K k`: the Lagrange element of degree $`k` on $`K`.
* {forward_lean}`Affine.Simplex.IsLagrangeInterpolant K k f q`: $`q` is a polynomial function of
  degree at most $`k` agreeing with $`f` at the nodes of degree $`k` of $`K`.
* {forward}`Affine.Simplex.lagrangeBasis`: the Lagrange basis function $`\theta_{\alpha}` above, of
  degree $`k` on a simplex $`K` whose vertices span the space.

## Main results

* {forward}`Affine.Simplex.isUnisolvent_lagrangeElement`: the Lagrange element on a spanning simplex
  is unisolvent, for every degree.
* {forward}`Affine.Simplex.coe_shapeFunction_lagrangeElement`: its nodal basis is
  $`\theta_{\alpha}`.
* {forward}`Affine.Simplex.existsUnique_isLagrangeInterpolant`: every function has exactly one
  Lagrange interpolant of degree $`k`, namely $`\sum_{\alpha} f(a_{\alpha}) \theta_{\alpha}`.
* {forward}`Affine.Simplex.eqOn_zero_of_face`: a polynomial function of degree at most $`k`
  vanishing at the nodes whose multi-index vanishes outside a face vanishes on the affine span of
  that face; for $`0 < k` these are the nodes lying on that face.
* {forward}`Affine.Simplex.isLagrangeInterpolant_map_iff`: for $`0 < k` and an injective affine map
  $`A`, $`q` interpolates $`f` on {name}`Affine.Simplex.map` of $`K` along $`A` (injective by hA)
  iff $`q \circ A` interpolates $`f \circ A` on $`K`.

## References

* A. Ern and J.-L. Guermond, _Finite Elements I: Approximation and Interpolation_, Springer,
  2021: Proposition 7.12 (unisolvence) and Lemma 7.13 (face unisolvence).
* S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Springer, 2008: Section 3.1 and Lemma 3.1.10; Section 3.4 and (3.4.4) (affine equivalence of
  Lagrange interpolation).
* P. G. Ciarlet, _The Finite Element Method for Elliptic Problems_, North-Holland, 1978,
  Section 2.2, where the Lagrange basis functions of the degree-$`k` simplex are written as
  products of affine functions of the barycentric coordinates.
-/

public section

noncomputable section

open Finset Module TauCeti

namespace Affine.Simplex

variable {ι : Type*} {d k : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

section Element

/-- The Lagrange element of degree {lean}`k` on the simplex {lean}`K`: the shape functions are the
polynomial functions of total degree at most {lean}`k`, and the degrees of freedom are the
evaluations at the Lagrange nodes of degree {lean}`k`, defined on all functions. -/
def lagrangeElement (k : ℕ) :
    CiarletElement ℝ (EuclideanSpace ℝ ι → ℝ) (LatticeIndex d k) where
  P := polynomialsDegLE ι k
  D := ⊤
  P_le_D := le_top
  dof α := (LinearMap.proj (K.node k α)).comp (⊤ : Submodule ℝ (EuclideanSpace ℝ ι → ℝ)).subtype

@[simp]
theorem lagrangeElement_P : (K.lagrangeElement k).P = polynomialsDegLE ι k :=
  (rfl)

@[simp]
theorem lagrangeElement_D : (K.lagrangeElement k).D = ⊤ :=
  (rfl)

/-- The degrees of freedom of the Lagrange element are the evaluations at the nodes. -/
@[simp]
theorem lagrangeElement_dof_apply (α : LatticeIndex d k) (f : (K.lagrangeElement k).D) :
    (K.lagrangeElement k).dof α f = (f : EuclideanSpace ℝ ι → ℝ) (K.node k α) :=
  (rfl)

/-- {lean}`q` is a Lagrange interpolant of degree {lean}`k` of {lean}`f` on {lean}`K`: a polynomial
function of total degree at most {lean}`k` that agrees with {lean}`f` at the Lagrange nodes of
degree {lean}`k`. -/
def IsLagrangeInterpolant (k : ℕ) (f q : EuclideanSpace ℝ ι → ℝ) : Prop :=
  q ∈ polynomialsDegLE ι k ∧ ∀ α : LatticeIndex d k, q (K.node k α) = f (K.node k α)

theorem isLagrangeInterpolant_iff {f q : EuclideanSpace ℝ ι → ℝ} :
    K.IsLagrangeInterpolant k f q ↔
      q ∈ polynomialsDegLE ι k ∧ ∀ α : LatticeIndex d k, q (K.node k α) = f (K.node k α) :=
  Iff.rfl

end Element

section Basis

variable (hK : affineSpan ℝ (Set.range K.points) = ⊤)

/-- The Lagrange basis function of the node indexed by {lean}`α`: in the barycentric coordinates
$`\lambda_i` of {lean}`K`,
$`\theta_{\alpha} = \prod_i \prod_{0 \le j < \alpha_i} \frac{k \lambda_i - j}{\alpha_i - j}`. It is
a polynomial function of degree at most {lean}`k`
({forward}`Affine.Simplex.lagrangeBasis_mem_polynomialsDegLE`), equal to $`1` at the node {lean}`α`
and to $`0` at the other nodes ({forward}`Affine.Simplex.lagrangeBasis_node`). -/
def lagrangeBasis (k : ℕ) (α : LatticeIndex d k) : EuclideanSpace ℝ ι → ℝ :=
  fun x ↦ ∏ i, ∏ j ∈ range (α.val i),
    ((k : ℝ) * (K.affineBasis hK).coord i x - j) / ((α.val i : ℝ) - j)

theorem lagrangeBasis_apply (α : LatticeIndex d k) (x : EuclideanSpace ℝ ι) :
    K.lagrangeBasis hK k α x = ∏ i, ∏ j ∈ range (α.val i),
      ((k : ℝ) * (K.affineBasis hK).coord i x - j) / ((α.val i : ℝ) - j) :=
  (rfl)

/-- A Lagrange basis function of degree {lean}`k` is a polynomial function of degree at most
{lean}`k`. -/
theorem lagrangeBasis_mem_polynomialsDegLE [Finite ι] (α : LatticeIndex d k) :
    K.lagrangeBasis hK k α ∈ polynomialsDegLE ι k := by
  -- Each factor is an affine function of `x`, hence of degree at most one.
  have hfac (i : Fin (d + 1)) (j : ℕ) :
      (fun x ↦ ((k : ℝ) * (K.affineBasis hK).coord i x - j) / ((α.val i : ℝ) - j)) ∈
        polynomialsDegLE ι 1 := by
    have hf : (fun x ↦ ((k : ℝ) * (K.affineBasis hK).coord i x - j) / ((α.val i : ℝ) - j)) =
        ((α.val i : ℝ) - j)⁻¹ •
          ((k : ℝ) • ⇑((K.affineBasis hK).coord i) - fun _ ↦ (j : ℝ)) := by
      ext x
      simp [div_eq_inv_mul]
    rw [hf]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _
      ((K.affineBasis hK).coord i).coe_mem_polynomialsDegLE) (const_mem_polynomialsDegLE ι 1 _))
  have hprod := finset_prod_mem_polynomialsDegLE univ fun i _ ↦
    finset_prod_mem_polynomialsDegLE (range (α.val i)) fun j _ ↦ hfac i j
  simp only [sum_const, card_range, smul_eq_mul, mul_one, α.sum_eq] at hprod
  convert hprod using 1
  ext x
  simp [lagrangeBasis_apply, Finset.prod_apply]

/-- The Lagrange basis function of a node equals $`1` at that node. -/
@[simp]
theorem lagrangeBasis_node_self (α : LatticeIndex d k) :
    K.lagrangeBasis hK k α (K.node k α) = 1 := by
  rw [lagrangeBasis_apply]
  rcases k.eq_zero_or_pos with rfl | hk
  · -- At degree zero every entry of `α` vanishes and the product is empty.
    simp [fun i ↦ Nat.le_zero.mp (α.entry_le i)]
  refine prod_eq_one fun i _ ↦ prod_eq_one fun j hj ↦ ?_
  have hj' : (j : ℝ) < α.val i := by exact_mod_cast mem_range.mp hj
  rw [K.coord_affineBasis_node hK hk, mul_div_cancel₀ _ (by positivity),
    div_self (sub_ne_zero.mpr hj'.ne')]

/-- The Lagrange basis function of a node vanishes at every other node. -/
theorem lagrangeBasis_node_of_ne {α β : LatticeIndex d k} (h : β ≠ α) :
    K.lagrangeBasis hK k α (K.node k β) = 0 := by
  obtain ⟨i, hi⟩ := LatticeIndex.exists_lt_of_ne h
  have hk : 0 < k := (Nat.zero_le _).trans_lt (hi.trans_le (α.entry_le i))
  rw [lagrangeBasis_apply]
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_range.mpr hi) ?_)
  rw [K.coord_affineBasis_node hK hk, mul_div_cancel₀ _ (by positivity), sub_self, zero_div]

/-- The values of the Lagrange basis function of {lean}`α` at the nodes are those of the indicator
of {lean}`α`. -/
theorem lagrangeBasis_node [DecidableEq (LatticeIndex d k)] (α β : LatticeIndex d k) :
    K.lagrangeBasis hK k α (K.node k β) = (Pi.single α (1 : ℝ) : LatticeIndex d k → ℝ) β := by
  rcases eq_or_ne β α with rfl | h
  · simp
  · simp [K.lagrangeBasis_node_of_ne hK h, h]

/-- The Lagrange basis function of {lean}`α` vanishes wherever the barycentric coordinate
$`\lambda_i` vanishes for an index {lean}`i` with $`\alpha_i \ne 0`. -/
theorem lagrangeBasis_eq_zero_of_coord_eq_zero {α : LatticeIndex d k} {i : Fin (d + 1)}
    (hα : α.val i ≠ 0) {x : EuclideanSpace ℝ ι} (hx : (K.affineBasis hK).coord i x = 0) :
    K.lagrangeBasis hK k α x = 0 := by
  rw [lagrangeBasis_apply]
  exact prod_eq_zero (mem_univ i)
    (prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hα)) (by simp [hx]))

/-- On the closed simplex every Lagrange basis function of degree {lean}`k` is bounded by $`k^k` in
absolute value: each of its {lean}`k` factors $`\frac{k \lambda_i - j}{\alpha_i - j}` lies in
$`[-k, k]`, because the barycentric coordinates $`\lambda_i` lie in $`[0, 1]`. -/
theorem abs_lagrangeBasis_le (α : LatticeIndex d k) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ K.closedInterior) : |K.lagrangeBasis hK k α x| ≤ (k : ℝ) ^ k := by
  have hc (i : Fin (d + 1)) : (K.affineBasis hK).coord i x ∈ Set.Icc (0 : ℝ) 1 := by
    refine (K.affineCombination_mem_closedInterior_iff
      ((K.affineBasis hK).sum_coord_apply_eq_one x)).1 ?_ i
    rwa [← K.coe_affineBasis hK, (K.affineBasis hK).affineCombination_coord_eq_self]
  rw [lagrangeBasis_apply, abs_prod]
  calc ∏ i, |∏ j ∈ range (α.val i),
        ((k : ℝ) * (K.affineBasis hK).coord i x - j) / ((α.val i : ℝ) - j)|
      ≤ ∏ i, ∏ _j ∈ range (α.val i), (k : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_prod]
        refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
        have hj' : (j : ℝ) + 1 ≤ α.val i := by exact_mod_cast mem_range.mp hj
        have hαk : (α.val i : ℝ) ≤ k := by exact_mod_cast α.entry_le i
        obtain ⟨h₀, h₁⟩ := hc i
        rw [abs_div, abs_of_pos (a := (α.val i : ℝ) - j) (by linarith), div_le_iff₀ (by linarith),
          abs_le]
        constructor <;> nlinarith [j.cast_nonneg (α := ℝ)]
    _ = (k : ℝ) ^ k := by simp [prod_pow_eq_pow_sum, α.sum_eq]

/-- A combination of Lagrange basis functions of degree {lean}`k` is a polynomial function of degree
at most {lean}`k`. -/
theorem sum_smul_lagrangeBasis_mem_polynomialsDegLE [Finite ι] (c : LatticeIndex d k → ℝ) :
    ∑ α, c α • K.lagrangeBasis hK k α ∈ polynomialsDegLE ι k :=
  sum_mem fun α _ ↦ Submodule.smul_mem _ _ (K.lagrangeBasis_mem_polynomialsDegLE hK α)

/-- The combination $`\sum_{\alpha} c_{\alpha} \theta_{\alpha}` of the Lagrange basis functions
takes the value $`c_{\beta}` at the node $`a_{\beta}`. -/
theorem sum_smul_lagrangeBasis_node (c : LatticeIndex d k → ℝ) (β : LatticeIndex d k) :
    (∑ α, c α • K.lagrangeBasis hK k α) (K.node k β) = c β := by
  rw [Finset.sum_apply, Finset.sum_eq_single β (fun α _ hα ↦ by
    simp [K.lagrangeBasis_node_of_ne hK hα.symm]) (by simp)]
  simp

/-- The combination $`\sum_{\alpha} f(a_{\alpha}) \theta_{\alpha}` of the Lagrange basis functions
is a Lagrange interpolant of {lean}`f`. -/
theorem isLagrangeInterpolant_sum_smul_lagrangeBasis [Finite ι] (f : EuclideanSpace ℝ ι → ℝ) :
    K.IsLagrangeInterpolant k f (∑ α, f (K.node k α) • K.lagrangeBasis hK k α) :=
  ⟨K.sum_smul_lagrangeBasis_mem_polynomialsDegLE hK _, K.sum_smul_lagrangeBasis_node hK _⟩

include hK in
/-- *Unisolvence of the Lagrange element*: on a simplex spanning {lean}`EuclideanSpace ℝ ι`, a
polynomial function of degree at most {lean}`k` is determined by its values at the Lagrange nodes of
degree {lean}`k`, and these values can be prescribed arbitrarily. This holds for every degree
{lean}`k`. -/
theorem isUnisolvent_lagrangeElement [Finite ι] : (K.lagrangeElement k).IsUnisolvent := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (K.lagrangeElement k).P := by
    rw [lagrangeElement_P]
    infer_instance
  rw [CiarletElement.isUnisolvent_iff_surjective]
  refine ⟨?_, fun c ↦ ⟨⟨_, K.sum_smul_lagrangeBasis_mem_polynomialsDegLE hK c⟩,
    funext fun β ↦ by simpa using K.sum_smul_lagrangeBasis_node hK c β⟩⟩
  have hd := (K.affineBasis hK).card_eq_finrank_add_one
  rw [Fintype.card_fin, finrank_euclideanSpace, Nat.add_right_cancel_iff] at hd
  rw [LatticeIndex.card, lagrangeElement_P, finrank_polynomialsDegLE, hd]

/-- The nodal basis of the Lagrange element on a spanning simplex consists of the Lagrange basis
functions. -/
@[simp]
theorem coe_shapeFunction_lagrangeElement [Finite ι] (h : (K.lagrangeElement k).IsUnisolvent)
    (α : LatticeIndex d k) :
    ((K.lagrangeElement k).shapeFunction h α : EuclideanSpace ℝ ι → ℝ) =
      K.lagrangeBasis hK k α := by
  classical
  have hθ : (K.lagrangeElement k).shapeFunction h α =
      ⟨_, K.lagrangeBasis_mem_polynomialsDegLE hK α⟩ :=
    (CiarletElement.shapeFunction_eq_iff h α _).mpr fun β ↦ by
      simpa using K.lagrangeBasis_node hK α β
  rw [hθ]

include hK in
/-- Two polynomial functions of degree at most {lean}`k` that agree at the Lagrange nodes of degree
{lean}`k` of a spanning simplex are equal. -/
theorem eq_of_forall_node_eq [Finite ι] {p q : EuclideanSpace ℝ ι → ℝ}
    (hp : p ∈ polynomialsDegLE ι k) (hq : q ∈ polynomialsDegLE ι k)
    (h : ∀ α : LatticeIndex d k, p (K.node k α) = q (K.node k α)) : p = q := by
  have hpq := ((CiarletElement.isUnisolvent_iff_bijective _).mp
    (K.isUnisolvent_lagrangeElement (k := k) hK)).injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩)
    (funext fun α ↦ by simpa using h α)
  exact congrArg Subtype.val hpq

include hK in
/-- *Existence and uniqueness of the Lagrange interpolant*: on a spanning simplex, every function
{lean}`f` has exactly one Lagrange interpolant of degree {lean}`k`, for every degree {lean}`k`. -/
theorem existsUnique_isLagrangeInterpolant [Finite ι] (f : EuclideanSpace ℝ ι → ℝ) :
    ∃! q, K.IsLagrangeInterpolant k f q :=
  ⟨_, K.isLagrangeInterpolant_sum_smul_lagrangeBasis hK f, fun q hq ↦
    K.eq_of_forall_node_eq hK hq.1 (K.sum_smul_lagrangeBasis_mem_polynomialsDegLE hK _)
      fun α ↦ by rw [hq.2, K.sum_smul_lagrangeBasis_node]⟩

variable {K} in
/-- Every Lagrange interpolant of {lean}`f` on a spanning simplex is
$`\sum_{\alpha} f(a_{\alpha}) \theta_{\alpha}`. -/
theorem IsLagrangeInterpolant.eq_sum_smul_lagrangeBasis [Finite ι] {f q : EuclideanSpace ℝ ι → ℝ}
    (hq : K.IsLagrangeInterpolant k f q) :
    q = ∑ α, f (K.node k α) • K.lagrangeBasis hK k α :=
  (K.existsUnique_isLagrangeInterpolant hK f).unique hq
    (K.isLagrangeInterpolant_sum_smul_lagrangeBasis hK f)

/-- A polynomial function of degree at most {lean}`k` is the combination
$`\sum_{\alpha} q(a_{\alpha}) \theta_{\alpha}` of the Lagrange basis functions. -/
theorem sum_smul_lagrangeBasis_eq [Finite ι] {q : EuclideanSpace ℝ ι → ℝ}
    (hq : q ∈ polynomialsDegLE ι k) : ∑ α, q (K.node k α) • K.lagrangeBasis hK k α = q :=
  (IsLagrangeInterpolant.eq_sum_smul_lagrangeBasis hK ⟨hq, fun _ ↦ rfl⟩).symm

include hK in
/-- *Face unisolvence*: a polynomial function of degree at most {lean}`k` that vanishes at the
Lagrange nodes of degree {lean}`k` whose multi-index vanishes outside a face of a spanning simplex
vanishes on the whole affine span of that face. For $`0 < k` these are exactly the nodes lying on
the face ({name}`Affine.Simplex.node_mem_closedInterior_face_iff`); at $`k = 0` the hypothesis
covers the single node, the origin, whatever the face. -/
theorem eqOn_zero_of_face [Finite ι] {q : EuclideanSpace ℝ ι → ℝ} (hq : q ∈ polynomialsDegLE ι k)
    {fs : Finset (Fin (d + 1))} {m : ℕ} (h : #fs = m + 1)
    (hnode : ∀ α : LatticeIndex d k, (∀ i ∉ fs, α.val i = 0) → q (K.node k α) = 0) :
    Set.EqOn q 0 (affineSpan ℝ (Set.range (K.face h).points)) := by
  intro x hx
  rw [SetLike.mem_coe, K.mem_affineSpan_face_iff hK h] at hx
  rw [← K.sum_smul_lagrangeBasis_eq hK hq, Finset.sum_apply, Pi.zero_apply]
  refine sum_eq_zero fun α _ ↦ ?_
  by_cases hα : ∀ i ∉ fs, α.val i = 0
  · simp [hnode α hα]
  · obtain ⟨i, hi, hαi⟩ : ∃ i ∉ fs, α.val i ≠ 0 := by simpa using hα
    simp [K.lagrangeBasis_eq_zero_of_coord_eq_zero hK hαi (hx i hi)]

include hK in
/-- At positive degree, two polynomial functions of degree at most {lean}`k` agreeing at all nodes
in the convex hull of a subset of the vertices of a spanning simplex agree on that hull. -/
theorem eqOn_convexHull_of_eqOn_nodes [Finite ι] (hk : 0 < k)
    {p q : EuclideanSpace ℝ ι → ℝ} (hp : p ∈ polynomialsDegLE ι k)
    (hq : q ∈ polynomialsDegLE ι k) {t : Set (EuclideanSpace ℝ ι)}
    (ht : t ⊆ Set.range K.points)
    (heq : Set.EqOn p q (Set.range (K.node k) ∩ convexHull ℝ t)) :
    Set.EqOn p q (convexHull ℝ t) := by
  rcases t.eq_empty_or_nonempty with rfl | ht'
  · simp
  obtain ⟨fs, m, hm, hfs⟩ := K.exists_face_range_points ht' ht
  have hhull : convexHull ℝ t = (K.face hm).closedInterior := by
    rw [← hfs, convexHull_eq_closedInterior]
  have hz := K.eqOn_zero_of_face hK (sub_mem hp hq) hm fun α hα ↦ by
    have hx := (K.node_mem_closedInterior_face_iff hk α hm).mpr hα
    simp only [Pi.sub_apply, sub_eq_zero]
    exact heq ⟨Set.mem_range_self α, hhull.symm ▸ hx⟩
  intro x hx
  have h := hz (closedInterior_subset_affineSpan (hhull ▸ hx))
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] using h

end Basis

section AffineEquivalence

/-- *Affine equivalence of Lagrange interpolation*: for a positive degree {lean}`k` and an injective
affine map {lean}`A` of {lean}`EuclideanSpace ℝ ι` with {lean}`ι` finite, {lean}`q` is a Lagrange
interpolant of degree {lean}`k` of {lean}`f` on the image simplex {lean}`K.map A hA` iff
$`q \circ A` is a Lagrange interpolant of degree {lean}`k` of $`f \circ A` on {lean}`K`. -/
theorem isLagrangeInterpolant_map_iff [Finite ι] (hk : 0 < k)
    (A : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ ι) (hA : Function.Injective A)
    (f q : EuclideanSpace ℝ ι → ℝ) :
    (K.map A hA).IsLagrangeInterpolant k f q ↔ K.IsLagrangeInterpolant k (f ∘ A) (q ∘ A) := by
  simp only [isLagrangeInterpolant_iff, K.node_map hk, Function.comp_apply,
    comp_affineMap_mem_polynomialsDegLE_iff_of_injective hA]

end AffineEquivalence

end Affine.Simplex
