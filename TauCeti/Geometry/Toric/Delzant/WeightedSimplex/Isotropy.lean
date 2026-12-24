/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Isotropy
public import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted projective space $`\mathbb{P}(1, w_1, \ldots, w_n)` from the weighted simplex

Delzant's construction ({name}`TauCeti.Toric.delzantLevel`, {name}`TauCeti.Toric.facetTorusHom`),
applied to the weighted simplex $`\{y \mid 0 \le y(e(k)),\ \sum_k w(k)\, y(e(k)) \le a\}` of
{module}`TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic`, presented by the normals $`e(k)` and
$`-w` of $`\mathbb{Z}^{\kappa}` with support constants $`0` and $`-a`, takes place in
$`\mathbb{C}^{\operatorname{Option} \kappa}` with real coordinates $`z_o = q_o + i p_o`. This file
identifies its ingredients with those of the weighted projective space
$`\mathbb{P}(1, w_1, \ldots, w_n)`, the quotient of a weighted sphere by a weighted circle.

* *The level is a weighted sphere.* The zero level of the moment map of the kernel torus is
  $`|z_{\mathrm{none}}|^2 + \sum_k w(k)\, |z_k|^2 = 2a`
  ({forward}`TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff`). Indeed the real normals satisfy
  the single relation $`-w + \sum_k w(k)\, e(k) = 0`, so the moment map component along the relation
  $`(1, w)` is $`|z_{\mathrm{none}}|^2 / 2 + \sum_k w(k)\, |z_k|^2 / 2 - a`.
* *The kernel torus is the weighted circle.* An angle
  $`\theta \in (\mathbb{R} / 2\pi\mathbb{Z})^{\operatorname{Option} \kappa}` lies in the kernel of
  {name (full := TauCeti.Toric.facetTorusHom)}`facetTorusHom` exactly when
  $`\theta_{\operatorname{some} k} = w(k) \cdot \theta_{\mathrm{none}}` for every $`k`
  ({forward}`TauCeti.Toric.mem_ker_facetTorusHom_weightedSimplex_iff`): the kernel torus is the
  circle acting on $`\mathbb{C}^{\operatorname{Option} \kappa}` with the weights $`(1, w)`, by
  $`z_{\mathrm{none}} \mapsto e^{-i\varphi} z_{\mathrm{none}}` and
  $`z_k \mapsto e^{-i w k \varphi} z_k`.
* *Isotropy.* With positive labels $`m` on the facets, a point of the level of the labeled normals
  over the vertex $`(a / w(p))\, e(p)^*` of the weighted simplex has an isotropy group in the
  labeled kernel torus with $`(\prod m) \cdot w(p)` elements, the product over the labels of all
  facets but {forward_lean}`some p`
  ({forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`),
  and a point over the vertex $`0` one with $`\prod_k m(\operatorname{some} k)` elements
  ({forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_zero`).
  With unit labels these are the orders $`w(p)` of the orbifold points of
  $`\mathbb{P}(1, w_1, \ldots, w_n)` and the smooth point over $`0`: the isotropy groups are the
  structure groups that Lerman–Tolman attach to the vertices of a labeled polytope.

The convention is the one of
{name (scope := "TauCeti.Geometry.Toric.Delzant.Quotient.Basic")}`TauCeti.Toric.DelzantQuotient`:
the torus acts by $`z_o \mapsto e^{-i\theta_o} z_o` and the moment map is
$`\langle \mu(z), t \rangle = \sum_o t_o \left(|z_o|^2 / 2 + c_o\right)`.

## Main results

* {forward}`TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff`: the level is a weighted sphere.
* {forward}`TauCeti.Toric.mem_ker_facetTorusHom_weightedSimplex_iff`: the kernel torus is the circle
  with weights $`(1, w)`.
* {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_zero`,
  {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`:
  the orders of the isotropy groups over the vertices.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 1
  and 9 (weighted projective spaces as toric orbifolds).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (Delzant's construction).
-/

public section

noncomputable section

open Real Set

namespace TauCeti.Toric

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → ℕ} {a : ℝ}

/-! ### The level and the kernel torus -/

/-- *The level of the weighted simplex is a weighted sphere.* A point $`z = q + i p` of
$`\mathbb{C}^{\operatorname{Option} \kappa}` lies on the zero level of the moment map of the kernel
torus of the weighted simplex of size {lean}`a` exactly when
$`|z_{\mathrm{none}}|^2 + \sum_k w(k)\, |z_k|^2 = 2a`. -/
theorem mem_delzantLevel_weightedSimplex_iff
    {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)} :
    x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a) ↔
      x.1 none ^ 2 + x.2 none ^ 2 + ∑ k, (w k : ℝ) * (x.1 (some k) ^ 2 + x.2 (some k) ^ 2) =
        2 * a := by
  rw [mem_delzantLevel_iff_of_ker_eq_span_singleton (i := (Int.castAddHom ℝ).compLeft κ)
    (u := weightedSimplexNormal w) ker_linearCombination_weightedSimplexNormal]
  simp [Fintype.sum_option]

/-- *The kernel torus of the weighted simplex is the weighted circle.* An angle
$`\theta \in (\mathbb{R} / 2\pi\mathbb{Z})^{\operatorname{Option} \kappa}` lies in the kernel of
{name}`facetTorusHom` for the weighted simplex exactly when
$`\theta_{\operatorname{some} k} = w(k) \cdot \theta_{\mathrm{none}}` for every $`k`: it acts on
$`\mathbb{C}^{\operatorname{Option} \kappa}` by the circle with weights $`(1, w)`. -/
theorem mem_ker_facetTorusHom_weightedSimplex_iff {θ : Option κ → AddCircle (2 * π)} :
    θ ∈ (facetTorusHom ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (2 * π)).ker ↔
      ∀ k, θ (some k) = w k • θ none := by
  rw [mem_ker_facetTorusHom_iff_of_ker_eq_span_singleton ker_linearCombination_weightedSimplexNormal
    surjective_linearCombination_int_weightedSimplexNormal]
  constructor
  · rintro ⟨φ, rfl⟩ k
    simp
  · intro h
    exact ⟨θ none, funext fun o ↦ by cases o <;> simp [h]⟩

/-! ### Isotropy over the vertices -/

variable [Nonempty κ] (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ)) (ha : 0 < a)
  (hw : ∀ k, w k ≠ 0) (hprim : IsPrimitive fun k ↦ (w k : ℤ)) {m : Option κ → ℕ}
  (hm : ∀ o, m o ≠ 0)
include hi ha hw hprim hm

/-- *Isotropy over the vertex $`0`.* With positive labels {lean}`m` on the facets of the weighted
simplex, a point {lean}`x` of the level of the labeled normals lying over the vertex $`0`, that is
with $`|z_o|^2 / 2 + m(o)\, c(o) = 0` for every facet $`o`, has an isotropy group in the labeled
kernel torus with {lean}`∏ k, m (some k)` elements; with unit labels its isotropy is trivial. -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_zero
    {x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (fun o ↦ m o • weightedSimplexNormal w o)
      (fun o ↦ m o * simplexSupport a o)}
    (hx : ∀ o, ((x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).1 o ^ 2 +
      (x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).2 o ^ 2) / 2 +
        m o * simplexSupport a o = 0) :
    Nat.card ((facetTorusHom ((Int.castAddHom ℝ).compLeft κ)
        (fun o ↦ m o • weightedSimplexNormal w o) (2 * π)).ker ⊓
          AddAction.stabilizer (Option κ → AddCircle (2 * π)) x :
        AddSubgroup (Option κ → AddCircle (2 * π))) = ∏ k, m (some k) := by
  rw [(isRationalSimple_weightedSimplex ha hw hprim).natCard_ker_facetTorusHom_nsmul_inf_stabilizer
      (y := 0) hi hm (fun o ↦ (hx o).trans (by simp))
      ((mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).2 (Or.inl rfl)),
    card_quotient_labeledActiveLattice_weightedSimplex_zero ha.ne']

/-- *Isotropy over the vertex $`(a / w(p))\, e(p)^*`.* With positive labels {lean}`m` on the facets
of the weighted simplex, a point {lean}`x` of the level of the labeled normals lying over the vertex
$`y = (a / w(p))\, e(p)^*`, that is with $`|z_o|^2 / 2 + m(o)\, c(o) = y(m(o)\, u(o))` for every
facet $`o`, has an isotropy group in the labeled kernel torus with $`(\prod m) \cdot w(p)` elements,
the product over the labels of all facets but {lean}`some p`. With unit labels it has {lean}`w p`
elements: the orbifold points of $`\mathbb{P}(1, w_1, \ldots, w_n)` over this vertex have isotropy
of order {lean}`w p`. -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj (p : κ)
    {x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (fun o ↦ m o • weightedSimplexNormal w o)
      (fun o ↦ m o * simplexSupport a o)}
    (hx : ∀ o, ((x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).1 o ^ 2 +
      (x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).2 o ^ 2) / 2 +
        m o * simplexSupport a o = ((a / w p) • ContinuousLinearMap.proj p : StrongDual ℝ (κ → ℝ))
          ((Int.castAddHom ℝ).compLeft κ (m o • weightedSimplexNormal w o))) :
    Nat.card ((facetTorusHom ((Int.castAddHom ℝ).compLeft κ)
        (fun o ↦ m o • weightedSimplexNormal w o) (2 * π)).ker ⊓
          AddAction.stabilizer (Option κ → AddCircle (2 * π)) x :
        AddSubgroup (Option κ → AddCircle (2 * π))) =
      (∏ o ∈ Finset.univ.erase (some p), m o) * w p := by
  rw [(isRationalSimple_weightedSimplex ha hw hprim).natCard_ker_facetTorusHom_nsmul_inf_stabilizer
      hi hm hx ((mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).2 (Or.inr ⟨p, rfl⟩)),
    card_quotient_labeledActiveLattice_weightedSimplex_smul_proj hi hw ha]

end TauCeti.Toric
