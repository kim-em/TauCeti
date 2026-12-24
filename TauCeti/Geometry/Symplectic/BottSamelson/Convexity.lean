/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.LinearAlgebra.Projectivization.AffineChart
import TauCeti.Topology.Connected.TypeTags
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points, connectedness and convexity for the word $`121` Bott–Samelson manifold

The Bott–Samelson variety of the word $`121` is

$`X = \{(L_1, P, L) \mid L_1 \subseteq P_0,\ L_1 \subseteq P,\ L \subseteq P\}`,

with $`L_1, L` lines and $`P` a plane of $`\mathbb{C}^3` and $`P_0 = \operatorname{span}(e_0, e_1)`,
modelled by triples $`([v_1], [m], [v])` of points of $`\mathbb{C}P^2` with $`P = \ker m`
({name}`TauCeti.BottSamelson.variety`). The torus $`T = (\mathbb{R} / 2\pi\mathbb{Z})^3` acts on it
through the diagonal unitary matrices ({name}`TauCeti.BottSamelson.instMulActionAngleTorusVariety`),
and for positive weights $`a, b, c` this action is Hamiltonian for the symplectic form
$`\omega = a \sigma_1 + b \sigma_2 + c \sigma_1` with moment map
$`\mu = a \operatorname{diag}(\Pi_{L_1}) + b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)`
({name}`TauCeti.BottSamelson.hamiltonianTorusData_varietyForm`). This file supplies the two
remaining inputs of the Atiyah–Guillemin–Sternberg convexity theorem for $`(X, \omega, \mu)` and
applies it.

*Fixed points.* A point of $`\mathbb{C}P^2` fixed by every diagonal unitary matrix is a coordinate
point $`[e_i]` ({name}`TauCeti.forall_toGL_unitaryAngleTorusHom_smul_eq_iff`): the matrix
$`\operatorname{diag}(-1, 1, 1)`, up to the position of $`-1`, changes the sign of one coordinate of
a representative and fixes the others. So the fixed points of $`T` on $`X` are the triples
$`([e_i], [e_l], [e_j])` of coordinate points satisfying the incidences, $`i \ne 2`, $`l \ne i` and
$`l \ne j`. There are exactly eight of them ({forward}`TauCeti.BottSamelson.fixedPoints_variety`,
{forward}`TauCeti.BottSamelson.ncard_fixedPoints_variety`), the points
{forward_lean}`TauCeti.BottSamelson.fixedPoint k`, listed in the order of the rows of
{name}`TauCeti.BottSamelson.fixedMoment`: in the notation $`ij = \operatorname{span}(e_i, e_j)` with
coordinates counted from $`1`, they are the flags

$`(e_1, 12, e_1)`, $`(e_1, 12, e_2)`, $`(e_1, 13, e_1)`, $`(e_1, 13, e_3)`,
$`(e_2, 12, e_1)`, $`(e_2, 12, e_2)`, $`(e_2, 23, e_2)`, $`(e_2, 23, e_3)`,

and the moment value of {forward_lean (ns := TauCeti.BottSamelson)}`fixedPoint k` is the row
{forward_lean (ns := TauCeti.BottSamelson)}`fixedMoment a b c k`
({forward}`TauCeti.BottSamelson.varietyMoment_fixedPoint`).

*Connectedness.* The variety is connected
({forward}`TauCeti.BottSamelson.instConnectedSpaceVariety`). Its three incidence conditions
$`v_1 2 = 0`, $`m \cdot v_1 = 0` and $`m \cdot v = 0` are linear in each representative separately,
so moving one representative along a segment, or the two copies of $`v_1` together, stays in $`X` as
long as the segment avoids $`0`, which it does between representatives of distinct points
({name}`Projectivization.exists_isPreconnected_of_forall_mk_mem`). Three such moves join
$`([v_1], [m], [v])` to $`([v_1], [m], [v_1])`, then to $`([v_1], [e_2], [v_1])`, and then to the
fixed point $`([e_0], [e_2], [e_0])`.

*Convexity.* With these inputs the convexity theorem
({name}`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`) identifies the
image of $`\mu` with the convex hull of the moment values of the fixed points
({forward}`TauCeti.BottSamelson.range_varietyMoment_eq_convexHull_image_fixedPoints`), which are the
eight rows of {forward_lean (ns := TauCeti.BottSamelson)}`fixedMoment`
({forward}`TauCeti.BottSamelson.varietyMoment_image_fixedPoints`). This recovers the hexagon
{name}`TauCeti.BottSamelson.range_varietyMoment` through the symplectic route. The theorem also
gives what the explicit computation of the image does not: every fibre of $`\mu` is connected
({forward}`TauCeti.BottSamelson.isPreconnected_preimage_varietyMoment`).

## Main definitions

* {forward}`TauCeti.BottSamelson.fixedPoint`: the eight torus-fixed points of $`X`.

## Main results

* {forward}`TauCeti.BottSamelson.fixedPoints_variety`,
  {forward}`TauCeti.BottSamelson.ncard_fixedPoints_variety`: the fixed points of the torus on $`X`
  are exactly the eight points {forward_lean (ns := TauCeti.BottSamelson)}`fixedPoint k`.
* {forward}`TauCeti.BottSamelson.varietyMoment_fixedPoint`,
  {forward}`TauCeti.BottSamelson.varietyMoment_image_fixedPoints`: their moment values are the rows
  of {forward_lean (ns := TauCeti.BottSamelson)}`fixedMoment`.
* {forward}`TauCeti.BottSamelson.isPreconnected_variety`,
  {forward}`TauCeti.BottSamelson.instConnectedSpaceVariety`: the variety is connected.
* {forward}`TauCeti.BottSamelson.range_varietyMoment_eq_convexHull_image_fixedPoints`: for positive
  weights, the image of $`\mu` is the convex hull of the moment values of the fixed points.
* {forward}`TauCeti.BottSamelson.isPreconnected_preimage_varietyMoment`: for positive weights, the
  fibres of $`\mu` are connected.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1.
* L. Escobar, _Brick manifolds and toric varieties of brick polytopes_, Electron. J. Combin. 23
  (2016), §3.2 and §4.1.
-/

public section

noncomputable section

open Projectivization Set _root_.Matrix
open scoped Manifold ContDiff Real LinearAlgebra.Projectivization

namespace TauCeti.BottSamelson

variable {a b c : ℝ}

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The fixed points -/

/-- The coordinates $`(i, l, j)` of the eight torus-fixed points $`([e_i], [e_l], [e_j])` of the
word $`121` Bott–Samelson variety, the flags
$`(\operatorname{span}(e_i), \ker(e_l^*), \operatorname{span}(e_j))`, in the order of the rows of
{name}`TauCeti.BottSamelson.fixedMoment`. -/
def fixedPointCoords : Fin 8 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 2, 0), (0, 2, 1), (0, 1, 0), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 0, 1), (1, 0, 2)]

/-- The coordinates of the eight fixed points, listed in the order of {name}`fixedMoment`. -/
theorem fixedPointCoords_def :
    fixedPointCoords =
      ![(0, 2, 0), (0, 2, 1), (0, 1, 0), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 0, 1), (1, 0, 2)] :=
  (rfl)

/-- The triples of coordinates $`(i, l, j)` satisfying the incidences $`i \ne 2`, $`l \ne i` and
$`l \ne j` are exactly the coordinates of the eight fixed points. -/
theorem exists_fixedPointCoords_eq_iff (i l j : Fin 3) :
    (∃ k, fixedPointCoords k = (i, l, j)) ↔ i ≠ 2 ∧ l ≠ i ∧ l ≠ j := by
  revert i l j
  decide

/-- The coordinates of the fixed points are pairwise distinct. -/
theorem fixedPointCoords_injective : Function.Injective fixedPointCoords := by
  decide

/-- The triple of coordinate points $`([e_i], [e_l], [e_j])` lies in the variety exactly when
$`i \ne 2`, $`l \ne i` and $`l \ne j`. -/
private theorem mk_single_mem_variety_iff (i l j : Fin 3) :
    (mk ℂ (Pi.single i 1 : Fin 3 → ℂ) (by simp), mk ℂ (Pi.single l 1 : Fin 3 → ℂ) (by simp),
      mk ℂ (Pi.single j 1 : Fin 3 → ℂ) (by simp)) ∈ variety ↔ i ≠ 2 ∧ l ≠ i ∧ l ≠ j := by
  simp [dotProduct_single, Pi.single_apply, eq_comm]

/-- The *eight torus-fixed points* of the word $`121` Bott–Samelson variety: {lean}`fixedPoint k` is
the triple of coordinate points $`([e_i], [e_l], [e_j])` for
{forward_lean}`(i, l, j) = fixedPointCoords k`, the flag
$`(\operatorname{span}(e_i), \ker(e_l^*), \operatorname{span}(e_j))`. -/
def fixedPoint (k : Fin 8) : variety :=
  ⟨(mk ℂ (Pi.single (fixedPointCoords k).1 1 : Fin 3 → ℂ) (by simp),
    mk ℂ (Pi.single (fixedPointCoords k).2.1 1 : Fin 3 → ℂ) (by simp),
    mk ℂ (Pi.single (fixedPointCoords k).2.2 1 : Fin 3 → ℂ) (by simp)),
    (mk_single_mem_variety_iff _ _ _).2 ((exists_fixedPointCoords_eq_iff _ _ _).1 ⟨k, rfl⟩)⟩

/-- The fixed point {lean}`fixedPoint k` is the triple of coordinate points of
{lean}`fixedPointCoords k`. -/
theorem coe_fixedPoint (k : Fin 8) :
    (fixedPoint k : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) =
      (mk ℂ (Pi.single (fixedPointCoords k).1 1 : Fin 3 → ℂ) (by simp),
        mk ℂ (Pi.single (fixedPointCoords k).2.1 1 : Fin 3 → ℂ) (by simp),
        mk ℂ (Pi.single (fixedPointCoords k).2.2 1 : Fin 3 → ℂ) (by simp)) :=
  (rfl)

/-- The eight fixed points are pairwise distinct. -/
theorem fixedPoint_injective : Function.Injective fixedPoint := by
  intro k k' h
  have h' := congrArg Subtype.val h
  simp only [coe_fixedPoint, Prod.mk.injEq] at h'
  exact fixedPointCoords_injective (Prod.ext (mk_single_injective (K := ℂ) h'.1)
    (Prod.ext (mk_single_injective (K := ℂ) h'.2.1) (mk_single_injective (K := ℂ) h'.2.2)))

/-- *The torus-fixed points of the word $`121` Bott–Samelson variety.* The points of $`X` fixed by
the torus $`T = (\mathbb{R} / 2\pi\mathbb{Z})^3` are exactly the eight points
{forward_lean}`fixedPoint k`, the triples of coordinate points satisfying the incidences. -/
theorem fixedPoints_variety :
    MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π))) variety =
      range fixedPoint := by
  ext x
  rw [MulAction.mem_fixedPoints, mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨p₁, p₂, p₃⟩, hmem⟩ := x
    have h (θ : Multiplicative (Fin 3 → AddCircle (2 * π))) :=
      congrArg Subtype.val (hx θ)
    simp only [coe_smul_variety, Prod.mk.injEq] at h
    obtain ⟨i, rfl⟩ := forall_toGL_unitaryAngleTorusHom_smul_eq_iff.1 fun θ ↦ (h θ).1
    obtain ⟨l, rfl⟩ := forall_toGL_unitaryAngleTorusHom_smul_eq_iff.1 fun θ ↦ by
      simpa using (h θ⁻¹).2.1
    obtain ⟨j, rfl⟩ := forall_toGL_unitaryAngleTorusHom_smul_eq_iff.1 fun θ ↦ (h θ).2.2
    obtain ⟨k, hk⟩ := (exists_fixedPointCoords_eq_iff i l j).2
      ((mk_single_mem_variety_iff i l j).1 hmem)
    refine ⟨k, Subtype.ext ?_⟩
    simp only [coe_fixedPoint, hk]
  · rintro ⟨k, rfl⟩ θ
    refine Subtype.ext ?_
    simp only [coe_smul_variety, coe_fixedPoint, toGL_unitaryAngleTorusHom_smul_mk_single]

/-- *The torus has exactly eight fixed points* on the word $`121` Bott–Samelson variety. -/
theorem ncard_fixedPoints_variety :
    (MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π))) variety).ncard = 8 := by
  rw [fixedPoints_variety, ncard_range_of_injective fixedPoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable (a b c) in
/-- *The moment values of the fixed points* are the rows of the table {name}`fixedMoment`. -/
@[simp]
theorem varietyMoment_fixedPoint (k : Fin 8) :
    varietyMoment a b c (fixedPoint k) = fixedMoment a b c k := by
  funext i
  rw [fixedPoint, varietyMoment_mk]
  fin_cases k <;> fin_cases i <;>
    simp [fixedPointCoords_def, fixedMoment_def, Fin.sum_univ_three, Pi.single_apply]

variable (a b c) in
/-- The moment values of the torus-fixed points of the variety are the eight rows of
{name}`fixedMoment`. -/
theorem varietyMoment_image_fixedPoints :
    varietyMoment a b c '' MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π)))
      variety = range (fixedMoment a b c) := by
  rw [fixedPoints_variety, ← range_comp]
  exact congrArg range (funext (varietyMoment_fixedPoint a b c))

/-! ### Connectedness -/

/-- *The word $`121` Bott–Samelson variety is connected*, as a subset of
$`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`. -/
theorem isPreconnected_variety : IsPreconnected variety := by
  -- Three moves along segments of representatives join every point `([v₁], [m], [v])` to the
  -- fixed point `([e₀], [e₂], [e₀])`: first `v` to `v₁`, then `m` to `e₂`, then both copies of
  -- `v₁` to `e₀`.
  set e₀ : Fin 3 → ℂ := Pi.single 0 1
  set e₂ : Fin 3 → ℂ := Pi.single 2 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  have he₂ : e₂ ≠ 0 := by simp [e₂]
  refine isPreconnected_of_forall (mk ℂ e₀ he₀, mk ℂ e₂ he₂, mk ℂ e₀ he₀) fun y hy ↦ ?_
  obtain ⟨y₁, y₂, y₃⟩ := y
  induction y₁ with | h v₁ hv₁ => ?_
  induction y₂ with | h m hm => ?_
  induction y₃ with | h v hv => ?_
  obtain ⟨h₁, h₂, h₃⟩ := (mk_mem_variety_iff hv₁ hm hv).1 hy
  -- Move `v` to `v₁` inside the plane `ker m`.
  obtain ⟨C₁, hC₁, hC₁c, hv, hv₁'⟩ := exists_isPreconnected_of_forall_mk_mem hv hv₁
    (S := {p | (mk ℂ v₁ hv₁, mk ℂ m hm, p) ∈ variety}) fun _ ⟨α, β, _, _, _, hx⟩ h ↦ by
      subst hx
      simp [dotProduct_add, dotProduct_smul, h₁, h₂, h₃]
  -- Move `m` to `e₂`, through the planes containing `v₁`.
  obtain ⟨C₂, hC₂, hC₂c, hm', he₂'⟩ := exists_isPreconnected_of_forall_mk_mem hm he₂
    (S := {p | (mk ℂ v₁ hv₁, p, mk ℂ v₁ hv₁) ∈ variety}) fun _ ⟨α, β, _, _, _, hx⟩ h ↦ by
      subst hx
      simp [add_dotProduct, smul_dotProduct, e₂, single_dotProduct, h₁, h₂]
  -- Move `v₁` to `e₀` inside `P₀ = ker e₂`, in the first and the third factor together.
  obtain ⟨C₃, hC₃, hC₃c, hv₁'', he₀'⟩ := exists_isPreconnected_of_forall_mk_mem hv₁ he₀
    (S := {p | (p, mk ℂ e₂ he₂, p) ∈ variety}) fun _ ⟨α, β, _, _, _, hx⟩ h ↦ by
      subst hx
      simp [e₂, e₀, single_dotProduct, h₁]
  set f₁ := fun p : ℙ ℂ (Fin 3 → ℂ) ↦ (mk ℂ v₁ hv₁, mk ℂ m hm, p)
  set f₂ := fun p : ℙ ℂ (Fin 3 → ℂ) ↦ (mk ℂ v₁ hv₁, p, mk ℂ v₁ hv₁)
  set f₃ := fun p : ℙ ℂ (Fin 3 → ℂ) ↦ (p, mk ℂ e₂ he₂, p)
  have hc₁ : Continuous f₁ := by fun_prop
  have hc₂ : Continuous f₂ := by fun_prop
  have hc₃ : Continuous f₃ := by fun_prop
  refine ⟨f₁ '' C₁ ∪ f₂ '' C₂ ∪ f₃ '' C₃, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset ?_ ?_) ?_ <;> rintro _ ⟨p, hp, rfl⟩
    exacts [hC₁ hp, hC₂ hp, hC₃ hp]
  · exact Or.inr (mem_image_of_mem f₃ he₀')
  · exact Or.inl (Or.inl (mem_image_of_mem f₁ hv))
  · exact ((hC₁c.image f₁ hc₁.continuousOn).union _ (mem_image_of_mem f₁ hv₁')
      (mem_image_of_mem f₂ hm') (hC₂c.image f₂ hc₂.continuousOn)).union _
      (Or.inr (mem_image_of_mem f₂ he₂')) (mem_image_of_mem f₃ hv₁'')
      (hC₃c.image f₃ hc₃.continuousOn)

/-- *The word $`121` Bott–Samelson manifold is connected.* -/
instance instConnectedSpaceVariety : ConnectedSpace variety :=
  Subtype.connectedSpace ⟨variety_nonempty, isPreconnected_variety⟩

/-! ### The convexity theorem -/

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The coordinates of a covector on the Lie algebra $`\mathbb{R}^3` of the torus: its values on the
standard basis vectors. It recovers the moment map $`\mu` from its covector
$`\theta \mapsto \sum_k \theta_k \mu_k`. -/
private def dualCoords :
    Module.Dual ℝ (GroupLieAlgebra (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (Multiplicative (Fin 3 → AddCircle (2 * π)))) →ₗ[ℝ] Fin 3 → ℝ :=
  LinearMap.pi fun i ↦ LinearMap.applyₗ (Pi.single i 1 : Fin 3 → ℝ)

private theorem dualCoords_varietyMomentMap (x : variety) :
    dualCoords (varietyMomentMap a b c x) = varietyMoment a b c x := by
  funext i
  rw [dualCoords, LinearMap.pi_apply]
  exact (varietyMomentMap_apply a b c x _).trans (by simp [Pi.single_apply])

/-- *The convexity theorem for the word $`121` Bott–Samelson manifold.* For positive weights, the
image of the torus moment map $`\mu` is the convex hull of the moment values of the torus-fixed
points. By {name}`TauCeti.BottSamelson.varietyMoment_image_fixedPoints` these are the eight rows of
{name}`fixedMoment`, so this recovers the hexagon {name}`TauCeti.BottSamelson.range_varietyMoment`
from the Atiyah–Guillemin–Sternberg theorem. -/
theorem range_varietyMoment_eq_convexHull_image_fixedPoints (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    range (varietyMoment a b c) = convexHull ℝ (varietyMoment a b c ''
      MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π))) variety) := by
  have h := hamiltonianTorusData_varietyForm a b c
  have hconv := h.toIsMomentMap.range_eq_convexHull_image_fixedPoints
    (isSymplectic_varietyForm ha hb hc) h.mpullback_smul
  have hcomp : varietyMoment a b c = dualCoords ∘ varietyMomentMap a b c :=
    funext fun x ↦ (dualCoords_varietyMomentMap x).symm
  rw [hcomp, range_comp, hconv, LinearMap.image_convexHull, image_comp]

/-- *The fibres of the moment map are connected.* For positive weights, every fibre $`\mu^{-1}(y)`
of the torus moment map of the word $`121` Bott–Samelson manifold is preconnected, hence connected
when {lean}`y` lies in the hexagon {name}`TauCeti.BottSamelson.momentPolygon`. -/
theorem isPreconnected_preimage_varietyMoment (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : Fin 3 → ℝ) : IsPreconnected (varietyMoment a b c ⁻¹' {y}) := by
  rcases eq_empty_or_nonempty (varietyMoment a b c ⁻¹' {y}) with hy | ⟨x₀, hx₀⟩
  · rw [hy]
    exact isPreconnected_empty
  have h := hamiltonianTorusData_varietyForm a b c
  -- The fibre of `μ` through `x₀` is the fibre of its covector through `x₀`.
  have hfib : varietyMoment a b c ⁻¹' {y} =
      varietyMomentMap a b c ⁻¹' {varietyMomentMap a b c x₀} := by
    rw [mem_preimage, mem_singleton_iff] at hx₀
    ext x
    rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff, ← hx₀]
    refine ⟨fun hx ↦ LinearMap.ext fun θ ↦ ?_, fun hx ↦ ?_⟩
    · have h₁ := varietyMomentMap_apply a b c x θ
      rw [hx] at h₁
      exact h₁.trans (varietyMomentMap_apply a b c x₀ θ).symm
    · rw [← dualCoords_varietyMomentMap, hx, dualCoords_varietyMomentMap]
  rw [hfib]
  exact h.toIsMomentMap.isPreconnected_preimage_singleton (isSymplectic_varietyForm ha hb hc)
    h.mpullback_smul _

end TauCeti.BottSamelson
