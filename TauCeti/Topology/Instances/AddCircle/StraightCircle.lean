/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.AddCircle.Torus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Straight circles in a torus and their intersections

For an integer vector $`u : \iota \to \mathbb{Z}` and an additive commutative group $`G`, the
straight circle of direction $`u` is the homomorphism $`g \mapsto (u i \cdot g)_i` from $`G` to
$`\iota \to G` ({forward}`TauCeti.straightCircleHom`), with range the subgroup
{forward}`TauCeti.straightCircle` of $`G` and $`u`. For $`G = \operatorname{AddCircle}(p)` it
parametrizes the image in the torus $`\iota \to \operatorname{AddCircle}(p)` of the line through
$`0` spanned by $`p u`. For two coordinates which are coprime it is injective
({forward}`TauCeti.straightCircleHom_injective`), so that its image is an embedded circle. On the
two-torus these are the attaching circles of the standard genus-one Heegaard diagrams of lens spaces
and of $`S^3`.

Two straight circles of directions $`u` and $`v` meet in a subgroup of the torus. Its points are
read off from the kernel of the integer matrix $`A` with columns $`u` and $`v`, acting on the torus
{forward_lean}`Fin 2 → G` by {name}`Matrix.smulVecHom`: a point $`(\sigma, \tau)` of that kernel has
$`(u i \cdot \sigma)_i = ((-v i) \cdot \tau)_i`, a point of both circles. When both circles are
injective this is an isomorphism from the kernel onto the intersection
({forward}`TauCeti.straightCircleInfEquiv`). On the torus
$`\operatorname{Fin}(2) \to \operatorname{AddCircle}(p)`, for $`p \ne 0` in a topological field $`K`
of characteristic zero such as $`\mathbb{R}`, the kernel of $`A` has $`|\det A|` points
({name}`Matrix.natCard_ker_smulVecHom`), so two straight circles of primitive directions $`u` and
$`v` meet in exactly $`|u_0 v_1 - u_1 v_0|` points ({forward}`TauCeti.natCard_straightCircle_inf`),
finitely many exactly when the directions are not parallel
({forward}`TauCeti.finite_straightCircle_inf_iff`). When $`\det A \ne 0` the kernel is moreover
$`\mathbb{Z}^2 / A \mathbb{Z}^2` ({name}`Matrix.quotientRangeEquivKerSmulVecHom`), which identifies
the intersection with $`\mathbb{Z}^2 / \langle u, v\rangle`
({forward}`TauCeti.straightCircleInfQuotientEquiv`). The class of an intersection point $`z` is the
class of the integer vector $`s u + t v`, for $`s` and $`t` in $`K` such that $`z` is the image of
$`p s u` and also of $`-p t v` ({forward}`TauCeti.straightCircleInfQuotientEquiv_apply`): going from
$`0` to $`z` along the first circle and back along the second one moves through the lattice vector
$`p (s u + t v)`, and such a loop closes up whenever $`s u + t v` is an integer vector
({forward}`TauCeti.straightCircleHom_add_straightCircleHom_eq_zero`).

## Main definitions

* {forward}`TauCeti.straightCircleHom`: the straight circle $`g \mapsto (u i \cdot g)_i` of
  direction $`u`.
* {forward}`TauCeti.straightCircle`: its range, a subgroup of $`\iota \to G`.
* {forward}`TauCeti.straightCircleInfEquiv`: the intersection of two injective straight circles is
  the kernel of the matrix with columns their directions.
* {forward}`TauCeti.straightCircleInfQuotientEquiv`: on a torus
  $`\operatorname{Fin}(2) \to \operatorname{AddCircle}(p)`, the intersection of two straight circles
  of primitive directions $`u` and $`v` with $`\det (u, v) \ne 0` is
  $`\mathbb{Z}^2 / \langle u, v\rangle`.

## Main results

* {forward}`TauCeti.straightCircleHom_injective`: the straight circle of a primitive direction is
  injective.
* {forward}`TauCeti.natCard_straightCircle_inf`: two straight circles of primitive directions $`u`
  and $`v` in a torus $`\operatorname{Fin}(2) \to \operatorname{AddCircle}(p)` meet in
  $`|u_0 v_1 - u_1 v_0|` points.
* {forward}`TauCeti.finite_straightCircle_inf_iff`: they meet in finitely many points exactly when
  $`u_0 v_1 - u_1 v_0 \ne 0`.
* {forward}`TauCeti.straightCircleInfQuotientEquiv_apply`: the class of an intersection point in
  $`\mathbb{Z}^2 / \langle u, v\rangle` is that of the lattice displacement of the loop through it
  along the two circles.
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

variable (G : Type*) [AddCommGroup G] {ι : Type*}

/-- The straight circle of direction $`u : \iota \to \mathbb{Z}` in $`\iota \to G`, the homomorphism
$`g \mapsto (u i \cdot g)_i`. For $`G = \operatorname{AddCircle}(p)` its image is the image in the
torus of the line spanned by $`p u`. -/
def straightCircleHom (u : ι → ℤ) : G →+ (ι → G) :=
  AddMonoidHom.pi fun i ↦ zsmulAddGroupHom (u i)

@[simp]
theorem straightCircleHom_apply (u : ι → ℤ) (g : G) (i : ι) :
    straightCircleHom G u g i = u i • g :=
  (rfl)

/-- The straight circle of direction $`u : \iota \to \mathbb{Z}` as a subgroup of $`\iota \to G`,
the range of {name}`TauCeti.straightCircleHom`. -/
abbrev straightCircle (u : ι → ℤ) : AddSubgroup (ι → G) :=
  (straightCircleHom G u).range

variable {G}

/-- *A straight circle of primitive direction is injective.* If the two coordinates of
{lean}`u : Fin 2 → ℤ` are coprime, then $`g \mapsto (u 0 \cdot g, u 1 \cdot g)` is injective: with
$`a u_0 + b u_1 = 1`, $`g = a \cdot (u_0 \cdot g) + b \cdot (u_1 \cdot g)`. -/
theorem straightCircleHom_injective {u : Fin 2 → ℤ} (hu : IsCoprime (u 0) (u 1)) :
    Function.Injective (straightCircleHom G u) := by
  obtain ⟨a, b, hab⟩ := hu
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ ?_
  have h0 : u 0 • g = 0 := by simpa using congrFun hg 0
  have h1 : u 1 • g = 0 := by simpa using congrFun hg 1
  calc g = (a * u 0 + b * u 1) • g := by rw [hab, one_smul]
    _ = a • (u 0 • g) + b • (u 1 • g) := by rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [h0, h1, smul_zero, smul_zero, add_zero]

/-- *The equation of a straight circle.* For {lean}`u : Fin 2 → ℤ` with coprime coordinates, a point
{lean}`x` of $`G \times G` lies on the straight circle of direction {lean}`u` exactly when
$`u_1 x_0 = u_0 x_1`: with $`a u_0 + b u_1 = 1`, such a point is the image of
$`a \cdot x_0 + b \cdot x_1`. -/
theorem mem_straightCircle_iff {u : Fin 2 → ℤ} (hu : IsCoprime (u 0) (u 1)) {x : Fin 2 → G} :
    x ∈ straightCircle G u ↔ u 1 • x 0 = u 0 • x 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    simp [smul_smul, mul_comm]
  · obtain ⟨a, b, hab⟩ := hu
    refine ⟨a • x 0 + b • x 1, funext fun i ↦ ?_⟩
    fin_cases i
    · calc u 0 • (a • x 0 + b • x 1) = a • (u 0 • x 0) + b • (u 0 • x 1) := by
            rw [smul_add, smul_comm (u 0) a, smul_comm (u 0) b]
        _ = (a * u 0 + b * u 1) • x 0 := by rw [← h, add_smul, mul_smul, mul_smul]
        _ = x 0 := by rw [hab, one_smul]
    · calc u 1 • (a • x 0 + b • x 1) = a • (u 0 • x 1) + b • (u 1 • x 1) := by
            rw [smul_add, smul_comm (u 1) a, smul_comm (u 1) b, h]
        _ = (a * u 0 + b * u 1) • x 1 := by rw [add_smul, mul_smul, mul_smul]
        _ = x 1 := by rw [hab, one_smul]

/-- The straight circle of direction $`(1, 0)` consists of the points with vanishing second
coordinate. -/
theorem mem_straightCircle_one_zero_iff {x : Fin 2 → G} :
    x ∈ straightCircle G ![1, 0] ↔ x 1 = 0 := by
  simpa [eq_comm] using
    mem_straightCircle_iff (G := G) (u := ![1, 0]) (by simp [isCoprime_one_left])

/-! ### Intersections of two straight circles -/

section Inf

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- The integer matrix with columns {lean}`u` and {lean}`v` acts on {lean}`Fin 2 → G` by
$`(\sigma, \tau) \mapsto (u i \cdot \sigma + v i \cdot \tau)_i`, the sum of the two straight
circles. -/
theorem smulVecHom_transpose_of_apply (u v : ι → ℤ) (x : Fin 2 → G) :
    (Matrix.of ![u, v])ᵀ.smulVecHom G x =
      straightCircleHom G u (x 0) + straightCircleHom G v (x 1) := by
  ext i
  simp

/-- A point $`(\sigma, \tau)` lies in the kernel of the matrix with columns {lean}`u` and {lean}`v`
exactly when $`(u i \cdot \sigma + v i \cdot \tau)_i = 0`. -/
theorem mem_ker_smulVecHom_transpose_of_iff (u v : ι → ℤ) (x : Fin 2 → G) :
    x ∈ ((Matrix.of ![u, v])ᵀ.smulVecHom G : (Fin 2 → G) →+ (ι → G)).ker ↔
      straightCircleHom G u (x 0) + straightCircleHom G v (x 1) = 0 := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, smulVecHom_transpose_of_apply]

/-- A point $`(\sigma, \tau)` of the kernel of the matrix with columns {lean}`u` and {lean}`v` gives
the point $`(u i \cdot \sigma)_i = ((-v i) \cdot \tau)_i` of both straight circles. -/
private def kerToStraightCircleInf (u v : ι → ℤ) :
    ((Matrix.of ![u, v])ᵀ.smulVecHom G : (Fin 2 → G) →+ (ι → G)).ker →+
      ↥(straightCircle G u ⊓ straightCircle G v) :=
  AddMonoidHom.codRestrict
    ((straightCircleHom G u).comp ((Pi.evalAddMonoidHom (fun _ ↦ G) 0).comp
      (AddSubgroup.subtype _))) _ fun x ↦ by
    refine ⟨⟨_, rfl⟩, -(x : Fin 2 → G) 1, ?_⟩
    have hx := x.property
    rw [mem_ker_smulVecHom_transpose_of_iff] at hx
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      Pi.evalAddMonoidHom_apply, map_neg]
    exact neg_eq_of_add_eq_zero_left hx

private theorem coe_kerToStraightCircleInf (u v : ι → ℤ)
    (x : ((Matrix.of ![u, v])ᵀ.smulVecHom G : (Fin 2 → G) →+ (ι → G)).ker) :
    (kerToStraightCircleInf u v x : ι → G) = straightCircleHom G u ((x : Fin 2 → G) 0) :=
  (rfl)

private theorem bijective_kerToStraightCircleInf {u v : ι → ℤ}
    (hu : Function.Injective (straightCircleHom G u))
    (hv : Function.Injective (straightCircleHom G v)) :
    Function.Bijective (kerToStraightCircleInf (G := G) u v) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
  · have hx0 : (x : Fin 2 → G) 0 = 0 :=
      hu (by rw [← coe_kerToStraightCircleInf, hx, map_zero, AddSubgroup.coe_zero])
    have hker := x.property
    rw [mem_ker_smulVecHom_transpose_of_iff, hx0, map_zero, zero_add] at hker
    have hx1 : (x : Fin 2 → G) 1 = 0 := hv (by rw [hker, map_zero])
    exact Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  · obtain ⟨⟨σ, hσ⟩, τ, hτ⟩ := z.property
    refine ⟨⟨![σ, -τ], ?_⟩, Subtype.ext ?_⟩
    · rw [mem_ker_smulVecHom_transpose_of_iff]
      simp [hσ, hτ]
    · rw [coe_kerToStraightCircleInf]
      simpa using hσ

/-- *The intersection of two straight circles.* If the straight circles of directions {lean}`u` and
{lean}`v` are injective, their intersection is isomorphic to the kernel of the matrix with columns
{lean}`u` and {lean}`v`, the point $`z` going to $`(\sigma, -\tau)` for the parameters $`\sigma` and
$`\tau` of $`z` on the two circles ({forward}`TauCeti.straightCircleInfEquiv_apply`). -/
def straightCircleInfEquiv {u v : ι → ℤ} (hu : Function.Injective (straightCircleHom G u))
    (hv : Function.Injective (straightCircleHom G v)) :
    ↥(straightCircle G u ⊓ straightCircle G v) ≃+
      ((Matrix.of ![u, v])ᵀ.smulVecHom G : (Fin 2 → G) →+ (ι → G)).ker :=
  (AddEquiv.ofBijective _ (bijective_kerToStraightCircleInf hu hv)).symm

/-- The point of the intersection of two straight circles with kernel coordinates $`(\sigma, \tau)`
is the point $`(u i \cdot \sigma)_i` of the first circle. -/
theorem coe_straightCircleInfEquiv_symm_apply {u v : ι → ℤ}
    (hu : Function.Injective (straightCircleHom G u))
    (hv : Function.Injective (straightCircleHom G v))
    (x : ((Matrix.of ![u, v])ᵀ.smulVecHom G : (Fin 2 → G) →+ (ι → G)).ker) :
    ((straightCircleInfEquiv hu hv).symm x : ι → G) = straightCircleHom G u ((x : Fin 2 → G) 0) :=
  (rfl)

/-- The kernel coordinates of a point {lean}`z` of two straight circles are $`(\sigma, -\tau)`, for
its parameters {lean}`σ` on the first circle and {lean}`τ` on the second one. -/
theorem straightCircleInfEquiv_apply {u v : ι → ℤ}
    (hu : Function.Injective (straightCircleHom G u))
    (hv : Function.Injective (straightCircleHom G v))
    (z : ↥(straightCircle G u ⊓ straightCircle G v)) {σ τ : G}
    (hσ : straightCircleHom G u σ = z) (hτ : straightCircleHom G v τ = z) :
    (straightCircleInfEquiv hu hv z : Fin 2 → G) = ![σ, -τ] := by
  have hmem : ![σ, -τ] ∈ ((Matrix.of ![u, v])ᵀ.smulVecHom G : (Fin 2 → G) →+ (ι → G)).ker := by
    rw [mem_ker_smulVecHom_transpose_of_iff]
    simp [hσ, hτ]
  have hz : z = (straightCircleInfEquiv hu hv).symm ⟨_, hmem⟩ :=
    Subtype.ext (by rw [coe_straightCircleInfEquiv_symm_apply]; simpa using hσ.symm)
  rw [hz, AddEquiv.apply_symm_apply]

end Inf

/-! ### Straight circles in a torus -/

/-- *The equation of a straight circle on lifts.* For {lean}`u : Fin 2 → ℤ` with coprime
coordinates, the image $`[v]` in the torus {lean}`Fin 2 → AddCircle p` of {lean}`v : Fin 2 → 𝕜` lies
on the straight circle of direction {lean}`u` exactly when $`u_1 v_0 - u_0 v_1` is an integer
multiple of {lean}`p`. -/
theorem coe_mem_straightCircle_iff {𝕜 : Type*} [AddCommGroup 𝕜] {p : 𝕜} {u : Fin 2 → ℤ}
    (hu : IsCoprime (u 0) (u 1)) (v : Fin 2 → 𝕜) :
    (fun i ↦ (v i : AddCircle p)) ∈ straightCircle (AddCircle p) u ↔
      ∃ n : ℤ, n • p = u 1 • v 0 - u 0 • v 1 := by
  rw [mem_straightCircle_iff hu, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul,
    AddCircle.coe_eq_coe_iff_exists_zsmul]

section AddCircle

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalAddGroup K] (p : K)

/-- *Two straight circles in a two-torus meet in $`|\det|` points.* In the torus
{lean}`Fin 2 → AddCircle p`, $`p \ne 0`, the straight circles of directions {lean}`u` and {lean}`v`
with coprime coordinates meet in exactly $`|u_0 v_1 - u_1 v_0|` points. When
$`u_0 v_1 - u_1 v_0 = 0` they meet in infinitely many points and {name}`Nat.card` takes the junk
value $`0`. -/
theorem natCard_straightCircle_inf (hp : p ≠ 0) {u v : Fin 2 → ℤ} (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) :
    Nat.card ↥(straightCircle (AddCircle p) u ⊓ straightCircle (AddCircle p) v) =
      (u 0 * v 1 - u 1 * v 0).natAbs := by
  rw [Nat.card_congr (straightCircleInfEquiv (straightCircleHom_injective hu)
    (straightCircleHom_injective hv)).toEquiv, Matrix.natCard_ker_smulVecHom p _ hp,
    Matrix.det_transpose_of_cons_cons]

/-- A straight circle of the torus {lean}`Fin 2 → AddCircle p` meets another one in finitely many
points exactly when their directions are not parallel. -/
theorem finite_straightCircle_inf_iff {u v : Fin 2 → ℤ} (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) :
    Finite ↥(straightCircle (AddCircle p) u ⊓ straightCircle (AddCircle p) v) ↔
      u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  rw [(straightCircleInfEquiv (straightCircleHom_injective hu)
    (straightCircleHom_injective hv)).toEquiv.finite_iff, Matrix.finite_ker_smulVecHom_iff,
    Matrix.det_transpose_of_cons_cons]

omit [CharZero K] [TopologicalSpace K] [IsTopologicalAddGroup K] in
/-- *Lattice displacements close up.* If $`s u + t v = n` is an integer vector, the points of the
torus {lean}`ι → AddCircle p` reached from $`0` by moving $`p s` along the straight circle of
direction {lean}`u` and $`p t` along the one of direction {lean}`v` add up to $`[p n] = 0`. -/
theorem straightCircleHom_add_straightCircleHom_eq_zero {u v n : ι → ℤ} {s t : K}
    (hn : ∀ i, s * u i + t * v i = n i) :
    straightCircleHom (AddCircle p) u ((s * p : K) : AddCircle p) +
      straightCircleHom (AddCircle p) v ((t * p : K) : AddCircle p) = 0 := by
  ext i
  have hi : (u i : K) * (s * p) + v i * (t * p) = n i • p := by
    rw [zsmul_eq_mul, ← hn i]
    ring
  simp only [Pi.add_apply, straightCircleHom_apply, Pi.zero_apply, ← AddCircle.coe_zsmul,
    ← AddCircle.coe_add]
  rw [zsmul_eq_mul, zsmul_eq_mul, hi, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- *The intersection of two straight circles as a quotient lattice.* In the torus
{lean}`Fin 2 → AddCircle p`, $`p \ne 0`, the intersection of the straight circles of directions
{lean}`u` and {lean}`v` with coprime coordinates and $`u_0 v_1 - u_1 v_0 \ne 0` is isomorphic to
$`\mathbb{Z}^2 / \langle u, v\rangle`. The class of a point is the class of $`s u + t v` for $`s`
and $`t` in {lean}`K` with $`p (s u + t v) \in p \mathbb{Z}^2` such that the point is the image of
$`p s u` ({forward}`TauCeti.straightCircleInfQuotientEquiv_apply`). -/
def straightCircleInfQuotientEquiv (hp : p ≠ 0) {u v : Fin 2 → ℤ} (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    ↥(straightCircle (AddCircle p) u ⊓ straightCircle (AddCircle p) v) ≃+
      (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {u, v}).toAddSubgroup :=
  (straightCircleInfEquiv (straightCircleHom_injective hu) (straightCircleHom_injective hv)).trans
    ((Matrix.quotientRangeEquivKerSmulVecHom p _
      (by rwa [Matrix.det_transpose_of_cons_cons]) hp).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq (by
        rw [Matrix.range_mulVecLin_transpose_of_cons_cons])))

/-- *The class of an intersection point is its lattice displacement.* Let {lean}`z` be a point of
the straight circles of directions {lean}`u` and {lean}`v` in {lean}`Fin 2 → AddCircle p`, and let
{lean}`s`, {lean}`t` be in {lean}`K` and {lean}`n` integral with $`s u + t v = n`. If {lean}`z` is
the image of $`p s u`, its class in $`\mathbb{Z}^2 / \langle u, v\rangle` is that of {lean}`n`. The
image of $`-p t v` is then {lean}`z` as well: the loop from $`0` to {lean}`z` along the first circle
and back along the second one lifts to the path from $`0` to $`p s u` and on to
$`p (s u + t v) = p n`. -/
theorem straightCircleInfQuotientEquiv_apply (hp : p ≠ 0) {u v : Fin 2 → ℤ}
    (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1)) (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (z : ↥(straightCircle (AddCircle p) u ⊓ straightCircle (AddCircle p) v))
    {s t : K} {n : Fin 2 → ℤ} (hn : ∀ i, s * u i + t * v i = n i)
    (hz : straightCircleHom (AddCircle p) u ((s * p : K) : AddCircle p) = z) :
    straightCircleInfQuotientEquiv p hp hu hv hdet z = QuotientAddGroup.mk n := by
  have hdet' : (Matrix.of ![u, v])ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose_of_cons_cons]
  -- The image of `-p t v` is `z` too, since `p (s u + t v) = p n` lies in `p ℤ²`.
  have hτ : straightCircleHom (AddCircle p) v (-((t * p : K) : AddCircle p)) = z := by
    rw [map_neg, ← hz]
    exact (eq_neg_of_add_eq_zero_left (straightCircleHom_add_straightCircleHom_eq_zero p hn)).symm
  -- The kernel point `[(s p, t p)]` is the image of the class of `n`.
  have hQ : Matrix.quotientRangeEquivKerSmulVecHom p _ hdet' hp (QuotientAddGroup.mk n) =
      straightCircleInfEquiv (straightCircleHom_injective hu)
        (straightCircleHom_injective hv) z := by
    have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_map_intCast (K := K) hdet')
    have hA : ((Matrix.of ![u, v])ᵀ.map ((↑) : ℤ → K)) *ᵥ ![s * p, t * p] =
        p • (n · : Fin 2 → K) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, ← hn k]
      ring
    refine Subtype.ext ?_
    rw [Matrix.coe_quotientRangeEquivKerSmulVecHom_mk, Matrix.inv_mulVec_eq_vec hA.symm,
      straightCircleInfEquiv_apply _ _ z hz hτ, neg_neg]
    ext i
    fin_cases i <;> simp
  rw [straightCircleInfQuotientEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply, ← hQ,
    AddEquiv.symm_apply_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]

end AddCircle

end TauCeti
