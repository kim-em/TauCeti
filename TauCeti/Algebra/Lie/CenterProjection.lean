/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection onto the centre along the derived algebra

Let $`L` be a Lie algebra whose centre $`\mathfrak{z}` and derived algebra $`[L, L]` complement one
another, $`L = \mathfrak{z} \oplus [L, L]`, as for reductive Lie algebras and for the Lie algebra of
a compact Lie group. This file studies the projection

$`p_{\mathfrak{z}} : L \to L`

onto $`\mathfrak{z}` along $`[L, L]` ({forward}`LieAlgebra.centerProjection`). It vanishes on
brackets and its values are central, so $`p_{\mathfrak{z}}([x, y]) = 0` and
$`[x, p_{\mathfrak{z}}(y)] = 0`. Every Lie algebra automorphism $`e` of $`L` preserves both the
centre and the derived algebra, and hence commutes with the projection,
$`p_{\mathfrak{z}}(e(x)) = e(p_{\mathfrak{z}}(x))` ({forward}`LieAlgebra.centerProjection_map`).

Against a central element $`z`, an invariant bilinear form $`\Phi`,
$`\Phi([x, y], z) = -\Phi(y, [x, z])`, only sees the central part,
$`\Phi(p_{\mathfrak{z}}(x), z) = \Phi(x, z)`
({forward}`LieAlgebra.apply_centerProjection_left_of_mem_center`).

## Main definitions

* {forward}`LieAlgebra.centerProjection`: the projection $`p_{\mathfrak{z}}` of $`L` onto its centre
  along $`[L, L]`.

## Main results

* {forward}`LieAlgebra.centerProjection_apply_mem_center`,
  {forward}`LieAlgebra.centerProjection_apply_eq_self_iff`,
  {forward}`LieAlgebra.centerProjection_apply_eq_zero_iff`: the range of $`p_{\mathfrak{z}}` is
  $`\mathfrak{z}`, on which it is the identity, and its kernel is $`[L, L]`.
* {forward}`LieAlgebra.centerProjection_lie`, {forward}`LieAlgebra.lie_centerProjection`:
  $`p_{\mathfrak{z}}` kills brackets and its values are central.
* {forward}`LieAlgebra.centerProjection_map`: $`p_{\mathfrak{z}}` commutes with every Lie algebra
  automorphism.
* {forward}`LieAlgebra.apply_centerProjection_of_forall_apply_lie_eq_zero`: a linear map killing
  brackets takes the same value on $`x` and on $`p_{\mathfrak{z}} x`.
* {forward}`LieAlgebra.apply_centerProjection_left_of_mem_center`:
  $`\Phi(p_{\mathfrak{z}}(x), z) = \Phi(x, z)` for an invariant bilinear form $`\Phi` and a central
  $`z`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapters 1–3, Springer, 1989, Chapter I, §6.4
  (reductive Lie algebras: $`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`).
-/

public section

noncomputable section

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (h : IsCompl (center R L) (derivedSeries R L 1))

/-- The *projection $`p_{\mathfrak{z}}` onto the centre* of a Lie algebra
$`L = \mathfrak{z} \oplus [L, L]`, along the derived algebra $`[L, L]`. -/
def centerProjection : L →ₗ[R] L :=
  (center R L).toSubmodule.projection _ (LieSubmodule.isCompl_toSubmodule.mpr h)

/-- The projection onto the centre is Mathlib's projection along the derived algebra. -/
theorem centerProjection_apply (x : L) :
    centerProjection h x =
      (center R L).toSubmodule.projection _ (LieSubmodule.isCompl_toSubmodule.mpr h) x :=
  (rfl)

/-- The projection onto the centre takes central values. -/
theorem centerProjection_apply_mem_center (x : L) : centerProjection h x ∈ center R L :=
  Submodule.projection_apply_mem _ x

/-- The projection onto the centre fixes exactly the central elements. -/
@[simp]
theorem centerProjection_apply_eq_self_iff {x : L} : centerProjection h x = x ↔ x ∈ center R L :=
  Submodule.projection_eq_self_iff _ x

/-- The projection onto the centre vanishes exactly on the derived algebra. -/
@[simp]
theorem centerProjection_apply_eq_zero_iff {x : L} :
    centerProjection h x = 0 ↔ x ∈ derivedSeries R L 1 :=
  Submodule.projection_apply_eq_zero_iff _

/-- The projection onto the centre is idempotent. -/
@[simp]
theorem centerProjection_centerProjection (x : L) :
    centerProjection h (centerProjection h x) = centerProjection h x :=
  (centerProjection_apply_eq_self_iff h).2 (centerProjection_apply_mem_center h x)

/-- *The projection onto the centre kills brackets*: $`p_{\mathfrak{z}}([x, y]) = 0`. -/
@[simp]
theorem centerProjection_lie (x y : L) : centerProjection h ⁅x, y⁆ = 0 :=
  (centerProjection_apply_eq_zero_iff h).2 (lie_mem_derivedSeries_one x y)

/-- *The values of the projection onto the centre are central*: $`[x, p_{\mathfrak{z}}(y)] = 0`. -/
@[simp]
theorem lie_centerProjection (x y : L) : ⁅x, centerProjection h y⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule R _ _ _).1 (centerProjection_apply_mem_center h y) x

/-- *A linear map killing brackets only sees the central part*: if $`f([x, y]) = 0` for all
{lean}`x` and $`y`, then $`f(p_{\mathfrak{z}}(x)) = f(x)`, since $`x - p_{\mathfrak{z}} x` lies in
the derived algebra, which is spanned by brackets. -/
theorem apply_centerProjection_of_forall_apply_lie_eq_zero {M : Type*} [AddCommGroup M]
    [Module R M] {f : L →ₗ[R] M} (hf : ∀ x y : L, f ⁅x, y⁆ = 0) (x : L) :
    f (centerProjection h x) = f x := by
  have hx : x - centerProjection h x ∈ derivedSeries R L 1 :=
    (centerProjection_apply_eq_zero_iff h).1 <| by
      rw [map_sub, centerProjection_centerProjection, sub_self]
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact derivedSeries_one_le_ker f hf hx

/-- *The projection onto the centre commutes with Lie algebra automorphisms*,
$`p_{\mathfrak{z}}(e(x)) = e(p_{\mathfrak{z}}(x))`: an automorphism preserves both the centre and
the derived algebra. -/
theorem centerProjection_map (e : L ≃ₗ⁅R⁆ L) (x : L) :
    centerProjection h (e x) = e (centerProjection h x) := by
  refine Submodule.projection_map_apply_of_mem (R := R) (S := R) _ _ (AddMonoidHom.ofClass e)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
  · -- `e` maps the centre onto the centre.
    rw [LieSubmodule.mem_toSubmodule, ← e.map_center]
    exact LieIdeal.mem_map hy
  · -- `e` maps the derived algebra onto the derived algebra.
    rw [LieSubmodule.mem_toSubmodule, ← LieIdeal.derivedSeries_map_eq 1 e.surjective]
    exact LieIdeal.mem_map hy

/-- *An invariant form only sees the central part against central elements*: if
$`\Phi([x, y], z) = -\Phi(y, [x, z])` for all {lean}`x`, $`y`, {lean}`z`, then
$`\Phi(p_{\mathfrak{z}}(x), z) = \Phi(x, z)` for every central {lean}`z`. -/
theorem apply_centerProjection_left_of_mem_center {Φ : LinearMap.BilinForm R L}
    (hΦ : Φ.lieInvariant L) (x : L) {z : L} (hz : z ∈ center R L) :
    Φ (centerProjection h x) z = Φ x z :=
  -- `Φ ⁅x, y⁆ z = -Φ y ⁅x, z⁆ = 0`, as `z` is central.
  apply_centerProjection_of_forall_apply_lie_eq_zero h (f := Φ.flip z) (fun x y ↦ by
    rw [LinearMap.BilinForm.flip_apply, hΦ, (LieModule.mem_maxTrivSubmodule R _ _ _).1 hz x,
      map_zero, neg_zero]) x

end LieAlgebra
