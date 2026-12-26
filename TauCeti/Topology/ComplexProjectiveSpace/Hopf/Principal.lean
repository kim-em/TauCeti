/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Topology.FiberBundle.MapFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# The topological principal Hopf bundle

The Hopf projection {forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk n` from the unit sphere
of $`\mathbb{C}^{n+1}` to $`\mathrm{CP}^n` is a principal {name}`Circle`-bundle for the right action
$`v \cdot u = u \cdot v`. The atlas
{forward (full := TauCeti.ComplexProjectiveSpace.hopfAtlas)}`hopfAtlas` uses the standard affine
Hopf charts {forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`hopfTrivialization` (Hatcher,
_Algebraic Topology_, §4.2, Example 4.45). The construction
{name (full := TauCeti.MapFiber.Atlas.principalBundle)}`MapFiber.Atlas.principalBundle` equips the
native fibres of {forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk n` with the
principal-bundle structure
{forward (full := TauCeti.ComplexProjectiveSpace.hopfPrincipalBundle)}`hopfPrincipalBundle`. Open
the scope {name}`TauCeti.ComplexProjectiveSpace` to use the bundle and action instances.

{name}`Circle` unfolds to the carrier of {lean}`Submonoid.unitSphere ℂ`, namely
$`\operatorname{sphere}(0 : \mathbb{C}, 1)`. The atlas and the right action use this same subtype.
-/

public noncomputable section

open Bundle Metric MulOpposite Set
open scoped RightActions

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

local notation "Sph" => sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

/-- The atlas of the Hopf projection consists of the Hopf charts over all affine opens. -/
def hopfAtlas (n : ℕ) : MapFiber.Atlas Circle (mk n) :=
  MapFiber.Atlas.ofSet (range fun k : Fin (n + 1) ↦ hopfTrivialization k) fun b ↦ by
    obtain ⟨k, hk⟩ := exists_mem_affineOpen b
    exact ⟨hopfTrivialization k, mem_range_self k, by simpa using hk⟩

/-- The atlas of the Hopf projection consists precisely of the standard Hopf charts. -/
@[simp]
theorem hopfAtlas_charts (n : ℕ) :
    (hopfAtlas n).charts = range (hopfTrivialization (n := n)) :=
  MapFiber.Atlas.charts_ofSet _ _

/-- The right circle action on the Hopf sphere is the unit sphere action, using the
definitional equality of {name}`Circle` with {lean}`sphere (0 : ℂ) 1`. -/
scoped instance hopfRightAction : MulAction Circleᵐᵒᵖ Sph :=
  inferInstanceAs (MulAction (sphere (0 : ℂ) 1)ᵐᵒᵖ Sph)

/-- Right multiplication by {lean}`u` on the Hopf sphere is scalar multiplication by {lean}`u`. -/
@[simp]
theorem hopfRightAction_op_smul (u : Circle) (v : Sph) : op u • v = u • v := by
  let c : sphere (0 : ℂ) 1 := u
  apply Subtype.ext
  calc
    (op u • v).val = (v : EuclideanSpace ℂ (Fin (n + 1))) <• (c : ℂ) :=
      Sphere.coe_op_sphere_smul (op c) v
    _ = (u • v).val := by
      rw [Circle.coe_smul_sphere]
      ext1 i
      simpa only [PiLp.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op, smul_eq_mul] using
        mul_comm (v.val i) (u : ℂ)

/-- The right circle action preserves the Hopf projection. -/
@[simp]
theorem mk_hopfRightAction_smul (u : Circleᵐᵒᵖ) (v : Sph) : mk n (u • v) = mk n v := by
  rw [← op_unop u, hopfRightAction_op_smul, mk_circle_smul]

/-- The fibres of the Hopf projection with their inherited topology form a circle bundle. -/
scoped instance hopfFiberBundle : FiberBundle Circle (MapFiber (mk n)) :=
  (hopfAtlas n).fiberBundle

/-- Each affine Hopf trivialization belongs to the atlas on the fibres of the Hopf projection. -/
theorem hopfTrivialization_mem_trivializationAtlas (k : Fin (n + 1)) :
    (hopfTrivialization k).toMapFiber ∈ trivializationAtlas Circle (MapFiber (mk n)) :=
  ((hopfAtlas n).mem_trivializationAtlas_iff _).2
    ⟨hopfTrivialization k, hopfAtlas_charts n ▸ mem_range_self k, rfl⟩

/-- The action by circle scalars preserves each fibre of the Hopf projection. -/
scoped instance hopfFiberAction (b : ComplexProjectiveSpace n) :
    MulAction Circleᵐᵒᵖ (MapFiber (mk n) b) := MapFiber.mulAction mk_hopfRightAction_smul b

/-- The Hopf bundle is principal for the right action by circle scalars. -/
scoped instance hopfPrincipalBundle : PrincipalBundle Circle (MapFiber (mk n)) :=
  (hopfAtlas n).principalBundle mk_hopfRightAction_smul fun t ht v hv u ↦ by
    obtain ⟨k, rfl⟩ := (hopfAtlas_charts n ▸ ht)
    rw [hopfRightAction_op_smul, mul_comm]
    let u' : sphere (0 : ℂ) 1 := u
    exact hopfTrivialization_snd_smul u' (by simpa using hv)

end TauCeti.ComplexProjectiveSpace
