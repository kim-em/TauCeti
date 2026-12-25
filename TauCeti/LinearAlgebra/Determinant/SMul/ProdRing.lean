/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.ProdRing
public import TauCeti.LinearAlgebra.Determinant.SMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of a scalar action over a product of rings

Let $`V_1` be an $`E_1`-module and $`V_2` an $`E_2`-module, both with a commuting action of a
semiring $`k`. The product ring $`E_1 \times E_2` acts on $`V_1 \times V_2` componentwise
({name}`TauCeti.prodModule`), commuting with the diagonal action of $`k`. If $`V_1` and $`V_2` are
free of the same finite rank $`n`, then $`V_1 \times V_2` is free over $`E_1 \times E_2`
({name}`TauCeti.free_prodModule`, with basis {name}`Module.Basis.prodModule`), and the determinant
of the scalar action is computed componentwise:

$`\det_{E_1 \times E_2}(a | V_1 \times V_2) = (\det_{E_1}(a | V_1), \det_{E_2}(a | V_2))`

({forward}`TauCeti.smulDet_prodModule`). If the ranks differ, $`V_1 \times V_2` is not free over
$`E_1 \times E_2` and its determinant is the junk value $`1`; the equal-rank hypothesis excludes
this.

## Main results

* {forward}`TauCeti.det_prodModule`: the determinant of an $`(E_1 \times E_2)`-linear map acting
  componentwise.
* {forward}`TauCeti.smulDet_prodModule`: the determinant of the scalar action is computed
  componentwise.
-/

public section

attribute [local instance] TauCeti.prodModule TauCeti.smulCommClass_prodModule

namespace TauCeti

variable {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂] {V₁ V₂ : Type*} [AddCommGroup V₁]
  [AddCommGroup V₂] [Module E₁ V₁] [Module E₂ V₂]

/-- *The determinant over a product of rings.* If {lean}`V₁` and {lean}`V₂` are free of the same
finite rank, an $`(E_1 \times E_2)`-linear map {lean}`f` of $`V_1 \times V_2` with components
{lean}`f₁`, {lean}`f₂` ({lean}`∀ v, f v = (f₁ v.1, f₂ v.2)`) has determinant
$`(\det f_1, \det f_2)`. -/
theorem det_prodModule [Nontrivial E₁] [Nontrivial E₂] [Module.Free E₁ V₁] [Module.Finite E₁ V₁]
    [Module.Free E₂ V₂] [Module.Finite E₂ V₂] (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (f : V₁ × V₂ →ₗ[E₁ × E₂] V₁ × V₂) (f₁ : V₁ →ₗ[E₁] V₁) (f₂ : V₂ →ₗ[E₂] V₂)
    (hf : ∀ v, f v = (f₁ v.1, f₂ v.2)) :
    LinearMap.det f = (LinearMap.det f₁, LinearMap.det f₂) := by
  classical
  let b₁ := Module.finBasisOfFinrankEq E₁ V₁ rfl
  let b₂ := Module.finBasisOfFinrankEq E₂ V₂ h.symm
  let b := b₁.prodModule b₂
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₂]
  refine Prod.ext ((RingHom.map_det (RingHom.fst E₁ E₂) _).trans ?_)
    ((RingHom.map_det (RingHom.snd E₁ E₂) _).trans ?_) <;>
  · congr 1
    ext i j
    simp [b, LinearMap.toMatrix_apply, hf]

variable {k : Type*} [Semiring k] [Module k V₁] [Module k V₂] [SMulCommClass E₁ k V₁]
  [SMulCommClass E₂ k V₂]

/-- *The determinant of the scalar action over a product of rings.* If {lean}`V₁` and {lean}`V₂` are
free of the same finite rank over nontrivial {lean}`E₁` and {lean}`E₂`, then for $`a \in k`,
$`\det_{E_1 \times E_2}(a | V_1 \times V_2) = (\det_{E_1}(a | V_1), \det_{E_2}(a | V_2))`. -/
theorem smulDet_prodModule [Nontrivial E₁] [Nontrivial E₂] [Module.Free E₁ V₁] [Module.Finite E₁ V₁]
    [Module.Free E₂ V₂] [Module.Finite E₂ V₂] (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (a : k) :
    smulDet (E₁ × E₂) k (V₁ × V₂) a = (smulDet E₁ k V₁ a, smulDet E₂ k V₂ a) := by
  have : SMulCommClass k E₁ V₁ := .symm E₁ k V₁
  have : SMulCommClass k E₂ V₂ := .symm E₂ k V₂
  have : SMulCommClass k (E₁ × E₂) (V₁ × V₂) := .symm (E₁ × E₂) k (V₁ × V₂)
  rw [smulDet_apply, smulDet_apply, smulDet_apply]
  exact det_prodModule h _ _ _ fun v ↦ by simp [Prod.smul_def]

end TauCeti
