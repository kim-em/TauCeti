/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Geometry.Symplectic.JHolomorphic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A genuinely nonlinear constant-structure $`J`-holomorphic map

The whole {name}`TauCeti.IsConstStructureJHolomorphic` family is so far only ever instantiated at
the identity, the constants, and continuous real-linear maps. This file records an acceptance
example that the predicate is not vacuous on its intended nonlinear content: the complex squaring
map $`z \mapsto z^2`, written in real coordinates $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}`
as $`(x, y) \mapsto (x^2 - y^2, 2xy)`, is globally constant-structure $`J`-holomorphic for the
standard structure {forward_lean (ns := TauCeti)}`AlmostComplexStructure.product ℝ`,
$`(s, t) \mapsto (-t, s)`, on both source and target, even though it is genuinely nonlinear.

This rules out a vacuous definition: the constant-structure Cauchy--Riemann equation
$`df \circ J = J' \circ df` really does hold for a map whose derivative varies from point to point,
so the predicate captures ordinary complex differentiability and is not accidentally restricted to
the linear instances.

The proof is the pointwise linear algebra behind the Cauchy--Riemann equations: the Frechet
derivative of $`z \mapsto z^2` at $`a` is the real-linear map
$`(u, v) \mapsto (2a_1u - 2a_2v, 2a_2u + 2a_1v)`, which is multiplication by $`2a` in the
identification $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` and therefore commutes with the
standard structure.

## Main declarations

* {forward}`TauCeti.sqMap`: the real-coordinate squaring map $`(x, y) \mapsto (x^2 - y^2, 2xy)`.
* {forward}`TauCeti.not_isLinearMap_sqMap`: {forward (full := TauCeti.sqMap)}`sqMap` is genuinely
  nonlinear.
* {forward}`TauCeti.isConstStructureJHolomorphicAt_sqMap` and
  {forward}`TauCeti.isConstStructureJHolomorphic_sqMap`: {forward (full := TauCeti.sqMap)}`sqMap` is
  constant-structure $`J`-holomorphic at every point, hence globally.

The Cauchy--Riemann sign convention matches McDuff--Salamon, *J-holomorphic Curves and Symplectic
Topology*, Section 2.1: $`du \circ j = J \circ du`.
-/

public section

namespace TauCeti

/-- The complex squaring map $`z \mapsto z^2` on $`\mathbb{R}^2`, written in real coordinates under
the identification $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` as
$`(x, y) \mapsto (x^2 - y^2, 2xy)`. -/
def sqMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 - p.2 ^ 2, 2 * (p.1 * p.2))

@[simp]
lemma sqMap_apply (p : ℝ × ℝ) : sqMap p = (p.1 ^ 2 - p.2 ^ 2, 2 * (p.1 * p.2)) :=
  (rfl)

/-- {name}`sqMap` is genuinely nonlinear: it does not commute with scalar multiplication, so it is
not one of the linear instances of the constant-structure $`J`-holomorphic predicate. -/
lemma not_isLinearMap_sqMap : ¬ IsLinearMap ℝ sqMap := by
  intro h
  have hkey := h.map_smul 2 (1, 0)
  simp only [sqMap_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hkey
  norm_num at hkey

/-- The complex squaring map is constant-structure $`J`-holomorphic at every point of
$`\mathbb{R}^2` for the standard almost complex structure on source and target. -/
theorem isConstStructureJHolomorphicAt_sqMap (a : ℝ × ℝ) :
    IsConstStructureJHolomorphicAt (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) sqMap a := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) a :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) a :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  -- The two real coordinate functions of `z ↦ z²` and their Frechet derivatives.
  have hg := HasFDerivAt.sub (HasFDerivAt.pow hfst 2) (HasFDerivAt.pow hsnd 2)
  have hh := HasFDerivAt.const_mul (HasFDerivAt.mul hfst hsnd) 2
  have hf := HasFDerivAt.prodMk hg hh
  refine isConstStructureJHolomorphicAt_of_hasFDerivAt hf ?_
  -- The derivative is multiplication by `2a` in `ℝ × ℝ ≅ ℂ`, so it commutes with the structure.
  rw [isComplexLinearMap_iff_apply]
  intro v
  apply Prod.ext <;>
    simp [AlmostComplexStructure.product_apply] <;> ring

/-- The complex squaring map is globally constant-structure $`J`-holomorphic for the standard almost
complex structure on source and target. -/
theorem isConstStructureJHolomorphic_sqMap :
    IsConstStructureJHolomorphic (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) sqMap :=
  isConstStructureJHolomorphic_of_forall isConstStructureJHolomorphicAt_sqMap

end TauCeti
