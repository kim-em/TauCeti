/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SymmetricPower.ProjectiveLine
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Sym.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Topology.Algebra.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric power of the Riemann sphere is complex projective space

The binary form {name}`Sym.binaryForm` sends an unordered $`n`-tuple of points $`[v_{i0} : v_{i1}]`
of the projective line $`\mathbb{P}^1 = \mathbb{P}(K, \operatorname{Fin}(2) \to K)` to the point of
$`\mathbb{P}^n = \mathbb{P}(K, \operatorname{Fin}(n + 1) \to K)` given by the coefficients of
$`\prod_i (v_{i1} X - v_{i0} Y)`. Those coefficients are polynomial in the homogeneous coordinates
$`v_i` ({forward}`TauCeti.continuous_binaryFormCoeff`), and a tuple of points of $`\mathbb{P}^1`
lifts locally to a tuple of nonzero vectors because the quotient map
$`(\operatorname{Fin}(n) \to K^2 \setminus 0) \to (\operatorname{Fin}(n) \to \mathbb{P}^1)` is an
open quotient map. So the binary form is continuous for the quotient topology of the symmetric
power, over any topological field ({forward}`Sym.continuous_binaryForm`).

Over $`\mathbb{C}` the binary form is a bijection ({name}`Sym.binaryFormEquiv`), the symmetric power
of the compact space $`\mathbb{C}P^1` is compact, and $`\mathbb{C}P^n` is Hausdorff, so it is a
homeomorphism {forward}`Sym.binaryFormHomeomorph` from $`\operatorname{Sym}^n(\mathbb{C}P^1)` to
$`\mathbb{C}P^n`. This is the topological identification of the $`n`-th symmetric power of the
Riemann sphere with complex projective $`n`-space. On the tuples of finite points
it is the elementary symmetric chart {name}`Sym.coeffEquiv`, whose topological form is
{name (scope := "TauCeti.Analysis.Polynomial.SymmetricPower")}`Sym.coeffHomeomorph`, followed by the
inverse of the standard affine chart of $`\mathbb{C}P^n` at the top coordinate
({name}`Sym.binaryForm_map_eq_affineChart_symm_coeffEquiv`).

## Main declarations

* {forward}`TauCeti.continuous_binaryFormCoeff`: the coefficients of
  $`\prod_i (v_{i1} X - v_{i0} Y)` depend continuously on the vectors $`v_i`.
* {forward}`Sym.continuous_binaryForm`: the binary form of an unordered tuple of points of the
  projective line depends continuously on the tuple.
* {forward}`Sym.binaryFormHomeomorph`: the homeomorphism from
  $`\operatorname{Sym}(\mathbb{C}P^1, n)` onto $`\mathbb{C}P^n`.

## References

* I. G. Macdonald, _Symmetric products of an algebraic curve_, Topology *1* (1962), 319–343, for the
  symmetric products of curves, of which $`\operatorname{Sym}^n(\mathbb{P}^1) \cong \mathbb{P}^n` is
  the genus-zero case.
-/

public section

open Polynomial Projectivization Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

/-- The coefficients of the binary form $`\prod_i (v_{i1} X - v_{i0} Y)` are continuous in the
vectors $`v_i`: each is a polynomial in their coordinates. -/
theorem continuous_binaryFormCoeff :
    Continuous (binaryFormCoeff : (Fin n → Fin 2 → R) → Fin (n + 1) → R) := by
  refine continuous_pi fun k => continuous_iff_continuousAt.2 fun v₀ => ?_
  simp only [binaryFormCoeff_apply]
  refine Polynomial.continuousAt_coeff_prod
    (f := fun i (v : Fin n → Fin 2 → R) => C (v i 1) * X - C (v i 0)) Finset.univ
    fun i _ j _ => ?_
  simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
  split_ifs <;> exact Continuous.continuousAt (by fun_prop)

end TauCeti

namespace Sym

open TauCeti

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}

/-- *The binary form is continuous*: the point of $`\mathbb{P}^n` of the binary form of an unordered
{lean}`n`-tuple of points of the projective line depends continuously on the tuple. -/
theorem continuous_binaryForm :
    Continuous (binaryForm : Sym (ℙ K (Fin 2 → K)) n → ℙ K (Fin (n + 1) → K)) := by
  rw [Sym.continuous_iff_comp_ofFn]
  -- lift a tuple of points of `ℙ¹` to a tuple of nonzero vectors, through an open quotient map
  have hq : IsQuotientMap (Pi.map fun _ : Fin n => mk' K (V := Fin 2 → K)) :=
    (IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_mk').isQuotientMap
  rw [hq.continuous_iff]
  have h : (binaryForm ∘ ofFn) ∘ Pi.map (fun _ : Fin n => mk' K (V := Fin 2 → K)) =
      fun w => Projectivization.mk K (binaryFormCoeff fun i => (w i : Fin 2 → K))
        (binaryFormCoeff_ne_zero fun i => (w i).property) := by
    funext w
    exact binaryForm_ofFn_mk (fun i => (w i : Fin 2 → K)) fun i => (w i).property
  rw [h]
  exact continuous_mk (continuous_binaryFormCoeff.comp (by fun_prop)) _

/-- *The symmetric power of the Riemann sphere is complex projective space*: the binary form is a
homeomorphism from the {lean}`n`-th symmetric power of $`\mathbb{C}P^1` onto $`\mathbb{C}P^n`. It is
a continuous bijection from a compact space onto a Hausdorff space. -/
noncomputable def binaryFormHomeomorph : Sym (ℙ ℂ (Fin 2 → ℂ)) n ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ) :=
  Continuous.homeoOfEquivCompactToT2 (f := binaryFormEquiv)
    (by rw [coe_binaryFormEquiv]; exact continuous_binaryForm)

@[simp]
theorem coe_binaryFormHomeomorph :
    ⇑(binaryFormHomeomorph (n := n)) = binaryForm := by
  rw [← coe_binaryFormEquiv, ← Homeomorph.coe_toEquiv, binaryFormHomeomorph,
    Continuous.toEquiv_homeoOfEquivCompactToT2]

end Sym
