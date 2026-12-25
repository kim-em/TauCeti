/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
public import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Lehner bar is the adjugate, conjugated by the Fricke matrix

Two different matrices in this development are called "Atkin–Lehner". The Hecke-ring anti-involution
of {module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner` conjugates a transpose by the
_diagonal_ $`w = \operatorname{diag}(1, N)`, and the Fricke matrix of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Matrix` is {forward_lean}`W = !![0, -1; N, 0]`.
Both of those files record that the two matrices are different; neither says how they are related.
This file says how.

The relation is that conjugating the bar by $`W` deletes the transpose and leaves the adjugate:

$`\operatorname{adjugate}(x) = W \cdot \operatorname{bar}(x) \cdot W^{-1}`.

Nothing here is deep — in size two, {name (full := Matrix.adjugate)}`adjugate` is itself a
conjugated transpose, $`\operatorname{adjugate}(g) = J \cdot g^{T} \cdot J^{-1}` for
{forward_lean}`J = !![0, -1; 1, 0]`, so bar and adjugate differ by conjugation by $`J \cdot w^{-1}`,
and that matrix is $`W` up to a scalar, which conjugation does not see. What the identity buys is a
translation: the Petersson adjoint produces {name}`Matrix.GeneralLinearGroup.adjugate`, the
$`\alpha \mapsto (\det \alpha) \cdot \alpha^{-1}` involution of
{module -checked}`TauCeti.NumberTheory.ModularForms.SlashAdjugate`, while the Hecke ring's
commutativity argument is phrased in the bar. The two layers can now be moved between.

## Main results

* {forward}`TauCeti.adjugate_eq_frickeGL_conj_bar`:
  $`\operatorname{adjugate}(x) = W \cdot \operatorname{bar}(x) \cdot W^{-1}` for
  $`x \in \Delta_0(N)`.
* {forward}`TauCeti.bar_eq_inv_frickeGL_conj_adjugate`: the same read the other way,
  $`\operatorname{bar}(x) = W^{-1} \cdot \operatorname{adjugate}(x) \cdot W`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4–3.5.
-/

public section

open Matrix HeckeRing.GL2

namespace TauCeti

variable (N : ℕ)

/-- *The Atkin–Lehner bar is the adjugate, conjugated by the Fricke matrix*:
$`\operatorname{adjugate}(x) = W \cdot \operatorname{bar}(x) \cdot W^{-1}`, where
{forward_lean}`W = !![0, -1; N, 0]`.

The two "Atkin–Lehner" matrices of this development are the diagonal
$`w = \operatorname{diag}(1, N)`, which conjugates the transpose to give the Hecke-ring bar, and
$`W`, the Fricke matrix. Since in size two the adjugate is itself a conjugated transpose, the bar
and the adjugate differ by a single conjugation, and this identifies it. -/
theorem adjugate_eq_frickeGL_conj_bar [NeZero N] {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) :
    x.adjugate = frickeGL ℚ N * (atkinLehnerAntiInvolution N).bar x hx * (frickeGL ℚ N)⁻¹ := by
  obtain ⟨A, hA, -, ⟨c, hc⟩, -⟩ := (mem_Delta0_iff N).mp hx
  refine eq_mul_inv_of_mul_eq (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_adjugate, hA,
    Matrix.adjugate_fin_two, atkinLehnerAntiInvolution_bar_val N hx A hA c hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hc, mul_comm]

/-- *The Atkin–Lehner bar, recovered from the adjugate*:
$`\operatorname{bar}(x) = W^{-1} \cdot \operatorname{adjugate}(x) \cdot W`. This is
{name}`adjugate_eq_frickeGL_conj_bar` read in the other direction. -/
theorem bar_eq_inv_frickeGL_conj_adjugate [NeZero N] {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) :
    (atkinLehnerAntiInvolution N).bar x hx = (frickeGL ℚ N)⁻¹ * x.adjugate * frickeGL ℚ N := by
  rw [adjugate_eq_frickeGL_conj_bar N hx]
  group

end TauCeti
