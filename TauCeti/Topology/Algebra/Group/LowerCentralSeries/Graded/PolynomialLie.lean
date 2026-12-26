/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AEval
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.LieRing
import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded Lie algebra of the lower $`p`-series over $`\mathbb{F}_p[\pi]`, for odd $`p`

For odd $`p` the $`p`-power operator $`\pi : gr_k(G) \to gr_{k+1}(G)` on the graded pieces of the
lower $`p`-series is additive in every degree, including degree zero
({name}`TauCeti.gradedPow_add_zero_of_odd`), and it commutes with the graded bracket in every degree
({name}`TauCeti.gradedPow_gradedBracket_left_of_odd`,
{name}`TauCeti.gradedPow_gradedBracket_right_of_odd`). Assembled over all degrees, $`\pi` is
therefore a {forward_lean}`ZMod p`-linear endomorphism of degree one of the graded Lie algebra
$`\bigoplus k, gr_k(G)` that commutes with every inner derivation:

  $`\pi[x, y] = [\pi(x), y] = [x, \pi(y)]`.

So $`\bigoplus k, gr_k(G)` is a Lie algebra over the polynomial ring $`\mathbb{F}_p[\pi]`, with the
indeterminate acting by $`\pi`. The $`\mathbb{F}_p[\pi]`-module is Mathlib's {name}`Module.AEval'`
of the endomorphism $`\pi`, the $`R[X]`-module attached to an $`R`-linear endomorphism, and the Lie
algebra structure is the general one of {name}`TauCeti.Module.AEval'.lieAlgebra` for an endomorphism
commuting with inner derivations.

For $`p = 2` the construction fails in general: in degree zero $`\pi` is additive only up to the
bracket ({name}`TauCeti.gradedPow_add_zero_of_two`), and this defect can be nonzero; it is for a
free pro-$`2` group of rank two
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.Graded")}`TauCeti.gradedPow_freeProP_two_not_additive`).
This is why the dyadic Demushkin relators need separate treatment.

## Main definitions

* {forward}`TauCeti.gradedPowLinearMap`: $`\pi`, a $`\operatorname{ZMod}(p)`-linear map from
  $`gr_k(G)` to $`gr_{k+1}(G)`, for odd $`p`.
* {forward}`TauCeti.gradedPowEnd`: $`\pi` on the direct sum $`\bigoplus k, gr_k(G)`, of degree one.
* The {name}`LieAlgebra` over $`(\operatorname{ZMod}(p))[X]` instance on {name}`Module.AEval'` of
  {forward}`TauCeti.gradedPowEnd` applied to $`p`, $`G` and the oddness hypothesis hp.

## Main results

* {forward}`TauCeti.gradedPowEnd_of`: $`\pi` sends a homogeneous element of degree $`k` to its
  $`p`-power class, of degree $`k + 1`.
* {forward}`TauCeti.gradedPowEnd_lie_left`, {forward}`TauCeti.gradedPowEnd_lie_right`: $`\pi`
  commutes with the bracket.
* {forward}`TauCeti.aeval_gradedPowEnd_lie_right`: so does every polynomial in $`\pi`.

## References

* J. Labute, _Classification of Demushkin groups_, Canadian J. Math. 19 (1967), §1,
  Propositions 1 and 2.
* M. Lazard, _Sur les groupes nilpotents et les anneaux de Lie_, Ann. Sci. École Norm. Sup. 71
  (1954).
-/

public section

open DirectSum Polynomial

namespace TauCeti

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### The operator $`\pi` as a linear map -/

variable (p G) in
/-- *The {lean}`p`-power operator $`\pi : gr_k(G) \to gr_{k+1}(G)` as a {lean}`ZMod p`-linear map*,
for odd {lean}`p`. It is additive in degree zero by {name}`TauCeti.gradedPow_add_zero_of_odd` and
above degree zero by {name}`TauCeti.gradedPow_add_of_one_le`, and commutes with scalars in every
degree. -/
def gradedPowLinearMap (hp : Odd p) (k : ℕ) :
    gradedPiece p G k →ₗ[ZMod p] gradedPiece p G (k + 1) where
  toFun := gradedPow p G k
  map_add' x y := by
    rcases k with _ | k
    · exact gradedPow_add_zero_of_odd hp x y
    · exact gradedPow_add_of_one_le (by omega) x y
  map_smul' := gradedPow_smul

@[simp]
theorem gradedPowLinearMap_apply (hp : Odd p) {k : ℕ} (x : gradedPiece p G k) :
    gradedPowLinearMap p G hp k x = gradedPow p G k x :=
  (rfl)

variable (p G) in
/-- *The {lean}`p`-power operator $`\pi` on the graded Lie algebra* $`\bigoplus k, gr_k(G)`, for odd
{lean}`p`: the {lean}`ZMod p`-linear endomorphism of degree one which on $`gr_k(G)` is
{name}`TauCeti.gradedPowLinearMap` applied to {lean}`p`, {lean}`G`, {lean}`hp` and $`k`
({forward}`TauCeti.gradedPowEnd_of`). -/
def gradedPowEnd (hp : Odd p) : Module.End (ZMod p) (⨁ k, gradedPiece p G k) :=
  toModule (ZMod p) ℕ _ fun k => lof (ZMod p) ℕ (gradedPiece p G) (k + 1) ∘ₗ
    gradedPowLinearMap p G hp k

/-- *$`\pi` has degree one*: it sends a homogeneous element of degree {lean}`k` to its
{lean}`p`-power class, of degree $`k + 1`. -/
@[simp]
theorem gradedPowEnd_of (hp : Odd p) {k : ℕ} (x : gradedPiece p G k) :
    gradedPowEnd p G hp (of (gradedPiece p G) k x) =
      of (gradedPiece p G) (k + 1) (gradedPow p G k x) := by
  rw [gradedPowEnd, ← lof_eq_of (ZMod p), toModule_lof, LinearMap.comp_apply,
    gradedPowLinearMap_apply, lof_eq_of]

/-! ### $`\pi` against the bracket -/

/-- *$`\pi` commutes with the bracket on the left*, for odd {lean}`p`: $`\pi[x, y] = [\pi(x), y]` on
$`\bigoplus k, gr_k(G)`. On homogeneous elements this is
{name}`TauCeti.gradedPow_gradedBracket_left_of_odd`. -/
theorem gradedPowEnd_lie_left (hp : Odd p) (x y : ⨁ k, gradedPiece p G k) :
    gradedPowEnd p G hp ⁅x, y⁆ = ⁅gradedPowEnd p G hp x, y⁆ := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_lie, map_zero]
  | add x x' hx hx' => simp only [add_lie, map_add, hx, hx']
  | of j a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [lie_zero, map_zero]
    | add y y' hy hy' => simp only [lie_add, map_add, hy, hy']
    | of k b =>
      rw [of_lie_of, gradedPowEnd_of, gradedPowEnd_of, of_lie_of,
        gradedPow_gradedBracket_left_of_odd hp, of_gradedCast]

/-- *$`\pi` commutes with the bracket on the right*, for odd {lean}`p`: $`\pi[x, y] = [x, \pi(y)]`
on $`\bigoplus k, gr_k(G)`. On homogeneous elements this is
{name}`TauCeti.gradedPow_gradedBracket_right_of_odd`. -/
theorem gradedPowEnd_lie_right (hp : Odd p) (x y : ⨁ k, gradedPiece p G k) :
    gradedPowEnd p G hp ⁅x, y⁆ = ⁅x, gradedPowEnd p G hp y⁆ := by
  rw [← lie_skew, map_neg, gradedPowEnd_lie_left, lie_skew]

/-- *Every polynomial in $`\pi` commutes with the bracket*, for odd {lean}`p`:
$`f(\pi)[x, y] = [x, f(\pi)(y)]` for $`f \in \mathbb{F}_p[X]`. This is the
$`\mathbb{F}_p[\pi]`-bilinearity of the bracket. -/
theorem aeval_gradedPowEnd_lie_right (hp : Odd p) (f : (ZMod p)[X])
    (x y : ⨁ k, gradedPiece p G k) :
    aeval (gradedPowEnd p G hp) f ⁅x, y⁆ = ⁅x, aeval (gradedPowEnd p G hp) f y⁆ :=
  Module.End.aeval_lie_right_of_lie_right (gradedPowEnd_lie_right hp) f x y

/-! ### The $`\mathbb{F}_p[\pi]`-Lie algebra -/

/-- *The graded Lie algebra over $`\mathbb{F}_p[\pi]`*, for odd {lean}`p`: on
{lean}`Module.AEval' (gradedPowEnd p G hp)`, where the indeterminate {name}`X` acts by $`\pi`
({name}`Module.AEval'.X_smul_of`), the bracket of the graded Lie ring is
$`\mathbb{F}_p[\pi]`-bilinear, because $`\pi` commutes with the bracket
({name}`TauCeti.gradedPowEnd_lie_right`). -/
noncomputable instance (hp : Odd p) :
    LieAlgebra (ZMod p)[X] (Module.AEval' (gradedPowEnd p G hp)) :=
  Module.AEval'.lieAlgebra (gradedPowEnd_lie_right hp)

end TauCeti
