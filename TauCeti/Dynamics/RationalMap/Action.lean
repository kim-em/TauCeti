/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.Algebra.Group.End
public import TauCeti.Dynamics.RationalMap.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.LinearAlgebra.Projectivization.Forms
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of a rational map on the points of the projective line

A rational self-map $`f` of $`\mathbb{P}^1` over a field $`K` with homogeneous lift
$`F = (F_0, F_1)` acts on the points of
$`\mathbb{P}^1(K) = \mathbb{P}(K, \operatorname{Fin}(2) \to K)` by
$`[x] \mapsto [F(x)] = [F_0(x) : F_1(x)]`. This is well defined because $`F(x) \ne 0` for $`x \ne 0`
and $`F(c x) = c^d F(x)`, and it does not depend on the lift, since scaling $`F` by $`c \in K^x`
scales $`F(x)` by $`c`. Composition of lifts evaluates as composition of maps, so the action is a
monoid homomorphism {forward}`TauCeti.RationalMap.toEnd` from the monoid of rational maps to the
monoid {name}`Function.End` of self-maps of $`\mathbb{P}^1(K)`. In particular the point
map of the $`n`-th power $`f^n` is the $`n`-th iterate of the point map of $`f`, which is what
orbits, periodic points and preperiodic points of $`f` are taken with respect to.

Over an infinite field a rational map is determined by its action on $`\mathbb{P}^1(K)`: if lifts
$`F` and $`G` give the same point everywhere, then $`F_0 G_1 - G_0 F_1` vanishes at every $`(t, 1)`,
so the dehomogenizations satisfy $`F_0(X, 1) G_1(X, 1) = G_0(X, 1) F_1(X, 1)`, and this identity
determines a map of positive degree ({name}`TauCeti.RationalMap.mk_eq_mk_of_aeval_X_one_mul_eq`).
Over a finite field $`K` with $`q` elements this fails: $`z \mapsto z^q` fixes every point of
$`\mathbb{P}^1(K)` but is not the identity map, as its degree is $`q`. So the action is injective
exactly when $`K` is infinite.

## Main definitions

* {forward}`TauCeti.RationalMap.toEnd`: the action of rational maps on $`\mathbb{P}^1(K)`, as a
  monoid homomorphism from {name}`TauCeti.RationalMap` $`K` to {name}`Function.End` of
  $`\mathbb{P}(K, \operatorname{Fin}(2) \to K)`.

## Main results

* {forward}`TauCeti.RationalMap.toEnd_mk`: the class of a lift $`F` sends $`[x]` to $`[F(x)]`.
* {forward}`TauCeti.RationalMap.toEnd_mul_apply`, {forward}`TauCeti.RationalMap.toEnd_pow`: the
  action of a composite is the composite of the actions, and $`f^n` acts by the $`n`-th iterate.
* {forward}`TauCeti.RationalMap.toEnd_ofPolynomial_mk`,
  {forward}`TauCeti.RationalMap.toEnd_ofPolynomial_mk_one_zero`: the polynomial map
  $`z \mapsto p(z)` sends $`[x : 1]` to $`[p(x) : 1]`, and fixes $`\infty = [1 : 0]` when $`p` has
  positive degree.
* {forward}`TauCeti.RationalMap.toEnd_mk_ofConst`, {forward}`TauCeti.RationalMap.toEnd_mk_ofGL`: a
  constant map sends every point to its value, and the map of $`\gamma \in \operatorname{GL}_2(K)`
  acts by $`\gamma`.
* {forward}`TauCeti.RationalMap.toEnd_injective`: over an infinite field a rational map is
  determined by its action on $`\mathbb{P}^1(K)`.
* {forward}`TauCeti.RationalMap.toEnd_ofPolynomial_X_pow_card`: over a finite field with $`q`
  elements, $`z \mapsto z^q` acts as the identity.
* {forward}`TauCeti.RationalMap.toEnd_injective_iff`: the action is injective exactly when $`K` is
  infinite.

## References

* J. H. Silverman, _Lecture Notes on Arithmetic Dynamics_, Arizona Winter School (2010), §2.1.
* R. Rumely, _The minimal resultant locus_, Acta Arith. 169 (2015), §0.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization Polynomial

namespace TauCeti

namespace RationalMap

variable {K : Type*} [Field K] {d e : ℕ}

/-- The self-map $`[x] \mapsto [F(x)]` of $`\mathbb{P}^1(K)` induced by a homogeneous lift
{lean}`F`. -/
private noncomputable def pointMap (F : HomogeneousLift K d) :
    ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) :=
  projectiveFormsMap F.forms F.isHomogeneous_forms fun x hx ↦
    funext (F.eval_apply x) ▸ F.eval_ne_zero hx

private theorem pointMap_mk (F : HomogeneousLift K d) {x : Fin 2 → K} (hx : x ≠ 0) :
    pointMap F (Projectivization.mk K x hx) =
      Projectivization.mk K (F.eval x) (F.eval_ne_zero hx) := by
  rw [pointMap, projectiveFormsMap_mk]
  congr 1
  exact (funext (F.eval_apply x)).symm

/-- Scaling a lift does not change its map of $`\mathbb{P}^1(K)`. -/
private theorem pointMap_smul (c : Kˣ) (F : HomogeneousLift K d) :
    pointMap (c • F) = pointMap F := by
  funext P
  induction P using Projectivization.ind with | h x hx =>
  rw [pointMap_mk, pointMap_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨c, by rw [HomogeneousLift.smul_eval, Units.smul_def]⟩

/-- The point map of a rational map, descended from the point maps of its lifts. -/
private noncomputable def toEndFun : RationalMap K → ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) :=
  lift (fun _ F ↦ pointMap F) fun _ ↦ pointMap_smul

private theorem toEndFun_mk (F : HomogeneousLift K d) : toEndFun (mk F) = pointMap F :=
  lift_mk _ _ F

private theorem toEndFun_one : toEndFun (1 : RationalMap K) = id := by
  funext P
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_id, toEndFun_mk, pointMap_mk, id_eq]
  congr 1
  exact HomogeneousLift.eval_id x

private theorem toEndFun_mul (f g : RationalMap K) :
    toEndFun (f * g) = toEndFun f ∘ toEndFun g := by
  induction f with | mk d F => induction g with | mk e G =>
  funext P
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_comp, toEndFun_mk, toEndFun_mk, toEndFun_mk, Function.comp_apply, pointMap_mk,
    pointMap_mk, pointMap_mk]
  congr 1
  exact HomogeneousLift.eval_comp F G x

/-- The *action of rational maps on $`\mathbb{P}^1(K)`*: the rational map with lift $`F` sends the
point $`[x]` to $`[F(x)] = [F_0(x) : F_1(x)]`. It is a monoid homomorphism to
{lean}`Function.End (ℙ K (Fin 2 → K))`, whose multiplication is composition, so the $`n`-th
power of a map acts by the $`n`-th iterate of its action
({forward}`TauCeti.RationalMap.toEnd_pow`). -/
noncomputable def toEnd : RationalMap K →* Function.End (ℙ K (Fin 2 → K)) where
  toFun := toEndFun
  map_one' := toEndFun_one
  map_mul' := toEndFun_mul

/-- The rational map with lift {lean}`F` sends $`[x]` to $`[F(x)] = [F_0(x) : F_1(x)]`. -/
@[simp]
theorem toEnd_mk (F : HomogeneousLift K d) {x : Fin 2 → K} (hx : x ≠ 0) :
    toEnd (mk F) (Projectivization.mk K x hx) =
      Projectivization.mk K (F.eval x) (F.eval_ne_zero hx) :=
  (congrFun (toEndFun_mk F) _).trans (pointMap_mk F hx)

/-- The action of a composite $`f \cdot g` is the composite of the actions: first {lean}`g`, then
{lean}`f`. -/
theorem toEnd_mul_apply (f g : RationalMap K) (P : ℙ K (Fin 2 → K)) :
    toEnd (f * g) P = toEnd f (toEnd g P) :=
  congrFun (toEndFun_mul f g) P

/-- *The {lean}`n`-th power of a rational map acts by the {lean}`n`-th iterate of its action.* -/
theorem toEnd_pow (f : RationalMap K) (n : ℕ) : toEnd (f ^ n) = (toEnd f)^[n] :=
  funext fun P ↦ by rw [map_pow, Function.End.pow_apply]

/-- The constant map with value $`[c]` sends every point of $`\mathbb{P}^1(K)` to $`[c]`. -/
@[simp]
theorem toEnd_mk_ofConst (c : Fin 2 → K) (hc : c ≠ 0) (P : ℙ K (Fin 2 → K)) :
    toEnd (mk (HomogeneousLift.ofConst c hc)) P = Projectivization.mk K c hc := by
  induction P using Projectivization.ind with | h x hx =>
  rw [toEnd_mk]
  congr 1
  exact HomogeneousLift.eval_ofConst c hc x

/-- The map of the linear lift of $`\gamma \in \operatorname{GL}_2(K)` acts on $`\mathbb{P}^1(K)` by
Mathlib's action of {lean}`γ`. -/
@[simp]
theorem toEnd_mk_ofGL (γ : GL (Fin 2) K) (P : ℙ K (Fin 2 → K)) :
    toEnd (mk (HomogeneousLift.ofGL γ)) P = γ • P := by
  induction P using Projectivization.ind with | h x hx =>
  rw [toEnd_mk, Projectivization.smul_mk]
  congr 1
  exact HomogeneousLift.eval_ofGL γ x

/-- The polynomial map $`z \mapsto p(z)` sends $`[x : 1]` to $`[p(x) : 1]`. -/
@[simp]
theorem toEnd_ofPolynomial_mk (p : K[X]) (x : K) :
    toEnd (ofPolynomial p) (Projectivization.mk K ![x, 1] (by simp)) =
      Projectivization.mk K ![p.eval x, 1] (by simp) := by
  rw [← mk_ofPolynomial, toEnd_mk]
  congr 1
  exact HomogeneousLift.eval_ofPolynomial p x

/-- A polynomial map $`z \mapsto p(z)` of positive degree fixes $`\infty = [1 : 0]`. -/
@[simp]
theorem toEnd_ofPolynomial_mk_one_zero {p : K[X]} (hp : p.natDegree ≠ 0) :
    toEnd (ofPolynomial p) (Projectivization.mk K ![1, 0] (by simp)) =
      Projectivization.mk K ![1, 0] (by simp) := by
  rw [← mk_ofPolynomial, toEnd_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨p.leadingCoeff, ?_⟩
  rw [HomogeneousLift.eval_ofPolynomial_one_zero, zero_pow hp]
  simp

/-! ### Faithfulness over infinite fields -/

/-- *Over an infinite field, a rational map is determined by its action on $`\mathbb{P}^1(K)`.* -/
theorem toEnd_injective [Infinite K] : Function.Injective (toEnd (K := K)) := by
  intro f g h
  induction f with | mk d F => induction g with | mk e G =>
  -- At every point the values `F(x)` and `G(x)` are proportional.
  have hdet (x : Fin 2 → K) (hx : x ≠ 0) :
      F.eval x 0 * G.eval x 1 = G.eval x 0 * F.eval x 1 := by
    have hP := congrFun h (Projectivization.mk K x hx)
    rw [toEnd_mk, toEnd_mk, Projectivization.mk_eq_mk_iff_det_eq_zero, Matrix.det_fin_two] at hP
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hP
    linear_combination hP
  rcases eq_or_ne d 0 with rfl | hd
  · rcases eq_or_ne e 0 with rfl | he
    · -- Two constant maps with the same value at a point are equal.
      have hP := congrFun h (Projectivization.mk K ![1, 0] (by simp))
      rw [F.eq_ofConst, G.eq_ofConst, toEnd_mk_ofConst, toEnd_mk_ofConst,
        Projectivization.mk_eq_mk_iff] at hP
      obtain ⟨c, hc⟩ := hP
      refine (mk_eq_mk_iff.mpr ⟨c, ?_⟩).symm
      rw [G.eq_ofConst, F.eq_ofConst]
      ext i : 2
      simp [← hc, MvPolynomial.smul_eq_C_mul, Units.smul_def]
    · -- Otherwise the dehomogenizations satisfy `F₀ G₁ = G₀ F₁`, which determines the map.
      refine (mk_eq_mk_of_aeval_X_one_mul_eq he (Polynomial.funext fun t ↦ ?_)).symm
      simpa using (hdet ![t, 1] (by simp)).symm
  · refine mk_eq_mk_of_aeval_X_one_mul_eq hd (Polynomial.funext fun t ↦ ?_)
    simpa using hdet ![t, 1] (by simp)

/-! ### Finite fields -/

/-- *Over a finite field with $`q` elements, $`z \mapsto z^q` fixes every point of
$`\mathbb{P}^1(K)`*, by Fermat's little theorem $`x^q = x`. -/
theorem toEnd_ofPolynomial_X_pow_card [Fintype K] :
    toEnd (ofPolynomial (Polynomial.X ^ Fintype.card K : K[X])) = 1 := by
  classical
  funext P
  rw [Function.End.one_apply]
  obtain ⟨z, rfl⟩ := (OnePoint.equivProjectivization K).surjective P
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.equivProjectivization_apply_infinity]
    exact toEnd_ofPolynomial_mk_one_zero (by simp [Fintype.card_ne_zero])
  | coe t =>
    rw [OnePoint.equivProjectivization_apply_coe, toEnd_ofPolynomial_mk]
    simp [FiniteField.pow_card]

/-- Over a finite field the action on $`\mathbb{P}^1(K)` is not injective: $`z \mapsto z^q` and the
identity act identically, but have the different degrees $`q` and $`1`. -/
theorem not_injective_toEnd [Finite K] : ¬ Function.Injective (toEnd (K := K)) := by
  intro h
  have := Fintype.ofFinite K
  have hq := congrArg degree (h ((toEnd_ofPolynomial_X_pow_card (K := K)).trans (map_one _).symm))
  rw [degree_ofPolynomial, Polynomial.natDegree_X_pow, degree_one] at hq
  exact (Fintype.one_lt_card (α := K)).ne' hq

/-- *A rational map is determined by its action on $`\mathbb{P}^1(K)` exactly when {lean}`K` is
infinite.* -/
theorem toEnd_injective_iff : Function.Injective (toEnd (K := K)) ↔ Infinite K := by
  refine ⟨fun h ↦ ?_, fun _ ↦ toEnd_injective⟩
  by_contra hK
  have : Finite K := not_infinite_iff_finite.mp hK
  exact not_injective_toEnd h

end RationalMap

end TauCeti
