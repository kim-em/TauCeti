/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed-point index zeta function

For a continuous self-map $`f` of a space $`X` and a $`\mathbb{Q}`-algebra $`k`, the *fixed-point
index zeta function* of $`f` is the formal power series

$`\zeta^{\mathrm{ind}}_f = \exp\left(\sum_{n \ge 1} i(f^n) t^n / n\right)`

({forward}`ContinuousMap.fixedPointIndexZeta`), where $`i(f^n)` is Dold's fixed-point index of the
iterate $`f^n` on all of $`X` ({name}`ContinuousMap.globalFixedPointIndex`) when $`X` is a Euclidean
neighbourhood retract and the fixed set of $`f^n` is compact, for example when $`X` is a compact
manifold, and is $`0` otherwise. On a compact Euclidean neighbourhood retract it is therefore built
from indices for every continuous map, whether or not its periodic points are isolated, and on a
compact Hausdorff space it depends only on the homotopy class of $`f`
({forward}`ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`), since the iterates of homotopic maps
are homotopic and the index of a self-map of a compact space is a homotopy invariant
({name}`ContinuousMap.globalFixedPointIndex_eq_of_homotopic`). For maps $`f : X \to Y` and
$`g : Y \to X` between Euclidean neighbourhood retracts, the self-maps $`g \circ f` and $`f \circ g`
have the same zeta function ({forward}`ContinuousMap.fixedPointIndexZeta_comp_comm`), since
$`(g \circ f)^{n+1} = g \circ ((f \circ g)^n \circ f)` and
$`(f \circ g)^{n+1} = ((f \circ g)^n \circ f) \circ g` have the same index. Conjugating $`f` by a
homeomorphism onto any space does not change its zeta function
({forward}`ContinuousMap.fixedPointIndexZeta_homeomorph_conj`).

When the fixed points of every iterate of a self-map of a compact boundaryless manifold are
nondegenerate, $`i(f^n)` is the count of the fixed points of $`f^n` with their signs
$`\operatorname{sgn} \det (1 - d(f^n)_x)`
({name (scope := "TauCeti.Geometry.Manifold.FixedPointIndex.Basic")}`TauCeti.globalFixedPointIndex_eq_finsum_sign_det`),
so $`\zeta^{\mathrm{ind}}_f` is the dynamical zeta function of $`f`. This is how a degenerate map is
given a zeta function without a product over its primitive periodic orbits: through any perturbation
homotopic to it whose iterates have nondegenerate fixed points, all of which have the same dynamical
zeta function. For a compact Euclidean neighbourhood retract the Lefschetz–Hopf theorem identifies
$`i(f^n)` with the Lefschetz number $`L(f^n)`, and so $`\zeta^{\mathrm{ind}}_f` with the Lefschetz
zeta function
{name (scope := "TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Basic")}`ContinuousMap.lefschetzZeta`
({name (scope := "TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf")}`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`).

## Main definitions

* {forward}`ContinuousMap.fixedPointIndexZeta` applied to $`k` and $`f`: the fixed-point index zeta
  function $`\exp\left(\sum_n i(f^n) t^n / n\right)`.

## Main results

* {forward}`ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`: on a compact Hausdorff space,
  homotopic maps have the same fixed-point index zeta function.
* {forward}`ContinuousMap.fixedPointIndexZeta_comp_comm`:
  $`\zeta^{\mathrm{ind}}_{g \circ f} = \zeta^{\mathrm{ind}}_{f \circ g}` for maps $`f : X \to Y` and
  $`g : Y \to X` between Euclidean neighbourhood retracts.
* {forward}`ContinuousMap.fixedPointIndexZeta_homeomorph_conj`: invariance under conjugation by a
  homeomorphism.

## References

* A. Dold, _Fixed point indices of iterated maps_, Invent. Math. 74 (1983), 419–435.
* S. Smale, _Differentiable dynamical systems_, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  zeta function of a diffeomorphism).
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158, §3.
-/

public section

noncomputable section

open Function TauCeti

open scoped PowerSeries

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The *fixed-point index zeta function* $`\exp (\sum_{n \ge 1} i(f^n) t^n / n)` of a continuous
self-map {lean}`f`, with $`i(f^n)` the fixed-point index of the iterate $`f^n` on the whole space
({name}`ContinuousMap.globalFixedPointIndex`). The coefficient $`i(f^n)` is Dold's index only when
{lean}`X` is a Euclidean neighbourhood retract and the fixed set of $`f^n` is compact, for example
when {lean}`X` is a compact manifold; otherwise it is the convention $`0`. -/
def fixedPointIndexZeta (f : C(X, X)) : k⟦X⟧ :=
  (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦
    (n : ℚ)⁻¹ • ((⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).globalFixedPointIndex : k))

/-- The fixed-point index zeta function is the exponential of the series
$`\sum_n i(f^n) t^n / n`. -/
theorem fixedPointIndexZeta_def (f : C(X, X)) :
    f.fixedPointIndexZeta k = (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • ((⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).globalFixedPointIndex : k)) :=
  (rfl)

variable {k}

/-- *Homotopy invariance of the fixed-point index zeta function.* On a compact Hausdorff space,
homotopic maps have the same fixed-point index zeta function: the iterates of homotopic maps are
homotopic, and homotopic maps have the same fixed-point index. -/
theorem fixedPointIndexZeta_eq_of_homotopic [CompactSpace X] [T2Space X] {f g : C(X, X)}
    (h : f.Homotopic g) : f.fixedPointIndexZeta k = g.fixedPointIndexZeta k := by
  have hn (n : ℕ) : (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).Homotopic
      ⟨g^[n], g.continuous.iterate n⟩ := by
    induction n with
    | zero => exact Homotopic.refl _
    | succ n ih =>
      -- The iterate `f^[n + 1]` is the composite `f ∘ f^[n]`.
      convert h.comp ih using 1 <;> ext x <;> exact Function.iterate_succ_apply' _ n x
  simp only [fixedPointIndexZeta_def, globalFixedPointIndex_eq_of_homotopic (hn _)]

/-- Two self-maps whose positive iterates have the same fixed-point indices have the same
fixed-point index zeta function: the zeta function does not see the index of the identity
$`f^0`. -/
private theorem fixedPointIndexZeta_eq_of_forall_globalFixedPointIndex_iterate_succ
    {Y : Type*} [TopologicalSpace Y] {f : C(X, X)} {g : C(Y, Y)}
    (h : ∀ n, (⟨f^[n + 1], f.continuous.iterate _⟩ : C(X, X)).globalFixedPointIndex =
      (⟨g^[n + 1], g.continuous.iterate _⟩ : C(Y, Y)).globalFixedPointIndex) :
    f.fixedPointIndexZeta k = g.fixedPointIndexZeta k := by
  simp only [fixedPointIndexZeta_def]
  congr 1
  ext n
  rcases n with _ | n
  · simp
  · simp only [PowerSeries.coeff_mk, h]

/-- *Commutativity of the fixed-point index zeta function.* For maps $`f : X \to Y` and
$`g : Y \to X` between Euclidean neighbourhood retracts, the self-maps $`g \circ f` of {lean}`X` and
$`f \circ g` of {lean}`Y` have the same fixed-point index zeta function:
$`(g \circ f)^{n+1} = g \circ ((f \circ g)^n \circ f)` and
$`(f \circ g)^{n+1} = ((f \circ g)^n \circ f) \circ g` have the same index
({name}`ContinuousMap.globalFixedPointIndex_comp_comm`), and the zeta function only involves the
positive iterates. -/
theorem fixedPointIndexZeta_comp_comm {Y : Type*} [TopologicalSpace Y]
    [IsEuclideanNeighborhoodRetract X] [IsEuclideanNeighborhoodRetract Y] (f : C(X, Y))
    (g : C(Y, X)) : (g.comp f).fixedPointIndexZeta k = (f.comp g).fixedPointIndexZeta k := by
  refine fixedPointIndexZeta_eq_of_forall_globalFixedPointIndex_iterate_succ fun n ↦ ?_
  -- Both iterates factor through `h = (f ∘ g)ⁿ ∘ f : X → Y`.
  let h : C(X, Y) := ⟨(f.comp g)^[n] ∘ f, ((f.comp g).continuous.iterate n).comp f.continuous⟩
  have hg : Semiconj g (f.comp g) (g.comp f) := fun _ ↦ rfl
  convert globalFixedPointIndex_comp_comm h g using 2 <;> ext x
  · exact (iterate_succ_apply _ n x).trans (hg.iterate_right n (f x)).symm
  · exact iterate_succ_apply (f.comp g) n x

/-- *Invariance of the fixed-point index zeta function under conjugation.* For a homeomorphism
{lean}`e : X ≃ₜ Y` and a self-map {lean}`f` of {lean}`X`, the self-map $`e \circ f \circ e^{-1}` of
{lean}`Y` has the fixed-point index zeta function of {lean}`f`, since its iterates are the
conjugates $`e \circ f^n \circ e^{-1}`
({name}`ContinuousMap.globalFixedPointIndex_homeomorph_conj`). Unlike
{name}`ContinuousMap.fixedPointIndexZeta_comp_comm`, this needs neither space to be a Euclidean
neighbourhood retract. -/
theorem fixedPointIndexZeta_homeomorph_conj {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (f : C(X, X)) :
    (e.toContinuousMap.comp (f.comp e.symm.toContinuousMap)).fixedPointIndexZeta k =
      f.fixedPointIndexZeta k := by
  refine fixedPointIndexZeta_eq_of_forall_globalFixedPointIndex_iterate_succ fun n ↦ ?_
  have he : Semiconj e f (e.toContinuousMap.comp (f.comp e.symm.toContinuousMap)) := fun x ↦ by
    simp
  rw [← globalFixedPointIndex_homeomorph_conj e]
  congr 1
  ext y
  simpa using (he.iterate_right (n + 1) (e.symm y)).symm

end ContinuousMap
