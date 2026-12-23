/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cycles of closed points

A closed point $`x` of a scheme $`X` has height zero for the specialization order
({name}`AlgebraicGeometry.Scheme.height_of_isClosed`), so the cycle $`n [x]` is a zero-cycle
({name (full := TauCeti.AlgebraicGeometry.Chow.single_mem_cyclesOfDimension_zero)}`Chow.single_mem_cyclesOfDimension_zero`,
in {module}`TauCeti.AlgebraicGeometry.Chow.Basic`). Over a field $`k`, its degree is
$`[\kappa(x) : k] n`, and its pushforward along a morphism $`f` over $`k` is
$`[\kappa(x) : \kappa(f x)] n [f x]`
({forward (full := TauCeti.AlgebraicGeometry.Chow.cyclesMap_single)}`Chow.cyclesMap_single`, for a
point cycle of any dimension). In particular, pushing forward along the structure morphism of a
quasi-compact $`k`-scheme sends $`[P]` to $`[\kappa(P) : k] [pt]`. At a $`k`-rational point the
degree is $`n`; the origin of the affine line $`\operatorname{Spec} k[X]`
({name}`AlgebraicGeometry.SpecMap_constantCoeff_comp_SpecMap_algebraMap`) is such a point, so $`[0]`
is a zero-cycle of degree $`1` on $`\mathbb{A}^1_k`
({forward (full := TauCeti.AlgebraicGeometry.Chow.cyclesDegree_single_affineLine_origin)}`Chow.cyclesDegree_single_affineLine_origin`).

## Main statements

* {forward (full := TauCeti.AlgebraicGeometry.Chow.cyclesDegree_single)}`Chow.cyclesDegree_single`:
  $`\deg (n [x]) = [\kappa(x) : k] n`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.cyclesMap_single)}`Chow.cyclesMap_single`:
  $`f_* (n [x]) = n [\kappa(x) : \kappa(f(x))] [f(x)]`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.cyclesDegree_single_of_section)}`Chow.cyclesDegree_single_of_section`:
  at a $`k`-rational point, $`\deg (n [x]) = n`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.cyclesDegree_single_affineLine_origin)}`Chow.cyclesDegree_single_affineLine_origin`:
  on $`\mathbb{A}^1_k = \operatorname{Spec} k[X]`, $`\deg [0] = 1`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The degree of the zero-cycle $`n [x]` is $`[\kappa(x) : k] n`. For a closed point {lean}`x`, the
membership hypothesis is {name}`single_mem_cyclesOfDimension_zero`. -/
@[simp]
lemma cyclesDegree_single [CompactSpace X] [DecidableEq X] {x : X} {n : ℤ}
    (h : Function.locallyFinsuppWithin.single x n ∈ cyclesOfDimension X 0) :
    cyclesDegree k X ⟨_, h⟩ = (X ↘ Spec (.of k)).residueDegree x * n := by
  rw [cyclesDegree_eq_degree, AlgebraicCycle.degree_single, nsmul_eq_mul]

/-- At a {lean}`k`-rational point, given by a section {lean}`s` of the structure morphism, the
zero-cycle $`n [s(\mathrm{pt})]` has degree {lean}`n`. -/
lemma cyclesDegree_single_of_section [CompactSpace X] [DecidableEq X] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) (n : ℤ) :
    cyclesDegree k X ⟨_, single_mem_cyclesOfDimension_zero
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hs) n⟩ = n := by
  rw [cyclesDegree_single k]
  have h : (X ↘ Spec (.of k)).residueDegree (s (IsLocalRing.closedPoint k)) = 1 :=
    TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section hs _
  rw [h, Nat.cast_one, one_mul]

variable [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- The pushforward of the {lean}`d`-cycle $`n [x]` along a morphism {lean}`f` over {lean}`k` is
$`n [\kappa(x) : \kappa(f x)] [f x]`. For a point {lean}`x` of dimension {lean}`d`, the membership
hypothesis is {name}`single_mem_cyclesOfDimension`. -/
@[simp]
lemma cyclesMap_single [DecidableEq X] [DecidableEq Y] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [QuasiCompact f] {d : ℤ} {x : X} {n : ℤ}
    (h : Function.locallyFinsuppWithin.single x n ∈ cyclesOfDimension X d) :
    (cyclesMap k f ⟨_, h⟩ : AlgebraicCycle Y ℤ) =
      Function.locallyFinsuppWithin.single (f x) (n * f.residueDegree x) := by
  rw [coe_cyclesMap, AlgebraicCycle.map_height_single k]

open Polynomial

/-- On the affine line $`\mathbb{A}^1_k = \operatorname{Spec} k[X]`, the zero-cycle $`[0]` of the
origin, the spectrum of {name}`Polynomial.constantCoeff`, has degree $`1`. -/
theorem cyclesDegree_single_affineLine_origin [DecidableEq (Spec (.of k[X]))] :
    cyclesDegree k (Spec (.of k[X])) ⟨_, single_mem_cyclesOfDimension_zero
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
        (SpecMap_constantCoeff_comp_SpecMap_algebraMap k)) 1⟩ =
      1 :=
  cyclesDegree_single_of_section k
    (SpecMap_constantCoeff_comp_SpecMap_algebraMap k) 1

end TauCeti.AlgebraicGeometry.Chow
