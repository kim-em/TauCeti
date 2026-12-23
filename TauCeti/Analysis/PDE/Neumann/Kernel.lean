/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the Neumann Laplacian

A function $`u \in H^1(\Omega)` lies in the kernel of the weak Neumann Laplacian when
$`\int_{\Omega} \nabla u \cdot \nabla v = 0` for every $`v \in H^1(\Omega)`: the test space is all
of $`H^1(\Omega)`, with no boundary condition, which imposes the natural condition
$`\partial_\nu u = 0`. Testing with $`v = u` shows that these are exactly the $`u` with vanishing
weak gradient, hence exactly the functions that are locally constant on $`\Omega`, that is, constant
on each connected component of $`\Omega`. No regularity of $`\Omega` is needed. This kernel is the
eigenspace of the Neumann eigenvalue $`0`.

On a bounded Lipschitz domain the number of components is finite, and the dimension of this kernel
is that number
({name (scope := "TauCeti.Analysis.Sobolev.W1p.ConnectedComponents")}`TauCeti.W1p.finrank_ker_gradient_of_isLipschitzDomain`),
so the Neumann eigenvalue $`0` has multiplicity the number of components of $`\Omega`, and is simple
for connected $`\Omega`.

## Main declarations

* {forward}`TauCeti.PDE.forall_energyFormH1_one_zero_zero_eq_zero_iff_gradient_eq_zero`: $`u` lies
  in the Neumann kernel exactly when its weak gradient vanishes.
* {forward}`TauCeti.PDE.forall_energyFormH1_one_zero_zero_eq_zero_iff_exists_isLocallyConstant`:
  $`u` lies in the Neumann kernel exactly when it is almost everywhere equal to a function that is
  locally constant on $`\Omega`.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.24 and Problem 47 (the Neumann problem and its kernel).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.1.
-/

public section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- *The Neumann kernel is the kernel of the weak gradient.* A function $`u \in H^1(\Omega)`
satisfies $`\int_{\Omega} \nabla u \cdot \nabla v = 0` for every $`v \in H^1(\Omega)` exactly when
its weak gradient vanishes. -/
theorem forall_energyFormH1_one_zero_zero_eq_zero_iff_gradient_eq_zero (u : W1p mu Omega 2) :
    (∀ v : W1p mu Omega 2, energyFormH1 (fun _ => 1) 0 0 u v = 0) ↔ W1p.gradient u = 0 := by
  simp_rw [energyFormH1_one_zero_zero_eq_inner]
  exact ⟨fun h => inner_self_eq_zero.1 (h u), fun h v => by rw [h, inner_zero_left]⟩

/-- *The Neumann kernel consists of the locally constant functions.* On every open set $`\Omega`, a
function $`u \in H^1(\Omega)` satisfies $`\int_{\Omega} \nabla u \cdot \nabla v = 0` for every
$`v \in H^1(\Omega)` exactly when it agrees almost everywhere on $`\Omega` with a function that is
locally constant on $`\Omega`. -/
theorem forall_energyFormH1_one_zero_zero_eq_zero_iff_exists_isLocallyConstant
    (u : W1p mu Omega 2) :
    (∀ v : W1p mu Omega 2, energyFormH1 (fun _ => 1) 0 0 u v = 0) ↔
      ∃ g : EuclideanSpace ℝ ι → ℝ,
        IsLocallyConstant ((Omega : Set (EuclideanSpace ℝ ι)).domRestrict g) ∧
          W1p.value u =ᵐ[mu.restrict Omega] g :=
  (forall_energyFormH1_one_zero_zero_eq_zero_iff_gradient_eq_zero u).trans
    W1p.gradient_eq_zero_iff_exists_isLocallyConstant

end PDE

end TauCeti
