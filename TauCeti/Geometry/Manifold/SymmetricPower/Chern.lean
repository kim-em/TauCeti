/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.HomotopyGroup
public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
public import TauCeti.Topology.VectorBundle.Complex.Clutching
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Chern
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Clutching
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number of the symmetric powers of the Riemann sphere

The $`n`-th symmetric power of the Riemann sphere, with the complex structure of the symmetric power
of a complex curve ({name}`TauCeti.symChartedSpace`), is biholomorphic to $`\mathbb{CP}^n` by the
binary form ({name}`Sym.binaryFormDiffeomorph`), and for $`n \ge 1` its second homotopy group is
infinite cyclic ({name}`Sym.pi2MulEquivInt`). This file computes the first Chern number of its
holomorphic tangent bundle, as the clutching number homomorphism
$`\pi_2(\operatorname{Sym}^n(S^2)) \to \mathbb{Z}` ({name}`TauCeti.clutchingNumberHom`): it is
$`n + 1` times the degree
({forward}`Sym.clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt`). Local biholomorphisms
preserve these clutching numbers ({name}`IsLocalDiffeomorph.clutchingNumberHom_tangentSpace_map`),
so this is the value $`c_1(T\mathbb{CP}^n) = n + 1` on the generator of $`\pi_2(\mathbb{CP}^n)`
({name}`TauCeti.ComplexProjectiveSpace.clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt`).

In particular the sphere $`z \mapsto z :: s` of one moving point, which generates
$`\pi_2(\operatorname{Sym}^{m+1}(S^2))` ({name}`Sym.pi2MulEquivInt_symm_ofAdd_one`), has first Chern
number $`m + 2` ({forward}`Sym.clutchingNumberHom_tangentSpace_map_riemannSphereSquare_of_cons`).
For a Heegaard diagram on the sphere with $`b = m + 2` basepoints, whose symmetric product is
$`\operatorname{Sym}^{b-1}(S^2)`, this sphere is the sphere class, so its Maslov index $`2 c_1` is
$`2b`. It meets the divisor $`V_z` of every basepoint $`z` off $`s` once
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.RiemannSphere")}`TauCeti.basepointIntersectionNumber_coe_cons_left_eq_one`),
so for this representative the grading change $`\mu - 2 \sum_i n_{z_i}` over the $`b` basepoints
vanishes.

## Main results

* {forward}`Sym.clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt`: the first Chern number
  of a class of $`\pi_2(\operatorname{Sym}^n(S^2))` is $`n + 1` times its degree.
* {forward}`Sym.clutchingNumberHom_tangentSpace_map_riemannSphereSquare_of_cons`: the sphere
  $`z \mapsto z :: s` of $`\operatorname{Sym}^{m+1}(S^2)` has first Chern number $`m + 2`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004), 1027–1158, Section 2.4 (the sphere class of
  the symmetric product and its Maslov index).
* P. Ozsváth, A. Stipsicz and Z. Szabó, _Grid homology for knots and links_, AMS (2015),
  [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), Chapter 10 (multi-pointed Heegaard
  diagrams).
* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the first Chern class of the tangent bundle of complex projective space).
-/

public section

open HomotopyGroup Metric TauCeti
open scoped Manifold ContDiff Topology OnePoint

namespace Sym

attribute [local instance] symChartedSpace isManifold_symChartedSpace

variable {n : ℕ}

/-- *The first Chern number of $`\operatorname{Sym}^n(S^2)` is $`n + 1` times the degree.* For
$`n \ge 1`, at a base point {lean}`t` sent to the class of a unit vector {lean}`v` in
$`\mathbb{CP}^n`, the clutching number of the holomorphic tangent bundle of
{lean}`Sym (OnePoint ℂ) n` on a class $`a \in \pi_2(\operatorname{Sym}^n(S^2), t)` is $`n + 1` times
the image of {lean}`a` under the isomorphism {lean}`Sym.pi2MulEquivInt v` with $`\mathbb{Z}`. -/
theorem clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hn : n ≠ 0) {t : Sym (OnePoint ℂ) n}
    (ht : homeomorphComplexProjectiveSpace t = ComplexProjectiveSpace.mk n v)
    (a : HomotopyGroup (Fin 2) (Sym (OnePoint ℂ) n) t) :
    clutchingNumberHom (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) t (Additive.ofMul a) =
      (n + 1) * Multiplicative.toAdd (pi2MulEquivInt v hn ht a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [← isLocalDiffeomorph_homeomorphComplexProjectiveSpace.clutchingNumberHom_tangentSpace_map
      (by simp) ht a, pi2MulEquivInt_apply,
    ComplexProjectiveSpace.clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt]
  push_cast
  ring

/-- *The sphere of one moving point has first Chern number $`m + 2`.* Let {lean}`s` be an unordered
tuple of {lean}`m` points of the Riemann sphere and {lean}`w` the sphere $`z \mapsto z :: s` of
{lean}`Sym (OnePoint ℂ) (m + 1)`, which generates $`\pi_2`
({name}`Sym.pi2MulEquivInt_symm_ofAdd_one`). Read through the standard sphere of the Riemann sphere
and based at $`w \infty`, it has first Chern number $`m + 2`: the clutching number of the
holomorphic tangent bundle of the symmetric power on its class is $`m + 2`. This is the sphere class
of a genus-zero Heegaard diagram with $`m + 2` basepoints, whose Maslov index $`2 c_1` is therefore
twice the number of basepoints. -/
theorem clutchingNumberHom_tangentSpace_map_riemannSphereSquare_of_cons {m : ℕ}
    (s : Sym (OnePoint ℂ) m) {w : C(OnePoint ℂ, Sym (OnePoint ℂ) (m + 1))}
    (hw : ∀ z, w z = z ::ₛ s) :
    clutchingNumberHom (Fin (m + 1) → ℂ) (TangentSpace 𝓘(ℂ, Fin (m + 1) → ℂ)) (w ∞)
        (Additive.ofMul (HomotopyGroup.map w rfl ⟦riemannSphereSquare⟧)) = m + 2 := by
  obtain ⟨v, hv⟩ := ComplexProjectiveSpace.mk_surjective (m + 1)
    (homeomorphComplexProjectiveSpace (w ∞))
  rw [← pi2MulEquivInt_symm_ofAdd_one s hw v hv.symm,
    clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt v m.succ_ne_zero hv.symm,
    MulEquiv.apply_symm_apply, toAdd_ofAdd, mul_one]
  push_cast
  ring

end Sym
