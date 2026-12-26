/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Polynomial
public import TauCeti.RingTheory.Semisimple.Charpoly
import TauCeti.Algebra.Algebra.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant polynomials classify semisimple modules

Let $`A` be an algebra over a field $`k` with a finite basis $`b`, and let $`M` be a
finite-dimensional $`A`-module. The determinant polynomial {name}`LinearMap.detPoly` of the action
{name}`Algebra.lsmul` of $`A` on $`M` with respect to $`b` is the polynomial
$`\operatorname{Det}_{A|M}` in the coordinates of $`b` whose value at the coordinates of $`a` is
$`\det(a \mid M)`. This file proves that it determines a finite-dimensional semisimple module up to
isomorphism, over any field and with no hypothesis on the centre of $`A`
({forward}`IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq`). In particular, two
finite-dimensional representations $`k`-algebra homomorphisms from $`C` to {name}`Module.End` $`k`
$`M` of a semisimple $`k`-algebra $`C` are isomorphic exactly when their determinant polynomials
agree ({forward}`AlgHom.detPoly_toLinearMap_eq_iff`). This is the classification behind Kottwitz's
determinant condition on the Lie algebra of an abelian scheme with an action of an order.

The same theorem covers a scalar extension. For a $`k`-algebra $`C` with a finite basis $`b` and a
field extension $`K / k` such that $`K \otimes_{k} C` is semisimple, apply
{forward}`IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq` to $`A = K \otimes_{k} C` with the
basis {name}`Algebra.TensorProduct.basis` $`K` $`b` (that is, $`1 \otimes b`). It says that
finite-dimensional $`K \otimes_{k} C`-modules are isomorphic if and only if their determinant
polynomials agree as polynomials over $`K` in the coordinates of $`b`. The instances
{name (scope := "TauCeti.RingTheory.Semisimple.BaseChange")}`TauCeti.isSemisimpleRing_tensorProduct_of_isSeparable_center`
and
{name (scope := "TauCeti.RingTheory.Semisimple.BaseChange")}`TauCeti.isSemisimpleRing_tensorProduct_of_perfectField`
(in {module -checked}`TauCeti.RingTheory.Semisimple.BaseChange`) supply the semisimplicity when $`C`
is finite-dimensional and semisimple and either its centre is separable over $`k` or $`k` is
perfect.

In characteristic zero the trace function $`a \mapsto tr (a | M)` determines the representation as
well ({name}`AlgHom.forall_trace_eq_iff`, in {module}`TauCeti.RingTheory.Semisimple.Trace.Basic`).
In characteristic $`p` it does not: $`k^p` and $`0`, with $`k` acting by scalars, both have trace
function zero, while their determinant polynomials are $`X^p` and $`1`.

The proof goes through characteristic polynomials. Since $`1 : A` acts as the identity, the
characteristic polynomial of $`a` on $`M` is the value of the determinant polynomial at the
coordinates of $`X \cdot 1 - a` ({name}`LinearMap.aeval_detPoly_eq_charpoly`). A finite-dimensional
semisimple module is determined by the characteristic polynomials of all elements of $`A`, over any
field ({name}`IsSemisimpleModule.nonempty_linearEquiv_of_forall_charpoly_eq`).

## Main results

* {forward}`IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq`: finite-dimensional semisimple
  modules over a finite-dimensional algebra are isomorphic if and only if their determinant
  polynomials agree.
* {forward}`AlgHom.detPoly_toLinearMap_eq_iff`: two finite-dimensional representations of a
  semisimple algebra with a finite basis have the same determinant polynomial if and only if a
  linear equivalence intertwines them.

## References

* K.-W. Lan, _Arithmetic compactifications of PEL-type Shimura varieties_, London Math. Soc.
  Monographs 36 (2013), Proposition 1.1.2.16, p. 18, and Remark 1.1.2.11, p. 14.
* J. S. Milne, _Introduction to Shimura varieties_, Proposition 8.1 and Remark 8.2, p. 79.
* R. E. Kottwitz, _Points on some Shimura varieties over finite fields_, J. Amer. Math. Soc. 5
  (1992), §5, p. 390.
-/

public section

open Module

namespace IsSemisimpleModule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [FiniteDimensional k M] [IsSemisimpleModule A M] [AddCommGroup N] [Module k N] [Module A N]
  [IsScalarTower k A N] [FiniteDimensional k N] [IsSemisimpleModule A N]

/-- *Determinant polynomials classify semisimple modules.* Over an algebra {lean}`A` over a field
{lean}`k` with a finite basis {lean}`b`, two finite-dimensional semisimple {lean}`A`-modules are
isomorphic if and only if the determinant polynomials of the actions of {lean}`A` on them, with
respect to {lean}`b`, agree. There is no hypothesis on the characteristic of {lean}`k` or on the
centre of {lean}`A`. -/
theorem nonempty_linearEquiv_iff_detPoly_eq (b : Basis ι k A) :
    Nonempty (M ≃ₗ[A] N) ↔
      (Algebra.lsmul k k M).toLinearMap.detPoly b =
        (Algebra.lsmul k k N).toLinearMap.detPoly b := by
  refine ⟨fun ⟨e⟩ ↦ LinearMap.detPoly_congr _ _ (e.restrictScalars k) fun a ↦ ?_,
    fun h ↦ nonempty_linearEquiv_of_forall_charpoly_eq (k := k) fun a ↦ ?_⟩
  · ext x
    simp
  · have hM := LinearMap.aeval_detPoly_eq_charpoly (Algebra.lsmul k k M).toLinearMap b
      (map_one (Algebra.lsmul k k M)) a
    have hN := LinearMap.aeval_detPoly_eq_charpoly (Algebra.lsmul k k N).toLinearMap b
      (map_one (Algebra.lsmul k k N)) a
    rw [h] at hM
    exact hM.symm.trans hN

end IsSemisimpleModule

namespace AlgHom

variable {k C : Type*} [Field k] [Ring C] [Algebra k C]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [IsSemisimpleRing C] [FiniteDimensional k M] [FiniteDimensional k N]

/-- *Determinant polynomials classify representations of a semisimple algebra.* Let {lean}`C` be a
semisimple algebra over a field {lean}`k` with a finite basis {lean}`b`. Two finite-dimensional
representations {lean}`φ` and {lean}`ψ` of {lean}`C` have the same determinant polynomial with
respect to {lean}`b` if and only if some {lean}`k`-linear equivalence intertwines them. This holds
in every characteristic and with no separability hypothesis on the centre of {lean}`C`. -/
theorem detPoly_toLinearMap_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : C →ₐ[k] Module.End k M) (ψ : C →ₐ[k] Module.End k N) (b : Basis ι k C) :
    φ.toLinearMap.detPoly b = ψ.toLinearMap.detPoly b ↔
      ∃ f : M ≃ₗ[k] N, ∀ a x, f (φ a x) = ψ a (f x) := by
  let := Module.compHom M φ.toRingHom
  let := Module.compHom N ψ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  have := ψ.isScalarTower_compHom (M := N)
  rw [exists_linearEquiv_iff_nonempty_linearEquiv,
    IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq b, φ.lsmul_compHom, ψ.lsmul_compHom]

end AlgHom
