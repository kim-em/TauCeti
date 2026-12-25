/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford pairing of a linear map

Let $`\rho`, an $`R`-algebra homomorphism from {name}`CliffordAlgebra` $`Q` to {name}`Module.End`
$`S` $`W`, be a Clifford module, where the Clifford algebra of $`(M, Q)` acts by $`S`-linear maps on
an $`S`-module $`W` for an $`R`-algebra $`S` (for instance a complex spinor module of a real
Clifford algebra). For an $`R`-linear map $`L : P \to W` from an $`R`-module $`P`, the pairing
{forward}`AlgHom.cliffordPairing` of $`\rho` and $`L` is the $`R`-bilinear map
$`(v, w) \mapsto c(v) (L w)`, where $`c(v) = \rho(\iota_Q(v))` is Clifford multiplication by $`v`.
Taking $`L` = {name}`LinearMap.id` gives the action pairing $`(v, \psi) \mapsto c(v) \psi`; when
$`P = M` carries an inner product, contracting the pairing {forward}`AlgHom.cliffordPairing` of
$`\rho` with $`L` gives the Clifford contraction $`\sum_k c(e_k) (L e_k)` over an orthonormal basis,
the algebraic part of a Dirac operator, which is applied to the covariant derivative
$`L = \nabla\psi` of a spinor field.

## Main declarations

* {forward}`AlgHom.cliffordPairing`: the bilinear map $`(v, w) \mapsto c(v) (L w)`.
* {forward}`AlgHom.cliffordPairing_apply`: its values.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter II, §5.
-/

public section

open CliffordAlgebra

namespace AlgHom

variable {R S M W P : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  [CommSemiring S] [Algebra R S] [AddCommMonoid W] [Module S W] [Module R W]
  [IsScalarTower R S W] [AddCommMonoid P] [Module R P]

/-- The {lean}`R`-bilinear pairing $`(v, w) \mapsto c(v) (L w)` of an {lean}`R`-linear map
$`L : P \to W` with the Clifford multiplication $`c(v) = \rho(\iota_Q(v))`. When $`P = M` carries an
inner product, its contraction is the Clifford contraction $`\sum_k c(e_k) (L e_k)`. -/
def cliffordPairing (ρ : CliffordAlgebra Q →ₐ[R] Module.End S W) (L : P →ₗ[R] W) :
    M →ₗ[R] P →ₗ[R] W :=
  (LinearMap.restrictScalarsₗ R S W W R ∘ₗ ρ.toLinearMap ∘ₗ ι Q).compl₂ L

@[simp]
theorem cliffordPairing_apply (ρ : CliffordAlgebra Q →ₐ[R] Module.End S W) (L : P →ₗ[R] W)
    (v : M) (w : P) : ρ.cliffordPairing L v w = ρ (ι Q v) (L w) := by
  simp only [cliffordPairing, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.restrictScalarsₗ_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply]

end AlgHom
