/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally nilpotent actions of a unipotent group

Let $`G` be a unipotent affine group over a field $`k`, with coordinate Hopf algebra $`H`
({name}`TauCeti.unipotentCommHopfAlgProperty`: every nonzero representation has a nonzero fixed
vector). A linear functional $`f` on $`H` acts on every representation $`M` of $`G` by contracting
the coaction ({name}`TauCeti.Comodule.convolutionAction`). If $`f` vanishes at $`1`, this action is
locally nilpotent: every vector of $`M` lies in a finite-dimensional subrepresentation, which has a
basis with upper-unitriangular coefficient matrix, and there $`f` acts by a strictly
upper-triangular matrix.

Two kinds of functionals vanish at $`1`.

* A tangent vector $`d` at the identity. Its action on the regular representation is its
  left-invariant vector field, which is therefore a locally nilpotent derivation of $`H`.
* The difference $`g - \varepsilon` of a rational point $`g` and the identity point. So right
  translation by $`g` is a locally unipotent automorphism of $`H`.

The same holds for points and tangent vectors with values in any commutative $`k`-algebra $`A`, that
is, for the base change $`G_A` with coordinate ring $`A \otimes_{k} H` over $`A`, although $`A` need
not be a field. An $`A`-linear functional on $`A \otimes_{k} H` vanishing at $`1` acts locally
nilpotently on $`A \otimes_{k} M` for every representation $`M` of $`G`: a basis of a
finite-dimensional subrepresentation with upper-unitriangular coefficient matrix stays such a basis
after extension of scalars. Hence every left-invariant vector field of $`G_A` is locally nilpotent,
and every $`A`-point of $`G` is locally unipotent. The statement over $`k` is the case $`A = k`,
read through $`k \otimes_{k} M \simeq M`.

These statements hold in every characteristic, and $`G` need not be reduced, connected or of finite
type. In characteristic zero they supply the local-nilpotence hypothesis of the polynomial
exponential
{name (scope := "TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Basic")}`TauCeti.Bialgebra.expPoint`
of a tangent vector and the local-unipotence hypothesis of the logarithm
{name (scope := "TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm")}`TauCeti.HopfAlgebra.logPoint`
of a point.

## Main declarations

* {forward}`TauCeti.unipotentCommHopfAlgProperty.exists_pow_convolutionAction_apply_eq_zero`: a
  functional vanishing at $`1` acts locally nilpotently on every representation of a unipotent
  group.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_eq_zero`:
  the left-invariant vector fields of a unipotent group are locally nilpotent.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  the rational points of a unipotent group are locally unipotent.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.exists_pow_convolutionAction_baseChange_apply_eq_zero`,
  {forward (full := TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_baseChange_eq_zero)}`exists_iterate_leftInvariantDerivation_baseChange_eq_zero`
  and
  {forward (full := TauCeti.unipotentCommHopfAlgProperty.exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero)}`exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero`
  in the same namespace: the three statements for the base change of a unipotent group to a
  commutative algebra.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 14.3 and §14.d.
* J. E. Humphreys, _Linear Algebraic Groups_ (1975), §§15 and 17.
-/

public section

open WithConv TensorProduct

namespace TauCeti

open Comodule

universe u v w x

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

section Representation

variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- *Functionals vanishing at $`1` act locally nilpotently after extension of scalars.* Let
{lean}`M` be a representation of a unipotent group over a field {lean}`k` and {lean}`A` a
commutative {lean}`k`-algebra. Every vector of $`A \otimes_{k} M` is killed by a power of the action
of an {lean}`A`-linear functional {lean}`f` on $`A \otimes_{k} H` with {lean}`f 1 = 0`. -/
theorem exists_pow_convolutionAction_baseChange_apply_eq_zero (A : Type x) [CommRing A]
    [Algebra k A] {f : WithConv (A ⊗[k] H →ₗ[A] A)} (hf : f.ofConv 1 = 0) (x : A ⊗[k] M) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) A
    ∃ n : ℕ, (convolutionAction (R := A) (C := A ⊗[k] H) (M := A ⊗[k] M) f ^ n) x = 0 := by
  let := Comodule.baseChange (R := k) (H := H) (M := M) A
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, by
      rw [map_add, Module.End.pow_map_zero_of_le (le_max_left m n) hm,
        Module.End.pow_map_zero_of_le (le_max_right m n) hn, add_zero]⟩
  | tmul a m =>
    -- The vector `m` lies in a finite-dimensional subcomodule `N` with an upper-unitriangular
    -- basis, which stays upper unitriangular over `A`; so the action on `A ⊗[k] N` is nilpotent.
    obtain ⟨N, hN, hm⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) (M := M) m
    have : FiniteDimensional k N := hN
    obtain ⟨r, b, hb⟩ := exists_basis_coefficientMatrix_isUpperUnitriangular hH (M := N)
    let := Comodule.baseChange (R := k) (H := H) (M := N) A
    have hbA : (coefficientMatrix (C := A ⊗[k] H) (b.baseChange A)).IsUpperUnitriangular := by
      rw [coefficientMatrix_baseChange]
      exact hb.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H)
    obtain ⟨n, hn⟩ := (b.baseChange A).isNilpotent_convolutionAction_of_isUpperUnitriangular hbA hf
    -- The scalar extension of the inclusion of `N` intertwines the actions of `f ^ n`.
    refine ⟨n, ?_⟩
    have h := ((Hom.baseChange A N.subtype).map_convolutionAction (f ^ n)
      (a ⊗ₜ[k] ⟨m, hm⟩)).symm
    rw [map_pow, map_pow, hn] at h
    simpa using h

/-- *Functionals vanishing at $`1` act locally nilpotently on the representations of a unipotent
group.* Every vector of a representation of a unipotent group is killed by a power of the action
of a linear functional {lean}`f` on the coordinate ring with {lean}`f 1 = 0`. -/
theorem exists_pow_convolutionAction_apply_eq_zero {f : WithConv (H →ₗ[k] k)}
    (hf : f.ofConv 1 = 0) (m : M) :
    ∃ n : ℕ, (convolutionAction (R := k) (C := H) (M := M) f ^ n) m = 0 := by
  -- This is the statement after extension of scalars for `A = k`, read through `k ⊗[k] M ≃ M`.
  let := Comodule.baseChange (R := k) (H := H) (M := M) k
  obtain ⟨n, hn⟩ := exists_pow_convolutionAction_baseChange_apply_eq_zero hH k
    (f := baseChangeDual k f)
    (by rw [Algebra.TensorProduct.one_def, baseChangeDual_tmul, hf, zero_smul]) (1 ⊗ₜ[k] m)
  rw [convolutionAction_baseChangeDual, ← LinearMap.baseChange_pow,
    LinearMap.baseChange_tmul] at hn
  exact ⟨n, by simpa using congrArg (TensorProduct.lid k M) hn⟩

end Representation

/-- *The left-invariant vector fields of a unipotent group are locally nilpotent.* For every tangent
vector {lean}`d` at the identity of a unipotent group, every function on the group is killed by a
power of the left-invariant derivation of {lean}`d`. The characteristic is arbitrary, and the group
need not be reduced or of finite type. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (h : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0 :=
  Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_apply_eq_zero hH hf) d h

/-- *The rational points of a unipotent group are locally unipotent.* Right translation by a
rational point {lean}`g` of a unipotent group is a locally unipotent automorphism of the coordinate
ring: every function is killed by a power of $`\rho_g - 1`. The characteristic is arbitrary, and the
group need not be reduced or of finite type. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero (g : WithConv (H →ₐ[k] k))
    (x : H) :
    ∃ n : ℕ, (((HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 :=
  HopfAlgebra.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_apply_eq_zero hH hf) g x

section BaseChange

variable (A : Type x) [CommRing A] [Algebra k A]

/-- Over a commutative algebra {lean}`A` over the base field of a unipotent group with coordinate
ring {lean}`H`, the {lean}`A`-linear functionals on $`A \otimes_{k} H` vanishing at $`1` act locally
nilpotently on the regular representation of $`A \otimes_{k} H`. -/
private theorem exists_pow_convolutionAction_baseChange_self_apply_eq_zero
    {f : WithConv (A ⊗[k] H →ₗ[A] A)} (hf : f.ofConv 1 = 0) (x : A ⊗[k] H) :
    ∃ n : ℕ, (convolutionAction (R := A) (C := A ⊗[k] H) (M := A ⊗[k] H) f ^ n) x = 0 := by
  have h := exists_pow_convolutionAction_baseChange_apply_eq_zero hH (M := H) A hf x
  rwa [Comodule.baseChange_self] at h

/-- *The left-invariant vector fields of a base change of a unipotent group are locally nilpotent.*
Let $`G` be a unipotent group over a field {lean}`k`, with coordinate ring {lean}`H`, and {lean}`A`
a commutative {lean}`k`-algebra. For every tangent vector {lean}`d` at the identity of the base
change $`G_A`, every element of $`A \otimes_{k} H` is killed by a power of the left-invariant
derivation of {lean}`d`. -/
theorem exists_iterate_leftInvariantDerivation_baseChange_eq_zero
    (d : Derivation A (A ⊗[k] H) (Bialgebra.CounitAlgebra A (A ⊗[k] H) A)) (x : A ⊗[k] H) :
    ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] x = 0 :=
  Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_baseChange_self_apply_eq_zero hH A hf) d x

/-- *The points of a unipotent group in any commutative algebra are locally unipotent.* Let $`G` be
a unipotent group over a field {lean}`k`, with coordinate ring {lean}`H`, and {lean}`A` a
commutative {lean}`k`-algebra. Right translation by an {lean}`A`-point {lean}`g` of the base change
$`G_A` is a locally unipotent automorphism of $`A \otimes_{k} H`: every element is killed by a power
of $`\rho_g - 1`. -/
theorem exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero
    (g : WithConv (A ⊗[k] H →ₐ[A] A)) (x : A ⊗[k] H) :
    ∃ n : ℕ,
      (((HopfAlgebra.rightTranslationAlgHom (k := A) (H := A ⊗[k] H) g).toLinearMap - 1) ^ n)
        x = 0 :=
  HopfAlgebra.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_baseChange_self_apply_eq_zero hH A hf) g x

end BaseChange

end unipotentCommHopfAlgProperty

end TauCeti
