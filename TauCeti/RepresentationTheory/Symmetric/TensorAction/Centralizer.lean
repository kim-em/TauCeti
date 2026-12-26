/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Hom
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The commutant of the permutation action on a tensor power

The symmetric group of $`\iota` acts on $`\bigotimes_{R}^{(\_ : \iota)} M` by permuting the tensor
factors, and every *diagonal* endomorphism $`f^{\otimes\iota}`, which is {name}`PiTensorProduct.map`
applied to the constant family $`i \mapsto f` commutes with that action
({name}`PiTensorProduct.commute_reindexRepresentation_map`). This file proves the converse when $`M`
is finite projective and $`(\#\iota)!` is invertible in $`R`: an endomorphism of the tensor power
commuting with all the factor permutations is an $`R`-linear combination of diagonal ones.

That is one half of the double centralizer of Schur-Weyl duality, at the level of image subalgebras:
the commutant of the image of $`R[S_{\iota}]` in $`\operatorname{End} (M^{\otimes\iota})` is the
span of the diagonal operators, through which the general linear group acts. The other half, that
the commutant of the diagonal operators is the symmetric-group image, needs semisimplicity and is
proved in {module -checked}`TauCeti.RepresentationTheory.Symmetric.TensorAction.SchurWeyl`.

The proof runs the computation on the other side of the comparison isomorphism
{name}`PiTensorProduct.piTensorHomEquiv`, which identifies $`\operatorname{End} (M^{\otimes\iota})`
with $`(\operatorname{End} M)^{\otimes\iota}`. Under that identification conjugation by a factor
permutation on $`\operatorname{End} (M^{\otimes\iota})` becomes the permutation action on
$`(\operatorname{End} M)^{\otimes\iota}`, so a commuting endomorphism is an invariant tensor; and
the invariants of a permutation action are the span of the pure powers
({name}`PiTensorProduct.invariants_reindexRepresentation`), which are exactly the diagonal
operators. Both hypotheses are used once: projectivity and finiteness make the comparison map an
isomorphism, and the invertibility of $`(\#\iota)!` is what averaging over the symmetric group
needs.

## Main results

* {forward}`PiTensorProduct.piTensorHomEquiv_reindexRepresentation_mul`: the comparison isomorphism
  intertwines the permutation action on $`(\operatorname{End} M)^{\otimes\iota}` with conjugation by
  the factor permutations on $`\operatorname{End} (M^{\otimes\iota})`.
* {forward}`PiTensorProduct.mem_span_range_map_const_iff_forall_commute`: *the commutant of the
  permutation action is the span of the diagonal operators.*
* {forward}`TauCeti.mem_span_range_map_const_iff_forall_commute_permTensorAction`: the same
  statement in the Schur-Weyl setting $`M = R^n`, {forward_lean}`ι = Fin d`, where the invertibility
  hypothesis reads $`d!`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, Lecture 6 and Appendix B.1.
-/

public section

open scoped Nat TensorProduct

namespace PiTensorProduct

universe u v w

section Semiring

variable {R : Type u} {M : Type v} {ι : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Permuting the factors is invertible: the operators of the permutation representation compose to
the identity along inverse permutations. -/
private theorem reindexRepresentation_mul_inv (σ : Equiv.Perm ι) :
    reindexRepresentation R M ι σ * reindexRepresentation R M ι σ⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

variable [Finite ι] [Module.Projective R M] [Module.Finite R M]

/-- *The comparison isomorphism carries a permuted pure tensor to the conjugated map.* This is the
pure-tensor case of {forward}`PiTensorProduct.piTensorHomEquiv_reindexRepresentation_mul`, and is
Mathlib's compatibility of {name}`PiTensorProduct.map` with {name}`PiTensorProduct.reindex`. -/
theorem piTensorHomEquiv_reindexRepresentation_tprod_mul (σ : Equiv.Perm ι)
    (f : ι → (M →ₗ[R] M)) :
    piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M)
          (reindexRepresentation R (M →ₗ[R] M) ι σ (tprod R f)) *
        reindexRepresentation R M ι σ =
      reindexRepresentation R M ι σ *
        piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M) (tprod R f) := by
  rw [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap, reindex_tprod,
    piTensorHomEquiv_tprod, piTensorHomEquiv_tprod, reindexRepresentation_apply,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact map_comp_reindex_eq f σ

/-- *The comparison isomorphism intertwines the two actions.* Permuting the factors of a tensor
of endomorphisms is conjugating the corresponding endomorphism of the tensor power by the
permutation of the factors. -/
theorem piTensorHomEquiv_reindexRepresentation_mul (σ : Equiv.Perm ι)
    (x : ⨂[R] _ : ι, M →ₗ[R] M) :
    piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M)
          (reindexRepresentation R (M →ₗ[R] M) ι σ x) *
        reindexRepresentation R M ι σ =
      reindexRepresentation R M ι σ *
        piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul, smul_mul_assoc, mul_smul_comm,
      piTensorHomEquiv_reindexRepresentation_tprod_mul]
  | add x y hx hy =>
    rw [map_add, LinearEquiv.map_add, LinearEquiv.map_add, add_mul, mul_add, hx, hy]

end Semiring

section Ring

variable {R : Type u} {M : Type v} {ι : Type w}
variable [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
  [Module.Projective R M] [Module.Finite R M]

/-- *The commutant of the permutation action on a tensor power is the span of the diagonal
operators.* For a finite projective module {lean}`M` and $`(\#\iota)!` invertible in {lean}`R`, an
endomorphism of {lean}`⨂[R] (_ : ι), M` commutes with every permutation of the tensor factors
exactly when it is an {lean}`R`-linear combination of the operators $`f^{\otimes\iota}` applying one
endomorphism $`f` in every factor.

One direction is {name}`PiTensorProduct.commute_reindexRepresentation_map`; the substance is the
other, which says that the diagonal operators already exhaust the commutant. -/
theorem mem_span_range_map_const_iff_forall_commute (h : IsUnit ((Fintype.card ι)! : R))
    (T : (⨂[R] _ : ι, M) →ₗ[R] ⨂[R] _ : ι, M) :
    T ∈ Submodule.span R (Set.range fun f : M →ₗ[R] M => map fun _ : ι => f) ↔
      ∀ σ : Equiv.Perm ι, Commute T (reindexRepresentation R M ι σ) := by
  -- The diagonal operators are the images of the pure powers of endomorphisms.
  have hdiag : (fun f : M →ₗ[R] M => map fun _ : ι => f) =
      ⇑(piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M)).toLinearMap ∘
        fun f : M →ₗ[R] M => ⨂ₜ[R] (_ : ι), f := by
    funext f
    simp
  -- So their span is the image of the invariants under the comparison map.
  have hspan : Submodule.span R (Set.range fun f : M →ₗ[R] M => map fun _ : ι => f) =
      Submodule.map (piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M)).toLinearMap
        (reindexRepresentation R (M →ₗ[R] M) ι).invariants := by
    rw [invariants_reindexRepresentation h, Submodule.map_span, ← Set.range_comp, hdiag]
  rw [hspan, Submodule.mem_map_equiv, Representation.mem_invariants]
  refine forall_congr' fun σ => ?_
  -- Being fixed by `σ` is, after comparison, commuting with the permutation of the factors.
  have hkey := piTensorHomEquiv_reindexRepresentation_mul σ
    ((piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M)).symm T)
  rw [LinearEquiv.apply_symm_apply] at hkey
  refine ⟨fun hfix => ?_, fun hcomm => ?_⟩
  · rw [Commute, SemiconjBy, ← hkey, hfix, LinearEquiv.apply_symm_apply]
  · refine (piTensorHomEquiv R (fun _ : ι => M) (fun _ : ι => M)).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    have hcancel := congrArg (· * reindexRepresentation R M ι σ⁻¹) (hkey.trans hcomm.symm)
    simp only [mul_assoc, reindexRepresentation_mul_inv, mul_one] at hcancel
    exact hcancel

end Ring

end PiTensorProduct

namespace TauCeti

open PiTensorProduct

variable {R : Type*} {n d : ℕ} [CommRing R]

/-- *The commutant of the symmetric group on $`(R^n)^{\otimes d}`*, the Schur-Weyl reading of
{name}`PiTensorProduct.mem_span_range_map_const_iff_forall_commute`: when {lean}`d !` is invertible
in {lean}`R`, the endomorphisms of $`(R^n)^{\otimes d}` commuting with the permutations of the
tensor factors are exactly the {lean}`R`-linear combinations of the diagonal operators
$`f^{\otimes d}`, through which the general linear group acts. -/
theorem mem_span_range_map_const_iff_forall_commute_permTensorAction (h : IsUnit (d ! : R))
    (T : (⨂[R] _ : Fin d, Fin n → R) →ₗ[R] ⨂[R] _ : Fin d, Fin n → R) :
    T ∈ Submodule.span R
        (Set.range fun f : (Fin n → R) →ₗ[R] (Fin n → R) => map fun _ : Fin d => f) ↔
      ∀ σ : Equiv.Perm (Fin d), Commute T (permTensorAction R n d σ) := by
  rw [permTensorAction_def]
  exact mem_span_range_map_const_iff_forall_commute (by rwa [Fintype.card_fin]) T

end TauCeti
