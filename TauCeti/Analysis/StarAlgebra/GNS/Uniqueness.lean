/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.StarHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary uniqueness of cyclic realizations of a positive functional

Let $`\varphi` of type {name (full := TauCeti.StarPositiveFunctional)}`StarPositiveFunctional` $`A`
be a positive functional on a complex star algebra $`A`, and let $`\pi` be a $`\star`-representation
of $`A` by bounded operators on a Hilbert space $`H` with a vector $`\xi` such that
$`\langle \xi, \pi(a)(\xi) \rangle = \varphi(a)` for every $`a`. Then $`\|\pi a \xi\|` is the norm
of the class of $`a` in the completed GNS space
{name (full := TauCeti.StarPositiveFunctional.HilbertGNS)}`HilbertGNS` of $`\varphi`, and left
multiplication by every element of $`A` is bounded on the GNS space
({forward}`TauCeti.StarPositiveFunctional.continuous_leftMul_of_inner_apply_eq`). If moreover the
orbit $`\{\pi a \xi\}` is dense, then the space
{name (full := TauCeti.StarPositiveFunctional.HilbertGNS)}`HilbertGNS` of $`\varphi` and $`H` are
identified by the unitary {forward}`TauCeti.StarPositiveFunctional.hilbertGNSEquiv`, which sends the
class of $`a` to $`\pi a \xi` and intertwines left multiplication with $`\pi`. In the unital case it
is the unique unitary sending the canonical cyclic vector to $`\xi` and intertwining the GNS
representation with $`\pi` ({forward}`TauCeti.StarPositiveFunctional.existsUnique_hilbertGNSEquiv`).

No norm, topology or completeness is assumed on $`A`, no normalization of $`\varphi`, and
$`\varphi = 0` and $`H = 0` are allowed. The representation is any linear, multiplicative,
star-preserving map into the space of continuous $`\mathbb{C}`-linear maps from $`H` to $`H`, unital
or not. This follows the C⋆-algebra statement
{name (scope := "TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness")}`PositiveLinearMap.existsUnique_gnsEquiv`
(in {module -checked}`TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness`), which concerns Mathlib's GNS
construction for positive maps on C⋆-algebras, and extends it to algebraically positive functionals
on arbitrary star algebras.

## References

* G. J. Murphy, _C⋆-Algebras and Operator Theory_, Theorem 3.4.1 and §5.1.
* M. A. Rieffel, _C⋆-algebras_, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, pp. 10–14.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti.StarPositiveFunctional

section NonUnital

variable {A H F : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FunLike F A (H →L[ℂ] H)] [NonUnitalAlgHomClass F ℂ A (H →L[ℂ] H)]
  [StarHomClass F A (H →L[ℂ] H)]
  (φ : StarPositiveFunctional A) (π : F) (ξ : H)

omit [StarModule ℂ A] [IsScalarTower ℂ A A] in
/-- If {lean}`π` realizes {lean}`φ` at {lean}`ξ`, then the inner products of orbit vectors are the
GNS inner products. -/
theorem inner_apply_apply_of_inner_apply_eq (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a) (a b : A) :
    ⟪π a ξ, π b ξ⟫_ℂ = φ (star a * b) := by
  rw [← StarHomClass.inner_star_mul_right, hf]

/-- If {lean}`π` realizes {lean}`φ` at {lean}`ξ`, then each orbit vector {lean}`π a ξ` has the norm
of the class of {lean}`a` in the completed GNS space. -/
theorem norm_apply_eq_norm_hilbertClassMap (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a) (a : A) :
    ‖π a ξ‖ = ‖φ.hilbertClassMap a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [φ.norm_hilbertClassMap_sq, ← φ.inner_apply_apply_of_inner_apply_eq π ξ hf a a,
    ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]

/-- If some $`\star`-representation by bounded operators realizes {lean}`φ` at a vector, then left
multiplication by every element of {lean}`A` is continuous on the GNS space. -/
theorem continuous_leftMul_of_inner_apply_eq (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a) (a : A) :
    Continuous (φ.leftMul a) :=
  (φ.continuous_leftMul_iff a).mpr ⟨‖π a‖, norm_nonneg _,
    φ.apply_star_mul_self_le_of_cstar (ContinuousLinearMap.innerPositiveLinearMap ℂ ξ) π
      (fun x => by simp [hf]) le_rfl⟩

variable (hcyc : DenseRange (fun a : A => π a ξ)) (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a)

/-- The unitary from the completed GNS space of {lean}`φ` onto a cyclic realization $`(\pi, \xi)` of
{lean}`φ`. It sends the class of $`a` to $`\pi a \xi`. -/
def hilbertGNSEquiv : φ.HilbertGNS ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ A).extendOfIsometry φ.hilbertClassMap
    ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp (LinearMap.ofClass π))
    φ.denseRange_hilbertClassMap hcyc (φ.norm_apply_eq_norm_hilbertClassMap π ξ hf)

/-- The GNS unitary takes the class of {lean}`a` to the orbit vector {lean}`π a ξ`. -/
@[simp]
theorem hilbertGNSEquiv_hilbertClassMap (a : A) :
    φ.hilbertGNSEquiv π ξ hcyc hf (φ.hilbertClassMap a) = π a ξ :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- The inverse GNS unitary takes the orbit vector {lean}`π a ξ` to the class of {lean}`a`. -/
@[simp]
theorem hilbertGNSEquiv_symm_apply (a : A) :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm (π a ξ) = φ.hilbertClassMap a := by
  rw [LinearIsometryEquiv.symm_apply_eq, hilbertGNSEquiv_hilbertClassMap]

/-- The GNS unitary intertwines bounded GNS left multiplication by {lean}`a` with {lean}`π a`. -/
@[simp]
theorem hilbertGNSEquiv_hilbertLeftMul {a : A} (ha : Continuous (φ.leftMul a))
    (v : φ.HilbertGNS) :
    φ.hilbertGNSEquiv π ξ hcyc hf (φ.hilbertLeftMul ha v) =
      π a (φ.hilbertGNSEquiv π ξ hcyc hf v) := by
  refine φ.denseRange_hilbertClassMap.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp [map_mul]

/-- The inverse GNS unitary intertwines {lean}`π a` with bounded GNS left multiplication by
{lean}`a`. -/
@[simp]
theorem hilbertGNSEquiv_symm_apply_apply {a : A} (ha : Continuous (φ.leftMul a)) (w : H) :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm (π a w) =
      φ.hilbertLeftMul ha ((φ.hilbertGNSEquiv π ξ hcyc hf).symm w) := by
  rw [LinearIsometryEquiv.symm_apply_eq, hilbertGNSEquiv_hilbertLeftMul,
    LinearIsometryEquiv.apply_symm_apply]

/-- A linear isometric equivalence sending each GNS class $`[a]` to $`\pi a \xi` is the GNS unitary.
-/
theorem eq_hilbertGNSEquiv (U : φ.HilbertGNS ≃ₗᵢ[ℂ] H)
    (hU : ∀ a, U (φ.hilbertClassMap a) = π a ξ) : U = φ.hilbertGNSEquiv π ξ hcyc hf :=
  LinearIsometryEquiv.ext fun v => congrFun (φ.denseRange_hilbertClassMap.equalizer U.continuous
    (φ.hilbertGNSEquiv π ξ hcyc hf).continuous (funext fun a => by simp [hU])) v

end NonUnital

section Unital

variable {A H F : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FunLike F A (H →L[ℂ] H)] [AlgHomClass F ℂ A (H →L[ℂ] H)] [StarHomClass F A (H →L[ℂ] H)]
  (φ : StarPositiveFunctional A) (π : F) (ξ : H)
  (hcyc : DenseRange (fun a : A => π a ξ)) (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a)

/-- For a unital realization, the GNS unitary sends the canonical cyclic vector to {lean}`ξ`. -/
@[simp]
theorem hilbertGNSEquiv_hilbertCyclicVector :
    φ.hilbertGNSEquiv π ξ hcyc hf φ.hilbertCyclicVector = ξ := by
  simp [φ.hilbertCyclicVector_def]

/-- The inverse GNS unitary sends {lean}`ξ` to the canonical cyclic vector. -/
@[simp]
theorem hilbertGNSEquiv_symm_apply_self :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm ξ = φ.hilbertCyclicVector := by
  rw [LinearIsometryEquiv.symm_apply_eq, hilbertGNSEquiv_hilbertCyclicVector]

/-- The GNS unitary intertwines the GNS representation with {lean}`π`. -/
@[simp]
theorem hilbertGNSEquiv_boundedRepresentation (hA : ∀ a : A, Continuous (φ.leftMul a)) (a : A)
    (v : φ.HilbertGNS) :
    φ.hilbertGNSEquiv π ξ hcyc hf (φ.boundedRepresentation hA a v) =
      π a (φ.hilbertGNSEquiv π ξ hcyc hf v) := by
  rw [boundedRepresentation_apply, hilbertGNSEquiv_hilbertLeftMul]

/-- The inverse GNS unitary intertwines {lean}`π` with the GNS representation. -/
theorem hilbertGNSEquiv_symm_apply_apply_eq_boundedRepresentation
    (hA : ∀ a : A, Continuous (φ.leftMul a)) (a : A) (w : H) :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm (π a w) =
      φ.boundedRepresentation hA a ((φ.hilbertGNSEquiv π ξ hcyc hf).symm w) := by
  rw [boundedRepresentation_apply, hilbertGNSEquiv_symm_apply_apply]

include hcyc hf in
/-- *Uniqueness of the GNS representation.* A unital cyclic realization $`(\pi, \xi)` of {lean}`φ`
is unitarily equivalent to the GNS representation of {lean}`φ`, through a unique unitary sending the
canonical cyclic vector to {lean}`ξ` and intertwining the two representations. -/
theorem existsUnique_hilbertGNSEquiv :
    ∃! U : φ.HilbertGNS ≃ₗᵢ[ℂ] H, U φ.hilbertCyclicVector = ξ ∧
      ∀ (a : A) (v : φ.HilbertGNS),
        U (φ.boundedRepresentation (φ.continuous_leftMul_of_inner_apply_eq π ξ hf) a v) =
          π a (U v) := by
  refine ⟨φ.hilbertGNSEquiv π ξ hcyc hf,
    ⟨by simp, φ.hilbertGNSEquiv_boundedRepresentation π ξ hcyc hf _⟩, ?_⟩
  rintro U ⟨hvec, hinter⟩
  refine φ.eq_hilbertGNSEquiv π ξ hcyc hf U fun a => ?_
  simpa [hvec] using hinter a φ.hilbertCyclicVector

end Unital

end TauCeti.StarPositiveFunctional
