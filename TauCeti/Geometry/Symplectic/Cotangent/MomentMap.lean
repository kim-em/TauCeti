/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Moment maps of cotangent-lifted linear actions

A linear map $`A` of a real normed space $`V` acts on the linear cotangent space
$`V \times \operatorname{StrongDual}(\mathbb{R}, V)`, with its canonical symplectic form
$`\omega((q, p), (q', p')) = p'(q) - p(q')`, by the cotangent lift of $`A`. Its *moment map* is

$`\langle\mu(q, p), A\rangle = p(A q)` ({forward}`TauCeti.cotangentMomentMap`),

the pairing of the covector $`p` with the vector $`A q` generated at the base point $`q`. This file
proves the moment map identities at the level of the linear group $`\operatorname{GL}(V)` and of its
Lie algebra.

For a continuous linear equivalence $`g` from $`V` to $`W`, the cotangent lift
$`(q, p) \mapsto (g q, p \circ g^{-1})` ({name}`ContinuousLinearEquiv.cotangent`) is a
symplectomorphism preserving the Liouville forms. The moment map is coadjoint equivariant along it:
$`\mu(g \cdot x)(A) = \mu(x)(g^{-1} A g)`
({forward}`ContinuousLinearEquiv.cotangentMomentMap_cotangent`).

For finite-dimensional $`V`, the infinitesimal cotangent lift $`(q, p) \mapsto (A q, -(p \circ A))`
is a Lie algebra homomorphism from $`\operatorname{End}_{\mathbb{R}}(V)` to the endomorphisms of
$`V \times \operatorname{StrongDual}(\mathbb{R}, V)` ({forward}`TauCeti.cotangentLiftLieHom`). It
defines an infinitesimal action of $`\operatorname{gl}(V)` by linear vector fields
({forward}`TauCeti.InfinitesimalAction.cotangentLinear`). Then:

* the infinitesimal cotangent lift takes values in
  $`\operatorname{sp}(V \times \operatorname{StrongDual}(\mathbb{R}, V))`
  ({forward}`TauCeti.cotangentLiftLieHom_mem_skewAdjointLieSubalgebra`), giving a Lie algebra
  homomorphism into it ({forward}`TauCeti.cotangentLiftSpLieHom`), and
  $`\mu_A(x) = \tfrac{1}{2} \omega(A_{T^*V} x, x)` is the linear symplectic moment map along it
  ({forward}`TauCeti.cotangentMomentMap_apply_eq_linearMomentMap`);
* $`\mu` is a moment map of this action ({forward}`TauCeti.isMomentMap_cotangentMomentMap`), and it
  is the contraction of the Liouville form with the generating vector fields,
  $`\langle\mu, A\rangle = \lambda(A_{T^*V})`
  ({forward}`TauCeti.cotangentLiouvilleForm_cotangentLiftLieHom`);
* $`\mu` is infinitesimally equivariant, $`\{\mu_A, \mu_B\} = \mu_{[A, B]}`
  ({forward}`TauCeti.poissonBracket_cotangentMomentMap`);
* the cotangent lift of $`g` carries the generating field of $`A` to that of $`g A g^{-1}`
  ({forward}`ContinuousLinearEquiv.cotangent_cotangentLiftLieHom`).

Restricting along a Lie algebra homomorphism $`\rho : \mathfrak{g} \to gl(V)` with
{name}`TauCeti.SmoothTwoForm.IsMomentMap.comp` gives the moment map
$`\langle\mu(q, p), Z\rangle = p(\rho(Z) q)` of the cotangent lift of any linear representation. For
the rotations $`\mathfrak{g} = so(V)` of a Euclidean space this is the angular momentum.

## Main declarations

* {forward}`TauCeti.cotangentMomentMap`: the moment map $`\langle\mu(q, p), A\rangle = p(A q)`.
* {forward}`TauCeti.cotangentLiftLieHom`: the infinitesimal cotangent lift
  $`(q, p) \mapsto (A q, -(p \circ A))`.
* {forward}`TauCeti.cotangentLiftSpLieHom`: the infinitesimal cotangent lift as a Lie algebra
  homomorphism into $`\operatorname{sp}(V \times \operatorname{StrongDual}(\mathbb{R}, V))`.
* {forward}`TauCeti.InfinitesimalAction.cotangentLinear`: the cotangent-lifted linear action of
  $`\operatorname{gl}(V)`.
* {forward}`TauCeti.isMomentMap_cotangentMomentMap`: $`\mu` is a moment map of this action.

## References

* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 12.1 (momentum maps of cotangent lifts).
* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *moment map of the cotangent-lifted linear action*: at a point $`(q, p)` of the linear
cotangent space {lean}`V × StrongDual ℝ V`, the linear form $`A \mapsto p(A q)` on the endomorphisms
of {lean}`V`. -/
def cotangentMomentMap (x : V × StrongDual ℝ V) : Module.Dual ℝ (Module.End ℝ V) :=
  (x.2 : V →ₗ[ℝ] ℝ) ∘ₗ LinearMap.applyₗ x.1

@[simp]
theorem cotangentMomentMap_apply (x : V × StrongDual ℝ V) (A : Module.End ℝ V) :
    cotangentMomentMap x A = x.2 (A x.1) :=
  (rfl)

end TauCeti

namespace ContinuousLinearEquiv

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- *Coadjoint equivariance of the cotangent moment map.* For a continuous linear equivalence
{lean}`g : V ≃L[ℝ] W`, $`\mu(g \cdot x)(A) = \mu(x)(g^{-1} A g)`. For $`W = V` this says
$`\mu(g \cdot x) = \operatorname{Ad}^*_g \mu(x)` for the adjoint action
$`\operatorname{Ad}_g A = g A g^{-1}` of $`\operatorname{GL}(V)` on $`\operatorname{gl}(V)`. -/
theorem cotangentMomentMap_cotangent (g : V ≃L[ℝ] W) (x : V × StrongDual ℝ V)
    (A : Module.End ℝ W) :
    cotangentMomentMap (g.cotangent x) A = cotangentMomentMap x (g.toLinearEquiv.symm.conj A) := by
  simp [LinearEquiv.conj_apply]

end ContinuousLinearEquiv

namespace TauCeti

section FiniteDimensional

attribute [local instance 100] LieRing.ofAssociativeRing

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The *infinitesimal cotangent lift* $`(q, p) \mapsto (A q, -(p \circ A))` of an endomorphism $`A`
of a finite-dimensional space {lean}`V`, as a Lie algebra homomorphism from $`\operatorname{gl}(V)`
to the endomorphisms of the linear cotangent space {lean}`V × StrongDual ℝ V`. -/
def cotangentLiftLieHom : Module.End ℝ V →ₗ⁅ℝ⁆ Module.End ℝ (V × StrongDual ℝ V) where
  toFun A := A.prodMap
    (-(ContinuousLinearMap.precomp ℝ (LinearMap.toContinuousLinearMap A)).toLinearMap)
  map_add' A B := LinearMap.ext fun x ↦ Prod.ext rfl <| ContinuousLinearMap.ext fun v ↦ by
    simp only [LinearMap.add_apply]
    simp
    ring
  map_smul' c A := LinearMap.ext fun x ↦ Prod.ext rfl <| ContinuousLinearMap.ext fun v ↦ by
    simp
  map_lie' {A B} := LinearMap.ext fun x ↦ Prod.ext rfl <| ContinuousLinearMap.ext fun v ↦ by
    simp only [LieRing.of_associative_ring_bracket]
    simp

variable {V}

@[simp]
theorem cotangentLiftLieHom_apply_fst (A : Module.End ℝ V) (x : V × StrongDual ℝ V) :
    (cotangentLiftLieHom V A x).1 = A x.1 :=
  (rfl)

@[simp]
theorem cotangentLiftLieHom_apply_snd_apply (A : Module.End ℝ V) (x : V × StrongDual ℝ V)
    (v : V) : (cotangentLiftLieHom V A x).2 v = -x.2 (A v) :=
  (rfl)

/-- The infinitesimal cotangent lift of an endomorphism is skew-adjoint for the canonical symplectic
form: it lies in $`\operatorname{sp}(V \times \operatorname{StrongDual}(\mathbb{R}, V))`. -/
theorem cotangentLiftLieHom_mem_skewAdjointLieSubalgebra (A : Module.End ℝ V) :
    cotangentLiftLieHom V A ∈
      skewAdjointLieSubalgebra (strongDualCotangentSymplecticForm (V := V)).toBilinForm := by
  -- `skewAdjointLieSubalgebra B` is defined as `B.skewAdjointSubmodule` with a bracket-closure
  -- proof attached, so membership in it is definitionally membership in that submodule. Mathlib
  -- has no rewrite lemma for this, so cross the wrapper to use `mem_skewAdjointSubmodule`.
  change _ ∈ LinearMap.skewAdjointSubmodule _
  rw [LinearMap.mem_skewAdjointSubmodule]
  intro x y
  simp

/-- The cotangent moment map is the contraction of the Liouville form with the generating vector
fields of the cotangent lift: $`\langle\mu(x), A\rangle = \lambda_x(A_{T^*V}(x))`. -/
theorem cotangentLiouvilleForm_cotangentLiftLieHom (A : Module.End ℝ V) (x : V × StrongDual ℝ V) :
    cotangentLiouvilleForm x (fun _ ↦ cotangentLiftLieHom V A x) = cotangentMomentMap x A := by
  simp

variable (V) in
/-- The *cotangent-lifted linear action* of $`\operatorname{gl}(V) =` {lean}`Module.End ℝ V` on the
linear cotangent space {lean}`V × StrongDual ℝ V` of a finite-dimensional space {lean}`V`, by the
linear vector fields $`(q, p) \mapsto (A q, -(p \circ A))`. -/
def InfinitesimalAction.cotangentLinear :
    InfinitesimalAction (Module.End ℝ V) 𝓘(ℝ, V × StrongDual ℝ V) (V × StrongDual ℝ V) :=
  (InfinitesimalAction.linear (V × StrongDual ℝ V)).comp (cotangentLiftLieHom V)

@[simp]
theorem InfinitesimalAction.cotangentLinear_apply (A : Module.End ℝ V) (x : V × StrongDual ℝ V) :
    InfinitesimalAction.cotangentLinear V A x = cotangentLiftLieHom V A x := by
  rw [InfinitesimalAction.cotangentLinear, InfinitesimalAction.comp_apply,
    InfinitesimalAction.linear_apply]

/-- The infinitesimal cotangent lift as a Lie algebra homomorphism into
$`\operatorname{sp}(V \times \operatorname{StrongDual}(\mathbb{R}, V))`. -/
def cotangentLiftSpLieHom :
    Module.End ℝ V →ₗ⁅ℝ⁆
      skewAdjointLieSubalgebra (strongDualCotangentSymplecticForm (V := V)).toBilinForm where
  toFun A := ⟨cotangentLiftLieHom V A, cotangentLiftLieHom_mem_skewAdjointLieSubalgebra A⟩
  map_add' A B := Subtype.ext <| map_add _ A B
  map_smul' c A := Subtype.ext <| map_smul _ c A
  map_lie' {A B} := Subtype.ext <| LieHom.map_lie _ A B

@[simp]
theorem coe_cotangentLiftSpLieHom (A : Module.End ℝ V) :
    (cotangentLiftSpLieHom A : Module.End ℝ (V × StrongDual ℝ V)) = cotangentLiftLieHom V A :=
  (rfl)

/-- The cotangent moment map is the linear symplectic moment map
$`\tfrac{1}{2} \omega(\tilde{A} x, x)` of the cotangent lift {forward_lean}`Ã` of {lean}`A`. -/
theorem cotangentMomentMap_apply_eq_linearMomentMap (x : V × StrongDual ℝ V)
    (A : Module.End ℝ V) :
    cotangentMomentMap x A =
      strongDualCotangentSymplecticForm.linearMomentMap x (cotangentLiftSpLieHom A) := by
  simp

/-- *The moment map of the cotangent-lifted linear action.* On the linear cotangent space of a
finite-dimensional space {lean}`V`, $`\langle\mu(q, p), A\rangle = p(A q)` is a moment map of the
action of $`\operatorname{gl}(V)` by the cotangent-lifted linear vector fields
$`(q, p) \mapsto (A q, -(p \circ A))`. -/
theorem isMomentMap_cotangentMomentMap :
    (strongDualCotangentSymplecticForm (V := V)).constSmooth.IsMomentMap
      (InfinitesimalAction.cotangentLinear V) cotangentMomentMap := by
  have hμ : cotangentMomentMap = fun x : V × StrongDual ℝ V ↦
      (strongDualCotangentSymplecticForm.linearMomentMap x).comp
        (cotangentLiftSpLieHom (V := V)).toLinearMap :=
    funext fun x ↦ LinearMap.ext fun A ↦ cotangentMomentMap_apply_eq_linearMomentMap x A
  have ha : InfinitesimalAction.cotangentLinear V =
      ((InfinitesimalAction.linear _).comp (skewAdjointLieSubalgebra _).incl).comp
        cotangentLiftSpLieHom :=
    InfinitesimalAction.ext fun A ↦ funext fun x ↦ by
      simp
      -- The two sides differ only in the additive structure on `V × StrongDual ℝ V`: the
      -- symplectic Lie subalgebra uses the one coming from the normed product.
      rfl
  rw [hμ, ha]
  exact (strongDualCotangentSymplecticForm (V := V)).isMomentMap_linearMomentMap.comp
    cotangentLiftSpLieHom

/-- *The cotangent moment map is infinitesimally equivariant*: it intertwines the commutator
bracket of $`\operatorname{gl}(V)` with the Poisson bracket, $`\{\mu_A, \mu_B\} = \mu_{[A, B]}`. -/
theorem poissonBracket_cotangentMomentMap (A B : Module.End ℝ V) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSymplecticForm (V := V)).constSmooth.poissonBracket
      (fun y ↦ cotangentMomentMap y A) (fun y ↦ cotangentMomentMap y B) x =
      cotangentMomentMap x ⁅A, B⁆ := by
  simp only [cotangentMomentMap_apply_eq_linearMomentMap,
    SymplecticForm.poissonBracket_linearMomentMap, LieHom.map_lie]

end FiniteDimensional

end TauCeti

namespace ContinuousLinearEquiv

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- *Equivariance of the infinitesimal cotangent lift.* The cotangent lift of a continuous linear
equivalence {lean}`g` carries the generating vector field of {lean}`A` to that of $`g A g^{-1}`. -/
theorem cotangent_cotangentLiftLieHom (g : V ≃L[ℝ] W) (A : Module.End ℝ V)
    (x : V × StrongDual ℝ V) :
    g.cotangent (cotangentLiftLieHom V A x) =
      cotangentLiftLieHom W (g.toLinearEquiv.conj A) (g.cotangent x) :=
  Prod.ext (by simp [LinearEquiv.conj_apply]) <| ContinuousLinearMap.ext fun w ↦ by
    simp [LinearEquiv.conj_apply]

end ContinuousLinearEquiv
