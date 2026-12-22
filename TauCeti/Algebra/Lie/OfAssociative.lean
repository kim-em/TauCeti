/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# The left-regular representation of a Lie map into an associative algebra

Let $`q` be a Lie algebra map from $`L` into an associative $`R`-algebra $`A`, the latter
bracketed by its ring commutator. Left multiplication by the image of $`q` makes $`A` itself a
representation of $`L`:

$`x \cdot a = q(x) \cdot a`.

This is the _left-regular_ action along $`q`, and it is a different $`L`-module from the inner
derivation action $`x \cdot a = [q(x), a]` that {name}`LieAlgebra.ad` supplies; the two differ by
right multiplication ({forward}`LieHom.ad_apply_eq_leftRegularRep_sub_mulRight`), and only the
left-regular one has the left ideals of $`A` among its submodules. Kostant's isotypy theorem is a
statement about the left-regular action of a semisimple Lie algebra on the Clifford algebra of its
Killing form, so this file supplies the general construction that specialization needs.

Because the module structure it defines competes with the self-module structure of $`A` as a Lie
ring, the action is packaged as an $`R`-Lie algebra homomorphism $`L \to \operatorname{End}_R(A)`
(a {name}`LieHom` into {name}`Module.End`) rather than as an instance: a consumer installs the
associated {name}`LieRingModule` where it wants it, with {name}`LieRingModule.compLieHom`.

Since $`\operatorname{ad}(x) = \operatorname{mulLeft}(x) - \operatorname{mulRight}(x)`, a composite
of two adjoint operators of $`A` is a combination of products of left and right multiplications
({forward}`LieAlgebra.ad_comp_ad`). Traces of such products are often computable, which is how the
Killing form of the commutator Lie algebra of an associative algebra, such as
$`\operatorname{gl}(n)`, is evaluated.

If $`x \cdot x = c \cdot 1` is a scalar, then {forward_lean (ns := LieAlgebra)}`ad x` satisfies the
cubic $`(ad x)^3 = 4 c \cdot ad x` ({forward}`LieAlgebra.ad_pow_three_eq_smul_ad`), also inside any
Lie subalgebra containing $`x` ({forward}`LieSubalgebra.ad_pow_three_eq_smul_ad`).

## Main definitions

* {forward}`LieHom.leftRegularRep`: the left-regular representation
  $`L \to \operatorname{End}_R(A)`, a Lie algebra homomorphism over $`R`, along $`q`.

## Main results

* {forward}`LieHom.leftRegularRep_apply`: it acts by left multiplication.
* {forward}`LieHom.leftRegularRep_eq_zero_iff`: an element acts by zero exactly when its image is
  zero.
* {forward}`LieHom.leftRegularRep_injective_iff`: it is faithful exactly when $`q` is injective,
  because left multiplication determines the multiplier.
* {forward}`LieHom.leftRegularRep_comp_mulRight`: right multiplications are intertwiners of the
  left-regular representation; this is the commutant that makes the isotypy arguments run.
* {forward}`LieHom.leftRegularRep_mem_of_mem`: every left ideal of $`A` is invariant.
* {forward}`LieHom.ad_apply_eq_leftRegularRep_sub_mulRight`: the inner derivation action is the
  difference of the left-regular action and right multiplication.
* {forward}`LieAlgebra.ker_ad_eq_centralizer`: the kernel of {forward_lean (ns := LieAlgebra)}`ad x`
  is the centralizer of $`x`.
* {forward}`LieAlgebra.ad_comp_ad`: $`ad x \circ ad y` expanded into left and right multiplications.
* {forward}`LieAlgebra.mul_mem_eigenspace_ad_add`, {forward}`LieAlgebra.eigenspace_ad_mul_le`:
  {forward_lean (ns := LieAlgebra)}`ad a` is a derivation of the product, so the eigenvalues of
  {forward_lean (ns := LieAlgebra)}`ad a` add on products.
* {forward}`LieAlgebra.ad_pow_three_eq_smul_ad`: $`(ad x)^3 = 4 c \cdot ad x` when
  $`x \cdot x = c \cdot 1`.
* {forward}`LieSubalgebra.ad_pow_three_eq_smul_ad`: the same cubic for
  {forward_lean (ns := LieAlgebra)}`ad x` on a Lie subalgebra.
* {forward}`LieSubalgebra.commute_coe_iff`: two elements of a Lie subalgebra of $`A` commute in $`A`
  exactly when their bracket vanishes.
* {forward}`Module.End.commutator_apply`: the bracket of two endomorphisms, applied to a vector.
* {forward}`TauCeti.map_lie_eq_zero`: a ring homomorphism into a commutative ring kills commutators.

## References

This is the general construction behind Kostant's Clifford-algebra setting; see
{module -checked}`TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.LeftRegular` for that
specialization.

* B. Kostant, _Clifford algebra analogue of the Hopf--Koszul--Samelson theorem_, Adv. Math. 125
  (1997), 275--350.
-/

public section

universe u v w

namespace LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} {A : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- *The left-regular representation along a Lie map into an associative algebra.* The Lie algebra
{lean}`L` acts on {lean}`A` by left multiplication by the image of {lean}`q`, which is a Lie action
because {lean}`q` turns the bracket of {lean}`L` into the ring commutator of {lean}`A`. -/
def leftRegularRep (q : L →ₗ⁅R⁆ A) : L →ₗ⁅R⁆ Module.End R A :=
  ((Algebra.lmul R A : A →ₐ[R] Module.End R A) : A →ₗ⁅R⁆ Module.End R A).comp q

/-- *The action formula.* {lean}`x` acts on {lean}`a` by left multiplication by {lean}`q x`. -/
@[simp, grind =]
theorem leftRegularRep_apply (q : L →ₗ⁅R⁆ A) (x : L) (a : A) :
    leftRegularRep q x a = q x * a :=
  (rfl)

/-- The endomorphism by which {lean}`x` acts is {lean}`LinearMap.mulLeft R (q x)`, which is how the
left-multiplication API of an associative algebra reaches the left-regular representation. -/
theorem leftRegularRep_eq_mulLeft (q : L →ₗ⁅R⁆ A) (x : L) :
    leftRegularRep q x = LinearMap.mulLeft R (q x) :=
  (rfl)

/-- An element acts nilpotently in its left-regular representation exactly when its image
in the associative target is nilpotent. -/
@[simp]
theorem isNilpotent_leftRegularRep_iff (q : L →ₗ⁅R⁆ A) (x : L) :
    IsNilpotent (leftRegularRep q x) ↔ IsNilpotent (q x) := by
  rw [leftRegularRep_eq_mulLeft, LinearMap.isNilpotent_mulLeft_iff]

/-- An element acts by zero in its left-regular representation exactly when its image in the
associative target is zero: the kernel of the representation is the kernel of {lean}`q`. -/
@[simp]
theorem leftRegularRep_eq_zero_iff (q : L →ₗ⁅R⁆ A) (x : L) :
    leftRegularRep q x = 0 ↔ q x = 0 := by
  rw [leftRegularRep_eq_mulLeft, LinearMap.mulLeft_eq_zero_iff]

/-- *The left-regular representation is faithful exactly when {lean}`q` is injective.* It is the
composite of {lean}`q` with {name}`Algebra.lmul`, and left multiplication determines the multiplier
({name}`Algebra.lmul_injective`), so no information is lost in passing to left multiplications. -/
theorem leftRegularRep_injective_iff (q : L →ₗ⁅R⁆ A) :
    Function.Injective (leftRegularRep q) ↔ Function.Injective q :=
  Algebra.lmul_injective.of_comp_iff q

/-- *Right multiplication intertwines the left-regular representation with itself.* This is
associativity of {lean}`A`, read as the statement that the right multiplications lie in the
commutant of the image of {lean}`leftRegularRep q`. -/
theorem leftRegularRep_comp_mulRight (q : L →ₗ⁅R⁆ A) (x : L) (b : A) :
    (leftRegularRep q x).comp (LinearMap.mulRight R b) =
      (LinearMap.mulRight R b).comp (leftRegularRep q x) := by
  rw [leftRegularRep_eq_mulLeft, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact LinearMap.commute_mulLeft_right (R := R) (q x) b

/-- *Left ideals are invariant* under the left-regular representation: the action is by left
multiplication, which is exactly what a left ideal absorbs. -/
theorem leftRegularRep_mem_of_mem (q : L →ₗ⁅R⁆ A) (I : Ideal A) (x : L) {a : A}
    (ha : a ∈ I) : leftRegularRep q x a ∈ I := by
  rw [leftRegularRep_apply]
  exact I.mul_mem_left (q x) ha

/-- *The inner derivation action is the left-regular action minus right multiplication.* The two
{lean}`L`-module structures on {lean}`A` that {lean}`q` produces are therefore genuinely different;
only the left-regular one is built here. -/
theorem ad_apply_eq_leftRegularRep_sub_mulRight (q : L →ₗ⁅R⁆ A) (x : L) :
    LieAlgebra.ad R A (q x) = leftRegularRep q x - LinearMap.mulRight R (q x) := by
  rw [leftRegularRep_eq_mulLeft, LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply]

end LieHom

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]

/-- *The kernel of an adjoint operator of an associative algebra is a centralizer*: $`[x, y]`
vanishes exactly when $`y` commutes with {lean}`x`. -/
theorem ker_ad_eq_centralizer (x : A) :
    LinearMap.ker (ad R A x) = Subalgebra.toSubmodule (Subalgebra.centralizer R {x}) := by
  ext y
  simp [Subalgebra.mem_centralizer_iff, Ring.lie_def, sub_eq_zero, eq_comm]

/-- *The composite of two adjoint operators of an associative algebra*, expanded into left and right
multiplications: {lean}`∀ z : A, ⁅x, ⁅y, z⁆⁆ = x * y * z - x * z * y - y * z * x + z * y * x`. -/
theorem ad_comp_ad (x y : A) :
    ad R A x ∘ₗ ad R A y =
      LinearMap.mulLeft R (x * y) - LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R y -
        LinearMap.mulLeft R y ∘ₗ LinearMap.mulRight R x + LinearMap.mulRight R (y * x) := by
  ext1 z
  simp only [LinearMap.comp_apply, ad_apply, Ring.lie_def, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  noncomm_ring

/-- *The adjoint operators of an associative algebra are derivations of the product*, so their
eigenvalues add on products: if {lean}`x` and {lean}`y` are eigenvectors of {forward_lean}`ad a` of
eigenvalues {lean}`μ` and {lean}`ν`, then $`x \cdot y` is one of eigenvalue $`\mu + \nu`. -/
theorem mul_mem_eigenspace_ad_add {a x y : A} {μ ν : R} (hx : x ∈ (ad R A a).eigenspace μ)
    (hy : y ∈ (ad R A a).eigenspace ν) : x * y ∈ (ad R A a).eigenspace (μ + ν) := by
  rw [Module.End.mem_eigenspace_iff, ad_apply, Ring.lie_def] at hx hy ⊢
  calc a * (x * y) - x * y * a = (a * x - x * a) * y + x * (a * y - y * a) := by noncomm_ring
    _ = (μ + ν) • (x * y) := by rw [hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

/-- The eigenspaces of an adjoint operator of an associative algebra multiply like the pieces of a
grading: $`E_{\mu} \cdot E_{\nu} \le E_{\mu + \nu}`. -/
theorem eigenspace_ad_mul_le (a : A) (μ ν : R) :
    (ad R A a).eigenspace μ * (ad R A a).eigenspace ν ≤ (ad R A a).eigenspace (μ + ν) :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ mul_mem_eigenspace_ad_add hx hy

/-- *The adjoint action of a square root of a scalar.* If $`x \cdot x = c \cdot 1`, then
$`(ad x)^3 = 4 c \cdot ad x`, that is {lean}`∀ y : A, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = (4 * c) • ⁅x, y⁆`. -/
theorem ad_pow_three_eq_smul_ad {x : A} {c : R} (hx : x * x = c • 1) :
    ad R A x ^ 3 = (4 * c) • ad R A x := by
  ext1 y
  have key : (ad R A x ^ 3) y =
      (x * x) * (x * y) - 3 • ((x * x) * (y * x)) + 3 • (x * y * (x * x)) - y * x * (x * x) := by
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, ad_apply, Ring.lie_def]
    noncomm_ring
  rw [key, hx, LinearMap.smul_apply, ad_apply, Ring.lie_def]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  module

end LieAlgebra

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]

/-- Two elements of a Lie subalgebra of an associative algebra commute in the algebra exactly when
their bracket vanishes. -/
theorem commute_coe_iff {K : LieSubalgebra R A} {x y : K} : Commute (x : A) y ↔ ⁅x, y⁆ = 0 := by
  rw [commute_iff_lie_eq, ← coe_bracket, ZeroMemClass.coe_eq_zero]

/-- *The adjoint action of a square root of a scalar in a Lie subalgebra.* If {lean}`u` lies in a
Lie subalgebra {lean}`K` of {lean}`A` with $`u \cdot u = c \cdot 1`, then
$`(ad u)^3 = 4 c \cdot ad u` on {lean}`K`. -/
theorem ad_pow_three_eq_smul_ad {K : LieSubalgebra R A} {u : K} {c : R}
    (hu : (u : A) * u = c • 1) :
    LieAlgebra.ad R K u ^ 3 = (4 * c) • LieAlgebra.ad R K u := by
  ext1 v
  apply Subtype.ext
  rw [coe_ad_pow, LinearMap.smul_apply, SetLike.val_smul, coe_ad,
    LieAlgebra.ad_pow_three_eq_smul_ad hu, LinearMap.smul_apply]

end LieSubalgebra

namespace LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For $`N : x \mapsto f x \cdot u` with {lean}`f u = 0`, the bracket $`[N, [N, X]]` equals
$`(-2 \cdot f(X(u))) \cdot N`. -/
theorem lie_smulRight_lie_smulRight (f : M →ₗ[R] R) (u : M)
    (hu : f u = 0) (X : Module.End R M) :
    ⁅f.smulRight u, ⁅f.smulRight u, X⁆⁆ = (-(2 : R) * f (X u)) • f.smulRight u := by
  let N := f.smulRight u
  have hs : N * N = 0 := f.smulRight_mul_self_of_apply_eq_zero u hu
  have he : ⁅N, ⁅N, X⁆⁆ = -(N * X * N + N * X * N) := by
    calc
      ⁅N, ⁅N, X⁆⁆ = (N * N) * X - (N * X * N + N * X * N) + X * (N * N) := by
        simp only [LieRing.of_associative_ring_bracket]
        noncomm_ring
      _ = _ := by simp [hs]
  rw [he]
  ext x
  simp only [N, LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp, smulRight_apply,
    map_smul, LinearMap.smul_apply]
  module

end LinearMap

namespace Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {M : Type v} [Semiring R] [AddCommGroup M] [Module R M]

/-- The bracket of two endomorphisms, applied to a vector. -/
@[simp]
theorem commutator_apply (X Y : Module.End R M) (m : M) : ⁅X, Y⁆ m = X (Y m) - Y (X m) := by
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]

end Module.End

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A ring homomorphism into a commutative ring kills commutators. -/
theorem map_lie_eq_zero {B C F : Type*} [Ring B] [CommRing C] [FunLike F B C]
    [RingHomClass F B C] (ε : F) (a b : B) : ε ⁅a, b⁆ = 0 := by
  rw [Ring.lie_def, map_sub, map_mul, map_mul, mul_comm, sub_self]

end TauCeti
