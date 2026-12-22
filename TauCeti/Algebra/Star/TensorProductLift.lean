/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting commuting star homomorphisms to a tensor product

Let $`A`, $`B` and $`C` be possibly nonunital star algebras over a commutative star ring $`R`. Two
non-unital star algebra homomorphisms $`\varphi : A \to C` and $`\psi : B \to C` whose values
commute, $`\varphi(a) \cdot \psi(b) = \psi(b) \cdot \varphi(a)`, combine to a non-unital star
algebra homomorphism $`A \otimes_{R} B \to C`, $`a \otimes b \mapsto \varphi(a) \cdot \psi(b)`. This
is the non-unital star version of Mathlib's
{name (scope := "Mathlib.RingTheory.TensorProduct.Maps")}`Algebra.TensorProduct.lift`, which takes
unital algebra homomorphisms.

Likewise, two non-unital star algebra homomorphisms $`f : A \to C` and $`g : B \to D` induce a
non-unital star algebra homomorphism $`A \otimes_{R} B \to C \otimes_{R} D`,
$`a \otimes b \mapsto f a \otimes g b`: the non-unital star version of Mathlib's
{name (scope := "Mathlib.RingTheory.TensorProduct.Maps")}`Algebra.TensorProduct.map`.

## Main declarations

* {forward}`Algebra.TensorProduct.liftNonUnitalStarAlgHom`: the star homomorphism
  $`a \otimes b \mapsto \varphi(a) \cdot \psi(b)`.
* {forward}`Algebra.TensorProduct.liftNonUnitalStarAlgHom_unique`: every star homomorphism out of
  the tensor product of unital star algebras is the integrated form of its restrictions along
  {forward}`Algebra.TensorProduct.includeLeftNonUnitalStarAlgHom` and
  {forward}`Algebra.TensorProduct.includeRightNonUnitalStarAlgHom`.
* {forward}`Algebra.TensorProduct.mapNonUnitalStarAlgHom`: the star homomorphism
  $`a \otimes b \mapsto f a \otimes g b`, with
  {forward}`Algebra.TensorProduct.mapNonUnitalStarAlgHom_id` and
  {forward}`Algebra.TensorProduct.mapNonUnitalStarAlgHom_comp`.
* {forward}`Algebra.TensorProduct.commNonUnitalStarAlgHom`: the flip
  $`a \otimes b \mapsto b \otimes a` as a star homomorphism $`A \otimes_{R} B \to B \otimes_{R} A`.
* {forward}`Algebra.TensorProduct.isStarOrtho_mapNonUnitalStarAlgHom_inl_inr`: the images of
  $`A \otimes_{R} B` and $`A' \otimes_{R} B` in $`(A \times A') \otimes_{R} B` are star-orthogonal.
* {forward}`Algebra.TensorProduct.mapNonUnitalStarAlgHom_fst_inl` and its siblings: the composites
  of $`\operatorname{inl} \otimes \operatorname{id}`,
  $`\operatorname{inr} \otimes \operatorname{id}` with
  $`\operatorname{fst} \otimes \operatorname{id}`, $`\operatorname{snd} \otimes \operatorname{id}`
  are the identity or zero.
-/

public section

open scoped TensorProduct StarRing

namespace Algebra.TensorProduct

section Lift

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [StarRing A] [NonUnitalSemiring B] [Module R B] [StarRing B]
  [NonUnitalSemiring C] [Module R C] [SMulCommClass R C C] [IsScalarTower R C C] [StarRing C]
  (φ : A →⋆ₙₐ[R] C) (ψ : B →⋆ₙₐ[R] C)

/-- The linear map $`a \otimes b \mapsto \varphi(a) \cdot \psi(b)` underlying
{forward}`liftNonUnitalStarAlgHom`. -/
private noncomputable def liftLinear : A ⊗[R] B →ₗ[R] C :=
  TensorProduct.lift <| (LinearMap.mul R C).compl₁₂ (φ : A →ₗ[R] C) (ψ : B →ₗ[R] C)

private theorem liftLinear_tmul (a : A) (b : B) : liftLinear φ ψ (a ⊗ₜ b) = φ a * ψ b :=
  (rfl)

variable {φ ψ}

private theorem liftLinear_star [StarRing R] [StarModule R A] [StarModule R B]
    (h : ∀ a b, Commute (φ a) (ψ b)) (x : A ⊗[R] B) :
    liftLinear φ ψ (star x) = star (liftLinear φ ψ x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [star_add, hx, hx']
  | tmul a b =>
    rw [TensorProduct.star_tmul, liftLinear_tmul, liftLinear_tmul, star_mul, ← map_star,
      ← map_star, (h _ _).eq]

variable [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B] [IsScalarTower R B B]

private theorem liftLinear_mul (h : ∀ a b, Commute (φ a) (ψ b)) (x y : A ⊗[R] B) :
    liftLinear φ ψ (x * y) = liftLinear φ ψ x * liftLinear φ ψ y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | tmul a' b' =>
      rw [tmul_mul_tmul, liftLinear_tmul, liftLinear_tmul, liftLinear_tmul, map_mul, map_mul,
        (h a' b).mul_mul_mul_comm]

variable [StarRing R] [StarModule R A] [StarModule R B]

variable (φ ψ) in
/-- *The tensor product of commuting star homomorphisms*: the non-unital star algebra homomorphism
$`A \otimes_{R} B \to C`, $`a \otimes b \mapsto \varphi(a) \cdot \psi(b)`, for {lean}`φ` and
{lean}`ψ` with commuting values. -/
noncomputable def liftNonUnitalStarAlgHom (h : ∀ a b, Commute (φ a) (ψ b)) :
    A ⊗[R] B →⋆ₙₐ[R] C where
  __ := liftLinear φ ψ
  map_zero' := map_zero _
  map_mul' := liftLinear_mul h
  map_star' := liftLinear_star h

@[simp]
theorem liftNonUnitalStarAlgHom_tmul (h : ∀ a b, Commute (φ a) (ψ b)) (a : A) (b : B) :
    liftNonUnitalStarAlgHom φ ψ h (a ⊗ₜ b) = φ a * ψ b :=
  (rfl)

end Lift

section Include

variable {R A B C : Type*} [CommSemiring R] [StarRing R]

/-- The star homomorphism $`a \mapsto a \otimes 1` from {lean}`A` into $`A \otimes_{R} B`, for
unital {lean}`B`: the non-unital star version of Mathlib's
{name}`Algebra.TensorProduct.includeLeft`. -/
noncomputable def includeLeftNonUnitalStarAlgHom [NonUnitalSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [StarRing A] [StarModule R A] [Semiring B]
    [Algebra R B] [StarRing B] [StarModule R B] : A →⋆ₙₐ[R] A ⊗[R] B where
  toFun a := a ⊗ₜ 1
  map_smul' c a := TensorProduct.smul_tmul' c a 1 |>.symm
  map_zero' := TensorProduct.zero_tmul A 1
  map_add' a a' := TensorProduct.add_tmul a a' 1
  map_mul' a a' := by rw [tmul_mul_tmul, one_mul]
  map_star' a := by rw [TensorProduct.star_tmul, star_one]

@[simp]
theorem includeLeftNonUnitalStarAlgHom_apply [NonUnitalSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [StarRing A] [StarModule R A] [Semiring B]
    [Algebra R B] [StarRing B] [StarModule R B] (a : A) :
    includeLeftNonUnitalStarAlgHom (B := B) a = a ⊗ₜ[R] 1 :=
  (rfl)

/-- The star homomorphism $`b \mapsto 1 \otimes b` from {lean}`B` into $`A \otimes_{R} B`, for
unital {lean}`A`: the non-unital star version of Mathlib's
{name}`Algebra.TensorProduct.includeRight`. -/
noncomputable def includeRightNonUnitalStarAlgHom [Semiring A] [Algebra R A] [StarRing A]
    [StarModule R A] [NonUnitalSemiring B] [Module R B] [SMulCommClass R B B]
    [IsScalarTower R B B] [StarRing B] [StarModule R B] : B →⋆ₙₐ[R] A ⊗[R] B where
  toFun b := 1 ⊗ₜ b
  map_smul' c b := TensorProduct.tmul_smul c 1 b
  map_zero' := TensorProduct.tmul_zero B 1
  map_add' b b' := TensorProduct.tmul_add 1 b b'
  map_mul' b b' := by rw [tmul_mul_tmul, one_mul]
  map_star' b := by rw [TensorProduct.star_tmul, star_one]

@[simp]
theorem includeRightNonUnitalStarAlgHom_apply [Semiring A] [Algebra R A] [StarRing A]
    [StarModule R A] [NonUnitalSemiring B] [Module R B] [SMulCommClass R B B]
    [IsScalarTower R B B] [StarRing B] [StarModule R B] (b : B) :
    includeRightNonUnitalStarAlgHom (A := A) b = 1 ⊗ₜ[R] b :=
  (rfl)

/-- Two star homomorphisms out of $`A \otimes_{R} B` that agree on every $`a \otimes b` are equal.
-/
@[ext high]
theorem nonUnitalStarAlgHom_ext [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [StarRing A] [StarModule R A] [NonUnitalSemiring B] [Module R B]
    [SMulCommClass R B B] [IsScalarTower R B B] [StarRing B] [StarModule R B]
    [NonUnitalSemiring C] [Module R C] [Star C] {f g : A ⊗[R] B →⋆ₙₐ[R] C}
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add x y hx hy => rw [map_add, map_add, hx, hy]

section Unital

variable [Semiring A] [Algebra R A] [StarRing A] [StarModule R A] [Semiring B] [Algebra R B]
  [StarRing B] [StarModule R B] [NonUnitalSemiring C] [Module R C] [StarRing C]

/-- The restrictions $`a \mapsto \Phi (a \otimes 1)` and $`b \mapsto \Phi (1 \otimes b)` of a star
homomorphism {lean}`Φ` out of the tensor product of unital star algebras have commuting values. -/
theorem commute_comp_includeLeftNonUnitalStarAlgHom_includeRightNonUnitalStarAlgHom
    (Φ : A ⊗[R] B →⋆ₙₐ[R] C) (a : A) (b : B) :
    Commute ((Φ.comp includeLeftNonUnitalStarAlgHom) a)
      ((Φ.comp includeRightNonUnitalStarAlgHom) b) :=
  ((Commute.one_right a).tmul (Commute.one_left b)).map Φ

/-- *Uniqueness in the universal property of {name}`liftNonUnitalStarAlgHom`.* A star homomorphism
{lean}`Φ` out of the tensor product of unital star algebras is the integrated form of its
restrictions $`a \mapsto \Phi (a \otimes 1)` and $`b \mapsto \Phi (1 \otimes b)`. -/
theorem liftNonUnitalStarAlgHom_unique
    [SMulCommClass R C C] [IsScalarTower R C C] (Φ : A ⊗[R] B →⋆ₙₐ[R] C) :
    liftNonUnitalStarAlgHom (Φ.comp includeLeftNonUnitalStarAlgHom)
      (Φ.comp includeRightNonUnitalStarAlgHom)
      (commute_comp_includeLeftNonUnitalStarAlgHom_includeRightNonUnitalStarAlgHom Φ) = Φ :=
  nonUnitalStarAlgHom_ext fun a b ↦ by
    simp only [liftNonUnitalStarAlgHom_tmul, NonUnitalStarAlgHom.comp_apply,
      includeLeftNonUnitalStarAlgHom_apply, includeRightNonUnitalStarAlgHom_apply, ← map_mul,
      tmul_mul_tmul, mul_one, one_mul]

end Unital

end Include

section Map

variable {R A B C D : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [StarRing A] [NonUnitalSemiring B] [Module R B] [StarRing B]
  [NonUnitalSemiring C] [Module R C] [StarRing C] [NonUnitalSemiring D] [Module R D] [StarRing D]
  (f : A →⋆ₙₐ[R] C) (g : B →⋆ₙₐ[R] D)

private theorem map_mul_of_nonUnitalStarAlgHom
    [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B] [IsScalarTower R B B]
    [SMulCommClass R C C] [IsScalarTower R C C] [SMulCommClass R D D] [IsScalarTower R D D]
    (x y : A ⊗[R] B) :
    TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D) (x * y) =
      TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D) x *
        TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D) y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul a' b' => simp [tmul_mul_tmul]

private theorem map_star_of_nonUnitalStarAlgHom [StarRing R] [StarModule R A] [StarModule R B]
    [StarModule R C] [StarModule R D] (x : A ⊗[R] B) :
    TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D) (star x) =
      star (TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D) x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [star_add, map_add, hx, hx']
  | tmul a b => simp [map_star]

variable [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B] [IsScalarTower R B B]
  [SMulCommClass R C C] [IsScalarTower R C C] [SMulCommClass R D D] [IsScalarTower R D D]
  [StarRing R] [StarModule R A] [StarModule R B] [StarModule R C] [StarModule R D]

/-- *The tensor product of star homomorphisms*: the non-unital star algebra homomorphism
$`A \otimes_{R} B \to C \otimes_{R} D`, $`a \otimes b \mapsto f a \otimes g b`. This is the
non-unital star version of Mathlib's
{name (scope := "Mathlib.RingTheory.TensorProduct.Maps")}`Algebra.TensorProduct.map`, which takes
unital algebra homomorphisms. -/
noncomputable def mapNonUnitalStarAlgHom : A ⊗[R] B →⋆ₙₐ[R] C ⊗[R] D where
  __ := TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D)
  map_zero' := map_zero _
  map_mul' := map_mul_of_nonUnitalStarAlgHom f g
  map_star' := map_star_of_nonUnitalStarAlgHom f g

@[simp]
theorem mapNonUnitalStarAlgHom_tmul (a : A) (b : B) :
    mapNonUnitalStarAlgHom f g (a ⊗ₜ b) = f a ⊗ₜ g b :=
  (rfl)

/-- The underlying function of {lean}`mapNonUnitalStarAlgHom f g` is
{lean}`TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D)`. -/
theorem coe_mapNonUnitalStarAlgHom :
    ⇑(mapNonUnitalStarAlgHom f g) = TensorProduct.map (f : A →ₗ[R] C) (g : B →ₗ[R] D) :=
  (rfl)

/-- The tensor product of the identities is the identity. -/
@[simp]
theorem mapNonUnitalStarAlgHom_id :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.id R A) (NonUnitalStarAlgHom.id R B) =
      NonUnitalStarAlgHom.id R (A ⊗[R] B) :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b => simp only [mapNonUnitalStarAlgHom_tmul, NonUnitalStarAlgHom.coe_id, id_eq]

/-- The tensor product of composites is the composite of the tensor products. -/
theorem mapNonUnitalStarAlgHom_comp {C' D' : Type*} [NonUnitalSemiring C'] [Module R C']
    [StarRing C'] [NonUnitalSemiring D'] [Module R D'] [StarRing D'] [SMulCommClass R C' C']
    [IsScalarTower R C' C'] [SMulCommClass R D' D'] [IsScalarTower R D' D'] [StarModule R C']
    [StarModule R D'] (f' : C →⋆ₙₐ[R] C') (g' : D →⋆ₙₐ[R] D') :
    mapNonUnitalStarAlgHom (f'.comp f) (g'.comp g) =
      (mapNonUnitalStarAlgHom f' g').comp (mapNonUnitalStarAlgHom f g) :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b => simp

end Map

section Comm

variable {R A B : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [NonUnitalSemiring B] [Module R B]

private theorem comm_mul [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B]
    [IsScalarTower R B B] (x y : A ⊗[R] B) :
    TensorProduct.comm R A B (x * y) =
      TensorProduct.comm R A B x * TensorProduct.comm R A B y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul a' b' => simp [tmul_mul_tmul]

private theorem comm_star [StarRing R] [StarRing A] [StarRing B] [StarModule R A]
    [StarModule R B] (x : A ⊗[R] B) :
    TensorProduct.comm R A B (star x) = star (TensorProduct.comm R A B x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [star_add, map_add, hx, hx']
  | tmul a b => simp

variable (R A B) [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B]
  [IsScalarTower R B B] [StarRing R] [StarRing A] [StarRing B] [StarModule R A] [StarModule R B]

/-- *The flip of a tensor product* as a non-unital star algebra homomorphism
$`A \otimes_{R} B \to B \otimes_{R} A`, $`a \otimes b \mapsto b \otimes a`. Its underlying linear
map is {name}`TensorProduct.comm`; this is the non-unital star version of Mathlib's
{name (scope := "Mathlib.RingTheory.TensorProduct.Maps")}`Algebra.TensorProduct.comm`. -/
noncomputable def commNonUnitalStarAlgHom : A ⊗[R] B →⋆ₙₐ[R] B ⊗[R] A where
  __ := TensorProduct.comm R A B
  map_zero' := map_zero _
  map_mul' := comm_mul
  map_star' := comm_star

@[simp]
theorem commNonUnitalStarAlgHom_tmul (a : A) (b : B) :
    commNonUnitalStarAlgHom R A B (a ⊗ₜ b) = b ⊗ₜ a :=
  (rfl)

/-- The underlying function of {lean}`commNonUnitalStarAlgHom R A B` is
{lean}`TensorProduct.comm R A B`. -/
theorem coe_commNonUnitalStarAlgHom :
    ⇑(commNonUnitalStarAlgHom R A B) = TensorProduct.comm R A B :=
  (rfl)

/-- Flipping twice is the identity. -/
@[simp]
theorem commNonUnitalStarAlgHom_comp_commNonUnitalStarAlgHom :
    (commNonUnitalStarAlgHom R B A).comp (commNonUnitalStarAlgHom R A B) =
      NonUnitalStarAlgHom.id R (A ⊗[R] B) :=
  NonUnitalStarAlgHom.ext fun x ↦ TensorProduct.comm_comm R B A x

end Comm

section Prod

variable {R A A' B : Type*} [CommSemiring R] [StarRing R]
  [NonUnitalSemiring A] [Module R A] [StarRing A] [SMulCommClass R A A] [IsScalarTower R A A]
  [StarModule R A] [NonUnitalSemiring A'] [Module R A'] [StarRing A'] [SMulCommClass R A' A']
  [IsScalarTower R A' A'] [StarModule R A'] [NonUnitalSemiring B] [Module R B] [StarRing B]
  [SMulCommClass R B B] [IsScalarTower R B B] [StarModule R B]

/-- The images of $`A \otimes_{R} B` and $`A' \otimes_{R} B` in $`(A \times A') \otimes_{R} B` under
$`\operatorname{inl} \otimes \operatorname{id}` and $`\operatorname{inr} \otimes \operatorname{id}`
are star-orthogonal. -/
theorem isStarOrtho_mapNonUnitalStarAlgHom_inl_inr (y : A ⊗[R] B) (z : A' ⊗[R] B) :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl R A A') (NonUnitalStarAlgHom.id R B) y ⋆⟂
      mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr R A A') (NonUnitalStarAlgHom.id R B) z := by
  set f := mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl R A A') (NonUnitalStarAlgHom.id R B)
  set g := mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr R A A') (NonUnitalStarAlgHom.id R B)
  have inl_mul_inr (y : A ⊗[R] B) (z : A' ⊗[R] B) : f y * g z = 0 := by
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, add_mul, ih₁, ih₂, add_zero]
    | tmul a b =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, mul_add, ih₁, ih₂, add_zero]
      | tmul a' b' => simp [f, g, ← Prod.zero_eq_mk]
  rw [isStarOrtho_iff, ← map_star]
  refine ⟨inl_mul_inr y (star z), ?_⟩
  rw [← star_star (g (star z) * f y), star_mul, ← map_star, ← map_star, inl_mul_inr, star_zero]

/-- Every $`x \in (A \times A') \otimes_{R} B` is
$`(\operatorname{inl} \otimes \operatorname{id})((\operatorname{fst} \otimes \operatorname{id})(x)) + (\operatorname{inr} \otimes \operatorname{id})((\operatorname{snd} \otimes \operatorname{id})(x))`.
-/
theorem mapNonUnitalStarAlgHom_inl_fst_add_inr_snd (x : (A × A') ⊗[R] B) :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl R A A') (NonUnitalStarAlgHom.id R B)
        (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.fst R A A') (NonUnitalStarAlgHom.id R B) x) +
      mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr R A A') (NonUnitalStarAlgHom.id R B)
        (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.snd R A A') (NonUnitalStarAlgHom.id R B) x) =
      x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]
  | tmul a b =>
    simp only [mapNonUnitalStarAlgHom_tmul, NonUnitalStarAlgHom.inl_apply,
      NonUnitalStarAlgHom.inr_apply, NonUnitalStarAlgHom.fst_apply, NonUnitalStarAlgHom.snd_apply,
      NonUnitalStarAlgHom.coe_id, id_eq, ← TensorProduct.add_tmul, Prod.mk_add_mk, add_zero,
      zero_add]

/-- $`(\operatorname{fst} \otimes \operatorname{id}) \circ
(\operatorname{inl} \otimes \operatorname{id})` is the identity of $`A \otimes_{R} B`. -/
@[simp]
theorem mapNonUnitalStarAlgHom_fst_inl (y : A ⊗[R] B) :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.fst R A A') (NonUnitalStarAlgHom.id R B)
      (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl R A A') (NonUnitalStarAlgHom.id R B) y) =
      y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => simp

/-- $`(\operatorname{snd} \otimes \operatorname{id}) \circ
(\operatorname{inr} \otimes \operatorname{id})` is the identity of $`A' \otimes_{R} B`. -/
@[simp]
theorem mapNonUnitalStarAlgHom_snd_inr (z : A' ⊗[R] B) :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.snd R A A') (NonUnitalStarAlgHom.id R B)
      (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr R A A') (NonUnitalStarAlgHom.id R B) z) =
      z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => simp

/-- $`(\operatorname{fst} \otimes \operatorname{id}) \circ
(\operatorname{inr} \otimes \operatorname{id})` vanishes on $`A' \otimes_{R} B`. -/
@[simp]
theorem mapNonUnitalStarAlgHom_fst_inr (z : A' ⊗[R] B) :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.fst R A A') (NonUnitalStarAlgHom.id R B)
      (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr R A A') (NonUnitalStarAlgHom.id R B) z) =
      0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul a b => simp

/-- $`(\operatorname{snd} \otimes \operatorname{id}) \circ
(\operatorname{inl} \otimes \operatorname{id})` vanishes on $`A \otimes_{R} B`. -/
@[simp]
theorem mapNonUnitalStarAlgHom_snd_inl (y : A ⊗[R] B) :
    mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.snd R A A') (NonUnitalStarAlgHom.id R B)
      (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl R A A') (NonUnitalStarAlgHom.id R B) y) =
      0 := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul a b => simp

end Prod

end Algebra.TensorProduct
