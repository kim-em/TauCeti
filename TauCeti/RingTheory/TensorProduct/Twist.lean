/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting an algebra along an endomorphism of its scalars

Let $`k` be a commutative semiring, $`\varphi : k \to k` a ring endomorphism and $`A` a commutative
$`k`-algebra. The _twist_ $`A^{\varphi}` of $`A` along $`\varphi` is the scalar extension
$`k \otimes_{k,\varphi} A`, in which $`k` is regarded as a $`k`-algebra through $`\varphi`, so that
the balancing relation reads $`\mu \otimes (\lambda \cdot a) = (\varphi(\lambda) \mu) \otimes a`. It
is a commutative $`k`-algebra through its left factor. For a perfect ring $`k` of characteristic
$`p` and $`\varphi` its Frobenius $`\lambda \mapsto \lambda^p`, this is the Frobenius twist $`A^p`
of $`A`.

The tautological map $`a \mapsto 1 \otimes a`, {forward}`TauCeti.AlgebraTwist.mk`, is
$`\varphi`-semilinear:
$`\operatorname{mk}(\lambda \cdot a) = \varphi(\lambda) \cdot \operatorname{mk}(a)`. It is universal
among $`\varphi`-semilinear ring homomorphisms out of $`A`: these correspond to the $`k`-algebra
homomorphisms out of $`A^{\varphi}` ({forward}`TauCeti.AlgebraTwist.liftEquiv`). The twist is
functorial in $`k`-algebra homomorphisms.

When $`\varphi` is bijective, for instance the Frobenius of a perfect ring, the tautological map is
a ring isomorphism $`A \simeq_{+*} A^{\varphi}`, under which the scalar $`\lambda` acts on $`A` as
$`\varphi^{-1}(\lambda)` ({forward}`TauCeti.AlgebraTwist.untwistEquiv_smul`). This is the
same-vector model of the twist. For $`A = k` the twist is $`k` itself, by
$`\mu \otimes a \mapsto \mu \varphi(a)`, under which the tautological map is $`\varphi`
({forward}`TauCeti.AlgebraTwist.selfEquiv`).

Without a further choice the twist is not identified with $`A` as a $`k`-algebra. Such a choice is a
form: an $`R`-algebra $`A_0` with $`A = k \otimes_{R} A_0`, where $`\varphi = \psi` is an
$`R`-algebra endomorphism of $`k`. Then $`\psi \otimes id`, which fixes $`A_0` and applies $`\psi`
to scalars, is a $`\psi`-semilinear endomorphism of $`k \otimes_{R} A_0`, and it identifies the
twist of $`k \otimes_{R} A_0` with $`k \otimes_{R} A_0` ({forward}`TauCeti.AlgebraTwist.formEquiv`).
A $`\psi`-semilinear ring homomorphism $`f` out of $`k \otimes_{R} A_0` is then linearized to the
unique $`k`-algebra homomorphism $`L` with $`L \circ (\psi \otimes id) = f`
({forward}`TauCeti.AlgebraTwist.linearize`). When $`\psi` is invertible,
$`L = f \circ (\psi^{-1} \otimes id)`: the inverse of $`\psi` is applied on the source. For
$`R = \mathbb{F}_p` and the Frobenius of a perfect $`\mathbb{F}_p`-algebra $`k`, with
exponent $`p` over $`\mathbb{F}_p`, this linearizes Frobenius-semilinear maps along an
$`\mathbb{F}_p`-form. That Frobenius is
{name (scope := "Mathlib.FieldTheory.Finite.Basic")}`FiniteField.frobeniusAlgEquiv`

This is the algebraic counterpart of the Frobenius twist of a scheme over a base of characteristic
$`p`, {module -checked}`TauCeti.AlgebraicGeometry.Frobenius.Twist`, there a pullback along the
absolute Frobenius of the base; here the twist is along an arbitrary endomorphism of the
coefficients, with its universal property for semilinear maps.

## Main definitions

* {forward}`TauCeti.AlgebraTwist` φ A: the twist $`k \otimes_{k,\varphi} A` of the $`k`-algebra $`A`
  along $`\varphi`.
* {forward}`TauCeti.AlgebraTwist.mk`: the tautological $`\varphi`-semilinear map from $`A` to
  $`A^{\varphi}`, a ring homomorphism.
* {forward}`TauCeti.AlgebraTwist.tensorEquiv`: the twist as the tensor product
  $`\operatorname{Coeff}(\varphi) \otimes_{k} A`, as rings.
* {forward}`TauCeti.AlgebraTwist.lift`, {forward}`TauCeti.AlgebraTwist.liftEquiv`: the $`k`-algebra
  homomorphism from $`A^{\varphi}` to $`B` induced by a $`\varphi`-semilinear ring homomorphism from
  $`A` to $`B`, and the resulting equivalence.
* {forward}`TauCeti.AlgebraTwist.map`: functoriality in $`k`-algebra homomorphisms.
* {forward}`TauCeti.AlgebraTwist.untwistEquiv`: for bijective $`\varphi`, the ring isomorphism
  $`A^{\varphi} \simeq_{+*} A`.
* {forward}`TauCeti.AlgebraTwist.selfEquiv`: the $`k`-algebra isomorphism between $`k^{\varphi}` and
  $`k`.
* {forward}`TauCeti.AlgebraTwist.formEquiv`: for an $`R`-algebra endomorphism $`\psi` of $`k`, the
  $`k`-algebra isomorphism between $`(k \otimes_{R} A_0)^{\psi}` and $`k \otimes_{R} A_0` induced by
  $`\psi \otimes id`.
* {forward}`TauCeti.AlgebraTwist.linearize`: the linearization along the form $`A_0` of a
  $`\psi`-semilinear ring homomorphism out of $`k \otimes_{R} A_0`.

## Main results

* {forward}`TauCeti.AlgebraTwist.mk_smul`: the balancing relation
  $`\operatorname{mk}(\lambda \cdot a) = \varphi(\lambda) \cdot \operatorname{mk}(a)`.
* {forward}`TauCeti.AlgebraTwist.algHom_ext`: $`k`-algebra homomorphisms out of $`A^{\varphi}` are
  determined by their composites with {forward (full := TauCeti.AlgebraTwist.mk)}`mk`.
* {forward}`TauCeti.AlgebraTwist.mk_bijective`: for bijective $`\varphi`, the tautological map is
  bijective.
* {forward}`TauCeti.AlgebraTwist.linearize_map`, {forward}`TauCeti.AlgebraTwist.eq_linearize_iff`:
  the linearization $`L` is the unique $`k`-algebra homomorphism with
  $`L \circ (\psi \otimes id) = f`.
* {forward}`TauCeti.AlgebraTwist.linearize_apply_of_algEquiv`: for invertible $`\psi`,
  $`L = f \circ (\psi^{-1} \otimes id)`.

## References

* T. Feng, _Smith theory and cyclic base change functoriality_, Forum Math. Pi *12* (2024),
  e1, Construction 5.17.
* D. Treumann and A. Venkatesh, _Functoriality, Smith theory, and the Brauer homomorphism_,
  Ann. of Math. (2) *183* (2016), §2.1.
-/

public section

open TensorProduct

namespace TauCeti

variable {k : Type*} [CommSemiring k] (φ : k →+* k)

/-- The coefficients of the twist along {lean}`φ`: a copy of the semiring {lean}`k`, regarded as a
{lean}`k`-algebra through {lean}`φ`. It is a separate type so that this {lean}`k`-algebra structure
is never confused with the {lean}`k`-algebra structure of {lean}`k` over itself. -/
@[ext]
structure AlgebraTwist.Coeff (φ : k →+* k) where
  /-- The coefficient given by an element of {lean}`k`. -/
  of ::
  /-- The element of {lean}`k` underlying a coefficient. -/
  val : k

namespace AlgebraTwist

/-- The coefficients are a copy of {lean}`k`. -/
def Coeff.equiv : Coeff φ ≃ k where
  toFun := Coeff.val
  invFun := Coeff.of
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Coeff.equiv_apply (c : Coeff φ) : Coeff.equiv φ c = c.val :=
  (rfl)

@[simp]
theorem Coeff.equiv_symm_apply (μ : k) : (Coeff.equiv φ).symm μ = Coeff.of μ :=
  (rfl)

instance : CommSemiring (Coeff φ) :=
  (Coeff.equiv φ).commSemiring

@[simp]
theorem Coeff.of_val (c : Coeff φ) : Coeff.of c.val = c :=
  (rfl)

@[simp]
theorem Coeff.val_zero : (0 : Coeff φ).val = 0 :=
  (rfl)

@[simp]
theorem Coeff.val_one : (1 : Coeff φ).val = 1 :=
  (rfl)

@[simp]
theorem Coeff.val_add (c d : Coeff φ) : (c + d).val = c.val + d.val :=
  (rfl)

@[simp]
theorem Coeff.val_mul (c d : Coeff φ) : (c * d).val = c.val * d.val :=
  (rfl)

/-- The identification of {lean}`k` with the coefficients of the twist, as rings. -/
def Coeff.ringEquiv : k ≃+* Coeff φ :=
  (Coeff.equiv φ).ringEquiv.symm

@[simp]
theorem Coeff.ringEquiv_apply (μ : k) : Coeff.ringEquiv φ μ = Coeff.of μ :=
  (rfl)

@[simp]
theorem Coeff.ringEquiv_symm_apply (c : Coeff φ) : (Coeff.ringEquiv φ).symm c = c.val :=
  (rfl)

instance : Algebra k (Coeff φ) :=
  ((Coeff.ringEquiv φ : k →+* Coeff φ).comp φ).toAlgebra

/-- The scalar $`\lambda` acts on the coefficients through {lean}`φ`: its image is
$`\varphi(\lambda)`. -/
@[simp]
theorem Coeff.algebraMap_apply (μ : k) : algebraMap k (Coeff φ) μ = Coeff.of (φ μ) :=
  (rfl)

/-- The scalar $`\lambda` multiplies a coefficient by $`\varphi(\lambda)`. -/
@[simp]
theorem Coeff.val_smul (μ : k) (c : Coeff φ) : (μ • c).val = φ μ * c.val :=
  (rfl)

end AlgebraTwist

variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The twist $`A^{\varphi} = k \otimes_{k,\varphi} A` of a commutative {lean}`k`-algebra {lean}`A`
along a ring endomorphism {lean}`φ` of {lean}`k`: the scalar extension of {lean}`A` along {lean}`φ`,
a {lean}`k`-algebra through its left factor. For the Frobenius of a perfect ring of characteristic
$`p`, this is the Frobenius twist $`A^p`. -/
@[expose]
def AlgebraTwist : Type _ :=
  AlgebraTwist.Coeff φ ⊗[k] A

namespace AlgebraTwist

instance : CommSemiring (AlgebraTwist φ A) :=
  inferInstanceAs (CommSemiring (Coeff φ ⊗[k] A))

/-- The twist is a {lean}`k`-algebra through its left factor {lean}`Coeff φ`, on which {lean}`k`
acts by multiplication, not through {lean}`φ`. -/
instance : Algebra k (AlgebraTwist φ A) :=
  Algebra.compHom (Coeff φ ⊗[k] A) (Coeff.ringEquiv φ : k →+* Coeff φ)

/-- The twist as the tensor product {lean}`Coeff φ ⊗[k] A` it is defined to be, as rings. This is
not a {lean}`k`-algebra isomorphism: the tensor product is a {lean}`k`-algebra through {lean}`φ`. -/
def tensorEquiv : Coeff φ ⊗[k] A ≃+* AlgebraTwist φ A :=
  RingEquiv.refl _

/-- The tautological map $`a \mapsto 1 \otimes a` from {lean}`A` to its twist. It is
{lean}`φ`-semilinear ({forward}`TauCeti.AlgebraTwist.mk_smul`). -/
def mk : A →+* AlgebraTwist φ A :=
  (tensorEquiv φ A : Coeff φ ⊗[k] A →+* AlgebraTwist φ A).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Coeff φ ⊗[k] A).toRingHom

private theorem mk_apply (a : A) : mk φ A a = tensorEquiv φ A (1 ⊗ₜ a) :=
  (rfl)

@[simp]
theorem tensorEquiv_symm_mk (a : A) : (tensorEquiv φ A).symm (mk φ A a) = 1 ⊗ₜ a :=
  (rfl)

private theorem algebraMap_apply (μ : k) :
    algebraMap k (AlgebraTwist φ A) μ = tensorEquiv φ A (Coeff.of μ ⊗ₜ 1) :=
  (rfl)

/-- The element $`\lambda \cdot \operatorname{mk}(a)` of the twist is $`\lambda \otimes a`. -/
theorem smul_mk_eq_tensorEquiv (μ : k) (a : A) :
    μ • mk φ A a = tensorEquiv φ A (Coeff.of μ ⊗ₜ a) := by
  rw [Algebra.smul_def, algebraMap_apply, mk_apply, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp]
theorem tensorEquiv_tmul (c : Coeff φ) (a : A) :
    tensorEquiv φ A (c ⊗ₜ a) = c.val • mk φ A a := by
  rw [smul_mk_eq_tensorEquiv, Coeff.of_val]

/-- The tautological map is {lean}`φ`-semilinear on scalars:
$`\operatorname{mk}(\lambda) = \varphi(\lambda)`. -/
@[simp]
theorem mk_algebraMap (μ : k) :
    mk φ A (algebraMap k A μ) = algebraMap k (AlgebraTwist φ A) (φ μ) := by
  rw [mk_apply, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, Coeff.algebraMap_apply,
    algebraMap_apply]

/-- The balancing relation of the twist: the tautological map is {lean}`φ`-semilinear,
$`\operatorname{mk}(\lambda \cdot a) = \varphi(\lambda) \cdot \operatorname{mk}(a)`. -/
@[simp]
theorem mk_smul (μ : k) (a : A) : mk φ A (μ • a) = φ μ • mk φ A a := by
  rw [Algebra.smul_def, map_mul, mk_algebraMap, ← Algebra.smul_def]

/-- Induction on the twist: every element is a finite sum of elements
$`\lambda \cdot \operatorname{mk}(a)`. -/
@[elab_as_elim]
theorem induction_on {motive : AlgebraTwist φ A → Prop} (x : AlgebraTwist φ A)
    (smul_mk : ∀ (μ : k) (a : A), motive (μ • mk φ A a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨x, rfl⟩ := (tensorEquiv φ A).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    rw [tensorEquiv_tmul]
    exact smul_mk _ a
  | add x y hx hy => simpa using add _ _ hx hy

/-- {lean}`k`-algebra homomorphisms out of the twist are determined by their composites with the
tautological map. -/
@[ext]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {f g : AlgebraTwist φ A →ₐ[k] B}
    (h : ∀ a, f (mk φ A a) = g (mk φ A a)) : f = g := by
  ext x
  induction x using induction_on with
  | smul_mk μ a => simp [h]
  | add x y hx hy => simp [hx, hy]

section liftAux

variable {B : Type*} [Semiring B] (g : k →+* B) (hg : ∀ μ b, Commute (g μ) b) (f : A →+* B)
  (h : ∀ μ, f (algebraMap k A μ) = g (φ μ))

/-- The ring homomorphism out of the twist given by a ring homomorphism {lean}`g` with central
values on the coefficients and a ring homomorphism {lean}`f` on {lean}`A` that agree on {lean}`k`,
in the sense that $`f(\lambda) = g(\varphi(\lambda))`. -/
private def liftAux : AlgebraTwist φ A →+* B :=
  letI : Algebra k B := (g.comp φ).toAlgebra' fun μ ↦ hg (φ μ)
  (Algebra.TensorProduct.lift (S := k)
    ({ g.comp ((Coeff.ringEquiv φ).symm : Coeff φ →+* k) with
        commutes' := fun μ ↦ by
          -- The local `k`-algebra structure on `B` is `g ∘ φ`.
          simpa using (RingHom.congr_fun (RingHom.algebraMap_toAlgebra' (g.comp φ) _) μ).symm } :
      Coeff φ →ₐ[k] B)
    ({ f with commutes' := h } : A →ₐ[k] B) fun _ _ ↦ hg _ _).toRingHom.comp
    ((tensorEquiv φ A).symm : AlgebraTwist φ A →+* Coeff φ ⊗[k] A)

private theorem liftAux_tensorEquiv_tmul (c : Coeff φ) (a : A) :
    liftAux φ A g hg f h (tensorEquiv φ A (c ⊗ₜ a)) = g c.val * f a := by
  simp [liftAux, -tensorEquiv_tmul]

private theorem liftAux_smul_mk (μ : k) (a : A) :
    liftAux φ A g hg f h (μ • mk φ A a) = g μ * f a := by
  rw [smul_mk_eq_tensorEquiv, liftAux_tensorEquiv_tmul]

private theorem liftAux_mk (a : A) : liftAux φ A g hg f h (mk φ A a) = f a := by
  simpa using liftAux_smul_mk φ A g hg f h 1 a

private theorem liftAux_algebraMap (μ : k) :
    liftAux φ A g hg f h (algebraMap k (AlgebraTwist φ A) μ) = g μ := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one (mk φ A), liftAux_smul_mk, map_one, mul_one]

end liftAux

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The {lean}`k`-algebra homomorphism from $`A^{\varphi}` to $`B` induced by a {lean}`φ`-semilinear
ring homomorphism {lean}`f : A →+* B`, sending $`\lambda \otimes a` to $`\lambda \cdot f(a)`. -/
def lift (f : A →+* B) (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)) :
    AlgebraTwist φ A →ₐ[k] B :=
  { liftAux φ A (algebraMap k B) Algebra.commutes f hf with
    commutes' := liftAux_algebraMap φ A (algebraMap k B) Algebra.commutes f hf }

@[simp]
theorem lift_mk (f : A →+* B) (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)) (a : A) :
    lift φ A f hf (mk φ A a) = f a :=
  liftAux_mk φ A _ Algebra.commutes f hf a

/-- *The universal property of the twist.* The {lean}`φ`-semilinear ring homomorphisms
{lean}`A →+* B` correspond to the {lean}`k`-algebra homomorphisms from $`A^{\varphi}` to $`B`, by
composition with the tautological map. -/
def liftEquiv :
    {f : A →+* B // ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)} ≃
      (AlgebraTwist φ A →ₐ[k] B) where
  toFun f := lift φ A f.val f.property
  invFun F := ⟨(F : AlgebraTwist φ A →+* B).comp (mk φ A), fun μ ↦ by simp⟩
  left_inv f := Subtype.ext <| RingHom.ext fun a ↦ lift_mk φ A f.val f.property a
  right_inv F := algHom_ext φ A fun a ↦ lift_mk φ A _ _ a

@[simp]
theorem liftEquiv_apply (f : {f : A →+* B // ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)}) :
    liftEquiv φ A f = lift φ A f.val f.property :=
  (rfl)

@[simp]
theorem coe_liftEquiv_symm_apply (F : AlgebraTwist φ A →ₐ[k] B) :
    ((liftEquiv φ A).symm F : A →+* B) = (F : AlgebraTwist φ A →+* B).comp (mk φ A) :=
  (rfl)

section map

variable {A} {A' A'' : Type*} [CommSemiring A'] [Algebra k A'] [CommSemiring A''] [Algebra k A'']

/-- The twist is functorial: a {lean}`k`-algebra homomorphism {lean}`A →ₐ[k] A'` induces a
$`k`-algebra homomorphism from $`A^{\varphi}` to $`A'^{\varphi}`, sending $`\lambda \otimes a` to
$`\lambda \otimes g(a)`. -/
def map (g : A →ₐ[k] A') : AlgebraTwist φ A →ₐ[k] AlgebraTwist φ A' :=
  lift φ A ((mk φ A').comp g.toRingHom) fun μ ↦ by simp

@[simp]
theorem map_mk (g : A →ₐ[k] A') (a : A) : map φ g (mk φ A a) = mk φ A' (g a) :=
  lift_mk φ A _ _ a

@[simp]
theorem map_id : map φ (AlgHom.id k A) = AlgHom.id k (AlgebraTwist φ A) := by
  ext; simp

theorem map_comp (g : A →ₐ[k] A') (g' : A' →ₐ[k] A'') :
    map φ (g'.comp g) = (map φ g').comp (map φ g) := by
  ext; simp

end map

section Bijective

variable {φ}

/-- For bijective {lean}`φ`, the coefficients {lean}`Coeff φ` are {lean}`k` as a {lean}`k`-algebra,
by $`c \mapsto \varphi^{-1} c`. -/
private noncomputable def coeffAlgEquiv (hφ : Function.Bijective φ) : Coeff φ ≃ₐ[k] k :=
  AlgEquiv.ofCommutes ((Coeff.ringEquiv φ).symm.trans (RingEquiv.ofBijective φ hφ).symm)
    fun μ ↦ by simp [RingEquiv.symm_apply_eq]

/-- For bijective {lean}`φ`, the twist is isomorphic to {lean}`A` as a ring, inverting the
tautological map: $`\lambda \otimes a \mapsto \varphi^{-1}(\lambda) \cdot a`. Under this isomorphism
$`\lambda` acts on {lean}`A` as $`\varphi^{-1}(\lambda)`
({forward}`TauCeti.AlgebraTwist.untwistEquiv_smul`). -/
noncomputable def untwistEquiv (hφ : Function.Bijective φ) : AlgebraTwist φ A ≃+* A :=
  (tensorEquiv φ A).symm.trans
    ((Algebra.TensorProduct.congr (coeffAlgEquiv hφ) (AlgEquiv.refl : A ≃ₐ[k] A)).trans
      (Algebra.TensorProduct.lid k A)).toRingEquiv

@[simp]
theorem untwistEquiv_mk (hφ : Function.Bijective φ) (a : A) : untwistEquiv A hφ (mk φ A a) = a := by
  simp [untwistEquiv]

@[simp]
theorem untwistEquiv_symm_apply (hφ : Function.Bijective φ) (a : A) :
    (untwistEquiv A hφ).symm a = mk φ A a :=
  (untwistEquiv A hφ).symm_apply_eq.2 (untwistEquiv_mk A hφ a).symm

@[simp]
theorem mk_untwistEquiv (hφ : Function.Bijective φ) (x : AlgebraTwist φ A) :
    mk φ A (untwistEquiv A hφ x) = x := by
  rw [← untwistEquiv_symm_apply A hφ, RingEquiv.symm_apply_apply]

/-- For bijective {lean}`φ`, the tautological map $`A \to A^{\varphi}` is bijective. -/
theorem mk_bijective (hφ : Function.Bijective φ) : Function.Bijective (mk φ A) :=
  funext (untwistEquiv_symm_apply A hφ) ▸ (untwistEquiv A hφ).symm.bijective

/-- In the same-vector model of the twist, the scalar $`\lambda` acts on {lean}`A` as
$`\varphi^{-1}(\lambda)`. -/
@[simp]
theorem untwistEquiv_smul (hφ : Function.Bijective φ) (μ : k) (x : AlgebraTwist φ A) :
    untwistEquiv A hφ (μ • x) = (RingEquiv.ofBijective φ hφ).symm μ • untwistEquiv A hφ x := by
  obtain ⟨a, rfl⟩ := (mk_bijective A hφ).surjective x
  conv_lhs => rw [← (RingEquiv.ofBijective φ hφ).apply_symm_apply μ, RingEquiv.ofBijective_apply,
    ← mk_smul]
  rw [untwistEquiv_mk, untwistEquiv_mk]

end Bijective

section Self

/-- The twist of {lean}`k` along {lean}`φ` is {lean}`k`, by $`\mu \otimes a \mapsto \mu \varphi(a)`.
Under this isomorphism the tautological map $`k \to k^{\varphi}` is {lean}`φ`
({forward}`TauCeti.AlgebraTwist.selfEquiv_mk`). -/
def selfEquiv : AlgebraTwist φ k ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom (lift φ k φ fun _ ↦ rfl) (Algebra.ofId k _) (Algebra.ext_id _ _ _)
    (algHom_ext φ k fun a ↦ by simp [Algebra.ofId_apply, ← mk_algebraMap])

@[simp]
theorem selfEquiv_mk (a : k) : selfEquiv φ (mk φ k a) = φ a :=
  lift_mk φ k _ _ a

@[simp]
theorem selfEquiv_symm_apply (μ : k) :
    (selfEquiv φ).symm μ = algebraMap k (AlgebraTwist φ k) μ :=
  (rfl)

end Self

section Form

variable {R : Type*} [CommSemiring R] [Algebra R k] (ψ : k →ₐ[R] k) (A₀ : Type*) [CommSemiring A₀]
  [Algebra R A₀]

/-- The inverse of {forward}`TauCeti.AlgebraTwist.formEquiv`: the {lean}`k`-algebra homomorphism
$`k \otimes_{R} A_0 \to (k \otimes_{R} A_0)^{\psi}` sending $`\lambda \otimes a` to
$`\lambda \cdot \operatorname{mk}(1 \otimes a)`. -/
private def formEquivInv : k ⊗[R] A₀ →ₐ[k] AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀) :=
  letI : Algebra R (AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀)) :=
    ((algebraMap k _).comp (algebraMap R k)).toAlgebra
  haveI : IsScalarTower R k (AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgHom.liftEquiv R k A₀ _
    { (mk (ψ : k →+* k) (k ⊗[R] A₀)).comp
        (Algebra.TensorProduct.includeRight : A₀ →ₐ[R] k ⊗[R] A₀).toRingHom with
      commutes' := fun r ↦ by
        -- By the scalar tower `R → k → A^(ψ)` above, `r` acts on the twist through `k`, where
        -- `algebraMap R k r` is fixed by `ψ`.
        simpa [IsScalarTower.algebraMap_apply R k (AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀)),
          Algebra.TensorProduct.algebraMap_apply] using
          mk_algebraMap (ψ : k →+* k) (k ⊗[R] A₀) (algebraMap R k r) }

private theorem formEquivInv_tmul (μ : k) (a : A₀) :
    formEquivInv ψ A₀ (μ ⊗ₜ a) = μ • mk (ψ : k →+* k) (k ⊗[R] A₀) (1 ⊗ₜ a) := by
  simp [formEquivInv]

/-- *Identifying the twist through a form.* For an {lean}`R`-algebra endomorphism {lean}`ψ` of
{lean}`k` and an {lean}`R`-algebra {lean}`A₀`, the twist of $`k \otimes_{R} A_0` along {lean}`ψ` is
$`k \otimes_{R} A_0` itself, the tautological map becoming $`\psi \otimes id`
({forward}`TauCeti.AlgebraTwist.formEquiv_mk`). -/
noncomputable def formEquiv : AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀) ≃ₐ[k] k ⊗[R] A₀ :=
  AlgEquiv.ofAlgHom
    (lift (ψ : k →+* k) (k ⊗[R] A₀) (Algebra.TensorProduct.map ψ (AlgHom.id R A₀)).toRingHom
      fun _ ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (formEquivInv ψ A₀)
    (Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ by
      simp [formEquivInv_tmul]))
    (algHom_ext _ _ fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul μ a =>
        rw [show μ ⊗ₜ[R] a = μ • (1 : k) ⊗ₜ[R] a by simp [smul_tmul'], mk_smul]
        simp [formEquivInv_tmul]
      | add x y hx hy => simp_all)

@[simp]
theorem formEquiv_mk (x : k ⊗[R] A₀) :
    formEquiv ψ A₀ (mk (ψ : k →+* k) (k ⊗[R] A₀) x) =
      Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x :=
  lift_mk _ _ _ _ x

@[simp]
theorem formEquiv_symm_tmul (μ : k) (a : A₀) :
    (formEquiv ψ A₀).symm (μ ⊗ₜ a) = μ • mk (ψ : k →+* k) (k ⊗[R] A₀) (1 ⊗ₜ a) := by
  rw [AlgEquiv.symm_apply_eq, map_smul, formEquiv_mk]
  simp [smul_tmul']

variable {ψ A₀} (f : k ⊗[R] A₀ →+* B)
  (hf : ∀ μ, f (algebraMap k (k ⊗[R] A₀) μ) = algebraMap k B ((ψ : k →+* k) μ))

/-- The *linearization* along the form {lean}`A₀` of a {lean}`ψ`-semilinear ring homomorphism
{lean}`f : k ⊗[R] A₀ →+* B`: the unique {lean}`k`-algebra homomorphism $`L` with
$`L \circ (\psi \otimes id) = f` ({forward}`TauCeti.AlgebraTwist.eq_linearize_iff`). When {lean}`ψ`
is invertible, $`L = f \circ (\psi^{-1} \otimes id)`
({forward}`TauCeti.AlgebraTwist.linearize_apply_of_algEquiv`). -/
noncomputable def linearize : k ⊗[R] A₀ →ₐ[k] B :=
  (lift (ψ : k →+* k) (k ⊗[R] A₀) f hf).comp (formEquiv ψ A₀).symm.toAlgHom

private theorem linearize_eq_lift (x : k ⊗[R] A₀) :
    linearize f hf x = lift (ψ : k →+* k) (k ⊗[R] A₀) f hf ((formEquiv ψ A₀).symm x) :=
  (rfl)

@[simp]
theorem linearize_tmul (μ : k) (a : A₀) : linearize f hf (μ ⊗ₜ a) = μ • f (1 ⊗ₜ a) := by
  simp [linearize_eq_lift]

/-- The linearization recovers {lean}`f` after the semilinear endomorphism $`\psi \otimes id` of the
form. -/
@[simp]
theorem linearize_map (x : k ⊗[R] A₀) :
    linearize f hf (Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x) = f x := by
  rw [← formEquiv_mk, linearize_eq_lift, AlgEquiv.symm_apply_apply, lift_mk]

/-- The linearization is the only {lean}`k`-algebra homomorphism recovering {lean}`f` after
$`\psi \otimes id`. -/
theorem eq_linearize_iff (L : k ⊗[R] A₀ →ₐ[k] B) :
    L = linearize f hf ↔ ∀ x, L (Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x) = f x :=
  ⟨fun h ↦ h ▸ linearize_map f hf, fun h ↦ AlgHom.toRingHom_injective <|
    Algebra.TensorProduct.ringHom_ext (RingHom.ext fun μ ↦ by
      simpa [Algebra.TensorProduct.algebraMap_apply] using
        (L.commutes μ).trans ((linearize f hf).commutes μ).symm)
      (RingHom.ext fun a ↦ by simpa using h (1 ⊗ₜ a))⟩

/-- For an invertible $`\psi`, the linearization of {lean}`f` is $`f \circ (\psi^{-1} \otimes id)`:
the inverse of $`\psi` is applied on the source. -/
theorem linearize_apply_of_algEquiv {e : k ≃ₐ[R] k} {f : k ⊗[R] A₀ →+* B}
    (hf : ∀ μ, f (algebraMap k (k ⊗[R] A₀) μ) = algebraMap k B (((e : k →ₐ[R] k) : k →+* k) μ))
    (x : k ⊗[R] A₀) :
    linearize f hf x = f (Algebra.TensorProduct.map (e.symm : k →ₐ[R] k) (AlgHom.id R A₀) x) := by
  rw [← linearize_map f hf, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  simp

/-- Linearization is natural in the form: precomposing {lean}`f` with $`id \otimes g` for an
{lean}`R`-algebra homomorphism {lean}`g : A₀' →ₐ[R] A₀` precomposes its linearization with
$`id \otimes g`. -/
theorem linearize_comp_map {A₀' : Type*} [CommSemiring A₀'] [Algebra R A₀'] (g : A₀' →ₐ[R] A₀) :
    linearize (ψ := ψ) (f.comp (Algebra.TensorProduct.map (AlgHom.id k k) g).toRingHom)
        (fun μ ↦ by simpa [Algebra.TensorProduct.algebraMap_apply] using hf μ) =
      (linearize f hf).comp (Algebra.TensorProduct.map (AlgHom.id k k) g) :=
  AlgHom.toRingHom_injective <| Algebra.TensorProduct.ringHom_ext
    (RingHom.ext fun μ ↦ by simp) (RingHom.ext fun a ↦ by simp)

end Form

end AlgebraTwist

end TauCeti
