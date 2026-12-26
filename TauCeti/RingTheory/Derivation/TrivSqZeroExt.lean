/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Ideal.IsAugmentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations and points of trivial square-zero extensions

An $`R`-algebra homomorphism (an $`R`-algebra map from $`A` to {name}`TrivSqZeroExt` of $`B` and
$`M`) into the trivial square-zero extension of $`B` by a $`B`-bimodule $`M`, lifting a fixed point
(an $`R`-algebra map from $`A` to $`B`), is the same data as an $`R`-derivation of $`A` valued in
$`M`. This is the infinitesimal-lifting dictionary specialised to the square-zero extension
{name}`TrivSqZeroExt.fstHom` of $`R`, $`B` and $`M`. For $`M = B` it is the dual-number dictionary
({forward_lean}`DualNumber B = TrivSqZeroExt B B`), which identifies the tangent space of a functor
of points with a module of derivations: tangent vectors at a point are exactly the dual-number
points lying over it.

The fixed point is carried by the algebra-tower hypotheses {name}`Algebra` on $`A` and $`B`
{name}`IsScalarTower` for $`R`, $`A`, $`B`, as in
{module -checked}`Mathlib.RingTheory.Derivation.ToSquareZero`. For an arbitrary point $`\varphi`, an
$`R`-algebra map from $`A` to $`B`,, instantiate the tower locally with
{tactic}`letI := φ.toRingHom.toAlgebra` and {name}`IsScalarTower.of_algHom` applied to $`φ` — in a
fresh scope only: installing the instance where an {forward_lean}`SMul A B` already exists creates a
diamond, and derivations elaborated before it refer to the old point.

The $`B`-bimodule $`M` is an $`A`-module through the point: {name}`IsScalarTower` for $`A`, $`B`,
$`M` and {name}`IsScalarTower` for $`A`, $`B^{\mathrm{mop}}`, $`M` say that $`a` acts on either
side as $`\operatorname{algebraMap}(A, B, a)`. These are exactly the compatibilities the Leibniz
rule needs, and they hold for $`M = B` by instance.

The construction is direct (send $`d` to
$`a \mapsto \operatorname{inl}(\operatorname{algebraMap}(A, B, a)) + \operatorname{inr}(d(a))`),
which keeps $`B` an arbitrary semiring, where the ideal-general route through
{module -checked}`Mathlib.RingTheory.Derivation.ToSquareZero` would force a {name}`CommRing`.

## Main declarations

* {forward}`Derivation.liftTrivSqZeroExt`: extend an $`R`-derivation $`A \to M` along a compatible
  $`R`-algebra map from $`A` to $`B` into {forward_lean}`TrivSqZeroExt B M`.
* {forward}`TauCeti.derivationToTrivSqZeroExtEquivLift`: $`R`-derivations $`A \to M` are equivalent
  to lifts ($`R`-algebra maps from $`A` to {name}`TrivSqZeroExt` of $`B` and $`M`) of the
  structure point along {name}`TrivSqZeroExt.fstHom`.
* {forward}`TauCeti.tangentDualLift` and {forward}`TauCeti.tangentDualLiftEquiv`: lift an
  $`o`-semilinear functional on the kernel of a $`V`-algebra augmentation $`x` (a $`V`-algebra
  map from $`S` to $`V`) to a $`V`-algebra tangent vector (a $`V`-algebra map from $`S` to
  {name}`DualNumber` of $`k`) over $`o`.
-/

public section

namespace Derivation

open TrivSqZeroExt

/-- Extend an {lean}`R`-derivation {lean}`d : Derivation R A M` along a compatible {lean}`R`-algebra
map {lean}`ι : A →ₐ[R] B` into the trivial square-zero extension {lean}`TrivSqZeroExt B M`. This
generalizes the forward construction of {forward}`TauCeti.derivationToTrivSqZeroExtEquivLift` from
an algebra tower to an explicit structure map {lean}`ι` with compatible left and opposite scalar
actions. -/
def liftTrivSqZeroExt {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) :
    A →ₐ[R] TrivSqZeroExt B M where
  toFun a := inl (ι a) + inr (d a)
  map_one' := by simp
  map_mul' a b := by ext <;> simp [hsmul, hop]
  map_zero' := by simp
  map_add' a b := by ext <;> simp
  commutes' r := by simp [algebraMap_eq_inl']

/-- Value of {name}`Derivation.liftTrivSqZeroExt` on an element $`a : A`. -/
lemma liftTrivSqZeroExt_apply {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) (a : A) :
    d.liftTrivSqZeroExt ι hsmul hop a = inl (ι a) + inr (d a) := by
  rfl

/-- First component of {name}`Derivation.liftTrivSqZeroExt` agrees with the structure map {lean}`ι`.
-/
@[simp]
lemma liftTrivSqZeroExt_fst {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) (a : A) :
    fst (d.liftTrivSqZeroExt ι hsmul hop a) = ι a := by
  rw [liftTrivSqZeroExt_apply]
  simp

/-- Second component of {name}`Derivation.liftTrivSqZeroExt` agrees with the derivation {lean}`d`.
-/
@[simp]
lemma liftTrivSqZeroExt_snd {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) (a : A) :
    snd (d.liftTrivSqZeroExt ι hsmul hop a) = d a := by
  rw [liftTrivSqZeroExt_apply]
  simp

end Derivation

namespace TauCeti

open TrivSqZeroExt

section DerivationEquiv

variable (R A B : Type*) {M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
  [AddCommMonoid M] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
  [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]

variable {A B} in
/-- The first component of a lift of the structure point is that point. -/
private lemma fst_apply_of_comp_eq {ψ : A →ₐ[R] TrivSqZeroExt B M}
    (hψ : (fstHom R B M).comp ψ = IsScalarTower.toAlgHom R A B) (a : A) :
    fst (ψ a) = algebraMap A B a :=
  DFunLike.congr_fun hψ a

variable [Module A M] [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

variable {A B} in
/-- A derivation extends the structure point of the tower to a point of the trivial square-zero
extension: the value at $`a` has first component $`\operatorname{algebraMap}(A, B, a)` and second
component $`d(a)`. -/
private def liftOfDerivation (d : Derivation R A M) : A →ₐ[R] TrivSqZeroExt B M :=
  d.liftTrivSqZeroExt (IsScalarTower.toAlgHom R A B)
    (fun a m ↦ by simp [algebraMap_smul]) (fun a m ↦ by simp [← MulOpposite.algebraMap_apply])

/-- Lifting the structure point of an algebra to a trivial square-zero extension is the same
as giving a derivation: the equivalence between {lean}`R`-derivations $`A \to M` and points
{lean}`A →ₐ[R] TrivSqZeroExt B M` lying over the point {lean}`A →ₐ[R] B` of the tower. -/
def derivationToTrivSqZeroExtEquivLift :
    Derivation R A M ≃
      {ψ : A →ₐ[R] TrivSqZeroExt B M //
        (fstHom R B M).comp ψ = IsScalarTower.toAlgHom R A B} where
  toFun d := ⟨liftOfDerivation R d, by ext a; simp [liftOfDerivation]⟩
  invFun ψ :=
    { toLinearMap := (sndHom B M).restrictScalars R ∘ₗ ψ.val.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' a b := by
        simp [fst_apply_of_comp_eq R ψ.property, ← MulOpposite.algebraMap_apply] }
  left_inv d := by ext a; simp [liftOfDerivation]
  right_inv ψ := by ext a <;> simp [liftOfDerivation, fst_apply_of_comp_eq R ψ.property]

variable {R A B}

@[simp]
lemma derivationToTrivSqZeroExtEquivLift_apply_fst (d : Derivation R A M) (a : A) :
    fst ((derivationToTrivSqZeroExtEquivLift R A B d : A →ₐ[R] TrivSqZeroExt B M) a) =
      algebraMap A B a := by
  simp [derivationToTrivSqZeroExtEquivLift, liftOfDerivation]

@[simp]
lemma derivationToTrivSqZeroExtEquivLift_apply_snd (d : Derivation R A M) (a : A) :
    snd ((derivationToTrivSqZeroExtEquivLift R A B d : A →ₐ[R] TrivSqZeroExt B M) a) =
      d a := by
  simp [derivationToTrivSqZeroExtEquivLift, liftOfDerivation]

@[simp]
lemma derivationToTrivSqZeroExtEquivLift_symm_apply (ψ : {ψ : A →ₐ[R] TrivSqZeroExt B M //
      (fstHom R B M).comp ψ = IsScalarTower.toAlgHom R A B}) (a : A) :
    (derivationToTrivSqZeroExtEquivLift R A B).symm ψ a = snd (ψ.val a) := by
  simp [derivationToTrivSqZeroExtEquivLift]

end DerivationEquiv

section AugmentationLift

variable {V S k : Type*} [CommSemiring V] [CommRing S] [Algebra V S] [CommSemiring k]
  [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k}

private noncomputable def tangentDerivation (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) :
    letI : Algebra S k := (o : S →+* k).toAlgebra
    Derivation V S k :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  letI : IsScalarTower V S k := .of_algebraMap_eq fun v ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.coe_coe, o.commutes]
  let f : S →ₗ[V] k :=
    { toFun s := l (x.augmentationProjection s)
      map_add' a b := by rw [map_add, map_add]
      map_smul' v a := by
        rw [RingHom.id_apply, map_smul, ← algebraMap_smul S v, l.map_smulₛₗ]
        simp [o.commutes, Algebra.smul_def] }
  have hf (s : S) : f s = l (x.augmentationProjection s) := rfl
  { toLinearMap := f
    map_one_eq_zero' := by
      rw [hf, AlgHom.augmentationProjection_one, map_zero]
    leibniz' a b := by
      have hker : o (x.augmentationProjection a : S) = 0 :=
        o.apply_eq_zero_of_mem_ker_of_comp_augmentation ho (x.augmentationProjection a).property
      simp only [hf, x.augmentationProjection_mul, map_add, ← algebraMap_smul S (x a),
        ← algebraMap_smul S (x b), l.map_smulₛₗ, RingHom.coe_coe,
        o.apply_algebraMap_eq_of_comp_augmentation ho, hker, smul_eq_mul, zero_mul, add_zero,
        RingHom.smul_toAlgebra] }

private lemma tangentDerivation_apply (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) (s : S) :
    letI : Algebra S k := (o : S →+* k).toAlgebra
    tangentDerivation ho l s = l (x.augmentationProjection s) :=
  rfl

/-- Lift an {lean}`o`-semilinear functional {lean}`l` on the kernel of a {lean}`V`-algebra
augmentation {lean}`x : S →ₐ[V] V` to a {lean}`V`-algebra tangent vector
{lean}`S →ₐ[V] DualNumber k` lying over {lean}`o`. -/
noncomputable def tangentDualLift (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) :
    S →ₐ[V] DualNumber k :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  (tangentDerivation ho l).liftTrivSqZeroExt o
    (fun s y ↦ by simp [RingHom.smul_toAlgebra])
    (fun s y ↦ by
      simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact mul_comm _ _)

/-- The scalar component of {name}`TauCeti.tangentDualLift` is {lean}`o`. -/
@[simp]
theorem tangentDualLift_fst (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) (s : S) :
    (tangentDualLift ho l s).fst = o s :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  Derivation.liftTrivSqZeroExt_fst (tangentDerivation ho l) o _ _ s

/-- The infinitesimal component of {name}`TauCeti.tangentDualLift` at $`s : S` evaluates {lean}`l`
on the augmentation projection {lean}`x.augmentationProjection s`. -/
@[simp]
theorem tangentDualLift_snd (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) (s : S) :
    (tangentDualLift ho l s).snd = l (x.augmentationProjection s) :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  (Derivation.liftTrivSqZeroExt_snd (tangentDerivation ho l) o _ _ s).trans
    (tangentDerivation_apply ho l s)

/-- Value of {name}`TauCeti.tangentDualLift` on an element $`s : S`. -/
theorem tangentDualLift_apply (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) (s : S) :
    tangentDualLift ho l s =
      TrivSqZeroExt.inl (o s) + TrivSqZeroExt.inr (l (x.augmentationProjection s)) := by
  ext
  · simp
  · simp

/-- On $`\ker x`, the infinitesimal component of {name}`TauCeti.tangentDualLift` is {lean}`l`.
-/
theorem tangentDualLift_snd_of_mem_ker (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) {s : S}
    (hs : s ∈ RingHom.ker (x : S →+* V)) :
    (tangentDualLift ho l s).snd = l ⟨s, hs⟩ := by
  simp [x.augmentationProjection_of_mem_ker hs]

/-- Lifting the zero functional gives the scalar embedding {name}`TrivSqZeroExt.inlAlgHom` composed
with {lean}`o`. -/
@[simp]
theorem tangentDualLift_zero (ho : (Algebra.ofId V k).comp x = o) :
    tangentDualLift ho (0 : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) =
      (TrivSqZeroExt.inlAlgHom V k k).comp o := by
  ext s
  · simp
  · simp

/-- Recover the {lean}`o`-semilinear functional on $`\ker x` from a tangent vector over
{lean}`o`. -/
private noncomputable def tangentDualLiftInv (ho : (Algebra.ofId V k).comp x = o)
    (w : {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s}) :
    RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k where
  toFun s := (w.val (s : S)).snd
  map_add' a b := by simp
  map_smul' r a := by
    have ha_fst : (w.val (a : S)).fst = 0 :=
      (w.property a).trans (o.apply_eq_zero_of_mem_ker_of_comp_augmentation ho a.property)
    have hmul := congrArg TrivSqZeroExt.snd (w.val.map_mul r (a : S))
    simp [w.property r, ha_fst] at hmul ⊢

private lemma tangentDualLiftInv_apply (ho : (Algebra.ofId V k).comp x = o)
    (w : {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s}) (s : RingHom.ker (x : S →+* V)) :
    tangentDualLiftInv ho w s = (w.val (s : S)).snd :=
  rfl

/-- Equivalence between {lean}`o`-semilinear functionals on $`\ker x` and {lean}`V`-algebra
tangent vectors {lean}`S →ₐ[V] DualNumber k` lying over {lean}`o`. -/
noncomputable def tangentDualLiftEquiv (ho : (Algebra.ofId V k).comp x = o) :
    (RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) ≃
      {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s} where
  toFun l := ⟨tangentDualLift ho l, tangentDualLift_fst ho l⟩
  invFun := tangentDualLiftInv ho
  left_inv l := by
    ext s
    exact tangentDualLift_snd_of_mem_ker ho l s.property
  right_inv w := by
    ext s
    · rw [tangentDualLift_fst, w.property s]
    · have hx : (w.val (algebraMap V S (x s))).snd = 0 := by
        rw [w.val.commutes, TrivSqZeroExt.algebraMap_eq_inl']
        simp
      have hs : s = algebraMap V S (x s) + (s - algebraMap V S (x s)) :=
        (add_sub_cancel _ _).symm
      have hadd := congrArg TrivSqZeroExt.snd (congrArg w.val hs)
      simp only [map_add, TrivSqZeroExt.snd_add, hx, zero_add] at hadd
      rw [tangentDualLift_snd, tangentDualLiftInv_apply, x.coe_augmentationProjection]
      exact hadd.symm

/-- Forward application of {name}`TauCeti.tangentDualLiftEquiv`. -/
@[simp]
theorem tangentDualLiftEquiv_apply (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k) :
    (tangentDualLiftEquiv ho l : S →ₐ[V] DualNumber k) = tangentDualLift ho l := by
  simp [tangentDualLiftEquiv]

/-- Inverse application of {name}`TauCeti.tangentDualLiftEquiv`: on $`\ker x`, the recovered
functional evaluates a tangent vector via {lean}`fun s => (w.val s).snd`. -/
@[simp]
theorem tangentDualLiftEquiv_symm_apply (ho : (Algebra.ofId V k).comp x = o)
    (w : {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s}) (s : RingHom.ker (x : S →+* V)) :
    (tangentDualLiftEquiv ho).symm w s = (w.val (s : S)).snd := by
  rw [tangentDualLiftEquiv, Equiv.coe_fn_symm_mk, tangentDualLiftInv_apply]

/-- {name}`TauCeti.tangentDualLift` is injective on {lean}`o`-semilinear functionals on
$`\ker x`. -/
theorem tangentDualLift_injective (ho : (Algebra.ofId V k).comp x = o) :
    Function.Injective (tangentDualLift ho) :=
  fun _ _ h ↦ (tangentDualLiftEquiv ho).injective (Subtype.ext h)

/-- Two {lean}`o`-semilinear functionals on $`\ker x` yield the same tangent vector if and
only if they are equal. -/
@[simp]
theorem tangentDualLift_inj (ho : (Algebra.ofId V k).comp x = o)
    {l₁ l₂ : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k} :
    tangentDualLift ho l₁ = tangentDualLift ho l₂ ↔ l₁ = l₂ :=
  (tangentDualLift_injective ho).eq_iff

/-- When $`I \le \ker x` and {lean}`l` vanishes on {lean}`I`,
{lean}`TauCeti.tangentDualLift ho l` kills {lean}`I`. -/
theorem le_ker_tangentDualLift (ho : (Algebra.ofId V k).comp x = o) {I : Ideal S}
    (hI : I ≤ RingHom.ker (x : S →+* V)) (l : RingHom.ker (x : S →+* V) →ₛₗ[(o : S →+* k)] k)
    (hl : ∀ s (hs : s ∈ I), l ⟨s, hI hs⟩ = 0) :
    I ≤ RingHom.ker (tangentDualLift ho l : S →+* DualNumber k) := by
  intro s hs
  have hos : o s = 0 := o.apply_eq_zero_of_mem_ker_of_comp_augmentation ho (hI hs)
  rw [RingHom.mem_ker, RingHom.coe_coe]
  ext
  · simp [hos]
  · rw [tangentDualLift_snd_of_mem_ker ho l (hI hs), hl s hs, TrivSqZeroExt.snd_zero]

end AugmentationLift

end TauCeti
