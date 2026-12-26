/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor overlaps and coactions

Let $`S` be a commutative $`R`-algebra and $`M` an $`S`-module (with the compatible $`R`-module
structure). A _tensor overlap_ on $`M` is an isomorphism
$`\theta : M \otimes_R S \cong S \otimes_R M` of $`S \otimes_R S`-modules satisfying the cocycle
condition $`\theta_{12} \circ \theta_{01} = \theta_{02}` on $`M \otimes_R S \otimes_R S`: this is
the classical presentation of a descent datum for modules along $`R \to S` ([Stacks, Definition
35.3.1](https://stacks.math.columbia.edu/tag/023F)). Here the scalar $`s \otimes t` acts on
$`M \otimes_R S` by $`m \otimes b \mapsto s m \otimes t b` and on $`S \otimes_R M` by
$`a \otimes m \mapsto s a \otimes t m`. We encode $`S \otimes_R S`-linearity as $`S`-linearity for
the first factors (the default $`S`-module structures on both tensor products) together with
compatibility with the second factors
($`\theta(m \otimes t b) = (1 \otimes t) \cdot \theta(m \otimes b)`), and the cocycle condition as
an equation of $`R`-linear maps.

A _coaction_ on $`M` is an $`S`-linear map $`d : M \to S \otimes_R M` satisfying the counit law
$`\Sigma a_i n_i = m` and the coassociativity law
$`\Sigma a_i \otimes d n_i = \Sigma a_i \otimes 1 \otimes n_i` whenever
$`d m = \Sigma a_i \otimes n_i`: a coalgebra for the comonad $`S \otimes_R -` on $`S`-modules.

This file proves, for an arbitrary $`R`-algebra $`S` and with no flatness hypothesis, that the two
notions determine each other:

* a tensor overlap $`\theta` gives the coaction
  {forward}`TauCeti.TensorOverlap.coaction` of $`\theta`, $`m \mapsto \theta (m \otimes 1)`.
  Its counit law ({forward}`TauCeti.TensorOverlap.liftBaseChange_coaction`)
  is the normalisation of $`\theta` on the diagonal, which holds for every overlap:
  multiplying the cocycle condition out shows that
  $`p = (s \otimes m \mapsto s m) \circ \theta (- \otimes 1)` is idempotent, and $`p` is injective
  because $`\theta` is invertible. Its coassociativity is the cocycle condition at
  $`m \otimes 1 \otimes 1`.
* a coaction $`d` gives the transition map {forward}`TauCeti.TensorOverlap.transition` of $`d`,
  $`m \otimes b \mapsto \Sigma a_i \otimes b n_i`, with inverse
  {forward}`TauCeti.TensorOverlap.transitionInv` of $`d`,
  $`s \otimes m \mapsto \Sigma s n_i \otimes a_i`; both inverse laws and the cocycle condition are
  coassociativity contracted along suitable trilinear maps.
* the two constructions are mutually inverse ({forward}`TauCeti.TensorOverlap.transition_coaction`,
  {forward}`TauCeti.TensorOverlap.coaction_transition`), and an $`S`-linear map intertwines two
  overlaps exactly when it intertwines their coactions
  ({forward}`TauCeti.TensorOverlap.lTensor_comp_eq_comp_rTensor_iff`).

The bundled statement, an equivalence between the category of tensor overlaps and the category of
coalgebras for Mathlib's comonad of
{name (scope := "Mathlib.Algebra.Category.ModuleCat.ChangeOfRings")}`ModuleCat.extendRestrictScalarsAdj`,
is in {module -checked}`TauCeti.Algebra.Category.ModuleCat.TensorOverlap`.

## References

* [The Stacks Project, Section 35.3, Descent for modules](https://stacks.math.columbia.edu/tag/023F)
-/

public section

open TensorProduct

namespace TauCeti.TensorOverlap

variable {R S M M' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

section Cocycle

variable (θ : M ⊗[R] S →ₗ[R] S ⊗[R] M)

/-- The base change $`\theta_{01} : M \otimes S \otimes S \to S \otimes M \otimes S` of
$`\theta : M \otimes S \to S \otimes M` along $`p_{01} : a \otimes b \mapsto a \otimes b \otimes 1`;
it sends $`m \otimes b \otimes c` to $`\theta (m \otimes b) \otimes c`. -/
def baseChange01 : (M ⊗[R] S) ⊗[R] S →ₗ[R] S ⊗[R] (M ⊗[R] S) :=
  (TensorProduct.assoc R S M S).toLinearMap ∘ₗ θ.rTensor S

/-- The base change $`\theta_{12} : S \otimes M \otimes S \to S \otimes S \otimes M` of
$`\theta : M \otimes S \to S \otimes M` along $`p_{12} : a \otimes b \mapsto 1 \otimes a \otimes b`;
it sends $`a \otimes m \otimes c` to $`a \otimes \theta (m \otimes c)`. -/
def baseChange12 : S ⊗[R] (M ⊗[R] S) →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  θ.lTensor S

/-- The base change $`\theta_{02} : M \otimes S \otimes S \to S \otimes S \otimes M` of
$`\theta : M \otimes S \to S \otimes M` along $`p_{02} : a \otimes b \mapsto a \otimes 1 \otimes b`;
if $`\theta (m \otimes c) = \Sigma a_i \otimes n_i`, it sends $`m \otimes b \otimes c` to
$`\Sigma a_i \otimes b \otimes n_i`. -/
def baseChange02 : (M ⊗[R] S) ⊗[R] S →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  (TensorProduct.comm R M S).toLinearMap.lTensor S ∘ₗ baseChange01 θ ∘ₗ
    (TensorProduct.rightComm R M S S).toLinearMap

@[simp]
theorem baseChange01_tmul (m : M) (b c : S) :
    baseChange01 θ ((m ⊗ₜ b) ⊗ₜ c) = TensorProduct.assoc R S M S (θ (m ⊗ₜ b) ⊗ₜ c) := by
  simp [baseChange01]

@[simp]
theorem baseChange12_tmul (a : S) (x : M ⊗[R] S) :
    baseChange12 θ (a ⊗ₜ x) = a ⊗ₜ θ x := by
  simp [baseChange12]

@[simp]
theorem baseChange02_tmul (m : M) (b c : S) :
    baseChange02 θ ((m ⊗ₜ b) ⊗ₜ c) =
      (TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (θ (m ⊗ₜ c) ⊗ₜ b)) := by
  simp [baseChange02]

end Cocycle

variable [Module S M] [IsScalarTower R S M] [Module S M'] [IsScalarTower R S M']

section Transition

variable (d : M →ₗ[S] S ⊗[R] M)

/-- The transition map $`\theta_d : M \otimes_R S \to S \otimes_R M` of a coaction {lean}`d`: if
$`d m = \Sigma a_i \otimes n_i`, then $`\theta_d (m \otimes b) = \Sigma a_i \otimes b n_i`. -/
def transition : M ⊗[R] S →ₗ[S] S ⊗[R] M :=
  AlgebraTensorModule.lift <| LinearMap.mk₂' S R
    (fun m b ↦ (Algebra.lsmul R R M b).baseChange S (d m))
    (fun m₁ m₂ b ↦ by simp)
    (fun s m b ↦ by simp)
    (fun m b₁ b₂ ↦ by rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply])
    (fun r m b ↦ by rw [map_smul, LinearMap.baseChange_smul, LinearMap.smul_apply])

@[simp]
theorem transition_tmul (m : M) (b : S) :
    transition d (m ⊗ₜ b) = (Algebra.lsmul R R M b).baseChange S (d m) := by
  simp [transition]

/-- The inverse $`\psi_d : S \otimes_R M \to M \otimes_R S` of the transition map of a coaction
{lean}`d`: if $`d m = \Sigma a_i \otimes n_i`, then
$`\psi_d (s \otimes m) = \Sigma s n_i \otimes a_i`. -/
def transitionInv : S ⊗[R] M →ₗ[S] M ⊗[R] S :=
  ((TensorProduct.comm R S M).toLinearMap ∘ₗ d.restrictScalars R).liftBaseChange S

@[simp]
theorem transitionInv_tmul (s : S) (m : M) :
    transitionInv d (s ⊗ₜ m) = s • TensorProduct.comm R S M (d m) := by
  simp [transitionInv]

end Transition

/-! ### From a coaction to a tensor overlap -/

section Coaction

variable (d : M →ₗ[S] S ⊗[R] M)

/-- The contraction $`a \otimes c \otimes v \mapsto a v \otimes b c`, used for
$`\psi_d \circ \theta_d = id`. -/
private def contractLeft (b : S) : S ⊗[R] (S ⊗[R] M) →ₗ[R] M ⊗[R] S :=
  (LinearMap.mulLeft R b).lTensor M ∘ₗ
    (((LinearMap.id : M →ₗ[R] M).liftBaseChange S).restrictScalars R).rTensor S ∘ₗ
    (TensorProduct.assoc R S M S).symm.toLinearMap ∘ₗ
    (TensorProduct.comm R S M).toLinearMap.lTensor S

private theorem contractLeft_tmul (b a c : S) (v : M) :
    contractLeft b (a ⊗ₜ (c ⊗ₜ v) : S ⊗[R] (S ⊗[R] M)) = (a • v) ⊗ₜ (b * c) := by
  simp [contractLeft]

/-- The contraction $`a \otimes c \otimes v \mapsto s c \otimes a v`, used for
$`\theta_d \circ \psi_d = id`. -/
private def contractRight (s : S) : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  (LinearMap.mulLeft R s).rTensor M ∘ₗ
    (((LinearMap.id : M →ₗ[R] M).liftBaseChange S).restrictScalars R).lTensor S ∘ₗ
    (TensorProduct.assoc R S S M).toLinearMap ∘ₗ
    (TensorProduct.comm R S S).toLinearMap.rTensor M ∘ₗ
    (TensorProduct.assoc R S S M).symm.toLinearMap

private theorem contractRight_tmul (s a c : S) (v : M) :
    contractRight s (a ⊗ₜ (c ⊗ₜ v) : S ⊗[R] (S ⊗[R] M)) = (s * c) ⊗ₜ (a • v) := by
  simp [contractRight]

private theorem transitionInv_baseChange_toLinearMap (b : S) (x : S ⊗[R] M) :
    transitionInv d ((Algebra.lsmul R R M b).baseChange S x) =
      contractLeft b ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a n =>
    simp only [LinearMap.baseChange_tmul, Algebra.lsmul_apply, transitionInv_tmul,
      LinearMap.restrictScalars_apply, map_smul]
    induction d n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [smul_add, map_add, tmul_add, hy, hz]
    | tmul c v => simp [contractLeft_tmul, smul_tmul']

private theorem contractLeft_baseChange_mk (b : S) (x : S ⊗[R] M) :
    contractLeft b ((TensorProduct.mk R S M 1).baseChange S x) =
      (LinearMap.id : M →ₗ[R] M).liftBaseChange S x ⊗ₜ b := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul a n => simp [contractLeft_tmul]

private theorem transition_smul_comm (s : S) (x : S ⊗[R] M) :
    transition d (s • TensorProduct.comm R S M x) =
      contractRight s ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul a n =>
    simp only [TensorProduct.comm_tmul, smul_tmul', transition_tmul, map_smul,
      LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply]
    induction d n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [smul_add, map_add, tmul_add, hy, hz]
    | tmul c v => simp [contractRight_tmul, smul_tmul']

private theorem contractRight_baseChange_mk (s : S) (x : S ⊗[R] M) :
    contractRight s ((TensorProduct.mk R S M 1).baseChange S x) =
      s ⊗ₜ (LinearMap.id : M →ₗ[R] M).liftBaseChange S x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
  | tmul a n => simp [contractRight_tmul]

variable {d}
variable (hcounit : ∀ m, (LinearMap.id : M →ₗ[R] M).liftBaseChange S (d m) = m)
  (hcoassoc : ∀ m, (d.restrictScalars R).baseChange S (d m) =
    (TensorProduct.mk R S M 1).baseChange S (d m))
include hcounit hcoassoc

/-- For a coaction {lean}`d`, $`\psi_d` is a left inverse of the transition map $`\theta_d`. -/
theorem transitionInv_transition (x : M ⊗[R] S) :
    transitionInv d (transition d x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m b =>
    rw [transition_tmul, transitionInv_baseChange_toLinearMap, hcoassoc,
      contractLeft_baseChange_mk, hcounit]

/-- For a coaction {lean}`d`, $`\psi_d` is a right inverse of the transition map $`\theta_d`. -/
theorem transition_transitionInv (x : S ⊗[R] M) :
    transition d (transitionInv d x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [transitionInv_tmul, transition_smul_comm, hcoassoc, contractRight_baseChange_mk, hcounit]

/-- The transition map of a coaction, as an isomorphism $`M \otimes_R S \simeq S \otimes_R M`. -/
def transitionEquiv : M ⊗[R] S ≃ₗ[S] S ⊗[R] M :=
  LinearEquiv.ofLinearMap (transition d) (transitionInv d)
    (LinearMap.ext (transition_transitionInv hcounit hcoassoc))
    (LinearMap.ext (transitionInv_transition hcounit hcoassoc))

@[simp]
theorem transitionEquiv_apply (x : M ⊗[R] S) :
    transitionEquiv hcounit hcoassoc x = transition d x := by
  simp [transitionEquiv]

@[simp]
theorem transitionEquiv_toLinearMap :
    (transitionEquiv hcounit hcoassoc).toLinearMap = transition d :=
  LinearMap.ext fun x ↦ transitionEquiv_apply hcounit hcoassoc x

@[simp]
theorem transitionEquiv_symm_apply (x : S ⊗[R] M) :
    (transitionEquiv hcounit hcoassoc).symm x = transitionInv d x := by
  simp [transitionEquiv]

end Coaction

section Cocycle

variable (d : M →ₗ[S] S ⊗[R] M)

/-- The transition map of a coaction is compatible with the second factors:
$`\theta_d(m \otimes c b) = (1 \otimes c) \cdot \theta_d(m \otimes b)`. -/
theorem transition_tmul_mul (m : M) (b c : S) :
    transition d (m ⊗ₜ (c * b)) =
      (Algebra.lsmul R R M c).baseChange S (transition d (m ⊗ₜ b)) := by
  rw [transition_tmul, transition_tmul, map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

/-- The map $`a \otimes t \otimes v \mapsto a \otimes b t \otimes c v`, used for the cocycle
condition of $`\theta_d`. -/
private def scaleTail (b c : S) : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  (TensorProduct.map (LinearMap.mulLeft R b) (Algebra.lsmul R R M c)).lTensor S

private theorem baseChange12_assoc_baseChange_toLinearMap (b c : S) (x : S ⊗[R] M) :
    baseChange12 ((transition d).restrictScalars R) (TensorProduct.assoc R S M S
      ((Algebra.lsmul R R M b).baseChange S x ⊗ₜ c)) =
      scaleTail b c ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n =>
    simp only [LinearMap.baseChange_tmul, Algebra.lsmul_apply,
      TensorProduct.assoc_tmul, baseChange12_tmul, LinearMap.restrictScalars_apply,
      transition_tmul, map_smul, scaleTail, LinearMap.lTensor_tmul]
    congr 1
    induction d n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    | tmul t v => simp [smul_tmul']

private theorem lTensor_comm_assoc_baseChange_toLinearMap (b c : S) (x : S ⊗[R] M) :
    (TensorProduct.comm R M S).toLinearMap.lTensor S (TensorProduct.assoc R S M S
      ((Algebra.lsmul R R M c).baseChange S x ⊗ₜ b)) =
      scaleTail b c ((TensorProduct.mk R S M 1).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n => simp [scaleTail]

variable {d}
variable (hcoassoc : ∀ m, (d.restrictScalars R).baseChange S (d m) =
    (TensorProduct.mk R S M 1).baseChange S (d m))
include hcoassoc

/-- The transition map of a coaction satisfies the cocycle condition
$`\theta_{12} \circ \theta_{01} = \theta_{02}`. -/
theorem baseChange12_comp_baseChange01_transition :
    baseChange12 ((transition d).restrictScalars R) ∘ₗ
        baseChange01 ((transition d).restrictScalars R) =
      baseChange02 ((transition d).restrictScalars R) := by
  refine TensorProduct.ext_threefold fun m b c ↦ ?_
  rw [LinearMap.comp_apply, baseChange01_tmul, baseChange02_tmul, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, transition_tmul, transition_tmul,
    baseChange12_assoc_baseChange_toLinearMap, lTensor_comm_assoc_baseChange_toLinearMap,
    hcoassoc]

end Cocycle

/-! ### From a tensor overlap to a coaction -/

section Overlap

variable (θ : M ⊗[R] S →ₗ[S] S ⊗[R] M)

/-- The coaction $`m \mapsto \theta (m \otimes 1)` of a map
$`\theta : M \otimes_R S \to S \otimes_R M`. -/
def coaction : M →ₗ[S] S ⊗[R] M where
  toFun m := θ (m ⊗ₜ 1)
  map_add' m n := by rw [add_tmul, map_add]
  map_smul' s m := by rw [RingHom.id_apply, ← smul_tmul', map_smul]

@[simp]
theorem coaction_apply (m : M) : coaction θ m = θ (m ⊗ₜ 1) := by
  simp [coaction]

/-- The coaction of the transition map of {lean}`d` is {lean}`d`. -/
@[simp]
theorem coaction_transition (d : M →ₗ[S] S ⊗[R] M) : coaction (transition d) = d :=
  LinearMap.ext fun m ↦ by
    rw [coaction_apply, transition_tmul, map_one, Module.End.one_eq_id, LinearMap.baseChange_id,
      LinearMap.id_apply]

section SecondFactor

variable {θ}
variable (hθ : ∀ (m : M) (b c : S), θ (m ⊗ₜ (c * b)) =
  (Algebra.lsmul R R M c).baseChange S (θ (m ⊗ₜ b)))
include hθ

/-- A map $`\theta : M \otimes_R S \to S \otimes_R M` compatible with the second factors is the
transition map of its coaction. -/
theorem transition_coaction : transition (coaction θ) = θ :=
  TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext₂ fun m b ↦ by
    simp only [AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_apply, curry_apply,
      transition_tmul, coaction_apply, ← hθ, mul_one]

/-- A map compatible with the second factors intertwines the second-factor actions. -/
theorem map_lTensor_mulLeft (c : S) (x : M ⊗[R] S) :
    θ ((LinearMap.mulLeft R c).lTensor M x) =
      (Algebra.lsmul R R M c).baseChange S (θ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m b => rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hθ]

end SecondFactor

section Cocycle

private theorem baseChange_coaction_eq (x : S ⊗[R] M) :
    ((coaction θ).restrictScalars R).baseChange S x =
      baseChange12 (θ.restrictScalars R) (TensorProduct.assoc R S M S (x ⊗ₜ 1)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n => simp

omit [Module S M] [IsScalarTower R S M] in
private theorem baseChange_mk_eq (x : S ⊗[R] M) :
    (TensorProduct.mk R S M 1).baseChange S x =
      (TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (x ⊗ₜ 1)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n => simp

variable {θ}
variable (hcocycle : baseChange12 (θ.restrictScalars R) ∘ₗ baseChange01 (θ.restrictScalars R) =
  baseChange02 (θ.restrictScalars R))
include hcocycle

/-- The cocycle condition evaluated at $`m \otimes 1 \otimes 1`: if
$`\theta (m \otimes 1) = \Sigma a_i \otimes n_i`, then
$`\Sigma a_i \otimes \theta (n_i \otimes 1) = \Sigma a_i \otimes 1 \otimes n_i`. -/
private theorem baseChange12_assoc_coaction (m : M) :
    baseChange12 (θ.restrictScalars R) (TensorProduct.assoc R S M S (coaction θ m ⊗ₜ 1)) =
      (TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (coaction θ m ⊗ₜ 1)) := by
  have := congr($hcocycle ((m ⊗ₜ (1 : S)) ⊗ₜ (1 : S)))
  rwa [LinearMap.comp_apply, baseChange01_tmul, baseChange02_tmul] at this

/-- The coaction of a tensor overlap is coassociative: this is the cocycle condition at
$`m \otimes 1 \otimes 1`. -/
theorem baseChange_coaction_coaction (m : M) :
    ((coaction θ).restrictScalars R).baseChange S (coaction θ m) =
      (TensorProduct.mk R S M 1).baseChange S (coaction θ m) := by
  rw [baseChange_coaction_eq, baseChange_mk_eq, baseChange12_assoc_coaction hcocycle]

end Cocycle

end Overlap

section Diagonal

variable {θ : M ⊗[R] S ≃ₗ[S] S ⊗[R] M}
  (hθ : ∀ (m : M) (b c : S), θ (m ⊗ₜ (c * b)) =
    (Algebra.lsmul R R M c).baseChange S (θ (m ⊗ₜ b)))
  (hcocycle : baseChange12 (θ.toLinearMap.restrictScalars R) ∘ₗ
      baseChange01 (θ.toLinearMap.restrictScalars R) =
    baseChange02 (θ.toLinearMap.restrictScalars R))

/-- The multiplication $`M \otimes_R S \to M`, $`m \otimes b \mapsto b m`. -/
private def mulRight : M ⊗[R] S →ₗ[R] M :=
  (((LinearMap.id : M →ₗ[R] M).liftBaseChange S).restrictScalars R) ∘ₗ
    (TensorProduct.comm R M S).toLinearMap

private theorem mulRight_tmul (m : M) (b : S) : mulRight (m ⊗ₜ b : M ⊗[R] S) = b • m := by
  simp [mulRight]

private theorem mulRight_smul (a : S) (x : M ⊗[R] S) : mulRight (a • x) = a • mulRight x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul m b => rw [smul_tmul', mulRight_tmul, mulRight_tmul, smul_comm]

private theorem mulRight_lTensor_mulLeft (a : S) (x : M ⊗[R] S) :
    mulRight ((LinearMap.mulLeft R a).lTensor M x) = a • mulRight x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul m b => rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mulRight_tmul,
      mulRight_tmul, mul_smul]

include hθ in
/-- $`m \mapsto \Sigma b_i m_i`, where $`\theta^{-1} (1 \otimes m) = \Sigma m_i \otimes b_i`, is a
left inverse of $`m \mapsto \Sigma a_i n_i`, where $`\theta (m \otimes 1) = \Sigma a_i \otimes n_i`.
-/
private theorem mulRight_symm_tmul_liftBaseChange (x : S ⊗[R] M) :
    mulRight (θ.symm (1 ⊗ₜ (LinearMap.id : M →ₗ[R] M).liftBaseChange S x)) =
      mulRight (θ.symm x) := by
  have hsymm (c : S) (y : S ⊗[R] M) : θ.symm ((Algebra.lsmul R R M c).baseChange S y) =
      (LinearMap.mulLeft R c).lTensor M (θ.symm y) := by
    rw [θ.symm_apply_eq]
    have := map_lTensor_mulLeft (θ := θ.toLinearMap) hθ c (θ.symm y)
    rwa [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, eq_comm] at this
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul a n =>
    rw [LinearMap.liftBaseChange_tmul, LinearMap.id_apply,
      show (1 : S) ⊗ₜ[R] (a • n) = (Algebra.lsmul R R M a).baseChange S (1 ⊗ₜ n) by simp,
      hsymm, mulRight_lTensor_mulLeft,
      show a ⊗ₜ[R] n = a • ((1 : S) ⊗ₜ[R] n) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, mulRight_smul]

include hθ hcocycle in
/-- *Diagonal normalisation.* The coaction of a tensor overlap satisfies the counit law: if
$`\theta (m \otimes 1) = \Sigma a_i \otimes n_i`, then $`\Sigma a_i n_i = m`. No flatness of
{lean}`S` over {lean}`R` is needed. -/
theorem liftBaseChange_coaction (m : M) :
    (LinearMap.id : M →ₗ[R] M).liftBaseChange S (coaction θ.toLinearMap m) = m := by
  set θ' : M ⊗[R] S →ₗ[S] S ⊗[R] M := θ.toLinearMap
  set μ := (LinearMap.id : M →ₗ[R] M).liftBaseChange S
  -- `p = μ ∘ coaction θ` is idempotent: multiply out the cocycle condition at `m ⊗ 1 ⊗ 1`.
  have hidem (m : M) : μ (coaction θ' (μ (coaction θ' m))) = μ (coaction θ' m) := by
    set ν := μ.restrictScalars R ∘ₗ (μ.restrictScalars R).lTensor S
    have h₁ (x : S ⊗[R] M) : ν (baseChange12 (θ'.restrictScalars R)
        (TensorProduct.assoc R S M S (x ⊗ₜ 1))) = μ (coaction θ' (μ x)) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul a n => simp [ν, μ, θ']
    have h₂ (x : S ⊗[R] M) : ν ((TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (x ⊗ₜ 1))) = μ x := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul a n => simp [ν, μ]
    rw [← h₁, baseChange12_assoc_coaction hcocycle, h₂]
  -- `p` has the left inverse `m ↦ mulRight (θ⁻¹ (1 ⊗ m))`.
  have hinv (m : M) : mulRight (θ.symm (1 ⊗ₜ μ (coaction θ' m))) = m := by
    rw [mulRight_symm_tmul_liftBaseChange hθ, coaction_apply]
    simp [θ', mulRight_tmul]
  rw [← hinv (μ (coaction θ' m)), hidem, hinv]

end Diagonal

section Morphism

variable {θ : M ⊗[R] S →ₗ[S] S ⊗[R] M} {θ' : M' ⊗[R] S →ₗ[S] S ⊗[R] M'}
  (hθ : ∀ (m : M) (b c : S), θ (m ⊗ₜ (c * b)) =
    (Algebra.lsmul R R M c).baseChange S (θ (m ⊗ₜ b)))
  (hθ' : ∀ (m : M') (b c : S), θ' (m ⊗ₜ (c * b)) =
    (Algebra.lsmul R R M' c).baseChange S (θ' (m ⊗ₜ b)))
include hθ hθ'

/-- An {lean}`S`-linear map {lean}`h` intertwines two maps {lean}`θ`, {lean}`θ'` compatible with the
second factors, $`(1 \otimes h) \circ \theta = \theta' \circ (h \otimes 1)`, exactly when it
intertwines their coactions. -/
theorem lTensor_comp_eq_comp_rTensor_iff (h : M →ₗ[S] M') :
    (h.restrictScalars R).lTensor S ∘ₗ θ.restrictScalars R =
        θ'.restrictScalars R ∘ₗ (h.restrictScalars R).rTensor S ↔
      (h.restrictScalars R).baseChange S ∘ₗ coaction θ = coaction θ' ∘ₗ h := by
  constructor
  · intro H
    ext m
    simpa [LinearMap.baseChange_eq_lTensor] using congr($H (m ⊗ₜ (1 : S)))
  · intro H
    -- `h` commutes with the second-factor actions, hence so does its base change.
    have hc (c : S) : (h.restrictScalars R).baseChange S ∘ₗ (Algebra.lsmul R R M c).baseChange S =
        (Algebra.lsmul R R M' c).baseChange S ∘ₗ (h.restrictScalars R).baseChange S := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      exact congrArg _ (LinearMap.ext (h.map_smul c))
    refine TensorProduct.ext' fun m b ↦ ?_
    have hm := congr($H m)
    simp only [LinearMap.comp_apply, coaction_apply] at hm
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul,
      ← LinearMap.baseChange_eq_lTensor]
    rw [← mul_one b, hθ, hθ', ← hm, ← LinearMap.comp_apply, hc, LinearMap.comp_apply]

end Morphism

end TauCeti.TensorOverlap
