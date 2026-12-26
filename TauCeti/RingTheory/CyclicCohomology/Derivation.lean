/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.CyclicCohomology.Cohomology
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic cocycles from a trace and derivations

Let $`\tau : A \to M` be a trace on a possibly nonunital algebra $`A`, so
$`\tau(x \cdot y) = \tau(y \cdot x)`, and let $`\delta, \delta_1, \delta_2` be derivations of $`A`.
This file constructs the cochains

$`\psi_{\delta}(a_0, a_1) = \tau(a_0 \delta(a_1))` and
$`\varphi_{\delta_1,\delta_2}(a_0, a_1, a_2) = \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`

and proves that they are cyclic cocycles of degrees one and two when $`\tau` is invariant under the
derivations, $`\tau \circ \delta = 0`, and, in degree two, the two derivations commute.

On the smooth noncommutative two-torus, with its canonical trace and its two basic derivations,
$`\psi_{\delta_1}` and $`\psi_{\delta_2}` are the odd cocycles and
$`(2\pi i)^{-1} \varphi_{\delta_1,\delta_2}` is the even cocycle in Connes' computation of its
periodic cyclic cohomology. On the smooth functions on the circle, with $`\tau` the integral in the
angle $`\theta` and $`\delta = d/d\theta`, $`\psi_{\delta}` is $`2\pi i` times the circle cocycle
$`(2\pi i)^{-1} \int a_0 \, da_1`.

The Hochschild cocycle identities use only the Leibniz rule and the trace property. Cyclicity is an
integration by parts and also uses $`\tau \circ \delta = 0` and, in degree two,
$`\delta_1 \delta_2 = \delta_2 \delta_1`.

Only the outer part of the derivation matters in degree one: for an inner derivation $`[z, -]`, the
cocycle $`\psi` is the Hochschild coboundary of the $`0`-cochain $`a \mapsto -\tau(a z)`, so its
cyclic class vanishes.

## Main definitions

* {forward}`TauCeti.traceDerivationCochain`: the $`1`-cochain
  $`(a_0, a_1) \mapsto \tau(a_0 \delta(a_1))`.
* {forward}`TauCeti.traceDerivationCocycle`: the same, as a cyclic $`1`-cocycle.
* {forward}`TauCeti.traceDerivationPairCochain`: the $`2`-cochain
  $`(a_0, a_1, a_2) \mapsto \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`.
* {forward}`TauCeti.traceDerivationPairCocycle`: the same, as a cyclic $`2`-cocycle.

## Main results

* {forward}`TauCeti.hochschildCoboundary_traceDerivationCochain` and
  {forward}`TauCeti.hochschildCoboundary_traceDerivationPairCochain`: the cochains are Hochschild
  cocycles for every trace.
* {forward}`TauCeti.traceDerivationCochain_mem_cyclicCochains` and
  {forward}`TauCeti.traceDerivationPairCochain_mem_cyclicCochains`: they are cyclic.
* {forward}`TauCeti.traceDerivationCochain_innerDerivation` and
  {forward}`TauCeti.cyclicCohomology.mk_traceDerivationCocycle_innerDerivation`: the cocycle of an
  inner derivation is a coboundary.
* {forward}`TauCeti.traceDerivationCochain_compLinearMap` and
  {forward}`TauCeti.traceDerivationPairCochain_compLinearMap`: naturality under homomorphisms
  intertwining the derivations.

## References

* A. Connes, *C\*-algèbres et géométrie différentielle*, C. R. Acad. Sci. Paris Sér. A-B 290
  (1980), A599–A604.
* A. Connes, _Noncommutative Geometry_, Academic Press, 1994, Chapter III.
-/

public section

namespace TauCeti

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

section NonUnital

variable {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

/-! ### The degree-one cocycle $`\tau(a_0 \delta(a_1))` -/

section One

variable (τ : A →ₗ[k] M) (δ : derivationLieAlgebra k A)

/-- The $`1`-cochain $`(a_0, a_1) \mapsto \tau(a_0 \delta(a_1))` of a linear map {lean}`τ` and a
derivation {lean}`δ`. -/
def traceDerivationCochain : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) M :=
  MultilinearMap.mk' (fun a ↦ τ (a 0 * (δ : Module.End k A) (a 1)))
    (fun a i x y ↦ by fin_cases i <;> simp [mul_add, add_mul])
    (fun a i c x ↦ by fin_cases i <;> simp [smul_mul_assoc, mul_smul_comm])

variable {τ δ}

/-- The defining formula $`\tau(a_0 \delta(a_1))`. -/
@[simp]
theorem traceDerivationCochain_apply (a : Fin 2 → A) :
    traceDerivationCochain τ δ a = τ (a 0 * (δ : Module.End k A) (a 1)) :=
  (rfl)

/-- For a trace {lean}`τ`, the cochain $`(a_0, a_1) \mapsto \tau(a_0 \delta(a_1))` is a Hochschild
cocycle. -/
theorem hochschildCoboundary_traceDerivationCochain (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    hochschildCoboundary k A M 1 (traceDerivationCochain τ δ) = 0 := by
  ext a
  rw [hochschildCoboundary_one_apply]
  simp only [traceDerivationCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    derivationLieAlgebra.leibniz, mul_add, map_add, zero_apply, ← mul_assoc]
  rw [mul_assoc (a 2), hτ (a 2)]
  abel

/-- For a trace {lean}`τ` with $`\tau \circ \delta = 0`, the cochain
$`(a_0, a_1) \mapsto \tau(a_0 \delta(a_1))` is cyclic:
$`\tau(a_1 \delta(a_0)) = -\tau(a_0 \delta(a_1))`. -/
theorem traceDerivationCochain_mem_cyclicCochains (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ : ∀ x, τ ((δ : Module.End k A) x) = 0) :
    traceDerivationCochain τ δ ∈ cyclicCochains k A M 1 := by
  rw [mem_cyclicCochains_one_iff]
  intro x y
  have h := hδ (y * x)
  rw [derivationLieAlgebra.leibniz, map_add, hτ ((δ : Module.End k A) y)] at h
  simp only [traceDerivationCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eq_neg_of_add_eq_zero_right h]

/-- The cyclic $`1`-cocycle $`(a_0, a_1) \mapsto \tau(a_0 \delta(a_1))` of a trace {lean}`τ` and a
derivation {lean}`δ` with $`\tau \circ \delta = 0`. -/
def traceDerivationCocycle (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ : ∀ x, τ ((δ : Module.End k A) x) = 0) : cyclicCocycles k A M 1 :=
  ⟨⟨traceDerivationCochain τ δ, traceDerivationCochain_mem_cyclicCochains hτ hδ⟩,
    (mem_cyclicCocycles_iff k A M).2 (hochschildCoboundary_traceDerivationCochain hτ)⟩

/-- The underlying cochain of {name}`TauCeti.traceDerivationCocycle` is
{name}`TauCeti.traceDerivationCochain`. -/
@[simp]
theorem coe_traceDerivationCocycle (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ : ∀ x, τ ((δ : Module.End k A) x) = 0) :
    ((traceDerivationCocycle hτ hδ : cyclicCochains k A M 1) :
      MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) M) = traceDerivationCochain τ δ :=
  (rfl)

end One

/-! ### The degree-two cocycle
$`\tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))` -/

section Two

variable (τ : A →ₗ[k] M) (δ₁ δ₂ : derivationLieAlgebra k A)

/-- The $`2`-cochain
$`(a_0, a_1, a_2) \mapsto \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))` of
a linear map {lean}`τ` and two derivations {lean}`δ₁`, {lean}`δ₂`. -/
def traceDerivationPairCochain : MultilinearMap (RingHom.id k) (fun _ : Fin 3 ↦ A) M :=
  MultilinearMap.mk'
    (fun a ↦ τ (a 0 * ((δ₁ : Module.End k A) (a 1) * (δ₂ : Module.End k A) (a 2) -
      (δ₂ : Module.End k A) (a 1) * (δ₁ : Module.End k A) (a 2))))
    (fun a i x y ↦ by fin_cases i <;> simp [mul_add, add_mul, mul_sub] <;> abel)
    (fun a i c x ↦ by fin_cases i <;> simp [smul_mul_assoc, mul_smul_comm, mul_sub, smul_sub])

variable {τ δ₁ δ₂}

/-- The defining formula $`\tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`.
-/
@[simp]
theorem traceDerivationPairCochain_apply (a : Fin 3 → A) :
    traceDerivationPairCochain τ δ₁ δ₂ a =
      τ (a 0 * ((δ₁ : Module.End k A) (a 1) * (δ₂ : Module.End k A) (a 2) -
        (δ₂ : Module.End k A) (a 1) * (δ₁ : Module.End k A) (a 2))) :=
  (rfl)

variable (τ δ₁ δ₂) in
/-- Exchanging the two derivations changes the sign of the cochain. -/
theorem traceDerivationPairCochain_swap :
    traceDerivationPairCochain τ δ₂ δ₁ = -traceDerivationPairCochain τ δ₁ δ₂ := by
  ext a
  simp only [traceDerivationPairCochain_apply, neg_apply, ← map_neg, ← mul_neg,
    neg_sub]

/-- For a trace {lean}`τ`, the cochain
$`(a_0, a_1, a_2) \mapsto \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))` is
a Hochschild cocycle. -/
theorem hochschildCoboundary_traceDerivationPairCochain (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    hochschildCoboundary k A M 2 (traceDerivationPairCochain τ δ₁ δ₂) = 0 := by
  ext a
  rw [hochschildCoboundary_two_apply]
  simp only [traceDerivationPairCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_apply]
  rw [mul_assoc (a 3), hτ (a 3)]
  simp only [derivationLieAlgebra.leibniz, mul_add, add_mul, mul_sub, sub_mul, map_add, map_sub,
    ← mul_assoc]
  abel

/-- For a trace {lean}`τ` invariant under two commuting derivations {lean}`δ₁` and {lean}`δ₂`, the
cochain
$`(a_0, a_1, a_2) \mapsto \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))` is
cyclic. -/
theorem traceDerivationPairCochain_mem_cyclicCochains (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ₁ : ∀ x, τ ((δ₁ : Module.End k A) x) = 0) (hδ₂ : ∀ x, τ ((δ₂ : Module.End k A) x) = 0)
    (hcomm : Commute (δ₁ : Module.End k A) δ₂) :
    traceDerivationPairCochain τ δ₁ δ₂ ∈ cyclicCochains k A M 2 := by
  rw [mem_cyclicCochains_two_iff]
  intro x y z
  -- Integrate by parts: `τ(δ₁(z x δ₂(y))) = 0` and `τ(δ₂(z x δ₁(y))) = 0`.
  have h₁ := hδ₁ (z * x * (δ₂ : Module.End k A) y)
  have h₂ := hδ₂ (z * x * (δ₁ : Module.End k A) y)
  have hc : (δ₁ : Module.End k A) ((δ₂ : Module.End k A) y) =
      (δ₂ : Module.End k A) ((δ₁ : Module.End k A) y) := LinearMap.congr_fun hcomm.eq y
  simp only [derivationLieAlgebra.leibniz, mul_add, map_add, hc, mul_assoc] at h₁ h₂
  -- Rotate the trace to move `δ_j(z)` from the end of the right-hand side to the front.
  have r₁ : τ (x * ((δ₁ : Module.End k A) y * (δ₂ : Module.End k A) z)) =
      τ ((δ₂ : Module.End k A) z * (x * (δ₁ : Module.End k A) y)) := by
    rw [← mul_assoc, hτ]
  have r₂ : τ (x * ((δ₂ : Module.End k A) y * (δ₁ : Module.End k A) z)) =
      τ ((δ₁ : Module.End k A) z * (x * (δ₂ : Module.End k A) y)) := by
    rw [← mul_assoc, hτ]
  simp only [traceDerivationPairCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_sub, map_sub, r₁, r₂]
  linear_combination (norm := abel) h₁ - h₂

/-- The cyclic $`2`-cocycle
$`(a_0, a_1, a_2) \mapsto \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))` of
a trace {lean}`τ` invariant under two commuting derivations {lean}`δ₁` and {lean}`δ₂`. -/
def traceDerivationPairCocycle (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ₁ : ∀ x, τ ((δ₁ : Module.End k A) x) = 0) (hδ₂ : ∀ x, τ ((δ₂ : Module.End k A) x) = 0)
    (hcomm : Commute (δ₁ : Module.End k A) δ₂) : cyclicCocycles k A M 2 :=
  ⟨⟨traceDerivationPairCochain τ δ₁ δ₂,
      traceDerivationPairCochain_mem_cyclicCochains hτ hδ₁ hδ₂ hcomm⟩,
    (mem_cyclicCocycles_iff k A M).2 (hochschildCoboundary_traceDerivationPairCochain hτ)⟩

/-- The underlying cochain of {name}`TauCeti.traceDerivationPairCocycle` is
{name}`TauCeti.traceDerivationPairCochain`. -/
@[simp]
theorem coe_traceDerivationPairCocycle (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ₁ : ∀ x, τ ((δ₁ : Module.End k A) x) = 0) (hδ₂ : ∀ x, τ ((δ₂ : Module.End k A) x) = 0)
    (hcomm : Commute (δ₁ : Module.End k A) δ₂) :
    ((traceDerivationPairCocycle hτ hδ₁ hδ₂ hcomm : cyclicCochains k A M 2) :
      MultilinearMap (RingHom.id k) (fun _ : Fin 3 ↦ A) M) = traceDerivationPairCochain τ δ₁ δ₂ :=
  (rfl)

end Two

/-! ### Naturality -/

section Naturality

variable {B : Type*} [NonUnitalRing B] [Module k B] [IsScalarTower k B B] [SMulCommClass k B B]
  (τ : A →ₗ[k] M) (f : B →ₙₐ[k] A)

/-- Pulling the cochain $`\tau(a_0 \delta(a_1))` back along a homomorphism {lean}`f` intertwining
derivations {lean}`δ'` of the source and {lean}`δ` of the target gives the cochain of
$`\tau \circ f` and {lean}`δ'`. -/
theorem traceDerivationCochain_compLinearMap {δ : derivationLieAlgebra k A}
    {δ' : derivationLieAlgebra k B}
    (hf : ∀ b, f ((δ' : Module.End k B) b) = (δ : Module.End k A) (f b)) :
    (traceDerivationCochain τ δ).compLinearMap (fun _ ↦ (f : B →ₗ[k] A)) =
      traceDerivationCochain (τ ∘ₗ (f : B →ₗ[k] A)) δ' := by
  ext a
  simp [hf]

/-- Pulling the cochain $`\tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`
back along a homomorphism {lean}`f` intertwining derivations {lean}`δ₁'`, {lean}`δ₂'` of the source
with {lean}`δ₁`, {lean}`δ₂` gives the cochain of $`\tau \circ f` and {lean}`δ₁'`, {lean}`δ₂'`. -/
theorem traceDerivationPairCochain_compLinearMap {δ₁ δ₂ : derivationLieAlgebra k A}
    {δ₁' δ₂' : derivationLieAlgebra k B}
    (hf₁ : ∀ b, f ((δ₁' : Module.End k B) b) = (δ₁ : Module.End k A) (f b))
    (hf₂ : ∀ b, f ((δ₂' : Module.End k B) b) = (δ₂ : Module.End k A) (f b)) :
    (traceDerivationPairCochain τ δ₁ δ₂).compLinearMap (fun _ ↦ (f : B →ₗ[k] A)) =
      traceDerivationPairCochain (τ ∘ₗ (f : B →ₗ[k] A)) δ₁' δ₂' := by
  ext a
  simp [hf₁, hf₂]

end Naturality

end NonUnital

/-! ### Inner derivations -/

section Inner

variable {A : Type*} [Ring A] [Algebra k A] {τ : A →ₗ[k] M}

/-- For a trace {lean}`τ`, the cochain $`(a_0, a_1) \mapsto \tau(a_0 [z, a_1])` of the inner
derivation $`[z, -]` is the Hochschild coboundary of the $`0`-cochain $`a \mapsto -\tau(a z)`. -/
theorem traceDerivationCochain_innerDerivation (hτ : ∀ x y, τ (x * y) = τ (y * x)) (z : A) :
    traceDerivationCochain τ (innerDerivation k z) =
      hochschildCoboundary k A M 0
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M (0 : Fin 1) (-(τ ∘ₗ LinearMap.mulRight k
            z))) := by
  ext a
  rw [hochschildCoboundary_zero_apply]
  simp only [traceDerivationCochain_apply, coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    MultilinearMap.ofSubsingleton_apply_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, mul_sub, map_sub, ← mul_assoc]
  rw [mul_assoc (a 1), hτ (a 1)]
  abel

/-- A trace vanishes on the values {lean}`⁅z, x⁆` of an inner derivation. -/
theorem map_innerDerivation_apply_eq_zero (hτ : ∀ x y, τ (x * y) = τ (y * x)) (z x : A) :
    τ ((innerDerivation k z : Module.End k A) x) = 0 := by
  rw [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_sub, hτ, sub_self]

/-- For a trace {lean}`τ`, the cyclic $`1`-cocycle $`(a_0, a_1) \mapsto \tau(a_0 [z, a_1])` of an
inner derivation has zero cyclic cohomology class. -/
theorem cyclicCohomology.mk_traceDerivationCocycle_innerDerivation
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (z : A) :
    cyclicCohomology.mk k A M 1
      (traceDerivationCocycle hτ (map_innerDerivation_apply_eq_zero hτ z)) = 0 := by
  rw [cyclicCohomology.mk_eq_zero_iff, mem_cyclicCoboundaries_succ_iff]
  refine ⟨⟨MultilinearMap.ofSubsingleton (RingHom.id k) A M (0 : Fin 1) (-(τ ∘ₗ LinearMap.mulRight
      k z)),
    by simp⟩, Subtype.ext ?_⟩
  rw [coe_cyclicHochschildCoboundary_apply, coe_traceDerivationCocycle,
    traceDerivationCochain_innerDerivation hτ]

end Inner

end TauCeti
