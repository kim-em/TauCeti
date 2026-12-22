/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.BarDifferential
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hochschild.Basic
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Minimal
public import TauCeti.LinearAlgebra.TensorCoalgebra.Exp
public import TauCeti.LinearAlgebra.TensorCoalgebra.Filtration.CoalgHom
public import TauCeti.LinearAlgebra.TensorCoalgebra.Filtration.GradedCoderivation
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauge transformations of $`A_\infty` structures

An $`A_\infty` structure on a graded module $`A` is a degree-one square-zero coderivation $`b` of
the reduced bar construction $`T^c(sA)`. Conjugating it by a degree-zero coalgebra automorphism $`F`
of $`T^c(sA)` gives another one, $`F^{-1} \circ b \circ F`, and $`F` becomes an $`A_\infty`
isomorphism from the new structure to the old. More generally, an isomorphism of reduced bar
constructions $`e : T^c(sA) \simeq T^c(sB)` pulls an $`A_\infty` structure on $`B` back to one on
$`A` ({forward}`TauCeti.AInfinityAlgebra.comapBarEquiv`).

A *gauge transformation* uses the coalgebra automorphism whose Taylor components are those of the
identity perturbed by a degree-zero suspended Hochschild cochain $`\varphi` without unary component
({forward}`TauCeti.AInfinityAlgebra.gauge`). If $`\varphi` vanishes on the words of length at most
$`e`, the new Taylor map $`m'` differs from the old one $`m` on the words of length at most
$`2 e + 1` only through the Hochschild differential $`\delta\varphi = [m, \varphi]`:

```
m' = m + δφ - φ{δφ}   on words of length at most 2 e + 1,
m' = m + δφ           on words of length at most 2 e.
```

For a minimal $`A_\infty` algebra the correction $`\varphi\{\delta\varphi\}` vanishes, $`m'` agrees
with $`m` on the words of length at most $`e + 1`, and $`m' = m + \delta\varphi` on the words of
length at most $`2 e + 1`. This is the inductive step of Kadeishvili's obstruction theory: if the
operations $`m_3, \ldots, m_{n-1}` of a minimal $`A_\infty` algebra vanish and $`m_n` is a
Hochschild coboundary $`-\delta\varphi` for a cochain $`\varphi` of arity $`n - 1`, then the gauge
transformation by $`\varphi` keeps $`m_3, \ldots, m_{n-1}` zero and kills $`m_n`, and it is
$`A_\infty` isomorphic to the original algebra through a morphism whose linear part is the identity.

Over a $`\mathbb{Q}`-algebra a degree-zero Hochschild *cocycle* $`\varphi` without unary component
also integrates to an $`A_\infty` automorphism of the structure itself
({forward}`TauCeti.AInfinityAlgebra.expHom`). Since $`\delta\varphi = [m, \varphi]` is the letter
component of the commutator of the bar differential $`b` with the coderivation $`D` of $`\varphi`,
the cocycle condition says that $`b` and $`D` commute, so $`b` commutes with the exponential
$`\exp D = \sum D^r / r!`, which is a coalgebra automorphism fixing every letter
({name}`TauCeti.ReducedTensorWords.expCoderiv`). Its Taylor map is
{forward_lean (ns := TauCeti.ReducedTensorWords)}`letter + φ` on the words on which $`D \circ D`
vanishes.

## Main definitions

* {forward}`TauCeti.AInfinityAlgebra.comapBarEquiv`: the $`A_\infty` structure pulled back along a
  degree-zero isomorphism of reduced bar constructions, and
  {forward}`TauCeti.AInfinityAlgebra.comapBarEquivHom` the resulting $`A_\infty` isomorphism.
* {forward}`TauCeti.AInfinityAlgebra.gauge`: the gauge transformation of an $`A_\infty` structure by
  a degree-zero cochain without unary component, and {forward}`TauCeti.AInfinityAlgebra.gaugeHom`
  the $`A_\infty` isomorphism to the original structure, with linear part the identity.
* {forward}`TauCeti.AInfinityAlgebra.expHom`: over a $`\mathbb{Q}`-algebra, the $`A_\infty`
  automorphism whose bar map is the exponential of the coderivation of a degree-zero Hochschild
  cocycle without unary component.

## Main results

* {forward}`TauCeti.AInfinityAlgebra.isIso_comapBarEquivHom` and
  {forward}`TauCeti.AInfinityAlgebra.isIso_gaugeHom`: both morphisms are $`A_\infty` isomorphisms.
* {forward}`TauCeti.AInfinityHom.taylor_eq_taylor_comp_coalgHom_sub_brace`: the morphism equation of
  an $`A_\infty` morphism with Taylor map
  {forward_lean (ns := TauCeti.ReducedTensorWords)}`letter + ψ`, in the form
  $`m_{\mathcal{A}} = m_{\mathcal{H}} \circ F - \psi\{m_{\mathcal{A}}\}`, and
  {forward}`TauCeti.AInfinityHom.taylor_sub_taylor_apply_eq_hochschildDifferential`: to first order,
  $`m_{\mathcal{A}} - m_{\mathcal{H}} = \delta\psi` on short words.
* {forward}`TauCeti.AInfinityAlgebra.taylor_gauge`: the recursive formula
  $`m' = m \circ F - \varphi\{m'\}`.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_apply_eq_zero_of_mem_filtration`: the
  Hochschild differential of a cochain vanishing on the words of length at most $`e` vanishes on
  them; for a minimal algebra it vanishes on the words of length at most $`e + 1`
  ({forward (full := TauCeti.AInfinityAlgebra.IsMinimal.hochschildDifferential_apply_eq_zero_of_mem_filtration_add_one)}`IsMinimal.hochschildDifferential_apply_eq_zero_of_mem_filtration_add_one`).
* {forward}`TauCeti.AInfinityAlgebra.taylor_gauge_apply_of_mem_filtration_two_mul` and
  {forward}`TauCeti.AInfinityAlgebra.taylor_gauge_apply_of_mem_filtration_two_mul_add_one`: the new
  Taylor map on short words.
* {forward}`TauCeti.AInfinityAlgebra.IsMinimal.taylor_gauge_apply_of_mem_filtration`,
  {forward}`TauCeti.AInfinityAlgebra.IsMinimal.m_gauge_of_le` and
  {forward}`TauCeti.AInfinityAlgebra.IsMinimal.isMinimal_gauge`: for a minimal algebra, the gauge
  transformation adds $`\delta\varphi` on the words of length at most $`2 e + 1`, keeps the
  operations of arity at most $`e + 1`, and is minimal.
* {forward}`TauCeti.AInfinityAlgebra.commute_barDifferential_coderiv`: the coderivation of a
  degree-zero Hochschild cocycle commutes with the bar differential, and
  {forward}`TauCeti.AInfinityAlgebra.isIso_expHom`: its exponential is an $`A_\infty` automorphism.
* {forward}`TauCeti.AInfinityAlgebra.taylor_expHom_apply_of_mem_filtration`: if the cocycle
  $`\varphi` vanishes on the words of length at most $`e`, the Taylor map of its exponential is
  {forward_lean (ns := TauCeti.ReducedTensorWords)}`letter + φ` on the words of length at most
  $`2 e`, and {forward}`TauCeti.AInfinityAlgebra.taylor_expHom_comp_apply_of_mem_filtration`:
  following a morphism with linear part the identity by the exponential of $`\varphi` adds
  $`\varphi` to its Taylor map on the words of length at most $`e + 1`.

## References

* T. Kadeishvili, *The structure of the $`A(\infty)`-algebra, and the Hochschild and Harrison
  cohomologies*, Trudy Tbiliss. Mat. Inst. 91 (1988), 19--27, for the obstruction method.
* E. Getzler and J. D. S. Jones, _A-infinity algebras and the cyclic bar complex_, Sections 1--2,
  for braces and the Hochschild differential.
* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.3 and 3.4.
-/

public section

universe uR uA uB

namespace TauCeti

namespace AInfinityAlgebra

open ReducedTensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  {𝒜 ℋ : AInfinityAlgebra R A}

/-- If {lean}`ψ` vanishes on the words of length at most {lean}`e` and {lean}`𝒜` agrees with
{lean}`ℋ` on the words of length at most {lean}`k`, then $`\psi\{m_{\mathcal{A}}\}` agrees with
$`\psi\{m_{\mathcal{H}}\}` on the words of length at most $`e + k`. -/
theorem brace_taylor_apply_eq_of_mem_filtration {ψ : ReducedTensorWords R A →ₗ[R] A}
    {e k : ℕ} (hψ : ∀ z ∈ filtration R A e, ψ z = 0)
    (h : ∀ z ∈ filtration R A k, 𝒜.taylor z = ℋ.taylor z) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (e + k)) :
    brace (ℋ.grading.shift 1) ψ 𝒜.taylor 1 z = brace (ℋ.grading.shift 1) ψ ℋ.taylor 1 z := by
  have hsplit : 𝒜.taylor = ℋ.taylor + (𝒜.taylor - ℋ.taylor) := (add_sub_cancel _ _).symm
  rw [hsplit, brace_add_right, LinearMap.add_apply,
    brace_apply_eq_zero_of_mem_filtration _ 1 (k := e) (j := k) (g := 𝒜.taylor - ℋ.taylor) hψ
      (fun w hw ↦ by rw [LinearMap.sub_apply, h w hw, sub_self]) hz, add_zero]

end AInfinityAlgebra

namespace AInfinityHom

open ReducedTensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  {𝒜 ℋ : AInfinityAlgebra R A}

/-- *The morphism equation in gauge form.* Let $`f : \mathcal{A} \longrightarrow \mathcal{H}` be an
$`A_\infty` morphism between structures with the same grading, with Taylor map
{forward_lean}`letter + ψ`. Then the Taylor map of {lean}`𝒜` satisfies
$`m_{\mathcal{A}} = m_{\mathcal{H}} \circ F - \psi\{m_{\mathcal{A}}\}`, for $`F` the coalgebra map
with Taylor components {forward_lean}`letter + ψ`. -/
theorem taylor_eq_taylor_comp_coalgHom_sub_brace (f : AInfinityHom 𝒜 ℋ)
    (hG : 𝒜.grading = ℋ.grading) {ψ : ReducedTensorWords R A →ₗ[R] A}
    (hf : f.taylor = letter R A + ψ) :
    𝒜.taylor = ℋ.taylor ∘ₗ coalgHom R (letter R A + ψ) -
      brace (ℋ.grading.shift 1) ψ 𝒜.taylor 1 := by
  have h := f.taylor_comp_barMap
  rw [f.barMap_eq_coalgHom, hf, LinearMap.add_comp, AInfinityAlgebra.letter_comp_barDifferential,
    AInfinityAlgebra.barDifferential_def, hG] at h
  rw [h, brace_def, add_sub_cancel_right]

/-- *The morphism equation to first order.* Let $`f : \mathcal{A} \longrightarrow \mathcal{H}` be an
$`A_\infty` morphism between structures with the same grading whose Taylor map is {name}`letter` on
the words of length at most {lean}`e`, and let {lean}`𝒜` agree with {lean}`ℋ` on the words of length
at most {lean}`j`. Then on the words of length at most {lean}`k`, for $`k \le 2 e + 1` and
$`k \le e + j`, the difference $`m_{\mathcal{A}} - m_{\mathcal{H}}` is the Hochschild differential
of $`\psi` = {lean}`f.taylor - letter R A`: there the morphism equation
$`m_{\mathcal{A}} = m_{\mathcal{H}} \circ F - \psi\{m_{\mathcal{A}}\}` involves $`\psi` only once.
-/
theorem taylor_sub_taylor_apply_eq_hochschildDifferential (f : AInfinityHom 𝒜 ℋ)
    (hG : 𝒜.grading = ℋ.grading) {e j k : ℕ} (hk : k ≤ 2 * e + 1) (hkj : k ≤ e + j)
    (hf : ∀ z ∈ filtration R A e, f.taylor z = letter R A z)
    (h : ∀ z ∈ filtration R A j, 𝒜.taylor z = ℋ.taylor z) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A k) :
    𝒜.taylor z - ℋ.taylor z = ℋ.hochschildDifferential 0 (f.taylor - letter R A) z := by
  have hψ : ∀ w ∈ filtration R A e, (f.taylor - letter R A) w = 0 := fun w hw ↦ by
    rw [LinearMap.sub_apply, hf w hw, sub_self]
  have key := LinearMap.congr_fun
    (f.taylor_eq_taylor_comp_coalgHom_sub_brace hG (add_sub_cancel (letter R A) f.taylor).symm) z
  rw [LinearMap.sub_apply, LinearMap.comp_apply,
    coalgHom_letter_add_apply_of_mem_filtration hψ (filtration_monotone R A hk hz), map_add,
    AInfinityAlgebra.brace_taylor_apply_eq_of_mem_filtration hψ h
      (filtration_monotone R A hkj hz)] at key
  rw [AInfinityAlgebra.hochschildDifferential_zero_apply, key]
  abel

/-- The Taylor map of an $`A_\infty` morphism between structures with the same grading differs from
{name}`letter` by a cochain of degree zero. -/
theorem isHomogeneous_taylor_sub_letter (f : AInfinityHom 𝒜 ℋ)
    (hG : 𝒜.grading = ℋ.grading) :
    LinearMap.IsHomogeneous (f.taylor - letter R A) (gradedPiece (ℋ.grading.shift 1))
      (ℋ.grading.shift 1).piece 0 := by
  have hf₀ := f.isHomogeneous_taylor
  rw [hG] at hf₀
  exact hf₀.sub (isHomogeneous_letter _)

end AInfinityHom

namespace AInfinityAlgebra

open ReducedTensorWords

variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-! ### Pulling back along an isomorphism of bar constructions -/

section ComapBarEquiv

variable (ℬ : AInfinityAlgebra R B) (G : InternalGrading R A ℤ)
  (e : ReducedTensorWords R A ≃ₗ[R] ReducedTensorWords R B)
  (he : IsCoalgHom R e.toLinearMap)
  (he₀ : LinearMap.IsHomogeneous e.toLinearMap (gradedPiece (G.shift 1))
    (gradedPiece (ℬ.grading.shift 1)) 0)

include he he₀

/-- The conjugate $`e^{-1} \circ b \circ e` of the bar differential $`b` of {lean}`ℬ` is a graded
coderivation. -/
private theorem isGradedCoderivation_symm_comp_barDifferential_comp :
    IsGradedCoderivation (G.shift 1) 1
      (e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap) := by
  have h := he.linearEquiv_symm.comp_isGradedCoderivationAlong
    (ℬ.isGradedCoderivation_barDifferential.comp_isCoalgHom he he₀)
  rwa [LinearEquiv.symm_comp, isGradedCoderivationAlong_id_id_iff] at h

/-- The letter component of the conjugate $`e^{-1} \circ b \circ e` has degree one. -/
private theorem isHomogeneous_letter_comp_symm_comp_barDifferential_comp :
    LinearMap.IsHomogeneous
      (letter R A ∘ₗ e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap)
      (gradedPiece (G.shift 1)) (G.shift 1).piece 1 := by
  simpa using (isHomogeneous_letter (G.shift 1)).comp
    ((he.isHomogeneous_linearEquiv_symm he₀).comp (ℬ.isHomogeneous_barDifferential.comp he₀))

/-- The conjugate $`e^{-1} \circ b \circ e` is the coderivation generated by its letter component.
-/
private theorem gradedCoderiv_letter_comp_symm_comp_barDifferential_comp :
    gradedCoderiv (G.shift 1)
        (letter R A ∘ₗ e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap) 1 =
      e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap :=
  (isGradedCoderivation_gradedCoderiv _ _ 1).eq_of_letter_comp_eq
    (isGradedCoderivation_symm_comp_barDifferential_comp ℬ G e he he₀)
    (letter_comp_gradedCoderiv _ _ _)

/-- The $`A_\infty` structure on {lean}`A` pulled back from {lean}`ℬ` along a degree-zero
isomorphism $`e : T^c(sA) \simeq T^c(sB)` of reduced bar constructions: its bar differential is
$`e^{-1} \circ b \circ e`, for the bar differential $`b` of {lean}`ℬ`. -/
noncomputable def comapBarEquiv : AInfinityAlgebra R A :=
  ofTaylor G (letter R A ∘ₗ e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap)
    (isHomogeneous_letter_comp_symm_comp_barDifferential_comp ℬ G e he he₀) <| by
      rw [gradedCoderiv_letter_comp_symm_comp_barDifferential_comp ℬ G e he he₀]
      refine LinearMap.ext fun z ↦ ?_
      have h := LinearMap.congr_fun ℬ.barDifferential_sq (e z)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.zero_apply] at h ⊢
      rw [h, map_zero]

@[simp]
theorem comapBarEquiv_grading : (ℬ.comapBarEquiv G e he he₀).grading = G := by
  rw [comapBarEquiv, ofTaylor_grading]

@[simp]
theorem taylor_comapBarEquiv :
    (ℬ.comapBarEquiv G e he he₀).taylor =
      letter R A ∘ₗ e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap := by
  rw [comapBarEquiv, ofTaylor_taylor]

/-- The bar differential of the pulled-back structure is the conjugate $`e^{-1} \circ b \circ e`. -/
@[simp]
theorem barDifferential_comapBarEquiv :
    (ℬ.comapBarEquiv G e he he₀).barDifferential =
      e.symm.toLinearMap ∘ₗ ℬ.barDifferential ∘ₗ e.toLinearMap := by
  rw [barDifferential_def, comapBarEquiv_grading, taylor_comapBarEquiv,
    gradedCoderiv_letter_comp_symm_comp_barDifferential_comp ℬ G e he he₀]

/-- The isomorphism of bar constructions along which an $`A_\infty` structure is pulled back, as an
$`A_\infty` morphism from the pulled-back structure. -/
noncomputable def comapBarEquivHom : AInfinityHom (ℬ.comapBarEquiv G e he he₀) ℬ where
  barMap := e.toLinearMap
  isCoalgHom_barMap := he
  isHomogeneous_barMap := by
    rw [comapBarEquiv_grading]
    exact he₀
  barDifferential_comp_barMap := by
    rw [barDifferential_comapBarEquiv]
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

@[simp]
theorem barMap_comapBarEquivHom :
    (ℬ.comapBarEquivHom G e he he₀).barMap = e.toLinearMap := (rfl)

/-- The pulled-back structure is $`A_\infty` isomorphic to the original one. -/
theorem isIso_comapBarEquivHom : (ℬ.comapBarEquivHom G e he he₀).IsIso := by
  refine AInfinityHom.isIso_of_linearPart_bijective _ ?_
  have h : (ℬ.comapBarEquivHom G e he he₀).linearPart =
      letter R B ∘ₗ e.toLinearMap ∘ₗ ofLetter R A := by
    refine LinearMap.ext fun a ↦ ?_
    rw [AInfinityHom.linearPart_apply, AInfinityHom.taylor_def, barMap_comapBarEquivHom,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [h]
  exact he.letter_comp_comp_ofLetter_bijective

end ComapBarEquiv

/-! ### Gauge transformations -/

section Gauge

variable (𝒜 : AInfinityAlgebra R A) (φ : ReducedTensorWords R A →ₗ[R] A)
  (hφ : LinearMap.IsHomogeneous φ (gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 0)
  (hφ₁ : φ ∘ₗ ofLetter R A = 0)

include hφ₁ in
/-- The coalgebra automorphism with Taylor components {forward_lean}`letter + φ` is bijective: its
arity-one component is the identity. -/
private theorem bijective_coalgHom_letter_add :
    Function.Bijective (coalgHom R (letter R A + φ)) := by
  refine (isCoalgHom_coalgHom _).bijective_of_letter_comp_comp_ofLetter_bijective ?_
  have h : letter R A ∘ₗ coalgHom R (letter R A + φ) ∘ₗ ofLetter R A = LinearMap.id := by
    refine LinearMap.ext fun a ↦ ?_
    have ha := LinearMap.congr_fun hφ₁ a
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ha
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coalgHom_ofLetter, letter_ofLetter,
      LinearMap.add_apply, letter_ofLetter, ha, add_zero, LinearMap.id_apply]
  rw [h]
  exact Function.bijective_id

/-- The coalgebra automorphism with Taylor components {forward_lean}`letter + φ`, as a linear
equivalence. -/
private noncomputable def gaugeBarEquiv : ReducedTensorWords R A ≃ₗ[R] ReducedTensorWords R A :=
  LinearEquiv.ofBijective _ (bijective_coalgHom_letter_add φ hφ₁)

private theorem coe_gaugeBarEquiv :
    (gaugeBarEquiv φ hφ₁).toLinearMap = coalgHom R (letter R A + φ) :=
  LinearMap.ext fun _ ↦ LinearEquiv.ofBijective_apply _ _

/-- The *gauge transformation* of {lean}`𝒜` by a degree-zero suspended cochain {lean}`φ` without
unary component: the $`A_\infty` structure pulled back along the coalgebra automorphism $`F` of
$`T^c(sA)` with Taylor components {forward_lean}`letter + φ`, whose bar differential is
$`F^{-1} \circ b \circ F`. -/
noncomputable def gauge : AInfinityAlgebra R A :=
  𝒜.comapBarEquiv 𝒜.grading (gaugeBarEquiv φ hφ₁)
    (by rw [coe_gaugeBarEquiv]; exact isCoalgHom_coalgHom _)
    (by rw [coe_gaugeBarEquiv]; exact isHomogeneous_coalgHom ((isHomogeneous_letter _).add hφ))

@[simp]
theorem gauge_grading : (𝒜.gauge φ hφ hφ₁).grading = 𝒜.grading := by
  rw [gauge, comapBarEquiv_grading]

/-- The coalgebra automorphism defining a gauge transformation, as an $`A_\infty` morphism from the
gauge-transformed structure to the original one. -/
noncomputable def gaugeHom : AInfinityHom (𝒜.gauge φ hφ hφ₁) 𝒜 :=
  𝒜.comapBarEquivHom _ _ _ _

@[simp]
theorem barMap_gaugeHom :
    (𝒜.gaugeHom φ hφ hφ₁).barMap = coalgHom R (letter R A + φ) := by
  rw [gaugeHom, barMap_comapBarEquivHom, coe_gaugeBarEquiv]

/-- The Taylor components of the gauge morphism are {forward_lean}`letter + φ`. -/
@[simp]
theorem taylor_gaugeHom : (𝒜.gaugeHom φ hφ hφ₁).taylor = letter R A + φ := by
  rw [AInfinityHom.taylor_def, barMap_gaugeHom, letter_comp_coalgHom]

/-- The linear part of the gauge morphism is the identity. -/
@[simp]
theorem linearPart_gaugeHom : (𝒜.gaugeHom φ hφ hφ₁).linearPart = LinearMap.id := by
  refine LinearMap.ext fun a ↦ ?_
  have ha := LinearMap.congr_fun hφ₁ a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ha
  rw [AInfinityHom.linearPart_apply, taylor_gaugeHom, LinearMap.add_apply, letter_ofLetter, ha,
    add_zero, LinearMap.id_apply]

/-- *A gauge transformation is $`A_\infty` isomorphic to the original structure.* -/
theorem isIso_gaugeHom : (𝒜.gaugeHom φ hφ hφ₁).IsIso :=
  𝒜.isIso_comapBarEquivHom _ _ _ _

/-- The Taylor map $`m'` of a gauge transformation satisfies $`m' = m \circ F - \varphi\{m'\}`, for
{name}`m` the Taylor map of {lean}`𝒜` and $`F` the coalgebra automorphism with Taylor components
{forward_lean}`letter + φ`. -/
theorem taylor_gauge :
    (𝒜.gauge φ hφ hφ₁).taylor =
      𝒜.taylor ∘ₗ coalgHom R (letter R A + φ) -
        brace (𝒜.grading.shift 1) φ (𝒜.gauge φ hφ hφ₁).taylor 1 :=
  (𝒜.gaugeHom φ hφ hφ₁).taylor_eq_taylor_comp_coalgHom_sub_brace (gauge_grading 𝒜 φ hφ hφ₁)
    (taylor_gaugeHom 𝒜 φ hφ hφ₁)

/-! ### The gauge transformation on short words -/

variable {𝒜 φ}

/-- The Hochschild differential of a cochain vanishing on the words of length at most {lean}`e`
vanishes on them. -/
theorem hochschildDifferential_apply_eq_zero_of_mem_filtration (q : ℤ) {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A e) : 𝒜.hochschildDifferential q φ z = 0 := by
  rw [hochschildDifferential_eq_brace_sub, LinearMap.sub_apply, LinearMap.smul_apply,
    brace_apply_eq_zero_of_mem_filtration _ _ (apply_eq_zero_of_mem_filtration_zero R A _) hφe
      (by rwa [zero_add]),
    brace_apply_eq_zero_of_mem_filtration _ _ hφe (apply_eq_zero_of_mem_filtration_zero R A _)
      (by rwa [add_zero]), smul_zero, sub_zero]

/-- On the words of length at most $`2 e + 1`, the difference $`h = m' - m` of the Taylor maps
satisfies $`h = \delta\varphi - \varphi\{h\}`. -/
private theorem taylor_gauge_sub_apply {e : ℕ} (hφe : ∀ z ∈ filtration R A e, φ z = 0)
    {z : ReducedTensorWords R A} (hz : z ∈ filtration R A (2 * e + 1)) :
    (𝒜.gauge φ hφ hφ₁).taylor z - 𝒜.taylor z =
      𝒜.hochschildDifferential 0 φ z -
        brace (𝒜.grading.shift 1) φ ((𝒜.gauge φ hφ hφ₁).taylor - 𝒜.taylor) 1 z := by
  conv_lhs => rw [taylor_gauge]
  rw [hochschildDifferential_zero_apply]
  have hb : brace (𝒜.grading.shift 1) φ (𝒜.gauge φ hφ hφ₁).taylor 1 =
      brace (𝒜.grading.shift 1) φ 𝒜.taylor 1 +
        brace (𝒜.grading.shift 1) φ ((𝒜.gauge φ hφ hφ₁).taylor - 𝒜.taylor) 1 := by
    rw [← brace_add_right, add_sub_cancel]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hb, LinearMap.add_apply,
    coalgHom_letter_add_apply_of_mem_filtration hφe hz, map_add]
  abel

/-- The Taylor maps of a gauge transformation and of the original structure agree on the words of
length at most {lean}`e`, when {lean}`φ` vanishes on them. -/
private theorem taylor_gauge_apply_of_mem_filtration_self {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A e) : (𝒜.gauge φ hφ hφ₁).taylor z = 𝒜.taylor z := by
  have h := taylor_gauge_sub_apply hφ hφ₁ hφe (filtration_monotone R A (by omega) hz)
  rw [hochschildDifferential_apply_eq_zero_of_mem_filtration 0 hφe hz,
    brace_apply_eq_zero_of_mem_filtration _ _ hφe (apply_eq_zero_of_mem_filtration_zero R A _)
      (by rwa [add_zero]), sub_zero, sub_eq_zero] at h
  exact h

/-- *The gauge transformation on words of length at most $`2 e`.* If {lean}`φ` vanishes on the words
of length at most {lean}`e`, the gauge transformation adds the Hochschild differential
$`\delta\varphi = [m, \varphi]` to the Taylor map on the words of length at most $`2 e`. -/
theorem taylor_gauge_apply_of_mem_filtration_two_mul {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (2 * e)) :
    (𝒜.gauge φ hφ hφ₁).taylor z = 𝒜.taylor z + 𝒜.hochschildDifferential 0 φ z := by
  have h := taylor_gauge_sub_apply hφ hφ₁ hφe (filtration_monotone R A (by omega) hz)
  rw [brace_apply_eq_zero_of_mem_filtration _ _ hφe (k := e) (j := e)
      (fun w hw ↦ by
        rw [LinearMap.sub_apply, taylor_gauge_apply_of_mem_filtration_self hφ hφ₁ hφe hw,
          sub_self])
      (by rwa [← two_mul]), sub_zero, sub_eq_iff_eq_add'] at h
  exact h

/-- The gauge transformation on words of length at most $`2 e + 1`, for $`e \ge 1`. -/
private theorem taylor_gauge_apply_of_mem_filtration_two_mul_add_one_of_one_le {e : ℕ}
    (he : 1 ≤ e)
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (2 * e + 1)) :
    (𝒜.gauge φ hφ hφ₁).taylor z =
      𝒜.taylor z + 𝒜.hochschildDifferential 0 φ z -
        brace (𝒜.grading.shift 1) φ (𝒜.hochschildDifferential 0 φ) 1 z := by
  have h := taylor_gauge_sub_apply hφ hφ₁ hφe hz
  -- On the words of length at most `2 e`, `m' - m` is `δφ`, so `φ{m' - m} = φ{δφ}` on `z`.
  have hb : brace (𝒜.grading.shift 1) φ ((𝒜.gauge φ hφ hφ₁).taylor - 𝒜.taylor) 1 z =
      brace (𝒜.grading.shift 1) φ (𝒜.hochschildDifferential 0 φ) 1 z := by
    have hsplit : (𝒜.gauge φ hφ hφ₁).taylor - 𝒜.taylor = 𝒜.hochschildDifferential 0 φ +
        ((𝒜.gauge φ hφ hφ₁).taylor - 𝒜.taylor - 𝒜.hochschildDifferential 0 φ) := by
      abel
    rw [hsplit, brace_add_right, LinearMap.add_apply,
      brace_apply_eq_zero_of_mem_filtration _ _ hφe (k := e) (j := 2 * e)
        (g := (𝒜.gauge φ hφ hφ₁).taylor - 𝒜.taylor - 𝒜.hochschildDifferential 0 φ)
        (fun w hw ↦ by
          rw [LinearMap.sub_apply, LinearMap.sub_apply,
            taylor_gauge_apply_of_mem_filtration_two_mul hφ hφ₁ hφe hw, add_sub_cancel_left,
            sub_self])
        (filtration_monotone R A (by omega) hz), add_zero]
  rw [hb, sub_eq_iff_eq_add'] at h
  rw [h]
  abel

/-- *The gauge transformation on words of length at most $`2 e + 1`.* If {lean}`φ` vanishes on the
words of length at most {lean}`e`, the gauge transformation changes the Taylor map {name}`m` to
$`m + \delta\varphi - \varphi\{\delta\varphi\}` on the words of length at most $`2 e + 1`, where
$`\delta\varphi = [m, \varphi]` is the Hochschild differential. -/
theorem taylor_gauge_apply_of_mem_filtration_two_mul_add_one {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (2 * e + 1)) :
    (𝒜.gauge φ hφ hφ₁).taylor z =
      𝒜.taylor z + 𝒜.hochschildDifferential 0 φ z -
        brace (𝒜.grading.shift 1) φ (𝒜.hochschildDifferential 0 φ) 1 z := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · -- Since `φ` vanishes on single letters, the case `e = 1` applies.
    exact taylor_gauge_apply_of_mem_filtration_two_mul_add_one_of_one_le hφ hφ₁ le_rfl
      (apply_eq_zero_of_mem_filtration_one R A hφ₁)
      (filtration_monotone R A (by omega) hz)
  · exact taylor_gauge_apply_of_mem_filtration_two_mul_add_one_of_one_le hφ hφ₁ he hφe hz

/-! ### Gauge transformations of minimal algebras -/

/-- The Taylor map of a minimal $`A_\infty` algebra vanishes on single letters. -/
theorem IsMinimal.taylor_apply_eq_zero_of_mem_filtration_one (h𝒜 : 𝒜.IsMinimal) :
    ∀ z ∈ filtration R A 1, 𝒜.taylor z = 0 :=
  apply_eq_zero_of_mem_filtration_one R A (𝒜.taylor_comp_ofLetter.trans ((isMinimal_def 𝒜).1 h𝒜))

/-- For a minimal $`A_\infty` algebra, the Hochschild differential of a cochain vanishing on the
words of length at most {lean}`e` vanishes on the words of length at most $`e + 1`. -/
theorem IsMinimal.hochschildDifferential_apply_eq_zero_of_mem_filtration_add_one
    (h𝒜 : 𝒜.IsMinimal) (q : ℤ) {e : ℕ} (hφe : ∀ z ∈ filtration R A e, φ z = 0)
    {z : ReducedTensorWords R A} (hz : z ∈ filtration R A (e + 1)) :
    𝒜.hochschildDifferential q φ z = 0 := by
  rw [hochschildDifferential_eq_brace_sub, LinearMap.sub_apply, LinearMap.smul_apply,
    brace_apply_eq_zero_of_mem_filtration _ _
      h𝒜.taylor_apply_eq_zero_of_mem_filtration_one hφe (by rwa [add_comm]),
    brace_apply_eq_zero_of_mem_filtration _ _ hφe
      h𝒜.taylor_apply_eq_zero_of_mem_filtration_one hz, smul_zero, sub_zero]

/-- *The gauge transformation of a minimal algebra.* If {lean}`𝒜` is minimal and {lean}`φ` vanishes
on the words of length at most {lean}`e`, the gauge transformation adds the Hochschild differential
$`\delta\varphi = [m, \varphi]` to the Taylor map on the words of length at most $`2 e + 1`. -/
theorem IsMinimal.taylor_gauge_apply_of_mem_filtration (h𝒜 : 𝒜.IsMinimal) {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (2 * e + 1)) :
    (𝒜.gauge φ hφ hφ₁).taylor z = 𝒜.taylor z + 𝒜.hochschildDifferential 0 φ z := by
  rw [taylor_gauge_apply_of_mem_filtration_two_mul_add_one hφ hφ₁ hφe hz,
    brace_apply_eq_zero_of_mem_filtration _ _ hφe (k := e) (j := e + 1)
      (fun w hw ↦ h𝒜.hochschildDifferential_apply_eq_zero_of_mem_filtration_add_one 0 hφe hw)
      (by rwa [← add_assoc, ← two_mul]), sub_zero]

/-- For a minimal $`A_\infty` algebra, a gauge transformation by a cochain vanishing on the words of
length at most {lean}`e` does not change the Taylor map on the words of length at most $`e + 1`. -/
theorem IsMinimal.taylor_gauge_apply_of_mem_filtration_add_one (h𝒜 : 𝒜.IsMinimal) {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (e + 1)) : (𝒜.gauge φ hφ hφ₁).taylor z = 𝒜.taylor z := by
  rw [h𝒜.taylor_gauge_apply_of_mem_filtration hφ hφ₁ hφe (filtration_monotone R A (by omega) hz),
    h𝒜.hochschildDifferential_apply_eq_zero_of_mem_filtration_add_one 0 hφe hz, add_zero]

/-- For a minimal $`A_\infty` algebra, a gauge transformation by a cochain vanishing on the words of
length at most {lean}`e` does not change the operations of arity at most $`e + 1`. -/
theorem IsMinimal.m_gauge_of_le (h𝒜 : 𝒜.IsMinimal) {e : ℕ}
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {n : ℕ} (hn : n ≤ e + 1) :
    (𝒜.gauge φ hφ hφ₁).m n = 𝒜.m n :=
  m_eq_of_taylor_eq_on_filtration (gauge_grading 𝒜 φ hφ hφ₁) hn
    fun _ hz ↦ h𝒜.taylor_gauge_apply_of_mem_filtration_add_one hφ hφ₁ hφe hz

/-- *A gauge transformation of a minimal $`A_\infty` algebra is minimal.* -/
theorem IsMinimal.isMinimal_gauge (h𝒜 : 𝒜.IsMinimal) : (𝒜.gauge φ hφ hφ₁).IsMinimal := by
  rw [isMinimal_iff_m_one_eq_zero]
  intro x
  rw [h𝒜.m_gauge_of_le hφ hφ₁ (e := 0) (apply_eq_zero_of_mem_filtration_zero R A φ) le_rfl,
    h𝒜.m_one]

end Gauge

/-! ### Exponentials of Hochschild cocycles -/

section Exp

variable [Algebra ℚ R] (𝒜 : AInfinityAlgebra R A) {φ : ReducedTensorWords R A →ₗ[R] A}
  (hφ : LinearMap.IsHomogeneous φ (gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 0)
  (hφ₁ : φ ∘ₗ ofLetter R A = 0) (hδ : 𝒜.hochschildDifferential 0 φ = 0)

omit [Algebra ℚ R] in
include hφ hδ in
/-- *The coderivation of a Hochschild cocycle commutes with the bar differential*: for a degree-zero
cochain {lean}`φ`, the commutator of the bar differential with the coderivation of {lean}`φ` is the
coderivation of $`\delta\varphi = [m, \varphi]`. -/
theorem commute_barDifferential_coderiv : Commute 𝒜.barDifferential (coderiv R φ) := by
  have h := 𝒜.gradedCoderiv_hochschildDifferential hφ
  rw [hδ, gradedCoderiv_zero_left, gradedCoderiv_zero, negOnePowCast_zero, one_smul, eq_comm] at h
  exact sub_eq_zero.1 h

/-- *The exponential of a Hochschild cocycle*: over a $`\mathbb{Q}`-algebra, the $`A_\infty`
endomorphism of {lean}`𝒜` whose bar map is the exponential $`\exp D = \sum D^r / r!` of the
coderivation $`D` of a degree-zero Hochschild cocycle {lean}`φ` without unary component. It is an
automorphism with linear part the identity ({forward}`TauCeti.AInfinityAlgebra.isIso_expHom`). -/
noncomputable def expHom : AInfinityHom 𝒜 𝒜 where
  barMap := expCoderiv R φ
  isCoalgHom_barMap := isCoalgHom_expCoderiv hφ₁
  isHomogeneous_barMap := isHomogeneous_expCoderiv _ hφ hφ₁
  barDifferential_comp_barMap :=
    (commute_expCoderiv hφ₁ (𝒜.commute_barDifferential_coderiv hφ hδ)).eq

@[simp]
theorem barMap_expHom : (𝒜.expHom hφ hφ₁ hδ).barMap = expCoderiv R φ := (rfl)

/-- The linear part of the exponential of a Hochschild cocycle is the identity. -/
@[simp]
theorem linearPart_expHom : (𝒜.expHom hφ hφ₁ hδ).linearPart = LinearMap.id := by
  rw [← AInfinityHom.letter_comp_barMap_comp_ofLetter, barMap_expHom,
    expCoderiv_comp_ofLetter hφ₁]
  exact LinearMap.ext fun a ↦ by rw [LinearMap.comp_apply, letter_ofLetter, LinearMap.id_apply]

/-- *The exponential of a Hochschild cocycle is an $`A_\infty` automorphism.* -/
theorem isIso_expHom : (𝒜.expHom hφ hφ₁ hδ).IsIso :=
  AInfinityHom.isIso_of_linearPart_bijective _ <| by
    rw [linearPart_expHom]
    exact Function.bijective_id

variable {𝒜} in
/-- *The exponential of a Hochschild cocycle to first order.* If the cocycle {lean}`φ` vanishes on
the words of length at most {lean}`e`, then on the words of length at most $`2 e` the Taylor map of
the exponential {lean}`𝒜.expHom` of {lean}`φ` is {forward_lean}`letter + φ`. -/
theorem taylor_expHom_apply_of_mem_filtration {e : ℕ} (hφe : ∀ z ∈ filtration R A e, φ z = 0)
    {z : ReducedTensorWords R A} (hz : z ∈ filtration R A (2 * e)) :
    (𝒜.expHom hφ hφ₁ hδ).taylor z = letter R A z + φ z := by
  obtain rfl | he := Nat.eq_zero_or_pos e
  · rw [mul_zero, filtration_zero, Submodule.mem_bot] at hz
    rw [hz, map_zero, map_zero, map_zero, add_zero]
  rw [AInfinityHom.taylor_def, LinearMap.comp_apply, barMap_expHom,
    expCoderiv_apply_of_mem_filtration he hφe hz, map_add, letter_coderiv_apply]

variable {𝒜} in
/-- *Following a morphism by the exponential of a Hochschild cocycle, to first order.* Let
$`f : \mathcal{B} \longrightarrow \mathcal{A}` be an $`A_\infty` morphism with linear part the
identity, and let the cocycle {lean}`φ` vanish on the words of length at most {lean}`e`. Then on the
words of length at most $`e + 1` the Taylor map of {lean}`f` followed by the exponential
{lean}`𝒜.expHom` of {lean}`φ` is {lean}`f.taylor + φ`. -/
theorem taylor_expHom_comp_apply_of_mem_filtration {ℬ : AInfinityAlgebra R A} {e : ℕ}
    (f : AInfinityHom ℬ 𝒜) (hf : f.linearPart = LinearMap.id)
    (hφe : ∀ z ∈ filtration R A e, φ z = 0) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (e + 1)) :
    ((𝒜.expHom hφ hφ₁ hδ).comp f).taylor z = f.taylor z + φ z := by
  -- The exponential is `letter` on the words of length at most `e`, where `φ` vanishes.
  have hg : ∀ w ∈ filtration R A e, (𝒜.expHom hφ hφ₁ hδ).taylor w = letter R A w := fun w hw ↦ by
    rw [taylor_expHom_apply_of_mem_filtration hφ hφ₁ hδ hφe
      (filtration_monotone R A (by omega) hw), hφe w hw, add_zero]
  rw [AInfinityHom.taylor_comp_apply_of_mem_filtration _ f hf hg hz]
  obtain rfl | he := Nat.eq_zero_or_pos e
  · -- On single letters the exponential is the identity and `φ` vanishes.
    rw [AInfinityHom.taylor_apply_eq_letter_of_linearPart_eq_id (linearPart_expHom 𝒜 hφ hφ₁ hδ)
      z hz, apply_eq_zero_of_mem_filtration_one R A hφ₁ z hz]
    abel
  rw [taylor_expHom_apply_of_mem_filtration hφ hφ₁ hδ hφe (filtration_monotone R A (by omega) hz)]
  abel

end Exp

end AInfinityAlgebra

end TauCeti
