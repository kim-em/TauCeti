/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie algebra homomorphisms out of $`\operatorname{so}(3)`

Under the hat map $`u \mapsto \hat{u}` ({name}`TauCeti.soThreeEquiv`), the standard basis vectors
$`e_0, e_1, e_2` of $`R^3` give a basis $`\hat{e}_0, \hat{e}_1, \hat{e}_2` of
$`\operatorname{so}(3)`, and since $`e_0 \times_3 e_1 = e_2` and cyclically, its brackets are

$`[\hat{e}_0, \hat{e}_1] = \hat{e}_2`, $`[\hat{e}_1, \hat{e}_2] = \hat{e}_0`,
$`[\hat{e}_2, \hat{e}_0] = \hat{e}_1`.

These relations present $`\operatorname{so}(3)`: for any three elements $`a_0, a_1, a_2` of a Lie
algebra $`L` satisfying the same cyclic relations, the linear map
$`\hat{u} \mapsto u_0 a_0 + u_1 a_1 + u_2 a_2` is a Lie algebra homomorphism
({forward}`TauCeti.soThreeLieHom`), and it is the only one sending {forward_lean}`êᵢ` to $`a_i`
({forward}`TauCeti.lieHom_ext_soThree`). It is injective exactly when $`a_0, a_1, a_2` are linearly
independent ({forward}`TauCeti.soThreeLieHom_injective_iff`).

Over $`\mathbb{R}`, $`\operatorname{so}(3)` is isomorphic to the Lie algebra $`\mathfrak{su}(2)` of
$`\operatorname{SU}(2)`, so a triple satisfying the cyclic relations is what a real Lie algebra
needs in order to receive $`\mathfrak{su}(2)`.

## Main definitions

* {forward}`TauCeti.soThreeLieHom` applied to $`a, h₀, h₁, h₂`: the Lie algebra homomorphism
  $`so(3) \to L` with $`\hat{e}_i \mapsto a_i`.

## Main results

* {forward}`TauCeti.soThreeLieHom_soThreeEquiv`: it sends {forward_lean}`û` to
  $`\sum_i u_i \cdot a_i`.
* {forward}`TauCeti.lieHom_ext_soThree`: Lie algebra homomorphisms out of $`\operatorname{so}(3)`
  agreeing on the {forward_lean}`êᵢ` are equal.
* {forward}`TauCeti.soThreeLieHom_injective_iff`: it is injective exactly when the $`a_i` are
  linearly independent.
-/

public section

open LieAlgebra.Orthogonal Matrix

namespace TauCeti

variable {R L : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)] [LieRing L]
  [LieAlgebra R L]

/-- The *Lie algebra homomorphism out of $`\operatorname{so}(3)` determined by a triple*
$`a_0, a_1, a_2` satisfying the cyclic relations $`[a_0, a_1] = a_2`, $`[a_1, a_2] = a_0`,
$`[a_2, a_0] = a_1` of the basis $`\hat{e}_0, \hat{e}_1, \hat{e}_2`: it sends {forward_lean}`û` to
$`u_0 a_0 + u_1 a_1 + u_2 a_2`, so $`\hat{e}_i \mapsto a_i`. -/
def soThreeLieHom (a : Fin 3 → L) (h₀ : ⁅a 0, a 1⁆ = a 2) (h₁ : ⁅a 1, a 2⁆ = a 0)
    (h₂ : ⁅a 2, a 0⁆ = a 1) : so (Fin 3) R →ₗ⁅R⁆ L :=
  { Fintype.linearCombination R a ∘ₗ (soThreeEquiv R).symm.toLinearMap with
    map_lie' := by
      intro A C
      obtain ⟨u, rfl⟩ := (soThreeEquiv R).surjective A
      obtain ⟨v, rfl⟩ := (soThreeEquiv R).surjective C
      -- Expand both sides in the `aᵢ`; the reversed brackets are the negatives of the given ones.
      have h₀' : ⁅a 1, a 0⁆ = -a 2 := by rw [← lie_skew, h₀]
      have h₁' : ⁅a 2, a 1⁆ = -a 0 := by rw [← lie_skew, h₁]
      have h₂' : ⁅a 0, a 2⁆ = -a 1 := by rw [← lie_skew, h₂]
      simp only [LinearMap.toFun_eq_coe, lie_soThreeEquiv, LinearMap.coe_comp,
        LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.symm_apply_apply,
        Fintype.linearCombination_apply, Fin.sum_univ_three,
        cross_apply, lie_add, add_lie, smul_lie, lie_smul, lie_self, h₀, h₁, h₂, h₀', h₁', h₂',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_zero, smul_neg]
      module }

variable {a : Fin 3 → L} {h₀ : ⁅a 0, a 1⁆ = a 2} {h₁ : ⁅a 1, a 2⁆ = a 0}
  {h₂ : ⁅a 2, a 0⁆ = a 1}

/-- The homomorphism {name}`soThreeLieHom` is the linear combination of the $`a_i` with the
coefficients $`u` of {forward_lean}`A = û`. -/
theorem soThreeLieHom_apply (A : so (Fin 3) R) :
    soThreeLieHom a h₀ h₁ h₂ A = Fintype.linearCombination R a ((soThreeEquiv R).symm A) :=
  (rfl)

/-- The homomorphism {name}`soThreeLieHom` sends {forward_lean}`û` to $`\sum_i u_i \cdot a_i`. -/
@[simp]
theorem soThreeLieHom_soThreeEquiv (u : Fin 3 → R) :
    soThreeLieHom a h₀ h₁ h₂ (soThreeEquiv R u) = ∑ i, u i • a i := by
  rw [soThreeLieHom_apply, LinearEquiv.symm_apply_apply, Fintype.linearCombination_apply]

/-- The homomorphism {name}`soThreeLieHom` sends the basis element {forward_lean}`êᵢ` to $`a_i`. -/
theorem soThreeLieHom_soThreeEquiv_single (i : Fin 3) :
    soThreeLieHom a h₀ h₁ h₂ (soThreeEquiv R (Pi.single i 1)) = a i := by
  rw [soThreeLieHom_apply, LinearEquiv.symm_apply_apply, Fintype.linearCombination_apply_single,
    one_smul]

/-- *Lie algebra homomorphisms out of $`\operatorname{so}(3)` are determined by the images of
$`\hat{e}_0, \hat{e}_1, \hat{e}_2`.* -/
@[ext]
theorem lieHom_ext_soThree {f g : so (Fin 3) R →ₗ⁅R⁆ L}
    (h : ∀ i, f (soThreeEquiv R (Pi.single i 1)) = g (soThreeEquiv R (Pi.single i 1))) :
    f = g :=
  -- The `êᵢ` are the image of the standard basis under the hat map.
  LieHom.ext <| LinearMap.congr_fun <|
    ((Pi.basisFun R (Fin 3)).map (soThreeEquiv R)).ext (f₁ := (f : so (Fin 3) R →ₗ[R] L))
      (f₂ := g) fun i ↦ by simpa using h i

/-- *{name}`soThreeLieHom` is injective exactly when $`a_0, a_1, a_2` are linearly independent.* -/
theorem soThreeLieHom_injective_iff :
    Function.Injective (soThreeLieHom a h₀ h₁ h₂ : so (Fin 3) R → L) ↔ LinearIndependent R a := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  -- `soThreeLieHom` is the linear combination of the `aᵢ` after the linear equivalence
  -- `(soThreeEquiv R).symm`.
  have h : (soThreeLieHom a h₀ h₁ h₂ : so (Fin 3) R → L) =
      Fintype.linearCombination R a ∘ (soThreeEquiv R).symm :=
    funext soThreeLieHom_apply
  rw [h, Function.Injective.of_comp_iff' _ (soThreeEquiv R).symm.bijective]

end TauCeti
