/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Basis
public import TauCeti.RingTheory.Pseudocharacter.Basic
import TauCeti.RingTheory.Pseudocharacter.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudocharacters on a monoid algebra

The elements of a monoid $`\Gamma` are a basis of the monoid algebra $`A[\Gamma]`, and the
identities of a pseudocharacter can be checked on a basis
({name}`Module.Basis.isPseudocharacter_iff_basis`).

This gives an inverse pair of bijections between the $`d`-dimensional pseudocharacters on
$`A[\Gamma]` and the functions $`\tau : \Gamma \to A` with $`\tau(xy) = \tau(yx)`,
$`\tau(1) = d` and
$`\sum_{\sigma \in S_{d+1}} \mathrm{sgn}(\sigma) \tau^\sigma(\gamma_1, \dots, \gamma_{d+1}) = 0`
for all $`\gamma_i \in \Gamma`. The first map restricts to $`\Gamma`, and the second one extends
linearly. A ring homomorphism $`f : A \to B` takes pseudocharacters to pseudocharacters: if the
linear extension of $`\tau` is a pseudocharacter, so is the linear extension of $`f \circ \tau`.

## Main declarations

* {forward}`LinearMap.isPseudocharacter_monoidAlgebra_iff`: the pseudocharacter identities on
  $`A[\Gamma]` can be checked on $`\Gamma`.
* {forward}`TauCeti.pseudocharacterMonoidAlgebraEquiv`: pseudocharacters on $`A[\Gamma]` are
  functions on $`\Gamma`.
* {forward}`TauCeti.IsPseudocharacter.monoidAlgebraBasis_constr_comp`: the linear extension is
  compatible with a change of the coefficient ring.

## References

* V. Lafforgue, _Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale_,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open Function

namespace TauCeti

section MonoidAlgebra

variable {A Γ : Type*} [CommRing A] [Monoid Γ]

open MonoidAlgebra

/-- *A linear map on a monoid algebra is a pseudocharacter if and only if its values on the basis
elements {forward_lean}`single g 1` satisfy the pseudocharacter identities.* -/
theorem _root_.LinearMap.isPseudocharacter_monoidAlgebra_iff (T : MonoidAlgebra A Γ →ₗ[A] A)
    (d : ℕ) :
    IsPseudocharacter T d ↔
      (∀ x y, T (single (x * y) 1) = T (single (y * x) 1)) ∧ T (single 1 1) = d ∧
        ∀ γ : Fin (d + 1) → Γ, cycleSum (fun g ↦ T (single g 1)) γ = 0 := by
  refine ((basis Γ A).isPseudocharacter_iff_basis T d).trans ?_
  refine and_congr (by simp [single_mul_single]) (and_congr (by rw [one_def]) ?_)
  refine forall_congr' fun γ ↦ ?_
  have h : basis Γ A ∘ γ = MonoidAlgebra.of A Γ ∘ γ := funext fun i ↦ by simp
  rw [h, cycleSum_comp]
  simp only [comp_def, of_apply]

variable (A Γ) in
/-- *Pseudocharacters on a monoid algebra are functions on the monoid.* Restriction to the monoid
and linear extension are inverse bijections between the {lean}`d`-dimensional pseudocharacters on
$`A[\Gamma]` and the functions on {lean}`Γ` that satisfy the pseudocharacter identities. -/
def pseudocharacterMonoidAlgebraEquiv (d : ℕ) :
    {T : MonoidAlgebra A Γ →ₗ[A] A // IsPseudocharacter T d} ≃
      {τ : Γ → A // (∀ x y, τ (x * y) = τ (y * x)) ∧ τ 1 = d ∧
        ∀ γ : Fin (d + 1) → Γ, cycleSum τ γ = 0} :=
  ((basis Γ A).constr A).symm.toEquiv.subtypeEquiv fun T ↦
    (T.isPseudocharacter_monoidAlgebra_iff d).trans (by
      have h : ((basis Γ A).constr A).symm T = fun g ↦ T (single g 1) := funext fun g ↦ by simp
      simp [h])

@[simp]
theorem pseudocharacterMonoidAlgebraEquiv_apply {d : ℕ}
    (T : {T : MonoidAlgebra A Γ →ₗ[A] A // IsPseudocharacter T d}) (g : Γ) :
    (pseudocharacterMonoidAlgebraEquiv A Γ d T).val g = T.val (single g 1) := by
  simp [pseudocharacterMonoidAlgebraEquiv]

@[simp]
theorem pseudocharacterMonoidAlgebraEquiv_symm_apply {d : ℕ}
    (τ : {τ : Γ → A // (∀ x y, τ (x * y) = τ (y * x)) ∧ τ 1 = d ∧
      ∀ γ : Fin (d + 1) → Γ, cycleSum τ γ = 0}) :
    ((pseudocharacterMonoidAlgebraEquiv A Γ d).symm τ).val = (basis Γ A).constr A τ.val := by
  simp [pseudocharacterMonoidAlgebraEquiv]

/-- *Change of coefficients.* If the linear extension of {lean}`τ` to $`A[\Gamma]` is a
pseudocharacter, then the linear extension of $`f \circ \tau` to $`B[\Gamma]` is a pseudocharacter,
for a ring homomorphism $`f : A \to B`. -/
theorem IsPseudocharacter.monoidAlgebraBasis_constr_comp {B : Type*} [CommRing B] {τ : Γ → A}
    {d : ℕ}
    (h : IsPseudocharacter ((basis Γ A).constr A τ) d) (f : A →+* B) :
    IsPseudocharacter ((basis Γ B).constr B (f ∘ τ)) d := by
  rw [LinearMap.isPseudocharacter_monoidAlgebra_iff] at h ⊢
  simp only [basis_constr_single, one_smul] at h ⊢
  refine ⟨fun x y ↦ congrArg f (h.1 x y), (congrArg f h.2.1).trans (map_natCast f d), fun γ ↦ ?_⟩
  exact (map_cycleSum f τ γ).symm.trans (by rw [h.2.2 γ, map_zero])

end MonoidAlgebra

end TauCeti
