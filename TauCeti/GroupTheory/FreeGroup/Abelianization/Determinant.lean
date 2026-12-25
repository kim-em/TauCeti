/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Abelianization.Representation
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of the abelianization representation

Composing the abelianization representation $`B`, a group homomorphism from
$`\operatorname{Aut}(F_\iota)` to $`\operatorname{GL}_\iota(\mathbb{Z})`, with the determinant gives
a homomorphism from $`\operatorname{Aut}(F_\iota)` to $`\mathbb{Z}^\times`. On the elementary
Nielsen automorphisms it takes the value $`\operatorname{sign}(\sigma)` on the permutation
$`g_i \mapsto g_{\sigma i}` of the basis, $`-1` on the inversion of a single basis element and $`1`
on the transvections $`g_a \mapsto g_a g_b`. By Nielsen's theorem these values determine it, so
$`\det \circ B` is the only homomorphism from $`\operatorname{Aut}(F_\iota)` to $`\mathbb{Z}^\times`
taking them ({forward}`TauCeti.FreeGroup.eq_det_comp_autToGL_iff`).

Consequently, whenever an automorphism $`\gamma` is written as a product of elementary Nielsen
automorphisms and their inverses, the product of the signs of the permutations used and of $`-1` for
each inversion used is $`\det B(\gamma)`, whatever the factorization. For example, in rank two the
automorphism $`g_0 \mapsto g_1`, $`g_1 \mapsto g_0 g_1` has the matrix with columns $`e_1` and
$`e_0 + e_1`, of determinant $`-1`
({forward}`TauCeti.FreeGroup.det_autToGL_eq_neg_one_of_apply_of`). So in every factorization of it
into elementary Nielsen automorphisms and their inverses, the number of inversions plus the number
of odd permutations used is odd. One such factorization is
{forward_lean (ns := TauCeti.FreeGroup)}`nielsenMul 0 1 _ 1 * permAut (Equiv.swap 0 1)`, with a
single transposition.

## Main results

* {forward}`TauCeti.FreeGroup.eq_det_comp_autToGL_iff`: $`\det \circ B` is the unique homomorphism
  from $`\operatorname{Aut}(F_\iota)` to $`\mathbb{Z}^\times` that is the sign on permutations of
  the basis, $`-1` on inversions of a basis element and $`1` on transvections.
* {forward}`TauCeti.FreeGroup.autMatrix_eq_of_apply_of`,
  {forward}`TauCeti.FreeGroup.det_autToGL_eq_neg_one_of_apply_of`: the matrix and the determinant of
  the rank-two automorphism $`g_0 \mapsto g_1`, $`g_1 \mapsto g_0 g_1`.

## References

* J. Nielsen, _Die Isomorphismengruppe der freien Gruppen_, Math. Ann. 91 (1924), 169–209.
* R. C. Lyndon and P. E. Schupp, _Combinatorial Group Theory_, Springer (1977), Chapter I,
  Proposition 4.1.
-/

public section

namespace TauCeti.FreeGroup

open _root_.FreeGroup Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- *The sign of a Nielsen factorization.* $`\det \circ B` is the only homomorphism from
$`\operatorname{Aut}(F_\iota)` to $`\mathbb{Z}^\times` sending each permutation automorphism
{forward_lean}`permAut σ` to $`\operatorname{sign}(\sigma)`, each inversion
$`\operatorname{invertAut}(a)` of a basis element to $`-1` and each transvection
$`g_a \mapsto g_a g_b` to $`1`. -/
theorem eq_det_comp_autToGL_iff {χ : MulAut (FreeGroup ι) →* ℤˣ} :
    χ = GeneralLinearGroup.det.comp autToGL ↔
      (∀ σ, χ (permAut σ) = Equiv.Perm.sign σ) ∧ (∀ a, χ (invertAut a) = -1) ∧
        ∀ (a b : ι) (hab : a ≠ b), χ (nielsenMul a b hab 1) = 1 := by
  refine ⟨?_, fun ⟨hperm, hinv, hmul⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨det_autToGL_permAut, det_autToGL_invertAut, by simp⟩
  · exact monoidHom_ext_elementaryNielsen (by simpa using hperm)
      (fun a ↦ by rw [hinv, MonoidHom.comp_apply, det_autToGL_invertAut]) (by simpa using hmul)

/-- In rank two, an automorphism {lean}`γ` with $`\gamma g_0 = g_1` and $`\gamma g_1 = g_0 g_1` has
the matrix with columns $`e_1` and $`e_0 + e_1`. -/
theorem autMatrix_eq_of_apply_of {γ : MulAut (FreeGroup (Fin 2))} (h₀ : γ (of 0) = of 1)
    (h₁ : γ (of 1) = of 0 * of 1) : autMatrix γ = !![0, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, expSum_of]

/-- In rank two, an automorphism {lean}`γ` with $`\gamma g_0 = g_1` and $`\gamma g_1 = g_0 g_1` has
determinant $`-1`. -/
theorem det_autToGL_eq_neg_one_of_apply_of {γ : MulAut (FreeGroup (Fin 2))}
    (h₀ : γ (of 0) = of 1) (h₁ : γ (of 1) = of 0 * of 1) :
    GeneralLinearGroup.det (autToGL γ) = -1 := by
  ext
  simp [GeneralLinearGroup.val_det_apply, autMatrix_eq_of_apply_of h₀ h₁, det_fin_two]

end TauCeti.FreeGroup
