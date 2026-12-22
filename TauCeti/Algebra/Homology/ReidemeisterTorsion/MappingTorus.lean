/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.MappingCone
public import TauCeti.Algebra.Homology.ModuleCat.HopfTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion of the mapping cone of $`1 - t \varphi`

Let $`C` be a bounded chain complex of finite-dimensional vector spaces over a field $`F`, with
bases $`c(i)` of its terms, let $`\varphi` be a chain endomorphism of $`C` and let $`t \in F` be
such that $`\det(1 - t(\varphi_i)) \ne 0` in every degree; for instance $`F` may be a field of
rational functions in $`t`, over which these determinants have constant coefficient $`1`. The
mapping cone of the chain map $`1 - t \varphi` is the algebraic mapping torus of $`\varphi`: when
$`C` is the cellular chain complex of a fibre and $`\varphi` the chain map of the monodromy, the
chains of the infinite cyclic cover of the mapping torus, with the deck transformation acting by
$`t`, are the mapping cone of $`1 - t \varphi`, and its torsion is the homological zeta function of
the monodromy (Hutchings, Example 1.9).

This file computes the torsion of this mapping cone, for the basis
{name}`HomologicalComplex.homotopyCofiber.basis` made of the basis of $`C_i` followed by that of
$`C_{i - 1}`. By the torsion of the mapping cone of a degreewise isomorphism
({name}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber_of_forall_bijective`) it is
$`\prod_i \det(1 - t \varphi_i)^{-(-1)^i}`, and by the Hopf trace formula for these determinants
({name}`ChainComplex.finprod_det_one_sub_smul_f_zpow_eq_finprod_homologyMap`) this is the
alternating product over the homology,

```
τ(cone (1 - t φ)) = ∏ᵢ det (1 - t Hᵢ(φ)) ^ (-(-1) ^ i)
```

({forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber_id_sub_smul`). The right side is
the homological zeta function $`\prod_i \det(1 - t H_i(\varphi))^{(-1)^{i + 1}}` of the action of
$`\varphi` on homology, so the chain torsion of the algebraic mapping torus is the homology
determinant, even though $`C` itself need not be acyclic.

## References

* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  209–244, Example 1.9, p. 215.
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F] {C : ChainComplex (ModuleCat F) ℤ}

/-- *The torsion of the algebraic mapping torus.* Let {lean}`φ` be a chain endomorphism of a complex
{lean}`C` over a field, with bases $`c(i)` of its terms, only finitely many of them nonempty, and
let {lean}`t` be a scalar with $`\det(1 - t(\varphi_i)) \ne 0` in every degree. Then the mapping
cone of $`1 - t \varphi` is acyclic, and its torsion, for the basis {name}`homotopyCofiber.basis`
made of the basis $`c(i)` of $`C_i` followed by that of $`C_{i - 1}`, is
$`\prod_i \det(1 - t H_i(\varphi))^{-(-1)^i}`, the alternating product over the homology of
{lean}`C`. -/
theorem reidemeisterTorsion_homotopyCofiber_id_sub_smul (φ : C ⟶ C) (t : F)
    (ht : ∀ i, LinearMap.det (1 - t • (φ.f i).hom) ≠ 0) {n : ℤ → ℕ}
    (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (hn : {i | n i ≠ 0}.Finite) :
    (homotopyCofiber (𝟙 C - t • φ)).reidemeisterTorsion
        (homotopyCofiber.basis (𝟙 C - t • φ) c c) =
      (∏ᶠ i : ℤ, LinearMap.det (1 - t • (homologyMap φ i).hom) ^ (i.negOnePow : ℤ))⁻¹ := by
  have := fun i ↦ Module.Finite.of_basis (c i)
  have hf (i : ℤ) : ((𝟙 C - t • φ).f i).hom = 1 - t • (φ.f i).hom := by
    ext x
    simp
  have hψ (i : ℤ) : Function.Bijective ((𝟙 C - t • φ).f i).hom := by
    rw [hf, ← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det]
    exact (ht i).isUnit
  have hK : {i | Module.finrank F (C.X i) ≠ 0}.Finite := by
    simpa only [Module.finrank_eq_card_basis (c _), Fintype.card_fin] using hn
  rw [reidemeisterTorsion_homotopyCofiber_of_forall_bijective _ hψ c c hn,
    ← ChainComplex.finprod_det_one_sub_smul_f_zpow_eq_finprod_homologyMap φ t hK ht]
  simp only [LinearMap.det_toMatrix, hf]

end HomologicalComplex
