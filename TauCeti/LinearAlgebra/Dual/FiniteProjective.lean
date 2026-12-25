/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.LinearAlgebra.Dual.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Opposite duals of finite projective modules

For a left module $`M` over a possibly noncommutative semiring $`R`, the dual
$`\operatorname{Hom}_R(M, R)` is a left $`R^{mop}`-module, with scalars acting on the values on the
right. This file proves that this dual is finite projective when $`M` is finite projective. In
particular, the duals of the projectives in a finite projective presentation are again finite
projectives, as required when forming the Auslander–Bridger transpose.

## Main results

* {forward}`TauCeti.exists_sum_dual_smul_eq_self`, {forward}`TauCeti.exists_sum_dual_smul_eq`: the
  dual basis lemma, pointwise for projective and uniformly for finite projective modules.
* {forward}`TauCeti.oppositeDual_free`: the opposite dual of a finite free module is free.
* {forward}`TauCeti.oppositeDual_projective`: the opposite dual of a finite projective module is
  projective.
* {forward}`TauCeti.oppositeDual_finite`: the opposite dual of a finite projective module is finite.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), Section 2.1.
-/

public section

namespace TauCeti

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- *Dual basis lemma, pointwise.* Every element {lean}`x` of a projective module is a finite sum
$`x = \sum_j \varphi_j(x) \cdot b_j` for some elements $`b_j` and functionals $`\varphi_j`, which
may depend on {lean}`x`. For finite projective modules they can be chosen uniformly, see
{forward}`TauCeti.exists_sum_dual_smul_eq`. -/
theorem exists_sum_dual_smul_eq_self [Module.Projective R M] (x : M) :
    ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → Module.Dual R M), ∑ j, φ j x • b j = x := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R M›
  let e := (s x).support.equivFin
  refine ⟨_, fun j ↦ e.symm j, fun j ↦ FunLike.evalLinearMap R (M →₀ R) (e.symm j : M) ∘ₗ s, ?_⟩
  have hx := LinearMap.congr_fun hs x
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, id_eq,
    LinearMap.id_apply, ← Finset.sum_coe_sort (s x).support] at hx
  simpa [e.symm.sum_comp fun m : (s x).support ↦ s x m • (m : M)] using hx

-- The free case transports the coordinates `Module.Basis.oppositeDualEquiv`. The other cases use
-- `Module.Finite.exists_comp_eq_id_of_projective`, following the retract argument of
-- `Module.dual_projective` and `Module.dual_finite` for commutative scalars.

variable [Module.Finite R M]

/-- The dual of a finite free left module is free over the opposite semiring. -/
instance oppositeDual_free [Module.Free R M] :
    Module.Free Rᵐᵒᵖ (Module.Dual R M) :=
  .of_equiv (Module.Free.chooseBasis R M).oppositeDualEquiv.symm

/-- *Dual basis for a finite projective module.* There are finitely many elements $`b_j` and
functionals $`\varphi_j` with $`x = \sum_j \varphi_j(x) \cdot b_j` for every $`x`. -/
theorem exists_sum_dual_smul_eq [Module.Projective R M] :
    ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → Module.Dual R M), ∀ x, ∑ j, φ j x • b j = x := by
  obtain ⟨n, p, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, fun j ↦ p (Pi.single j 1), fun j ↦ LinearMap.proj j ∘ₗ s, fun x ↦ ?_⟩
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.id_apply, ← map_smul,
    ← map_sum, ← pi_eq_sum_univ'] using LinearMap.congr_fun hs x

/-- The opposite dual of a finite projective module is a retract of the opposite dual of a
finite free module. -/
private theorem exists_oppositeDual_retract [Module.Projective R M] :
    ∃ (n : ℕ) (i : Module.Dual R M →ₗ[Rᵐᵒᵖ] Module.Dual R (Fin n → R))
      (s : Module.Dual R (Fin n → R) →ₗ[Rᵐᵒᵖ] Module.Dual R M), s ∘ₗ i = .id := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, f.lcomp Rᵐᵒᵖ R, g.lcomp Rᵐᵒᵖ R, ?_⟩
  ext φ x
  simp [← LinearMap.comp_apply f g, hfg]

/-- The dual of a finite projective left module is projective over the opposite semiring. -/
instance oppositeDual_projective [Module.Projective R M] :
    Module.Projective Rᵐᵒᵖ (Module.Dual R M) :=
  have ⟨_, i, s, hsi⟩ := exists_oppositeDual_retract (R := R) (M := M)
  .of_split i s hsi

/-- The dual of a finite projective left module is finitely generated over the opposite semiring. -/
instance oppositeDual_finite [Module.Projective R M] :
    Module.Finite Rᵐᵒᵖ (Module.Dual R M) :=
  have ⟨n, i, s, hsi⟩ := exists_oppositeDual_retract (R := R) (M := M)
  have := Module.Finite.equiv (Pi.basisFun R (Fin n)).oppositeDualEquiv.symm
  .of_surjective s (LinearMap.surjective_of_comp_eq_id i s hsi)

end TauCeti
