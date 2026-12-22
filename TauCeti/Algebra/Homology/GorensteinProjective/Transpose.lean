/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GorensteinProjective.TotallyReflexive
public import TauCeti.Algebra.Module.AuslanderReiten.AuslanderBridgerSequence
public import TauCeti.Algebra.Module.Projective.FinitePresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Totally reflexive modules and the transpose

Let $`M` be a left module over a ring $`A`, with a finite projective presentation
$`P_1 \longrightarrow P_0 \longrightarrow M \longrightarrow 0` and transpose $`\operatorname{Tr} M`.
Following Auslander and Bridger, $`M` is totally reflexive exactly when
$`\operatorname{Ext}^i(M, A) = 0` and $`\operatorname{Ext}^i(\operatorname{Tr} M, A) = 0` for all
$`i > 0`.

* Reflexivity of $`M` is the vanishing of $`\operatorname{Ext}^1(\operatorname{Tr} M, A)` and
  $`\operatorname{Ext}^2(\operatorname{Tr} M, A)`, by the Auslander–Bridger sequence
  ({name}`TauCeti.opDualEval_bijective_iff_ext_eq_zero`).
* The dual $`M^*` is the kernel of $`P_0^* \longrightarrow P_1^*`, whose cokernel is
  $`\operatorname{Tr} M`, so dimension shifting along the two short exact sequences
  $`0 \longrightarrow M^* \longrightarrow P_0^* \longrightarrow K \longrightarrow 0` and
  $`0 \longrightarrow K \longrightarrow P_1^* \longrightarrow \operatorname{Tr} M \longrightarrow 0`
  gives $`\operatorname{Ext}^{n+1}(M^*, A) \cong \operatorname{Ext}^{n+3}(\operatorname{Tr} M, A)`.

## Main results

* {forward}`TauCeti.isTotallyReflexive_of_ext_transpose_eq_zero`: vanishing of
  $`\operatorname{Ext}^{>0}(M, A)` and of $`\operatorname{Ext}^{>0}(\operatorname{Tr} M, A)` makes
  $`M` totally reflexive.
* {forward}`TauCeti.isTotallyReflexive_iff_ext_eq_zero_and_ext_transpose_eq_zero`: the converse
  holds as well.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969),
  Proposition (3.8), (b) ⇔ (c).
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace TauCeti

variable {A : Type u} [Ring A]

/-- *Auslander–Bridger*: a module {lean}`M` with a finite projective presentation {lean}`P` is
totally reflexive when $`\operatorname{Ext}^{>0}(M, A) = 0` and
$`\operatorname{Ext}^{>0}(\operatorname{Tr} M, A) = 0`, where $`\operatorname{Tr} M` is the
transpose of {lean}`P`. -/
theorem isTotallyReflexive_of_ext_transpose_eq_zero {M : ModuleCat.{u} A}
    (P : FiniteProjectivePresentation M)
    (hM : ∀ (n : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (n + 1)), e = 0)
    (hT : ∀ (n : ℕ) (e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose P.p))
      (ModuleCat.of Aᵐᵒᵖ A) (n + 1)), e = 0) :
    IsTotallyReflexive A M where
  finite := Module.Finite.of_surjective P.π P.surjective
  bijective_opDualEval :=
    (opDualEval_bijective_iff_ext_eq_zero P.exact P.surjective).2 ⟨hT 0, hT 1⟩
  ext_eq_zero := hM
  ext_dual_eq_zero n e := by
    -- Dimension shifting along `0 ⟶ M* ⟶ P₀* ⟶ K ⟶ 0` and `0 ⟶ K ⟶ P₁* ⟶ Tr M ⟶ 0`.
    have h₁ := AuslanderReitenTranspose.shortComplex_shortExact P.p
    have h₂ := AuslanderReitenTranspose.dualShortComplex_shortExact P.exact P.surjective
    exact h₂.ext_X₁_eq_zero_of_ext_X₃_eq_zero
      (h₁.ext_X₁_eq_zero_of_ext_X₃_eq_zero (hT (n + 2))) e

/-- *Auslander–Bridger, Proposition (3.8), (b) ⇔ (c)*: a finitely generated module {lean}`M` is
totally reflexive exactly when $`\operatorname{Ext}^{>0}(M, A) = 0` and
$`\operatorname{Ext}^{>0}(\operatorname{Tr} M, A) = 0`, for the transpose $`\operatorname{Tr} M` of
any finite projective presentation {lean}`P` of {lean}`M`. -/
theorem isTotallyReflexive_iff_ext_eq_zero_and_ext_transpose_eq_zero {M : ModuleCat.{u} A}
    (P : FiniteProjectivePresentation M) :
    IsTotallyReflexive A M ↔
      (∀ (n : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (n + 1)), e = 0) ∧
      ∀ (n : ℕ) (e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose P.p))
        (ModuleCat.of Aᵐᵒᵖ A) (n + 1)), e = 0 := by
  refine ⟨fun hM ↦ ⟨hM.ext_eq_zero, fun n e ↦ ?_⟩, fun ⟨hM, hT⟩ ↦
    isTotallyReflexive_of_ext_transpose_eq_zero P hM hT⟩
  obtain ⟨h1, h2⟩ := (opDualEval_bijective_iff_ext_eq_zero P.exact P.surjective).1
    hM.bijective_opDualEval
  have h₁ := AuslanderReitenTranspose.shortComplex_shortExact P.p
  have h₂ := AuslanderReitenTranspose.dualShortComplex_shortExact P.exact P.surjective
  match n with
  | 0 => exact h1 e
  | 1 => exact h2 e
  | n + 2 =>
    exact h₁.ext_X₃_eq_zero_of_ext_X₁_eq_zero
      (h₂.ext_X₃_eq_zero_of_ext_X₁_eq_zero (hM.ext_dual_eq_zero n)) e

end TauCeti
