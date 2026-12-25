/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
import TauCeti.RingTheory.Norm.Quadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms of finite adeles of an imaginary quadratic subfield

Let $`E` be a CM field and $`K_0 \subseteq E` an imaginary quadratic field. For a finite adele $`y`
of $`K_0`, the product $`y \cdot \operatorname{conj}(y)`, read in the finite adeles of $`E`, is the
image of the finite adele norm $`N_{K_0/\mathbb{Q}}(y)`
({forward}`TauCeti.finiteAdeleExtension_mul_star`). This is the adelic form of
$`N_{K_0/\mathbb{Q}}(x) = x \cdot \operatorname{conj}(x)` for $`x \in K_0`, transferred to finite
adeles by
{name}`TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_of_algebraMap_norm_eq_prod`.

## Attribution

The identity is used in the proof of [New.Variety.mem_GU_centralScalar][Model-396] in
[src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean). The proof here is different.

[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[Model-396]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean#L396
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E K₀ : Type*) [Field E] [NumberField E] [IsCMField E] [Field K₀] [NumberField K₀]
  [Algebra K₀ E]

/-- *Norms of finite adeles of an imaginary quadratic subfield.* For an imaginary quadratic field
$`K_0 \subseteq E` and a finite adele {lean}`y` of {lean}`K₀`, the product of {lean}`y` and its
conjugate, read in the finite adeles of {lean}`E`, is the image of the norm
$`N_{K_0/\mathbb{Q}}(y)`. -/
theorem finiteAdeleExtension_mul_star [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (y : 𝔸ᶠ[K₀]) :
    finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E y * star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E y) =
      finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E (finiteAdeleNorm ℚ K₀ y) := by
  -- the nontrivial automorphism of `K₀ / ℚ` is complex conjugation
  have hσ : ((complexConj K₀).restrictScalars ℚ : K₀ ≃ₐ[ℚ] K₀) ≠ 1 := fun h ↦
    complexConj_ne_one K₀ (AlgEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x)
  rw [finiteAdeleExtension_finiteAdeleNorm_of_algebraMap_norm_eq_prod ℚ K₀ E
    ![RingEquiv.refl E, (complexConj E).toRingEquiv] fun x ↦ ?_, Fin.prod_univ_two]
  · simp [finiteAdeleEquiv_refl, ← finiteAdeleConj_def]
  · have h := congrArg (algebraMap K₀ E)
      (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K₀ hσ x)
    rw [← IsScalarTower.algebraMap_apply, map_mul] at h
    simpa [Fin.prod_univ_two, complexConj_algebraMap] using h

end TauCeti
