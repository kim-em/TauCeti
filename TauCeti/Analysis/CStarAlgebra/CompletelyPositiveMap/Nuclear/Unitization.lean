/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Unitization
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Algebra.Algebra.Unitization
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitization of nuclear completely positive contractions

The unital extension $`\lambda + a \mapsto \lambda + \varphi(a)` of a completely positive
contraction $`\varphi : A \to B` ({name}`CompletelyPositiveMap.unitization`) is a unital completely
positive map $`A^{+1} \to B^{+1}`, hence a contraction
({name}`CompletelyPositiveMap.norm_unitization_apply_le`). If $`\varphi` is a nuclear contraction,
so is its unital extension ({forward}`CompletelyPositiveMap.IsNuclearContraction.unitization`): for
an approximate factorization $`\varphi \approx \beta \circ \alpha` through $`M_n`, the unital
extensions give $`\varphi^+ \approx \beta^+ \circ \alpha^+` through $`M_n^+`, with the same error,
and $`M_n^+ \cong M_n \times \mathbb{C}` is nuclear, being a finite direct sum of matrix algebras.
In particular the unitization of a nuclear C⋆-algebra is nuclear
({forward}`TauCeti.CStarAlgebra.isNuclear_unitization`).

Conversely, a C⋆-algebra with nuclear unitization is nuclear
({forward}`TauCeti.CStarAlgebra.IsNuclear.of_unitization`). Along an increasing approximate unit
$`e`, the composites $`A \to A^{+1} \to A` of the inclusion, a nuclear approximation of the identity
of $`A^{+1}` and the contractive completely positive compression $`x \mapsto e^\star x e`
({name}`CompletelyPositiveMap.unitizationCompression`) are nuclear contractions converging pointwise
to the identity of $`A`.

## Main declarations

* {forward}`CompletelyPositiveMap.IsNuclearContraction.unitization`: the unital extension of a
  nuclear contraction is a nuclear contraction.
* {forward}`TauCeti.CStarAlgebra.isNuclear_unitization`: $`A^{+1}` is nuclear when $`A` is.
* {forward}`TauCeti.CStarAlgebra.IsNuclear.of_unitization`,
  {forward}`TauCeti.CStarAlgebra.isNuclear_unitization_iff`: $`A` is nuclear iff $`A^{+1}` is.

## References

* B. Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.1.4.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace TauCeti.CStarAlgebra

/-- $`M_n \times \mathbb{C}` as the finite direct sum $`\prod_{i : \operatorname{Fin} 2} M_{k(i)}`
with {forward_lean}`k = ![n, 1]`. -/
private noncomputable def prodComplexStarAlgEquiv (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ × ℂ ≃⋆ₐ[ℂ]
      ∀ i : Fin 2, CStarMatrix (Fin (![n, 1] i)) (Fin (![n, 1] i)) ℂ where
  toFun p := Fin.cons p.1 (Fin.cons (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ p.2) finZeroElim)
  invFun x := (x 0, (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm (x 1))
  left_inv p := Prod.ext rfl ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm_apply_apply p.2)
  right_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).apply_symm_apply (x 1)
  map_mul' p q := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact map_mul (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ) p.2 q.2
  map_add' p q := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact map_add (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ) p.2 q.2
  map_star' p := funext fun i ↦ by
    fin_cases i
    · rfl
    · -- the goal's `star` lives on `M_{![n, 1] 1}`, which is `M_1` only after unfolding, so
      -- restate it at `M_1`; `map_star` still finds no `StarHomClass` instance for `toOneByOne`
      -- there, so use the structure field directly
      change CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (star p.2) =
        star (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ p.2)
      exact (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).map_star' p.2
  map_smul' c p := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact map_smul (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ) c p.2

/-- The unitization $`M_n^{+1} \cong M_n \times \mathbb{C}` of a full matrix algebra is nuclear. -/
private theorem isNuclear_unitization_cstarMatrix (n : ℕ) :
    IsNuclear (CStarMatrix (Fin n) (Fin n) ℂ)⁺¹ :=
  .of_starAlgEquiv ((Unitization.prodStarAlgEquiv ℂ _).trans (prodComplexStarAlgEquiv n))

end TauCeti.CStarAlgebra

namespace CompletelyPositiveMap

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- *Unitization of nuclear contractions.* The unital extension
$`\lambda + a \mapsto \lambda + \varphi(a)` of a nuclear contraction {lean}`φ` is a nuclear
contraction. -/
theorem IsNuclearContraction.unitization {φ : A →CP B} (h : φ.IsNuclearContraction) :
    (φ.unitization h.norm_apply_le).IsNuclearContraction := by
  classical
  refine IsNuclearContraction.of_forall_exists fun F ε hε ↦ ?_
  obtain ⟨n, α, β, hα, hβ, hF⟩ :=
    isNuclearContraction_iff.1 h (F.image fun x : A⁺¹ ↦ x.snd) ε hε
  have hid := (TauCeti.CStarAlgebra.isNuclear_unitization_cstarMatrix n).isNuclearContraction_id
  refine ⟨(β.unitization hβ).comp (α.unitization hα), ?_, fun x hx ↦ ?_⟩
  · simpa using (hid.comp_right _ (norm_unitization_apply_le α hα)).comp_left _
      (norm_unitization_apply_le β hβ)
  · have hx' : ((β (α x.snd) - φ x.snd : B) : B⁺¹) =
        ((β.unitization hβ).comp (α.unitization hα)) x - φ.unitization h.norm_apply_le x := by
      ext <;> simp
    rw [← hx', Unitization.norm_inr]
    exact hF _ (Finset.mem_image_of_mem _ hx)

end CompletelyPositiveMap

namespace TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- *The unitization of a nuclear C⋆-algebra is nuclear.* The unital extension of the identity
of {lean}`A` is the identity of $`A^{+1}`. -/
instance isNuclear_unitization [IsNuclear A] : IsNuclear A⁺¹ :=
  ⟨by simpa using (IsNuclear.isNuclearContraction_id (A := A)).unitization⟩

open CompletelyPositiveMap in
/-- *A C⋆-algebra with nuclear unitization is nuclear.* For $`e` in an increasing approximate unit,
the composite $`A \to A^{+1} \to A` of the inclusion and the compression $`x \mapsto e x e` is a
nuclear contraction, since the identity of $`A^{+1}` is, and it converges pointwise to the identity
of {lean}`A`. -/
theorem IsNuclear.of_unitization [IsNuclear A⁺¹] : IsNuclear A := by
  refine ⟨IsNuclearContraction.of_forall_exists fun F ε hε ↦ ?_⟩
  have hl := _root_.CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hF : ∀ᶠ e in _root_.CStarAlgebra.approximateUnit A, ∀ a ∈ F, dist (e * a * e) a < ε :=
    (Filter.eventually_all_finset F).2 fun a _ ↦
      (hl.tendsto_mul_self a).eventually (Metric.ball_mem_nhds a hε)
  obtain ⟨e, he0, he1, hF⟩ := (hl.eventually_nonneg.and (hl.eventually_norm.and hF)).exists
  let ι : A →CP A⁺¹ := CompletelyPositiveMap.ofClass
    (Unitization.inrNonUnitalStarAlgHom ℂ A)
  refine ⟨(unitizationCompression e).comp ((CompletelyPositiveMap.id A⁺¹).comp ι), ?_,
    fun a ha ↦ ?_⟩
  · exact (IsNuclear.isNuclearContraction_id.comp_right ι fun a ↦
      (Unitization.norm_inr (𝕜 := ℂ) a).le).comp_left _
      (norm_unitizationCompression_apply_le he1)
  · have h := hF a ha
    rw [dist_eq_norm] at h
    simpa [ι, (IsSelfAdjoint.of_nonneg he0).star_eq] using h

/-- A C⋆-algebra is nuclear iff its unitization is. -/
theorem isNuclear_unitization_iff : IsNuclear A⁺¹ ↔ IsNuclear A :=
  ⟨fun _ ↦ .of_unitization, fun _ ↦ inferInstance⟩

end TauCeti.CStarAlgebra
