/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.IsometryEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of general spin groups

Let $`q` be a quadratic form on $`R^n` and $`A` a commutative $`R`-algebra, and let $`q_A`, that is
{name}`QuadraticForm.baseChangeForm` applied to $`q` and $`A`, be the form on $`A^n` with the same
coefficients; nothing assumes $`2` invertible. The algebra morphism
{name}`CliffordAlgebra.baseChangeHom` of $`q` and $`A`, from $`C(q)` to $`C(q_A)`, induced by
$`R^n \to A^n` preserves the even part, and $`\iota(A^n)` is the $`A`-span of the images of
$`\iota(R^n)`. Hence if $`g \in C(q)^\times` is even and $`g \iota(R^n) g^{-1} = \iota(R^n)`, its
image in $`C(q_A)^\times` is even with $`g \iota(A^n) g^{-1} \subseteq \iota(A^n)`, and likewise for
$`g^{-1}`: base change maps $`\operatorname{GSpin}(q)` to $`\operatorname{GSpin}(q_A)`
({forward}`CliffordAlgebra.specialCliffordGroupBaseChange`), compatibly with the norm
$`\nu(g) = \operatorname{reverse}(g)\, g`, and so maps $`\operatorname{Spin}(q)` to
$`\operatorname{Spin}(q_A)` ({forward}`CliffordAlgebra.normOneSpinGroupBaseChange`). These are the
maps from $`R`-points to $`A`-points of $`A \mapsto \operatorname{GSpin}(q_A)` and
$`A \mapsto \operatorname{Spin}(q_A)` induced by $`R \to A`. They are functorial in $`A`: over
$`A = R` they are the identity, and for a tower $`R \to A \to B` the composite
$`\operatorname{GSpin}(q) \to \operatorname{GSpin}(q_A) \to \operatorname{GSpin}((q_A)_B)` is
$`\operatorname{GSpin}(q) \to \operatorname{GSpin}(q_B)`, both up to the identification of the equal
forms $`q_R = q` and $`(q_A)_B = q_B` ({name}`QuadraticMap.IsometryEquiv.ofEq`), and likewise for
$`\operatorname{Spin}`.

## Main results

* {forward}`CliffordAlgebra.specialCliffordGroupBaseChange`: the homomorphism
  $`\operatorname{GSpin}(q) \to \operatorname{GSpin}(q_A)`.
* {forward}`CliffordAlgebra.specialCliffordGroupNorm_specialCliffordGroupBaseChange`: compatibility
  with the norm $`\nu`.
* {forward}`CliffordAlgebra.normOneSpinGroupBaseChange`: the homomorphism
  $`\operatorname{Spin}(q) \to \operatorname{Spin}(q_A)`.
* {forward}`CliffordAlgebra.specialCliffordGroupBaseChange_self`,
  {forward}`CliffordAlgebra.specialCliffordGroupBaseChange_specialCliffordGroupBaseChange`, and the
  $`\operatorname{Spin}` versions {forward}`CliffordAlgebra.normOneSpinGroupBaseChange_self`,
  {forward}`CliffordAlgebra.normOneSpinGroupBaseChange_normOneSpinGroupBaseChange`: functoriality in
  $`A`.

## References

* B. Conrad, _Reductive group schemes_, Appendix C, §C.4, for the Clifford and spin groups of a
  quadratic space over a ring.
-/

public section

namespace CliffordAlgebra

open QuadraticForm (baseChangeForm)

variable {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] {q : QuadraticForm R (n → R)}
  {A : Type*} [CommRing A] [Algebra R A]

/-- *Base change maps $`\operatorname{GSpin}(q)` into $`\operatorname{GSpin}(q_A)`.* -/
theorem units_map_baseChangeHom_mem_specialCliffordGroup {g : (CliffordAlgebra q)ˣ}
    (hg : g ∈ specialCliffordGroup q) :
    Units.map (baseChangeHom q A : CliffordAlgebra q →* CliffordAlgebra (baseChangeForm q A)) g ∈
      specialCliffordGroup (baseChangeForm q A) := by
  rw [mem_specialCliffordGroup_iff_conj] at hg ⊢
  obtain ⟨heven, hconj, hconj'⟩ := hg
  -- conjugation by the image of `g` or `g⁻¹` is `A`-linear and preserves the images of
  -- `ι(R^n)`
  have key (u v : CliffordAlgebra q)
      (h : ∀ m, u * CliffordAlgebra.ι q m * v ∈ LinearMap.range (CliffordAlgebra.ι q))
      (m : n → A) : baseChangeHom q A u * CliffordAlgebra.ι (baseChangeForm q A) m *
        baseChangeHom q A v ∈ LinearMap.range (CliffordAlgebra.ι (baseChangeForm q A)) := by
    rw [ι_eq_sum_smul_baseChangeHom, Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun i _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul]
    obtain ⟨w, hw⟩ := h (Pi.single i 1)
    rw [← hw, baseChangeHom_ι]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  refine ⟨baseChangeHom_mem_even heven, fun m ↦ ?_, fun m ↦ ?_⟩
  · exact key _ _ hconj m
  · exact key _ _ hconj' m

/-- *The base change homomorphism $`\operatorname{GSpin}(q) \to \operatorname{GSpin}(q_A)`* induced
by $`R \to A`. -/
noncomputable def specialCliffordGroupBaseChange (q : QuadraticForm R (n → R)) (A : Type*)
    [CommRing A] [Algebra R A] :
    specialCliffordGroup q →* specialCliffordGroup (baseChangeForm q A) :=
  ((Units.map (baseChangeHom q A : CliffordAlgebra q →* CliffordAlgebra (baseChangeForm q A))).comp
    (specialCliffordGroup q).subtype).codRestrict _ fun g ↦
      units_map_baseChangeHom_mem_specialCliffordGroup g.property

/-- The base change homomorphism applies {name}`baseChangeHom` to the underlying element. -/
@[simp]
theorem coe_specialCliffordGroupBaseChange (g : specialCliffordGroup q) :
    (((specialCliffordGroupBaseChange q A g : (CliffordAlgebra (baseChangeForm q A))ˣ)) :
        CliffordAlgebra (baseChangeForm q A)) =
      baseChangeHom q A ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) := by
  simp [specialCliffordGroupBaseChange]

/-- *Base change is compatible with the norm* $`\nu(g) = \operatorname{reverse}(g)\, g`. -/
theorem specialCliffordGroupNorm_specialCliffordGroupBaseChange (g : specialCliffordGroup q) :
    ((specialCliffordGroupNorm (baseChangeForm q A) (specialCliffordGroupBaseChange q A g) :
        (CliffordAlgebra (baseChangeForm q A))ˣ) : CliffordAlgebra (baseChangeForm q A)) =
      baseChangeHom q A ((specialCliffordGroupNorm q g : (CliffordAlgebra q)ˣ) :
        CliffordAlgebra q) := by
  rw [coe_specialCliffordGroupNorm, coe_specialCliffordGroupNorm,
    coe_specialCliffordGroupBaseChange, map_mul, baseChangeHom_reverse]

/-- *Base change maps $`\operatorname{Spin}(q)` into $`\operatorname{Spin}(q_A)`.* -/
theorem units_map_baseChangeHom_mem_normOneSpinGroup {g : (CliffordAlgebra q)ˣ}
    (hg : g ∈ normOneSpinGroup q) :
    Units.map (baseChangeHom q A : CliffordAlgebra q →* CliffordAlgebra (baseChangeForm q A)) g ∈
      normOneSpinGroup (baseChangeForm q A) := by
  rw [mem_normOneSpinGroup_iff] at hg ⊢
  refine ⟨units_map_baseChangeHom_mem_specialCliffordGroup hg.1, ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← baseChangeHom_reverse, ← map_mul, hg.2, map_one]

/-- *The base change homomorphism $`\operatorname{Spin}(q) \to \operatorname{Spin}(q_A)`* induced by
$`R \to A`. -/
noncomputable def normOneSpinGroupBaseChange (q : QuadraticForm R (n → R)) (A : Type*)
    [CommRing A] [Algebra R A] :
    normOneSpinGroup q →* normOneSpinGroup (baseChangeForm q A) :=
  ((Units.map (baseChangeHom q A : CliffordAlgebra q →* CliffordAlgebra (baseChangeForm q A))).comp
    (normOneSpinGroup q).subtype).codRestrict _ fun g ↦
      units_map_baseChangeHom_mem_normOneSpinGroup g.property

/-- The base change homomorphism of spin groups applies {name}`baseChangeHom` to the underlying
element. -/
@[simp]
theorem coe_normOneSpinGroupBaseChange (g : normOneSpinGroup q) :
    (((normOneSpinGroupBaseChange q A g : (CliffordAlgebra (baseChangeForm q A))ˣ)) :
        CliffordAlgebra (baseChangeForm q A)) =
      baseChangeHom q A ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) := by
  simp [normOneSpinGroupBaseChange]

/-- *Base change of $`\operatorname{GSpin}` over {lean}`R` itself is the identity*, up to the
identification of the equal forms {lean}`q` and $`q_R`. -/
theorem specialCliffordGroupBaseChange_self (g : specialCliffordGroup q) :
    specialCliffordGroupBaseChange q R g =
      (QuadraticMap.IsometryEquiv.ofEq
        (QuadraticForm.baseChangeForm_self q).symm).specialCliffordGroupEquiv g :=
  Subtype.ext <| Units.ext <| by
    rw [coe_specialCliffordGroupBaseChange,
      QuadraticMap.IsometryEquiv.coe_specialCliffordGroupEquiv_apply, baseChangeHom_self]

/-- *Base change of $`\operatorname{GSpin}` is transitive*: for a tower $`R \to A \to B`,
$`\operatorname{GSpin}(q) \to \operatorname{GSpin}(q_A) \to \operatorname{GSpin}((q_A)_B)` is
$`\operatorname{GSpin}(q) \to \operatorname{GSpin}(q_B)` followed by the identification of the equal
forms $`q_B` and $`(q_A)_B`. -/
theorem specialCliffordGroupBaseChange_specialCliffordGroupBaseChange (B : Type*) [CommRing B]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] (g : specialCliffordGroup q) :
    specialCliffordGroupBaseChange (baseChangeForm q A) B (specialCliffordGroupBaseChange q A g) =
      (QuadraticMap.IsometryEquiv.ofEq
        (QuadraticForm.baseChangeForm_baseChangeForm q A B).symm).specialCliffordGroupEquiv
        (specialCliffordGroupBaseChange q B g) :=
  Subtype.ext <| Units.ext <| by
    rw [coe_specialCliffordGroupBaseChange, coe_specialCliffordGroupBaseChange,
      QuadraticMap.IsometryEquiv.coe_specialCliffordGroupEquiv_apply,
      coe_specialCliffordGroupBaseChange, baseChangeHom_baseChangeHom]

/-- *Base change of $`\operatorname{Spin}` over {lean}`R` itself is the identity*, up to the
identification of the equal forms {lean}`q` and $`q_R`. -/
theorem normOneSpinGroupBaseChange_self (g : normOneSpinGroup q) :
    normOneSpinGroupBaseChange q R g =
      (QuadraticMap.IsometryEquiv.ofEq
        (QuadraticForm.baseChangeForm_self q).symm).normOneSpinGroupEquiv g :=
  Subtype.ext <| Units.ext <| by
    rw [coe_normOneSpinGroupBaseChange,
      QuadraticMap.IsometryEquiv.coe_normOneSpinGroupEquiv_apply, baseChangeHom_self]

/-- *Base change of $`\operatorname{Spin}` is transitive*: for a tower $`R \to A \to B`,
$`\operatorname{Spin}(q) \to \operatorname{Spin}(q_A) \to \operatorname{Spin}((q_A)_B)` is
$`\operatorname{Spin}(q) \to \operatorname{Spin}(q_B)` followed by the identification of the equal
forms $`q_B` and $`(q_A)_B`. -/
theorem normOneSpinGroupBaseChange_normOneSpinGroupBaseChange (B : Type*) [CommRing B]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] (g : normOneSpinGroup q) :
    normOneSpinGroupBaseChange (baseChangeForm q A) B (normOneSpinGroupBaseChange q A g) =
      (QuadraticMap.IsometryEquiv.ofEq
        (QuadraticForm.baseChangeForm_baseChangeForm q A B).symm).normOneSpinGroupEquiv
        (normOneSpinGroupBaseChange q B g) :=
  Subtype.ext <| Units.ext <| by
    rw [coe_normOneSpinGroupBaseChange, coe_normOneSpinGroupBaseChange,
      QuadraticMap.IsometryEquiv.coe_normOneSpinGroupEquiv_apply,
      coe_normOneSpinGroupBaseChange, baseChangeHom_baseChangeHom]

end CliffordAlgebra
