/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Frames for a matrix over a CM field, up to a scalar in $`\hat{O}_{\mathbb{Q}}^{\times}`

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles, $`\hat{O}_{\mathbb{Q}}` the integral
finite adeles of $`\mathbb{Q}` and $`n` a finite type. Complex conjugation makes $`\mathbb{A}_f` a
star ring ({name}`NumberField.IsCMField.instStarRingFiniteAdeleRing`), and
$`x^* = \operatorname{star}(x)` is the conjugate transpose of a matrix $`x` over $`\mathbb{A}_f`.
The units $`\hat{O}_{\mathbb{Q}}^{\times}` map to $`\mathbb{A}_f^{\times}` along
$`\mathbb{Q} \subseteq E` ({name}`NumberField.zhatUnitsMap`).

$`x \in \operatorname{GL}_n(\mathbb{A}_f)` is a _frame_ for $`\beta \in M_n(E)` if
$`x^* \beta x = \varepsilon\cdot1` for some $`\varepsilon \in \hat{O}_{\mathbb{Q}}^{\times}`. If
$`c\cdot g\cdot g = \varepsilon'\cdot1` with $`c \in \mathbb{Q}` and
$`\varepsilon' \in \hat{O}_{\mathbb{Q}}^{\times}`, then $`x g` is a frame for $`c \beta`: this is
the composition of twisted similitudes ({name}`Matrix.smul_transpose_map_mul_mul_mul_eq`) from the
form of $`\beta` to the form $`1` and then to $`1`.

The relation with the hermitian spaces with an adelic frame of
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame")}`TauCeti.FramedHermitianSpace`
is in
{module -checked}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.FramedHermitianSpace`.

## Main definitions

* {forward}`TauCeti.IsFrameFor`: frames for a matrix over $`E`.

## Main results

* {forward}`TauCeti.IsFrameFor.exists_algebraMap_star_dotProduct_mulVec`: in the coordinates
  $`x^{-1} a` of a frame $`x` for $`\beta`, the form $`b^H \beta a` is
  $`\varepsilon (x^{-1} b)^H (x^{-1} a)`.
* {forward}`TauCeti.isFrameFor_map_mul_iff`: for $`w \in \operatorname{GL}_n(E)`, $`w x` is a frame
  for $`\beta` exactly when $`x` is a frame for $`w^* \beta w`.
* {forward}`TauCeti.IsFrameFor.mul_of_smul_star_mul_self_eq`: if $`x` is a frame for $`\beta` and
  $`c\cdot g\cdot g = \varepsilon'\cdot1`, then $`x g` is a frame for $`c \beta`;
  {forward}`TauCeti.IsFrameFor.mul` is the case $`c = 1` and {forward}`TauCeti.IsFrameFor.neg` the
  case $`c = -1`, $`g = 1`.

## References

* the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (the
  source's frame predicate IsFrameFor, the source's lemma on frames under conjugation;
  {forward}`TauCeti.IsFrameFor.exists_algebraMap_star_dotProduct_mulVec` follows the computation in
  the source's computation of the polarisation form through the Fourier character, file
  [Lib/Shimura/ThetaModuli/PELThetaTori.lean][PELThetaTori]).

[PELThetaTori]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

variable (E) in
/-- $`x \in \operatorname{GL}_n(\mathbb{A}_f)` is a *frame* for $`\beta \in M_n(E)` if
$`x^* \beta x = \varepsilon\cdot1` for some $`\varepsilon \in \hat{O}_{\mathbb{Q}}^{\times}`. -/
def IsFrameFor (β : Matrix n n E) (x : GL n 𝔸ᶠ[E]) : Prop :=
  ∃ ε : (integralAdeles ℤ ℚ)ˣ, star (x : Matrix n n 𝔸ᶠ[E]) * β.map (algebraMap E 𝔸ᶠ[E]) * x =
    (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1

theorem isFrameFor_iff {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]} :
    IsFrameFor E β x ↔ ∃ ε : (integralAdeles ℤ ℚ)ˣ, star (x : Matrix n n 𝔸ᶠ[E]) *
      β.map (algebraMap E 𝔸ᶠ[E]) * x = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 :=
  Iff.rfl

/-- The identity is a frame for the identity matrix. -/
theorem isFrameFor_one : IsFrameFor E (1 : Matrix n n E) 1 :=
  ⟨1, by simp⟩

/-- *Change of rational basis*: for $`w \in \operatorname{GL}_n(E)` with diagonal image
$`\iota(w) \in \operatorname{GL}_n(\mathbb{A}_f)`, $`\iota(w) x` is a frame for {lean}`β` exactly
when {lean}`x` is a frame for $`w^* \beta w`. -/
theorem isFrameFor_map_mul_iff {β : Matrix n n E} {w : GL n E} {x : GL n 𝔸ᶠ[E]} :
    IsFrameFor E β (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) w * x) ↔
      IsFrameFor E (star (w : Matrix n n E) * β * (w : Matrix n n E)) x := by
  -- the diagonal embedding commutes with conjugation, so `ι(w)* = ι(w*)`
  have hw : star ((w : Matrix n n E).map (algebraMap E 𝔸ᶠ[E])) =
      (star (w : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) :=
    (conjTranspose_map _ fun _ ↦ algebraMap_star_comm _).symm
  simp only [isFrameFor_iff, Units.val_mul, GeneralLinearGroup.val_map_apply,
    star_mul, hw, Matrix.map_mul, Matrix.mul_assoc]

/-- *The form of {lean}`β` in the coordinates of a frame.* If {lean}`x` is a frame for {lean}`β`,
with $`x^* \beta x = \varepsilon\cdot1`, then $`b^H \beta a = \varepsilon (x^{-1} b)^H (x^{-1} a)`
in $`\mathbb{A}_f` for all $`a, b \in E^n`. -/
theorem IsFrameFor.exists_algebraMap_star_dotProduct_mulVec {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]}
    (hx : IsFrameFor E β x) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ a b : n → E,
      algebraMap E 𝔸ᶠ[E] (star b ⬝ᵥ β *ᵥ a) = zhatUnitsMap E ε *
        (star ((↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) ⬝ᵥ
          (↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i)) := by
  obtain ⟨ε, hε⟩ := hx
  refine ⟨ε, fun a b ↦ ?_⟩
  -- `β = ε (x⁻¹)* x⁻¹` over `𝔸_f`, conjugating `x* β x = ε·1` by `x⁻¹`
  have hβ : β.map (algebraMap E 𝔸ᶠ[E]) = (zhatUnitsMap E ε : 𝔸ᶠ[E]) •
      (star ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])) := by
    calc β.map (algebraMap E 𝔸ᶠ[E])
        = star ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
            (star (x : Matrix n n 𝔸ᶠ[E]) * β.map (algebraMap E 𝔸ᶠ[E]) * x) *
              ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
          simp [← Matrix.mul_assoc, ← star_mul]
      _ = _ := by rw [hε, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hstar : algebraMap E 𝔸ᶠ[E] ∘ star b = star fun i ↦ algebraMap E 𝔸ᶠ[E] (b i) :=
    funext fun i ↦ algebraMap_star_comm (b i)
  have hmul : algebraMap E 𝔸ᶠ[E] ∘ (β *ᵥ a) =
      β.map (algebraMap E 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [RingHom.map_dotProduct, hstar, hmul, hβ]
  simp [dotProduct_mulVec, star_mulVec, vecMul_smul, smul_dotProduct, star_eq_conjTranspose]

/-- *Frames under similitudes*: if {lean}`x` is a frame for {lean}`β` and
$`c\cdot g\cdot g = \varepsilon'\cdot1` with $`c \in \mathbb{Q}` and
$`\varepsilon' \in \hat{O}_{\mathbb{Q}}^{\times}`, then $`x g` is a frame for $`c \beta`. -/
theorem IsFrameFor.mul_of_smul_star_mul_self_eq {β : Matrix n n E} {x g : GL n 𝔸ᶠ[E]} {c : ℚ}
    {ε' : (integralAdeles ℤ ℚ)ˣ} (hx : IsFrameFor E β x)
    (hg : algebraMap E 𝔸ᶠ[E] c • (star (g : Matrix n n 𝔸ᶠ[E]) * g) =
      (zhatUnitsMap E ε' : 𝔸ᶠ[E]) • 1) :
    IsFrameFor E ((c : E) • β) (x * g) := by
  obtain ⟨ε, hε⟩ := hx
  refine ⟨ε * ε', ?_⟩
  rw [star_eq_transpose_map_finiteAdeleConj, ← one_smul 𝔸ᶠ[E] (_ * _)] at hε
  rw [star_eq_transpose_map_finiteAdeleConj, ← Matrix.mul_one (Matrix.transpose _)] at hg
  have h := smul_transpose_map_mul_mul_mul_eq _ hε hg
  rw [one_mul] at h
  calc star (↑(x * g) : Matrix n n 𝔸ᶠ[E]) * ((c : E) • β).map (algebraMap E 𝔸ᶠ[E]) * ↑(x * g)
      = algebraMap E 𝔸ᶠ[E] c • ((((x : Matrix n n 𝔸ᶠ[E]) * g).map
          (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]))ᵀ * β.map (algebraMap E 𝔸ᶠ[E]) *
            ((x : Matrix n n 𝔸ᶠ[E]) * g)) := by
        rw [GeneralLinearGroup.coe_mul, star_eq_transpose_map_finiteAdeleConj,
          Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h, map_mul, Units.val_mul]

/-- *Frames are stable under unitary similitudes with factor in $`\hat{O}_{\mathbb{Q}}^{\times}`*:
if {lean}`x` is a frame for {lean}`β` and $`g^* g = \varepsilon'\cdot1` with
$`\varepsilon' \in \hat{O}_{\mathbb{Q}}^{\times}`, then $`x g` is a frame for {lean}`β`. -/
theorem IsFrameFor.mul {β : Matrix n n E} {x g : GL n 𝔸ᶠ[E]} {ε' : (integralAdeles ℤ ℚ)ˣ}
    (hx : IsFrameFor E β x)
    (hg : star (g : Matrix n n 𝔸ᶠ[E]) * g = (zhatUnitsMap E ε' : 𝔸ᶠ[E]) • 1) :
    IsFrameFor E β (x * g) := by
  simpa using hx.mul_of_smul_star_mul_self_eq (c := 1) (by simpa using hg)

/-- A frame for {lean}`β` is a frame for $`-\beta`: if $`x^* \beta x = \varepsilon\cdot1`, then
$`x^* (-\beta) x = (-\varepsilon)\cdot1`. -/
theorem IsFrameFor.neg {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]} (hx : IsFrameFor E β x) :
    IsFrameFor E (-β) x := by
  simpa using hx.mul_of_smul_star_mul_self_eq (c := -1) (g := 1) (ε' := -1) (by simp)

end TauCeti
