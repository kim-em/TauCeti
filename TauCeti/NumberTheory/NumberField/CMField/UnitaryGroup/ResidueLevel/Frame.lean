/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal frames over the integral finite adeles, trivial at given places

Let $`E` be a CM field and {forward_lean}`Ô` its integral finite adeles. If a matrix $`b` over
{forward_lean}`Ô` has an orthonormal frame $`l \in \operatorname{GL}_n(\hat{O})`, so that
$`l^{H} \cdot b \cdot l = 1`, then so does $`l \cdot g` for every integral unitary matrix $`g`. For
a family of finite places $`w_i` with no $`w_i` conjugate to any $`w_j` (so every $`w_i` is split),
the reduction of integral unitary matrices at the distinct $`w_i` is surjective, so $`g` can be
chosen to undo the reductions of $`l`: the frame $`l \cdot g` reduces to $`1` at every $`w_i`. When
$`E` contains a primitive fourth and a primitive seventh root of unity, every hermitian matrix over
{forward_lean}`Ô` with unit determinant has an orthonormal frame, hence one trivial at the $`w_i`.

## Main results

* {forward}`TauCeti.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one`: an
  orthonormal frame over {forward_lean}`Ô` can be corrected to be trivial at the places $`w_i`.
* {forward}`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one`:
  the orthonormal frame over {forward_lean}`Ô` of a unimodular hermitian matrix, trivial at the
  places $`w_i`.

## References

The integral matrix $`l \cdot k'` in the proof of the source's lemma producing a standard space with
a given Gram matrix in [New/UpperBound/Objects/Rows.lean][Rows] of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC), there for the chosen places of the lower theta chain,
here for any family of places.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean

[Rows]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace TauCeti

/-- *Correcting an orthonormal frame at given places.* Let {lean}`w` be a family of finite places of
the CM field {lean}`E`, with no $`w_i` conjugate to any $`w_j` (so every $`w_i` is split). If
$`l^{H} \cdot b \cdot l = 1` for some $`l \in \operatorname{GL}_n(\hat{O})`, then
$`k^{H} \cdot b \cdot k = 1` for some $`k \in \operatorname{GL}_n(\hat{O})` whose reduction is $`1`
at every $`w_i`. -/
theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} {l : GL ι (integralAdeles (𝓞 E) E)}
    (hl : l.valᴴ * b * l.val = 1) {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι w k = 1 := by
  -- The distinct places in the range of `w`; none is conjugate to another.
  let w' : Set.range w → HeightOneSpectrum (𝓞 E) := (↑)
  have hconj' : ∀ i j, (w' i).conjPlace ≠ w' j := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact hconj i j
  -- An integral unitary matrix `a` whose reductions at the `w'` are the inverses of those of `l`.
  obtain ⟨g, hg⟩ := integralAdelicUnitaryGroup.residuePi_surjective Subtype.val_injective hconj'
    (integralGLResiduePi E ι w' l)⁻¹
  obtain ⟨⟨a, hau⟩, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  have ha : integralGLResiduePi E ι w' a = (integralGLResiduePi E ι w' l)⁻¹ := by
    rw [← hg, integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv]
  have hred : integralGLResiduePi E ι w' (l * a) = 1 := by
    rw [map_mul, ha, mul_inv_cancel]
  refine ⟨l * a, ?_, funext fun i ↦ ?_⟩
  · -- `a` is unitary, and `l` is an orthonormal frame of `b`.
    have ha' : a.valᴴ * a.val = 1 := by
      rw [← star_eq_conjTranspose, ← Units.coe_star, ← Units.val_mul,
        Unitary.star_mul_self_of_mem hau, Units.val_one]
    calc (l * a).valᴴ * b * (l * a).val = a.valᴴ * (l.valᴴ * b * l.val) * a.val := by
          rw [Units.val_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hl, Matrix.mul_one, ha']
  · -- The reduction at `wᵢ` is the reduction at the place `wᵢ` of the range.
    have hi := congrFun hred ⟨w i, i, rfl⟩
    rw [integralGLResiduePi_apply, Pi.one_apply] at hi ⊢
    exact hi

end TauCeti

namespace Matrix.IsHermitian

/-- *Orthonormal frames over {forward_lean}`Ô` trivial at given places.* If the CM field {lean}`E`
contains a primitive fourth and a primitive seventh root of unity, every hermitian matrix {lean}`b`
over the integral finite adeles {forward_lean}`Ô` with unit determinant satisfies
$`k^{H} \cdot b \cdot k = 1` for some $`k \in \operatorname{GL}_n(\hat{O})` whose reduction is $`1`
at every place of a family {lean}`w` of finite places, with no $`w_i` conjugate to any $`w_j` (so
every $`w_i` is split). -/
theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hdet : IsUnit b.det)
    {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)} (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι w k = 1 := by
  obtain ⟨l, hl, hlb⟩ := hb.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot h₄ h₇ hdet
  exact TauCeti.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    (l := hl.unit) hlb hconj

end Matrix.IsHermitian
