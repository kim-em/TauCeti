/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic

set_option doc.verso true

/-!
# Transfer through the projection of a point lattice

An upper bound on the intersection of a finite adelic point lattice with a summand controls the
image of the reference lattice under a map on that summand. This uses self-duality of the ambient
lattices: test the proposed image against the target lattice and pull the test vector back through
the adjoints ({name}`TauCeti.FramedHermitianSpace.exists_isAdjointPair_finiteForm`). Only the
ambient self-duality is needed, not double duality on the projected lattices. We write $`\Lambda_x`
for {name}`TauCeti.FramedHermitianSpace.finiteLattice` of $`V` at $`x` and $`\Lambda'_y` for
{name}`TauCeti.FramedHermitianSpace.finiteLattice` of $`V'` at $`y`.

## Provenance

* The lower-bound step of
  [New.Grading.smul\_latticeMinus\_le\_of\_map\_latticePlus][Sandwich-144] in
  [grh/src/New/UpperBound/Seesaw/Sandwich.lean][Sandwich] of the grh-lean project
  (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0), the
  shortening of a string.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50923](https://github.com/TauCetiProject/TauCeti/pull/50923).

[Sandwich]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Sandwich.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Sandwich-144]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Sandwich.lean#L144
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

local notation "A" => 𝔸ᶠ[E]
local notation "O" => FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- Let {lean}`W` be a summand whose complement {lean}`Q` is orthogonal to it for the finite form,
and $`p` the projection onto {lean}`W` along {lean}`Q`. If {lean}`a` times the intersection of
$`\Lambda_x` with {lean}`W` lies in $`\Lambda_{x_0}`, and {lean}`b` times the image of $`\Lambda_x`
under $`f \circ p` lies in $`\Lambda'_y`, then {lean}`star a * b` times the image of
$`\Lambda_{x_0}` under $`f \circ p` lies in $`\Lambda'_y`. No containment of all of $`\Lambda_x` in
$`\Lambda_{x_0}` is required. -/
theorem smul_map_projection_finiteLattice_le_of_smul_inf_le (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E t) {W Q : Submodule A (ι → A)} (h : IsCompl W Q)
    (hQ : Q ≤ W.orthogonalBilin V.finiteForm) (f : (ι → A) →ₗ[A] (κ → A))
    (x x₀ : finiteAdelicUnitaryGroup E ι) (y : finiteAdelicUnitaryGroup E κ) {a b : A}
    (hbound : a • (V.finiteLattice x ⊓ W.restrictScalars O) ≤ V.finiteLattice x₀)
    (himage : b • (V.finiteLattice x).map ((f ∘ₗ W.projection Q h).restrictScalars O) ≤
      V'.finiteLattice y) :
    (star a * b) • (V.finiteLattice x₀).map ((f ∘ₗ W.projection Q h).restrictScalars O) ≤
      V'.finiteLattice y := by
  obtain ⟨g, hg⟩ := V.exists_isAdjointPair_finiteForm V' f
  let p := W.projection Q h
  have hpair (v : ι → A) (z : κ → A) : V.finiteForm (p (g z)) v = V'.finiteForm z (f (p v)) := by
    calc
      V.finiteForm (p (g z)) v = V.finiteForm (p (g z)) (p v) :=
        (V.finiteForm.apply_projection_of_le_orthogonalBilin h hQ
          (W.projection_apply_mem h _) _).symm
      _ = V.finiteForm (g z) (p v) := by
        apply star_injective
        simpa only [V.star_finiteForm] using
          V.finiteForm.apply_projection_of_le_orthogonalBilin h hQ (W.projection_apply_mem h _)
            (g z)
      _ = _ := (hg _ _).symm
  intro u hu
  obtain ⟨_, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  rw [V'.mem_finiteLattice_iff_finiteForm]
  intro z hz
  -- Pull `z` back through the adjoints and use the bound on the intersection.
  have htest (r : A) (w : ι → A) :
      V.finiteForm (star r • p (g z)) w = V'.finiteForm z (r • f (p w)) := by
    simp only [map_smulₛₗ, starRingEnd_apply, star_star, LinearMap.smul_apply, RingHom.id_apply,
      hpair]
  have hzₓ : star b • p (g z) ∈ V.finiteLattice x := by
    rw [V.mem_finiteLattice_iff_finiteForm]
    intro w hw
    rw [← V.star_finiteForm, star_mem_integralAdeles_iff, htest]
    exact V'.finiteForm_mem_integralAdeles y hz
      (himage (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_map_of_mem hw)))
  have hz₀ : a • star b • p (g z) ∈ V.finiteLattice x₀ :=
    hbound (Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.mem_inf.mpr ⟨hzₓ, W.smul_mem _ (W.projection_apply_mem h _)⟩))
  have hs : star (star a * b) = a * star b := by simp [star_mul, mul_comm]
  rw [smul_smul, ← hs] at hz₀
  simpa only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, htest] using
    V.finiteForm_mem_integralAdeles x₀ hz₀ hv

/-- Let {lean}`W` be a summand whose complement {lean}`Q` is orthogonal to it for the finite form,
and $`p` the projection onto {lean}`W` along {lean}`Q`. If $`q^k` times the intersection of
$`\Lambda_x` with {lean}`W` lies in $`\Lambda_{x_0}`, the image of $`\Lambda_{x_0}` under
$`f \circ p` contains $`c \cdot L` for a unit {lean}`c`, and {lean}`star q * c⁻¹` times the image of
$`\Lambda_x` under $`f \circ p` lies in $`\Lambda'_y`, then
$`\operatorname{star}(q)^{k + 1} \cdot L \le \Lambda'_y`.

This is one step of the string-lattice bound, where {lean}`L` is the intersection of the next
reference lattice with its string summand. -/
theorem star_pow_smul_le_finiteLattice_of_map_projection (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E t) {W Q : Submodule A (ι → A)} (h : IsCompl W Q)
    (hQ : Q ≤ W.orthogonalBilin V.finiteForm) (f : (ι → A) →ₗ[A] (κ → A))
    (x x₀ : finiteAdelicUnitaryGroup E ι) (y : finiteAdelicUnitaryGroup E κ)
    (L : Submodule O (κ → A)) (q : A) (c : Aˣ) (k : ℕ)
    (hbound : q ^ k • (V.finiteLattice x ⊓ W.restrictScalars O) ≤ V.finiteLattice x₀)
    (href : (c : A) • L ≤ (V.finiteLattice x₀).map ((f ∘ₗ W.projection Q h).restrictScalars O))
    (hmove : (star q * (↑c⁻¹ : A)) •
      (V.finiteLattice x).map ((f ∘ₗ W.projection Q h).restrictScalars O) ≤ V'.finiteLattice y) :
    star q ^ (k + 1) • L ≤ V'.finiteLattice y := by
  have htransfer :=
    V.smul_map_projection_finiteLattice_le_of_smul_inf_le V' h hQ f x x₀ y hbound hmove
  have hscaled := (smul_le_smul_left (star (q ^ k) * (star q * (↑c⁻¹ : A))) href).trans htransfer
  have hscalar : star (q ^ k) * (star q * (↑c⁻¹ : A)) * c = star q ^ (k + 1) := by
    simp [star_pow, pow_succ, mul_assoc]
  rwa [smul_smul, hscalar] at hscaled

end TauCeti.FramedHermitianSpace
