/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of a finite idele concentrated at one place

Let $`L / K` be an extension of number fields, $`w` a finite place of $`L` and $`\pi` a unit of
$`L_w`. The finite idele $`x_w` of $`L` with component $`\pi` at $`w` and $`1` elsewhere
({name}`IsDedekindDomain.FiniteAdeleRing.unitsOfAdicCompletion`) has norm $`N_{L/K}(x_w)`
({forward}`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion`) concentrated at the place $`u` of
$`K` below $`w`, where its component is the local norm $`N_{L_w/K_u}(\pi)`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion`: the norm $`N_{L/K}(x_w)`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_apply_under`: the component at the
  place below $`w` is $`N_{L_w/K_u}(\pi)`.
* {forward}`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_apply_of_ne`: the component at
  every other place is $`1`.
* {forward}`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_mem_integralAdeles`: for integral
  $`\pi`, $`N_{L/K}(x_w)` is integral.
* {forward}`TauCeti.GlobalNumberFields.valued_finiteAdeleExtension_normUnitsOfAdicCompletion_le`:
  for integral $`\pi`, the component at $`w` of $`N_{L/K}(x_w)`, read in $`\mathbb{A}_{L,f}`, has
  valuation at most that of $`\pi`, because $`\pi` divides $`N_{L_w/K_u}(\pi)`.

## Attribution

Adapted from the source's definition of the uniformizer norm (New.Variety.uniformizerNorm) in
[src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData] of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing AdicCompletionExtension

namespace TauCeti.GlobalNumberFields

variable (K : Type*) {L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The norm $`N_{L/K}(x_w)` of the finite idele $`x_w` of {lean}`L` with component {lean}`π` at the
finite place {lean}`w` and $`1` elsewhere. -/
def normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 L)) (π : (w.adicCompletion L)ˣ) :
    (𝔸ᶠ[K])ˣ :=
  Units.map (finiteAdeleNorm K L) (unitsOfAdicCompletion L w π)

variable {K}

/-- The underlying finite adele of $`N_{L/K}(x_w)` is the finite adele norm of $`x_w`. -/
@[simp]
theorem coe_normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 L))
    (π : (w.adicCompletion L)ˣ) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) =
      finiteAdeleNorm K L (ofAdicCompletion L w (π : w.adicCompletion L)) := by
  rw [normUnitsOfAdicCompletion, Units.coe_map, coe_unitsOfAdicCompletion_apply]

/-- The component of $`N_{L/K}(x_w)` at the place $`u` of {lean}`K` below {lean}`w` is the local
norm $`N_{L_w/K_u}(\pi)`. -/
theorem normUnitsOfAdicCompletion_apply_under (w : HeightOneSpectrum (𝓞 L))
    (π : (w.adicCompletion L)ˣ) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) (w.under (𝓞 K)) =
      Algebra.norm ((w.under (𝓞 K)).adicCompletion K) (π : w.adicCompletion L) := by
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply,
    finprod_eq_single _ ⟨w, inferInstance⟩ fun w' hw' ↦ by
      rw [ofAdicCompletion_apply_of_ne L (fun h ↦ hw' (Subtype.ext h)), map_one],
    ofAdicCompletion_apply_self]

/-- The component of $`N_{L/K}(x_w)` at a place {lean}`u` of {lean}`K` other than the place below
{lean}`w` is $`1`. -/
theorem normUnitsOfAdicCompletion_apply_of_ne {w : HeightOneSpectrum (𝓞 L)}
    {u : HeightOneSpectrum (𝓞 K)} (hu : u ≠ w.under (𝓞 K)) (π : (w.adicCompletion L)ˣ) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) u = 1 := by
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply]
  refine finprod_eq_one_of_forall_eq_one fun w' ↦ ?_
  -- no place above `u` is `w`, since `w` lies over the place below it
  have hw' : w'.val ≠ w := fun h ↦
    hu (HeightOneSpectrum.under_eq_iff_liesOver.2 (h ▸ w'.property)).symm
  rw [ofAdicCompletion_apply_of_ne L hw', map_one]

/-- For integral {lean}`π`, the norm $`N_{L/K}(x_w)` is integral. -/
theorem normUnitsOfAdicCompletion_mem_integralAdeles {w : HeightOneSpectrum (𝓞 L)}
    {π : (w.adicCompletion L)ˣ} (hπ : (π : w.adicCompletion L) ∈ w.adicCompletionIntegers L) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) ∈ integralAdeles (𝓞 K) K := by
  rw [mem_integralAdeles]
  intro u
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply]
  refine finprod_norm_mem_adicCompletionIntegers K L _ u fun w' _ ↦ ?_
  rcases eq_or_ne w' w with rfl | hw'
  · rwa [ofAdicCompletion_apply_self]
  · rw [ofAdicCompletion_apply_of_ne L hw']
    exact one_mem _

/-- For integral {lean}`π`, the component at {lean}`w` of $`N_{L/K}(x_w)`, read in
$`\mathbb{A}_{L,f}`, has valuation at most that of {lean}`π`. -/
theorem valued_finiteAdeleExtension_normUnitsOfAdicCompletion_le {w : HeightOneSpectrum (𝓞 L)}
    {π : (w.adicCompletion L)ˣ} (hπ : (π : w.adicCompletion L) ∈ w.adicCompletionIntegers L) :
    Valued.v (finiteAdeleExtension (𝓞 K) K (𝓞 L) L (normUnitsOfAdicCompletion K w π) w) ≤
      Valued.v (π : w.adicCompletion L) := by
  obtain ⟨t, ht, h⟩ := HeightOneSpectrum.exists_adicCompletionExtension_norm_eq_mul
    (K := K) (w.under (𝓞 K)) w hπ
  rw [finiteAdeleExtension_apply, normUnitsOfAdicCompletion_apply_under, h, map_mul]
  exact mul_le_of_le_one_right' ((HeightOneSpectrum.mem_adicCompletionIntegers ..).1 ht)

end TauCeti.GlobalNumberFields
