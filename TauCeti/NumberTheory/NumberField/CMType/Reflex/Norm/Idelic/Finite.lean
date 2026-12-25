/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm on finite ideles

Let $`\Phi` be a CM type on a number field $`E` and $`k \subseteq \mathbb{C}` a number field
containing the reflex field. The reflex norm on $`R`-points
$`N_{k,\Phi} : (k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times`
({name}`TauCeti.CMType.reflexNormUnits`) with $`R = \mathbb{A}_{\mathbb{Q},f}` the finite adeles of
$`\mathbb{Q}` gives the reflex norm on finite ideles $`\mathbb{A}_{k,f}^x \to \mathbb{A}_{E,f}^x`,
through the base change of finite adeles
$`\mathbb{A}_{\mathbb{Q},f} \otimes_{\mathbb{Q}} L \simeq \mathbb{A}_{L,f}`
({name}`TauCeti.GlobalNumberFields.finiteAdeleBaseChangeAlgEquiv`), with its tensor factors swapped
by {name}`AlgEquiv.ofCommRight`, for $`L = k` and $`L = E`. This is the form of the reflex norm used
in the reciprocity laws of complex multiplication (Milne, _Complex Multiplication_, §1, p.16). On
the principal finite ideles $`k^x \subseteq \mathbb{A}_{k,f}^x` it is the reflex norm
$`N_{k,\Phi} : k \to E` on rational points.

## Main definitions

* {forward}`TauCeti.CMType.finiteIdelicReflexNorm` Φ hk: the reflex norm the monoid homomorphism
  $`\mathbb{A}_{k,f}^\times \to \mathbb{A}_{E,f}^\times`.

## Main results

* {forward}`TauCeti.CMType.coe_finiteIdelicReflexNorm_apply`: it is the reflex norm on
  $`\mathbb{A}_{\mathbb{Q},f}`-points, transported by the base change of finite adeles.
* {forward}`TauCeti.CMType.finiteIdelicReflexNorm_algebraMap`: on a principal finite idele
  $`a \in k^x` it is the principal finite idele $`N_{k,\Phi}(a) \in E^x`.
* {forward}`TauCeti.CMType.continuous_finiteIdelicReflexNorm`: it is continuous.

## References

* J. S. Milne, _Complex Multiplication_, §1, p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct FiniteAdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The reflex norm on finite ideles* $`\mathbb{A}_{k,f}^x \to \mathbb{A}_{E,f}^x` of a CM type
{lean}`Φ` on {lean}`E`, for a number field $`k \subseteq \mathbb{C}` containing the reflex field:
the reflex norm $`N_{k,\Phi}` on $`\mathbb{A}_{\mathbb{Q},f}`-points, transported
({name}`TauCeti.CMType.reflexNormUnitsCongr`) by
$`k \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q},f} \simeq \mathbb{A}_{k,f}` and
$`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q},f} \simeq \mathbb{A}_{E,f}`. -/
def finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (FiniteAdeleRing (𝓞 k) k)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
  Φ.reflexNormUnitsCongr hk
    ((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k))
    ((finiteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ E))

/-- The reflex norm on finite ideles is the reflex norm on $`\mathbb{A}_{\mathbb{Q},f}`-points,
transported by the base change of finite adeles. -/
theorem coe_finiteIdelicReflexNorm_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (Φ.finiteIdelicReflexNorm hk a : FiniteAdeleRing (𝓞 E) E) =
      (finiteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (FiniteAdeleRing (𝓞 ℚ) ℚ)
          (((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) :=
  coe_reflexNormUnitsCongr_apply ..

/-- *The reflex norm on principal finite ideles.* For $`a \in k^x`, the reflex norm of the
principal finite idele {lean}`a` is the principal finite idele $`N_{k,\Phi}(a)`. -/
@[simp]
theorem finiteIdelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.finiteIdelicReflexNorm hk
        (Units.map (algebraMap k (FiniteAdeleRing (𝓞 k) k) : k →* FiniteAdeleRing (𝓞 k) k) a) :
        FiniteAdeleRing (𝓞 E) E) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (Φ.reflexNorm hk a) :=
  reflexNormUnitsCongr_algebraMap ..

/-- *Continuity of the reflex norm on finite ideles.* The reflex norm
$`\mathbb{A}_{k,f}^x \to \mathbb{A}_{E,f}^x` is continuous for the topologies of the finite idele
groups. -/
theorem continuous_finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    Continuous (Φ.finiteIdelicReflexNorm hk) := by
  let A := FiniteAdeleRing (𝓞 ℚ) ℚ
  let : TopologicalSpace (A ⊗[ℚ] k) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] k) := ⟨rfl⟩
  let : TopologicalSpace (A ⊗[ℚ] E) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] E) := ⟨rfl⟩
  convert Φ.continuous_units_map_reflexNormBaseChange hk A (finiteAdeleBaseChangeEquiv ℚ k)
    (finiteAdeleBaseChangeEquiv_one_tmul ℚ k) (finiteAdeleBaseChangeEquiv ℚ E)
    (finiteAdeleBaseChangeEquiv_one_tmul ℚ E) using 1
  ext
  simp [A, coe_finiteIdelicReflexNorm_apply]

end CMType

end TauCeti
