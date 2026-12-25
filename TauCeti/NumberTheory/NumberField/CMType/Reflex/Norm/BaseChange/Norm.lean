/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.Norm
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm on $`R`-points through the norm to the reflex field

Let $`\Phi` be a CM type on a number field $`E` with reflex field $`E^*`, and
$`k \subseteq \mathbb{C}` a subfield of finite degree containing $`E^*`. Milne's type-norm identity
(a), $`N_{k,\Phi} = N_{\Phi} \circ \operatorname{Nm}_{k/E^*}` with $`N_{\Phi} = N_{E^*,\Phi}`
(Milne, _Complex Multiplication_, Proposition 1.23), holds on rational points by
{name}`TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`. This file proves it on $`R`-points for
every commutative $`\mathbb{Q}`-algebra $`R`:

$`N_{k,\Phi}(a) = N_{\Phi}(\operatorname{Nm}_{k \otimes_{\mathbb{Q}} R / E^* \otimes_{\mathbb{Q}} R}(a))`,
for $`a \in k \otimes_{\mathbb{Q}} R`,

where $`k \otimes_{\mathbb{Q}} R` is an $`E^* \otimes_{\mathbb{Q}} R`-algebra through the inclusion
$`E^* \subseteq k` ({name}`TauCeti.baseChangeTensorAlgebra`). If $`V` is the representation of $`E`
over $`E^*` with the type trace, then $`k \otimes_{E^*} V` is one over $`k`
({name}`TauCeti.CMType.trace_baseChangeModule_eq_typeTrace`), and
{name}`TauCeti.smulDetBaseChange_baseChange` compares the determinants on them after base change to
$`R`.

## Main results

* {forward}`TauCeti.CMType.reflexNormBaseChange_apply_eq_reflexNormBaseChange_norm`: identity (a) on
  $`R`-points.

## References

* J. S. Milne, _Complex Multiplication_, §1, Proposition 1.23, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

-- `TauCeti.baseChangeModule` would also give a second `ℚ`-module structure on `k ⊗_{E*} V`; at low
-- priority, `ℚ` acts through `k`.
attribute [local instance 100] baseChangeModule
attribute [local instance] smulCommClass_baseChangeModule isScalarTower_baseChangeModule

/-- *The reflex norm on {lean}`R`-points through the norm to the reflex field.* For a subfield
$`k \subseteq \mathbb{C}` of finite degree containing the reflex field $`E^*`, a commutative
$`\mathbb{Q}`-algebra {lean}`R` and $`a \in k \otimes_{\mathbb{Q}} R`,
$`N_{k,\Phi}(a) = N_{\Phi}(\operatorname{Nm}_{k \otimes_{\mathbb{Q}} R / E^* \otimes_{\mathbb{Q}} R}(a))`,
where $`N_{\Phi} = N_{E^*,\Phi}` (Milne, _Complex Multiplication_, Proposition 1.23). On
$`R = \mathbb{Q}` this is {name}`TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`. -/
theorem reflexNormBaseChange_apply_eq_reflexNormBaseChange_norm (Φ : CMType E)
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    letI := (IntermediateField.inclusion hk).toRingHom.toAlgebra
    letI := baseChangeTensorAlgebra ℚ Φ.reflexField k R
    Φ.reflexNormBaseChange hk R a =
      Φ.reflexNormBaseChange le_rfl R (Algebra.norm (Φ.reflexField ⊗[ℚ] R) a) := by
  let := (IntermediateField.inclusion hk).toRingHom.toAlgebra
  let := baseChangeTensorAlgebra ℚ Φ.reflexField k R
  have : Module.Finite Φ.reflexField k := .of_restrictScalars_finite ℚ Φ.reflexField k
  have : FiniteDimensional ℚ Φ.reflexField :=
    .of_injective (IsScalarTower.toAlgHom ℚ Φ.reflexField k).toLinearMap
      (IntermediateField.inclusion hk).injective
  -- The representation `V` of `E` over `E*` with the type trace, and its base change to `k`.
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet le_rfl
  have : Module.Finite E V := hfin.2 inferInstance
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R (k ⊗[Φ.reflexField] V)
      (Φ.trace_baseChangeModule_eq_typeTrace hk hV),
    reflexNormBaseChange_eq_smulDetBaseChange Φ le_rfl R V hV, smulDetBaseChange_baseChange]

end TauCeti.CMType
