/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalars and products of bounded operators on {name}`lp`

For bounded operators on $`\operatorname{lp}(E, p)`, multiplication is composition, and scalars pass
through it: $`a \cdot c \cdot b = c \cdot (a \cdot b)` and
$`c \cdot a \cdot b = c \cdot (a \cdot b)`. Mathlib obtains the corresponding {name}`SMulCommClass`
and {name}`IsScalarTower` instances from the algebra structure on the space of continuous
$`\Bbbk`-linear maps from $`F` to itself ({name}`ContinuousLinearMap`), which is stated over the
normed additive group structure of $`F`. When the space is written as $`\operatorname{lp}(E, p)`
itself, its additive structure is elaborated through {name}`AddSubmonoidClass` instead. The two are
definitionally equal but not at instance transparency, so instance search does not find the generic
instances and lemmas such as {name}`mul_smul_comm` and {name}`smul_mul_assoc` fail to apply. This
file records the two instances directly, from {name}`ContinuousLinearMap.comp_smul` and
{name}`ContinuousLinearMap.smul_comp`.

## Main statements

* {forward}`lp.smulCommClass_continuousLinearMap`: $`a \cdot c \cdot b = c \cdot (a \cdot b)` for
  operators on $`\operatorname{lp}(E, p)`.
* {forward}`lp.isScalarTower_continuousLinearMap`: $`c \cdot a \cdot b = c \cdot (a \cdot b)` for
  operators on $`\operatorname{lp}(E, p)`.
-/

public section

open scoped ENNReal

namespace lp

variable {𝕜 α : Type*} {E : α → Type*} {p : ℝ≥0∞} [NormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [Fact (1 ≤ p)]

/-- Scalars commute with multiplication of bounded operators on {lean}`lp E p`:
$`a \cdot c \cdot b = c \cdot (a \cdot b)`. -/
instance smulCommClass_continuousLinearMap :
    SMulCommClass 𝕜 (lp E p →L[𝕜] lp E p) (lp E p →L[𝕜] lp E p) :=
  ⟨fun c a b ↦ (a.comp_smul c b).symm⟩

/-- Scalars associate with multiplication of bounded operators on {lean}`lp E p`:
$`c \cdot a \cdot b = c \cdot (a \cdot b)`. -/
instance isScalarTower_continuousLinearMap :
    IsScalarTower 𝕜 (lp E p →L[𝕜] lp E p) (lp E p →L[𝕜] lp E p) :=
  ⟨fun c a b ↦ ContinuousLinearMap.smul_comp c a b⟩

end lp
