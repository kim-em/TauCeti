/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# The spherical subgroup at a split place and principal levels

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` its finite adelic unitary group and $`w` a
split finite place, $`\operatorname{conj}(w) \ne w`. The spherical subgroup
$`K_w = \iota_w(\operatorname{GL}_n(\mathcal{O}_w))`
({name}`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup`) consists of the elements of $`K_0`
supported on $`\{w, \operatorname{conj}(w)\}`, so it lies in the principal level $`K(\mathfrak{N})`
({name}`TauCeti.principalUnitaryLevel`) of every ideal $`\mathfrak{N}` of $`\mathcal{O} E` contained
in neither $`w` nor $`\operatorname{conj}(w)`.

## Main results

* {forward}`TauCeti.sphericalSubgroup_le_principalUnitaryLevel`: $`K_w \le K(\mathfrak{N})` when
  $`\mathfrak{N} \not\subseteq w` and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)`.

## Attribution

Adapted from the source's lemma on membership of the level space at a conjugate split place in
[src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- *The spherical subgroup at a split place lies in the principal level* of every ideal {lean}`𝔑`
contained in neither {lean}`w` nor $`\operatorname{conj}(w)`. -/
theorem sphericalSubgroup_le_principalUnitaryLevel {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) :
    sphericalSubgroup E ι w hw ≤ principalUnitaryLevel E ι 𝔑 := by
  rw [sphericalSubgroup_eq]
  refine inf_supportedOn_le_principalUnitaryLevel fun v hv ↦ ?_
  rcases hv with rfl | hv
  · exact h𝔑
  · rwa [Set.mem_singleton_iff.1 hv]

end TauCeti
