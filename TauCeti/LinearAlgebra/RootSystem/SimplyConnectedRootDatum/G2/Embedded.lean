/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The positive roots of the pinned $`G_2` datum as reflections of its simple roots

Let $`\alpha` be the short and $`\beta` the long simple root of the pinned simply connected root
datum of type $`G_2`, so that $`\langle \beta, \alpha^\vee \rangle = -3`. With these two roots the
datum is an embedded $`G_2` root pairing in the sense of Mathlib's {name}`RootPairing.EmbeddedG2`,
whose four further positive roots are iterated reflections of $`\alpha` and $`\beta` in each other:

```
α + β = s_β α,    2α + β = s_α (α + β),    3α + β = s_α β,    3α + 2β = s_β (3α + β).
```

This file records these roots with their additive relations, read off from
{name}`RootPairing.EmbeddedG2`, and the reflections relating them.

## Main results

* {forward}`TauCeti.DynkinType.exists_g2_roots`: the roots $`\alpha + \beta`, $`2\alpha + \beta`,
  $`3\alpha + \beta` and $`3\alpha + 2\beta`, written as sums of roots and as reflections of one
  another in the simple roots.

## References

* N. Bourbaki, _Groupes et algèbres de Lie_, Chapitre VI, Planche IX.
-/

public section

namespace TauCeti.DynkinType

/-- *The positive roots of $`G_2` as reflections of the simple roots.* For the short simple root
$`\alpha` and the long simple root $`\beta`, the roots $`\gamma = \alpha + \beta`,
$`\delta = 2\alpha + \beta`, $`\varepsilon = 3\alpha + \beta` and $`\zeta = 3\alpha + 2\beta`
satisfy $`s_{\beta} \gamma = \alpha`, $`s_{\alpha} \delta = \gamma`,
$`s_{\alpha} \varepsilon = \beta` and $`s_{\beta} \zeta = \varepsilon`. -/
theorem exists_g2_roots {ht : G2.Valid} {i j : Fin G2.rank} (hji : G2.cartanMatrix j i = -3) :
    ∃ γ δ ε ζ : Fin G2.numRoots,
      (G2.simplyConnectedRootDatum ht).root γ =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) +
          (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) ∧
      (G2.simplyConnectedRootDatum ht).root δ =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) +
          (G2.simplyConnectedRootDatum ht).root γ ∧
      (G2.simplyConnectedRootDatum ht).root ε =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) +
          (G2.simplyConnectedRootDatum ht).root δ ∧
      (G2.simplyConnectedRootDatum ht).root ζ =
        (G2.simplyConnectedRootDatum ht).root δ + (G2.simplyConnectedRootDatum ht).root γ ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht j) γ =
        G2.simpleIndex ht i ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht i) δ = γ ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht i) ε =
        G2.simpleIndex ht j ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht j) ζ = ε := by
  have := G2.isReduced_simplyConnectedRootDatum ht
  -- The pinned datum is an embedded `G₂` with short root `α_i` and long root `α_j`.
  let _ : (G2.simplyConnectedRootDatum ht).EmbeddedG2 :=
    { long := G2.simpleIndex ht j
      short := G2.simpleIndex ht i
      pairingIn_long_short := by rw [pairingIn_simpleIndex, hji] }
  exact ⟨_, _, _, _, RootPairing.EmbeddedG2.shortAddLongRoot_eq _,
    RootPairing.EmbeddedG2.twoShortAddLongRoot_eq_shortRoot_add _,
    RootPairing.EmbeddedG2.threeShortAddLongRoot_eq_shortRoot_add _,
    RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq_twoShortAddLongRoot_add _,
    RootPairing.reflectionPerm_self _ _ _, RootPairing.reflectionPerm_self _ _ _,
    RootPairing.reflectionPerm_self _ _ _, RootPairing.reflectionPerm_self _ _ _⟩

end TauCeti.DynkinType
