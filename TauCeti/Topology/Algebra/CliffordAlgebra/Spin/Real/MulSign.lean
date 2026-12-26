/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.MulSign
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the multiplication by the central signs of $`\operatorname{Spin}(n)`

The multiplication $`\mu : \operatorname{Spin}(n) \times \mathbb{Z}/2 \to \operatorname{Spin}(n)`,
$`(g, \varepsilon) \mapsto g \varepsilon`, by the kernel $`\{1, -1\}` of the double cover
$`\operatorname{Spin}(n) \to \operatorname{SO}(n)` ({name}`CliffordAlgebra.realCliffordSpinMulSign`)
is continuous for the subspace topology of $`\operatorname{Spin}(n)` and the discrete topology of
$`\mathbb{Z}/2` ({forward}`CliffordAlgebra.continuous_realCliffordSpinMulSign`). This is what
extending a principal $`(\operatorname{Spin}(n) \times \mathbb{Z}/2)`-bundle along $`\mu` needs, as
in the twist of a Spin structure by a principal $`\mathbb{Z}/2`-bundle
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Sign")}`TauCeti.SpinStructure.twist`).

## Main results

* {forward}`CliffordAlgebra.continuous_realCliffordSpinMulSign`: the multiplication is continuous.
* {forward}`CliffordAlgebra.isClosedEmbedding_realCliffordSpinMulSign_comp_inr`: the signs
  $`\varepsilon \mapsto \mu (1, \varepsilon)` form a closed embedding
  $`\mathbb{Z}/2 \to \operatorname{Spin}(n)`.
-/

public section

namespace CliffordAlgebra

variable (n : ℕ) [NeZero n]

/-- Multiplication by the central signs is continuous. -/
@[fun_prop]
theorem continuous_realCliffordSpinMulSign : Continuous (realCliffordSpinMulSign n) := by
  have h : Continuous fun g : realCliffordSpinGroupZero n × Multiplicative (ZMod 2) ↦
      g.1 * (realCliffordSpinDoubleCoverZero n).inl g.2 :=
    continuous_fst.mul (continuous_of_discreteTopology.comp continuous_snd)
  exact h.congr fun g ↦ (realCliffordSpinMulSign_apply n g.1 g.2).symm

open Topology in
/-- *The signs are a closed embedding* $`\mathbb{Z}/2 \to \operatorname{Spin}(n)`,
$`\varepsilon \mapsto \mu (1, \varepsilon)`: a continuous injection of a finite discrete group into
a Hausdorff group. -/
theorem isClosedEmbedding_realCliffordSpinMulSign_comp_inr :
    IsClosedEmbedding
      ((realCliffordSpinMulSign n).comp (MonoidHom.inr _ (Multiplicative (ZMod 2)))) := by
  rw [realCliffordSpinMulSign_comp_inr]
  exact continuous_of_discreteTopology.isClosedEmbedding
    (realCliffordSpinDoubleCoverZero n).inl_injective

end CliffordAlgebra
