/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite families of test functions

A finite family $`\psi : \kappa \to \mathcal{D}^n(\Omega, F)` of test functions on $`\Omega` defines
the map $`x \mapsto (\psi_i(x))_i` with values in $`\kappa \to F`. It is $`C^n`
({forward}`TestFunction.contDiff_pi`) and its topological support lies in $`\Omega`
({forward}`TestFunction.tsupport_pi_subset`).
-/

public section

open TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- The map $`x \mapsto (\psi_i(x))_i` of a finite family of $`C^n` test functions is $`C^n`. -/
theorem contDiff_pi [Fintype κ] (ψ : κ → 𝓓^{n}(Ω, F)) : ContDiff ℝ n fun x i => ψ i x :=
  _root_.contDiff_pi.2 fun i => (ψ i).contDiff

/-- The map $`x \mapsto (\psi_i(x))_i` of a finite family of test functions on {lean}`Ω` has
topological support in {lean}`Ω`. -/
theorem tsupport_pi_subset [Finite κ] (ψ : κ → 𝓓^{n}(Ω, F)) :
    tsupport (fun x i => ψ i x) ⊆ Ω :=
  (TauCeti.tsupport_pi _).trans_subset (Set.iUnion_subset fun i => (ψ i).tsupport_subset)

end TestFunction
