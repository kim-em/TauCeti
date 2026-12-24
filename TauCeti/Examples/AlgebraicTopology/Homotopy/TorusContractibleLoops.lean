/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Torus.LoopSpace
public import TauCeti.Topology.MappingSpace.FreeLoop

set_option doc.verso true

/-!
# Checks of the cotangent criterion on tori

The cotangent criterion of Barraud–Damian–Humilière–Oancea (Proposition 5.9) asks for a class in the
kernel of the map $`i_{Q^*}` induced by the constant loops $`i_Q : Q \to \mathcal{L}_0Q`. For the
torus $`T^r` = {forward_lean}`Fin r → Circle`, $`i_Q` is a homotopy equivalence, so the criterion
has nothing to detect there. This file checks the three steps of that argument.

* $`\mathcal{L}_0T^r \cong T^r \times \Omega_0T^r`: a contractible free loop in the topological
  group $`T^r` is its value at $`1` times a contractible loop at $`1`
  ({name}`TauCeti.contractibleLoopsGroupHomeomorph`).
* $`\Omega_0T^r` is contractible: through the covering $`\mathbb{R}^r \to T^r` it is the loop space
  of $`\mathbb{R}^r` ({name}`Circle.contractibleSpace_pathComponent_refl_pi`).
* So evaluation at $`1` is a homotopy equivalence $`\mathcal{L}_0T^r \simeq_h T^r` whose homotopy
  inverse is the inclusion $`i_Q` of the constant loops
  ({name}`TauCeti.contractibleLoopsGroupHomotopyEquiv`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9.
-/

open TauCeti

variable (r : ℕ)

/-- `𝓛₀Tʳ ≅ Tʳ × Ω₀Tʳ`. -/
example :
    Nonempty ((Fin r → Circle) × pathComponent (Path.refl (1 : Fin r → Circle)) ≃ₜ
      contractibleLoops (Fin r → Circle)) :=
  ⟨contractibleLoopsGroupHomeomorph (Fin r → Circle)⟩

/-- `Ω₀Tʳ` is contractible. -/
example : ContractibleSpace (pathComponent (Path.refl (1 : Fin r → Circle))) :=
  inferInstance

/-- The constant loops `i_Q : Tʳ → 𝓛₀Tʳ` are a homotopy equivalence, with homotopy inverse the
evaluation at `1`. -/
example :
    ∃ e : ContinuousMap.HomotopyEquiv (Fin r → Circle) (contractibleLoops (Fin r → Circle)),
      ⇑e = constContractibleLoop ∧ ⇑e.symm = basepointContractibleLoop :=
  ⟨(contractibleLoopsGroupHomotopyEquiv (Fin r → Circle)).symm,
    funext contractibleLoopsGroupHomotopyEquiv_symm_apply, funext fun f ↦ by simp⟩
