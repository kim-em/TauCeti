/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.GenusOne

set_option doc.verso true

/-!
# The $`p`-adic level groups of $`\operatorname{GL}_2(\mathbb{Z}_p)` on
$`\operatorname{SL}(2, \mathbb{Z})`

These examples specialize the genus-one comparison to $`R = \mathbb{Z}_p` and reduction modulo
$`p^m`: inside $`\operatorname{GL}_2(\mathbb{Z}_p) = \operatorname{GSp}_2(\mathbb{Z}_p)`, which
contains $`\operatorname{SL}(2, \mathbb{Z})`, Scholze's level groups meet
$`\operatorname{SL}(2, \mathbb{Z})` in Mathlib's congruence subgroups of level $`p^m`:

```
Γ(pᵐ) ∩ SL(2, ℤ) = Γ(pᵐ),    Γ₁(pᵐ) ∩ SL(2, ℤ) = Γ₁(pᵐ),    Γ₀(pᵐ) ∩ SL(2, ℤ) = Γ₀(pᵐ).
```

The upper unipotent $`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` lies in $`\Gamma_1(p^m)` at
every depth, but not in $`\Gamma(p)`.
-/

open TauCeti MatrixGroups

variable {p : ℕ} [Fact p.Prime] (m : ℕ)

/-- `SL(2, ℤ)` is a subgroup of `GL₂(ℤ_p)`. -/
example : Function.Injective (GSp.ofSL2Z (Fin 1) ℤ_[p]) :=
  GSp.ofSL2Z_injective

example : GSp.Gamma (Fin 1) (PadicInt.toZModPow (p := p) m) ⊓ (GSp.ofSL2Z (Fin 1) ℤ_[p]).range =
    (CongruenceSubgroup.Gamma (p ^ m)).map (GSp.ofSL2Z (Fin 1) ℤ_[p]) := by
  rw [← GSp.comap_ofSL2Z_Gamma (l := Fin 1) (PadicInt.toZModPow m),
    Subgroup.map_comap_eq, inf_comm]

example : GSp.Gamma1 (Fin 1) (PadicInt.toZModPow (p := p) m) ⊓ (GSp.ofSL2Z (Fin 1) ℤ_[p]).range =
    (CongruenceSubgroup.Gamma1 (p ^ m)).map (GSp.ofSL2Z (Fin 1) ℤ_[p]) := by
  rw [← GSp.comap_ofSL2Z_Gamma1 (l := Fin 1) (PadicInt.toZModPow m),
    Subgroup.map_comap_eq, inf_comm]

example : GSp.Gamma0 (Fin 1) (PadicInt.toZModPow (p := p) m) ⊓ (GSp.ofSL2Z (Fin 1) ℤ_[p]).range =
    (CongruenceSubgroup.Gamma0 (p ^ m)).map (GSp.ofSL2Z (Fin 1) ℤ_[p]) := by
  rw [← GSp.comap_ofSL2Z_Gamma0 (l := Fin 1) (PadicInt.toZModPow m),
    Subgroup.map_comap_eq, inf_comm]

/-- The upper unipotent `T = (1 1; 0 1)` lies in `Γ₁(pᵐ)` for every `m`. -/
example : GSp.ofSL2Z (Fin 1) ℤ_[p] ModularGroup.T ∈
    GSp.Gamma1 (Fin 1) (PadicInt.toZModPow (p := p) m) := by
  rw [GSp.ofSL2Z_mem_Gamma1_iff, CongruenceSubgroup.Gamma1_mem]
  simp [ModularGroup.T]

/-- The upper unipotent `T = (1 1; 0 1)` does not lie in `Γ(p)`. -/
example : GSp.ofSL2Z (Fin 1) ℤ_[p] ModularGroup.T ∉
    GSp.Gamma (Fin 1) (PadicInt.toZModPow (p := p) 1) := by
  rw [GSp.ofSL2Z_mem_Gamma_iff, CongruenceSubgroup.Gamma_mem]
  have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  simp [ModularGroup.T]
