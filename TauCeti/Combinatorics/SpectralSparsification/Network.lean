/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import Mathlib.Analysis.Matrix.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral approximation of electrical networks

We use {name}`TauCeti.ElectricalNetwork` and its Laplacian from the electrical network library. A
constant reweighting gives an approximation when its factor differs from one by at most the
tolerance
({forward (full := TauCeti.SpectralSparsification.isApprox_reweight_const)}`isApprox_reweight_const`).
{forward}`TauCeti.SpectralSparsification.IsApprox` compares the Laplacians in Mathlib's Loewner
order. Since the quadratic form of a Laplacian is the Dirichlet energy, $`H` is an
$`\varepsilon`-approximation of $`N` exactly when every potential has $`H`-energy between
$`1 - \varepsilon` and $`1 + \varepsilon` times its $`N`-energy
({forward (full := TauCeti.SpectralSparsification.isApprox_iff_dirichletEnergy)}`isApprox_iff_dirichletEnergy`);
this is the form in which approximation is applied to cuts and effective resistances.
-/

public section

open scoped MatrixOrder NNReal

namespace TauCeti.SpectralSparsification

variable {V : Type*}

open scoped Classical in
/-- The network {lean}`H` is an {lean}`ε`-spectral approximation of {lean}`N` when its Laplacian
lies between {lean}`(1 - ε) • N.laplacian` and {lean}`(1 + ε) • N.laplacian` in Loewner order. See
Spielman, _Spectral and Algebraic Graph Theory_, §32.2. -/
def IsApprox [Fintype V] (ε : ℝ) (N H : ElectricalNetwork V) : Prop :=
  (1 - ε) • N.laplacian ≤ H.laplacian ∧ H.laplacian ≤ (1 + ε) • N.laplacian

-- Deliberately not `@[simp]`: simp should preserve `IsApprox` in goals and hypotheses.
/-- Spectral approximation is equivalent to the two Loewner bounds on {lean}`H.laplacian`
relative to {lean}`N.laplacian`. -/
theorem isApprox_iff [Fintype V] [d : DecidableEq V] (ε : ℝ) (N H : ElectricalNetwork V) :
    IsApprox ε N H ↔
      (1 - ε) • N.laplacian ≤ H.laplacian ∧ H.laplacian ≤ (1 + ε) • N.laplacian := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  rw [hd]
  exact Iff.rfl

/-- Scaling all conductances by a constant {lean}`c` gives a spectral approximation of the original
network if {lean}`c` differs from one by at most the tolerance. -/
theorem isApprox_reweight_const [Fintype V] (N : ElectricalNetwork V) {ε : ℝ} {c : ℝ≥0}
    (h : |(c : ℝ) - 1| ≤ ε) : IsApprox ε N (N.reweight fun _ => c) := by
  classical
  rw [isApprox_iff, N.laplacian_reweight_const]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · rw [Matrix.le_iff, ← sub_smul]
    exact N.posSemidef_laplacian.smul (by linarith)
  · rw [Matrix.le_iff, ← sub_smul]
    exact N.posSemidef_laplacian.smul (by linarith)

/-- The network {lean}`H` is an {lean}`ε`-spectral approximation of {lean}`N` exactly when every
potential has {lean}`H`-energy between $`1 - \varepsilon` and $`1 + \varepsilon` times its
{lean}`N`-energy. -/
theorem isApprox_iff_dirichletEnergy [Fintype V] {ε : ℝ} {N H : ElectricalNetwork V} :
    IsApprox ε N H ↔ ∀ f, (1 - ε) * N.dirichletEnergy f ≤ H.dirichletEnergy f ∧
      H.dirichletEnergy f ≤ (1 + ε) * N.dirichletEnergy f := by
  classical
  have hN := N.posSemidef_laplacian.isHermitian
  have hH := H.posSemidef_laplacian.isHermitian
  rw [isApprox_iff, Matrix.le_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (hH.sub (hN.smul (.all _))),
    and_iff_right ((hN.smul (.all _)).sub hH), ← forall_and]
  refine forall_congr' fun f => ?_
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, ElectricalNetwork.dirichletEnergy_eq_dotProduct]

end TauCeti.SpectralSparsification
