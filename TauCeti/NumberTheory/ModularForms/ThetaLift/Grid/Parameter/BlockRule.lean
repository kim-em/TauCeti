/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# The block rule along the steps of the theta-lift grids

Each step of a grid inserts one centre of
$`\operatorname{thetaGridCenterSystem}(k, \kappa, g, m, t, \mathrm{enlarged})`
({name}`TauCeti.ThetaLift.gridBlocks_succ_left`, {name}`TauCeti.ThetaLift.gridBlocks_succ_right`),
and the doubled parameters of the nodes are the parameters $`\lambda_B` with the grid signature
({name}`TauCeti.ThetaLift.isParam_gridSign_gridParam`). So along a step $`(i, j) \to (i, j + 1)` the
parameters at the two ends, and along a step $`(i, j) \to (i + 1, j)` their negations, satisfy the
block rule {name}`TauCeti.DiscreteSeries.IsBlockRule` for every gap $`\mathrm{gap} \le 2 g`, the gap
of every node ({name}`TauCeti.ThetaLift.hasGap_gridSign_gridParam`). Throughout, $`t` and
$`k - 1 + m` are odd, $`t < 2 g`, $`0 < k` and $`k \le k / 2 + \kappa + 2 g`:

Write $`p(i, j) = \operatorname{gridParam}(\mathrm{enlarged}, k, \kappa, g, m, t, o, i, j)`. This is
$`g(i, j)` in the ordinary grid and $`\operatorname{gTilde}(i, j)` in the enlarged grid, where the
space of the node has the doubled parameter $`-\operatorname{gTilde}(i, j)`.

* The step $`(i, j) \to (i, j + 1)` with offset $`o`, for $`i \le m`, $`o + j < m` and $`o` even or
  $`i = 0`, inserts the down centre $`-\kappa_{o+j+1}`. Then $`p(i, j)` and $`p(i, j + 1)` satisfy
  the block rule for the weights $`\lfloor N/2\rfloor - \kappa_{o+j+1}`
  ({forward}`TauCeti.ThetaLift.isBlockRule_gridParam_succ_right`). In the enlarged grid these are
  $`\operatorname{gTilde}`, the negated parameters of the spaces.
* The step $`(i, j) \to (i + 1, j)` with even offset $`o`, for $`i < m` and $`o + j \le m`, inserts
  the up centre $`\kappa_{i+1}`. Then $`-p(i, j)` and $`-p(i + 1, j)` satisfy the block rule for the
  weights $`\lceil N/2\rceil - \kappa_{i+1}`
  ({forward}`TauCeti.ThetaLift.isBlockRule_neg_gridParam_succ_left`). In the enlarged grid these are
  $`-\operatorname{gTilde}`, the parameters of the spaces themselves.

Here $`N` is the rank of each node and $`\kappa_a = \kappa + (2 a + 1) g`. For
$`\mathrm{enlarged} = \mathrm{true}`, under these oddness assumptions, the ranks are even, so the
weights agree with $`\lceil N/2\rceil - \kappa_{o+j+1}`, resp. $`\lfloor N/2\rfloor - \kappa_{i+1}`,
and these are the correspondences of the enlarged grid.

## Main results

* {forward}`TauCeti.ThetaLift.isBlockRule_gridParam_succ_right`,
  {forward}`TauCeti.ThetaLift.isBlockRule_neg_gridParam_succ_left`: the block rule along the steps.

## Provenance

the source's parameter correspondence lemma for the step $`(i, j) \to (i, j + 1)` and the source's
parameter correspondence lemma for the step $`(i, j) \to (i + 1, j)` in
[New/UpperBound/Objects/Parameters.lean][params] of grh-lean (Apache 2.0, Copyright 2026 Anthropic
PBC). There the gap is $`500 (N + N')^3`, bounded by the separation through the sizes of admissible
data, and the correspondence is stated at every infinite place; here the gap is any
$`\mathrm{gap} \le 2 g`, the gap of main's
{name (full := TauCeti.ThetaLift.hasGap_gridSign_gridParam)}`hasGap_gridSign_gridParam`.

[params]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Parameters.lean
-/

public section

open TauCeti.DiscreteSeries TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

variable {enlarged : Bool} {k κ g m t o i j gap : ℕ}

/-- *The block rule along a step $`(i, j) \to (i, j + 1)`.* For odd {lean}`t` and $`k - 1 + m`,
$`t < 2 g`, $`0 < k`, $`k \le k / 2 + \kappa + 2 g`, $`i \le m`, $`o + j < m`, and {lean}`o` even or
$`i = 0`, the doubled parameters of the nodes $`(i, j)` and $`(i, j + 1)` with offset {lean}`o`
satisfy the block rule with the grid signatures, every gap $`\mathrm{gap} \le 2 g`, and the weights
$`\lfloor N/2\rfloor - \kappa_{o+j+1}` of the two nodes. -/
theorem isBlockRule_gridParam_succ_right (ht : Odd t) (htg : t < 2 * g)
    (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k) (hr : Odd (k - 1 + m)) (hi : i ≤ m)
    (hj : o + j < m) (hoi : Even o ∨ i = 0) (hgap : gap ≤ 2 * g) :
    IsBlockRule gap (gridSign k o) (gridSign k o)
      (-((κ : ℤ) + (2 * ((o + j : ℕ) : ℤ) + 3) * g) +
        (Fintype.card (GridIndex enlarged (k - 1 + m) t i j) / 2 : ℕ))
      (-((κ : ℤ) + (2 * ((o + j : ℕ) : ℤ) + 3) * g) +
        (Fintype.card (GridIndex enlarged (k - 1 + m) t i (j + 1)) / 2 : ℕ))
      (gridParam enlarged k κ g m t o i j) (gridParam enlarged k κ g m t o i (j + 1)) := by
  have hl := isParam_gridSign_gridParam (enlarged := enlarged) htg hk hk₀ (fun _ ↦ hr) hi hj.le
    hoi
  have hl' := isParam_gridSign_gridParam (enlarged := enlarged) (j := j + 1) htg hk hk₀
    (fun _ ↦ hr) hi hj hoi
  rw [gridBlocks_succ_right hj] at hl'
  have h := hl.isBlockRule_insert (isSeparated_thetaGridCenterSystem ht htg hr hk)
    (by simp) (thetaGridCenterSystem_kind_inr _) le_rfl hl'
  rw [thetaGridCenterSystem_center_inr] at h
  -- the gap comes from that of each node, which is larger than the separation
  exact { h with toIsValidParams :=
    ⟨(hl.hasGap_thetaGridCenterSystem ht htg hr hk).mono hgap,
      (hl'.hasGap_thetaGridCenterSystem ht htg hr hk).mono hgap⟩ }

/-- *The block rule along a step $`(i, j) \to (i + 1, j)`.* For odd {lean}`t` and $`k - 1 + m`,
$`t < 2 g`, $`0 < k`, $`k \le k / 2 + \kappa + 2 g`, $`i < m`, {lean}`o` even and $`o + j \le m`,
the negated doubled parameters of the nodes $`(i, j)` and $`(i + 1, j)` with offset {lean}`o`
satisfy the block rule with the grid signatures, every gap $`\mathrm{gap} \le 2 g`, and the weights
$`\lceil N/2\rceil - \kappa_{i+1}` of the two nodes. -/
theorem isBlockRule_neg_gridParam_succ_left (ht : Odd t) (htg : t < 2 * g)
    (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k) (hr : Odd (k - 1 + m)) (hi : i < m)
    (ho : Even o) (hj : o + j ≤ m) (hgap : gap ≤ 2 * g) :
    IsBlockRule gap (gridSign k o) (gridSign k o)
      (-((κ : ℤ) + (2 * (i : ℤ) + 3) * g) +
        ((Fintype.card (GridIndex enlarged (k - 1 + m) t i j) + 1) / 2 : ℕ))
      (-((κ : ℤ) + (2 * (i : ℤ) + 3) * g) +
        ((Fintype.card (GridIndex enlarged (k - 1 + m) t (i + 1) j) + 1) / 2 : ℕ))
      (-gridParam enlarged k κ g m t o i j) (-gridParam enlarged k κ g m t o (i + 1) j) := by
  have hl := isParam_gridSign_gridParam (enlarged := enlarged) (o := o) (j := j) htg hk hk₀
    (fun _ ↦ hr) hi.le hj (.inl ho)
  have hl' := isParam_gridSign_gridParam (enlarged := enlarged) (o := o) (j := j) htg hk hk₀
    (fun _ ↦ hr) hi hj (.inl ho)
  rw [gridBlocks_succ_left hi] at hl'
  have h := hl.isBlockRule_neg_insert (isSeparated_thetaGridCenterSystem ht htg hr hk)
    (by simp) (thetaGridCenterSystem_kind_inl _) le_rfl hl'
  rw [thetaGridCenterSystem_center_inl] at h
  -- the gap comes from that of each node, which is larger than the separation
  exact { h with toIsValidParams :=
    ⟨(hl.hasGap_thetaGridCenterSystem ht htg hr hk).neg.mono hgap,
      (hl'.hasGap_thetaGridCenterSystem ht htg hr hk).neg.mono hgap⟩ }

end TauCeti.ThetaLift
