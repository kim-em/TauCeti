/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Breaking
public import TauCeti.Topology.Compactification.SeparationMatrix.Stratum
import scripts.DocRoles

set_option doc.verso true

/-!
# The compactified trajectory spaces of the Euclidean quartic

Let $`p` and $`q` be critical points of the Euclidean quartic $`\sum_i (y_i^2 - 1)^2 / 4` on
$`\iota \to \mathbb{R}`, with $`q` obtained from $`p` by replacing some zero coordinates by $`\pm1`.
A trajectory from $`p` to $`q` in the cube $`[-1, 1]^{\iota}` is given by the time shifts $`\tau` of
its moving coordinates, the coordinates $`\{i \mid p(i) \ne q(i)\}`, up to a common translation
({module}`TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory`). A sequence of trajectories breaks
when some differences of time shifts tend to infinity, and it converges to a broken trajectory when
all these differences converge in {name}`EReal`
({module}`TauCeti.Analysis.Calculus.Morse.Quartic.Breaking`).

So the compactified space of trajectories from $`p` to $`q`, with its broken trajectories, is the
closure of the separation matrices {forward_lean}`TauCeti.separationMatrix τ` of the time shifts in
the compact space of {name}`EReal`-valued matrices on the moving coordinates. By
{name}`TauCeti.closure_range_separationMatrix` this closure is the set of extended separation
matrices $`E` ({name}`TauCeti.IsSeparationMatrix`); it is compact
({name}`TauCeti.isCompact_setOf_isSeparationMatrix`) and Hausdorff. This file identifies its open
stratum with the trajectory space, and shows that each of its points is a limit of trajectories
converging to a broken trajectory. It does not construct a map from the closure to the broken
trajectories.

* *The open stratum.* The trajectory space itself, with the quotient topology, is homeomorphic
  to the finite separation matrices, a dense subset of the compactification, by sending a
  trajectory to the separation matrix of its time shifts
  ({forward}`TauCeti.quarticConnectingOrbitSeparationHomeomorph`).
* *Every limit is a point.* The limits $`E` of the separations of a sequence of trajectories, as
  in the sequential broken compactness theorem
  {name}`TauCeti.exists_strictMono_tendsto_quarticBrokenPiece`, are extended separation matrices
  ({name}`TauCeti.IsSeparationMatrix.of_tendsto_coe_sub`).
* *Every point is a limit.* Conversely, every extended separation matrix $`E` is the limit of the
  separations of a sequence of time shifts, and the trajectories through
  {forward_lean}`TauCeti.quarticTrajectoryPoint p q (τ n)`, translated in time to keep a moving
  coordinate $`b` in view, converge locally uniformly in time to the piece
  {name}`TauCeti.quarticBrokenPiece` applied to $`p`, $`q` and $`j \mapsto E(j, b)`
  ({forward}`TauCeti.IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece`). When
  $`p(i) = 0` for the moving coordinates, these are trajectories from $`p` to $`q`
  ({name}`TauCeti.quarticTrajectoryPoint_mem_quarticConnectingSet`), and by the chain theorems of
  {module}`TauCeti.Analysis.Calculus.Morse.Quartic.Breaking`, applied to this sequence, the pieces
  form a broken trajectory from $`p` to $`q`; and they determine $`E`
  ({name}`TauCeti.quarticBrokenPiece_injective`).

The indices at a finite separation in $`E` are the coordinates moving together along one piece
({name}`TauCeti.quarticBrokenPiece_eq_of_tendsto`), and the blocks are ordered by the order in which
the pieces are traversed: a block infinitely far ahead of another has finished moving before the
other starts.

* *The strata.* The compactification is stratified by these ordered blocks
  ({name}`TauCeti.separationStratum`), each stratum being homeomorphic to a product of spaces of
  time shifts modulo translation, one for each block ({name}`TauCeti.separationStratumHomeomorph`).
  The break points of a broken trajectory depend only on its stratum: in the stratum of $`\beta`,
  the piece of the moving coordinate $`c` runs from the critical point
  {forward_lean}`TauCeti.quarticStratumSource p q β (β c)`, where the coordinates of the fibres of
  $`\beta` after that of $`c` have moved, to the critical point
  {forward_lean}`TauCeti.quarticStratumTarget p q β (β c)`, where all but those of the fibres before
  it have
  ({forward}`TauCeti.quarticBreakSource_of_mem_separationStratum`,
  {forward}`TauCeti.quarticBreakTarget_of_mem_separationStratum`), and the coordinates moving along
  it are those of the fibre of $`c`
  ({forward}`TauCeti.quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff_of_mem_separationStratum`).
  The blocks are traversed from the last to the first: the first piece starts at $`p`
  ({forward}`TauCeti.quarticStratumSource_eq_of_forall_le`), each piece ends where the next one
  starts ({forward}`TauCeti.quarticStratumTarget_eq_quarticStratumSource`), the last one ends at
  $`q` ({forward}`TauCeti.quarticStratumTarget_eq_of_forall_ge`), and the piece of a block is
  constant exactly when the block is empty
  ({forward}`TauCeti.quarticStratumSource_eq_quarticStratumTarget_iff`).
* *Each stratum is a product of trajectory spaces.* So the stratum of $`\beta` is the product, over
  the blocks $`m`, of the spaces of unparametrized trajectories from the start to the end of the
  piece of $`m` ({forward}`TauCeti.quarticSeparationStratumHomeomorph`): a stratum with $`k + 1`
  nonempty blocks, broken at the critical points $`p = r_0, r_1, \ldots, r_{k+1} = q`, is
  homeomorphic to $`\mathcal{M}(r_0, r_1) \times \cdots \times \mathcal{M}(r_k, r_{k+1})`. The
  factor of a broken trajectory at a block is the trajectory of its piece there
  ({forward}`TauCeti.quarticSeparationStratumHomeomorph_apply`), and conversely trajectories through
  the blocks glue to the broken trajectory whose matrix is assembled from their time shifts
  ({forward}`TauCeti.coe_quarticSeparationStratumHomeomorph_symm_apply_mk`).

This file does not construct the corner charts at the strata.

## Main definitions

* {forward}`TauCeti.quarticConnectingOrbitSeparationHomeomorph`: the space of unparametrized
  trajectories from $`p` to $`q` is homeomorphic to the finite separation matrices of the moving
  coordinates.
* {forward}`TauCeti.quarticStratumSource`, {forward}`TauCeti.quarticStratumTarget`: the critical
  points at which the piece of a block of a stratum starts and ends.
* {forward}`TauCeti.quarticSeparationStratumHomeomorph`: each stratum of the compactified trajectory
  space is homeomorphic to the product of the trajectory spaces between consecutive break points.

## Main results

* {forward}`TauCeti.IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece`: every
  point of the compactification is a limit of time shifts whose trajectories converge to its pieces.
* {forward}`TauCeti.quarticBreakSource_of_mem_separationStratum`,
  {forward}`TauCeti.quarticBreakTarget_of_mem_separationStratum`: the break points depend only on
  the stratum.
* {forward}`TauCeti.quarticSeparationStratumHomeomorph_apply`: the factors of a broken trajectory in
  a stratum are the trajectories of its pieces.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (compactified spaces of broken trajectories) and §3 (the
  comparison of the Morse complex with cellular homology, which this quartic on the cube models).
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {ι : Type*} {p q : ι → ℝ}

/-- *The open stratum of the compactified trajectory space.* The space of unparametrized
trajectories of the Euclidean quartic from {lean}`p` to {lean}`q`, with the quotient topology, is
homeomorphic to the separation matrices of the time shifts of the moving coordinates, with the
topology of {lean}`{i // p i ≠ q i} → {i // p i ≠ q i} → EReal`. For finite {lean}`ι`, their closure
is the compactified trajectory space ({name}`TauCeti.closure_range_separationMatrix`). -/
def quarticConnectingOrbitSeparationHomeomorph
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0) :
    Quotient (quarticConnectingOrbitSetoid p q) ≃ₜ
      range (separationMatrix : ({i // p i ≠ q i} → ℝ) → _ → _ → EReal) :=
  (quarticConnectingOrbitHomeomorph hq hpq).trans separationMatrixHomeomorph

@[simp]
theorem quarticConnectingOrbitSeparationHomeomorph_mk
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (y : quarticConnectingSet p q) :
    quarticConnectingOrbitSeparationHomeomorph hq hpq ⟦y⟧ =
      ⟨separationMatrix (quarticTimeShift p q y), mem_range_self _⟩ := by
  simp [quarticConnectingOrbitSeparationHomeomorph]

@[simp]
theorem quarticConnectingOrbitSeparationHomeomorph_symm_mk
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (τ : {i // p i ≠ q i} → ℝ) :
    (quarticConnectingOrbitSeparationHomeomorph hq hpq).symm
        ⟨separationMatrix τ, mem_range_self τ⟩ =
      ⟦⟨_, quarticTrajectoryPoint_mem_quarticConnectingSet hq hpq τ⟩⟧ := by
  simp [quarticConnectingOrbitSeparationHomeomorph]

/-- *Every point of the compactified trajectory space is a limit of trajectories.* For every
extended separation matrix {lean}`E` of the moving coordinates, there are time shifts $`\tau n`
whose time separations $`\tau n i - \tau n j` converge to $`E(i, j)` in {name}`EReal`. Along them,
for every moving coordinate $`b`, the trajectories through
{forward_lean}`TauCeti.quarticTrajectoryPoint p q (τ n)`, translated in time to keep $`b` in view,
converge locally uniformly in time to the piece {name}`TauCeti.quarticBrokenPiece` applied to
$`p`, $`q` and $`j \mapsto E(j, b)`. When $`p(i) = 0` for the moving coordinates, these are
trajectories from {lean}`p` to {lean}`q`
({name}`TauCeti.quarticTrajectoryPoint_mem_quarticConnectingSet`) and the
pieces form a broken trajectory from {lean}`p` to {lean}`q`
({name}`TauCeti.quarticBrokenPiece_mem_quarticConnectingSet`,
{name}`TauCeti.quarticBrokenPiece_trichotomy`,
{name}`TauCeti.quarticBreakSource_eq_or_exists_quarticBreakTarget_eq`,
{name}`TauCeti.quarticBreakTarget_eq_or_exists_quarticBreakSource_eq`). This is the converse of the
sequential broken compactness theorem {name}`TauCeti.exists_strictMono_tendsto_quarticBrokenPiece`.
-/
theorem IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece [Finite ι]
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    {E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal} (hE : IsSeparationMatrix E) :
    ∃ τ : ℕ → {i // p i ≠ q i} → ℝ,
      (∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) atTop (𝓝 (E i j))) ∧
      ∀ b, TendstoLocallyUniformly
        (fun n t ↦ quarticWellSumFlow (t - τ n b) (quarticTrajectoryPoint p q (τ n)))
        (quarticBrokenPiece p q fun j ↦ E j b) atTop := by
  obtain ⟨τ, hτ⟩ := hE.exists_tendsto
  have hτ' (i j : {i // p i ≠ q i}) :
      Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) atTop (𝓝 (E i j)) :=
    by simpa only [separationMatrix_apply] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hτ i) j
  exact ⟨τ, hτ', fun b ↦ tendstoLocallyUniformly_quarticBrokenPiece hq b fun j ↦ hτ' j b⟩

/-! ### The strata -/

section Stratum

variable {κ : Type*} [LinearOrder κ]

variable (p q) in
/-- The *start of the piece of the block {lean}`m`* in the stratum of {lean}`β`: the moving
coordinates of the later blocks, traversed before the block {lean}`m`, have moved to {lean}`q`, and
the other coordinates are those of {lean}`p`. It is the break point at the start of a piece whose
separations from the moving coordinates are {lean}`(⊤ : EReal)` on the later blocks,
{lean}`(⊥ : EReal)` on the earlier ones and finite on the block {lean}`m`. In the stratum of
{lean}`β` it is the break point at which the piece of every moving coordinate $`c` with
$`\beta c = m` starts ({forward}`TauCeti.quarticBreakSource_of_mem_separationStratum`). -/
def quarticStratumSource (β : {i // p i ≠ q i} → κ) (m : κ) : ι → ℝ :=
  quarticBreakSource p q fun j ↦ if m < β j then ⊤ else if β j < m then ⊥ else 0

variable (p q) in
/-- The *end of the piece of the block {lean}`m`* in the stratum of {lean}`β`: the moving
coordinates of the earlier blocks, traversed after the block {lean}`m`, are those of {lean}`p`, and
the other coordinates are those of {lean}`q`. It is the break point at the end of the same piece as
in {name}`TauCeti.quarticStratumSource`. In the stratum of {lean}`β` it is the break point at which
the piece of every moving coordinate $`c` with $`\beta c = m` ends
({forward}`TauCeti.quarticBreakTarget_of_mem_separationStratum`). -/
def quarticStratumTarget (β : {i // p i ≠ q i} → κ) (m : κ) : ι → ℝ :=
  quarticBreakTarget p q fun j ↦ if m < β j then ⊤ else if β j < m then ⊥ else 0

variable {β : {i // p i ≠ q i} → κ} {m : κ}

theorem quarticStratumSource_apply_of_eq {i : ι} (h : p i = q i) :
    quarticStratumSource p q β m i = p i :=
  quarticBreakSource_apply_of_eq _ h

@[simp]
theorem quarticStratumSource_apply_coe (j : {i // p i ≠ q i}) :
    quarticStratumSource p q β m j = if m < β j then q j else p j := by
  rw [quarticStratumSource, quarticBreakSource_apply_coe]
  split_ifs <;> simp_all

theorem quarticStratumTarget_apply_of_eq {i : ι} (h : p i = q i) :
    quarticStratumTarget p q β m i = p i :=
  quarticBreakTarget_apply_of_eq _ h

@[simp]
theorem quarticStratumTarget_apply_coe (j : {i // p i ≠ q i}) :
    quarticStratumTarget p q β m j = if β j < m then p j else q j := by
  rw [quarticStratumTarget, quarticBreakTarget_apply_coe]
  split_ifs <;> simp_all [not_lt_of_gt]

/-- The moving coordinates of the piece of the block {lean}`m` are those of the block. -/
theorem quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff (j : {i // p i ≠ q i}) :
    quarticStratumSource p q β m j ≠ quarticStratumTarget p q β m j ↔ β j = m := by
  rw [quarticStratumSource, quarticStratumTarget,
    quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff]
  rcases lt_trichotomy (β j) m with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.ne']

/-- The coordinates moving along the piece of a block move from {lean}`p` to {lean}`q`. -/
theorem ne_of_quarticStratumSource_ne {i : ι}
    (h : quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i) : p i ≠ q i :=
  ne_of_quarticBreakSource_ne h

/-- The piece of the block {lean}`m` is constant exactly when the block is empty. -/
theorem quarticStratumSource_eq_quarticStratumTarget_iff :
    quarticStratumSource p q β m = quarticStratumTarget p q β m ↔ ∀ j, β j ≠ m := by
  refine ⟨fun h j hj ↦ (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff j).2 hj
    (congr_fun h j), fun h ↦ funext fun i ↦ ?_⟩
  by_contra hi
  exact h _ ((quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff
    ⟨i, ne_of_quarticStratumSource_ne hi⟩).1 hi)

variable (p q β m) in
/-- The coordinates moving along the piece of the block {lean}`m` are the moving coordinates of
{lean}`p` and {lean}`q` in the block {lean}`m`. -/
def quarticStratumMovingEquiv :
    {i // quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i} ≃
      {j : {i // p i ≠ q i} // β j = m} where
  toFun i := ⟨⟨i, ne_of_quarticStratumSource_ne i.property⟩,
    (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff _).1 i.property⟩
  invFun j := ⟨j.val, (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff j.val).2
    j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_coe_quarticStratumMovingEquiv_apply
    (i : {i // quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i}) :
    ((quarticStratumMovingEquiv p q β m i : {i // p i ≠ q i}) : ι) = i :=
  (rfl)

@[simp]
theorem coe_quarticStratumMovingEquiv_symm_apply (j : {j : {i // p i ≠ q i} // β j = m}) :
    ((quarticStratumMovingEquiv p q β m).symm j : ι) = j.val :=
  (rfl)

/-- *The first piece starts at {lean}`p`.* When no block comes after {lean}`m`, the piece of the
block {lean}`m` starts at {lean}`p`. -/
theorem quarticStratumSource_eq_of_forall_le (h : ∀ j, β j ≤ m) :
    quarticStratumSource p q β m = p := by
  funext i
  by_cases hi : p i = q i
  · exact quarticStratumSource_apply_of_eq hi
  · simpa [(h ⟨i, hi⟩).not_gt] using quarticStratumSource_apply_coe (β := β) (m := m) ⟨i, hi⟩

/-- *The last piece ends at {lean}`q`.* When no block comes before {lean}`m`, the piece of the block
{lean}`m` ends at {lean}`q`. -/
theorem quarticStratumTarget_eq_of_forall_ge (h : ∀ j, m ≤ β j) :
    quarticStratumTarget p q β m = q := by
  funext i
  by_cases hi : p i = q i
  · rw [quarticStratumTarget_apply_of_eq hi, hi]
  · simpa [(h ⟨i, hi⟩).not_gt] using quarticStratumTarget_apply_coe (β := β) (m := m) ⟨i, hi⟩

/-- *Consecutive pieces meet.* If the block {lean}`m` comes before {lean}`m'` and no block lies
strictly between them, the piece of {lean}`m'`, traversed first, ends where the piece of {lean}`m`
starts. -/
theorem quarticStratumTarget_eq_quarticStratumSource {m m' : κ} (hm : m < m')
    (h : ∀ j, m < β j → m' ≤ β j) :
    quarticStratumTarget p q β m' = quarticStratumSource p q β m := by
  funext i
  by_cases hi : p i = q i
  · rw [quarticStratumTarget_apply_of_eq hi, quarticStratumSource_apply_of_eq hi]
  have key : β ⟨i, hi⟩ < m' ↔ ¬ m < β ⟨i, hi⟩ :=
    ⟨fun h' h'' ↦ (h _ h'').not_gt h', fun h' ↦ (not_lt.1 h').trans_lt hm⟩
  rw [quarticStratumTarget_apply_coe (j := ⟨i, hi⟩), quarticStratumSource_apply_coe (j := ⟨i, hi⟩),
    if_congr key rfl rfl]
  split_ifs <;> rfl

section Critical

variable (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
include hq hpq

/-- The end of the piece of a block is a critical point of the quartic. -/
theorem quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one (i : ι) :
    quarticStratumTarget p q β m i = -1 ∨ quarticStratumTarget p q β m i = 0 ∨
      quarticStratumTarget p q β m i = 1 :=
  quarticBreakTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq _ i

omit hq in
/-- Along the piece of a block only zero coordinates of its start move. -/
theorem quarticStratumSource_eq_zero_of_ne {i : ι}
    (h : quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i) :
    quarticStratumSource p q β m i = 0 :=
  quarticBreakSource_eq_zero_of_ne hpq _ h

end Critical

variable {E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal}

/-- *The break points depend only on the stratum.* In the stratum of {lean}`β`, the piece of the
moving coordinate {lean}`c` starts at the start of the piece of its block, where the moving
coordinates of the blocks after that of {lean}`c`, infinitely far ahead of {lean}`c`, have moved to
{lean}`q`. -/
theorem quarticBreakSource_of_mem_separationStratum (hE : E ∈ separationStratum β)
    (c : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j c) = quarticStratumSource p q β (β c) := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBreakSource_apply_of_eq _ h, quarticStratumSource_apply_of_eq h]
  · rw [quarticBreakSource_apply_of_ne _ h, quarticStratumSource_apply_coe (j := ⟨i, h⟩)]
    simp [apply_eq_top_iff_of_mem_separationStratum hE]

/-- *The break points depend only on the stratum.* In the stratum of {lean}`β`, the piece of the
moving coordinate {lean}`c` ends at the end of the piece of its block, where all the moving
coordinates but those of the blocks before that of {lean}`c`, infinitely far behind {lean}`c`, have
moved to {lean}`q`. -/
theorem quarticBreakTarget_of_mem_separationStratum (hE : E ∈ separationStratum β)
    (c : {i // p i ≠ q i}) :
    quarticBreakTarget p q (fun j ↦ E j c) = quarticStratumTarget p q β (β c) := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBreakTarget_apply_of_eq _ h, quarticStratumTarget_apply_of_eq h]
  · rw [quarticBreakTarget_apply_of_ne _ h, quarticStratumTarget_apply_coe (j := ⟨i, h⟩)]
    simp [apply_eq_bot_iff_of_mem_separationStratum hE]

/-- In the stratum of {lean}`β`, the coordinates moving along the piece of the moving coordinate
{lean}`c` are the moving coordinates of the fibre of {lean}`c`. -/
theorem quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff_of_mem_separationStratum
    (hE : E ∈ separationStratum β) (c j : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j c) j ≠ quarticBreakTarget p q (fun j ↦ E j c) j ↔
      β j = β c := by
  rw [quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff,
    apply_ne_top_and_ne_bot_iff_of_mem_separationStratum hE]

/-- In the stratum of {lean}`β`, the piece of the moving coordinate {lean}`c` is a trajectory from
the start to the end of the piece of its block. -/
theorem quarticBrokenPiece_mem_quarticConnectingSet_of_mem_separationStratum
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hE : E ∈ separationStratum β) (c : {i // p i ≠ q i}) (t : ℝ) :
    quarticBrokenPiece p q (fun j ↦ E j c) t ∈
      quarticConnectingSet (quarticStratumSource p q β (β c))
        (quarticStratumTarget p q β (β c)) := by
  rw [← quarticBreakSource_of_mem_separationStratum hE,
    ← quarticBreakTarget_of_mem_separationStratum hE]
  exact quarticBrokenPiece_mem_quarticConnectingSet hq hpq _ t

/-! ### Each stratum is a product of trajectory spaces -/

/-- *Each stratum is a product of trajectory spaces.* The stratum of {lean}`β` in the compactified
space of trajectories from {lean}`p` to {lean}`q` is homeomorphic to the product, over the blocks
$`m`, of the spaces of unparametrized trajectories from the start to the end of the piece of $`m`.
The factor of a broken trajectory at the block of $`c` is the trajectory of its piece through $`c`
({forward}`TauCeti.quarticSeparationStratumHomeomorph_apply`). An empty block contributes the point,
the constant trajectory at its start. -/
def quarticSeparationStratumHomeomorph (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (β : {i // p i ≠ q i} → κ) :
    separationStratum β ≃ₜ ∀ m, Quotient (quarticConnectingOrbitSetoid
      (quarticStratumSource p q β m) (quarticStratumTarget p q β m)) :=
  (separationStratumHomeomorph β).trans <| Homeomorph.piCongrRight fun m ↦
    (quotientSpanOneCongrLeft (quarticStratumMovingEquiv p q β m).symm).trans
      (quarticConnectingOrbitHomeomorph
        (quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq)
        fun _ ↦ quarticStratumSource_eq_zero_of_ne hpq).symm

/-- *The piece in the chart of its block.* In the stratum of {lean}`β`, the piece of the moving
coordinate {lean}`c` is written in the time-shift chart of the start and the end of the piece of its
block: its moving coordinates are those of the block, delayed by their separations from {lean}`c`.
-/
theorem quarticBrokenPiece_eq_quarticTrajectoryPoint_of_mem_separationStratum
    (hpq : ∀ i, p i ≠ q i → p i = 0) (hE : E ∈ separationStratum β) (c : {i // p i ≠ q i})
    (t : ℝ) :
    quarticBrokenPiece p q (fun j ↦ E j c) t =
      quarticTrajectoryPoint (quarticStratumSource p q β (β c)) (quarticStratumTarget p q β (β c))
        fun i ↦ (E ⟨i, ne_of_quarticStratumSource_ne i.property⟩ c).toReal + t := by
  convert quarticBrokenPiece_eq_quarticTrajectoryPoint hpq (fun j ↦ E j c) t using 2
  · exact (quarticBreakSource_of_mem_separationStratum hE c).symm
  · exact (quarticBreakTarget_of_mem_separationStratum hE c).symm
  · congr!

/-- *The factors of a broken trajectory are its pieces.* The factor at the block of the moving
coordinate {lean}`c` of a broken trajectory {lean}`E` in the stratum of {lean}`β` is the trajectory
of the piece of {lean}`E` through {lean}`c`, from the start to the end of the piece of the block. -/
theorem quarticSeparationStratumHomeomorph_apply (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (E : separationStratum β) (c : {i // p i ≠ q i}) :
    quarticSeparationStratumHomeomorph hq hpq β E (β c) =
      Quotient.mk (quarticConnectingOrbitSetoid (quarticStratumSource p q β (β c))
          (quarticStratumTarget p q β (β c)))
        ⟨quarticBrokenPiece p q (fun j ↦ E.val j c) 0,
          quarticBrokenPiece_mem_quarticConnectingSet_of_mem_separationStratum hq hpq E.property c
            0⟩ := by
  simp only [quarticSeparationStratumHomeomorph, Homeomorph.trans_apply,
    Homeomorph.piCongrRight_apply, separationStratumHomeomorph_apply_eq_mk,
    quotientSpanOneCongrLeft_mk, Equiv.symm_symm, quarticConnectingOrbitHomeomorph_symm_mk]
  congr 2
  rw [quarticBrokenPiece_eq_quarticTrajectoryPoint_of_mem_separationStratum hpq E.property c 0]
  simp only [add_zero]
  refine congrArg (quarticTrajectoryPoint _ _) (funext fun i ↦ ?_)
  exact congrArg (fun j ↦ (E.val j c).toReal)
    (Subtype.ext (coe_coe_quarticStratumMovingEquiv_apply i))

/-- *Gluing pieces into a broken trajectory.* The broken trajectory in the stratum of {lean}`β`
whose piece of each block $`m` is the trajectory with time shifts $`\tau m` on the moving
coordinates of the block is the matrix assembled from the separation matrices of the $`\tau m`, with
the later blocks infinitely far ahead of the earlier ones. -/
theorem coe_quarticSeparationStratumHomeomorph_symm_apply_mk
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (τ : ∀ m, {j : {i // p i ≠ q i} // β j = m} → ℝ) :
    ((quarticSeparationStratumHomeomorph hq hpq β).symm (fun m ↦ Quotient.mk _
        ⟨quarticTrajectoryPoint (quarticStratumSource p q β m) (quarticStratumTarget p q β m)
          (τ m ∘ quarticStratumMovingEquiv p q β m),
          quarticTrajectoryPoint_mem_quarticConnectingSet
            (quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq)
            (fun _ ↦ quarticStratumSource_eq_zero_of_ne hpq) _⟩) :
        {i // p i ≠ q i} → {i // p i ≠ q i} → EReal) =
      blockSeparationMatrix β fun m ↦ separationMatrix (τ m) := by
  rw [((quarticSeparationStratumHomeomorph hq hpq β).symm_apply_eq
    (x := (separationStratumHomeomorph β).symm fun m ↦ Submodule.Quotient.mk (τ m))).2
    (funext fun m ↦ ?_), separationStratumHomeomorph_symm_mk]
  simp only [quarticSeparationStratumHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, Homeomorph.piCongrRight_apply, quotientSpanOneCongrLeft_mk,
    Equiv.symm_symm]
  rw [Homeomorph.eq_symm_apply, quarticConnectingOrbitHomeomorph_mk,
    quarticTimeShift_quarticTrajectoryPoint
      (quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq)
      (fun _ ↦ quarticStratumSource_eq_zero_of_ne hpq)]

end Stratum

end TauCeti
