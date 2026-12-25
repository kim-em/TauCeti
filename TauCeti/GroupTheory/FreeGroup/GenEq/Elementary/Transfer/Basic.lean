/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.GenEq.Section
public import TauCeti.GroupTheory.FreeGroup.GenEq.Tied
import scripts.DocRoles

set_option doc.verso true

/-!
# Transferring a base of a generalised equation

The elementary transformation ET2 of Makanin's process (Kharlampovich–Myasnikov, §5.1) transfers a
variable base $`\psi` contained in a _carrier_ base $`\mu` onto the dual base $`\Delta(\mu)`. It
applies when $`\psi` differs from $`\mu` and $`\Delta(\mu)`, has both end-points
$`\alpha(\psi), \beta(\psi)` tied through $`\mu`, and has every boundary connection $`(p, \psi, r)`
tied through $`\mu` at $`p` ({forward}`TauCeti.GenEq.IsTransferable`).

In a formally consistent generalised equation $`\Omega`, the function
{forward_lean (ns := TauCeti.GenEq.IsTransferable)}`tiedBoundary μ` is strictly increasing on the
$`\mu`-tied boundaries when $`\varepsilon(\mu) = \varepsilon(\Delta\mu)` and strictly decreasing on
the $`\mu`-tied boundaries when $`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`. Writing
$`q_l = \operatorname{tiedBoundary}(\mu, \alpha(\psi))` and
$`q_r = \operatorname{tiedBoundary}(\mu, \beta(\psi))`, the result $`\Omega'`, namely
{forward}`TauCeti.GenEq.transferBase` applied to $`\Omega` and the hypotheses hΩ and h, keeps the
items, constant bases and base indices of $`\Omega`, leaves every base other than $`\psi` at its
place, and moves $`\psi` onto $`\Delta(\mu)`:

* when $`\varepsilon(\mu) = \varepsilon(\Delta\mu)`, $`\psi` spans $`[q_l, q_r]` with the same sign
  $`\varepsilon(\psi)`;
* when $`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`, $`\psi` spans $`[q_r, q_l]` with the opposite
  sign $`\neg \varepsilon(\psi)`;
* every boundary connection is relocated by
  {forward (full := TauCeti.GenEq.transferConnection)}`transferConnection` (when
  $`\psi \ne \Delta(\psi)`, $`(p, \psi, r)` becomes
  {forward_lean (ns := TauCeti.GenEq.IsTransferable)}`(tiedBoundary μ p, ψ, r)` and its dual
  $`(r, \Delta\psi, p)` becomes $`(r, \Delta\psi, \operatorname{tiedBoundary}(\mu, p))`).

This file defines ET2 and establishes its combinatorial invariants: endpoints, signs, item degrees,
constant and free items, open and closed boundaries, closed sections $`\Sigma_{\Omega}`, boundary
connections, ties, and transferability of other bases. For the effect on group solutions, coordinate
groups, graphical solutions, and packaging as a
{name (scope := "TauCeti.GroupTheory.FreeGroup.GenEq.Transformation")}`TauCeti.GenEq.Transformation`,
see {module -checked}`TauCeti.GroupTheory.FreeGroup.GenEq.Elementary.Transfer.Solution`.

## Main definitions

* {forward}`TauCeti.GenEq.IsTransferable`: applicability of ET2 to a carrier $`\mu` and a transfer
  base $`\psi`, with a {name}`Decidable` instance.
* {forward}`TauCeti.GenEq.transferConnection`: relocation of boundary connections when transferring
  $`\psi` along $`\mu`.
* {forward}`TauCeti.GenEq.transferBase`: the generalised equation obtained by transferring $`\psi`
  along $`\mu`.

## Main results

* {forward}`TauCeti.GenEq.baseItems_transferBase_subset_dual`: in the result, $`\psi` is contained
  in $`\Delta(\mu)`.
* {forward}`TauCeti.GenEq.closedSections_transferBase`,
  {forward}`TauCeti.GenEq.closedSectionOfBase_transferBase_self`: transferring a base preserves
  constant and free items, open and closed boundaries, and the closed sections $`\Sigma_{\Omega}`,
  while moving $`\psi` into the closed section of $`\Delta(\mu)`.
* {forward}`TauCeti.GenEq.degree_transferBase_add_one`,
  {forward}`TauCeti.GenEq.degree_transferBase_eq_degree_add_one`,
  {forward}`TauCeti.GenEq.degree_transferBase_eq_degree_iff`: effect of transferring $`\psi` on item
  degrees; in particular, transferring $`\psi` off an item not in its transferred section lowers
  that item's degree by $`1` (lowering degrees in $`\sigma(\mu) \setminus \sigma(\Delta\mu)` towards
  $`1`).
* {forward}`TauCeti.GenEq.isTransferable_transferBase_of_ne`: for
  $`\mu' \notin \{\psi, \Delta(\psi)\}` and $`\psi' \ne \psi`, transferability of $`\psi'` along
  $`\mu'` is preserved and reflected by transferring $`\psi` along $`\mu`.
* {forward}`TauCeti.GenEq.card_connections_transferBase`: transferring a base preserves the number
  of boundary connections.

## References

* O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra 290
  (2005), §5.1, ET2.
* O. Kharlampovich, A. Myasnikov, _Effective JSJ decompositions_, Contemp. Math. 378 (2005),
  §5.1, ET2.
* O. Kharlampovich, A. Myasnikov, D. Serbin, *Actions, length functions, and non-archimedean
  words*, Internat. J. Algebra Comput. 23 (2013), §11.3, ET2.
-/

public section

namespace TauCeti

namespace GenEq

variable {A : Type*}

/-! ### Transferability of a base along a carrier -/

section IsTransferable

variable (Ω : GenEq A)

/-- The variable base {lean}`ψ` can be transferred along the carrier base {lean}`μ` (ET2,
Kharlampovich–Myasnikov, §5.1): {lean}`ψ` differs from {lean}`μ` and $`\Delta(\mu)`, both end-points
of {lean}`ψ` are {lean}`μ`-tied (which forces $`\sigma(\psi) \subseteq \sigma(\mu)`), and every
boundary connection through {lean}`ψ` has its {lean}`ψ`-boundary {lean}`μ`-tied. -/
structure IsTransferable (μ ψ : Fin Ω.numBases) : Prop where
  /-- The transfer base is not the carrier. -/
  ne_carrier : ψ ≠ μ
  /-- The transfer base is not the dual of the carrier. -/
  ne_dual_carrier : ψ ≠ Ω.dual μ
  /-- The initial boundary of {lean}`ψ` is {lean}`μ`-tied. -/
  exists_isTiedTo_left : ∃ q, Ω.IsTiedTo μ (Ω.left ψ) q
  /-- The terminal boundary of {lean}`ψ` is {lean}`μ`-tied. -/
  exists_isTiedTo_right : ∃ q, Ω.IsTiedTo μ (Ω.right ψ) q
  /-- Every boundary connection through {lean}`ψ` has its {lean}`ψ`-boundary {lean}`μ`-tied. -/
  exists_isTiedTo_of_mem_connections : ∀ c ∈ Ω.connections, c.2.1 = ψ → ∃ q, Ω.IsTiedTo μ c.1 q

/-- Unfolding {name}`IsTransferable` as a conjunction of its conditions. -/
theorem isTransferable_iff {μ ψ : Fin Ω.numBases} :
    Ω.IsTransferable μ ψ ↔ ψ ≠ μ ∧ ψ ≠ Ω.dual μ ∧
      (∃ q, Ω.IsTiedTo μ (Ω.left ψ) q) ∧ (∃ q, Ω.IsTiedTo μ (Ω.right ψ) q) ∧
      ∀ c ∈ Ω.connections, c.2.1 = ψ → ∃ q, Ω.IsTiedTo μ c.1 q :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Whether {lean}`ψ` can be transferred along {lean}`μ` is decidable. -/
instance (μ ψ : Fin Ω.numBases) : Decidable (Ω.IsTransferable μ ψ) :=
  letI : Decidable (∀ c ∈ Ω.connections, c.2.1 = ψ → ∃ q, Ω.IsTiedTo μ c.1 q) :=
    Finset.decidableDforallFinset
  decidable_of_iff _ Ω.isTransferable_iff.symm

variable {Ω} {μ ψ : Fin Ω.numBases}

/-- The initial boundary of {lean}`ψ` is {lean}`μ`-tied to
$`\operatorname{tiedBoundary}(\mu, \operatorname{left}(\psi))`. -/
theorem IsTransferable.isTiedTo_tiedBoundary_left (h : Ω.IsTransferable μ ψ) :
    Ω.IsTiedTo μ (Ω.left ψ) (Ω.tiedBoundary μ (Ω.left ψ)) :=
  isTiedTo_tiedBoundary_iff.2 h.exists_isTiedTo_left

/-- The terminal boundary of {lean}`ψ` is {lean}`μ`-tied to
$`\operatorname{tiedBoundary}(\mu, \operatorname{right}(\psi))`. -/
theorem IsTransferable.isTiedTo_tiedBoundary_right (h : Ω.IsTransferable μ ψ) :
    Ω.IsTiedTo μ (Ω.right ψ) (Ω.tiedBoundary μ (Ω.right ψ)) :=
  isTiedTo_tiedBoundary_iff.2 h.exists_isTiedTo_right

/-- For every boundary connection $`(p, \psi, r)` through {lean}`ψ`, $`p` is {lean}`μ`-tied to
{forward_lean}`tiedBoundary μ p`. -/
theorem IsTransferable.isTiedTo_tiedBoundary_of_mem_connections (h : Ω.IsTransferable μ ψ)
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)}
    (hc : c ∈ Ω.connections) (hcψ : c.2.1 = ψ) :
    Ω.IsTiedTo μ c.1 (Ω.tiedBoundary μ c.1) :=
  isTiedTo_tiedBoundary_iff.2 (h.exists_isTiedTo_of_mem_connections c hc hcψ)

/-- The transfer base starts at or after the start of the carrier. -/
theorem IsTransferable.left_le (h : Ω.IsTransferable μ ψ) : Ω.left μ ≤ Ω.left ψ :=
  h.isTiedTo_tiedBoundary_left.left_le

/-- The transfer base ends at or before the end of the carrier. -/
theorem IsTransferable.right_le (h : Ω.IsTransferable μ ψ) : Ω.right ψ ≤ Ω.right μ :=
  h.isTiedTo_tiedBoundary_right.le_right

/-- A transferable base is contained in its carrier as a section of items. -/
theorem IsTransferable.baseItems_subset (h : Ω.IsTransferable μ ψ) :
    Ω.baseItems ψ ⊆ Ω.baseItems μ :=
  Ω.baseItems_subset_baseItems_iff.2 ⟨h.left_le, h.right_le⟩

/-- The dual of a transferable base is not the carrier. -/
theorem IsTransferable.dual_ne_carrier (h : Ω.IsTransferable μ ψ) : Ω.dual ψ ≠ μ :=
  mt Ω.dual_involutive.eq_iff.1 h.ne_dual_carrier

/-- The dual of a transferable base is not the dual of the carrier. -/
theorem IsTransferable.dual_ne_dual_carrier (h : Ω.IsTransferable μ ψ) : Ω.dual ψ ≠ Ω.dual μ :=
  fun heq => h.ne_carrier (Ω.dual_involutive.injective heq)

/-- A base {lean}`ψ` with the same end-points as {lean}`μ`, distinct from {lean}`μ` and
$`\Delta(\mu)`, whose boundary connections have their {lean}`ψ`-boundary {lean}`μ`-tied is
transferable along {lean}`μ`: its end-points are tied as end-points of {lean}`μ`. -/
theorem IsTransferable.of_endpoints_eq (hl : Ω.left ψ = Ω.left μ) (hr : Ω.right ψ = Ω.right μ)
    (hμ : ψ ≠ μ) (hdμ : ψ ≠ Ω.dual μ)
    (hc : ∀ c ∈ Ω.connections, c.2.1 = ψ → ∃ q, Ω.IsTiedTo μ c.1 q) : Ω.IsTransferable μ ψ where
  ne_carrier := hμ
  ne_dual_carrier := hdμ
  exists_isTiedTo_left := hl ▸ ⟨_, Ω.isTiedTo_left⟩
  exists_isTiedTo_right := hr ▸ ⟨_, Ω.isTiedTo_right⟩
  exists_isTiedTo_of_mem_connections := hc

end IsTransferable

/-! ### Relocation of boundary connections and the transferred equation -/

section TransferBase

variable (Ω : GenEq A)

/-- Relocate a boundary connection triple {lean}`c` when transferring {lean}`ψ` along {lean}`μ`:
replace {lean}`c.1` by {lean}`Ω.tiedBoundary μ c.1` when {lean}`c.2.1 = ψ`, and replace
{lean}`c.2.2` by {lean}`Ω.tiedBoundary μ c.2.2` when $`c.2.1 = \Delta(\psi)`.
When $`\psi \ne \Delta(\psi)`, a connection $`(p, \psi, r)` becomes
{forward_lean}`(tiedBoundary μ p, ψ, r)`, a dual connection
$`(r, \Delta\psi, p)` becomes $`(r, \Delta\psi, \operatorname{tiedBoundary}(\mu, p))`, and any other
triple is unchanged. -/
def transferConnection (μ ψ : Fin Ω.numBases)
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1) :=
  (if c.2.1 = ψ then Ω.tiedBoundary μ c.1 else c.1,
    c.2.1,
    if c.2.1 = Ω.dual ψ then Ω.tiedBoundary μ c.2.2 else c.2.2)

/-- Explicit formula for {name}`transferConnection`. -/
theorem transferConnection_def (μ ψ : Fin Ω.numBases)
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    Ω.transferConnection μ ψ c =
      (if c.2.1 = ψ then Ω.tiedBoundary μ c.1 else c.1,
        c.2.1,
        if c.2.1 = Ω.dual ψ then Ω.tiedBoundary μ c.2.2 else c.2.2) :=
  (rfl)

variable {Ω} {μ ψ : Fin Ω.numBases}

/-- The first boundary of {forward_lean}`transferConnection μ ψ c` is {lean}`Ω.tiedBoundary μ c.1`
when {lean}`c.2.1 = ψ`, and {lean}`c.1` otherwise. -/
@[simp]
theorem transferConnection_fst
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    (Ω.transferConnection μ ψ c).1 = if c.2.1 = ψ then Ω.tiedBoundary μ c.1 else c.1 :=
  (rfl)

/-- Relocating a connection preserves the base index. -/
@[simp]
theorem transferConnection_snd_fst
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    (Ω.transferConnection μ ψ c).2.1 = c.2.1 :=
  (rfl)

/-- The second boundary of {forward_lean}`transferConnection μ ψ c` is
{lean}`Ω.tiedBoundary μ c.2.2` when $`c.2.1 = \Delta(\psi)`, and {lean}`c.2.2` otherwise. -/
@[simp]
theorem transferConnection_snd_snd
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    (Ω.transferConnection μ ψ c).2.2 =
      if c.2.1 = Ω.dual ψ then Ω.tiedBoundary μ c.2.2 else c.2.2 :=
  (rfl)

/-- For $`\psi \ne \Delta(\psi)`, relocating a connection {lean}`c` with {lean}`c.2.1 = ψ` replaces
its first boundary by {lean}`Ω.tiedBoundary μ c.1`. -/
theorem transferConnection_of_eq (hself : ψ ≠ Ω.dual ψ)
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)} (hc : c.2.1 = ψ) :
    Ω.transferConnection μ ψ c = (Ω.tiedBoundary μ c.1, c.2.1, c.2.2) := by
  obtain ⟨p, ν, r⟩ := c
  subst hc
  simp [transferConnection_def, hself]

/-- For $`\psi \ne \Delta(\psi)`, relocating a connection {lean}`c` with $`c.2.1 = \Delta(\psi)`
replaces its second boundary by {lean}`Ω.tiedBoundary μ c.2.2`. -/
theorem transferConnection_of_eq_dual (hself : ψ ≠ Ω.dual ψ)
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)} (hc : c.2.1 = Ω.dual ψ) :
    Ω.transferConnection μ ψ c = (c.1, c.2.1, Ω.tiedBoundary μ c.2.2) := by
  obtain ⟨p, ν, r⟩ := c
  subst hc
  simp [transferConnection_def, hself.symm]

/-- Relocating a connection outside $`\{\psi, \Delta(\psi)\}` leaves it unchanged. -/
theorem transferConnection_of_ne
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)}
    (h₁ : c.2.1 ≠ ψ) (h₂ : c.2.1 ≠ Ω.dual ψ) :
    Ω.transferConnection μ ψ c = c := by
  obtain ⟨p, ν, r⟩ := c
  simp_all [transferConnection_def]

/-- Relocating a connection commutes with passing to the dual connection
({lean}`c.2.2`, $`\Delta`({lean}`c.2.1`), {lean}`c.1`). -/
theorem transferConnection_dual
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    Ω.transferConnection μ ψ (c.2.2, Ω.dual c.2.1, c.1) =
      ((Ω.transferConnection μ ψ c).2.2, Ω.dual (Ω.transferConnection μ ψ c).2.1,
        (Ω.transferConnection μ ψ c).1) := by
  simp only [transferConnection_def, Ω.dual_involutive.eq_iff, Ω.dual_involutive ψ]

/-- Relocating connections along {lean}`μ` is injective on {lean}`Ω.connections` when {lean}`Ω` is
formally consistent and every connection through {lean}`ψ` has its {lean}`ψ`-boundary
{lean}`μ`-tied. -/
theorem IsFormallyConsistent.injOn_transferConnection (hΩ : Ω.IsFormallyConsistent)
    (hc : ∀ c ∈ Ω.connections, c.2.1 = ψ → ∃ q, Ω.IsTiedTo μ c.1 q) :
    Set.InjOn (Ω.transferConnection μ ψ) Ω.connections := by
  rintro ⟨p₁, ν₁, r₁⟩ hc₁ ⟨p₂, ν₂, r₂⟩ hc₂ heq
  rw [transferConnection_def, transferConnection_def, Prod.mk.injEq, Prod.mk.injEq] at heq
  obtain ⟨hp, rfl, hr⟩ := heq
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · by_cases h₁ : ν₁ = ψ
    · subst ν₁
      simp only [ite_true] at hp
      exact hΩ.injOn_tiedBoundary (hc _ hc₁ rfl) (hc _ hc₂ rfl) hp
    · simpa [h₁] using hp
  · by_cases h₂ : ν₁ = Ω.dual ψ
    · subst ν₁
      simp only [ite_true] at hr
      have hd₁ : (r₁, ψ, p₁) ∈ Ω.connections := by
        simpa [Ω.dual_involutive ψ] using Ω.dual_mem_connections _ hc₁
      have hd₂ : (r₂, ψ, p₂) ∈ Ω.connections := by
        simpa [Ω.dual_involutive ψ] using Ω.dual_mem_connections _ hc₂
      exact hΩ.injOn_tiedBoundary (hc _ hd₁ rfl) (hc _ hd₂ rfl) hr
    · simpa [h₂] using hr

section Consistent

variable (hΩ : Ω.IsFormallyConsistent) (h : Ω.IsTransferable μ ψ)

include hΩ h in
/-- The transferred left end-point of {lean}`ψ` strictly precedes its transferred right end-point.
-/
private theorem transferLeft_lt_transferRight :
    (if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.left ψ)
      else Ω.tiedBoundary μ (Ω.right ψ)) <
    (if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.right ψ)
      else Ω.tiedBoundary μ (Ω.left ψ)) := by
  split_ifs with hs
  · exact hΩ.lt_of_isTiedTo_of_sign_eq hs h.isTiedTo_tiedBoundary_left
      h.isTiedTo_tiedBoundary_right (Ω.left_lt_right ψ)
  · exact hΩ.lt_of_isTiedTo_of_sign_ne hs h.isTiedTo_tiedBoundary_left
      h.isTiedTo_tiedBoundary_right (Ω.left_lt_right ψ)

include hΩ h in
/-- For a boundary connection $`(p, \psi, r)` through {lean}`ψ`, {forward_lean}`tiedBoundary μ p`
lies strictly between the transferred end-points of {lean}`ψ`. -/
private theorem transferLeft_lt_tiedBoundary_lt_transferRight
    {p r : Fin (Ω.numItems + 1)} (hc : (p, ψ, r) ∈ Ω.connections) :
    (if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.left ψ)
      else Ω.tiedBoundary μ (Ω.right ψ)) < Ω.tiedBoundary μ p ∧
    Ω.tiedBoundary μ p <
      (if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.right ψ)
        else Ω.tiedBoundary μ (Ω.left ψ)) := by
  obtain ⟨hp₁, hp₂, -, -⟩ := Ω.bounds_of_mem_connections _ hc
  have hp_tied := h.isTiedTo_tiedBoundary_of_mem_connections hc rfl
  split_ifs with hs
  · exact ⟨hΩ.lt_of_isTiedTo_of_sign_eq hs h.isTiedTo_tiedBoundary_left hp_tied hp₁,
      hΩ.lt_of_isTiedTo_of_sign_eq hs hp_tied h.isTiedTo_tiedBoundary_right hp₂⟩
  · exact ⟨hΩ.lt_of_isTiedTo_of_sign_ne hs hp_tied h.isTiedTo_tiedBoundary_right hp₂,
      hΩ.lt_of_isTiedTo_of_sign_ne hs h.isTiedTo_tiedBoundary_left hp_tied hp₁⟩

-- Reducible, so that the items and base indices of the result are reducibly those of `Ω`.
/-- *ET2 (Transferring a base).* Transfer the variable base {lean}`ψ` along the carrier {lean}`μ`
onto $`\Delta(\mu)`: {lean}`ψ` moves to
$`[\operatorname{tiedBoundary}(\mu, \alpha(\psi)), \operatorname{tiedBoundary}(\mu, \beta(\psi))]`
with sign $`\varepsilon(\psi)` when $`\varepsilon(\mu) = \varepsilon(\Delta\mu)`, and to
$`[\operatorname{tiedBoundary}(\mu, \beta(\psi)), \operatorname{tiedBoundary}(\mu, \alpha(\psi))]`
with sign $`\neg \varepsilon(\psi)` otherwise; boundary connections through {lean}`ψ` and
$`\Delta(\psi)` are relocated by {name}`transferConnection`. -/
abbrev transferBase : GenEq A where
  numItems := Ω.numItems
  numBases := Ω.numBases
  left ν := if ν = ψ then
      if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.left ψ)
      else Ω.tiedBoundary μ (Ω.right ψ)
    else Ω.left ν
  right ν := if ν = ψ then
      if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.right ψ)
      else Ω.tiedBoundary μ (Ω.left ψ)
    else Ω.right ν
  left_lt_right ν := by
    by_cases hν : ν = ψ
    · simp only [hν, ite_true]
      exact transferLeft_lt_transferRight hΩ h
    · simp only [hν, ite_false]
      exact Ω.left_lt_right ν
  sign ν := if ν = ψ then
      if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.sign ψ else !Ω.sign ψ
    else Ω.sign ν
  dual := Ω.dual
  dual_involutive := Ω.dual_involutive
  constBases := Ω.constBases
  connections := Ω.connections.image (Ω.transferConnection μ ψ)
  bounds_of_mem_connections c' hc' := by
    have hfst : ∀ {p ν r}, (p, ν, r) ∈ Ω.connections →
        (if ν = ψ then if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.left ψ)
            else Ω.tiedBoundary μ (Ω.right ψ) else Ω.left ν) <
          (if ν = ψ then Ω.tiedBoundary μ p else p) ∧
        (if ν = ψ then Ω.tiedBoundary μ p else p) <
          (if ν = ψ then if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.right ψ)
            else Ω.tiedBoundary μ (Ω.left ψ) else Ω.right ν) := by
      intro p ν r hc
      by_cases hν : ν = ψ
      · subst hν
        simpa only [ite_true] using transferLeft_lt_tiedBoundary_lt_transferRight hΩ h hc
      · obtain ⟨hp₁, hp₂, -, -⟩ := Ω.bounds_of_mem_connections _ hc
        simpa only [hν, ite_false] using ⟨hp₁, hp₂⟩
    obtain ⟨⟨p, ν, r⟩, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨h₁, h₂⟩ := hfst hc
    obtain ⟨h₃, h₄⟩ := hfst (p := r) (ν := Ω.dual ν) (r := p) (Ω.dual_mem_connections _ hc)
    simp only [Ω.dual_involutive.eq_iff] at h₃ h₄
    simpa only [transferConnection_fst, transferConnection_snd_fst, transferConnection_snd_snd,
      Ω.dual_involutive.eq_iff] using ⟨h₁, h₂, h₃, h₄⟩
  dual_mem_connections c' hc' := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    exact Finset.mem_image.2 ⟨(c.2.2, Ω.dual c.2.1, c.1), Ω.dual_mem_connections c hc,
      Ω.transferConnection_dual c⟩

/-- The left end-point of the transferred base {lean}`ψ`. -/
theorem left_transferBase_self : (Ω.transferBase hΩ h).left ψ =
    if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.left ψ)
    else Ω.tiedBoundary μ (Ω.right ψ) :=
  ite_eq_left rfl

/-- The left end-point of any base other than {lean}`ψ` is unchanged by {name}`transferBase`. -/
theorem left_transferBase_of_ne {ν : Fin Ω.numBases} (hν : ν ≠ ψ) :
    (Ω.transferBase hΩ h).left ν = Ω.left ν :=
  ite_eq_right hν

/-- The right end-point of the transferred base {lean}`ψ`. -/
theorem right_transferBase_self : (Ω.transferBase hΩ h).right ψ =
    if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.tiedBoundary μ (Ω.right ψ)
    else Ω.tiedBoundary μ (Ω.left ψ) :=
  ite_eq_left rfl

/-- The right end-point of any base other than {lean}`ψ` is unchanged by {name}`transferBase`. -/
theorem right_transferBase_of_ne {ν : Fin Ω.numBases} (hν : ν ≠ ψ) :
    (Ω.transferBase hΩ h).right ν = Ω.right ν :=
  ite_eq_right hν

/-- The sign of the transferred base {lean}`ψ`: unchanged when
$`\varepsilon(\mu) = \varepsilon(\Delta\mu)`, flipped otherwise. -/
theorem sign_transferBase_self : (Ω.transferBase hΩ h).sign ψ =
    if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.sign ψ else !Ω.sign ψ :=
  ite_eq_left rfl

/-- The sign of any base other than {lean}`ψ` is unchanged by {name}`transferBase`. -/
theorem sign_transferBase_of_ne {ν : Fin Ω.numBases} (hν : ν ≠ ψ) :
    (Ω.transferBase hΩ h).sign ν = Ω.sign ν :=
  ite_eq_right hν

/-- When $`\psi \ne \Delta(\psi)`, after transferring {lean}`ψ` along {lean}`μ`, {lean}`ψ` and
$`\Delta(\psi)` have equal signs if and only if their original sign agreement matches that of
{lean}`μ` and $`\Delta(\mu)`. -/
theorem sign_transferBase_eq_sign_dual_iff (hself : ψ ≠ Ω.dual ψ) :
    (Ω.transferBase hΩ h).sign ψ = (Ω.transferBase hΩ h).sign (Ω.dual ψ) ↔
      (Ω.sign ψ = Ω.sign (Ω.dual ψ) ↔ Ω.sign μ = Ω.sign (Ω.dual μ)) := by
  rw [sign_transferBase_self, sign_transferBase_of_ne hΩ h hself.symm]
  split_ifs with hs
  · simp [hs]
  · cases Ω.sign ψ <;> cases Ω.sign (Ω.dual ψ) <;> simp [hs]

/-- The transferred base {lean}`ψ` starts at or after $`\alpha(\Delta\mu)`. -/
theorem left_dual_le_left_transferBase :
    Ω.left (Ω.dual μ) ≤ (Ω.transferBase hΩ h).left ψ := by
  rw [left_transferBase_self]
  split_ifs
  exacts [h.isTiedTo_tiedBoundary_left.left_dual_le, h.isTiedTo_tiedBoundary_right.left_dual_le]

/-- The transferred base {lean}`ψ` ends at or before $`\beta(\Delta\mu)`. -/
theorem right_transferBase_le_right_dual :
    (Ω.transferBase hΩ h).right ψ ≤ Ω.right (Ω.dual μ) := by
  rw [right_transferBase_self]
  split_ifs
  exacts [h.isTiedTo_tiedBoundary_right.le_right_dual, h.isTiedTo_tiedBoundary_left.le_right_dual]

/-- Sections $`[i, j]` only depend on the items, which {name}`transferBase` keeps. -/
@[simp]
theorem sectionItems_transferBase (i j : ℕ) :
    (Ω.transferBase hΩ h).sectionItems i j = Ω.sectionItems i j := by
  ext k
  simp

/-- After transferring {lean}`ψ` along {lean}`μ`, the section of {lean}`ψ` is contained in
$`\Delta(\mu)`. -/
theorem baseItems_transferBase_subset_dual :
    (Ω.transferBase hΩ h).baseItems ψ ⊆ Ω.baseItems (Ω.dual μ) := by
  rw [baseItems_def, baseItems_def, sectionItems_transferBase,
    Ω.sectionItems_subset_sectionItems_iff ((Ω.transferBase hΩ h).left_lt_right ψ)
      ((Ω.transferBase hΩ h).right ψ).is_le]
  exact ⟨left_dual_le_left_transferBase hΩ h, right_transferBase_le_right_dual hΩ h⟩

/-- The section of items of any base other than {lean}`ψ` is unchanged by {name}`transferBase`. -/
theorem baseItems_transferBase_of_ne {ν : Fin Ω.numBases} (hν : ν ≠ ψ) :
    (Ω.transferBase hΩ h).baseItems ν = Ω.baseItems ν := by
  simp [baseItems_def, hν]

/-- Transferring {lean}`ψ` along {lean}`μ` inserts {lean}`ψ` into the variable bases containing
$`h_k` when $`h_k` lies in the transferred section of {lean}`ψ`, and erases {lean}`ψ` otherwise. -/
theorem filter_mem_baseItems_transferBase (k : Fin Ω.numItems) :
    ({ν | k ∈ (Ω.transferBase hΩ h).baseItems ν} : Finset (Fin Ω.numBases)) =
      if k ∈ (Ω.transferBase hΩ h).baseItems ψ then
        insert ψ ({ν | k ∈ Ω.baseItems ν} : Finset (Fin Ω.numBases))
      else
        ({ν | k ∈ Ω.baseItems ν} : Finset (Fin Ω.numBases)).erase ψ := by
  ext ν
  split_ifs with hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hν : ν = ψ
    · subst ν
      exact ⟨fun _ => Or.inl rfl, fun _ => hk⟩
    · rw [baseItems_transferBase_of_ne hΩ h hν]
      exact ⟨Or.inr, fun h' => h'.resolve_left hν⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hν : ν = ψ
    · subst ν
      exact ⟨fun hmem => absurd hmem hk, fun h' => absurd rfl h'.1⟩
    · rw [baseItems_transferBase_of_ne hΩ h hν]
      exact ⟨fun hmem => ⟨hν, hmem⟩, And.right⟩

/-- If $`h_k` belongs to {lean}`ψ` in {lean}`Ω` but not in {lean}`Ω.transferBase hΩ h`, transferring
{lean}`ψ` along {lean}`μ` decreases its degree by $`1`. -/
theorem degree_transferBase_add_one {k : Fin Ω.numItems} (hkψ : k ∈ Ω.baseItems ψ)
    (hk : k ∉ (Ω.transferBase hΩ h).baseItems ψ) :
    (Ω.transferBase hΩ h).degree k + 1 = Ω.degree k := by
  have hmem : ψ ∈ ({ν | k ∈ Ω.baseItems ν} : Finset (Fin Ω.numBases)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hkψ⟩
  rw [degree_def, degree_def, filter_mem_baseItems_transferBase hΩ h k, ite_eq_right hk,
    add_right_comm, Finset.card_erase_add_one hmem]

/-- If $`h_k` belongs to {lean}`ψ` in {lean}`Ω.transferBase hΩ h` but not in {lean}`Ω`, transferring
{lean}`ψ` along {lean}`μ` increases its degree by $`1`. -/
theorem degree_transferBase_eq_degree_add_one {k : Fin Ω.numItems} (hkψ : k ∉ Ω.baseItems ψ)
    (hk : k ∈ (Ω.transferBase hΩ h).baseItems ψ) :
    (Ω.transferBase hΩ h).degree k = Ω.degree k + 1 := by
  have hnotMem : ψ ∉ ({ν | k ∈ Ω.baseItems ν} : Finset (Fin Ω.numBases)) :=
    fun hmem => hkψ (Finset.mem_filter.1 hmem).2
  rw [degree_def, degree_def, filter_mem_baseItems_transferBase hΩ h k, ite_eq_left hk,
    Finset.card_insert_of_notMem hnotMem, add_right_comm]

/-- If $`h_k` belongs to {lean}`ψ` neither in {lean}`Ω` nor in {lean}`Ω.transferBase hΩ h`,
transferring {lean}`ψ` along {lean}`μ` leaves its degree unchanged. -/
theorem degree_transferBase_of_notMem {k : Fin Ω.numItems} (hkψ : k ∉ Ω.baseItems ψ)
    (hk : k ∉ (Ω.transferBase hΩ h).baseItems ψ) :
    (Ω.transferBase hΩ h).degree k = Ω.degree k := by
  have hnotMem : ψ ∉ ({ν | k ∈ Ω.baseItems ν} : Finset (Fin Ω.numBases)) :=
    fun hmem => hkψ (Finset.mem_filter.1 hmem).2
  rw [degree_def, degree_def, filter_mem_baseItems_transferBase hΩ h k, ite_eq_right hk,
    Finset.erase_eq_of_notMem hnotMem]

/-- If $`h_k` belongs to {lean}`ψ` both in {lean}`Ω` and in {lean}`Ω.transferBase hΩ h`,
transferring {lean}`ψ` along {lean}`μ` leaves its degree unchanged. -/
theorem degree_transferBase_of_mem {k : Fin Ω.numItems} (hkψ : k ∈ Ω.baseItems ψ)
    (hk : k ∈ (Ω.transferBase hΩ h).baseItems ψ) :
    (Ω.transferBase hΩ h).degree k = Ω.degree k := by
  have hmem : ψ ∈ ({ν | k ∈ Ω.baseItems ν} : Finset (Fin Ω.numBases)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hkψ⟩
  rw [degree_def, degree_def, filter_mem_baseItems_transferBase hΩ h k, ite_eq_left hk,
    Finset.insert_eq_of_mem hmem]

/-- Transferring {lean}`ψ` along {lean}`μ` preserves the degree of $`h_k` if and only if $`h_k`
belongs to the transferred section of {lean}`ψ` exactly when it belongs to {lean}`ψ` in {lean}`Ω`.
-/
theorem degree_transferBase_eq_degree_iff {k : Fin Ω.numItems} :
    (Ω.transferBase hΩ h).degree k = Ω.degree k ↔
      (k ∈ (Ω.transferBase hΩ h).baseItems ψ ↔ k ∈ Ω.baseItems ψ) := by
  by_cases hk : k ∈ (Ω.transferBase hΩ h).baseItems ψ <;> by_cases hkψ : k ∈ Ω.baseItems ψ
  · exact iff_of_true (degree_transferBase_of_mem hΩ h hkψ hk) ⟨fun _ => hkψ, fun _ => hk⟩
  · have hdeg := degree_transferBase_eq_degree_add_one hΩ h hkψ hk
    exact iff_of_false (by omega) (fun hiff => hkψ (hiff.1 hk))
  · have hdeg := degree_transferBase_add_one hΩ h hkψ hk
    exact iff_of_false (by omega) (fun hiff => hk (hiff.2 hkψ))
  · exact iff_of_true (degree_transferBase_of_notMem hΩ h hkψ hk)
      ⟨fun h' => absurd h' hk, fun h' => absurd h' hkψ⟩

/-- Transferring a variable base preserves constant items. -/
@[simp]
theorem isConstantItem_transferBase {k : Fin Ω.numItems} :
    (Ω.transferBase hΩ h).IsConstantItem k ↔ Ω.IsConstantItem k := by
  simp only [isConstantItem_iff]

/-- Transferring a variable base preserves free items: the carrier {lean}`μ` and its dual
$`\Delta(\mu)` still cover the old and new sections of {lean}`ψ`. -/
@[simp]
theorem isFreeItem_transferBase {k : Fin Ω.numItems} :
    (Ω.transferBase hΩ h).IsFreeItem k ↔ Ω.IsFreeItem k := by
  simp only [isFreeItem_iff, isConstantItem_transferBase]
  refine and_congr_left fun _ => ⟨fun hk ν => ?_, fun hk ν => ?_⟩
  · by_cases hν : ν = ψ
    · subst ν
      exact fun hm => (baseItems_transferBase_of_ne hΩ h h.ne_carrier.symm ▸ hk μ)
        (h.baseItems_subset hm)
    · exact baseItems_transferBase_of_ne hΩ h hν ▸ hk ν
  · by_cases hν : ν = ψ
    · subst ν
      exact fun hm => hk (Ω.dual μ) (baseItems_transferBase_subset_dual hΩ h hm)
    · exact (baseItems_transferBase_of_ne hΩ h hν).symm ▸ hk ν

/-- Transferring a variable base preserves open boundaries: any boundary crossing {lean}`ψ` before
or after the transfer also crosses {lean}`μ` or $`\Delta(\mu)`. -/
@[simp]
theorem isOpenBoundary_transferBase {i : Fin (Ω.numItems + 1)} :
    (Ω.transferBase hΩ h).IsOpenBoundary i ↔ Ω.IsOpenBoundary i := by
  rw [isOpenBoundary_iff, isOpenBoundary_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ν, hνc⟩
    rw [crosses_iff] at hνc
    by_cases hν : ν = ψ
    · subst ν
      exact ⟨Ω.dual μ, (crosses_iff _).2 ⟨(left_dual_le_left_transferBase hΩ h).trans_lt hνc.1,
        hνc.2.trans_le (right_transferBase_le_right_dual hΩ h)⟩⟩
    · rw [left_transferBase_of_ne hΩ h hν, right_transferBase_of_ne hΩ h hν] at hνc
      exact ⟨ν, (crosses_iff _).2 hνc⟩
  · rintro ⟨ν, hνc⟩
    rw [crosses_iff] at hνc
    by_cases hν : ν = ψ
    · subst ν
      refine ⟨μ, (crosses_iff _).2 ?_⟩
      rw [left_transferBase_of_ne hΩ h h.ne_carrier.symm,
        right_transferBase_of_ne hΩ h h.ne_carrier.symm]
      exact ⟨h.left_le.trans_lt hνc.1, hνc.2.trans_le h.right_le⟩
    · refine ⟨ν, (crosses_iff _).2 ?_⟩
      rwa [left_transferBase_of_ne hΩ h hν, right_transferBase_of_ne hΩ h hν]

/-- Transferring a variable base preserves closed boundaries. -/
@[simp]
theorem isClosedBoundary_transferBase {i : Fin (Ω.numItems + 1)} :
    (Ω.transferBase hΩ h).IsClosedBoundary i ↔ Ω.IsClosedBoundary i := by
  rw [← not_isOpenBoundary, ← not_isOpenBoundary, isOpenBoundary_transferBase]

/-- Transferring a variable base preserves closed sections. -/
@[simp]
theorem isClosedSection_transferBase {i j : Fin (Ω.numItems + 1)} :
    (Ω.transferBase hΩ h).IsClosedSection i j ↔ Ω.IsClosedSection i j := by
  simp only [isClosedSection_iff, isClosedBoundary_transferBase, isOpenBoundary_transferBase]

/-- Transferring a variable base preserves the set $`\Sigma_{\Omega}` of closed sections. -/
@[simp]
theorem closedSections_transferBase :
    (Ω.transferBase hΩ h).closedSections = Ω.closedSections := by
  ext s
  simp

/-- Transferring a variable base preserves the closed section of every item. -/
@[simp]
theorem closedSectionOfItem_transferBase (k : Fin Ω.numItems) :
    (Ω.transferBase hΩ h).closedSectionOfItem k = Ω.closedSectionOfItem k := by
  rw [closedSectionOfItem_eq_iff, closedSections_transferBase, sectionItems_transferBase]
  exact Ω.closedSectionOfItem_eq_iff.1 rfl

/-- After transferring {lean}`ψ` along {lean}`μ`, the closed section of {lean}`ψ` is the closed
section of $`\Delta(\mu)`. -/
@[simp]
theorem closedSectionOfBase_transferBase_self :
    (Ω.transferBase hΩ h).closedSectionOfBase ψ = Ω.closedSectionOfBase (Ω.dual μ) := by
  rw [closedSectionOfBase_eq_iff, closedSections_transferBase, sectionItems_transferBase]
  exact ⟨Ω.closedSectionOfBase_mem_closedSections (Ω.dual μ),
    (baseItems_transferBase_subset_dual hΩ h).trans
      (Ω.baseItems_subset_sectionItems_closedSectionOfBase (Ω.dual μ))⟩

/-- Transferring {lean}`ψ` along {lean}`μ` preserves the closed section of every variable base other
than {lean}`ψ`. -/
theorem closedSectionOfBase_transferBase_of_ne {ν : Fin Ω.numBases} (hν : ν ≠ ψ) :
    (Ω.transferBase hΩ h).closedSectionOfBase ν = Ω.closedSectionOfBase ν := by
  rw [closedSectionOfBase_eq_iff, closedSections_transferBase, sectionItems_transferBase,
    baseItems_transferBase_of_ne hΩ h hν]
  exact Ω.closedSectionOfBase_eq_iff.1 rfl

/-- The boundary connections of {lean}`Ω.transferBase hΩ h` are obtained by applying
{forward_lean}`transferConnection μ ψ` to the connections of {lean}`Ω`. -/
theorem connections_transferBase :
    (Ω.transferBase hΩ h).connections = Ω.connections.image (Ω.transferConnection μ ψ) :=
  (rfl)

/-- Membership in the boundary connections of {lean}`Ω.transferBase hΩ h`. -/
theorem mem_connections_transferBase
    {c' : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)} :
    c' ∈ (Ω.transferBase hΩ h).connections ↔
      ∃ c ∈ Ω.connections, Ω.transferConnection μ ψ c = c' := by
  rw [connections_transferBase, Finset.mem_image]

/-- Away from $`\{\psi, \Delta(\psi)\}`, {name}`transferBase` leaves membership in
{name}`connections` unchanged.
-/
theorem mem_connections_transferBase_of_ne
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)}
    (h₁ : c.2.1 ≠ ψ) (h₂ : c.2.1 ≠ Ω.dual ψ) :
    c ∈ (Ω.transferBase hΩ h).connections ↔ c ∈ Ω.connections := by
  rw [mem_connections_transferBase]
  refine ⟨?_, fun hc => ⟨c, hc, transferConnection_of_ne h₁ h₂⟩⟩
  rintro ⟨c₀, hc₀, rfl⟩
  rw [transferConnection_snd_fst] at h₁ h₂
  rwa [transferConnection_of_ne h₁ h₂]

/-- Transferring a base preserves the number of boundary connections. -/
theorem card_connections_transferBase :
    (Ω.transferBase hΩ h).connections.card = Ω.connections.card := by
  rw [connections_transferBase]
  exact Finset.card_image_of_injOn
    (hΩ.injOn_transferConnection h.exists_isTiedTo_of_mem_connections)

/-- Away from $`\{\psi, \Delta(\psi)\}`, {name}`transferBase` preserves ties. -/
theorem isTiedTo_transferBase_of_ne {ν : Fin Ω.numBases} {p q : Fin (Ω.numItems + 1)}
    (h₁ : ν ≠ ψ) (h₂ : ν ≠ Ω.dual ψ) :
    (Ω.transferBase hΩ h).IsTiedTo ν p q ↔ Ω.IsTiedTo ν p q := by
  have hd : Ω.dual ν ≠ ψ := mt Ω.dual_involutive.eq_iff.1 h₂
  simp [isTiedTo_iff, mem_connections_transferBase_of_ne hΩ h (c := (p, ν, q)) h₁ h₂, h₁, hd]

/-- Away from $`\{\psi, \Delta(\psi)\}`, {name}`transferBase` leaves {name}`tiedBoundary` unchanged.
-/
theorem tiedBoundary_transferBase_of_ne {ν : Fin Ω.numBases} (p : Fin (Ω.numItems + 1))
    (h₁ : ν ≠ ψ) (h₂ : ν ≠ Ω.dual ψ) :
    (Ω.transferBase hΩ h).tiedBoundary ν p = Ω.tiedBoundary ν p := by
  by_cases hex : ∃ q, Ω.IsTiedTo ν p q
  · have hex' : ∃ q, (Ω.transferBase hΩ h).IsTiedTo ν p q := by
      simpa only [isTiedTo_transferBase_of_ne hΩ h h₁ h₂] using hex
    have ht := (isTiedTo_transferBase_of_ne hΩ h h₁ h₂).1 (isTiedTo_tiedBoundary_iff.2 hex')
    exact (hΩ.tiedBoundary_eq ht).symm
  · have hex' : ¬ ∃ q, (Ω.transferBase hΩ h).IsTiedTo ν p q := by
      simpa only [isTiedTo_transferBase_of_ne hΩ h h₁ h₂] using hex
    rw [tiedBoundary_of_not_exists hex', tiedBoundary_of_not_exists hex]

/-- For any carrier $`\mu' \notin \{\psi, \Delta(\psi)\}` and any base $`\psi' \ne \psi`,
transferability of {lean}`ψ'` along {lean}`μ'` in {lean}`Ω.transferBase hΩ h` is equivalent to
transferability of {lean}`ψ'` along {lean}`μ'` in {lean}`Ω`. -/
theorem isTransferable_transferBase_of_ne {μ' ψ' : Fin Ω.numBases}
    (hμ'₁ : μ' ≠ ψ) (hμ'₂ : μ' ≠ Ω.dual ψ) (hne : ψ' ≠ ψ) :
    (Ω.transferBase hΩ h).IsTransferable μ' ψ' ↔ Ω.IsTransferable μ' ψ' := by
  have htied : ∀ {p q}, (Ω.transferBase hΩ h).IsTiedTo μ' p q ↔ Ω.IsTiedTo μ' p q :=
    isTiedTo_transferBase_of_ne hΩ h hμ'₁ hμ'₂
  rw [isTransferable_iff, isTransferable_iff, left_transferBase_of_ne hΩ h hne,
    right_transferBase_of_ne hΩ h hne]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (exists_congr fun _ => htied) <|
      and_congr (exists_congr fun _ => htied) ?_
  rw [connections_transferBase, Finset.forall_mem_image]
  refine forall₂_congr fun c _ => ?_
  rw [transferConnection_snd_fst]
  refine imp_congr_right fun hc => ?_
  rw [transferConnection_fst, ite_eq_right (hc ▸ hne)]
  exact exists_congr fun _ => htied

end Consistent

/-- Transferring {lean}`ψ` along {lean}`μ` preserves transferability of any other base
$`\psi' \ne \psi` along {lean}`μ`. -/
theorem IsTransferable.transferBase {ψ' : Fin Ω.numBases} (h' : Ω.IsTransferable μ ψ')
    (hΩ : Ω.IsFormallyConsistent) (h : Ω.IsTransferable μ ψ) (hne : ψ' ≠ ψ) :
    (Ω.transferBase hΩ h).IsTransferable μ ψ' :=
  (isTransferable_transferBase_of_ne hΩ h h.ne_carrier.symm h.dual_ne_carrier.symm hne).2 h'

end TransferBase

end GenEq

end TauCeti
