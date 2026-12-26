/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
import scripts.DocRoles

set_option doc.verso true

/-!
# Lowest $`K`-type parameter combinatorics for discrete series

For a signature $`s : n \to \alpha` and an injective ordering $`l : n \to \mathbb{Z}` satisfying the
parity condition that $`l(a) + \operatorname{card}(n) - 1` is even (in particular any
{name}`TauCeti.DiscreteSeries.HasGap` for $`\mathrm{gap}`, $`s`, $`l`), the integer shift
$`\operatorname{paramAddRho}(l, a) = (l(a) + \operatorname{twoRhoOn}(l, (i, j) \mapsto \mathrm{True}, a)) / 2`
and the integer lowest $`K`-type
$`\operatorname{lowestKType}(s, l, a) = \operatorname{paramAddRho}(l, a) - \operatorname{twoRhoOn}(l, (i, j) \mapsto s(i) = s(j), a)`
satisfy the exact doubled identities {forward}`TauCeti.two_mul_paramAddRho`,
{forward}`TauCeti.two_mul_lowestKType`, and
{forward}`TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`.

## Main definitions

* {forward}`TauCeti.paramAddRho`: the integer shift
  $`(l(a) + \operatorname{twoRhoOn}(l, (i, j) \mapsto \mathrm{True}, a)) / 2`.
* {forward}`TauCeti.lowestKType`: the integer lowest $`K`-type
  $`\operatorname{paramAddRho}(l) - 2\rho_c`.

## Main results

* {forward}`TauCeti.paramAddRho_def`, {forward}`TauCeti.lowestKType_def`: unfolding lemmas for
  {forward (full := TauCeti.paramAddRho)}`paramAddRho` and
  {forward (full := TauCeti.lowestKType)}`lowestKType`.
* {forward}`TauCeti.two_mul_paramAddRho`, {forward}`TauCeti.two_mul_lowestKType`,
  {forward}`TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`: exact doubled identities for
  {forward (full := TauCeti.paramAddRho)}`paramAddRho` and
  {forward (full := TauCeti.lowestKType)}`lowestKType` under injectivity and parity
  ({name (full := TauCeti.DiscreteSeries.HasGap)}`HasGap`).

## Provenance

Adapted from the source's integer shift definition, the source's lowest K-type definition (in its
HCParam namespace), the source's doubled identity for the integer shift, and the source's doubled
identity for the lowest K-type
([src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean))
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
expressed over {name}`TauCeti.twoRhoOn` and {name}`TauCeti.DiscreteSeries.HasGap`.
-/

public section

namespace TauCeti

open Finset

variable {n : Type*} [Fintype n]

/-- The integer shift $`(l a + 2\rho a) / 2`, where $`2\rho` = {lean}`twoRhoOn l (fun _ _ ↦ True)`
is the sum of all positive roots for the ordering {lean}`l`. When {lean}`l` is injective and
$`l(a) \equiv \operatorname{card}(n) - 1 \pmod{2}`, the division by $`2` is exact
({forward}`TauCeti.two_mul_paramAddRho`).
-/
def paramAddRho (l : n → ℤ) (a : n) : ℤ :=
  (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2

/-- Unfolding lemma for {name}`paramAddRho`. -/
theorem paramAddRho_def (l : n → ℤ) (a : n) :
    paramAddRho l a = (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2 :=
  (rfl)

/-- The integer *lowest $`K`-type* $`\Lambda = \operatorname{paramAddRho}(l) - 2\rho_c` attached to
a signature $`s : n \to \alpha` and ordering $`l : n \to \mathbb{Z}`, where $`2\rho_c` =
{lean}`twoRhoOn l (fun i j ↦ s i = s j)` is the sum of the compact roots positive for {lean}`l`. -/
def lowestKType {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) : ℤ :=
  paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a

/-- Unfolding lemma for {name}`lowestKType`. -/
theorem lowestKType_def {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) :
    lowestKType s l a = paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a :=
  (rfl)

/-- When $`l : n \to \mathbb{Z}` is injective and {lean}`Even (l a + Fintype.card n - 1)`, the
division by $`2` in {lean}`paramAddRho l a` is exact:
{lean}`2 * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a`. -/
theorem two_mul_paramAddRho {l : n → ℤ} (hl : Function.Injective l) (a : n)
    (hpar : Even (l a + Fintype.card n - 1)) :
    2 * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a := by
  have heven : Even (l a + twoRhoOn l (fun _ _ ↦ True) a) := by
    have h := hpar.add (even_twoRhoOn_top_add_card_sub_one hl a)
    have h2 : Even (2 * ((Fintype.card n : ℤ) - 1)) := even_two_mul _
    have heq : l a + twoRhoOn l (fun _ _ ↦ True) a =
        (l a + Fintype.card n - 1 + (twoRhoOn l (fun _ _ ↦ True) a + Fintype.card n - 1)) -
          2 * ((Fintype.card n : ℤ) - 1) := by omega
    rw [heq]
    exact h.sub h2
  rw [paramAddRho_def, Int.mul_ediv_cancel' heven.two_dvd]

/-- Exact doubled identity for {lean}`lowestKType s l`: when {lean}`l` is injective and
{lean}`Even (l a + Fintype.card n - 1)`,
{lean}`2 * lowestKType s l a = l a + twoRhoOn l (fun _ _ ↦ True) a`
{lean}`  - 2 * twoRhoOn l (fun i j ↦ s i = s j) a`. -/
theorem two_mul_lowestKType {α : Type*} [DecidableEq α] (s : n → α) {l : n → ℤ}
    (hl : Function.Injective l) (a : n) (hpar : Even (l a + Fintype.card n - 1)) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a := by
  rw [lowestKType_def, mul_sub, two_mul_paramAddRho hl a hpar]

/-- Exact doubled identity for {lean}`lowestKType s l` on any
{name (full := TauCeti.DiscreteSeries.HasGap)}`HasGap` parameter $`(s, l)`. -/
theorem DiscreteSeries.HasGap.two_mul_lowestKType {gap : ℕ} {s : n → ℤˣ} {l : n → ℤ}
    (hg : DiscreteSeries.HasGap gap s l) (a : n) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a :=
  TauCeti.two_mul_lowestKType s hg.injective a (hg.parity a)

end TauCeti
