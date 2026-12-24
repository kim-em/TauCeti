/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Domains for the Appell and Horn series

The domains of absolute convergence of the Appell series, defined independently of the series
themselves:

* {forward}`Complex.appellBidisc`: $`\max(\|x\|, \|y\|) < 1`, for Appell's $`F_1`, $`F_3` and Horn's
  $`G_2`;
* {forward}`Complex.appellSimplex`: $`\|x\| + \|y\| < 1`, for Appell's $`F_2`;
* {forward}`Complex.appellF4Domain`: $`\sqrt{\|}x\| + \sqrt{\|}y\| < 1`, for Appell's $`F_4`.

Each domain has a membership criterion and is open. Exchanging the coordinates preserves the bidisc
and the simplex ({forward}`Complex.mem_appellBidisc_swap`,
{forward}`Complex.mem_appellSimplex_swap`). The domains are nested {forward}`Complex.appellF4Domain`
$`\subseteq` {forward}`Complex.appellSimplex` $`\subseteq` {forward}`Complex.appellBidisc`
({forward}`Complex.appellF4Domain_subset_appellSimplex`,
{forward}`Complex.appellSimplex_subset_appellBidisc`).
-/

public section

namespace Complex

/-- $`\max(\|x\|, \|y\|) < 1`, the bidisc on which Appell's $`F_1`, $`F_3` and Horn's $`G_2`
converge. -/
def appellBidisc : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

@[simp] theorem mem_appellBidisc {p : ℂ × ℂ} : p ∈ appellBidisc ↔ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := (Iff.rfl)

/-- Exchanging the coordinates preserves the Appell bidisc. -/
theorem mem_appellBidisc_swap {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    (y, x) ∈ appellBidisc :=
  mem_appellBidisc.2 (mem_appellBidisc.1 h).symm

theorem isOpen_appellBidisc : IsOpen appellBidisc :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- $`\|x\| + \|y\| < 1`, the simplex on which Appell's $`F_2` converges. -/
def appellSimplex : Set (ℂ × ℂ) := {p | ‖p.1‖ + ‖p.2‖ < 1}

@[simp] theorem mem_appellSimplex {p : ℂ × ℂ} : p ∈ appellSimplex ↔ ‖p.1‖ + ‖p.2‖ < 1 :=
  (Iff.rfl)

/-- Exchanging the coordinates preserves the Appell simplex. -/
theorem mem_appellSimplex_swap {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    (y, x) ∈ appellSimplex := by
  simpa only [mem_appellSimplex, add_comm] using h

theorem isOpen_appellSimplex : IsOpen appellSimplex :=
  isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const

/-- $`\sqrt{\|}x\| + \sqrt{\|}y\| < 1`, the domain on which Appell's $`F_4` converges. -/
def appellF4Domain : Set (ℂ × ℂ) := {p | √‖p.1‖ + √‖p.2‖ < 1}

@[simp] theorem mem_appellF4Domain {p : ℂ × ℂ} : p ∈ appellF4Domain ↔ √‖p.1‖ + √‖p.2‖ < 1 :=
  (Iff.rfl)

theorem isOpen_appellF4Domain : IsOpen appellF4Domain :=
  isOpen_lt (continuous_fst.norm.sqrt.add continuous_snd.norm.sqrt) continuous_const

/-- The simplex $`\|x\| + \|y\| < 1` lies in the bidisc. -/
theorem appellSimplex_subset_appellBidisc : appellSimplex ⊆ appellBidisc := fun p hp => by
  rw [mem_appellSimplex] at hp
  exact ⟨by linarith [norm_nonneg p.2], by linarith [norm_nonneg p.1]⟩

/-- The domain $`\sqrt{\|}x\| + \sqrt{\|}y\| < 1` of $`F_4` lies in the simplex:
$`\|x\| + \|y\| \le (\sqrt{\|}x\| + \sqrt{\|}y\|)^2`. -/
theorem appellF4Domain_subset_appellSimplex : appellF4Domain ⊆ appellSimplex := fun p hp => by
  rw [mem_appellF4Domain] at hp
  rw [mem_appellSimplex, ← Real.sq_sqrt (norm_nonneg p.1), ← Real.sq_sqrt (norm_nonneg p.2)]
  have h₁ := Real.sqrt_nonneg ‖p.1‖
  have h₂ := Real.sqrt_nonneg ‖p.2‖
  nlinarith

end Complex
