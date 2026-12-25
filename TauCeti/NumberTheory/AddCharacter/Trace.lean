/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive characters composed with traces along a tower

For a tower $`F \subseteq K \subseteq L` and an additive character $`\psi` of $`F`, the character
$`\psi \circ \operatorname{Tr}_{L/F}` of $`L` is obtained in two steps, as
$`(\psi \circ \operatorname{Tr}_{K/F}) \circ \operatorname{Tr}_{L/K}`. Over finite fields, with
$`\psi` a character of the prime field, this says that the characters
$`\psi_k = \psi \circ \operatorname{Tr}_{k/\mathbb{F}_p}` used by the finite Fourier transform are
compatible with extension of the base field: $`\psi_{k'} = \psi_k \circ \operatorname{Tr}_{k'/k}`.

A character of the form $`\psi(x) = \zeta^{\operatorname{Tr}(x)}` of a finite field $`F` of
characteristic $`p`, with $`\operatorname{Tr}` the trace to $`\mathbb{F}_p`, forces $`\zeta^p = 1`:
the trace is surjective, so $`\zeta` is a value of $`\psi`, and $`p` kills $`F`.

## Main results

* {forward}`AddChar.compAddMonoidHom_trace_compAddMonoidHom_trace`: for a tower of free extensions
  $`F \subseteq K \subseteq L`, the character $`\psi \circ \operatorname{Tr}_{L/F}` is
  $`(\psi \circ \operatorname{Tr}_{K/F}) \circ \operatorname{Tr}_{L/K}`.
* {forward}`AddChar.pow_eq_one_of_apply_eq_pow_trace`: if $`\psi(x) = \zeta^{\operatorname{Tr}(x)}`
  for a character $`\psi` of a finite field of characteristic $`p`, then $`\zeta^p = 1`.
-/

public section

namespace AddChar

/-- *Transitivity of trace characters.* For a tower $`F \subseteq K \subseteq L` of free extensions,
the character $`\psi \circ \operatorname{Tr}_{L/F}` of {lean}`L` is
$`(\psi \circ \operatorname{Tr}_{K/F}) \circ \operatorname{Tr}_{L/K}`. -/
@[simp]
theorem compAddMonoidHom_trace_compAddMonoidHom_trace {F K L M : Type*} [CommRing F] [CommRing K]
    [CommRing L] [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [Module.Free F K] [Module.Free K L] [Monoid M] (ψ : AddChar F M) :
    (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom).compAddMonoidHom
        (Algebra.trace K L).toAddMonoidHom =
      ψ.compAddMonoidHom (Algebra.trace F L).toAddMonoidHom := by
  ext x
  simp [TauCeti.Algebra.trace_trace_of_free]

/-- If an additive character {lean}`ψ` of a finite field {lean}`F` of characteristic {lean}`p` is
$`\psi(x) = \zeta^{\operatorname{Tr}(x)}`, with $`\operatorname{Tr}` the trace to $`\mathbb{F}_p`,
then $`\zeta^p = 1`. -/
theorem pow_eq_one_of_apply_eq_pow_trace {p : ℕ} [Fact p.Prime] {F M : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Monoid M] {ψ : AddChar F M} {ζ : M}
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val) : ζ ^ p = 1 := by
  have : CharP F p := charP_of_injective_algebraMap' (ZMod p) p
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) F 1
  -- `ζ = ψ x` for an `x` of trace `1`, and the values of `ψ` are `p`-th roots of unity.
  have h : ψ x = ζ := by simp [hψ, hx, ZMod.val_one]
  exact h ▸ ψ.pow_char_eq_one p x

end AddChar
