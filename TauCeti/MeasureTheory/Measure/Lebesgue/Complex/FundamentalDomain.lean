/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit cube of $`\mathbb{C}^{\iota}`

The real basis of $`\mathbb{C}^{\iota}` formed by the vectors $`e_i` and $`i e_i` is
{name}`Pi.basis` applied to the constant family {name}`Complex.basisOneI`. Its fundamental domain
is the unit cube
$`\{z \mid 0 \le \operatorname{Re} z_i < 1,\ 0 \le \operatorname{Im} z_i < 1\}`, of Lebesgue measure
one ({forward}`Complex.volume_fundamentalDomain_pi_basisOneI`). This is the normalization through
which the covolume of a lattice in $`\mathbb{C}^{\iota}` can be computed from the determinant of a
real basis, as Mathlib's
{name (scope := "Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic")}`NumberField.mixedEmbedding.volume_fundamentalDomain_stdBasis`
does for the mixed space of a number field.
-/

public section

open MeasureTheory

namespace Complex

/-- The fundamental domain of the real basis $`(e_i, i e_i)` of $`\mathbb{C}^{\iota}`, the unit
cube, has Lebesgue measure one. -/
theorem volume_fundamentalDomain_pi_basisOneI {ι : Type*} [Fintype ι] :
    volume (ZSpan.fundamentalDomain (Pi.basis fun _ : ι ↦ basisOneI)) = 1 := by
  -- `volume` on `ι → ℂ` is the Haar measure of this basis, which gives its cell measure one.
  have : (Pi.basis fun _ : ι ↦ basisOneI).addHaar = volume := by
    simp only [Module.Basis.addHaar_pi, addHaar_basisOneI, volume_pi]
  rw [← this, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _),
    Module.Basis.addHaar_self]

end Complex
