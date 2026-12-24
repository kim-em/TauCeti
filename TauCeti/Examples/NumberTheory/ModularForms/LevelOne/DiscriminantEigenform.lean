/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform

set_option doc.verso true

/-!
# Checks for the normalization of the Hecke eigenvalues of $`\Delta`

The first coefficients of $`\Delta` are
$`(\tau(1), \tau(2), \tau(3), \tau(4), \tau(6)) = (1, -24, 252, -1472, -6048)`. They fix the
arithmetic normalization of the Hecke eigenvalues: the prime-power recurrence, with the power
$`p^{k - 1}` of weight $`12`, gives $`\tau(4) = \tau(2)^2 - 2^{11} = 576 - 2048`, and coprime
multiplicativity gives $`\tau(6) = \tau(2) \tau(3) = -24 \cdot 252`
({name}`TauCeti.ModularForm.discriminant_qExpansion_coeff_four` and
{name}`TauCeti.ModularForm.discriminant_qExpansion_coeff_six`).
-/

open UpperHalfPlane ModularForm TauCeti.ModularForm

namespace TauCeti.Examples.DiscriminantEigenform

/-- `(τ(1), τ(2), τ(3), τ(4), τ(6)) = (1, -24, 252, -1472, -6048)`. -/
example : (qExpansion 1 discriminant).coeff 1 = 1 ∧ (qExpansion 1 discriminant).coeff 2 = -24 ∧
    (qExpansion 1 discriminant).coeff 3 = 252 ∧ (qExpansion 1 discriminant).coeff 4 = -1472 ∧
    (qExpansion 1 discriminant).coeff 6 = -6048 :=
  ⟨discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two,
    discriminant_qExpansion_coeff_three, discriminant_qExpansion_coeff_four,
    discriminant_qExpansion_coeff_six⟩

end TauCeti.Examples.DiscriminantEigenform
