/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Invariants
public import TauCeti.Examples.Dynamics.HardSphere.Contact.Scatter
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: momentum and energy under contact scattering and reversal

At the outgoing contact state of {name}`TauCeti.Examples.HardSphere.outgoing` ($`\varepsilon = 1`,
$`x_0 = (1, 0)`, $`x_1 = 0`, $`v_0 = (1, 0)`, $`v_1 = 0`) the total momentum is $`P = (1, 0)` and
the kinetic energy is $`H = 1/2` ({forward}`TauCeti.Examples.HardSphere.totalMomentum_outgoing`,
{forward}`TauCeti.Examples.HardSphere.kineticEnergy_outgoing`, obtained from the reversed state
through the general reversal laws).

* The reversed velocities $`(0, (-1, 0))` have $`P = (-1, 0)` and $`H = 1/2`
  ({forward}`TauCeti.Examples.HardSphere.totalMomentum_reversal_outgoing`,
  {forward}`TauCeti.Examples.HardSphere.kineticEnergy_reversal_outgoing`).
* The contact scattering without the sign, $`\sigma_M V = (0, (1, 0))`, keeps $`P = (1, 0)`
  ({forward}`TauCeti.Examples.HardSphere.totalMomentum_contactScatter_outgoing`): the sign in
  $`\mathcal{R}` is what reverses the momentum.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

/-- *Check: the reversal reverses the momentum*: the reversed velocities $`(0, (-1, 0))` have
$`P = (-1, 0)`. -/
theorem totalMomentum_reversal_outgoing :
    totalMomentum (fun i ↦ (reversal 2 1 outgoing i).2) = -e₀ := by
  obtain ⟨h₀, h₁⟩ := reversal_outgoing
  rw [totalMomentum_def, Fin.sum_univ_two, h₀, h₁]
  simp

/-- *Check: the reversal keeps the energy*: the reversed velocities have $`H = 1/2`. -/
theorem kineticEnergy_reversal_outgoing :
    kineticEnergy (fun i ↦ (reversal 2 1 outgoing i).2) = 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := reversal_outgoing
  rw [kineticEnergy_def, Fin.sum_univ_two, h₀, h₁]
  simp

/-- The total momentum of the outgoing contact state is $`(1, 0)`, read off from that of its
reversal by {name}`TauCeti.HardSphere.totalMomentum_reversal`. -/
theorem totalMomentum_outgoing : totalMomentum (fun i ↦ (outgoing i).2) = e₀ := by
  have h := totalMomentum_reversal (d := 2) 1 outgoing
  rwa [totalMomentum_reversal_outgoing, neg_inj, eq_comm] at h

/-- The kinetic energy of the outgoing contact state is $`1/2`, read off from that of its
reversal by {name}`TauCeti.HardSphere.kineticEnergy_reversal`. -/
theorem kineticEnergy_outgoing : kineticEnergy (fun i ↦ (outgoing i).2) = 1 / 2 := by
  rw [← kineticEnergy_reversal (d := 2) 1, kineticEnergy_reversal_outgoing]

/-- *Check: the sign is needed.* The contact scattering alone, $`\sigma_M V = (0, (1, 0))`, keeps
$`P = (1, 0)`. -/
theorem totalMomentum_contactScatter_outgoing :
    totalMomentum (fun i ↦ (contactScatter 2 1 outgoing i).2) = e₀ := by
  obtain ⟨h₀, h₁⟩ := contactScatter_outgoing
  simp [totalMomentum_def, Fin.sum_univ_two, h₀, h₁]

end TauCeti.Examples.HardSphere
