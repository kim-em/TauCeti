/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue field of the completion of a local ring

Let $`R` be a Noetherian local ring with maximal ideal $`\mathfrak{m}` and $`\mathfrak{m}`-adic
completion $`\hat{R}`. The canonical map $`R \to \hat{R}` induces an isomorphism on residue fields
({name}`AdicCompletion.residueField_map_bijective`). This file packages it as the $`R`-algebra
equivalence {forward}`TauCeti.AdicCompletion.residueFieldEquiv`, and records that the residue field
of $`\hat{R}` is $`\mathfrak{m}`-power torsion over $`R`
({forward}`TauCeti.AdicCompletion.mem_primaryComponent_maximalIdeal_residueField`).

## Main results

* {forward}`TauCeti.AdicCompletion.residueFieldEquiv`: the $`R`-algebra equivalence
  $`\operatorname{ResidueField}(R) \simeq \operatorname{ResidueField}(\hat{R})` (as $`R`-algebras)
  induced by $`R \to \hat{R}`.
* {forward}`TauCeti.AdicCompletion.residueFieldEquiv_apply`:
  {forward (full := TauCeti.AdicCompletion.residueFieldEquiv)}`residueFieldEquiv` agrees with
  {name}`IsLocalRing.ResidueField.map` of {name}`algebraMap` from $`R` to $`\hat{R}`.
* {forward}`TauCeti.AdicCompletion.mem_primaryComponent_maximalIdeal_residueField`: the residue
  field of $`\hat{R}` is $`\mathfrak{m}`-power torsion over $`R`.
-/

public section

open IsLocalRing

namespace TauCeti.AdicCompletion

section

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The {lean}`R`-algebra equivalence
$`\operatorname{ResidueField}(R) \simeq \operatorname{ResidueField}(\hat{R})` (as $`R`-algebras)
induced by $`R \to \hat{R}`. -/
noncomputable def residueFieldEquiv (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ResidueField R ≃ₐ[R] ResidueField (AdicCompletion (maximalIdeal R) R) :=
  have : IsLocalHom (Algebra.ofId R (AdicCompletion (maximalIdeal R) R)) :=
    ⟨IsLocalHom.map_nonunit (f := algebraMap R (AdicCompletion (maximalIdeal R) R))⟩
  AlgEquiv.ofBijective
    (ResidueField.mapAlgHom (Algebra.ofId R (AdicCompletion (maximalIdeal R) R)))
    (_root_.AdicCompletion.residueField_map_bijective R)

/-- {name}`residueFieldEquiv` agrees with {name}`ResidueField.map` of the canonical map
$`R \to \hat{R}`. -/
@[simp]
theorem residueFieldEquiv_apply (x : ResidueField R) :
    residueFieldEquiv R x =
      ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The residue field of {lean}`AdicCompletion (maximalIdeal R) R` is {lean}`(maximalIdeal R)`-power
torsion over {lean}`R` (in fact annihilated by {lean}`maximalIdeal R`). -/
theorem mem_primaryComponent_maximalIdeal_residueField
    (x : ResidueField (AdicCompletion (maximalIdeal R) R)) :
    x ∈ (maximalIdeal R).primaryComponent
      (ResidueField (AdicCompletion (maximalIdeal R) R)) := by
  have htop : (maximalIdeal (AdicCompletion (maximalIdeal R) R)).primaryComponent
      (ResidueField (AdicCompletion (maximalIdeal R) R)) = ⊤ := by
    have h := Ideal.primaryComponent_quotient_pow_eq_top
      (maximalIdeal (AdicCompletion (maximalIdeal R) R)) 1
    rw [pow_one] at h
    exact h
  rw [← Ideal.mem_primaryComponent_map_iff (S := AdicCompletion (maximalIdeal R) R),
    ← _root_.AdicCompletion.maximalIdeal_eq_map, htop]
  exact Submodule.mem_top

end

end TauCeti.AdicCompletion
