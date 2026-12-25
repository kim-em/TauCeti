/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# The Appell–Humbert datum of degree $`r` of a polarized period map

Let $`x = (\beta_Y, Q, B)` be a polarized period map for PEL data $`D`
({name}`TauCeti.PolarizedPeriodMap`), with Riemann form $`E_B`, lattices $`\Lambda_S` over subgroups
$`S \subseteq T_n`, the subgroups $`\Lambda \subseteq T` of $`D`, its padded norm $`r` and the
$`r`-torsion $`T[r]` of $`T`; $`\Lambda_{T[r]} = \{u : r u \in \Lambda_0\}` lies in
$`\Lambda_{\Lambda}`. The *datum of degree $`r`* is $`r (B, \chi_D)` for $`\Lambda_{T[r]}`
({forward (full := TauCeti.PolarizedPeriodMap.paddedAppellHumbertData)}`paddedAppellHumbertData`);
its theta functions include the $`r`-fold products of theta functions of $`(B, \chi_D)`. Then:

* the dual of $`\Lambda_{T[r]}` for the Riemann form $`r E_B` is $`\Lambda_T`, the dual of
  $`\Lambda_0` for $`E_B`;
* for each unitary character $`\psi` of $`\Lambda_{T[r]}`, the twist by $`\psi` has theta dimension
  $`\sqrt{[}T : T[r]]`.

These results supply the lattice and dimension inputs of Riemann's theta relation
({name (scope := "TauCeti.Analysis.Complex.AppellHumbert.RiemannRelation")}`TauCeti.AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod`),
where $`r` is the weighted degree of products of theta coordinates. That such products lie in one
twisted theta space of this datum is not proved here.

## Main definitions and results

* {forward}`TauCeti.PolarizedPeriodMap.paddedAppellHumbertData`: the positive datum
  $`r (B, \chi_D)`.
* {forward}`TauCeti.PolarizedPeriodMap.dualSubmodule_riemannForm_paddedAppellHumbertData`: the dual
  of $`\Lambda_{T[r]}` for $`r E_B` is $`\Lambda_T`.
* {forward (full := TauCeti.PolarizedPeriodMap.finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq)}`finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq`:
  the dimension $`\sqrt{[}T : T[r]]`.

## Attribution

Adapted from the proof of the grh-lean theorem on Riemann's theta relation for theta tori (file
[src/Lib/Shimura/ThetaNormality/RiemannRelation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean),
the folder
[grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
grh-lean,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean,
commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- *The Appell–Humbert datum of degree $`r`*: $`r (B, \chi_D)` for the lattice $`\Lambda_{T[r]}`,
which lies in $`\Lambda_{\Lambda}`, with form $`r B` and semicharacter $`\chi_D^r`. -/
def paddedAppellHumbertData : AppellHumbertData (x.latticeOver D.rTorsion) :=
  D.paddedNorm • x.appellHumbertData _ (x.latticeOver_mono D.rTorsion_le_lagrangian)

/-- The datum of degree $`r` is $`r (B, \chi_D)`. -/
theorem paddedAppellHumbertData_def : x.paddedAppellHumbertData =
    D.paddedNorm • x.appellHumbertData _ (x.latticeOver_mono D.rTorsion_le_lagrangian) := (rfl)

/-- The form of the datum of degree $`r` is $`r B`. -/
@[simp]
theorem form_paddedAppellHumbertData : x.paddedAppellHumbertData.form = D.paddedNorm • x.form := by
  rw [paddedAppellHumbertData_def, AppellHumbertData.form_nsmul, form_appellHumbertData]

/-- The Riemann form of the datum of degree $`r` is $`r E_B`. -/
@[simp]
theorem riemannForm_paddedAppellHumbertData :
    x.paddedAppellHumbertData.riemannForm = D.paddedNorm • x.form.riemannForm := by
  rw [AppellHumbertData.riemannForm_eq_form_riemannForm, form_paddedAppellHumbertData,
    ContinuousLinearMap.riemannForm_nsmul]

/-- The semicharacter of the datum of degree $`r` is $`\chi_D^r`,
$`\chi_D(l) = \exp(\pi i E_B(\beta_1(l), l))`.
-/
@[simp]
theorem semichar_paddedAppellHumbertData_apply (l : x.latticeOver D.rTorsion) :
    x.paddedAppellHumbertData.semichar l = Circle.exp
      (Real.pi * x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l) l) ^
        D.paddedNorm := by
  rw [paddedAppellHumbertData_def, AppellHumbertData.semichar_nsmul, Pi.pow_apply,
    semichar_appellHumbertData_apply]

/-- The datum of degree $`r` is positive. -/
theorem isPositive_paddedAppellHumbertData : x.paddedAppellHumbertData.IsPositive :=
  (x.isPositive_appellHumbertData _).nsmul D.paddedNorm_ne_zero

/-- *The dual of $`\Lambda_{T[r]}`* for the Riemann form $`r E_B` of the datum of degree $`r` is
$`\Lambda_T`. -/
theorem dualSubmodule_riemannForm_paddedAppellHumbertData :
    x.paddedAppellHumbertData.riemannForm.dualSubmodule (x.latticeOver D.rTorsion) =
      x.latticeOver D.dualTorsion := by
  rw [riemannForm_paddedAppellHumbertData, ← x.dualSubmodule_periodLattice]
  exact LinearMap.BilinForm.dualSubmodule_nsmul_eq _ (Nat.cast_ne_zero.mpr D.paddedNorm_ne_zero)
    fun _ ↦ mem_latticeOver_rTorsion_iff

/-- *The dimension of the theta functions of degree $`r`.* For a unitary character {lean}`ψ` of
$`\Lambda_{T[r]}`, the squared dimension for the datum of degree $`r` twisted by {lean}`ψ` is
$`[T : T[r]]`. -/
theorem finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq
    (ψ : AddChar (x.latticeOver D.rTorsion) Circle) :
    finrank ℂ (x.paddedAppellHumbertData + AppellHumbertData.ofAddChar ψ).thetaSpace ^ 2 =
      D.rTorsion.relIndex D.dualTorsion := by
  have := x.finiteDimensional
  have hT := D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion
  have := x.discreteTopology_latticeOver hT
  have := x.isZLattice_latticeOver hT
  rw [x.isPositive_paddedAppellHumbertData.finrank_thetaSpace_add_ofAddChar ψ,
    x.isPositive_paddedAppellHumbertData.finrank_thetaSpace_sq,
    dualSubmodule_riemannForm_paddedAppellHumbertData, relIndex_latticeOver]

end TauCeti.PolarizedPeriodMap
