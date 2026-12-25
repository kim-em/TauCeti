/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero counts of primitive Dirichlet entire completions and rational Hecke L-functions

Combining the zero-count bridge between the entire completion of
{name}`TauCeti.LFunctions.dirichletData` and {name}`DirichletCharacter.LFunction`
({name (full := TauCeti.LFunctions.zeroCount_dirichletData_entireCompletion_eq_LFunction_inter)}`zeroCount_dirichletData_entireCompletion_eq_LFunction_inter`)
with the rational Hecke-to-Dirichlet $`L`-function dictionary
({module}`TauCeti.NumberTheory.LFunctions.Hecke.Dirichlet` and
{name}`TauCeti.PrimitiveDirichletCharacter.heckeLFunctionC_toPrimitiveRayClassCharacter_eventuallyEq`
in {module}`TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass`) identifies critical-strip
zero counts of primitive Dirichlet entire completions with those of rational presented Hecke
$`L`-functions {name}`TauCeti.LFunctions.heckeLFunctionC`.

## Main results

* {forward}`TauCeti.LFunctions.zeroCount_dirichletData_entireCompletion_eq_heckeLFunctionC_inter`:
  zero-count comparison for $`\operatorname{toPrimitiveRayClassCharacter}(\psi)`
  ({forward_lean (ns := TauCeti.LFunctions)}`(ψ : TauCeti.PrimitiveDirichletCharacter)`).
* {forward}`TauCeti.LFunctions.zeroCount_zetaEntireCompletion_eq_heckeLFunctionC_one_inter`:
  zero-count comparison between {forward_lean (ns := TauCeti.LFunctions)}`zetaEntireCompletion` and
  {forward_lean (ns := TauCeti.LFunctions)}`heckeLFunctionC (1 : PrimitiveRayClassCharacter ℚ).character`.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapters 12 and 14.
-/

public section

open DirichletCharacter Set

namespace TauCeti.LFunctions

/-- *For every primitive Dirichlet bundle {lean}`ψ` (including the trivial bundle $`1` mod $`1`),
the zero count of {lean}`(dirichletData ψ.character ψ.isPrimitive).entireCompletion` on {lean}`R`
equals the zero count of the Hecke L-function of
$`\operatorname{toPrimitiveRayClassCharacter}(\psi)` on $`R \cap \{0 < \operatorname{Re}(s) < 1\}`.*
-/
theorem zeroCount_dirichletData_entireCompletion_eq_heckeLFunctionC_inter
    (ψ : PrimitiveDirichletCharacter) (R : Set ℂ) :
    zeroCount (dirichletData ψ.character ψ.isPrimitive).entireCompletion univ R =
      zeroCount
        (heckeLFunctionC (PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter ψ).character)
        univ (R ∩ {s | s.re ∈ Ioo 0 1}) := by
  rw [zeroCount_dirichletData_entireCompletion_eq_LFunction_inter ψ.character ψ.isPrimitive R,
    zeroCount_congr_nhdsNE fun s _ ↦
      (ψ.heckeLFunctionC_toPrimitiveRayClassCharacter_eventuallyEq s).symm]

/-- *For the trivial primitive ray class character {lean}`1 : PrimitiveRayClassCharacter ℚ`, the
zero count of {name}`zetaEntireCompletion` on {lean}`R` equals the zero count of
{lean}`heckeLFunctionC (1 : PrimitiveRayClassCharacter ℚ).character` on
$`R \cap \{0 < \operatorname{Re}(s) < 1\}`.* -/
theorem zeroCount_zetaEntireCompletion_eq_heckeLFunctionC_one_inter (R : Set ℂ) :
    zeroCount zetaEntireCompletion univ R =
      zeroCount (heckeLFunctionC (1 : PrimitiveRayClassCharacter ℚ).character)
        univ (R ∩ {s | s.re ∈ Ioo 0 1}) := by
  have h := zeroCount_dirichletData_entireCompletion_eq_heckeLFunctionC_inter 1 R
  rwa [dirichletData_entireCompletion_eq_zetaEntireCompletion_of_eq_one _ _
      PrimitiveDirichletCharacter.character_one,
    PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter_one] at h

end TauCeti.LFunctions
