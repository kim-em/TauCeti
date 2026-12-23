/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology of skyscraper sheaves of residue fields

For a point $`x` of a scheme $`X` over a field $`k`, the zeroth cohomology of the skyscraper sheaf
$`\kappa(x)_x` is its residue field $`\kappa(x)`. Its dimension over $`k` is therefore the residue
degree $`[\kappa(x) : k]`. Since $`\kappa(x)_x` is flasque, its higher cohomology vanishes.
Consequently all of its cohomology is finite-dimensional when $`\kappa(x)` is finite over $`k`, and
its Euler characteristic is $`[\kappa(x) : k]`.

## Main declarations

* {forward (full := AlgebraicGeometry.Scheme.finrank_cohomology_zero_skyscraperResidueField)}`Scheme.finrank_cohomology_zero_skyscraperResidueField`:
  the dimension of $`H^0(X, \kappa(x)_x)` is the residue degree $`[\kappa(x) : k]`;
* {forward (full := AlgebraicGeometry.Scheme.finiteDimensional_cohomology_skyscraperResidueField)}`Scheme.finiteDimensional_cohomology_skyscraperResidueField`:
  if the residue degree is nonzero, the cohomology of $`\kappa(x)_x` is finite-dimensional in every
  degree;
* {forward (full := AlgebraicGeometry.Scheme.eulerCharBelow_skyscraperResidueField)}`Scheme.eulerCharBelow_skyscraperResidueField`:
  the Euler characteristic $`\chi(X, \kappa(x)_x)` is the residue degree $`[\kappa(x) : k]`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

open Scheme

variable {X : Scheme.{u}}

section Base

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- *The dimension of the global sections of a skyscraper sheaf.* Over a field {lean}`k`, the zeroth
cohomology $`H^0(X, \kappa(x)_x) = \kappa(x)` has dimension the residue degree $`[\kappa(x) : k]` of
the structure morphism at {lean}`x` (which is $`0` by convention when $`\kappa(x)` is infinite over
{lean}`k`). -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.finrank_cohomology_zero_skyscraperResidueField (x : X) :
    Module.finrank k Γ(skyscraperResidueField x, ⊤) =
      (X ↘ Spec (.of k)).residueDegree x := by
  let f := X ↘ Spec (.of k)
  let : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  rw [Scheme.Hom.residueDegree, Module.finrank, Module.finrank]
  congr 1
  have hx : x ∈ (⊤ : X.Opens) := trivial
  refine rank_eq_of_equiv_equiv _ (skyscraperResidueFieldEquiv x hx)
    (ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x))) fun c s ↦ ?_
  rw [Scheme.Modules.base_smul_globalSections, skyscraperResidueFieldEquiv_smul,
    Algebra.smul_def, RingHom.algebraMap_toAlgebra, CommRingCat.comp_apply,
    Scheme.Γevaluation_naturality_apply, Scheme.Modules.baseRingToGlobalSections_apply]

/-- At a point whose residue field is finite over {lean}`k`, the skyscraper sheaf $`\kappa(x)_x` has
finite-dimensional cohomology in every degree: $`\kappa(x)` in degree zero and $`0` above. -/
theorem _root_.AlgebraicGeometry.Scheme.finiteDimensional_cohomology_skyscraperResidueField {x : X}
    (hx : (X ↘ Spec (.of k)).residueDegree x ≠ 0) (i : ℕ) :
    FiniteDimensional k (Scheme.Modules.Cohomology (skyscraperResidueField x) i) := by
  cases i with
  | zero =>
    refine Module.finite_of_finrank_pos ?_
    rw [(Scheme.Modules.cohomologyZeroBaseLinearEquiv k X _).finrank_eq,
      finrank_cohomology_zero_skyscraperResidueField]
    exact Nat.pos_of_ne_zero hx
  | succ i => infer_instance

/-- *The Euler characteristic of a skyscraper sheaf.* Over a field {lean}`k`, the Euler
characteristic $`\chi(X, \kappa(x)_x) = \dim H^0 - \dim H^1` of the skyscraper sheaf of the residue
field at {lean}`x` is the residue degree $`[\kappa(x) : k]`. -/
@[simp high]
theorem _root_.AlgebraicGeometry.Scheme.eulerCharBelow_skyscraperResidueField (x : X) :
    Scheme.Modules.eulerCharBelow k X (skyscraperResidueField x) 2 =
      (X ↘ Spec (.of k)).residueDegree x := by
  rw [Scheme.Modules.eulerCharBelow_two,
    Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections,
    finrank_cohomology_zero_skyscraperResidueField, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, sub_zero]

end Base

end

end AlgebraicGeometry

end TauCeti
