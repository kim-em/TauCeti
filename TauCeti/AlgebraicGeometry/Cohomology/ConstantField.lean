/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology over the field of constants

Let $`X` be a scheme over a field $`k` whose ring of global functions
$`\kappa = \Gamma(X, \mathcal{O}_X)` is a field, for instance a reduced connected scheme universally
closed over $`k`
({name}`AlgebraicGeometry.Scheme.isField_globalSections_of_isReduced_of_connectedSpace`), such as an
irreducible component of the special fibre of a proper model of a curve with its reduced structure.
Every cohomology group $`H^i(X, M)` is a vector space over $`\kappa`
({name}`AlgebraicGeometry.Scheme.Modules.cohomologyModule`), and its $`k`-structure is the
restriction of scalars along $`k \to \kappa`. Since $`H^0(X, \mathcal{O}_X) = \kappa` is
one-dimensional over $`\kappa`
({name}`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_cohomology_zero_trivial_eq_one`),
the tower law reads

$`\dim_k H^i(X, M) = \dim_k H^0(X, \mathcal{O}_X) \cdot \dim_{\kappa} H^i(X, M)`.

In particular $`\dim_k H^0(X, \mathcal{O}_X) = [\kappa : k]` divides the $`k`-dimension of every
cohomology group and every truncated Euler characteristic over $`k`. For the components $`C_i` of
the special fibre of a regular model this is the weight $`w_i = [\kappa_i : k]` of the numerical
type, and the genus of $`C_i` over its constant field is
$`g_i = \dim_{\kappa_i} H^1(C_i, \mathcal{O}_{C_i})`, with
$`\dim_k H^1(C_i, \mathcal{O}_{C_i}) = w_i g_i`.

Unlike
{name (scope := "TauCeti.AlgebraicGeometry.Cohomology.FieldTower")}`AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_mul`,
which starts from a factorization of the structure morphism through $`\operatorname{Spec} \kappa`
for a separately given field $`\kappa`, the statements here use the canonical action of the global
functions on cohomology, so that no structure morphism to
$`\operatorname{Spec} \Gamma(X, \mathcal{O}_X)` has to be chosen. No finiteness hypothesis is
needed, since both sides use Mathlib's {name (full := Module.finrank)}`finrank`, which is zero on an
infinite-dimensional space.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_zero_trivial_of_universallyClosed`:
  $`H^0(X, \mathcal{O}_X)` is finite-dimensional for integral schemes universally closed and locally
  of finite type over a field.
* {forward}`AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul`:
  $`\dim_k H^i(X, M) = \dim_k H^0(X, \mathcal{O}_X) \cdot \dim_{\kappa} H^i(X, M)` when
  $`\kappa = \Gamma(X, \mathcal{O}_X)` is a field.
* {forward}`AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_trivial_dvd_finrank_cohomology`
  and
  {forward}`AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_trivial_dvd_eulerCharBelow`:
  the resulting divisibilities.
* {forward}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_mul_finrank_cohomology_zero_trivial`:
  for two unrelated structures of $`X` over fields $`k` and $`\kappa`,
  $`\chi_k(M) \cdot \dim_{\kappa} H^0(X, \mathcal{O}_X) = \dim_k H^0(X, \mathcal{O}_X) \cdot \chi_{\kappa}(M)`.

## References

* [The Stacks Project, Section 55.8](https://stacks.math.columbia.edu/tag/0C6Y), for the weights
  $`w_i = [\kappa_i : k]` and genera $`g_i = \dim_{\kappa_i} H^1(C_i, \mathcal{O}_{C_i})` of the
  components of a numerical type.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- The zeroth cohomology of the structure sheaf of an integral scheme universally closed and
locally of finite type over a field is finite-dimensional over that field. -/
theorem finiteDimensional_cohomology_zero_trivial_of_universallyClosed (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsIntegral X] [UniversallyClosed (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : Algebra k Γ(X, ⊤) := (baseRingToGlobalSections k X).toAlgebra
  have : Module.Finite k Γ(M, ⊤) :=
    finite_baseRingToGlobalSections X k
  exact Module.Finite.equiv ((trivialCohomologyBaseLinearEquiv k X 0).trans
    (cohomologyZeroBaseLinearEquiv k X M)).symm

/-- *The tower law over the constant field.* If the ring $`\kappa = \Gamma(X, \mathcal{O}_X)` of
global functions of a scheme over a field {lean}`k` is a field, then
$`\dim_k H^i(X, M) = \dim_k H^0(X, \mathcal{O}_X) \cdot \dim_{\kappa} H^i(X, M)` for every sheaf of
modules {lean}`M` and every degree {lean}`i`. -/
theorem finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (i : ℕ) :
    finrank k (Cohomology M i) =
      finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) *
        finrank Γ(X, ⊤) (Cohomology M i) := by
  let _ : Algebra k Γ(X, ⊤) := (baseRingToGlobalSections k X).toAlgebra
  let _ := hX.toField
  have : Nonempty X := not_isEmpty_iff.mp fun _ ↦ not_subsingleton Γ(X, ⊤) inferInstance
  -- The base field acts on cohomology through the global functions.
  have (N : X.Modules) (j : ℕ) : IsScalarTower k Γ(X, ⊤) (Cohomology N j) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  rw [← Module.finrank_mul_finrank k Γ(X, ⊤) (Cohomology M i),
    ← Module.finrank_mul_finrank k Γ(X, ⊤) (Cohomology (InvertibleSheaf.trivial X).obj 0),
    finrank_globalSections_cohomology_zero_trivial_eq_one, mul_one]

/-- If the global functions of a scheme over a field {lean}`k` form a field, then
$`\dim_k H^0(X, \mathcal{O}_X)` divides the dimension over {lean}`k` of every cohomology group of
every sheaf of modules. -/
theorem finrank_cohomology_zero_trivial_dvd_finrank_cohomology
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (i : ℕ) :
    finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) ∣ finrank k (Cohomology M i) :=
  ⟨_, finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k hX M i⟩

/-- If the global functions of a scheme over a field {lean}`k` form a field, then
$`\dim_k H^0(X, \mathcal{O}_X)` divides every truncated Euler characteristic over {lean}`k`. -/
theorem finrank_cohomology_zero_trivial_dvd_eulerCharBelow
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (n : ℕ) :
    (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) ∣ eulerCharBelow k X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ]
    exact ih.add ((Int.natCast_dvd_natCast.mpr
      (finrank_cohomology_zero_trivial_dvd_finrank_cohomology k hX M n)).mul_left _)

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))]

/-- *Truncated Euler characteristics over two base fields.* If the global functions of {lean}`X`
form a field, then for two structures of {lean}`X` over fields {lean}`k` and {lean}`κ`, which need
not be related,
$`\chi_k(M) \cdot \dim_{\kappa} H^0(X, \mathcal{O}_X) = \dim_k H^0(X, \mathcal{O}_X) \cdot \chi_{\kappa}(M)`
for every truncation. Both sides are
$`\dim_k H^0(X, \mathcal{O}_X) \cdot \dim_{\kappa} H^0(X, \mathcal{O}_X)` times the truncated Euler
characteristic over the constant field $`\Gamma(X, \mathcal{O}_X)`. -/
theorem eulerCharBelow_mul_finrank_cohomology_zero_trivial
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (n : ℕ) :
    eulerCharBelow k X M n * finrank κ (Cohomology (InvertibleSheaf.trivial X).obj 0) =
      finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) * eulerCharBelow κ X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ,
      finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k hX M n,
      finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul κ hX M n]
    push_cast
    linear_combination ih

end AlgebraicGeometry.Scheme.Modules

end
