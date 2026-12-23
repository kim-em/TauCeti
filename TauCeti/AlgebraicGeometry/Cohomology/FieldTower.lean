/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology over a tower of base fields

Let $`\kappa / k` be an extension of fields and let $`X` be a scheme over $`\kappa`, regarded as a
scheme over $`k` through $`\operatorname{Spec} \kappa \longrightarrow \operatorname{Spec} k`. The
cohomology groups $`H^i(X, M)` of a sheaf of modules on $`X` are then vector spaces over both
fields, and the $`k`-structure is the restriction of the $`\kappa`-structure
({name (full := AlgebraicGeometry.Scheme.Modules.isScalarTower_cohomology_of_comp_eq)}`Scheme.Modules.isScalarTower_cohomology_of_comp_eq`,
in {module}`TauCeti.AlgebraicGeometry.Cohomology.Module.Base`). By the tower law,

$`\dim_k H^i(X, M) = [\kappa : k] \cdot \dim_{\kappa} H^i(X, M)`,

and the same factor relates the truncated Euler characteristics over the two fields.

The main case is that of the constant field: a proper curve $`C` over $`k` whose ring of global
functions $`\kappa = H^0(C, \mathcal{O}_C)` is a field is a curve over $`\kappa`. Its dimensions
over $`k` are those over $`\kappa` multiplied by $`[\kappa : k]`. For the components $`C_i` of the
special fibre of a regular model of a curve over a discrete valuation ring, these are the weights
$`w_i = [\kappa_i : k]` and the genera $`g_i = \dim_{\kappa_i} H^1(C_i, \mathcal{O}_{C_i})` of the
associated numerical type, so that $`\dim_k H^1(C_i, \mathcal{O}_{C_i}) = w_i g_i`.

The tower law holds with no finiteness hypothesis, because both sides use Mathlib's
{name (full := Module.finrank)}`finrank`, which is zero on an infinite-dimensional space.

## Main results

* {forward (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_mul)}`Scheme.Modules.finrank_cohomology_eq_finrank_mul`:
  $`\dim_k H^i = [\kappa : k] \cdot \dim_{\kappa} H^i`.
* {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finrank_mul)}`Scheme.Modules.eulerCharBelow_eq_finrank_mul`:
  the same relation for truncated Euler characteristics.

## References

* [The Stacks Project, Section 55.8](https://stacks.math.columbia.edu/tag/0C6Y), for the weights
  and genera of the components of a numerical type.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.Modules

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.Over (Spec (.of κ))]

/-- *The tower law for cohomology.* If the structure morphism of {lean}`X` to
$`\operatorname{Spec} k` factors through $`\operatorname{Spec} \kappa`, then
$`\dim_k H^i(X, M) = [\kappa : k] \cdot \dim_{\kappa} H^i(X, M)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_mul
    (h : (X ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (X ↘ Spec (.of k))) (M : X.Modules) (i : ℕ) :
    finrank k (Cohomology M i) = finrank k κ * finrank κ (Cohomology M i) :=
  have := isScalarTower_cohomology_of_comp_eq h M i
  (Module.finrank_mul_finrank k κ (Cohomology M i)).symm

/-- *The tower law for Euler characteristics.* If the structure morphism of {lean}`X` to
$`\operatorname{Spec} k` factors through $`\operatorname{Spec} \kappa`, then the truncated Euler
characteristic of a sheaf of modules over {lean}`k` is $`[\kappa : k]` times its truncated Euler
characteristic over {lean}`κ`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finrank_mul
    (h : (X ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (X ↘ Spec (.of k))) (M : X.Modules) (n : ℕ) :
    eulerCharBelow k X M n = finrank k κ * eulerCharBelow κ X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih, finrank_cohomology_eq_finrank_mul h,
      Nat.cast_mul]
    ring

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
