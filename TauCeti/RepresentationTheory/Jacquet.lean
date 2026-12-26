/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# The unnormalised Jacquet module of a $`\operatorname{GL}_m`-representation

For a ring $`K`, a finite linearly ordered index type $`m`, and an $`R`-linear representation
$`\rho` of $`\operatorname{GL}_m(K)` on an $`R`-module $`V`, the unnormalised Jacquet module is the
coinvariants module $`V_{\mathcal{N}}`, the coinvariants of $`\rho` restricted to $`\mathcal{N}` for
the upper-unitriangular subgroup $`\mathcal{N}` = {name}`TauCeti.upperUnitriangularGroup` applied to
$`m` and $`K`. Since the diagonal torus $`\mathcal{T} = m \to K^x` (embedded via
{name}`Matrix.GeneralLinearGroup.diagonal`) normalises $`\mathcal{N}`, $`\rho` descends to a torus
representation $`\rho_{\mathcal{N}}` on $`V_{\mathcal{N}}`.

## Main definitions

* {forward}`Representation.jacquetRep`: the diagonal torus representation $`\rho_{\mathcal{N}}` on
  the unnormalised Jacquet module the coinvariants {name}`Representation.Coinvariants` of $`\rho`
  restricted to {name}`TauCeti.upperUnitriangularGroup` of $`m` and $`K`.

## Main results

* {forward}`Representation.jacquetRep_apply_mk`:
  $`\rho_{\mathcal{N}}(t)(pr_{\mathcal{N}}(v)) = pr_{\mathcal{N}}(\rho(\operatorname{diagonal}(t))(v))`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups I_, Compositio Math. *40*
  (1980), §2.
* Adapted from the directory src/Lib/LocalGL/Iwahori/ in [grh-lean](https://github.com/lsernau/grh-lean)
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

variable {R K m V : Type*} [CommRing R] [Ring K] [Fintype m] [LinearOrder m]
  [AddCommGroup V] [Module R V]

/-- The diagonal torus representation $`\rho_{\mathcal{N}}` on the unnormalised Jacquet module
$`V_{\mathcal{N}}` = {lean}`Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`. -/
noncomputable def jacquetRep (ρ : Representation R (GL m K) V) :
    Representation R (m → Kˣ)
      (Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) where
  toFun t :=
    Coinvariants.lift (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
      ((Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)).comp
        (ρ (GeneralLinearGroup.diagonal t))) fun u ↦ by
      ext v
      have hconj : (TauCeti.UpperUnitriangularGroup.diagGLConj t u : GL m K) =
          GeneralLinearGroup.diagonal t * u.val * (GeneralLinearGroup.diagonal t)⁻¹ :=
        TauCeti.UpperUnitriangularGroup.coe_diagGLConj_apply t u
      have hmul : GeneralLinearGroup.diagonal t * u.val =
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val * GeneralLinearGroup.diagonal t := by
        rw [hconj]; group
      have hv : ρ (GeneralLinearGroup.diagonal t) (ρ u.val v) =
          ρ (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val
              (ρ (GeneralLinearGroup.diagonal t) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
      simpa only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, hv] using
        Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u) (ρ (GeneralLinearGroup.diagonal t) v)
  map_one' := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, Module.End.one_eq_id]
  map_mul' t₁ t₂ := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, map_mul, mul_apply_eq_comp]

/-- The diagonal torus action $`\rho_{\mathcal{N}}` on a class $`pr_{\mathcal{N}} v` in the
unnormalised Jacquet module is $`pr_{\mathcal{N}}` applied to
{lean}`ρ (GeneralLinearGroup.diagonal t) v`. -/
@[simp]
theorem jacquetRep_apply_mk (ρ : Representation R (GL m K) V) (t : m → Kˣ) (v : V) :
    ρ.jacquetRep t (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ (GeneralLinearGroup.diagonal t) v) := by
  simp [jacquetRep]

end Representation
