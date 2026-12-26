/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Invariants
public import TauCeti.RepresentationTheory.BaseChange.Noetherian
public import TauCeti.RepresentationTheory.OfGL
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of a matrix representation

A homomorphism $`\rho : G \to GL_n(R)` gives the representation {name}`Representation.ofGL` ρ
of $`G` on $`R^n`. For a commutative $`R`-algebra $`A` there are two ways to obtain a
representation over $`A`: extend the scalars of {name}`Representation.ofGL` ρ to $`A \otimes_R R^n`
({name}`Representation.baseChange`), or map the entries of the matrices $`\rho g` to $`A` and take
the representation on $`A^n`. The identification $`A \otimes_R R^n \simeq A^n` of
{name}`TensorProduct.piScalarRight` intertwines the two, so the general base-change results for
representations, such as the comparison of invariants, apply to matrix representations with their
entries mapped along {name}`algebraMap` $`R` $`A`.

## Main definitions

* {forward}`Representation.baseChangeOfGLEquiv`: the equivalence between the scalar extension of
  {name}`Representation.ofGL` ρ and {name}`Representation.ofGL` of $`\rho` with its entries mapped
  to $`A`.
* {forward}`Representation.ofGLInvariantsBaseChangeMap`: the comparison map from the scalar
  extension of the invariants of {name}`Representation.ofGL` ρ to the invariants of $`\rho` with its
  entries mapped to $`A`.

## Main results

* {forward}`Representation.ofGLInvariantsBaseChangeMap_injective`,
  {forward}`Representation.ofGLInvariantsBaseChangeMap_bijective_of_isNoetherianRing`,
  {forward}`Representation.ofGLInvariantsBaseChangeMap_bijective_of_free`: the comparison map is
  injective for flat coefficient extensions, and bijective for flat extensions of a Noetherian ring
  and for free extensions, whatever the group. Without flatness it need not be surjective: for
  $`R = \mathbb{Z}`, $`n = 1` and a generator acting by $`-1` the invariants vanish, while after
  reduction modulo $`2` they are everything.
-/

public section

open Matrix TensorProduct

namespace Representation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : Type*} [Fintype n]
  [DecidableEq n]

section Monoid

variable {G : Type*} [Monoid G]

/-- *Scalar extension of a matrix representation maps its entries.* For $`\rho`, a monoid
homomorphism from $`G` to $`GL_n(R)`,, the identification $`A \otimes_R R^n \simeq A^n`
({name}`TensorProduct.piScalarRight`) is an equivalence between the scalar extension of
{lean}`Representation.ofGL ρ` and the representation of {lean}`ρ` with its entries mapped to
{lean}`A`. -/
noncomputable def baseChangeOfGLEquiv (ρ : G →* GL n R) :
    (baseChange A (ofGL ρ)).Equiv (ofGL ((GeneralLinearGroup.map (algebraMap R A)).comp ρ)) :=
  .mk (piScalarRight R A A n) fun g ↦ by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a v =>
      funext i
      simp [mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_comm, mul_left_comm]

/-- The identification $`A \otimes_R R^n \simeq A^n` sends $`a \otimes v` to the vector with entries
$`v i \cdot a`. -/
@[simp]
theorem baseChangeOfGLEquiv_tmul (ρ : G →* GL n R) (a : A) (v : n → R) :
    baseChangeOfGLEquiv ρ (a ⊗ₜ v) = fun i ↦ v i • a := by
  simp [baseChangeOfGLEquiv]

end Monoid

section Invariants

variable {G : Type*} [Group G] (A)

/-- The *coefficient-change comparison map* of the invariants of a matrix representation: for
$`\rho`, a monoid homomorphism from $`G` to $`GL_n(R)`, and an {lean}`R`-algebra {lean}`A`, the
{lean}`A`-linear map from the scalar extension $`A \otimes_R (R^n)^G` of the invariants of
{lean}`Representation.ofGL ρ` to the invariants of {lean}`ρ` with its entries mapped to {lean}`A`,
sending $`a \otimes v` to the vector with entries $`v i \cdot a`
({forward}`Representation.coe_ofGLInvariantsBaseChangeMap_tmul`). It is
{name}`Representation.invariantsBaseChangeMap` read through
{name}`Representation.baseChangeOfGLEquiv`. -/
noncomputable def ofGLInvariantsBaseChangeMap (ρ : G →* GL n R) :
    A ⊗[R] (ofGL ρ).invariants →ₗ[A]
      (ofGL ((GeneralLinearGroup.map (algebraMap R A)).comp ρ)).invariants :=
  (baseChangeOfGLEquiv ρ).invariantsLinearEquiv.toLinearMap ∘ₗ (ofGL ρ).invariantsBaseChangeMap

/-- The comparison map sends $`a \otimes v` to the vector with entries $`v i \cdot a`. -/
@[simp]
theorem coe_ofGLInvariantsBaseChangeMap_tmul (ρ : G →* GL n R) (a : A) (v : (ofGL ρ).invariants) :
    (ofGLInvariantsBaseChangeMap A ρ (a ⊗ₜ v) : n → A) = fun i ↦ (v : n → R) i • a := by
  simp [ofGLInvariantsBaseChangeMap]

/-- The comparison map is bijective exactly when {name}`Representation.invariantsBaseChangeMap` is.
-/
private theorem ofGLInvariantsBaseChangeMap_bijective_iff (ρ : G →* GL n R) :
    Function.Bijective (ofGLInvariantsBaseChangeMap A ρ) ↔
      Function.Bijective ((ofGL ρ).invariantsBaseChangeMap (A := A)) := by
  simp only [ofGLInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.bijective _).of_comp_iff' _

/-- *The comparison map is injective for flat coefficients.* -/
theorem ofGLInvariantsBaseChangeMap_injective [Module.Flat R A] (ρ : G →* GL n R) :
    Function.Injective (ofGLInvariantsBaseChangeMap A ρ) := by
  simp only [ofGLInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp (invariantsBaseChangeMap_injective _)

/-- *Invariants of a matrix representation commute with flat extension of a Noetherian
coefficient ring*, whatever the group ({name}`Representation.exists_finset_mem_invariants_iff`). -/
theorem ofGLInvariantsBaseChangeMap_bijective_of_isNoetherianRing [IsNoetherianRing R]
    [Module.Flat R A] (ρ : G →* GL n R) : Function.Bijective (ofGLInvariantsBaseChangeMap A ρ) :=
  (ofGLInvariantsBaseChangeMap_bijective_iff A ρ).2
    (invariantsBaseChangeMap_bijective_of_isNoetherian _)

/-- *Invariants of a matrix representation commute with free coefficient extension*, with no
finiteness hypothesis on {lean}`R` or on the group. -/
theorem ofGLInvariantsBaseChangeMap_bijective_of_free [Module.Free R A] (ρ : G →* GL n R) :
    Function.Bijective (ofGLInvariantsBaseChangeMap A ρ) :=
  (ofGLInvariantsBaseChangeMap_bijective_iff A ρ).2 (invariantsBaseChangeMap_bijective_of_free _)

end Invariants

end Representation
