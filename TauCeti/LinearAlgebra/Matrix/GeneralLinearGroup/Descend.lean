/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of coefficients of homomorphisms into $`\operatorname{GL}_n`

Let $`\rho : \Gamma \to \operatorname{GL}_n(K)` be a homomorphism from a group to the general linear
group over a commutative ring $`K`, and let $`f`, a ring homomorphism from $`R` to $`K`, be an
injective ring map whose range contains every matrix entry of every value of $`\rho`. Since the
entries of $`\rho g^{-1}` are entries of $`\rho`, the inverse of each matrix lifts as well, and
$`\rho` factors uniquely through $`\operatorname{GL}_n(R) \to \operatorname{GL}_n(K)`.

## Main definitions

* {forward}`TauCeti.CoefficientDescent.entries` ρ: the set of matrix entries of the values of
  $`\rho`.
* {forward}`TauCeti.CoefficientDescent.descend` hf h: for an injective ring map $`f`, a ring
  homomorphism from $`R` to $`K`, whose range contains the entries of $`\rho`, the homomorphism
  $`\Gamma \to \operatorname{GL}_n(R)` through which $`\rho` factors.
* {forward}`TauCeti.CoefficientDescent.entryField` F ρ: for a field $`K`, the subfield of $`K`
  generated over $`F` by the entries.

## Main results

* {forward}`TauCeti.CoefficientDescent.map_descend`: $`\rho` is the composite of
  {forward (full := TauCeti.CoefficientDescent.descend)}`descend` with
  $`\operatorname{GL}_n(R) \to \operatorname{GL}_n(K)`.
* {forward}`TauCeti.CoefficientDescent.eq_descend_iff`:
  {forward (full := TauCeti.CoefficientDescent.descend)}`descend` is the unique such factorization.
* {forward}`TauCeti.CoefficientDescent.entries_subset_range_of_le`: the entries lie in every
  intermediate field containing
  {forward (full := TauCeti.CoefficientDescent.entryField)}`entryField` F ρ, so $`\rho` descends to
  each of them.
-/

public section

open Matrix

namespace TauCeti.CoefficientDescent

variable {Γ : Type*} [Group Γ] {n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {K : Type*} [CommRing K]

/-- The matrix entries of the values of $`\rho : \Gamma \to \operatorname{GL}_n(K)`. -/
def entries (ρ : Γ →* GL n K) : Set K := {x | ∃ g i j, (ρ g : Matrix n n K) i j = x}

@[simp]
theorem mem_entries_iff {ρ : Γ →* GL n K} {x : K} :
    x ∈ entries ρ ↔ ∃ g i j, (ρ g : Matrix n n K) i j = x :=
  Iff.rfl

theorem mem_entries (ρ : Γ →* GL n K) (g : Γ) (i j : n) : (ρ g : Matrix n n K) i j ∈ entries ρ :=
  ⟨g, i, j, rfl⟩

section Descend

variable {R : Type*} [CommRing R] (ρ : Γ →* GL n K) (f : R →+* K)

/-- The matrix over {lean}`R` whose entries are preimages under {lean}`f` of the entries of
{lean}`ρ g`. -/
private noncomputable def descendMatrix (g : Γ) : Matrix n n R :=
  Matrix.of fun i j ↦ Function.invFun f ((ρ g : Matrix n n K) i j)

variable {ρ f}

private theorem map_descendMatrix (h : entries ρ ⊆ Set.range f) (g : Γ) :
    (descendMatrix ρ f g).map f = ρ g := by
  ext i j
  exact Function.invFun_eq (h (mem_entries ρ g i j))

private theorem descendMatrix_one (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f) :
    descendMatrix ρ f 1 = 1 :=
  Matrix.map_injective hf <| by
    dsimp only
    rw [map_descendMatrix h, map_one, Units.val_one, Matrix.map_one _ f.map_zero f.map_one]

private theorem descendMatrix_mul (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f)
    (g g' : Γ) :
    descendMatrix ρ f g * descendMatrix ρ f g' = descendMatrix ρ f (g * g') :=
  Matrix.map_injective hf <| by
    dsimp only
    rw [Matrix.map_mul, map_descendMatrix h, map_descendMatrix h, map_descendMatrix h, map_mul,
      Units.val_mul]

/-- *Descent of coefficients.* If {lean}`f : R →+* K` is injective and its range contains the matrix
entries of {lean}`ρ`, then {lean}`ρ` factors through
$`\operatorname{GL}_n(R) \to \operatorname{GL}_n(K)`. -/
noncomputable def descend (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f) :
    Γ →* GL n R where
  toFun g :=
    { val := descendMatrix ρ f g
      inv := descendMatrix ρ f g⁻¹
      val_inv := by rw [descendMatrix_mul hf h, mul_inv_cancel, descendMatrix_one hf h]
      inv_val := by rw [descendMatrix_mul hf h, inv_mul_cancel, descendMatrix_one hf h] }
  map_one' := Units.ext (descendMatrix_one hf h)
  map_mul' g g' := Units.ext (descendMatrix_mul hf h g g').symm

@[simp]
theorem map_coe_descend (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f) (g : Γ) :
    (descend hf h g : Matrix n n R).map f = ρ g :=
  map_descendMatrix h g

@[simp]
theorem map_descend_apply (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f) (g : Γ)
    (i j : n) : f ((descend hf h g : Matrix n n R) i j) = (ρ g : Matrix n n K) i j :=
  congrFun (congrFun (map_coe_descend hf h g) i) j

/-- {lean}`ρ` is the composite of {name}`descend` with
$`\operatorname{GL}_n(R) \to \operatorname{GL}_n(K)`. -/
@[simp]
theorem map_descend (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f) (g : Γ) :
    Matrix.GeneralLinearGroup.map f (descend hf h g) = ρ g :=
  Units.ext (map_descendMatrix h g)

theorem map_comp_descend (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f) :
    (Matrix.GeneralLinearGroup.map f).comp (descend hf h) = ρ :=
  MonoidHom.ext (map_descend hf h)

/-- *Uniqueness of the descent.* {name}`descend` is the only homomorphism
$`\Gamma \to \operatorname{GL}_n(R)` whose composite with
$`\operatorname{GL}_n(R) \to \operatorname{GL}_n(K)` is {lean}`ρ`. -/
theorem eq_descend_iff (hf : Function.Injective f) (h : entries ρ ⊆ Set.range f)
    {ψ : Γ →* GL n R} :
    ψ = descend hf h ↔ ∀ g, Matrix.GeneralLinearGroup.map f (ψ g) = ρ g := by
  refine ⟨fun hψ g ↦ hψ ▸ map_descend hf h g, fun hψ ↦ MonoidHom.ext fun g ↦ ?_⟩
  exact Matrix.GeneralLinearGroup.map_injective hf ((hψ g).trans (map_descend hf h g).symm)

end Descend

end CommRing

section EntryField

variable {K : Type*} [Field K] (F : Type*) [Field F] [Algebra F K]

/-- The subfield of {lean}`K` generated over {lean}`F` by the matrix entries of {lean}`ρ`. -/
def entryField (ρ : Γ →* GL n K) : IntermediateField F K :=
  IntermediateField.adjoin F (entries ρ)

theorem entryField_def (ρ : Γ →* GL n K) :
    entryField F ρ = IntermediateField.adjoin F (entries ρ) :=
  (rfl)

theorem entryField_le_iff {ρ : Γ →* GL n K} {L : IntermediateField F K} :
    entryField F ρ ≤ L ↔ entries ρ ⊆ L :=
  IntermediateField.adjoin_le_iff

theorem entries_subset_entryField (ρ : Γ →* GL n K) : entries ρ ⊆ entryField F ρ :=
  IntermediateField.subset_adjoin F (entries ρ)

/-- The entries of {lean}`ρ` lie in the image of every intermediate field containing
{lean}`entryField F ρ`, so {lean}`ρ` descends to any such field via {name}`descend`. -/
theorem entries_subset_range_of_le {ρ : Γ →* GL n K} {L : IntermediateField F K}
    (hL : entryField F ρ ≤ L) : entries ρ ⊆ Set.range (algebraMap L K) :=
  fun x hx ↦ ⟨⟨x, hL (entries_subset_entryField F ρ hx)⟩, rfl⟩

end EntryField

end TauCeti.CoefficientDescent
