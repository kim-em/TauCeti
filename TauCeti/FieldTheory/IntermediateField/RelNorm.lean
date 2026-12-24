/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative norm between nested intermediate fields

For intermediate fields $`E \le E'` of $`L / K`, the relative norm $`N_{E'/E}`, a monoid
homomorphism from $`E'` to $`E`, is the norm {name}`Algebra.norm` over $`E` of $`E'`, made an
$`E`-algebra through {name}`IntermediateField.inclusion`. Inverse systems of multiplicative groups
along these norms, such as the norm-compatible families of the field of norms of an infinite
extension, compare their coordinates through this map.

The norm is transitive along a chain $`E \le E' \le E''`, is the identity on $`E \le E`, and, as a
norm over a field, sends nonzero elements to nonzero elements and commutes with inversion. It sends
$`0` to $`0` when $`E'` is finite over $`E`; for infinite $`E' / E` Mathlib's norm is constantly
$`1`.

## Main declarations

* {forward}`TauCeti.IntermediateField.relNorm`: the relative norm $`N_{E'/E}` for $`E \le E'`.
* {forward}`TauCeti.IntermediateField.relNorm_eq_norm`: it is {name}`Algebra.norm` over $`E` for
  every $`E`-algebra structure on $`E'` given by the inclusion.
* {forward}`TauCeti.IntermediateField.relNorm_relNorm`: transitivity,
  $`N_{E'/E} \circ N_{E''/E'} = N_{E''/E}`.
* {forward}`TauCeti.IsNormCompatible` applied to f and α: the family $`\alpha i \in f i` over
  intermediate fields $`f i` is compatible with the relative norms.
* {forward}`TauCeti.normCompatibleFamilies` applied to f: the submonoid of $`\prod_i f i` of
  norm-compatible families.
-/

public section

namespace TauCeti.IntermediateField

open _root_.IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The *relative norm* $`N_{E'/E}`, a monoid homomorphism from $`E'` to $`E`, for intermediate
fields $`E \le E'` of $`L / K`: the norm of {lean}`E'` as an {lean}`E`-algebra through the inclusion
$`E \to E'`. It is $`1` everywhere when {lean}`E'` is infinite-dimensional over {lean}`E`, as
{name}`Algebra.norm` is. -/
noncomputable def relNorm {E E' : IntermediateField K L} (h : E ≤ E') : E' →* E :=
  letI : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  Algebra.norm E

variable {E E' E'' : IntermediateField K L}

/-- The relative norm is {name}`Algebra.norm` over $`E` for any {lean}`E`-algebra structure on
{lean}`E'` whose structure map is the inclusion. -/
theorem relNorm_eq_norm (h : E ≤ E') [Algebra E E']
    (hE : ∀ x : E, algebraMap E E' x = inclusion h x) (x : E') :
    relNorm h x = Algebra.norm E x := by
  obtain rfl : ‹Algebra E E'› = (inclusion h).toRingHom.toAlgebra := Algebra.algebra_ext _ _ hE
  rfl

/-- *Transitivity of the relative norm*: $`N_{E'/E} \circ N_{E''/E'} = N_{E''/E}` along
$`E \le E' \le E''`. -/
@[simp]
theorem relNorm_relNorm (h : E ≤ E') (h' : E' ≤ E'') (x : E'') :
    relNorm h (relNorm h' x) = relNorm (h.trans h') x := by
  let : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  let : Algebra E' E'' := (inclusion h').toRingHom.toAlgebra
  let : Algebra E E'' := (inclusion (h.trans h')).toRingHom.toAlgebra
  have : IsScalarTower E E' E'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [relNorm_eq_norm h (fun _ ↦ rfl), relNorm_eq_norm h' (fun _ ↦ rfl),
    relNorm_eq_norm (h.trans h') (fun _ ↦ rfl), Algebra.norm_norm]

/-- The relative norm of {lean}`E` over itself is the identity. -/
@[simp]
theorem relNorm_self (h : E ≤ E) (x : E) : relNorm h x = x := by
  rw [relNorm_eq_norm h (fun y ↦ by simp), Algebra.norm_self, MonoidHom.id_apply]

/-- The relative norm of a nonzero element is nonzero. No finiteness is needed: as a monoid
homomorphism, the relative norm sends units to units. -/
theorem relNorm_ne_zero (h : E ≤ E') {x : E'} (hx : x ≠ 0) : relNorm h x ≠ 0 :=
  (hx.isUnit.map (relNorm h)).ne_zero

/-- The relative norm of $`0` is $`0` when {lean}`E'` is finite over {lean}`E`. -/
theorem relNorm_zero (h : E ≤ E')
    (hfin : letI : Algebra E E' := (inclusion h).toRingHom.toAlgebra; Module.Finite E E') :
    relNorm h 0 = 0 := by
  let : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  rw [relNorm_eq_norm h (fun _ ↦ rfl), Algebra.norm_zero]

/-- When {lean}`E'` is finite over {lean}`E`, the relative norm vanishes exactly at $`0`. -/
theorem relNorm_eq_zero_iff (h : E ≤ E')
    (hfin : letI : Algebra E E' := (inclusion h).toRingHom.toAlgebra; Module.Finite E E')
    {x : E'} : relNorm h x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ by_contra fun hx' ↦ relNorm_ne_zero h hx' hx, fun hx ↦ hx ▸ relNorm_zero h hfin⟩

/-- An intermediate field {lean}`E'` finite-dimensional over {lean}`K` is finite over every
$`E \le E'`, made an {lean}`E`-algebra through the inclusion: the finiteness hypothesis of
{name}`relNorm_zero`. -/
theorem finite_of_le [FiniteDimensional K E'] (h : E ≤ E') :
    letI : Algebra E E' := (inclusion h).toRingHom.toAlgebra; Module.Finite E E' := by
  let : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Module.Finite.of_restrictScalars_finite K E E'

/-- The relative norm commutes with inversion. -/
@[simp]
theorem relNorm_inv (h : E ≤ E') (x : E') : relNorm h x⁻¹ = (relNorm h x)⁻¹ := by
  let : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  rw [relNorm_eq_norm h (fun _ ↦ rfl), relNorm_eq_norm h (fun _ ↦ rfl)]
  by_cases hfin : Module.Finite E E'
  · exact Algebra.norm_inv x
  · simp [Algebra.norm_eq_one_of_not_module_finite hfin]

end TauCeti.IntermediateField

namespace TauCeti

open _root_.IntermediateField TauCeti.IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ι : Type*} (f : ι → _root_.IntermediateField K L)

/-- A family $`\alpha i \in f i` over intermediate fields $`f i` of $`L / K` is *norm-compatible* if
$`N_{f j / f i}(\alpha j) = \alpha i` whenever $`f i \le f j`. -/
def IsNormCompatible (α : ∀ i, f i) : Prop :=
  ∀ ⦃i j : ι⦄ (h : f i ≤ f j), relNorm h (α j) = α i

/-- The norm-compatible families over intermediate fields $`f i`, a submonoid of $`\prod_i f i`
under termwise multiplication. -/
def normCompatibleFamilies : Submonoid (∀ i, f i) where
  carrier := {α | IsNormCompatible f α}
  mul_mem' {α β} hα hβ i j h := by simp [hα h, hβ h]
  one_mem' i j h := by simp

variable {f}

/-- A family is norm-compatible exactly when $`N_{f j / f i}(\alpha j) = \alpha i` for all
$`f i \le f j`. -/
theorem isNormCompatible_iff {α : ∀ i, f i} :
    IsNormCompatible f α ↔ ∀ ⦃i j : ι⦄ (h : f i ≤ f j), relNorm h (α j) = α i :=
  Iff.rfl

@[simp]
theorem mem_normCompatibleFamilies {α : ∀ i, f i} :
    α ∈ normCompatibleFamilies f ↔ IsNormCompatible f α :=
  Iff.rfl

end TauCeti
