/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Centrality
import scripts.DocRoles

set_option doc.verso true

/-!
# Milnor's algebraic $`K_2`

For an associative unital ring $`R`, *Milnor's algebraic $`K_2(R)`* is the kernel of the canonical
homomorphism {name}`TauCeti.SteinbergGroup.toStableGL`
$`\colon \operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` (a monoid homomorphism). By
{name}`TauCeti.SteinbergGroup.ker_toStableGL_le_center`, $`K_2(R)` lies in the center of
$`\operatorname{St}(R)`, so it is a commutative group, functorial in $`R`, and fits into the exact
sequence
$`1 \to K_2(R) \to \operatorname{St}(R) \to \operatorname{GL}_{\infty}(R) \to K_1(R) \to 1`.

## Main definitions

* {forward}`TauCeti.AlgebraicK2`: Milnor's algebraic
  $`K_2(R) := \ker(\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R))`.
* {forward}`TauCeti.AlgebraicK2.map`: the homomorphism from $`K_2(R)` to $`K_2(S)` induced by a ring
  homomorphism.

## Main results

* {forward}`TauCeti.AlgebraicK2.instCommGroup`: {forward}`TauCeti.AlgebraicK2` of $`R` is a
  commutative group.
* {forward}`TauCeti.AlgebraicK2.map_id`, {forward}`TauCeti.AlgebraicK2.map_comp`,
  {forward}`TauCeti.AlgebraicK2.map_map`: functoriality of
  {forward (full := TauCeti.AlgebraicK2)}`AlgebraicK2`.
* {forward}`TauCeti.AlgebraicK2.mulExact_subtype_toStableGL`,
  {forward}`TauCeti.SteinbergGroup.mulExact_toStableGL_abelianizationOf`: exactness at
  $`\operatorname{St}(R)` and $`\operatorname{GL}_{\infty}(R)` of
  $`1 \to K_2(R) \to \operatorname{St}(R) \to \operatorname{GL}_{\infty}(R) \to K_1(R) \to 1`.
* {forward}`TauCeti.SteinbergGroup.toStableGL_eq_one_iff_of_injective_prod`: for jointly injective
  ring homomorphisms $`f` from $`R` to $`S` and $`g` from $`R` to $`T`, an element of
  $`\operatorname{St}(R)` lies in $`K_2(R)` exactly when its images lie in $`K_2(S)` and $`K_2(T)`.

## References

* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §5,
  Theorem 5.1.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §5, Theorem 5.2.1.
-/

public section

noncomputable section

open Subgroup

namespace TauCeti

universe u

/-! ## Algebraic $`K_2` -/

variable (R : Type u) [Ring R]

/-- *Algebraic $`K_2`* of a ring {lean}`R`: the kernel of the canonical homomorphism
$`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)`. By
{name}`TauCeti.SteinbergGroup.ker_toStableGL_le_center`, $`K_2(R)` is central in
$`\operatorname{St}(R)` and hence a commutative group. -/
abbrev AlgebraicK2 : Type u :=
  (SteinbergGroup.toStableGL R).ker

namespace AlgebraicK2

/-- Algebraic $`K_2(R)` is a commutative group, because
$`\ker(\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R))` is central in
$`\operatorname{St}(R)`. -/
instance instCommGroup : CommGroup (AlgebraicK2 R) :=
  { (inferInstance : Group (SteinbergGroup.toStableGL R).ker) with
    mul_comm := fun a b ↦ Subtype.ext <|
      (Subgroup.mem_center_iff.mp (SteinbergGroup.ker_toStableGL_le_center (R := R) b.property)
        a.val) }

section

variable {R}

/-- Every element of $`K_2(R)` maps to $`1` under $`\operatorname{toStableGL}(R)`. -/
@[simp]
theorem toStableGL_coe (x : AlgebraicK2 R) :
    SteinbergGroup.toStableGL R (x : SteinbergGroup R) = 1 :=
  x.property

end

/-- Exactness at $`\operatorname{St}(R)` of
$`1 \to K_2(R) \to \operatorname{St}(R) \to \operatorname{GL}_{\infty}(R) \to K_1(R) \to 1`: the
kernel of $`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` equals the image of
{lean}`(SteinbergGroup.toStableGL R).ker.subtype`
$`\colon K_2(R) \to \operatorname{St}(R)`. -/
theorem mulExact_subtype_toStableGL :
    Function.MulExact (SteinbergGroup.toStableGL R).ker.subtype (SteinbergGroup.toStableGL R) :=
  MonoidHom.mulExact_subtype_ker_map _

variable {R} {S T : Type*} [Ring S] [Ring T]

/-- Ring homomorphisms preserve the kernel of {name}`SteinbergGroup.toStableGL`. -/
theorem map_mem_ker (f : R →+* S) {z : SteinbergGroup R}
    (hz : z ∈ (SteinbergGroup.toStableGL R).ker) :
    IndexedSteinbergGroup.map f z ∈ (SteinbergGroup.toStableGL S).ker := by
  rw [MonoidHom.mem_ker, SteinbergGroup.toStableGL_map, MonoidHom.mem_ker.mp hz, map_one]

/-- The homomorphism from $`K_2(R)` to $`K_2(S)` induced by a ring homomorphism {lean}`f : R →+* S`,
restricting {lean}`IndexedSteinbergGroup.map f` to the kernels. -/
def map (f : R →+* S) : AlgebraicK2 R →* AlgebraicK2 S :=
  ((IndexedSteinbergGroup.map f).comp (SteinbergGroup.toStableGL R).ker.subtype).codRestrict _
    fun x ↦ map_mem_ker f x.property

/-- The kernel inclusion intertwines {lean}`AlgebraicK2.map f` with
{lean}`IndexedSteinbergGroup.map f`. -/
theorem subtype_comp_map (f : R →+* S) :
    (SteinbergGroup.toStableGL S).ker.subtype.comp (map f) =
      (IndexedSteinbergGroup.map f).comp (SteinbergGroup.toStableGL R).ker.subtype :=
  (rfl)

/-- The underlying element in $`\operatorname{St}(S)` of {lean}`AlgebraicK2.map f x` is
{lean}`IndexedSteinbergGroup.map f (x : SteinbergGroup R)`. -/
@[simp]
theorem coe_map_apply (f : R →+* S) (x : AlgebraicK2 R) :
    (map f x : SteinbergGroup S) = IndexedSteinbergGroup.map f x :=
  DFunLike.congr_fun (subtype_comp_map f) x

/-- Applying {lean}`AlgebraicK2.map f` to an explicitly constructed element
{lean}`⟨z, hz⟩ : AlgebraicK2 R` yields the element with underlying value
{lean}`IndexedSteinbergGroup.map f z`. -/
@[simp]
theorem map_mk (f : R →+* S) (z : SteinbergGroup R)
    (hz : z ∈ (SteinbergGroup.toStableGL R).ker) :
    map f (⟨z, hz⟩ : AlgebraicK2 R) =
      ⟨IndexedSteinbergGroup.map f z, map_mem_ker f hz⟩ :=
  Subtype.ext (coe_map_apply f ⟨z, hz⟩)

/-- The identity ring homomorphism induces the identity of algebraic $`K_2`. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (AlgebraicK2 R) := by
  ext x
  simp

/-- Algebraic $`K_2` is functorial in ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x
  simp

/-- Applying {lean}`AlgebraicK2.map f` followed by {lean}`AlgebraicK2.map g` equals
{lean}`AlgebraicK2.map (g.comp f)`. -/
@[simp]
theorem map_map (f : R →+* S) (g : S →+* T) (x : AlgebraicK2 R) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, MonoidHom.comp_apply]

end AlgebraicK2

namespace SteinbergGroup

/-- Exactness at $`\operatorname{GL}_{\infty}(R)` of
$`1 \to K_2(R) \to \operatorname{St}(R) \to \operatorname{GL}_{\infty}(R) \to K_1(R) \to 1`:
{lean}`toStableGL R` and {name}`Group.Abelianization.of` form an exact pair. -/
theorem mulExact_toStableGL_abelianizationOf :
    Function.MulExact (toStableGL R)
      (Group.Abelianization.of : StableGeneralLinearGroup R →* AlgebraicK1 R) :=
  MonoidHom.mulExact_iff.2 (range_toStableGL.trans AlgebraicK1.ker_of.symm).symm

variable {R} {S T : Type*} [Ring S] [Ring T]

/-- If two ring homomorphisms {lean}`f : R →+* S` and {lean}`g : R →+* T` are jointly injective,
then an element of $`\operatorname{St}(R)` lies in $`K_2(R)` exactly when its images under {lean}`f`
and {lean}`g` lie in $`K_2(S)` and $`K_2(T)`. -/
theorem toStableGL_eq_one_iff_of_injective_prod {f : R →+* S} {g : R →+* T}
    (hfg : Function.Injective (f.prod g)) {z : SteinbergGroup R} :
    toStableGL R z = 1 ↔
      toStableGL S (IndexedSteinbergGroup.map f z) = 1 ∧
        toStableGL T (IndexedSteinbergGroup.map g z) = 1 := by
  simp only [toStableGL_map]
  refine ⟨fun h ↦ by simp [h], fun ⟨hf, hg⟩ ↦ ?_⟩
  refine StableGeneralLinearGroup.map_injective hfg ?_
  rw [map_one]
  refine StableGeneralLinearGroup.eq_one_of_map_fst_eq_one_of_map_snd_eq_one ?_ ?_
  · rwa [StableGeneralLinearGroup.map_map, RingHom.fst_comp_prod]
  · rwa [StableGeneralLinearGroup.map_map, RingHom.snd_comp_prod]

end SteinbergGroup

end TauCeti
