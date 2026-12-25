/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.Data.ZMod.MulCastHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1`

The cyclic group of order four is a non-split extension of $`\mathbb{Z}/2` by $`\mathbb{Z}/2`: the
kernel is the subgroup $`2\mathbb{Z}/4\mathbb{Z}`, included by the doubling map
{lean}`ZMod.mulCastHom 2`, and the projection is reduction modulo two. Written multiplicatively, as
the extension dictionary of the TauCeti GroupTheory GroupExtension module requires, this is
{forward}`TauCeti.zmodFourExtension`. It has no homomorphic section
({forward}`TauCeti.isEmpty_splitting_zmodFourExtension`): a section would send the generator of
$`\mathbb{Z}/2` to an element of order dividing two with odd residue, and the elements of order
dividing two in $`\mathbb{Z}/4` are $`0` and $`2`.

This is the extension whose class in $`H^2(\mathbb{Z}/2, \mathbb{F}_2)` is the cup square of the
generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)`, the first nonzero cup square of the theory of
Demushkin groups; the profinite extension it defines and its class are the subject of
{module -checked}`TauCeti.Topology.Algebra.GroupExtension.ZModFour`.

## Main declarations

* {forward}`TauCeti.zmodFourExtension`: the extension
  $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1`, with its inclusion and projection
  {forward}`TauCeti.zmodFourExtension_inl` and {forward}`TauCeti.zmodFourExtension_rightHom`, and
  its canonical normalized section {forward}`TauCeti.zmodFourExtensionSection`.
* {forward}`TauCeti.isEmpty_splitting_zmodFourExtension`: *it has no homomorphic section.*

## References

* J.-P. Serre, _Galois Cohomology_, Springer (1997), Chapter I, §4.5.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  (3.9.10).
-/

public section

namespace TauCeti

open Multiplicative

/-- *The extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1`*, written
multiplicatively: the kernel $`\mathbb{Z}/2` is included as $`2\mathbb{Z}/4\mathbb{Z}` by the
doubling map, and the projection is reduction modulo two. -/
def zmodFourExtension :
    GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
      (Multiplicative (ZMod 2)) where
  inl := AddMonoidHom.toMultiplicative (ZMod.mulCastHom 2 rfl)
  rightHom :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : (2 : ℕ) ∣ 4) (ZMod 2)).toAddMonoidHom
  inl_injective := fun x y h =>
    toAdd.injective (ZMod.mulCastHom_injective 2 rfl two_ne_zero (ofAdd.injective h))
  range_inl_eq_ker_rightHom := by
    ext y
    -- Exactness of `ℤ/2 → ℤ/4 → ℤ/2`, transported along `ofAdd`.
    have h := (ZMod.exact_mulCastHom_castHom (m := 2) (n := 4) 2 rfl (toAdd y)).symm
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, AddMonoidHom.toMultiplicative_apply_apply,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ofAdd_eq_one]
    rw [← h, Set.mem_range]
    exact toAdd.exists_congr fun x => by rw [← toAdd.apply_eq_iff_eq, toAdd_ofAdd]
  rightHom_surjective :=
    ofAdd.surjective.comp
      ((ZMod.castHom_surjective (by decide : (2 : ℕ) ∣ 4)).comp toAdd.surjective)

/-- The kernel of $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` is included by the
doubling map. -/
@[simp]
theorem zmodFourExtension_inl :
    zmodFourExtension.inl = AddMonoidHom.toMultiplicative (ZMod.mulCastHom 2 rfl) :=
  (rfl)

/-- The projection of $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` is reduction
modulo two. -/
@[simp]
theorem zmodFourExtension_rightHom :
    zmodFourExtension.rightHom =
      AddMonoidHom.toMultiplicative
        (ZMod.castHom (by decide : (2 : ℕ) ∣ 4) (ZMod 2)).toAddMonoidHom :=
  (rfl)

/-- The inclusion of {name}`TauCeti.zmodFourExtension` sends the generator {lean}`ofAdd 1` of
$`\mathbb{Z}/2` to {lean}`ofAdd 2` in $`\mathbb{Z}/4`. -/
theorem zmodFourExtension_inl_ofAdd_one :
    zmodFourExtension.inl (ofAdd 1) = ofAdd 2 := by
  rw [zmodFourExtension_inl, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    ZMod.mulCastHom_apply]
  decide

/-- The projection of {name}`TauCeti.zmodFourExtension` sends {lean}`ofAdd 1` in $`\mathbb{Z}/4` to
{lean}`ofAdd 1` in $`\mathbb{Z}/2`. -/
theorem zmodFourExtension_rightHom_ofAdd_one :
    zmodFourExtension.rightHom (ofAdd 1) = ofAdd 1 := by
  rw [zmodFourExtension_rightHom]
  decide

/-- *The canonical normalized section $`0 \mapsto 0, 1 \mapsto 1` of
$`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1`*, lifting each residue modulo two to
its canonical representative $`\{0, 1\}` modulo four. -/
def zmodFourExtensionSection : zmodFourExtension.Section where
  toFun y := ofAdd ((toAdd y).cast : ZMod 4)
  rightInverse_rightHom y :=
    toAdd.injective (by simp [zmodFourExtension_rightHom])

theorem zmodFourExtensionSection_apply (y : Multiplicative (ZMod 2)) :
    zmodFourExtensionSection y = ofAdd ((toAdd y).cast : ZMod 4) :=
  (rfl)

/-- The canonical section of {name}`TauCeti.zmodFourExtension` is normalized at $`1`. -/
@[simp]
theorem zmodFourExtensionSection_one : zmodFourExtensionSection 1 = 1 := by
  decide

/-- The canonical section of {name}`TauCeti.zmodFourExtension` lifts the generator {lean}`ofAdd 1`
of $`\mathbb{Z}/2` to {lean}`ofAdd 1` in $`\mathbb{Z}/4`. -/
@[simp]
theorem zmodFourExtensionSection_ofAdd_one : zmodFourExtensionSection (ofAdd 1) = ofAdd 1 := by
  decide

/-- *The extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` has no homomorphic
section*: a section would send the generator of $`\mathbb{Z}/2` to an element of $`\mathbb{Z}/4` of
order dividing two with odd residue, and the only elements of $`\mathbb{Z}/4` of order dividing two
are $`0` and $`2`. -/
theorem isEmpty_splitting_zmodFourExtension : IsEmpty zmodFourExtension.Splitting := ⟨fun s => by
  -- The generator of `ℤ/2` squares to `1`, so its image under the section does.
  have hgen : ofAdd (1 : ZMod 2) * ofAdd 1 = 1 := by decide
  have hsq : s (ofAdd 1) * s (ofAdd 1) = 1 := by
    rw [← map_mul, hgen, map_one]
  have hred := s.rightHom_splitting (ofAdd 1)
  rw [zmodFourExtension_rightHom, AddMonoidHom.toMultiplicative_apply_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at hred
  revert hsq hred
  generalize s (ofAdd 1) = x
  revert x
  decide⟩

end TauCeti
