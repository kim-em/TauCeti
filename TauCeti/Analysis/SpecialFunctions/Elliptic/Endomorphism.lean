/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety
public import TauCeti.Analysis.SpecialFunctions.Elliptic.ScalarMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplier ring of a period lattice and its analytic endomorphisms

The *multiplier ring* of a lattice $`\Lambda \subseteq \mathbb{C}` is the subring
$`\{\alpha \in \mathbb{C} \mid \alpha \Lambda \subseteq \Lambda\}`, the left order
{forward_lean (ns := PeriodPair)}`(L : PeriodPair).lattice.leftOrder` of the lattice
({name}`Submodule.leftOrder`). Through the scalar maps of {name}`PeriodPair.scalarPointHom`, it acts
on the points $`E_{\Lambda}(\mathbb{C})` of the Weierstrass curve of $`\Lambda`: this is the ring
homomorphism {forward}`PeriodPair.endRingHom`, which is injective. So the multiplier ring acts by
analytic endomorphisms of the complex uniformization.

Writing $`\alpha \omega_1 = a \omega_1 + b \omega_2` and
$`\alpha \omega_2 = e \omega_1 + f \omega_2` with integers $`a, b, e, f`, the determinant
$`a f - b e` of the integer matrix $`[[a, e], [b, f]]` of $`\alpha` is its norm $`|\alpha|^2`
({name}`PeriodPair.intCast_mul_sub_mul_eq_normSq`, with the rest of the lattice arithmetic of
multipliers in {module}`TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety`: every
multiplier is an algebraic integer of degree at most two, and the real multipliers are exactly the
integers). So the degree $`[\Lambda : \alpha \Lambda]` of the endomorphism of $`\alpha \ne 0`, that
is the cardinality of its kernel, is $`|\alpha|^2`.

## Main definitions

* {forward}`PeriodPair.endRingHom`: the action of the multiplier ring
  {forward_lean (ns := PeriodPair)}`(L : PeriodPair).lattice.leftOrder` on
  $`E_{\Lambda}(\mathbb{C})` by the scalar maps.

## Main results

* {forward}`PeriodPair.endRingHom_injective`: the action is faithful.
* {forward}`PeriodPair.natCard_ker_endRingHom`: the degree of the endomorphism of $`\alpha \ne 0` is
  $`|\alpha|^2` (stated with {name}`Nat.card`, so that it also holds at $`\alpha = 0`).

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.5.
* J.-P. Serre, _A Course in Arithmetic_, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.2.
-/

public noncomputable section

namespace PeriodPair

variable {L L' : PeriodPair}

/-! ### The action of the multiplier ring -/

variable (L)

/-- The action of the multiplier ring {lean}`L.lattice.leftOrder`,
$`\{\alpha \mid \alpha \Lambda \subseteq \Lambda\}`, on the points of the
Weierstrass curve by the scalar maps: these give analytic endomorphisms of
$`E_{\Lambda}(\mathbb{C})`. -/
def endRingHom : L.lattice.leftOrder →+* AddMonoid.End L.weierstrassCurve.toAffine.Point where
  toFun α := scalarPointHom (α : ℂ) (Submodule.mem_leftOrder_iff.mp α.property)
  map_one' := scalarPointHom_one
  map_mul' α β := (scalarPointHom_comp (Submodule.mem_leftOrder_iff.mp β.property)
    (Submodule.mem_leftOrder_iff.mp α.property)).symm
  map_zero' := scalarPointHom_zero
  map_add' α β := scalarPointHom_add (Submodule.mem_leftOrder_iff.mp α.property)
    (Submodule.mem_leftOrder_iff.mp β.property)

/-- The endomorphism of a multiplier {lean}`α` is the scalar map of {lean}`α`. -/
lemma endRingHom_apply (α : L.lattice.leftOrder) :
    L.endRingHom α = scalarPointHom (α : ℂ) (Submodule.mem_leftOrder_iff.mp α.property) :=
  (rfl)

/-- The endomorphism of a multiplier {lean}`α` sends $`P(z)` to $`P(\alpha z)`. -/
@[simp]
lemma endRingHom_weierstrassPoint (α : L.lattice.leftOrder) (z : ℂ) :
    L.endRingHom α (L.weierstrassPoint z) = L.weierstrassPoint (α * z) :=
  scalarPointHom_weierstrassPoint _ (Submodule.mem_leftOrder_iff.mp α.property) z

/-- The action of the multiplier ring is faithful. -/
theorem endRingHom_injective : Function.Injective L.endRingHom := by
  refine (injective_iff_map_eq_zero _).mpr fun α hα ↦ ?_
  rw [endRingHom_apply] at hα
  exact Subtype.ext ((scalarPointHom_eq_zero_iff _).mp hα)

/-- *The degree of an endomorphism is the norm.* The {name}`Nat.card` of the kernel of the
endomorphism of a multiplier {lean}`α` is $`|\alpha|^2`: for $`\alpha \ne 0` the kernel is finite
with $`|\alpha|^2` elements, and for $`\alpha = 0` both sides vanish, since the kernel is the whole
infinite group of points and {name}`Nat.card` of an infinite type is $`0`. -/
theorem natCard_ker_endRingHom (α : L.lattice.leftOrder) :
    (Nat.card (L.endRingHom α).ker : ℝ) = Complex.normSq α := by
  obtain rfl | hα := eq_or_ne α 0
  · have hker : (L.endRingHom 0).ker = ⊤ := by rw [map_zero]; exact AddMonoidHom.ker_zero
    rw [hker, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_zero_of_infinite]
    simp
  have hα' : (α : ℂ) ≠ 0 := fun h ↦ hα (Subtype.ext h)
  have hαΛ := Submodule.mem_leftOrder_iff.mp α.property
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (hαΛ _ L.ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (hαΛ _ L.ω₂_mem_lattice)
  have h := natCard_ker_scalarPointHom (Units.mk0 _ hα') hαΛ
  rw [relIndex_lattice_smul_eq_natAbs (Units.mk0 _ hα') hab hef] at h
  simp only [Units.val_mk0] at h
  rw [endRingHom_apply, h, Nat.cast_natAbs, Int.cast_abs, intCast_mul_sub_mul_eq_normSq hab hef,
    abs_of_nonneg (Complex.normSq_nonneg _)]

end PeriodPair
