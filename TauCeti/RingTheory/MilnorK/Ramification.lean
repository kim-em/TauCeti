/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Residue
import scripts.DocRoles

set_option doc.verso true

/-!
# Residues of Milnor K-theory along a ramified extension

Let $`E / F` be a field extension, $`v` a valuation on $`F` and $`w` a valuation on $`E` extending
it with ramification index $`e`, that is $`\operatorname{ord}_w r = e \cdot \operatorname{ord}_v r`
for $`r \in F`, so that there is a residue-field embedding $`\iota : k_v \to k_w`. Fix $`t \in F^x`
and $`s \in E^x` of order one, and let $`c \in k_w^x` be the reduced unit part of $`t` relative to
$`s`, that is $`t = u s^e` with $`u \in \mathcal{O}_w^x` reducing to $`c`. Serre's maps
$`d_t : K_*^M(F) \to L(k_v)` and $`d_s : K_*^M(E) \to L(k_w)` are related by

$`d_s(\operatorname{res}_{E/F}(x)) = \Phi(d_t(x))`, where
$`\Phi(a + b \Pi) = \iota(a) + \iota(b) (\{c\} + e \Pi)`.

Reading off the two components gives the *ramification formula for the higher residue*

$`\partial_w(\operatorname{res}_{E/F}(x)) = e \cdot \iota(\partial_v(x))`

in every degree, and the transformation rule
$`\lambda_s(\operatorname{res}_{E/F}(x)) = \iota(\lambda_t(x)) + \iota(\partial_v(x)) \{c\}` of the
specializations. Since Weibel's residue is $`(-1)^{n - 1} \partial` on $`K_n^M` over both fields,
the residue formula reads the same in his normalization. No finiteness of $`E / F` is assumed, so
the formula applies for instance to completions. In degree two, where the residue is the tame
symbol, it is the ramification formula {name}`Valuation.tameSymbol_map_algebraMap`.

When $`w` is trivial on $`F`, which is not a valuation extension with positive ramification index,
$`d_s(\operatorname{res}_{E/F}(x))` has no $`\Pi`-component, so every class from $`F` has residue
zero at $`w`.

## Main results

* {forward}`Valuation.serreMap_map_algebraMap`:
  $`d_s \circ \operatorname{res}_{E/F} = \Phi \circ d_t`, with $`\Phi` written as the composite
  {name}`TauCeti.SerreAlgebra.rescale` $`e` $`\circ` {name}`TauCeti.SerreAlgebra.shift` $`c^{-1}`
  $`\circ` {name}`TauCeti.SerreAlgebra.map` $`\iota`.
* {forward}`Valuation.milnorResidue_map_algebraMap`:
  $`\partial_w(\operatorname{res}_{E/F}(x)) = e \cdot \iota(\partial_v(x))`.
* {forward}`Valuation.milnorSpecialization_map_algebraMap`:
  $`\lambda_s(\operatorname{res}_{E/F}(x)) = \iota(\lambda_t(x)) + \iota(\partial_v(x)) \{c\}`.
* {forward}`Valuation.milnorResidue_map_of_forall_ord_eq_zero`: if $`\operatorname{ord}_w` vanishes
  on the image of $`F^x`, then $`\partial_w(\operatorname{res}_{E/F}(x)) = 0`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.8 and Remark III.6.3.1.
-/

public section

open TauCeti MilnorK

open scoped WithZero

namespace Valuation

variable {F E : Type*} [Field F] [Field E]

section Extension

variable [Algebra F E] (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w]
  (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ) (hs : w.ord (s : E) = 1)

/-- *Serre's map along a ramified extension.* Let {lean}`w` extend {lean}`v` along $`E / F` with
$`\operatorname{ord}_w r = e \cdot \operatorname{ord}_v r` for $`r \in F`, and let $`t \in F^x` and
$`s \in E^x` have order one. Then Serre's map $`d_s` of a class from {lean}`F` is obtained from
$`d_t` by applying the residue-field embedding $`\iota : k_v \to k_w` and sending $`\Pi` to
$`\{c\} + e \Pi`, where $`c` is the reduced unit part of {lean}`t` relative to {lean}`s`. -/
theorem serreMap_map_algebraMap {e : ℤ} (h : ∀ r : F, w.ord (algebraMap F E r) = e * v.ord r)
    (x : MilnorK F) :
    w.serreMap s hs (MilnorK.map (algebraMap F E) x) =
      SerreAlgebra.rescale e (SerreAlgebra.shift
        (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t))⁻¹
        (SerreAlgebra.map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
          (IsLocalRing.ResidueField w.valuationSubring)) (v.serreMap t ht x))) := by
  suffices H : (w.serreMap s hs).comp (MilnorK.map (algebraMap F E)) =
      ((SerreAlgebra.rescale e).comp ((SerreAlgebra.shift
        (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t))⁻¹).toRingHom.comp
        (SerreAlgebra.map _))).comp (v.serreMap t ht) from RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun f ↦ ?_
  ext
  · simp [v.unitPartResidue_map_algebraMap w t ht s hs f, zsmul_eq_mul]
  · simp [h, mul_comm e]

/-- *The ramification formula for the higher residue* (Weibel, _K-book_, Exercise III.7.8). Let
{lean}`w` extend {lean}`v` along $`E / F` with
$`\operatorname{ord}_w r = e \cdot \operatorname{ord}_v r` for $`r \in F`. Then for every class
{lean}`x` of $`K_*^M(F)`, the residue at {lean}`w` of its image in $`K_*^M(E)` is {lean}`e` times
the image of $`\partial_v(x)` under the residue-field embedding $`k_v \to k_w`. No finiteness of
$`E / F` is assumed. -/
theorem milnorResidue_map_algebraMap {e : ℤ}
    (h : ∀ r : F, w.ord (algebraMap F E r) = e * v.ord r) (x : MilnorK F) :
    w.milnorResidue s hs (MilnorK.map (algebraMap F E) x) =
      e • MilnorK.map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField w.valuationSubring)) (v.milnorResidue t ht x) := by
  rw [milnorResidue_apply, v.serreMap_map_algebraMap w t ht s hs h, milnorResidue_apply]
  simp

/-- *Specializations along a valuation extension.* Let {lean}`w` extend {lean}`v` along $`E / F`,
and let $`t \in F^x` and $`s \in E^x` have order one. Then for every class {lean}`x` of $`K_*^M(F)`,
$`\lambda_s(\operatorname{res}_{E/F}(x)) = \iota(\lambda_t(x)) + \iota(\partial_v(x)) \{c\}`, where
$`\iota : k_v \to k_w` is the residue-field embedding and $`c` is the reduced unit part of {lean}`t`
relative to {lean}`s`. -/
theorem milnorSpecialization_map_algebraMap (x : MilnorK F) :
    w.milnorSpecialization s hs (MilnorK.map (algebraMap F E) x) =
      MilnorK.map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
          (IsLocalRing.ResidueField w.valuationSubring)) (v.milnorSpecialization t ht x) +
        MilnorK.map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
          (IsLocalRing.ResidueField w.valuationSubring)) (v.milnorResidue t ht x) *
          ofUnit (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t)) := by
  -- Both sides are the `Π`-free parts of ring homomorphisms out of `K_*ᴹ(F)`, which agree on the
  -- degree-one classes; the order of the image enters only through the `Π`-coefficients.
  suffices H : (w.milnorSpecialization s hs).comp (MilnorK.map (algebraMap F E)) =
      (SerreAlgebra.fstHom.comp ((SerreAlgebra.shift
        (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t))⁻¹).toRingHom.comp
        (SerreAlgebra.map _))).comp (v.serreMap t ht) by
    simpa [milnorSpecialization_apply, milnorResidue_apply] using RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun f ↦ ?_
  simp [v.unitPartResidue_map_algebraMap w t ht s hs f, zsmul_eq_mul]

end Extension

/-- *Residues of classes from a subfield on which the valuation is trivial.* If $`\varphi : F \to E`
is a ring homomorphism and $`\operatorname{ord}_w` vanishes on $`\varphi(F^x)`, then the residue at
{lean}`w` of the image of every class of $`K_*^M(F)` is zero: Serre's map $`d_s` sends such images
to $`K_*^M(k_w)`, with no $`\Pi`-component. -/
theorem milnorResidue_map_of_forall_ord_eq_zero (φ : F →+* E) (w : Valuation E ℤᵐ⁰) (s : Eˣ)
    (hs : w.ord (s : E) = 1) (h : ∀ r : Fˣ, w.ord (φ r) = 0) (x : MilnorK F) :
    w.milnorResidue s hs (MilnorK.map φ x) = 0 := by
  suffices H : (w.serreMap s hs).comp (MilnorK.map φ) =
      SerreAlgebra.C.comp ((w.milnorSpecialization s hs).comp (MilnorK.map φ)) by
    rw [milnorResidue_apply, ← RingHom.comp_apply, H]
    simp
  refine MilnorK.ringHom_ext fun f ↦ ?_
  simp [h]

end Valuation
