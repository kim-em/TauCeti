/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal
import TauCeti.Algebra.Group.Subgroup.SplitKernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative $`K_1` of a split surjection

Let $`f \colon R \to S` be a ring homomorphism with a section $`s \colon S \to R`, so
$`f \circ s = id`, and let $`I = \ker f`; for example the evaluation $`R[X] \to R` at zero, split by
the constants. Two ring homomorphisms which agree modulo an ideal $`J` agree on $`E_{\infty}` modulo
$`E_{\infty}(\cdot, J)`
({name}`TauCeti.StableGeneralLinearGroup.inv_map_mul_map_mem_relativeElementarySubgroup`). Applied
to the identity of $`R` and to $`s \circ f`, which agree modulo $`I`, this shows that
$`x \equiv s(f(x))` modulo $`E_{\infty}(R, I)` for every $`x \in E_{\infty}(R)`; when moreover
$`x \in \operatorname{GL}_{\infty}(R, I)`, then $`f(x) = 1`, so

  $`E_{\infty}(R) \cap \operatorname{GL}_{\infty}(R, I) = E_{\infty}(R, I)`,

that is, the forgetful map $`K_1(R, I) \to K_1(R)` is injective. Together with the exactness of
$`K_1(R, I) \to K_1(R) \to K_1(S)` and the section $`K_1(S) \to K_1(R)` induced by $`s`, this splits
$`K_1(R)`:

  $`K_1(R) \simeq_{*} K_1(S) \times K_1(R, I)`, with inverse $`(y, z) \mapsto s(y) \cdot z`.

This applies to the reduction $`R \to R / I` modulo a two-sided ideal $`I` when it has a ring
section; its kernel is $`I` ({name}`TwoSidedIdeal.ker_ringCon_mk'`).

## Main definitions

* {forward}`TauCeti.AlgebraicK1.equivProdIdealAlgebraicK1`: for a ring homomorphism $`f` with a
  section $`s`, the splitting $`K_1(R) \simeq_{*} K_1(S) \times K_1(R, \ker f)`.

## Main results

* {forward}`TauCeti.StableGeneralLinearGroup.elementarySubgroup_inf_congruenceSubgroup_ker`:
  $`E_{\infty}(R) \cap \operatorname{GL}_{\infty}(R, \ker f) = E_{\infty}(R, \ker f)` for a ring
  homomorphism $`f` with a section.
* {forward}`TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_comp_eq_id`: then the forgetful map
  $`K_1(R, \ker f) \to K_1(R)` is injective.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Exercise 2.7.
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R S : Type*} [Ring R] [Ring S]

namespace StableGeneralLinearGroup

variable {f : R →+* S} {s : S →+* R}

/-- For a ring homomorphism {lean}`f` with a section {lean}`s`, a stably elementary matrix congruent
to the identity modulo {lean}`ker f` is relative elementary:
$`E_{\infty}(R) \cap \operatorname{GL}_{\infty}(R, \ker f) = E_{\infty}(R, \ker f)`. -/
theorem elementarySubgroup_inf_congruenceSubgroup_ker (hs : f.comp s = RingHom.id S) :
    elementarySubgroup R ⊓ congruenceSubgroup (ker f) = relativeElementarySubgroup (ker f) := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf relativeElementarySubgroup_le_elementarySubgroup
    relativeElementarySubgroup_le_congruenceSubgroup)
  -- The identity and `s ∘ f` agree modulo `ker f`, and `s ∘ f` kills `GL_∞(R, ker f)`.
  have hsf (a : R) : RingHom.id R a - s.comp f a ∈ ker f := by
    simpa [mem_ker, sub_eq_zero] using (DFunLike.congr_fun hs (f a)).symm
  have hfx : map f x = 1 := by
    rw [← MonoidHom.mem_ker, ker_map]
    exact hx.2
  simpa [← map_map, hfx] using inv_map_mul_map_mem_relativeElementarySubgroup hsf hx.1

end StableGeneralLinearGroup

namespace idealAlgebraicK1

variable {f : R →+* S} {s : S →+* R}

/-- For a ring homomorphism {lean}`f` with a section {lean}`s`, the forgetful map
$`K_1(R, \ker f) \to K_1(R)` is injective. -/
theorem toAlgebraicK1_injective_of_comp_eq_id (hs : f.comp s = RingHom.id S) :
    Function.Injective (toAlgebraicK1 (ker f)) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [toAlgebraicK1_mk_eq_one_iff] at hx
  rw [mk_eq_one_iff, ← elementarySubgroup_inf_congruenceSubgroup_ker hs]
  exact ⟨hx, g.property⟩

end idealAlgebraicK1

namespace AlgebraicK1

variable {f : R →+* S} {s : S →+* R} (hs : f.comp s = RingHom.id S)

/-- *The split exact sequence of relative $`K_1`.* For a ring homomorphism {lean}`f : R →+* S` with
a section {lean}`s`, $`K_1(R)` is the product of $`K_1(S)` and $`K_1(R, \ker f)`: the inverse sends
$`(y, z)` to $`s(y) \cdot z`. -/
def equivProdIdealAlgebraicK1 : AlgebraicK1 R ≃* AlgebraicK1 S × idealAlgebraicK1 (ker f) :=
  -- Split along the section `map s` of `map f`, then identify the kernel of `map f` with
  -- `K₁(R, ker f)`: the forgetful map is injective, and its image is that kernel by exactness.
  ((map f).mulEquivKerProdOfRightInverse (map s) (map_map_of_comp_eq_id hs)
    fun _ _ ↦ Commute.all _ _).trans <| MulEquiv.prodComm.trans <| .prodCongr (.refl _) <|
      (MulEquiv.subgroupCongr (idealAlgebraicK1.mulExact_toAlgebraicK1_map
        (Function.LeftInverse.surjective (f := f) (RingHom.congr_fun hs))).monoidHom_ker_eq).trans
        (MonoidHom.ofInjective (idealAlgebraicK1.toAlgebraicK1_injective_of_comp_eq_id hs)).symm

/-- The inverse of the splitting sends $`(y, z)` to $`s(y) \cdot z`. -/
@[simp]
theorem equivProdIdealAlgebraicK1_symm_apply (p : AlgebraicK1 S × idealAlgebraicK1 (ker f)) :
    (equivProdIdealAlgebraicK1 hs).symm p =
      map s p.1 * idealAlgebraicK1.toAlgebraicK1 (ker f) p.2 := by
  rw [mul_comm]
  simp [equivProdIdealAlgebraicK1, MulEquiv.prodCongr, MonoidHom.ofInjective_apply]

/-- The first component of the splitting is the map $`K_1(R) \to K_1(S)` induced by {lean}`f`. -/
@[simp]
theorem equivProdIdealAlgebraicK1_apply_fst (x : AlgebraicK1 R) :
    (equivProdIdealAlgebraicK1 hs x).1 = map f x := by
  simp [equivProdIdealAlgebraicK1, MulEquiv.prodCongr]

/-- The second component of the splitting of {lean}`x` maps to $`x \cdot s(f(x))^{-1}` in $`K_1(R)`.
-/
@[simp]
theorem toAlgebraicK1_equivProdIdealAlgebraicK1_apply_snd (x : AlgebraicK1 R) :
    idealAlgebraicK1.toAlgebraicK1 (ker f) (equivProdIdealAlgebraicK1 hs x).2 =
      x * (map s (map f x))⁻¹ := by
  simp [equivProdIdealAlgebraicK1, MulEquiv.prodCongr]

end AlgebraicK1

end TauCeti
