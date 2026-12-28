/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.RingTheory.RootsOfUnity.TateModule.RatChar

set_option doc.verso true

/-!
# The Tate module functor of the units is the limit of the roots of unity

For a functor $`\iota` from $`C` to {name}`CommRingCat`, the Tate module functor
$`\mathbb{T}`, that is {name}`CategoryTheory.Functor.tateFunctor` of $`\iota` composed with
{name}`CommRingCat.additiveUnits`, has value
$`\operatorname{Hom}(\mathbb{Q}/\mathbb{Z}, \iota(c)^\times)` at $`c`: the homomorphisms
$`\chi \colon \mathbb{Q} \to \iota(c)^\times` with $`\chi(1) = 1`, written additively. This file
identifies it with the inverse limit $`\lim_{n \ge 1} \mu_n(\iota(c))` of the groups
of roots of unity over all $`n \ge 1`, which is {name}`TauCeti.PrimeToPTateModule` at $`p = 1`
over $`\iota(c)`, through $`\chi \mapsto (\chi(1 / n))_n`, naturally in $`c`.

## Main definitions

* {forward}`CategoryTheory.Functor.tateFunctorEquivPrimeToPTateModule` at $`\iota` and $`c`: the
  isomorphism $`\mathbb{T}(c) \simeq_{+} \lim_{n \ge 1} \mu_n(\iota(c))` of additive groups,
  written additively on the right.

## Main results

* {forward}`CategoryTheory.Functor.coe_proj_tateFunctorEquivPrimeToPTateModule_apply`: the
  level-$`n` component of the image of $`\chi` is $`\chi(1 / n)`.
* {forward}`CategoryTheory.Functor.tateFunctorEquivPrimeToPTateModule_symm_apply_val`: the
  inverse sends a point $`\zeta` to its character of rational exponents
  {name}`TauCeti.PrimeToPTateModule.ratChar`.
* {forward}`CategoryTheory.Functor.tateFunctorEquivPrimeToPTateModule_map`: the isomorphism is
  natural in $`c`, the limits of the roots of unity being functorial through
  {name}`TauCeti.PrimeToPTateModule.map`.

## References

* ShortProof: the folder [grh][grh-folder] of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, as cited by the References of
  {module}`TauCeti.Algebra.Category.Grp.KummerSequence`, the module of
  {name}`CategoryTheory.Functor.tateFunctor`.

[grh-folder]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w})

/-- *The Tate module of the units is the limit of the roots of unity.* The value
$`\operatorname{Hom}(\mathbb{Q}/\mathbb{Z}, \iota(c)^\times)` at {lean}`c` of the Tate module
functor of the units is isomorphic to the inverse limit $`\lim_{n \ge 1} \mu_n(\iota(c))` of the
groups of roots of unity over all $`n \ge 1`: $`\chi` corresponds to the point $`(\chi (1 / n))_n`.
-/
def tateFunctorEquivPrimeToPTateModule (c : C) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c ≃+
      _root_.Additive (TauCeti.PrimeToPTateModule 1 (ι.obj c)) :=
  (ι.tateFunctorAdditiveUnitsEquiv c).trans
    (TauCeti.PrimeToPTateModule.ratCharEquiv (ι.obj c)).symm.toAdditive

/-- The level-{lean}`n` component of the point attached to {lean}`χ` is the value at $`1 / n` of the
unit homomorphism {lean}`ι.tateFunctorAdditiveUnitsEquiv c χ`. -/
private theorem coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq {c : C}
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (TauCeti.PrimeToPTateModule.proj n (ι.tateFunctorEquivPrimeToPTateModule c χ).toMul :
      (ι.obj c)ˣ) =
      (ι.tateFunctorAdditiveUnitsEquiv c χ).toMul.val (Multiplicative.ofAdd ((n : ℕ) : ℚ)⁻¹) := by
  rw [tateFunctorEquivPrimeToPTateModule, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply,
    toMul_ofMul, TauCeti.PrimeToPTateModule.coe_proj_ratCharEquiv_symm_apply]

/-- The level-{lean}`n` component of the point of $`\lim_n \mu_n(\iota(c))` attached to {lean}`χ` is
$`\chi (1 / n)`. -/
@[simp]
theorem coe_proj_tateFunctorEquivPrimeToPTateModule_apply {c : C}
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (TauCeti.PrimeToPTateModule.proj n (ι.tateFunctorEquivPrimeToPTateModule c χ).toMul :
      (ι.obj c)ˣ) = _root_.Additive.toMul (χ.val ((n : ℕ) : ℚ)⁻¹) := by
  rw [coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq,
    tateFunctorAdditiveUnitsEquiv_apply_val]
  exact AddMonoidHom.toMultiplicativeLeft_apply_apply (β := (ι.obj c)ˣ) _ _

/-- The homomorphism {lean}`ℚ →+ _root_.Additive (ι.obj c)ˣ` attached to a point {lean}`ζ` of
$`\lim_n \mu_n(\iota(c))` is the character of rational exponents of {lean}`ζ`, written additively.
-/
@[simp]
theorem tateFunctorEquivPrimeToPTateModule_symm_apply_val {c : C}
    (ζ : _root_.Additive (TauCeti.PrimeToPTateModule 1 (ι.obj c))) :
    ((ι.tateFunctorEquivPrimeToPTateModule c).symm ζ).val =
      (TauCeti.PrimeToPTateModule.ratChar (ι.obj c) ζ.toMul).toAdditiveRight := by
  rw [tateFunctorEquivPrimeToPTateModule, AddEquiv.symm_trans_apply,
    tateFunctorAdditiveUnitsEquiv_symm_apply_val, MulEquiv.toAdditive_apply_symm_apply,
    MulEquiv.symm_symm, toMul_ofMul, TauCeti.PrimeToPTateModule.coe_ratCharEquiv_apply]

/-- The isomorphism $`\mathbb{T}(c) \simeq_{+} \lim_n \mu_n(\iota(c))` is natural in {lean}`c`: on
the limits of the roots of unity, a morphism $`f : c \longrightarrow d` acts through the ring map
{lean}`ι.map f`. -/
theorem tateFunctorEquivPrimeToPTateModule_map {c d : C} (f : c ⟶ d)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    ι.tateFunctorEquivPrimeToPTateModule d ((ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f χ) =
      _root_.Additive.ofMul (TauCeti.PrimeToPTateModule.map (ι.map f).hom.toMonoidHom
        (ι.tateFunctorEquivPrimeToPTateModule c χ).toMul) := by
  refine _root_.Additive.toMul.injective <| TauCeti.PrimeToPTateModule.ext fun n ↦
    Subtype.ext <| Units.ext ?_
  rw [toMul_ofMul, TauCeti.PrimeToPTateModule.proj_map, restrictRootsOfUnity_coe_apply,
    coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq,
    coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq, tateFunctorAdditiveUnitsEquiv_map_val,
    MonoidHom.comp_apply, Units.coe_map]

end CategoryTheory.Functor
