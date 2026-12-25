/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic
-- `intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0`: the diagonal entries of a `Γ₀(N)`
-- matrix are mutually inverse mod `N`.
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-left unit character of $`\Delta_0(N)`

An element of $`\Delta_0(N)` is an integral matrix, upper-triangular modulo $`N`, whose upper-left
entry is a unit mod $`N`. Reducing that entry gives a map

```
Δ₀(N) → (ZMod N)ˣ
```

which is multiplicative, because the lower-left entry vanishes mod $`N` and so the cross term in the
product drops out. This is the $`\Delta_0(N)` counterpart of Mathlib's
{name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map`, which takes the _lower-right_ entry of an
element of $`\Gamma_0(N)`; on $`\Gamma_0(N)` the two are inverse to one another, since
$`ad \equiv 1` there.

Composing with {forward_lean}`(χ : (ZMod N)ˣ →* ℂˣ)` gives the twisting character of the
$`\chi`-twisted Hecke ring. It is *not* an extension of the nebentypus:
{forward (full := HeckeRing.GL2.Delta0UpperUnit_mapGL)}`Delta0UpperUnit_mapGL` says that on
$`\Gamma_0(N)` the composite $`\chi \circ \operatorname{Delta0UpperUnit}` restricts to the _inverse_
of
{forward_lean}`(χ : (ZMod N)ˣ →* ℂˣ) ∘ (CongruenceSubgroup.Gamma0Map N).toHomUnits`, which is the
character
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.modFormCharSpace` is
defined by.

The inverse is the convention, not an accident. The twisted double-coset operator _divides_ by the
character — each representative contributes $`\chi(\cdot)^{-1} \cdot (f \mid[k] \cdot)` — so the
value that has to be attached to a monoid element is the reciprocal of the one attached to a group
element acting on forms. Reading {forward_lean (ns := HeckeRing.GL2)}`Delta0UpperUnit` as an
extension of the nebentypus and dropping the inverse would negate every twist downstream.

## Main definitions

* {name}`HeckeRing.GL2.Delta0UpperUnit`: the monoid homomorphism from $`\Delta_0(N)` to
  $`(\mathbb{Z}/N\mathbb{Z})^\times`.

## Main results

* {name}`HeckeRing.GL2.Delta0UpperUnit_apply_val`: _any_ integral witness computes it. The
  definition has to choose a witness, but the witness is unique, so no consumer needs the
  chosen one.
* {name}`HeckeRing.GL2.mapGL_mem_Delta0`: $`\Gamma_0(N)` lands in $`\Delta_0(N)`, so the comparison
  below needs no membership hypothesis.
* {forward}`HeckeRing.GL2.Delta0UpperUnit_mapGL`: on $`\Gamma_0(N)` it is inverse to
  {name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map`.
* {forward}`HeckeRing.GL2.adjugate_mapGL_mem_Delta0`: the adjugate of a $`\Gamma_0(N)` matrix
  is again in $`\Delta_0(N)`, being the image of another $`\Gamma_0(N)` element.
* {forward}`HeckeRing.GL2.Delta0UpperUnit_adjugate_mapGL`: on the adjugate the upper-left unit is
  {name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map` itself rather than its inverse — the
  second, non-inverted face of the character.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5 (Hecke operators with nebentypus).
* Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck),
  [HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean](https://github.com/CBirkbeck/AINTLIB) at commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], declarations delta0IntegralMatrix,
  delta0UpperUnit and delta0NebentypusDeltaChar. Twelve source declarations are bundled here
  into one {name}`MonoidHom` with a witness-free eliminator; the source states its API against a
  chosen {name}`Classical.choose` witness instead.
* The adjugate comparison
  {forward (full := HeckeRing.GL2.Delta0UpperUnit_adjugate_mapGL)}`Delta0UpperUnit_adjugate_mapGL`
  follows the source lemma [char\_bridge][AINTLIB-63] in the same project's
  [HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean](https://github.com/CBirkbeck/AINTLIB) at
  the same commit. The source works with an explicit integral adjugate; here
  {name}`Matrix.GeneralLinearGroup.adjugate_eq_inv_iff` reduces it to the already-proved
  {forward (full := HeckeRing.GL2.Delta0UpperUnit_mapGL)}`Delta0UpperUnit_mapGL` at $`\gamma^{-1}`.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AINTLIB-63]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean#L63
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn

open scoped MatrixGroups

namespace HeckeRing.GL2

variable (N : ℕ)

/-- *On $`\Gamma_0(N)` the upper-left unit inverts {name}`Gamma0Map`.* The determinant is one and
the lower-left entry vanishes mod {lean}`N`, so $`ad \equiv 1`: the upper-left unit of {lean}`γ`
viewed in $`\Delta_0(N)` is the inverse of the lower-right unit Mathlib's {name}`Gamma0Map` records.

So {name}`Delta0UpperUnit` does *not* extend the nebentypus along {name}`Gamma0Map`; it restricts to
the inverse of it. That is the convention the twisted Hecke ring wants, because the twisted
double-coset operator divides by the character rather than multiplying by it. -/
@[simp] lemma Delta0UpperUnit_mapGL (γ : Gamma0 N) :
    Delta0UpperUnit N ⟨_, mapGL_mem_Delta0 N γ⟩ = ((Gamma0Map N).toHomUnits γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  ext
  rw [Units.val_mul, Units.val_one,
    Delta0UpperUnit_apply_val N (A := (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [mapGL_coe_matrix, algebraMap_int_eq]),
    MonoidHom.coe_toHomUnits, Gamma0Map]
  simpa only [MonoidHom.coe_mk, OneHom.coe_mk] using
    intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 (M := N) γ.property

/-- The adjugate of a $`\Gamma_0(N)` matrix again lies in $`\Delta_0(N)`: it is the image of
$`\gamma^{-1}`, which is in $`\Gamma_0(N)` because that is a subgroup. -/
lemma adjugate_mapGL_mem_Delta0 (γ : Gamma0 N) :
    ((mapGL ℚ (γ : SL(2, ℤ))).adjugate : GL (Fin 2) ℚ) ∈ Delta0 N := by
  rw [adjugate_mapGL]
  exact mapGL_mem_Delta0 N γ⁻¹

/-- *The adjugate half of the comparison.* On $`\Gamma_0(N)` the upper-left unit of the _adjugate_
is {name}`Gamma0Map` itself, not its inverse: the adjugate is the image of $`\gamma^{-1}`, and
{name}`Delta0UpperUnit_mapGL` inverts once more. Together the two pin down both faces of the
character. -/
-- This is the `@[simp]` half of the pair and `Matrix.SpecialLinearGroup.adjugate_mapGL` is not:
-- that lemma's left-hand side occurs inside this one's, so tagging both would leave this
-- statement non-normal. Do not add the tag there.
@[simp] lemma Delta0UpperUnit_adjugate_mapGL (γ : Gamma0 N) :
    Delta0UpperUnit N ⟨_, adjugate_mapGL_mem_Delta0 N γ⟩ = (Gamma0Map N).toHomUnits γ := by
  -- The first step replaces one `Delta0 N` element by another. They have *equal values* —
  -- that is `adjugate_mapGL` — but different membership proofs, and the proof component's
  -- type mentions the value, so rewriting the value alone leaves an ill-typed motive.
  -- `Subtype.ext` is the eliminator for exactly that: it discharges the pair from the value
  -- equality, membership in a `Submonoid` being a proposition. A bare `rw [adjugate_mapGL]`
  -- fails here for the motive reason, which is why the equality is supplied wholesale.
  rw [show (⟨_, adjugate_mapGL_mem_Delta0 N γ⟩ : Delta0 N)
      = ⟨_, mapGL_mem_Delta0 N γ⁻¹⟩ from Subtype.ext (adjugate_mapGL _),
    Delta0UpperUnit_mapGL, map_inv, inv_inv]

end HeckeRing.GL2
