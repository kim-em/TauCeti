/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.UpperUnit
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
public import Mathlib.Basic.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisting character of the $`\chi`-twisted $`\Gamma_0(N)` Hecke ring

{forward_lean (ns := HeckeRing.GL2)}`Delta0UpperUnit` sends an element of $`\Delta_0(N)` to the unit
its integral witness has in the upper-left corner mod $`N`. Composing with a Dirichlet character
{forward_lean (ns := HeckeRing.GL2)}`(χ : (ZMod N)ˣ →* ℂˣ)` gives

```
delta0NebentypusChar χ : Δ₀(N) →* ℂˣ
```

the coefficient the $`\chi`-twisted double-coset operator attaches to a monoid element.

It is *not* an extension of the nebentypus along $`\Gamma_0(N) \to \Delta_0(N)`, and the direction
matters: {forward (full := HeckeRing.GL2.delta0NebentypusChar_mapGL)}`delta0NebentypusChar_mapGL`
records that on $`\Gamma_0(N)` it restricts to the _inverse_ of $`\chi \circ`
{name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map`, the character
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.modFormCharSpace`
is defined by. That is the convention rather than an accident — the twisted operator _divides_ by
the character, each representative contributing $`\chi(\cdot)^{-1} \cdot (f \mid[k] \cdot)`, so the
value attached to a monoid element is the reciprocal of the one attached to a group element acting
on forms. It is inherited directly from
{name (full := HeckeRing.GL2.Delta0UpperUnit_mapGL)}`Delta0UpperUnit_mapGL`, where the inverse first
appears.

## Main definitions

* {forward}`HeckeRing.GL2.delta0NebentypusChar`: the twisting character a monoid homomorphism from
  $`\Delta_0(N)` to $`\mathbb{C}^\times`.

## Main results

* {forward}`HeckeRing.GL2.delta0NebentypusChar_apply`: the defining equation, {attr}`@[simp]`. It is
  the only route to that equation from outside this file: the definition's body is not exposed, so
  downstream neither {name}`rfl`, {tactic}`unfold`, {tactic}`simp [delta0NebentypusChar]` nor
  {name}`MonoidHom.comp_apply` can recover it — but plain {tactic}`simp` does, _through this lemma_.
* {forward}`HeckeRing.GL2.delta0NebentypusChar_mapGL`: on $`\Gamma_0(N)` it is inverse to
  $`\chi \circ` {name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map`.
* {forward}`HeckeRing.GL2.delta0NebentypusChar_natDiagGL`: its value on a positive natural diagonal.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5 (Hecke operators with nebentypus).
* Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck),
  [HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean](https://github.com/CBirkbeck/AINTLIB) at commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], declaration
  delta0NebentypusDeltaChar. The source builds the character as a bare {name}`MonoidHom` with
  {name (full := OneHom.map_one')}`map_one'`/{name (full := MonoidHom.map_mul')}`map_mul'`
  discharged by hand from its {name}`Classical.choose` witness API; here those obligations are
  already carried by {forward_lean (ns := HeckeRing.GL2)}`Delta0UpperUnit`, so the character is a
  composition.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn

namespace HeckeRing.GL2

variable (N : ℕ)

/-- *The twisting character of the {lean}`χ`-twisted $`\Gamma_0(N)` Hecke ring*: {lean}`χ` of the
upper-left unit of an integral witness. Multiplicativity is inherited from {name}`Delta0UpperUnit`,
which is already a {name}`MonoidHom`, so no hypothesis is needed on {lean}`χ` beyond being one. -/
noncomputable def delta0NebentypusChar (χ : (ZMod N)ˣ →* ℂˣ) : Delta0 N →* ℂˣ :=
  χ.comp (Delta0UpperUnit N)

-- Why this lemma exists at all, and why the proof is written `(rfl)`: the definition sits in a
-- `public section` without `@[expose]`, so its body is sealed to any module that exports a
-- theorem — which is every module here. Downstream, `rfl`, `unfold` and
-- `simp [delta0NebentypusChar]` all fail (the last with "Expected a definition with an exposed
-- body"), and `MonoidHom.comp_apply` finds no occurrence to rewrite, so this is the only route
-- to the equation from outside the file. Inside the defining module the body is visible, and the
-- parenthesised `(rfl)` elaborates against it where a bare `rfl` would export the defeq and be
-- refused.
/-- *The defining equation*: the twisting character is {lean}`χ` of the upper-left unit. -/
@[simp] lemma delta0NebentypusChar_apply (χ : (ZMod N)ˣ →* ℂˣ) (g : Delta0 N) :
    delta0NebentypusChar N χ g = χ (Delta0UpperUnit N g) := (rfl)

-- Deliberately not `@[simp]`, and it does not need to be: with `delta0NebentypusChar_apply`
-- tagged, `simp` reaches this statement on its own through the already-`@[simp]`
-- `Delta0UpperUnit_mapGL` and `map_inv`. Measured — tagging both makes `simpNF` report
-- "simp can prove this" on this lemma. It is kept as the named specialization because that is
-- the form the twisted Hecke ring cites.
/-- *On $`\Gamma_0(N)` the twisting character is inverse to the nebentypus.* {name}`Delta0UpperUnit`
restricts to the inverse of {name}`Gamma0Map` there, because $`ad \equiv 1`; applying {lean}`χ`
carries the inverse across. Reading this character as an extension of the nebentypus and dropping
the inverse would negate every twist downstream. -/
lemma delta0NebentypusChar_mapGL (χ : (ZMod N)ˣ →* ℂˣ) (γ : Gamma0 N) :
    delta0NebentypusChar N χ ⟨_, mapGL_mem_Delta0 N γ⟩ =
      (χ ((Gamma0Map N).toHomUnits γ))⁻¹ := by
  rw [delta0NebentypusChar_apply, Delta0UpperUnit_mapGL, map_inv]

/-- The twisting character reads a positive natural diagonal from its upper-left entry. -/
lemma delta0NebentypusChar_natDiagGL (χ : (ZMod N)ˣ →* ℂˣ) (a : Fin 2 → ℕ)
    (ha : ∀ i, 0 < a i) (haN : Nat.Coprime (a 0) N) :
    delta0NebentypusChar N χ
        ⟨natDiagGL 2 a, natDiagGL_mem_Delta0_of_coprime N a fun _ ↦ haN⟩ =
      χ (ZMod.unitOfCoprime (a 0) haN) := by
  rw [delta0NebentypusChar_apply]
  apply congrArg χ
  apply Units.ext
  rw [Delta0UpperUnit_apply_val N
    (A := Matrix.diagonal (fun i : Fin 2 ↦ (a i : ℤ)))
    (by
      rw [natDiagGL_coe_eq_map_intCast 2 a ha])]
  simp [ZMod.coe_unitOfCoprime]

end HeckeRing.GL2
