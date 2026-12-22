/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions on the valuation spectrum

A group $`G` acting on a ring $`A` by ring automorphisms acts on $`\operatorname{Spv}(A)` by
transport of structure, $`(g \cdot v)(a) = v(g^{-1} \cdot a)`, that is
$`g \cdot v = \operatorname{comap}(a \mapsto g^{-1} \cdot a)(v)`, by homeomorphisms. This matches
Mathlib's action on {name}`PrimeSpectrum` $`A`.

Pullback along a $`G`-equivariant ring map is $`G`-equivariant
({forward}`TauCeti.ValuationSpectrum.comap_smul`), and pullback along a ring map whose image is
fixed by $`G`, such as {name}`algebraMap` from $`R` to $`A` when $`G` acts by $`R`-algebra
automorphisms, is constant on orbits ({forward}`TauCeti.ValuationSpectrum.comap_smul_eq_comap`,
{forward}`TauCeti.ValuationSpectrum.comap_algebraMap_smul`).

## Main definitions

* The {name}`MulAction` of $`G` on $`\operatorname{Spv}(A)` and {name}`ContinuousConstSMul` of $`G`
  on $`\operatorname{Spv}(A)` instances.

## Main results

* {forward}`TauCeti.ValuationSpectrum.smul_def`:
  $`g \cdot v = \operatorname{comap}(a \mapsto g^{-1} \cdot a)(v)`.
* {forward}`TauCeti.ValuationSpectrum.suppFun_smul`: the support map to {name}`PrimeSpectrum` $`A`
  is equivariant.
* {forward}`TauCeti.ValuationSpectrum.comap_smul`: pullback along an equivariant ring map is
  equivariant.
* {forward}`TauCeti.ValuationSpectrum.comap_smul_eq_comap`: pullback along a ring map with
  $`G`-fixed image is constant on $`G`-orbits.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {G A : Type*} [Group G] [CommRing A] [MulSemiringAction G A]

/-- A group acting on {lean}`A` by ring automorphisms acts on {lean}`Spv A` by transport of
structure, $`(g \cdot v)(a) = v(g^{-1} \cdot a)`, that is
$`g \cdot v = \operatorname{comap}(a \mapsto g^{-1} \cdot a)(v)`. This matches Mathlib's action on
{lean}`PrimeSpectrum A`. -/
instance : SMul G (Spv A) :=
  ⟨fun g v ↦ comap (MulSemiringAction.toRingHom G A g⁻¹) v⟩

/-- $`g \cdot v` is the pullback of {lean}`v` along the ring automorphism $`g^{-1} \cdot \cdot`. -/
theorem smul_def (g : G) (v : Spv A) : g • v = comap (MulSemiringAction.toRingHom G A g⁻¹) v :=
  (rfl)

/-- The action of {lean}`G` on {lean}`Spv A` by transport of structure is a group action. -/
instance : MulAction G (Spv A) where
  one_smul v := by
    have h : MulSemiringAction.toRingHom G A 1 = RingHom.id A := RingHom.ext (one_smul G)
    rw [smul_def, inv_one, h, comap_id, id]
  mul_smul g h v := by
    rw [smul_def, smul_def, smul_def, comap_comap]
    congr 1
    exact RingHom.ext fun a ↦ by simp [mul_smul]

/-- {lean}`G` acts on {lean}`Spv A` by homeomorphisms. -/
instance : ContinuousConstSMul G (Spv A) :=
  ⟨fun g ↦ (continuous_comap _).congr fun v ↦ (smul_def g v).symm⟩

open scoped Pointwise in
/-- The support of $`g \cdot v` is the translate of the support of {lean}`v`: the support map
{lean}`Spv A → PrimeSpectrum A` is equivariant for Mathlib's action on {lean}`PrimeSpectrum A`. -/
@[simp]
theorem suppFun_smul (g : G) (v : Spv A) : suppFun (g • v) = g • suppFun v := by
  ext a
  rw [smul_def, suppFun_comap, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_smul,
    Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, MulSemiringAction.toRingHom_apply]

/-- *Pullback along an equivariant ring map is equivariant.* If $`f : R \to A` commutes with the
actions of {lean}`G`, then {lean}`comap f (g • v) = g • comap f v`. -/
theorem comap_smul {R : Type*} [CommRing R] [MulSemiringAction G R] (f : R →+* A)
    (hf : ∀ (g : G) (r : R), f (g • r) = g • f r) (g : G) (v : Spv A) :
    comap f (g • v) = g • comap f v := by
  rw [smul_def, smul_def, comap_comap, comap_comap]
  congr 1
  exact RingHom.ext fun r ↦ (hf g⁻¹ r).symm

/-- *Pullback along a ring map with {lean}`G`-fixed image is constant on orbits.* If
$`g \cdot f r = f r` for all {lean}`g` and $`r`, then {lean}`comap f (g • v) = comap f v`. No
finiteness hypothesis is needed. -/
theorem comap_smul_eq_comap {R : Type*} [CommRing R] (f : R →+* A)
    (hf : ∀ (g : G) (r : R), g • f r = f r) (g : G) (v : Spv A) :
    comap f (g • v) = comap f v := by
  rw [smul_def, comap_comap]
  congr 1
  exact RingHom.ext fun r ↦ hf g⁻¹ r

/-- Acting by $`g \in G` does not change the image in {lean}`Spv R`, since {lean}`G` acts by
{lean}`R`-algebra automorphisms. No finiteness or invariance hypothesis is needed. -/
@[simp]
theorem comap_algebraMap_smul {R : Type*} [CommRing R] [Algebra R A] [SMulCommClass G R A]
    (g : G) (y : Spv A) : comap (algebraMap R A) (g • y) = comap (algebraMap R A) y :=
  comap_smul_eq_comap _ (fun g r ↦ smul_algebraMap g r) g y

end TauCeti.ValuationSpectrum
