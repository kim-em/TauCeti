/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of a bialgebra quotient

For a two-sided ideal $`J` of an $`R`-bialgebra $`H` whose underlying $`R`-submodule is a coideal,
Mathlib equips the quotient ring $`H / J` with the structure of an $`R`-bialgebra, descending the
comultiplication and counit from $`H` (see {module}`Mathlib.RingTheory.Bialgebra.Quotient`). This
file supplies the matching *universal property* that Mathlib lacks:
{forward}`Bialgebra.Quotient.liftBialgHom`, the unique bialgebra morphism from $`H / J` to $`K` over
$`R` induced from a bialgebra morphism from $`H` to $`K` over $`R` which kills $`J`.

The construction uses only the bialgebra-quotient structure — a two-sided ideal $`J` that is a
coideal — so neither an antipode nor a Hopf-algebra structure is required. For the underlying ideal
of a {name (scope := "TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic")}`TauCeti.HopfIdeal`, use
{forward}`Bialgebra.Quotient.liftBialgHom` applied to
{name (scope := "TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic")}`TauCeti.HopfIdeal.toIdeal` of $`I`
directly.

## Main definitions

* {forward}`Bialgebra.Quotient.liftBialgHom`: the bialgebra morphism from $`H / J` to $`K` over $`R`
  induced from a bialgebra morphism $`f` from $`H` to $`K` over $`R` which kills the two-sided
  coideal $`J`, together with its computation lemmas
  ({forward (full := Bialgebra.Quotient.liftBialgHom_mk)}`liftBialgHom_mk`,
  {forward (full := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom)}`liftBialgHom_comp_mkBialgHom`)
  and its uniqueness characterization
  ({forward (full := Bialgebra.Quotient.liftBialgHom_unique)}`liftBialgHom_unique`).

## References

The construction descends an algebra homomorphism through the algebra quotient
{name}`Ideal.Quotient.liftₐ` and upgrades it to a bialgebra morphism via {name}`BialgHom.ofAlgHom`,
on top of Mathlib's quotient bialgebra machinery ({module}`Mathlib.RingTheory.Bialgebra.Quotient`).
-/

public section

namespace Bialgebra.Quotient

variable {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]
variable (J : Ideal H) [J.IsTwoSided]
variable {K : Type*} [Semiring K] [Bialgebra R K]

variable [(J.restrictScalars R).IsCoideal]

/-- The algebra homomorphism underlying the quotient bialgebra morphism is the quotient map. -/
@[simp]
theorem mkBialgHom_toAlgHom :
    (mkBialgHom (R := R) J).toAlgHom = Ideal.Quotient.mkₐ R J := rfl

/-- The quotient bialgebra morphism is surjective. -/
theorem mkBialgHom_surjective : Function.Surjective (mkBialgHom (R := R) J) := by
  intro q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨h, mkBialgHom_apply (R := R) J h⟩

/-- The ring homomorphism underlying the quotient bialgebra morphism is surjective. -/
instance instRingHomSurjectiveMkBialgHom :
    RingHomSurjective (mkBialgHom (R := R) J : H →+* H ⧸ J) :=
  ⟨mkBialgHom_surjective (R := R) J⟩

/-- A bialgebra morphism out of {lean}`H` which kills a two-sided coideal {lean}`J` factors through
the quotient bialgebra $`H / J`. -/
noncomputable def liftBialgHom (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) : H ⧸ J →ₐc[R] K :=
  BialgHom.ofAlgHom
    (Ideal.Quotient.liftₐ J f.toAlgHom
      fun _ ha ↦ (RingHom.mem_ker (f := f.toAlgHom.toRingHom)).mp (hf ha))
    (by
      apply Ideal.Quotient.algHom_ext R
      simp only [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
      simpa only [mkBialgHom_toAlgHom] using
        f.counitAlgHom_comp.trans (mkBialgHom (R := R) J).counitAlgHom_comp.symm)
    (by
      apply Ideal.Quotient.algHom_ext R
      simp only [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
      rw [← mkBialgHom_toAlgHom J, ← (mkBialgHom (R := R) J).map_comp_comulAlgHom]
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]
      simp only [mkBialgHom_toAlgHom, Ideal.Quotient.liftₐ_comp]
      exact f.map_comp_comulAlgHom)

/-- The quotient lift, evaluated on a quotient class. -/
@[simp]
theorem liftBialgHom_mk (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (h : H) :
    liftBialgHom J f hf (Ideal.Quotient.mk J h) = f h := by
  rfl

/-- The quotient lift composed with the quotient map is the original bialgebra morphism. -/
@[simp]
theorem liftBialgHom_comp_mkBialgHom (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) :
    (liftBialgHom J f hf).comp (Bialgebra.Quotient.mkBialgHom J) = f := by
  ext h
  rw [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply, liftBialgHom_mk]

/-- A bialgebra morphism out of the quotient is determined by its precomposition with the
quotient map. -/
theorem liftBialgHom_unique (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (g : H ⧸ J →ₐc[R] K)
    (hg : g.comp (Bialgebra.Quotient.mkBialgHom J) = f) :
    g = liftBialgHom J f hf := by
  ext q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J q
  simpa only [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply,
    Ideal.Quotient.mkₐ_eq_mk, liftBialgHom_mk] using BialgHom.congr_fun hg h

end Bialgebra.Quotient
