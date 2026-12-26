/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Etale.Field
public import TauCeti.RingTheory.Discriminant.BaseChange
public import TauCeti.RingTheory.Trace.Form
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Smooth.Fiber
import TauCeti.RingTheory.Unramified.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant criterion for étaleness

An algebra over a field is étale iff its trace form is nondegenerate, and a finite free
algebra over any commutative ring is étale iff the discriminant of a basis is a unit
(Stacks, Lemma 49.3.1 (0BJF), affine form).

## Main results

* {forward}`TauCeti.Algebra.etale_iff_traceForm_nondegenerate`: an algebra over a field is étale iff
  its trace form is nondegenerate.
* {forward}`TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange`: the discriminant of a
  basis has nonzero image in a field $`K` iff the fibre $`K \otimes_{A} B` is étale over $`K`.
* {forward}`TauCeti.Algebra.etale_of_isUnit_discr`: a finite free algebra over any ring whose basis
  has unit discriminant is étale.
* {forward}`TauCeti.Algebra.etale_iff_isUnit_discr`: a finite free algebra is étale iff the
  discriminant of a basis is a unit.
* {forward}`TauCeti.Algebra.isUnit_algebraMap_discr_iff_etale_baseChange`: the discriminant of a
  basis maps to a unit in an $`A`-algebra $`A'` iff the base change to $`A'` is étale.
* {forward}`TauCeti.Algebra.isUnit_discr_localization_iff`: the discriminant of a basis is a unit at
  a prime $`\mathfrak{p}` iff the base change to $`A_{\mathfrak{p}}` is étale over
  $`A_{\mathfrak{p}}`.

## References

* [Stacks Project, Lemma 49.3.1](https://stacks.math.columbia.edu/tag/0BJF).
* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  [9a20b3f351446d64e6015d704198bc71c7002008][pcfawdformalization-9a20b3f] (Apache-2.0),
  [lean/Pcf/Stacks/Purity/DiscriminantFiber.lean][DiscriminantFiber] and
  [lean/Pcf/Stacks/Purity/DiscriminantGlobal.lean][DiscriminantGlobal], namespace Pcf.Stacks:
  {forward (full := TauCeti.Algebra.etale_iff_traceForm_nondegenerate)}`etale_iff_traceForm_nondegenerate`
  combines its lemma that the trace form of a formally étale algebra is nondegenerate and lemma that
  a nonzero discriminant of a basis makes the algebra formally étale (global version);
  {forward (full := TauCeti.Algebra.etale_of_isUnit_discr)}`etale_of_isUnit_discr` generalizes its
  lemma that a unit discriminant of a basis makes the algebra étale (global version) from a local
  base to any base;
  {forward (full := TauCeti.Algebra.etale_iff_isUnit_discr)}`etale_iff_isUnit_discr` adds the
  converse, its lemma that an étale algebra with a basis has unit discriminant, likewise generalized
  from a local base to any base; and
  {forward (full := TauCeti.Algebra.isUnit_discr_localization_iff)}`isUnit_discr_localization_iff`
  extends its lemma that the image of the discriminant is a unit when the base change is étale to an
  equivalence.

[pcfawdformalization-9a20b3f]: https://github.com/tdupu/pcfawd-formalization/tree/9a20b3f351446d64e6015d704198bc71c7002008
[DiscriminantFiber]: https://github.com/tdupu/pcfawd-formalization/blob/9a20b3f351446d64e6015d704198bc71c7002008/lean/Pcf/Stacks/Purity/DiscriminantFiber.lean
[DiscriminantGlobal]: https://github.com/tdupu/pcfawd-formalization/blob/9a20b3f351446d64e6015d704198bc71c7002008/lean/Pcf/Stacks/Purity/DiscriminantGlobal.lean
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- An algebra over a field is étale iff its trace form is nondegenerate. The fibre case in the
proof of Stacks, Lemma 49.3.1 (0BJF). -/
@[stacks 0BJF "the case of a field"]
theorem Algebra.etale_iff_traceForm_nondegenerate (K B : Type*) [Field K] [CommRing B]
    [Algebra K B] :
    Algebra.Etale K B ↔ (Algebra.traceForm K B).Nondegenerate := by
  constructor
  · intro hB
    obtain ⟨I, _, Ai, _, _, e, hAi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K B).mp hB
    have hfin : ∀ i, Module.Finite K (Ai i) := fun i ↦ (hAi i).1
    have hsep : ∀ i, Algebra.IsSeparable K (Ai i) := fun i ↦ (hAi i).2
    exact (Algebra.traceForm_nondegenerate_congr e).mpr
      ((Algebra.traceForm_pi_nondegenerate_iff Ai).mpr fun i ↦ traceForm_nondegenerate K (Ai i))
  · intro h
    have := Algebra.finite_of_traceForm_nondegenerate h
    have : IsReduced B := Algebra.isReduced_of_traceForm_nondegenerate h
    have : IsArtinianRing B := isArtinian_of_tower K inferInstance
    let F (m : MaximalSpectrum B) : Type _ := B ⧸ m.asIdeal
    let (m : MaximalSpectrum B) : Field (F m) := Ideal.Quotient.field m.asIdeal
    let e : B ≃ₐ[K] ∀ m, F m := (IsArtinianRing.equivPi B).restrictScalars K
    have hfin (m : MaximalSpectrum B) : Module.Finite K (F m) :=
      Module.Finite.of_surjective ((LinearMap.proj m).comp e.toLinearMap)
        ((Function.surjective_eval m).comp e.surjective)
    have hF : ∀ m, (Algebra.traceForm K (F m)).Nondegenerate :=
      (Algebra.traceForm_pi_nondegenerate_iff F).mp ((Algebra.traceForm_nondegenerate_congr e).mp h)
    refine (Algebra.Etale.iff_exists_algEquiv_prod K B).mpr
      ⟨MaximalSpectrum B, inferInstance, F, inferInstance, inferInstance, e, fun m ↦ ?_⟩
    exact ⟨hfin m, ((traceForm_nondegenerate_tfae K (F m)).out 3 1).mp (hF m)⟩

/-- The discriminant of a basis of a finite free {lean}`A`-algebra {lean}`B` has nonzero image in a
field {lean}`K` over {lean}`A` iff the fibre $`K \otimes_{A} B` is étale over {lean}`K`. -/
theorem Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange {A B ι : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B)
    (K : Type*) [Field K] [Algebra A K] :
    algebraMap A K (Algebra.discr A b) ≠ 0 ↔ Algebra.Etale K (K ⊗[A] B) := by
  have : FiniteDimensional K (K ⊗[A] B) := Module.Finite.of_basis (Algebra.TensorProduct.basis K b)
  rw [Algebra.etale_iff_traceForm_nondegenerate,
    ← Algebra.discr_ne_zero_iff_traceForm_nondegenerate (Algebra.TensorProduct.basis K b),
    Algebra.discr_basis_baseChange]

/-- A finite free algebra whose basis has unit discriminant is étale. -/
theorem Algebra.etale_of_isUnit_discr {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (hb : IsUnit (Algebra.discr A b)) :
    Algebra.Etale A B := by
  have : Module.Free A B := Module.Free.of_basis b
  have : Module.Finite A B := Module.Finite.of_basis b
  have : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  have : Algebra.FormallyUnramified A B :=
    Algebra.FormallyUnramified.of_formallyUnramified_fiber fun p _ ↦ by
      have : Algebra.Etale p.ResidueField (p.Fiber B) :=
        (Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange b p.ResidueField).mp
          (hb.map (algebraMap A p.ResidueField)).ne_zero
      infer_instance
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- *The discriminant criterion.* A finite free algebra is étale iff the discriminant of a basis
is a unit. Stacks, Lemma 49.3.1 (0BJF), affine form. -/
@[stacks 0BJF "affine form"]
theorem Algebra.etale_iff_isUnit_discr {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) :
    Algebra.Etale A B ↔ IsUnit (Algebra.discr A b) := by
  refine ⟨fun hB ↦ ?_, Algebra.etale_of_isUnit_discr b⟩
  by_contra hunit
  obtain ⟨m, hm, hdm⟩ := exists_max_ideal_of_mem_nonunits hunit
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  refine (Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange b (A ⧸ m)).mpr inferInstance ?_
  rw [Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hdm

/-- The discriminant of a basis of a finite free {lean}`A`-algebra {lean}`B` maps to a unit in an
{lean}`A`-algebra {lean}`A'` iff the base change $`A' \otimes_{A} B` is étale over {lean}`A'`. -/
theorem Algebra.isUnit_algebraMap_discr_iff_etale_baseChange {A B ι : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B)
    (A' : Type*) [CommRing A'] [Algebra A A'] :
    IsUnit (algebraMap A A' (Algebra.discr A b)) ↔ Algebra.Etale A' (A' ⊗[A] B) := by
  rw [Algebra.etale_iff_isUnit_discr (Algebra.TensorProduct.basis A' b),
    Algebra.discr_basis_baseChange]

/-- The discriminant of a basis of a finite free algebra is a unit at a prime $`\mathfrak{p}` iff
the base change to the localization $`A_{\mathfrak{p}}` is étale over $`A_{\mathfrak{p}}`. -/
theorem Algebra.isUnit_discr_localization_iff {A B ι : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (p : Ideal A)
    [p.IsPrime] :
    IsUnit (algebraMap A (Localization.AtPrime p) (Algebra.discr A b)) ↔
      Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B) :=
  Algebra.isUnit_algebraMap_discr_iff_etale_baseChange b _

end TauCeti
