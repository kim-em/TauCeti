/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.NearZeros
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt

import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Perfectoid.PreTilt.NearZeros
import scripts.DocRoles

set_option doc.verso true

/-!
# Near-zero ideals in tilts of $`p`-adic tests

For a $`p`-adic test $`c` of type {name}`TauCeti.PadicTest` over $`p` and $`R` with generic ring
$`T` = {name}`TauCeti.PadicTest.GenericRing` of $`c`, the localization of
{name}`TauCeti.PadicTest.ProdRing` of $`c` away from $`p` and tilt $`S^\flat` =
{name}`TauCeti.PadicTest.TiltRing` of $`c`, and an ideal $`I`, an {name}`Ideal` of
{name}`TauCeti.PadicTest.GenericRing` of $`c`, we define the tilt near-zero ideal
{forward}`TauCeti.PadicTest.tiltNearZeros` of $`c` and $`I`, an {name}`Ideal` of
{name}`TauCeti.PadicTest.TiltRing` of $`c` consisting of all $`y \in S^\flat` for which some
$`a \in I` has $`g^\flat(y) = 0` for every morphism of $`p`-adic tests $`g : c \longrightarrow d`
making $`1 - a` a unit in {name}`TauCeti.PadicTest.GenericRing` of $`d`.

The quotient $`S^\flat` modulo {forward}`TauCeti.PadicTest.tiltNearZeros` of $`c` and $`I` is again
a perfect ring of characteristic $`p`
({forward}`TauCeti.PadicTest.perfectRing_quotient_tiltNearZeros`), and a morphism of $`p`-adic tests
$`f : c \longrightarrow d` kills $`I` on generic rings if and only if its tilt $`f^\flat` kills
{forward}`TauCeti.PadicTest.tiltNearZeros` of $`c` and $`I`
({forward}`TauCeti.PadicTest.tiltNearZeros_le_ker_iff`). When $`R` is integral perfectoid (so
tilting is full and faithful on $`p`-adic tests over $`R` ({name}`TauCeti.PadicTest`)), this
identifies morphisms $`f : c \longrightarrow d` whose generic-fibre map kills $`I` with
({name}`PreTilt` $`R` $`p`)-algebra homomorphisms from $`S^\flat` modulo
{forward}`TauCeti.PadicTest.tiltNearZeros` of $`c` and $`I` to $`d^\flat` over {name}`PreTilt` $`R`
$`p` ({forward}`TauCeti.PadicTest.homTiltQuotientTiltNearZerosEquiv`).

## Main definitions and results

* {forward}`TauCeti.PadicTest.tiltNearZeros`,
  {forward (full := TauCeti.PadicTest.mem_tiltNearZeros)}`mem_tiltNearZeros`,
  {forward (full := TauCeti.PadicTest.tiltNearZeros_mono)}`tiltNearZeros_mono`,
  {forward (full := TauCeti.PadicTest.tiltNearZeros_bot)}`tiltNearZeros_bot`: the tilt near-zero
  ideal of $`I : \operatorname{Ideal}(\operatorname{GenericRing}(c))` and basic properties.
* {forward}`TauCeti.PadicTest.tiltNearZeros_le_ker_iff`: the ideal
  {forward}`TauCeti.PadicTest.tiltNearZeros` of $`c` and $`I` is contained in the kernel of
  {name}`PreTilt.map` $`p` $`f` iff $`I` is contained in the kernel of
  {name}`TauCeti.PadicTest.genericRingMap` of $`c` at $`f`.
* {forward}`TauCeti.PadicTest.perfectRing_quotient_tiltNearZeros`: the quotient of
  {name}`TauCeti.PadicTest.TiltRing` of $`c` by {forward}`TauCeti.PadicTest.tiltNearZeros` of $`c`
  and $`I` is perfect of characteristic $`p`.
* {forward}`TauCeti.PadicTest.ker_rTensor_mkₐ_tiltNearZeros_le`: right-tensoring the quotient
  {name}`PreTilt` $`R` $`p`-algebra map {name}`Ideal.Quotient.mkₐ` from
  {name}`TauCeti.PadicTest.TiltRing` of $`c` onto its quotient by
  {forward}`TauCeti.PadicTest.tiltNearZeros` of $`c` and $`I` with a {name}`PreTilt` $`R`
  $`p`-module $`M` has kernel contained in the near-zero submodule of the tensored tilt kernels.
* {forward}`TauCeti.PadicTest.tiltAlgHomEquiv`,
  {forward (full := TauCeti.PadicTest.tiltAlgHomEquiv_apply)}`tiltAlgHomEquiv_apply`,
  {forward (full := TauCeti.PadicTest.tiltAlgHom_tiltAlgHomEquiv_symm_apply)}`tiltAlgHom_tiltAlgHomEquiv_symm_apply`,
  {forward}`TauCeti.PadicTest.homTiltQuotientTiltNearZerosEquiv`,
  {forward (full := TauCeti.PadicTest.homTiltQuotientTiltNearZerosEquiv_symm_apply_mk)}`homTiltQuotientTiltNearZerosEquiv_symm_apply_mk`,
  {forward (full := TauCeti.PadicTest.tiltAlgHom_homTiltQuotientTiltNearZerosEquiv_apply)}`tiltAlgHom_homTiltQuotientTiltNearZerosEquiv_apply`:
  when $`R` is integral perfectoid, {name}`PreTilt` $`R` $`p`-algebra maps from the quotient of
  {name}`TauCeti.PadicTest.TiltRing` of $`c` by {forward}`TauCeti.PadicTest.tiltNearZeros` of $`c`
  and $`I` to {name}`TauCeti.PadicTest.TiltRing` of $`d` correspond bijectively to morphisms
  $`f : c \longrightarrow d` whose generic-fibre map kills $`I`.

## Provenance

Adapted and generalized from the source's definition of the tilt near-zero ideal,
[`New.Variety.PadicTest.le_ker_of_tiltNearZeros_le_ker`][PeriodCoefficients-561], the source's
perfectness lemma for the quotient by the tilt near-zeros, the source's lemma on near-zeros of
vanishing right tensors, and the source's support lemma for the tilt theory in
[src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodCoefficients-561]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean#L561
-/

public section

universe u

open CategoryTheory Ideal

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)

/-- The ideal of {lean}`c.TiltRing` consisting of all elements $`y` for which some $`a \in I` has
{name}`PreTilt.map` $`p` $`g` sending $`y` to $`0` for every morphism of {lean}`p`-adic tests
$`g : c \longrightarrow d` making $`1 - a` a unit in {name}`TauCeti.PadicTest.GenericRing` of $`d`.
-/
noncomputable def tiltNearZeros (I : Ideal c.GenericRing) : Ideal c.TiltRing :=
  Ideal.nearZeros I (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
    (fun g ↦ RingHom.ker (PreTilt.map p g.snd.toRingHom))

@[simp]
theorem mem_tiltNearZeros {I : Ideal c.GenericRing} {y : c.TiltRing} :
    y ∈ c.tiltNearZeros I ↔
      ∃ a ∈ I, ∀ (d : PadicTest p R) (g : c ⟶ d),
        IsUnit (c.genericRingMap g (1 - a)) → PreTilt.map p g.toRingHom y = 0 := by
  simp [tiltNearZeros, Sigma.forall]

/-- {name}`tiltNearZeros` is monotone in the ideal {lean}`I`. -/
theorem tiltNearZeros_mono {I J : Ideal c.GenericRing} (hIJ : I ≤ J) :
    c.tiltNearZeros I ≤ c.tiltNearZeros J :=
  Ideal.nearZeros_mono hIJ fun _ ↦ le_rfl

@[simp]
theorem tiltNearZeros_bot : c.tiltNearZeros ⊥ = ⊥ := by
  rw [tiltNearZeros, Ideal.nearZeros_bot, eq_bot_iff]
  refine (iInf_le _ (⟨c, 𝟙 c⟩ : Σ d : PadicTest p R, c ⟶ d)).trans ?_
  simp [id_def, PreTilt.map_id,
    (RingHom.injective_iff_ker_eq_bot (RingHom.id c.TiltRing)).mp Function.injective_id]

/-- A morphism $`f : c \longrightarrow d` of {lean}`p`-adic tests has {lean}`c.genericRingMap f`
killing {lean}`I` if and only if its tilt {lean}`PreTilt.map p f.toRingHom` kills
{lean}`c.tiltNearZeros I`. -/
theorem tiltNearZeros_le_ker_iff (I : Ideal c.GenericRing) {d : PadicTest p R} (f : c ⟶ d) :
    c.tiltNearZeros I ≤ RingHom.ker (PreTilt.map p f.toRingHom) ↔
      I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    Ideal.nearZeros_le_of_le_ker (i := (⟨d, f⟩ : Σ d : PadicTest p R, c ⟶ d)) hf⟩
  have hsep : IsHausdorff (Ideal.span {(p : d.ProdRing)}) d.ProdRing :=
    (inferInstance : IsAdicComplete (Ideal.span {(p : d.ProdRing)}) d.ProdRing).toIsHausdorff
  exact PreTilt.le_ker_of_nearZeros_le_ker p
    (fun g ↦ RingHom.ext fun x ↦ (c.genericRingMap_algebraMap g.snd x).symm)
    (fun g ↦ g.fst.algebraMap_genericRing_injective)
    (fun r n ↦ IsTestRing.exists_isIdempotentElem_dvd_mul r ((p : c.ProdRing) ^ n))
    (RingHom.ext fun x ↦ (c.genericRingMap_algebraMap f x).symm) hsep hf

/-- The quotient of the tilt {lean}`c.TiltRing` by {lean}`c.tiltNearZeros I` is a perfect ring of
characteristic {lean}`p`. -/
theorem perfectRing_quotient_tiltNearZeros (I : Ideal c.GenericRing) :
    PerfectRing (c.TiltRing ⧸ c.tiltNearZeros I) p := by
  have : ∀ g : Σ d : PadicTest p R, c ⟶ d, IsReduced g.fst.TiltRing := fun g ↦
    isReduced_of_perfectRing (R := g.fst.TiltRing) (p := p)
  exact Ideal.perfectRing_quotient_nearZeros p I
    (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
    fun g ↦ Ideal.isRadical_bot.comap (PreTilt.map p g.snd.toRingHom)

section Algebra

variable [Fact ¬IsUnit (p : R)]

/-- Right-tensoring the quotient map
{lean}`c.TiltRing →ₐ[PreTilt R p] c.TiltRing ⧸ c.tiltNearZeros I` with any
{lean}`PreTilt R p`-module {lean}`M` has kernel contained in the near-zero submodule of the tensored
tilt kernels. -/
theorem ker_rTensor_mkₐ_tiltNearZeros_le (I : Ideal c.GenericRing) (M : Type*) [AddCommGroup M]
    [Module (PreTilt R p) M] :
    LinearMap.ker ((Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)).toLinearMap.rTensor M) ≤
      Ideal.nearZeros I (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
        fun g ↦ LinearMap.ker ((c.tiltAlgHom g.snd).toLinearMap.rTensor M) := by
  have hker : (fun g : Σ d : PadicTest p R, c ⟶ d ↦ RingHom.ker (PreTilt.map p g.snd.toRingHom)) =
      fun g ↦ RingHom.ker (c.tiltAlgHom g.snd).toRingHom :=
    funext fun g ↦ congrArg RingHom.ker (c.coe_tiltAlgHom g.snd).symm
  rw [tiltNearZeros, hker]
  exact Ideal.ker_rTensor_mkₐ_nearZeros_le (k := PreTilt R p) (M := M) I
    (fun g : Σ d : PadicTest p R, c ⟶ d ↦ (c.genericRingMap g.snd).toRingHom)
    (fun g ↦ c.tiltAlgHom g.snd)

/-- When {lean}`R` is integral perfectoid, tilting identifies morphisms $`c \longrightarrow d` of
{lean}`p`-adic tests with {lean}`(PreTilt R p)`-algebra homomorphisms
{lean}`c.TiltRing →ₐ[PreTilt R p] d.TiltRing`. -/
noncomputable def tiltAlgHomEquiv [Perfectoid.IsIntegralPerfectoid p R] (d : PadicTest p R) :
    (c ⟶ d) ≃ (c.TiltRing →ₐ[PreTilt R p] d.TiltRing) :=
  (Functor.FullyFaithful.ofFullyFaithful (tilt (p := p) (R := R))).homEquiv.trans
    (ConcreteCategory.homEquiv (C := CommAlgCat (PreTilt R p)))

@[simp]
theorem tiltAlgHomEquiv_apply [Perfectoid.IsIntegralPerfectoid p R] {d : PadicTest p R}
    (f : c ⟶ d) : c.tiltAlgHomEquiv d f = c.tiltAlgHom f := by
  exact (congrArg ConcreteCategory.hom (tilt_map c f)).trans
    (CommAlgCat.hom_ofHom (c.tiltAlgHom f))

@[simp]
theorem tiltAlgHom_tiltAlgHomEquiv_symm_apply [Perfectoid.IsIntegralPerfectoid p R]
    {d : PadicTest p R} (ψ : c.TiltRing →ₐ[PreTilt R p] d.TiltRing) :
    c.tiltAlgHom ((c.tiltAlgHomEquiv d).symm ψ) = ψ := by
  rw [← tiltAlgHomEquiv_apply, Equiv.apply_symm_apply]

/-- When {lean}`R` is integral perfectoid, {lean}`(PreTilt R p)`-algebra homomorphisms from the
perfect quotient {lean}`c.TiltRing ⧸ c.tiltNearZeros I` into {lean}`d.TiltRing` correspond
bijectively to morphisms of {lean}`p`-adic tests $`f : c \longrightarrow d` whose generic-fibre map
kills {lean}`I`. -/
noncomputable def homTiltQuotientTiltNearZerosEquiv [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) (d : PadicTest p R) :
    ((c.TiltRing ⧸ c.tiltNearZeros I) →ₐ[PreTilt R p] d.TiltRing) ≃
      { f : c ⟶ d // I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) } :=
  (Ideal.Quotient.liftₐEquiv (PreTilt R p) (c.tiltNearZeros I)).symm.trans <|
    (c.tiltAlgHomEquiv d).symm.subtypeEquiv fun ψ ↦ by
      rw [← c.tiltNearZeros_le_ker_iff I ((c.tiltAlgHomEquiv d).symm ψ), ← coe_tiltAlgHom,
        tiltAlgHom_tiltAlgHomEquiv_symm_apply]

@[simp]
theorem homTiltQuotientTiltNearZerosEquiv_symm_apply_mk [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R}
    (f : { f : c ⟶ d // I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) })
    (x : c.TiltRing) :
    (c.homTiltQuotientTiltNearZerosEquiv I d).symm f (Ideal.Quotient.mk (c.tiltNearZeros I) x) =
      c.tiltAlgHom f.val x := by
  simp only [homTiltQuotientTiltNearZerosEquiv, Equiv.symm_trans_apply,
    Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply, Equiv.symm_symm,
    Ideal.Quotient.liftₐEquiv_apply_mk, tiltAlgHomEquiv_apply]

@[simp]
theorem tiltAlgHom_homTiltQuotientTiltNearZerosEquiv_apply [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R}
    (φ : (c.TiltRing ⧸ c.tiltNearZeros I) →ₐ[PreTilt R p] d.TiltRing) :
    c.tiltAlgHom (c.homTiltQuotientTiltNearZerosEquiv I d φ).val =
      φ.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) := by
  simp only [homTiltQuotientTiltNearZerosEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Ideal.Quotient.liftₐEquiv_symm_apply, tiltAlgHom_tiltAlgHomEquiv_symm_apply]

end Algebra

end TauCeti.PadicTest
