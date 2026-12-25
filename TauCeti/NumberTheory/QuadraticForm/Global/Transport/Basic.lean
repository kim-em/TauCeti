/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.NumberTheory.QuadraticForm.Global.FiniteHasse
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.NumberTheory.QuadraticForm.CompletionTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting local quadratic invariants along field isomorphisms

A ring isomorphism $`e : K \simeq_{+*} L` of number fields identifies the finite places of $`K` with
those of $`L` by
{name (full := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv)}`HeightOneSpectrum.equivOfRingEquiv`
applied to {name (full := NumberField.RingOfIntegers.mapRingEquiv)}`RingOfIntegers.mapRingEquiv` of
$`e` and the infinite and real places of $`K` with those of $`L` by
{name}`NumberField.InfinitePlace.equivOfRingEquiv` of $`e` and
{name}`NumberField.InfinitePlace.realEquivOfRingEquiv` of $`e`. At each pair of corresponding finite
places $`v` and $`w`,
{name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr)}`adicCompletionCongr` extends
$`e` to a ring isomorphism $`K_v \simeq_{+*} L_w` that intertwines
{name (full := IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace)}`unitAtFinitePlace`, preserves
local squares, preserves the norm-equation Hilbert symbol and the local and finite Hasse invariants,
and preserves solvability of the quadratic norm equation $`a = x^2 - d y^2`. At each pair of
corresponding infinite places $`w` and $`w'`, {name}`AbsoluteValue.Completion.congr` extends $`e` to
$`K_w \simeq_{+*} L_{w'}` and likewise preserves solvability of $`a = x^2 - d y^2`; at real places
$`\operatorname{realEquivOfRingEquiv}(e)` intertwines
{name (full := TauCeti.unitAtRealPlace)}`unitAtRealPlace` on the nose in $`\mathbb{R}^x`.

Reindexing along the place bijections shows that the product of the finite-place Hilbert symbols
$`(a_v, b_v)_v`, the product of the real-place Hilbert symbols $`(a_w, b_w)_w`, and everywhere-local
solvability of $`a = x^2 - d y^2` are all invariant under $`e`. In particular, global statements
expressed through local squareness, localized Hilbert symbols, regular-form classes, finite Hasse
signs, or local norm equations transfer along the ring isomorphism {name}`Shrink.ringEquiv`
$`\operatorname{Shrink}_{0}(K) \simeq_{+*} K` from {lean}`Type` to number fields in any universe.

## Main results

* {forward}`TauCeti.units_map_adicCompletionCongr_unitAtFinitePlace`:
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr)}`adicCompletionCongr`
  intertwines
  {name (full := IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace)}`unitAtFinitePlace` with
  {name}`Units.map` applied to $`e`.
* {forward}`TauCeti.isSquare_unitAtFinitePlace_iff_of_ringEquiv`,
  {forward}`TauCeti.isSquare_unitAtFinitePlace_equivOfRingEquiv`: local squareness at a finite place
  is preserved along $`e`.
* {forward}`TauCeti.hilbertSymbol_unitAtFinitePlace_of_ringEquiv`,
  {forward}`TauCeti.hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv`: the localized Hilbert symbol
  at a finite place is preserved along $`e`.
* {forward}`TauCeti.finprod_hilbertSymbol_unitAtFinitePlace_ringEquiv`: the product of the
  finite-place Hilbert symbols is preserved along $`e`.
* {forward}`TauCeti.RegularFormClass.localHasse_baseChange_adicCompletion_mapRingEquiv`:
  transporting a global regular-form class along a field isomorphism of number fields preserves its
  local Hasse invariant at corresponding finite places.
* {forward}`QuadraticForm.finiteHasse_eq_of_semilinearEquiv_of_valuation_eq`,
  {forward}`QuadraticForm.finiteHasse_eq_of_semilinearEquiv`,
  {forward}`QuadraticForm.finiteHasse_equivOfRingEquiv_of_semilinearEquiv`,
  {forward}`QuadraticForm.finiteHasse_transport_equivOfRingEquiv`: regular quadratic forms
  intertwined by a semilinear equivalence over an isomorphism of number fields have the same finite
  Hasse sign at corresponding finite places.
* {forward}`RingEquiv.exists_sq_sub_mul_sq_adicCompletion_iff_of_ringEquiv`,
  {forward}`RingEquiv.exists_sq_sub_mul_sq_adicCompletion_equivOfRingEquiv`,
  {forward}`RingEquiv.forall_adicCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv`: solvability of
  $`a = x^2 - d y^2` in adic completions is preserved along $`e`.
* {forward}`TauCeti.unitAtRealPlace_realEquivOfRingEquiv`,
  {forward}`TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map`:
  {name (full := TauCeti.unitAtRealPlace)}`unitAtRealPlace` at a transported real place pulls back
  along {name}`RingEquiv.symm` of $`e`, and is unchanged when both place and unit are transported
  along $`e`.
* {forward}`TauCeti.prod_hilbertSymbol_unitAtRealPlace_ringEquiv`: the product of the real-place
  Hilbert symbols is preserved along $`e`.
* {forward}`TauCeti.exists_sq_sub_mul_sq_infinitePlaceCompletion_iff_of_apply_eq`,
  {forward}`RingEquiv.exists_sq_sub_mul_sq_infinitePlaceCompletion_equivOfRingEquiv`,
  {forward}`RingEquiv.forall_infinitePlaceCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv`:
  solvability of $`a = x^2 - d y^2` in archimedean completions is preserved along $`e`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace

section FinitePlace

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace TauCeti

/-- Extending a valuation-preserving isomorphism {lean}`e : K ≃+* L` to the adic completions
intertwines {name}`unitAtFinitePlace` with {name}`Units.map` applied to $`e`. -/
@[simp]
theorem units_map_adicCompletionCongr_unitAtFinitePlace
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {e : K ≃+* L}
    (he : ∀ x, w.valuation L (e x) = v.valuation K x) (a : Kˣ) :
    Units.map (adicCompletionCongr v w e he : v.adicCompletion K →* w.adicCompletion L)
        (v.unitAtFinitePlace a) =
      w.unitAtFinitePlace (Units.map (e : K →* L) a) := by
  ext
  simp

/-- Local squareness at a finite place is preserved under a ring isomorphism {lean}`e : K ≃+* L` of
number fields carrying {lean}`v` to {lean}`w`. -/
theorem isSquare_unitAtFinitePlace_iff_of_ringEquiv (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (a : Kˣ) :
    IsSquare (w.unitAtFinitePlace (Units.map (e : K →* L) a)) ↔
      IsSquare (v.unitAtFinitePlace a) := by
  have he := e.valuation_apply_of_asIdeal_eq hvw
  let f := Units.mapEquiv (adicCompletionCongr v w e he).toMulEquiv
  have hf : f (v.unitAtFinitePlace a) = w.unitAtFinitePlace (Units.map (e : K →* L) a) :=
    units_map_adicCompletionCongr_unitAtFinitePlace he a
  rw [← hf]
  exact ⟨fun h ↦ by simpa using h.map f.symm, fun h ↦ h.map f⟩

/-- Local squareness at a finite place is preserved when both the place and the unit are
transported along {lean}`e : K ≃+* L`. -/
@[simp]
theorem isSquare_unitAtFinitePlace_equivOfRingEquiv (e : K ≃+* L)
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    IsSquare
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace
          (Units.map (e : K →* L) a)) ↔
      IsSquare (v.unitAtFinitePlace a) :=
  isSquare_unitAtFinitePlace_iff_of_ringEquiv e
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) a

/-- The localized Hilbert symbol at a finite place is preserved under a ring isomorphism
{lean}`e : K ≃+* L` of number fields carrying {lean}`v` to {lean}`w`. -/
theorem hilbertSymbol_unitAtFinitePlace_of_ringEquiv (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (a b : Kˣ) :
    hilbertSymbol (w.unitAtFinitePlace (Units.map (e : K →* L) a))
        (w.unitAtFinitePlace (Units.map (e : K →* L) b)) =
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) := by
  have he := e.valuation_apply_of_asIdeal_eq hvw
  rw [← units_map_adicCompletionCongr_unitAtFinitePlace he a,
    ← units_map_adicCompletionCongr_unitAtFinitePlace he b,
    hilbertSymbol_units_map_ringEquiv (adicCompletionCongr v w e he)]

/-- The localized Hilbert symbol at a finite place is preserved when both the place and the units
are transported along {lean}`e : K ≃+* L`. -/
@[simp]
theorem hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv (e : K ≃+* L)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    hilbertSymbol
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace
          (Units.map (e : K →* L) a))
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace
          (Units.map (e : K →* L) b)) =
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) :=
  hilbertSymbol_unitAtFinitePlace_of_ringEquiv e
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) a b

/-- The product of the localized Hilbert symbols over all finite places is preserved under a ring
isomorphism {lean}`e : K ≃+* L` of number fields. -/
theorem finprod_hilbertSymbol_unitAtFinitePlace_ringEquiv (e : K ≃+* L) (a b : Kˣ) :
    (∏ᶠ w : HeightOneSpectrum (𝓞 L),
        hilbertSymbol (w.unitAtFinitePlace (Units.map (e : K →* L) a))
          (w.unitAtFinitePlace (Units.map (e : K →* L) b))) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) := by
  rw [← finprod_comp_equiv (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e))]
  exact finprod_congr fun v ↦ hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv e v a b

/-- For a ring isomorphism {lean}`e : K ≃+* L` of number fields carrying a finite place {lean}`v` to
{lean}`w`, the local Hasse invariant at {lean}`w` of a transported global regular-form class equals
the local Hasse invariant at {lean}`v` of the original class. -/
theorem RegularFormClass.localHasse_baseChange_adicCompletion_mapRingEquiv (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal)
    (x : RegularFormClass K) :
    letI : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    letI : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    RegularFormClass.localHasse
        (RegularFormClass.baseChange (w.adicCompletion L) (RegularFormClass.mapRingEquiv e x)) =
      RegularFormClass.localHasse (RegularFormClass.baseChange (v.adicCompletion K) x) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  exact RegularFormClass.localHasse_baseChange_adicCompletion_mapRingEquiv_of_valuation_eq
    (e.valuation_apply_of_asIdeal_eq hvw) x

end TauCeti

namespace QuadraticForm

open TauCeti

section SemilinearEquiv

variable {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module L W] [FiniteDimensional L W]

/-- Regular quadratic forms over number fields intertwined by a semilinear equivalence
{lean}`f : V ≃ₛₗ[σ] W` ({lean}`∀ u, Q' (f u) = σ (Q u)`) have the same finite Hasse sign at finite
places {lean}`v` and {lean}`w` whose valuations are intertwined by {lean}`σ`. -/
theorem finiteHasse_eq_of_semilinearEquiv_of_valuation_eq
    {Q : _root_.QuadraticForm K V} {Q' : _root_.QuadraticForm L W}
    (hQ : Q.Nondegenerate) (hQ' : Q'.Nondegenerate)
    (f : V ≃ₛₗ[σ] W) (hf : ∀ u, Q' (f u) = σ (Q u))
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (he : ∀ a, w.valuation L (σ a) = v.valuation K a) :
    Q'.finiteHasse hQ' w = Q.finiteHasse hQ v := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [finiteHasse_eq_localHasse_baseChange, finiteHasse_eq_localHasse_baseChange,
    formClass_eq_mapRingEquiv_of_semilinearEquiv hQ hQ' f hf]
  exact RegularFormClass.localHasse_baseChange_adicCompletion_mapRingEquiv_of_valuation_eq
    (e := RingHomInvPair.toRingEquiv σ σ')
    (fun a ↦ by rw [RingHomInvPair.toRingEquiv_apply]; exact he a) (formClass Q hQ)

/-- Regular quadratic forms over number fields intertwined by a semilinear equivalence
{lean}`f : V ≃ₛₗ[σ] W` carrying a finite place {lean}`v` to {lean}`w` have the same finite Hasse
sign at {lean}`w` and {lean}`v`. -/
theorem finiteHasse_eq_of_semilinearEquiv
    {Q : _root_.QuadraticForm K V} {Q' : _root_.QuadraticForm L W}
    (hQ : Q.Nondegenerate) (hQ' : Q'.Nondegenerate)
    (f : V ≃ₛₗ[σ] W) (hf : ∀ u, Q' (f u) = σ (Q u))
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal =
      Ideal.map (RingOfIntegers.mapRingEquiv (RingHomInvPair.toRingEquiv σ σ')) v.asIdeal) :
    Q'.finiteHasse hQ' w = Q.finiteHasse hQ v :=
  finiteHasse_eq_of_semilinearEquiv_of_valuation_eq hQ hQ' f hf
    ((RingHomInvPair.toRingEquiv σ σ').valuation_apply_of_asIdeal_eq hvw)

/-- Specialization of {name}`finiteHasse_eq_of_semilinearEquiv` when the place of {lean}`L` is the
image of {lean}`v` under {name}`HeightOneSpectrum.equivOfRingEquiv` along
{lean}`RingHomInvPair.toRingEquiv σ σ'`. -/
theorem finiteHasse_equivOfRingEquiv_of_semilinearEquiv
    {Q : _root_.QuadraticForm K V} {Q' : _root_.QuadraticForm L W}
    (hQ : Q.Nondegenerate) (hQ' : Q'.Nondegenerate)
    (f : V ≃ₛₗ[σ] W) (hf : ∀ u, Q' (f u) = σ (Q u))
    (v : HeightOneSpectrum (𝓞 K)) :
    Q'.finiteHasse hQ'
        (HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv (RingHomInvPair.toRingEquiv σ σ')) v) =
      Q.finiteHasse hQ v :=
  finiteHasse_eq_of_semilinearEquiv hQ hQ' f hf
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv (RingHomInvPair.toRingEquiv σ σ')) v)

/-- The finite Hasse sign of a semilinearly transported regular form {lean}`Q.transport f` at the
image finite place equals the finite Hasse sign of {lean}`Q` at {lean}`v`. -/
@[simp↓]
theorem finiteHasse_transport_equivOfRingEquiv
    {Q : _root_.QuadraticForm K V} {f : V ≃ₛₗ[σ] W}
    (h : (Q.transport f).Nondegenerate) (v : HeightOneSpectrum (𝓞 K)) :
    (Q.transport f).finiteHasse h
        (HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv (RingHomInvPair.toRingEquiv σ σ')) v) =
      Q.finiteHasse ((QuadraticMap.nondegenerate_transport_iff f Q).mp h) v :=
  finiteHasse_equivOfRingEquiv_of_semilinearEquiv _ h f
    (QuadraticMap.transport_apply_apply f Q) v

end SemilinearEquiv

end QuadraticForm

namespace RingEquiv

/-- Solvability of $`a = x^2 - d y^2` in the adic completion is preserved under a ring isomorphism
{lean}`e : K ≃+* L` of number fields carrying {lean}`v` to {lean}`w`. -/
theorem exists_sq_sub_mul_sq_adicCompletion_iff_of_ringEquiv (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (d a : K) :
    (∃ x y : w.adicCompletion L,
        algebraMap L (w.adicCompletion L) (e a) =
          x ^ 2 - algebraMap L (w.adicCompletion L) (e d) * y ^ 2) ↔
      ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 := by
  have he := e.valuation_apply_of_asIdeal_eq hvw
  rw [← adicCompletionCongr_algebraMap he a, ← adicCompletionCongr_algebraMap he d,
    (adicCompletionCongr v w e he).exists_eq_sq_sub_mul_sq_map_iff]

/-- Solvability of $`a = x^2 - d y^2` in the adic completion is preserved when both the finite place
and the coefficients are transported along {lean}`e : K ≃+* L`. -/
theorem exists_sq_sub_mul_sq_adicCompletion_equivOfRingEquiv (e : K ≃+* L)
    (v : HeightOneSpectrum (𝓞 K)) (d a : K) :
    (∃ x y :
        (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L,
        algebraMap L
          ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
          (e a) =
          x ^ 2 -
            algebraMap L
              ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion
                L) (e d) * y ^ 2) ↔
      ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 :=
  e.exists_sq_sub_mul_sq_adicCompletion_iff_of_ringEquiv
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) d a

/-- Solvability of $`a = x^2 - d y^2` in every finite completion is preserved under a ring
isomorphism {lean}`e : K ≃+* L` of number fields. -/
theorem forall_adicCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv (e : K ≃+* L) (d a : K) :
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ x y : w.adicCompletion L,
        algebraMap L (w.adicCompletion L) (e a) =
          x ^ 2 - algebraMap L (w.adicCompletion L) (e d) * y ^ 2) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 :=
  ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).forall_congr fun v ↦
    (e.exists_sq_sub_mul_sq_adicCompletion_equivOfRingEquiv v d a).symm).symm

end RingEquiv

end FinitePlace

section InfinitePlace

variable {K L : Type*} [Field K] [Field L]

namespace TauCeti

/-- Evaluating {name}`unitAtRealPlace` at a real place transported along {lean}`e : K ≃+* L` pulls
the unit back along {lean}`e.symm`. -/
@[simp]
theorem unitAtRealPlace_realEquivOfRingEquiv (e : K ≃+* L)
    (w : {w : InfinitePlace K // w.IsReal}) (b : Lˣ) :
    unitAtRealPlace (InfinitePlace.realEquivOfRingEquiv e w) b =
      unitAtRealPlace w (Units.map (e.symm : L →* K) b) := by
  ext
  simp

-- Not `@[simp]`: `unitAtRealPlace_realEquivOfRingEquiv` already simplifies the left-hand side.
/-- Transporting both a real place and a global unit along {lean}`e : K ≃+* L` leaves
{name}`unitAtRealPlace` unchanged. -/
theorem unitAtRealPlace_realEquivOfRingEquiv_units_map (e : K ≃+* L)
    (w : {w : InfinitePlace K // w.IsReal}) (a : Kˣ) :
    unitAtRealPlace (InfinitePlace.realEquivOfRingEquiv e w) (Units.map (e : K →* L) a) =
      unitAtRealPlace w a := by
  ext
  simp

/-- The product of the localized Hilbert symbols over all real places is preserved under a ring
isomorphism {lean}`e : K ≃+* L`. -/
theorem prod_hilbertSymbol_unitAtRealPlace_ringEquiv
    [Fintype {w : InfinitePlace K // w.IsReal}] [Fintype {w : InfinitePlace L // w.IsReal}]
    (e : K ≃+* L) (a b : Kˣ) :
    (∏ w : {w : InfinitePlace L // w.IsReal},
        hilbertSymbol (unitAtRealPlace w (Units.map (e : K →* L) a))
          (unitAtRealPlace w (Units.map (e : K →* L) b))) =
      ∏ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) := by
  rw [← Equiv.prod_comp (InfinitePlace.realEquivOfRingEquiv e)]
  exact Finset.prod_congr rfl fun w _ ↦ by
    rw [unitAtRealPlace_realEquivOfRingEquiv_units_map,
      unitAtRealPlace_realEquivOfRingEquiv_units_map]

/-- Solvability of $`a = x^2 - d y^2` in an archimedean completion is preserved under a ring
isomorphism {lean}`e : K ≃+* L` intertwining {lean}`w` and {lean}`w'`. -/
theorem exists_sq_sub_mul_sq_infinitePlaceCompletion_iff_of_apply_eq
    {e : K ≃+* L} {w : InfinitePlace K} {w' : InfinitePlace L}
    (hw : ∀ x, w' (e x) = w x) (d a : K) :
    (∃ x y : w'.Completion,
        algebraMap L w'.Completion (e a) =
          x ^ 2 - algebraMap L w'.Completion (e d) * y ^ 2) ↔
      ∃ x y : w.Completion,
        algebraMap K w.Completion a =
          x ^ 2 - algebraMap K w.Completion d * y ^ 2 := by
  rw [← AbsoluteValue.Completion.congr_algebraMap hw a,
    ← AbsoluteValue.Completion.congr_algebraMap hw d,
    (AbsoluteValue.Completion.congr e hw).exists_eq_sq_sub_mul_sq_map_iff]

end TauCeti

namespace RingEquiv

/-- Solvability of $`a = x^2 - d y^2` in an archimedean completion is preserved when both the
infinite place and the coefficients are transported along {lean}`e : K ≃+* L`. -/
theorem exists_sq_sub_mul_sq_infinitePlaceCompletion_equivOfRingEquiv (e : K ≃+* L)
    (w : InfinitePlace K) (d a : K) :
    (∃ x y : (InfinitePlace.equivOfRingEquiv e w).Completion,
        algebraMap L (InfinitePlace.equivOfRingEquiv e w).Completion (e a) =
          x ^ 2 - algebraMap L (InfinitePlace.equivOfRingEquiv e w).Completion (e d) * y ^ 2) ↔
      ∃ x y : w.Completion,
        algebraMap K w.Completion a =
          x ^ 2 - algebraMap K w.Completion d * y ^ 2 :=
  TauCeti.exists_sq_sub_mul_sq_infinitePlaceCompletion_iff_of_apply_eq
    (InfinitePlace.eq_equivOfRingEquiv_iff.mp rfl) d a

/-- Solvability of $`a = x^2 - d y^2` in every archimedean completion is preserved under a ring
isomorphism {lean}`e : K ≃+* L` of fields. -/
theorem forall_infinitePlaceCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv (e : K ≃+* L)
    (d a : K) :
    (∀ w' : InfinitePlace L, ∃ x y : w'.Completion,
        algebraMap L w'.Completion (e a) =
          x ^ 2 - algebraMap L w'.Completion (e d) * y ^ 2) ↔
      ∀ w : InfinitePlace K, ∃ x y : w.Completion,
        algebraMap K w.Completion a =
          x ^ 2 - algebraMap K w.Completion d * y ^ 2 :=
  ((InfinitePlace.equivOfRingEquiv e).forall_congr fun w ↦
    (e.exists_sq_sub_mul_sq_infinitePlaceCompletion_equivOfRingEquiv w d a).symm).symm

end RingEquiv

end InfinitePlace
