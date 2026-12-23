/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Global reciprocity for the Weil cup product

For a number field $`K`, two global classes in $`H^1(K, E[m])` give local classes at every place.
The finite-place terms are their local Tate pairings embedded in $`\mathbb{Q}/\mathbb{Z}` by
$`k \mapsto k/m`; the archimedean terms are the archimedean local Tate pairings embedded in
$`\mathbb{Q}/\mathbb{Z}` by $`k \mapsto k/m` (equivalently, the archimedean Brauer invariants of
their Weil cup product). The sum of these terms is zero, both in $`\mathbb{Q}/\mathbb{Z}` and
directly in {forward_lean}`ZMod m`
({forward}`WeierstrassCurve.finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero`).
The finite-place pairings have finite support, so the finite sum over all finite places is an honest
sum, not the junk value of {name}`finsum` on an infinitely supported function. The archimedean terms
vanish at complex places but need not vanish at real places.

The same holds for an isogeny $`\varphi : E_1 \to E_2` over $`K` of degree $`n` and its dual
$`\hat{\varphi}`: for $`a \in H^1(K, E_1[\varphi])` and $`b \in H^1(K, E_2[\hat{\varphi}])`, the
local Tate pairings $`H^1(K_v, E_1[\varphi]) \times H^1(K_v, E_2[\hat{\varphi}]) \to \mathbb{Z}/n`
of their restrictions at all places, embedded in $`\mathbb{Q}/\mathbb{Z}` by $`k \mapsto k/n`, sum
to zero (in the namespace {name}`TauCeti.Isogeny`,
{forward (full := TauCeti.Isogeny.finsum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`finsum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`).
Here $`b` is restricted into the kernel of the dual of the base change of $`\varphi`
({name}`TauCeti.Isogeny.dualKerRes`), on which the local pairings of the base change are defined.
The degree of the base change of $`\varphi` to $`K_v` equals $`n` only propositionally, so the
all-places reciprocity in $`\mathbb{Q}/\mathbb{Z}` is stated using {name}`ZMod.toRatAddCircle`. At a
place where both classes satisfy the Selmer local conditions, their local pairing vanishes
({name}`TauCeti.Isogeny.kerWeilBrauerPairing_kerRes_dualKerRes_eq_zero`, in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Orthogonality`). So if
$`a` and $`b` satisfy them at every place outside a finite set $`S` of places, finite or infinite,
the pairings at the places of $`S` sum to zero in $`\mathbb{Q}/\mathbb{Z}` (in the namespace
{name}`TauCeti.Isogeny`,
{forward (full := TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`,
and for finite places
{forward (full := TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero)}`sum_toRatAddCircle_localTateKerWeilPairing_eq_zero`)
and in $`\mathbb{Z}/(\deg \varphi)\mathbb{Z}`
({forward (full := TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`sum_ringEquivCongr_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`,
and for finite places
{forward}`TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero`).

This is the reciprocity input for comparing global Selmer conditions with their orthogonals; in the
isogeny form it is the global duality input of Cassels' comparison of the $`\varphi`- and
$`\hat{\varphi}`-Selmer groups. Both forms follow by localizing the Brauer class of the global cup
product and applying the Brauer sum formula
({name}`TauCeti.ClassFieldTheory.finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero`).

## Main results

* {forward}`WeierstrassCurve.finsum_toRatAddCircle_localTateWeilPairing_add_sum_infiniteInvMap_eq_zero`
  and
  {forward}`WeierstrassCurve.finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero`:
  global reciprocity for the Weil cup product on $`H^1(K, E[m])`.
* {forward}`TauCeti.Isogeny.finiteInvAt_kerWeilBrauerPairing` and
  {forward}`TauCeti.Isogeny.infiniteInvAt_kerWeilBrauerPairing`: the local invariants of the Brauer
  class of the isogeny Weil cup product are the local Tate pairings of the restricted classes.
* {forward (full := TauCeti.Isogeny.finsum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`finsum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`,
  in the namespace {name}`TauCeti.Isogeny`: global reciprocity for the isogeny Weil cup product.
* {forward (full := TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`,
  {forward (full := TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero)}`sum_toRatAddCircle_localTateKerWeilPairing_eq_zero`,
  {forward (full := TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`sum_ringEquivCongr_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`,
  and
  {forward (full := TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero)}`sum_ringEquivCongr_localTateKerWeilPairing_eq_zero`,
  in the namespace {name}`TauCeti.Isogeny`: global classes satisfying the Selmer local conditions
  outside a finite set $`S` of places have local pairings at the places of $`S` summing to zero in
  $`\mathbb{Q}/\mathbb{Z}` and in $`\mathbb{Z}/(\deg \varphi)\mathbb{Z}`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, second edition, I, §§2 and 4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
  (m : ℕ) (hm : IsUnit (m : K))
  (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m))

/-- At a finite place, the local invariant of the global Weil cup product is the local Tate pairing
of its restrictions, embedded in $`\mathbb{Q}/\mathbb{Z}` by $`k \mapsto k/m`. No
prime-to-residue-characteristic hypothesis is required. -/
theorem finiteInvAt_torsionWeilBrauerPairing (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    finiteInvAt K v (W.torsionWeilBrauerPairing m hm a b) =
      ZMod.toRatAddCircle m
        ((W⁄(v.adicCompletion K)).localTateWeilPairing m
          (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
          (W.torsionRes τ m a) (W.torsionRes τ m b)) := by
  rw [finiteInvAt_apply, W.brBaseChange_torsionWeilBrauerPairing m hm τ]
  exact ((W⁄(v.adicCompletion K)).toRatAddCircle_localTateWeilPairing m _ _ _).symm

omit [NumberField K] in
/-- At an infinite place, the local invariant of the global Weil cup product is the archimedean
local Tate pairing of its restrictions, embedded in $`\mathbb{Q}/\mathbb{Z}` by $`k \mapsto k/m`. -/
theorem infiniteInvAt_torsionWeilBrauerPairing (w : InfinitePlace K)
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    have := hm.neZero_natCast
    infiniteInvAt K w (W.torsionWeilBrauerPairing m hm a b) =
      ZMod.toRatAddCircle m
        ((W⁄w.Completion).infiniteTateWeilPairing m
          (W.torsionRes τ' m a) (W.torsionRes τ' m b)) := by
  have := hm.neZero_natCast
  rw [infiniteInvAt_apply, W.brBaseChange_torsionWeilBrauerPairing m hm τ']
  exact ((W⁄w.Completion).toRatAddCircle_infiniteTateWeilPairing m
    (by simpa using hm.map (algebraMap K w.Completion)) _ _).symm

/-- The local Tate pairings of restrictions of two global classes vanish at all but finitely
many finite places. -/
theorem hasFiniteSupport_localTateWeilPairing_torsionRes
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      (W⁄(v.adicCompletion K)).localTateWeilPairing m
        (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
        (W.torsionRes (τ v) m a) (W.torsionRes (τ v) m b)).HasFiniteSupport := by
  have := hm.neZero_natCast
  refine (hasFiniteSupport_finiteInvAt K (W.torsionWeilBrauerPairing m hm a b)).subset ?_
  intro v hv
  rw [Function.mem_support, W.finiteInvAt_torsionWeilBrauerPairing m hm a b v (τ v)]
  exact fun h ↦ hv (ZMod.toRatAddCircle_injective m (h.trans (map_zero _).symm))

/-- *Global reciprocity for the Weil cup product ($`\mathbb{Q}/\mathbb{Z}` form).* The finite-place
local Tate pairings of two global torsion-cohomology classes, embedded in $`\mathbb{Q}/\mathbb{Z}`
by $`k \mapsto k/m`, together with the archimedean Brauer invariants of their Weil cup product, sum
to zero. The finite-place sum has finite support by
{name}`hasFiniteSupport_localTateWeilPairing_torsionRes`. All choices of embeddings of separable
closures are allowed, independently at each place. -/
theorem finsum_toRatAddCircle_localTateWeilPairing_add_sum_infiniteInvMap_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), ZMod.toRatAddCircle m
      ((W⁄(v.adicCompletion K)).localTateWeilPairing m
        (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
        (W.torsionRes (τ v) m a) (W.torsionRes (τ v) m b))) +
      ∑ w : InfinitePlace K, infiniteInvMap w
        ((W⁄w.Completion).torsionWeilBrauerPairing m
          (by simpa using hm.map (algebraMap K w.Completion))
          (W.torsionRes (τ' w) m a) (W.torsionRes (τ' w) m b)) = 0 := by
  simp_rw [← W.finiteInvAt_torsionWeilBrauerPairing m hm a b _ (τ _),
    ← W.brBaseChange_torsionWeilBrauerPairing m hm (τ' _), ← infiniteInvAt_apply]
  exact finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K _

/-- *Global reciprocity for the Weil cup product ({lean}`ZMod m` form).* For two global classes in
$`H^1(K, E[m])`, the finite-place {lean}`ZMod m`-valued local Tate pairings and the infinite-place
{lean}`ZMod m`-valued archimedean local Tate pairings sum to zero in {lean}`ZMod m`. -/
theorem finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    have := hm.neZero_natCast
    (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      (W⁄(v.adicCompletion K)).localTateWeilPairing m
        (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
        (W.torsionRes (τ v) m a) (W.torsionRes (τ v) m b)) +
      ∑ w : InfinitePlace K,
        (W⁄w.Completion).infiniteTateWeilPairing m
          (W.torsionRes (τ' w) m a) (W.torsionRes (τ' w) m b) = 0 := by
  have := hm.neZero_natCast
  apply ZMod.toRatAddCircle_injective m
  rw [map_zero, map_add,
    (ZMod.toRatAddCircle m).map_finsum
      (W.hasFiniteSupport_localTateWeilPairing_torsionRes m hm a b τ),
    map_sum]
  convert W.finsum_toRatAddCircle_localTateWeilPairing_add_sum_infiniteInvMap_eq_zero
    m hm a b τ τ' using 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact (W⁄w.Completion).toRatAddCircle_infiniteTateWeilPairing m
    (by simpa using hm.map (algebraMap K w.Completion)) _ _
end WeierstrassCurve

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology TauCeti.ClassFieldTheory Hom
open IsDedekindDomain _root_.NumberField

variable {K : Type} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
  (b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff)

/-- At an infinite place, the local invariant of the global isogeny Weil cup product is the
archimedean local Tate pairing of the restrictions, embedded in $`\mathbb{Q}/\mathbb{Z}` by
$`k \mapsto k/n`, $`n = \deg \varphi`. The second class is restricted into the kernel of the dual of
the base change of {lean}`φ` ({name}`TauCeti.Isogeny.dualKerRes`). -/
theorem infiniteInvAt_kerWeilBrauerPairing (hn : IsUnit (φ.degree : K)) (w : InfinitePlace K)
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    infiniteInvAt K w (φ.kerWeilBrauerPairing hn a b) =
      ZMod.toRatAddCircle (φ.baseChange w.Completion).degree
        ((φ.baseChange w.Completion).infiniteTateKerWeilPairing (φ.kerRes τ' a)
          (φ.dualKerRes τ' b)) := by
  have hnw : IsUnit ((φ.baseChange w.Completion).degree : w.Completion) :=
    isUnit_natCast_of_ne_zero ℚ (φ.baseChange w.Completion).degree_ne_zero
  rw [infiniteInvAt_apply, φ.brBaseChange_kerWeilBrauerPairing τ' hn hnw]
  exact ((φ.baseChange w.Completion).toRatAddCircle_infiniteTateKerWeilPairing hnw _ _).symm

variable [NumberField K]

/-- At a finite place, the local invariant of the global isogeny Weil cup product is the local Tate
pairing of the restrictions, embedded in $`\mathbb{Q}/\mathbb{Z}` by $`k \mapsto k/n`,
$`n = \deg \varphi`. The second class is restricted into the kernel of the dual of the base change
of {lean}`φ` ({name}`TauCeti.Isogeny.dualKerRes`). No prime-to-residue-characteristic hypothesis is
required. -/
theorem finiteInvAt_kerWeilBrauerPairing (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    finiteInvAt K v (φ.kerWeilBrauerPairing (isUnit_natCast_of_ne_zero ℚ φ.degree_ne_zero) a b) =
      ZMod.toRatAddCircle (φ.baseChange (v.adicCompletion K)).degree
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes τ a) (φ.dualKerRes τ b)) := by
  rw [finiteInvAt_apply, φ.brBaseChange_kerWeilBrauerPairing τ _
    (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)]
  exact ((φ.baseChange (v.adicCompletion K)).toRatAddCircle_localTateKerWeilPairing _ _ _).symm

/-- The local Tate pairings of the restrictions of two global classes, for an isogeny and its
dual, vanish at all but finitely many finite places. -/
theorem hasFiniteSupport_localTateKerWeilPairing_kerRes
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦ ZMod.toRatAddCircle
      (φ.baseChange (v.adicCompletion K)).degree
      ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
        (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
        (φ.kerRes (τ v) a) (φ.dualKerRes (τ v) b))).HasFiniteSupport := by
  refine (hasFiniteSupport_finiteInvAt K
    (φ.kerWeilBrauerPairing (isUnit_natCast_of_ne_zero ℚ φ.degree_ne_zero) a b)).subset ?_
  intro v hv
  rwa [Function.mem_support, φ.finiteInvAt_kerWeilBrauerPairing a b v (τ v)]

/-- *Global reciprocity for the isogeny Weil cup product.* Let $`\varphi : E_1 \to E_2` be an
isogeny of elliptic curves over a number field {lean}`K`, of degree $`n`, and let
$`a \in H^1(K, E_1[\varphi])` and $`b \in H^1(K, E_2[\hat{\varphi}])`. The local Tate pairings of
their restrictions at the finite places and the archimedean local Tate pairings at the infinite
places, each embedded in $`\mathbb{Q}/\mathbb{Z}` by $`k \mapsto k/n`, sum to zero. The finite-place
sum has finite support by {name}`TauCeti.Isogeny.hasFiniteSupport_localTateKerWeilPairing_kerRes`.
All choices of embeddings of separable closures are allowed, independently at each place. -/
theorem finsum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), ZMod.toRatAddCircle
      (φ.baseChange (v.adicCompletion K)).degree
      ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
        (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
        (φ.kerRes (τ v) a) (φ.dualKerRes (τ v) b))) +
      ∑ w : InfinitePlace K, ZMod.toRatAddCircle (φ.baseChange w.Completion).degree
        ((φ.baseChange w.Completion).infiniteTateKerWeilPairing (φ.kerRes (τ' w) a)
          (φ.dualKerRes (τ' w) b)) = 0 := by
  simp only [← φ.finiteInvAt_kerWeilBrauerPairing a b _ (τ _),
    ← φ.infiniteInvAt_kerWeilBrauerPairing a b (isUnit_natCast_of_ne_zero ℚ φ.degree_ne_zero) _
      (τ' _)]
  exact finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K _

/-- *Orthogonality of global classes satisfying the Selmer local conditions outside {lean}`S`.* Let
$`a \in H^1(K, E_1[\varphi])` and $`b \in H^1(K, E_2[\hat{\varphi}])` be global classes whose images
in $`H^1(K, E_1)` and $`H^1(K, E_2)` are locally trivial at every place outside a finite set
{lean}`S` of places, finite or infinite. Then the local Tate pairings of their restrictions at the
finite places of {lean}`S` and the archimedean local Tate pairings at the infinite places of
{lean}`S`, embedded in $`\mathbb{Q}/\mathbb{Z}`, sum to zero. This is the orthogonality half of
global duality for the localisations of the Selmer groups of {lean}`φ` and $`\hat{\varphi}` relaxed
at {lean}`S`. -/
theorem sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    (S : Finset (GlobalNumberFields.Place K))
    (ha : ∀ v, .inl v ∉ S → W₁.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb : ∀ v, .inl v ∉ S → W₂.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0)
    (ha' : ∀ w, .inr w ∉ S → W₁.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb' : ∀ w, .inr w ∉ S → W₂.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0) :
    ∑ v ∈ S.toLeft, ZMod.toRatAddCircle (φ.baseChange (v.adicCompletion K)).degree
      ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
        (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
        (φ.kerRes (τ v) a) (φ.dualKerRes (τ v) b)) +
      ∑ w ∈ S.toRight, ZMod.toRatAddCircle (φ.baseChange w.Completion).degree
        ((φ.baseChange w.Completion).infiniteTateKerWeilPairing (φ.kerRes (τ' w) a)
          (φ.dualKerRes (τ' w) b)) = 0 := by
  have h :=
    φ.finsum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero
      a b τ τ'
  rwa [finsum_eq_sum_of_support_subset _ (s := S.toLeft) fun v hv ↦ by_contra fun hvS ↦ hv <| by
      rw [Finset.mem_coe, Finset.mem_toLeft] at hvS
      rw [toRatAddCircle_localTateKerWeilPairing,
        φ.kerWeilBrauerPairing_kerRes_dualKerRes_eq_zero _ _ (ha v hvS) (hb v hvS), map_zero],
    ← Finset.sum_subset (Finset.subset_univ S.toRight) fun w _ hw ↦ by
      rw [Finset.mem_toRight] at hw
      rw [(φ.baseChange w.Completion).toRatAddCircle_infiniteTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange w.Completion).degree_ne_zero),
        φ.kerWeilBrauerPairing_kerRes_dualKerRes_eq_zero _ _ (ha' w hw) (hb' w hw), map_zero]] at h

/-- *Orthogonality of global classes satisfying the Selmer local conditions outside {lean}`S` in
$`\mathbb{Z}/(\deg \varphi)\mathbb{Z}`.* Under the same hypotheses as
{name}`sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`, the
finite sum over the finite places of {lean}`S` of the local Tate pairings and the infinite places of
{lean}`S` of the archimedean local Tate pairings, transported from
$`\operatorname{ZMod}(\deg(\operatorname{baseChange}(\varphi, K_v)))` to
$`\operatorname{ZMod}(\deg(\varphi))` along {name}`TauCeti.Isogeny.degree_baseChange` applied to φ,
is zero. -/
theorem sum_ringEquivCongr_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    (S : Finset (GlobalNumberFields.Place K))
    (ha : ∀ v, .inl v ∉ S → W₁.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb : ∀ v, .inl v ∉ S → W₂.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0)
    (ha' : ∀ w, .inr w ∉ S → W₁.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb' : ∀ w, .inr w ∉ S → W₂.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0) :
    ∑ v ∈ S.toLeft,
        ZMod.ringEquivCongr (φ.degree_baseChange (K := v.adicCompletion K))
          ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
            (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
            (φ.kerRes (τ v) a) (φ.dualKerRes (τ v) b)) +
      ∑ w ∈ S.toRight,
        ZMod.ringEquivCongr (φ.degree_baseChange (K := w.Completion))
          ((φ.baseChange w.Completion).infiniteTateKerWeilPairing
            (φ.kerRes (τ' w) a) (φ.dualKerRes (τ' w) b)) = 0 := by
  apply ZMod.toRatAddCircle_injective φ.degree
  rw [map_zero, _root_.map_add, map_sum, map_sum]
  simp_rw [ZMod.toRatAddCircle_ringEquivCongr]
  exact φ.sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero
    a b τ τ' S ha hb ha' hb'

/-- *Orthogonality of global classes satisfying the Selmer local conditions outside a finite set
{lean}`S` of finite places in $`\mathbb{Q}/\mathbb{Z}`.* Specialisation of
{name}`sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero` to
{lean}`S.disjSum ∅` when the classes are locally trivial at every infinite place. -/
theorem sum_toRatAddCircle_localTateKerWeilPairing_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (ha : ∀ v ∉ S, W₁.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb : ∀ v ∉ S, W₂.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0)
    (ha' : ∀ w, W₁.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb' : ∀ w, W₂.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0) :
    ∑ v ∈ S,
      ZMod.toRatAddCircle (φ.baseChange (v.adicCompletion K)).degree
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes (τ v) a) (φ.dualKerRes (τ v) b)) = 0 := by
  have h :=
    φ.sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero
      a b τ τ' (S.disjSum ∅)
      (fun v hv ↦ ha v (by simpa using hv)) (fun v hv ↦ hb v (by simpa using hv))
      (fun w _ ↦ ha' w) (fun w _ ↦ hb' w)
  rwa [Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.sum_empty, add_zero] at h

/-- *Orthogonality of global classes satisfying the Selmer local conditions outside a finite set
{lean}`S` of finite places in $`\mathbb{Z}/(\deg \varphi)\mathbb{Z}`.* Under the same hypotheses as
{name}`sum_toRatAddCircle_localTateKerWeilPairing_eq_zero`, the sum over {lean}`S` of the local Tate
pairings, transported from $`\operatorname{ZMod}(\deg(\operatorname{baseChange}(\varphi, K_v)))` to
$`\operatorname{ZMod}(\deg(\varphi))` along {name}`TauCeti.Isogeny.degree_baseChange` applied to φ,
is zero. -/
theorem sum_ringEquivCongr_localTateKerWeilPairing_eq_zero
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (ha : ∀ v ∉ S, W₁.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb : ∀ v ∉ S, W₂.pointRes (τ v)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0)
    (ha' : ∀ w, W₁.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb' : ∀ w, W₂.pointRes (τ' w)
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0) :
    ∑ v ∈ S,
      ZMod.ringEquivCongr (φ.degree_baseChange (K := v.adicCompletion K))
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes (τ v) a) (φ.dualKerRes (τ v) b)) = 0 := by
  apply ZMod.toRatAddCircle_injective φ.degree
  rw [map_zero, map_sum]
  simp_rw [ZMod.toRatAddCircle_ringEquivCongr]
  exact φ.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero a b τ τ' S ha hb ha' hb'

end TauCeti.Isogeny

