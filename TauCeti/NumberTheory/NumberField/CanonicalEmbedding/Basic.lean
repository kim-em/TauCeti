/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinatewise embeddings, sup norm, and the integer lattice in the mixed space

Mathlib's {name}`NumberField.mixedEmbedding` of $`K`, a ring homomorphism from $`K` to
$`\operatorname{mixedSpace}(K)`, sends a single field element $`x : K` to its tuple of archimedean
embeddings $`(\varphi_w x)_w` across the real and complex infinite places of $`K`. When a family
$`(g(w))_w : \operatorname{InfinitePlace}(K) \to K` varies with the infinite place — for example,
the coefficients of place-dependent linear forms in Diophantine approximation — the ring
homomorphism {forward}`TauCeti.NumberField.mixedEmbedding.mixedDiag` of $`K` assembles $`(g w)_w`
into the element of $`\operatorname{mixedSpace}(K)` whose $`w`-coordinate agrees with
$`\operatorname{mixedEmbedding}(K, g(w))`.

For a number field $`K`, the sup norm of $`\operatorname{mixedEmbedding}(K, x)` on
$`\operatorname{mixedSpace}(K)` equals the house of $`x`
({forward}`TauCeti.NumberField.norm_mixedEmbedding`), and $`\operatorname{mixedEmbedding}(K)` embeds
$`\mathcal{O} K` injectively onto {name}`NumberField.mixedEmbedding.integerLattice` of $`K` (a
subset of $`\operatorname{mixedSpace}(K)`), packaged here as a $`\mathbb{Z}`-linear equivalence
{forward}`TauCeti.NumberField.mixedEmbedding.integerLatticeEquiv` of $`K`.

## Main definitions

* {forward}`TauCeti.NumberField.mixedEmbedding.mixedDiag`: the ring homomorphism
  from $`(\operatorname{InfinitePlace}(K) \to K)` to $`\operatorname{mixedSpace}(K)` taking $`g` to
  $`((\varphi_w(g(w)))_{w \text{ real}}, (\varphi_w(g(w)))_{w \text{ complex}})`.
* {forward}`TauCeti.NumberField.mixedEmbedding.integerLatticeEquiv` of $`K`: the
  $`\mathbb{Z}`-linear equivalence from $`\mathcal{O} K` to
  {name}`NumberField.mixedEmbedding.integerLattice` of $`K` induced by
  $`\operatorname{mixedEmbedding}(K)`.

## Main results

* {forward}`TauCeti.NumberField.mixedEmbedding.mixedDiag_apply_isReal` and
  {forward}`TauCeti.NumberField.mixedEmbedding.mixedDiag_apply_isComplex`: real and complex
  coordinates of $`\operatorname{mixedDiag}(K, g)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedDiag_const`: on a constant family
  {forward_lean}`fun _ ↦ x`, $`\operatorname{mixedDiag}(K)` agrees with
  $`\operatorname{mixedEmbedding}(K, x)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.normAtPlace_congr`:
  $`\operatorname{normAtPlace}(w, x)` depends only on the $`w`-coordinate of $`x`.
* {forward}`TauCeti.NumberField.mixedEmbedding.normAtPlace_mixedDiag`:
  $`\operatorname{normAtPlace}(w, \operatorname{mixedDiag}(K, g)) = w(g(w))`.
* {forward}`TauCeti.NumberField.mixedEmbedding.abs_normAtPlace_sub_normAtPlace_le`:
  $`|\operatorname{normAtPlace}(w, x) - \operatorname{normAtPlace}(w, y)| \le \operatorname{normAtPlace}(w, x - y)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.normAtPlace_le_norm`:
  $`\operatorname{normAtPlace}(w, x) \le \|x\|`.
* {forward}`TauCeti.NumberField.mixedEmbedding.abs_normAtPlace_sub_normAtPlace_le_norm`:
  $`|\operatorname{normAtPlace}(w, x) - \operatorname{normAtPlace}(w, y)| \le \|x - y\|`.
* {forward}`TauCeti.NumberField.norm_mixedEmbedding`:
  $`\|\operatorname{mixedEmbedding}(K, x)\| = \operatorname{house}(x)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.coe_integerLatticeEquiv` and
  {forward}`TauCeti.NumberField.mixedEmbedding.mixedEmbedding_integerLatticeEquiv_symm`: coercing
  $`\operatorname{integerLatticeEquiv}(K, x)` and $`\operatorname{integerLatticeEquiv}(K)^{-1}(y)`
  into $`\operatorname{mixedSpace}(K)`.
* {forward}`NumberField.mixedEmbedding.norm_eq_prod_mul_prod`:
  {name}`NumberField.mixedEmbedding.norm` of $`x` is the product of $`\|x_1(w)\|` over the real
  places times the product of $`\|x_2(w)\|^2` over the complex places.
* {forward}`NumberField.mixedEmbedding.mixedSpace.norm_eq_prod_norm_sq`: only the complex factors
  remain over a totally complex field.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

variable (K : Type*) [Field K]

/-- The ring homomorphism assembling a family $`(g w)_w` indexed by the infinite places of {lean}`K`
into an element of {lean}`mixedSpace K` whose $`w`-coordinate agrees with
$`\operatorname{mixedEmbedding}(K, g(w))`. -/
noncomputable def mixedDiag : (InfinitePlace K → K) →+* mixedSpace K :=
  RingHom.prod
    (RingHom.pi fun w ↦ (embedding_of_isReal w.property).comp (Pi.evalRingHom _ w.val))
    (RingHom.pi fun w ↦ w.val.embedding.comp (Pi.evalRingHom _ w.val))

variable {K}

/-- Real coordinate of {lean}`mixedDiag K g` at a real infinite place {lean}`w`. -/
@[simp]
theorem mixedDiag_apply_isReal (g : InfinitePlace K → K)
    (w : {w : InfinitePlace K // IsReal w}) :
    (mixedDiag K g).1 w = embedding_of_isReal w.property (g w.val) := by
  rfl

/-- Complex coordinate of {lean}`mixedDiag K g` at a complex infinite place {lean}`w`. -/
@[simp]
theorem mixedDiag_apply_isComplex (g : InfinitePlace K → K)
    (w : {w : InfinitePlace K // IsComplex w}) :
    (mixedDiag K g).2 w = w.val.embedding (g w.val) := by
  rfl

/-- On a constant family {lean}`fun _ ↦ x`, {lean}`mixedDiag K` reduces to
{lean}`mixedEmbedding K x`. -/
@[simp]
theorem mixedDiag_const (x : K) :
    mixedDiag K (fun _ ↦ x) = mixedEmbedding K x := by
  ext <;> simp

/-- {lean}`normAtPlace w` depends only on the {lean}`w`-coordinate of an element of
{lean}`mixedSpace K`. -/
theorem normAtPlace_congr (w : InfinitePlace K) {x y : mixedSpace K}
    (h₁ : ∀ hw : IsReal w, x.1 ⟨w, hw⟩ = y.1 ⟨w, hw⟩)
    (h₂ : ∀ hw : IsComplex w, x.2 ⟨w, hw⟩ = y.2 ⟨w, hw⟩) :
    normAtPlace w x = normAtPlace w y := by
  by_cases hw : IsReal w
  · simp [normAtPlace_apply_of_isReal hw, h₁ hw]
  · have hwc : IsComplex w := not_isReal_iff_isComplex.mp hw
    simp [normAtPlace_apply_of_isComplex hwc, h₂ hwc]

/-- At any infinite place {lean}`w`, the norm of {lean}`mixedDiag K g` is {lean}`w (g w)`. -/
@[simp]
theorem normAtPlace_mixedDiag (w : InfinitePlace K) (g : InfinitePlace K → K) :
    normAtPlace w (mixedDiag K g) = w (g w) := by
  rw [← normAtPlace_apply]
  exact normAtPlace_congr w (fun hw ↦ by simp) (fun hwc ↦ by simp)

/-- Reverse triangle inequality for {lean}`normAtPlace w`: the absolute difference of local norms at
{lean}`w` is at most the local norm of the difference. -/
theorem abs_normAtPlace_sub_normAtPlace_le (w : InfinitePlace K) (x y : mixedSpace K) :
    |normAtPlace w x - normAtPlace w y| ≤ normAtPlace w (x - y) := by
  rcases w.isReal_or_isComplex with hw | hw
  · simpa only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply] using
      abs_norm_sub_norm_le (x.1 ⟨w, hw⟩) (y.1 ⟨w, hw⟩)
  · simpa only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply] using
      abs_norm_sub_norm_le (x.2 ⟨w, hw⟩) (y.2 ⟨w, hw⟩)

open scoped Classical in
/-- At every infinite place {lean}`w`, the local norm {lean}`normAtPlace w x` is at most the sup
norm $`\|x\|` on {lean}`mixedSpace K`. -/
theorem normAtPlace_le_norm [NumberField K] (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun u ↦ normAtPlace u x) (Finset.mem_univ w)

open scoped Classical in
/-- At every infinite place {lean}`w`, {lean}`normAtPlace w` is 1-Lipschitz with respect to the sup
norm on {lean}`mixedSpace K`: {lean}`|normAtPlace w x - normAtPlace w y| ≤ ‖x - y‖`. -/
theorem abs_normAtPlace_sub_normAtPlace_le_norm [NumberField K]
    (w : InfinitePlace K) (x y : mixedSpace K) :
    |normAtPlace w x - normAtPlace w y| ≤ ‖x - y‖ :=
  (abs_normAtPlace_sub_normAtPlace_le w x y).trans (normAtPlace_le_norm w (x - y))

/-- The $`\mathbb{Z}`-linear equivalence {lean}`𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K` induced
by {lean}`mixedEmbedding K`. -/
noncomputable def integerLatticeEquiv (K : Type*) [Field K] [NumberField K] :
    𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K :=
  LinearEquiv.ofInjective
    ((mixedEmbedding K).toIntAlgHom.toLinearMap.comp
      ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ))
    (fun _ _ hxy ↦ RingOfIntegers.ext <| mixedEmbedding_injective K (by simpa using hxy))

/-- Coercing {lean}`integerLatticeEquiv K x` to {lean}`mixedSpace K` evaluates
{lean}`mixedEmbedding K` at {lean}`x`. -/
@[simp]
theorem coe_integerLatticeEquiv [NumberField K] (x : 𝓞 K) :
    (integerLatticeEquiv K x : mixedSpace K) = mixedEmbedding K (x : K) :=
  (rfl)

/-- Applying {lean}`mixedEmbedding K` to {lean}`(integerLatticeEquiv K).symm y` recovers
{lean}`(y : mixedSpace K)`.
-/
@[simp]
theorem mixedEmbedding_integerLatticeEquiv_symm [NumberField K]
    (y : mixedEmbedding.integerLattice K) :
    mixedEmbedding K (((integerLatticeEquiv K).symm y : 𝓞 K) : K) = (y : mixedSpace K) := by
  rw [← coe_integerLatticeEquiv, LinearEquiv.apply_symm_apply]

end TauCeti.NumberField.mixedEmbedding

namespace TauCeti.NumberField

open Classical in
/-- On {lean}`mixedSpace K`, the sup norm of {lean}`mixedEmbedding K x` is the house of {lean}`x`.
-/
@[simp]
theorem norm_mixedEmbedding {K : Type*} [Field K] [NumberField K] (x : K) :
    ‖mixedEmbedding K x‖ = house x := by
  refine le_antisymm ?_ ?_
  · rw [norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ ↦ ?_
    rw [normAtPlace_apply, ← norm_embedding_eq]
    exact norm_embedding_le_house x w.embedding
  · rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply, ← normAtPlace_apply]
    exact mixedEmbedding.normAtPlace_le_norm (InfinitePlace.mk φ) (mixedEmbedding K x)

end TauCeti.NumberField

namespace NumberField.mixedEmbedding

open scoped Classical in
/-- The norm $`N(x)` of a point of the mixed space is the product of the absolute values of its
real coordinates and of the squared absolute values of its complex coordinates. -/
protected theorem norm_eq_prod_mul_prod {K : Type*} [Field K] [NumberField K]
    (x : mixedSpace K) :
    mixedEmbedding.norm x = (∏ w, ‖x.1 w‖) * ∏ w, ‖x.2 w‖ ^ 2 := by
  rw [mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by
      rw [normAtPlace_apply_of_isReal w.prop, mult_isReal w, pow_one]
  · exact Finset.prod_congr rfl fun w _ ↦ by
      rw [normAtPlace_apply_of_isComplex w.prop, mult_isComplex w]

open scoped Classical in
/-- For a totally complex field the mixed norm is the product of the squared norms of the
complex coordinates. -/
theorem mixedSpace.norm_eq_prod_norm_sq {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (x : mixedSpace K) :
    mixedEmbedding.norm x = ∏ w, ‖x.2 w‖ ^ 2 := by
  have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyComplex.nrRealPlaces_eq_zero (K := K))
  simp [mixedEmbedding.norm_eq_prod_mul_prod]

end NumberField.mixedEmbedding
