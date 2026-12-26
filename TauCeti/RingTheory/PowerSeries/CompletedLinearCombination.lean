/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Exact.Pi
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Completing a column-finite linear map from polynomial chains to power-series chains

Let $`\sigma` be a set of generators and $`g : \sigma \to (\sigma \to_0 R[X])` a family of finitely
supported chains, so that {name}`Finsupp.linearCombination` over $`R[X]` applied to $`g` is an
$`R[X]`-linear map on the finitely supported chains $`\sigma \to_0 R[X]`, with matrix coefficients
$`g(C, D)`. Suppose that every generator $`D` occurs in only finitely many of the chains $`g(C)`:
the matrix is _column finite_. Then the same matrix acts on the *completed chains*
$`\sigma \to R[[X]]`, the full direct product over the generators with no condition on the support,
by

$`c \mapsto \left(D \mapsto \sum_{C} g(C, D) \cdot c(C)\right)`

({forward}`TauCeti.completedLinearCombination`), a finite sum in every component. This is how chain
complexes over $`R[X]` with infinitely many generators, such as lattice complexes, are completed
over $`R[[X]]`.

Applying a ring homomorphism $`f` from $`R` to $`S` to every coefficient is a semilinear map of
completed chains ({forward}`TauCeti.completedChainMap`). It is onto when $`f` is, and when
$`\ker f = (u)` a completed chain maps to zero exactly when it is a multiple of $`u`, as for
finitely supported chains
({name (scope := "TauCeti.LinearAlgebra.Finsupp.MapRange")}`Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton`).

The completed map extends {name}`Finsupp.linearCombination` over $`R[X]` applied to $`g` on
polynomial chains ({forward}`TauCeti.completedLinearCombination_coe`), squares to zero when the
finite-support map does ({forward}`TauCeti.completedLinearCombination_comp_self`), and is natural in
the coefficient ring ({forward}`TauCeti.completedChainMap_comp_completedLinearCombination`).

## Main definitions

* {forward}`TauCeti.completedChainMap`: applying a ring homomorphism to every coefficient of a
  completed chain.
* {forward}`TauCeti.completedLinearCombination`: the completion of a column-finite
  {name}`Finsupp.linearCombination` over $`R[X]` applied to $`g` to the completed chains
  $`\sigma \to R[[X]]`.

## Main results

* {forward}`TauCeti.completedChainMap_surjective`: the change of coefficients along a surjective
  ring homomorphism is onto.
* {forward}`TauCeti.exact_smul_completedChainMap_of_ker_eq_span_singleton`: if $`\ker f = (u)`, the
  completed chains reducing to zero along $`f` are the multiples of $`u`.

* {forward}`TauCeti.completedLinearCombination_apply`,
  {forward}`TauCeti.completedLinearCombination_apply_eq_sum`: the components of the completed map.
* {forward}`TauCeti.completedLinearCombination_single`: the completed map on a chain supported at
  one generator.
* {forward}`TauCeti.completedLinearCombination_coe`: the completed map extends the finite-support
  map.
* {forward}`TauCeti.completedLinearCombination_comp_self`: it squares to zero when the
  finite-support map does.
* {forward}`TauCeti.completedLinearCombination_completedChainMap`,
  {forward}`TauCeti.completedChainMap_comp_completedLinearCombination`: naturality in the
  coefficient ring.
-/

public section

open Polynomial

namespace TauCeti

/-! ### Change of coefficients of completed chains -/

section ChangeOfCoefficients

variable (σ : Type*) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)

/-- Applying a ring homomorphism {lean}`f : R →+* S` to every coefficient of a completed chain
$`\sigma \to R[[X]]`, a map semilinear along the induced map {lean}`PowerSeries.map f`, a ring
homomorphism from $`R[[X]]` to $`S[[X]]`. -/
noncomputable def completedChainMap :
    (σ → PowerSeries R) →ₛₗ[PowerSeries.map f] σ → PowerSeries S where
  toFun c C := PowerSeries.map f (c C)
  map_add' c d := funext fun C => map_add _ (c C) (d C)
  map_smul' r c := funext fun C => map_mul _ r (c C)

variable {σ f}

/-- The component at {name}`C` of the image of a completed chain is the image of its component. -/
@[simp]
theorem completedChainMap_apply (c : σ → PowerSeries R) (C : σ) :
    completedChainMap σ f c C = PowerSeries.map f (c C) :=
  (rfl)

/-- Applying a surjective ring homomorphism to every coefficient of a completed chain is onto. -/
theorem completedChainMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (completedChainMap σ f) :=
  Function.Surjective.piMap fun _ => PowerSeries.map_surjective f hf

end ChangeOfCoefficients

/-- If the kernel of the ring homomorphism {lean}`f` is generated by {lean}`u`, a completed chain
reduces to zero along {lean}`f` exactly when it is a multiple of {lean}`u`. -/
theorem exact_smul_completedChainMap_of_ker_eq_span_singleton {σ R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} {u : R} (h : RingHom.ker f = Ideal.span {u}) :
    Function.Exact (PowerSeries.C u • · : (σ → PowerSeries R) → σ → PowerSeries R)
      (completedChainMap σ f) := by
  have hker := PowerSeries.ker_map_of_ker_eq_span_singleton h
  have h : ∀ _ : σ, Function.Exact (PowerSeries.C u * · : PowerSeries R → _)
      (PowerSeries.map f) := fun _ φ => by
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton', Set.mem_range]
    simp [mul_comm]
  exact Function.Exact.piMap h

/-! ### The completion of a column-finite linear combination -/

section CompletedLinearCombination

variable {σ R : Type*} [CommSemiring R]

variable (g : σ → σ →₀ R[X]) (hg : ∀ D, {C | g C D ≠ 0}.Finite)

/-- The *completion of a column-finite {lean}`Finsupp.linearCombination R[X] g`* to the completed
chains $`\sigma \to R[[X]]`. Its component at $`D` is the finite sum, over the generators {name}`C`
whose chain $`g(C)` involves $`D`, of $`g(C, D)` times the component at {name}`C`
({forward}`completedLinearCombination_apply`). -/
noncomputable def completedLinearCombination :
    (σ → PowerSeries R) →ₗ[PowerSeries R] σ → PowerSeries R where
  toFun c D := ∑ C ∈ (hg D).toFinset, (g C D : PowerSeries R) * c C
  map_add' c d := by
    funext D
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext D
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => mul_left_comm _ _ _

variable {g}

/-- The terms of the sum defining a component of the completed map vanish outside any set
containing the generators whose chain involves that component. -/
private theorem support_mul_subset (c : σ → PowerSeries R) (D : σ) {s : Set σ}
    (hs : ∀ C, g C D ≠ 0 → C ∈ s) :
    (Function.support fun C => (g C D : PowerSeries R) * c C) ⊆ s :=
  fun C hC => hs C fun h0 => hC (by simp only [h0, Polynomial.coe_zero, zero_mul])

/-- *The components of the completed map.* The component at {lean}`D` is the sum, over all
generators {name}`C`, of $`g(C, D)` times the component at {name}`C`; only finitely many terms are
nonzero. -/
theorem completedLinearCombination_apply (c : σ → PowerSeries R) (D : σ) :
    completedLinearCombination g hg c D = ∑ᶠ C, (g C D : PowerSeries R) * c C :=
  (finsum_eq_sum_of_support_subset _
    (support_mul_subset c D fun _ hC => (hg D).mem_toFinset.mpr hC)).symm

/-- The component at {lean}`D` of the completed map is a sum over any finite set containing the
generators whose chain involves {lean}`D`. -/
theorem completedLinearCombination_apply_eq_sum (c : σ → PowerSeries R) (D : σ) {s : Finset σ}
    (hs : ∀ C, g C D ≠ 0 → C ∈ s) :
    completedLinearCombination g hg c D = ∑ C ∈ s, (g C D : PowerSeries R) * c C := by
  rw [completedLinearCombination_apply]
  exact finsum_eq_sum_of_support_subset _ (support_mul_subset c D hs)

/-- The completed map sends the completed chain supported at a single generator {name}`C` with value
{lean}`φ` to {lean}`φ` times the chain {lean}`g C`, read as power series. -/
@[simp]
theorem completedLinearCombination_single [DecidableEq σ] (C : σ) (φ : PowerSeries R) :
    completedLinearCombination g hg (Pi.single C φ) = fun D => φ * (g C D : PowerSeries R) := by
  funext D
  rw [completedLinearCombination_apply_eq_sum hg _ D (s := {C} ∪ (hg D).toFinset)
    fun B hB => Finset.mem_union_right _ ((hg D).mem_toFinset.mpr hB),
    Finset.sum_eq_single_of_mem C (Finset.mem_union_left _ (Finset.mem_singleton_self C))
      fun B _ hB => by rw [Pi.single_eq_of_ne hB, mul_zero],
    Pi.single_eq_same, mul_comm]

/-- *The completed map extends the finite-support map*: reading the coefficients of a
polynomial chain as power series intertwines {lean}`Finsupp.linearCombination R[X] g` with its
completion. -/
theorem completedLinearCombination_coe (x : σ →₀ R[X]) :
    completedLinearCombination g hg (fun C => (x C : PowerSeries R)) =
      fun D => (Finsupp.linearCombination R[X] g x D : PowerSeries R) := by
  funext D
  have hs : ∀ C, g C D ≠ 0 → C ∈ (hg D).toFinset := fun _ hC => (hg D).mem_toFinset.mpr hC
  rw [completedLinearCombination_apply_eq_sum hg _ D hs,
    Finsupp.linearCombination_apply_eq_sum_of_forall_ne_zero x D hs, Polynomial.coe_sum]
  exact Finset.sum_congr rfl fun C _ => by rw [smul_eq_mul, Polynomial.coe_mul, mul_comm]

/-- *The completed map squares to zero when the finite-support map does.* The component at $`D`
of the square is a finite sum of multiples of the coefficients of $`D` in the squares of the
chains $`g(B)`, which vanish. -/
theorem completedLinearCombination_comp_self
    (h : Finsupp.linearCombination R[X] g ∘ₗ Finsupp.linearCombination R[X] g = 0) :
    completedLinearCombination g hg ∘ₗ completedLinearCombination g hg = 0 := by
  classical
  refine LinearMap.ext fun c => funext fun D => ?_
  set s := (hg D).toFinset
  set T := s.biUnion fun C => (hg C).toFinset
  have hs : ∀ C, g C D ≠ 0 → C ∈ s := fun _ hC => (hg D).mem_toFinset.mpr hC
  have hinner : ∀ C ∈ s, completedLinearCombination g hg c C =
      ∑ B ∈ T, (g B C : PowerSeries R) * c B :=
    fun C hC => completedLinearCombination_apply_eq_sum hg c C fun B hB =>
      Finset.mem_biUnion.mpr ⟨C, hC, (hg C).mem_toFinset.mpr hB⟩
  -- The coefficient of `D` in the square of the chain `g B` vanishes, and is the inner sum below.
  have hcoeff : ∀ B, ∑ C ∈ s, g B C * g C D = 0 := by
    intro B
    have hB := congr_arg (fun x : σ →₀ R[X] => x D) (LinearMap.congr_fun h (Finsupp.single B 1))
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.zero_apply, _root_.zero_apply] at hB
    rw [Finsupp.linearCombination_apply_eq_sum_of_forall_ne_zero _ D hs] at hB
    simpa only [smul_eq_mul] using hB
  rw [LinearMap.comp_apply, completedLinearCombination_apply_eq_sum hg _ D hs,
    Finset.sum_congr rfl fun C hC => by rw [hinner C hC], LinearMap.zero_apply, Pi.zero_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun B _ => ?_
  calc ∑ C ∈ s, (g C D : PowerSeries R) * ((g B C : PowerSeries R) * c B)
      = ((∑ C ∈ s, g B C * g C D : R[X]) : PowerSeries R) * c B := by
        rw [Polynomial.coe_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun C _ => by rw [Polynomial.coe_mul]; ring
    _ = 0 := by rw [hcoeff B, Polynomial.coe_zero, zero_mul]

/-- *Naturality of the completion in the coefficient ring.* If the chains $`g'(C)` over $`S[X]` are
obtained from the chains $`g(C)` by applying a ring homomorphism {lean}`f : R →+* S` to every
coefficient, then applying {lean}`f` to every coefficient of a completed chain intertwines the two
completed maps. -/
theorem completedLinearCombination_completedChainMap {S : Type*} [CommSemiring S] (f : R →+* S)
    {g' : σ → σ →₀ S[X]} (hg' : ∀ D, {C | g' C D ≠ 0}.Finite)
    (hgg' : ∀ C, (g C).mapRange (Polynomial.map f) (Polynomial.map_zero f) = g' C)
    (c : σ → PowerSeries R) :
    completedLinearCombination g' hg' (completedChainMap σ f c) =
      completedChainMap σ f (completedLinearCombination g hg c) := by
  funext D
  have hs : ∀ C, g' C D ≠ 0 → C ∈ (hg D).toFinset := fun C hC =>
    (hg D).mem_toFinset.mpr fun h0 => hC (by rw [← hgg', Finsupp.mapRange_apply, h0,
      Polynomial.map_zero])
  rw [completedLinearCombination_apply_eq_sum hg' _ D hs, completedChainMap_apply,
    completedLinearCombination_apply_eq_sum hg _ D fun _ hC => (hg D).mem_toFinset.mpr hC,
    map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [completedChainMap_apply, map_mul, ← Polynomial.polynomial_map_coe, ← hgg',
    Finsupp.mapRange_apply]

/-- Naturality of the completion in the coefficient ring, as an identity of semilinear maps. -/
theorem completedChainMap_comp_completedLinearCombination {S : Type*} [CommSemiring S]
    (f : R →+* S) {g' : σ → σ →₀ S[X]} (hg' : ∀ D, {C | g' C D ≠ 0}.Finite)
    (hgg' : ∀ C, (g C).mapRange (Polynomial.map f) (Polynomial.map_zero f) = g' C) :
    completedChainMap σ f ∘ₛₗ completedLinearCombination g hg =
      completedLinearCombination g' hg' ∘ₛₗ completedChainMap σ f :=
  LinearMap.ext fun c => (completedLinearCombination_completedChainMap hg f hg' hgg' c).symm

end CompletedLinearCombination

end TauCeti
