/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Face
public import TauCeti.Data.ENat.Map
public import TauCeti.NumberTheory.NewtonPolygon.Basic
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The μ- and λ-invariants as Newton polygon data

Let $`O` be a discrete valuation ring with normalised additive valuation
$`\operatorname{addVal}(O)`, and let $`f \in O[[X]]`. Its μ-invariant
{name}`PowerSeries.muInvariant` $`f` is the least valuation of a coefficient and its λ-invariant
{name}`PowerSeries.lambdaInvariant` $`f` is the first index attaining it. When $`O` is complete for
its maximal ideal and $`f \ne 0`, these are the invariants of the factorisation
$`f = \pi^{\mu}(f) \cdot u \cdot P` with $`P` distinguished of degree $`\lambda(f)`, by
{name}`PowerSeries.exists_pow_mul_distinguished_mul_unit`. The polygon results below need neither
hypothesis.

Embed the coefficients along a ring homomorphism $`\varphi` from $`O` to $`S`, for example into the
fraction field, and fix a real additive valuation $`v` on $`S` extending
$`\operatorname{addVal}(O)`, so that $`v(\varphi(x)) = \operatorname{addVal}(O, x)` for every
$`x : O`, reading {lean}`ℕ∞` in {lean}`WithTop ℝ` through
{lean}`(ENat.map Nat.cast : ℕ∞ → WithTop ℝ)`. Then the Newton polygon of
$`\operatorname{map}(\varphi)(f)` is read off from these invariants:

* $`\mu(f)` is the minimum height of the Newton polygon;
* $`\lambda(f)` is the first absolute index at which the Newton polygon attains that minimum.

So for $`f \ne 0` the horizontal supporting line at height $`\mu(f)` meets the polygon in a face
starting at $`\lambda(f)`. This face may be an infinite ray, as for $`\sum X^n`; its right endpoint
is not needed to recover $`\mu(f)` and $`\lambda(f)`, and is not used here. The left endpoint is
absolute: it includes any order of vanishing of $`f` at zero. The zero series has $`\mu = \top`,
$`\lambda = 0` and the all-infinite polygon; there is no finite supporting line, but the two
statements above hold for it as well.

## Main results

* {forward}`PowerSeries.muInvariant_le_newtonPolygon_map`: every Newton polygon height is at least
  $`\mu(f)`.
* {forward}`PowerSeries.newtonPolygon_map_lambdaInvariant`: the Newton polygon has height $`\mu(f)`
  at $`\lambda(f)`.
* {forward}`PowerSeries.isLeast_range_newtonPolygon_map`: $`\mu(f)` is the minimum Newton polygon
  height.
* {forward}`PowerSeries.isLeast_setOf_newtonPolygon_map_eq`: $`\lambda(f)` is the least index at
  which the Newton polygon has height $`\mu(f)`.

## References

* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, §7.1.
* M. Lazard, _Les zéros d'une fonction analytique d'une variable sur un corps valué complet_,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

open IsDiscreteValuationRing TauCeti

namespace PowerSeries

variable {O S : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Ring S]
  {φ : O →+* S} {v : AddValuation S (WithTop ℝ)}

variable (hv : ∀ x, v (φ x) = (addVal O x).map ((↑) : ℕ → ℝ))
include hv

/-- The coefficient heights of a series over a discrete valuation ring are nonnegative, hence
admissible. -/
private theorem isAdmissible_addValuation_coeff_map (f : O⟦X⟧) :
    IsAdmissible fun n => v (coeff n (f.map φ)) :=
  isAdmissible_iff.mpr ⟨0, 0, fun n => by
    rw [coeff_map, hv, zero_mul, add_zero, ← Nat.cast_zero, ENat.coe_le_map_iff Nat.strictMono_cast,
      Nat.cast_zero]
    exact zero_le⟩

/-- The horizontal line at a finite μ-invariant supports the coefficient heights. -/
private theorem isSupportingLine_addValuation_coeff_map {f : O⟦X⟧} {m : ℕ}
    (hμ : f.muInvariant = m) : IsSupportingLine (fun k => v (coeff k (f.map φ))) 0 m :=
  isSupportingLine_iff_forall.mpr fun k => by
    rw [coeff_map, hv, zero_mul, add_zero, ENat.coe_le_map_iff Nat.strictMono_cast, ← hμ]
    exact f.muInvariant_le_addVal_coeff k

/-- Every height of the Newton polygon of {lean}`f` is at least the μ-invariant of {lean}`f`. -/
theorem muInvariant_le_newtonPolygon_map (f : O⟦X⟧) (n : ℕ) :
    f.muInvariant.map ((↑) : ℕ → ℝ) ≤ (f.map φ).newtonPolygon v n := by
  induction hμ : f.muInvariant using ENat.recTopCoe with
  | top =>
    rw [muInvariant_eq_top_iff.mp hμ, map_zero, newtonPolygon_zero]
    exact le_rfl
  | coe m =>
    simpa using le_newtonPolygon (isConvexSeq_affine m 0)
      (isSupportingLine_iff_forall.mp (isSupportingLine_addValuation_coeff_map hv hμ)) n

/-- The Newton polygon of {lean}`f` has height $`\mu(f)` at the index $`\lambda(f)`. -/
theorem newtonPolygon_map_lambdaInvariant (f : O⟦X⟧) :
    (f.map φ).newtonPolygon v f.lambdaInvariant = f.muInvariant.map ((↑) : ℕ → ℝ) := by
  refine le_antisymm ?_ (muInvariant_le_newtonPolygon_map hv f _)
  refine (newtonPolygon_le (isAdmissible_addValuation_coeff_map hv f) _).trans_eq ?_
  rw [coeff_map, hv, addVal_coeff_lambdaInvariant]

/-- The μ-invariant of {lean}`f` is the minimum height of the Newton polygon of {lean}`f`. -/
theorem isLeast_range_newtonPolygon_map (f : O⟦X⟧) :
    IsLeast (Set.range ((f.map φ).newtonPolygon v)) (f.muInvariant.map ((↑) : ℕ → ℝ)) :=
  ⟨⟨_, newtonPolygon_map_lambdaInvariant hv f⟩,
    Set.forall_mem_range.mpr (muInvariant_le_newtonPolygon_map hv f)⟩

/-- The λ-invariant of {lean}`f` is the first absolute index at which the Newton polygon of
{lean}`f` attains its minimum height $`\mu(f)`. The set of such indices may be infinite. -/
theorem isLeast_setOf_newtonPolygon_map_eq (f : O⟦X⟧) :
    IsLeast {n | (f.map φ).newtonPolygon v n = f.muInvariant.map ((↑) : ℕ → ℝ)}
      f.lambdaInvariant := by
  refine ⟨newtonPolygon_map_lambdaInvariant hv f, fun n hn => ?_⟩
  induction hμ : f.muInvariant using ENat.recTopCoe with
  | top =>
    rw [muInvariant_eq_top_iff.mp hμ, lambdaInvariant_zero]
    exact Nat.zero_le n
  | coe m =>
    -- The horizontal line at height `μ(f)` supports the coefficient heights, and the polygon
    -- touches it no earlier than the coefficients do.
    have hface : n ∈ supportingFace ((f.map φ).newtonPolygon v) 0 m := by
      rw [mem_supportingFace, zero_mul, add_zero]
      simpa [hμ] using hn
    obtain ⟨k, hkn, hk⟩ := (isLowerConvexEnvelope_newtonPolygon
      (isAdmissible_addValuation_coeff_map hv f)).exists_le_mem_supportingFace
      (isSupportingLine_addValuation_coeff_map hv hμ) hface
    rw [mem_supportingFace, zero_mul, add_zero, coeff_map, hv, eq_comm,
      ENat.coe_eq_map_iff Nat.cast_injective, ← hμ, eq_comm] at hk
    exact (lambdaInvariant_le hk).trans hkn

end PowerSeries
