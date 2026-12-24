/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.FieldTheory.RatFunc.FixedField
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of rational functions under coefficient automorphisms

Let $`S` be a set of automorphisms of a field $`K`, and $`F \to K` a field extension whose image is
exactly the set of elements of $`K` fixed by every member of $`S`. Then a rational function in
$`K(X)` comes from $`F(X)` exactly when it is fixed by the coefficient map of every member of $`S`,
and likewise a polynomial with coefficients in $`K(X)` comes from one with coefficients in $`F(X)`
exactly when the coefficient maps fix it. No algebraicity of $`K / F` is assumed. This matters for
the automorphism groups of $`\mathbb{C}`: for a subgroup $`U` of $`\operatorname{Aut}(\mathbb{C})`
the extension $`\mathbb{C} / \mathbb{C}^U` is in general transcendental, as it is for every subgroup
of finite index. A minimal polynomial over $`\mathbb{C}(X)` fixed by such a $`U` thus descends to
$`\mathbb{C}^U (X)`, which is how a function field over $`\mathbb{C}(X)` is shown to be defined over
a smaller field of constants.

For a Galois extension $`K/F`, which may be infinite, $`S` can be taken to be all of
$`\operatorname{Gal}(K/F)`. In particular, the result applies to the separable closure of an
arbitrary field.

The normalized numerator and monic denominator turn descent of a rational function into descent
of their coefficients. This is the rational-function input to descent of functions on curves.

## Main results

* {forward}`TauCeti.RatFunc.mem_range_of_forall_mapRingEquiv_eq` and
  {forward}`TauCeti.RatFunc.forall_mapRingEquiv_eq_iff_mem_range`: a rational function is fixed by
  the coefficient maps of $`S` exactly when it comes from $`F(X)`.
* {forward}`TauCeti.RatFunc.mem_lifts_of_forall_map_mapRingEquiv_eq` and
  {forward}`TauCeti.RatFunc.forall_map_mapRingEquiv_eq_iff_mem_lifts`: the same for polynomials over
  $`K(X)`.
* {forward}`RatFunc.mem_range_mapRingHom_iff_fixed`: the case of a Galois extension $`K / F`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.
* B. Köck, _Belyi's theorem revisited_, Beiträge zur Algebra und Geometrie 45 (2004), 253–265, proof
  of (2.2) Theorem, for the descent of a minimal polynomial along a subgroup of
  $`\operatorname{Aut}(\mathbb{C})`.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

variable [Algebra (RatFunc F) (RatFunc K)] [IsScalarTower F (RatFunc F) (RatFunc K)]

/-- *Descent of a rational function along a set of automorphisms.* Let {lean}`S` be a set of
automorphisms of {lean}`K` whose common fixed points are the image of {lean}`F`. A rational function
over {lean}`K` fixed by the coefficient map of every $`\sigma \in S` comes from $`F(X)`, for any
{lean}`F`-algebra map $`F(X) \to K(X)` sending $`X` to $`X`. No algebraicity of $`K / F` is needed.
-/
theorem mem_range_of_forall_mapRingEquiv_eq
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    {z : RatFunc K} (hz : ∀ σ ∈ S, mapRingEquiv σ z = z) :
    z ∈ Set.range (algebraMap (RatFunc F) (RatFunc K)) := by
  apply mem_range_of_forall_mapRingHom_eq hX (S := RingEquiv.toRingHom '' S)
  · intro c hc
    exact hS c fun σ hσ ↦ hc _ ⟨σ, hσ, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact (congrFun (coe_mapRingEquiv σ) z).symm.trans (hz σ hσ)

/-- *Rational functions fixed by a set of automorphisms.* Let {lean}`S` be a set of automorphisms of
{lean}`K` whose common fixed points are exactly the image of {lean}`F`. A rational function over
{lean}`K` is fixed by the coefficient map of every $`\sigma \in S` exactly when it comes from
$`F(X)`, for any {lean}`F`-algebra map $`F(X) \to K(X)` sending $`X` to $`X`. -/
theorem forall_mapRingEquiv_eq_iff_mem_range
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) ↔ c ∈ Set.range (algebraMap F K))
    {z : RatFunc K} :
    (∀ σ ∈ S, mapRingEquiv σ z = z) ↔ z ∈ Set.range (algebraMap (RatFunc F) (RatFunc K)) := by
  refine ⟨mem_range_of_forall_mapRingEquiv_eq hX fun c ↦ (hS c).mp, ?_⟩
  rintro ⟨w, rfl⟩ σ hσ
  exact mapRingEquiv_algebraMap_ratFunc hX (fun c ↦ (hS _).mpr ⟨c, rfl⟩ σ hσ) w

/-- *Descent of a polynomial over $`K(X)` along a set of automorphisms.* Let {lean}`S` be a set of
automorphisms of {lean}`K` whose common fixed points are the image of {lean}`F`. A polynomial with
coefficients in $`K(X)` fixed by the coefficient map of every $`\sigma \in S` comes from a
polynomial with coefficients in $`F(X)`, for any {lean}`F`-algebra map $`F(X) \to K(X)` sending $`X`
to $`X`. -/
theorem mem_lifts_of_forall_map_mapRingEquiv_eq
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    {μ : (RatFunc K)[X]} (hμ : ∀ σ ∈ S, μ.map (mapRingEquiv σ : RatFunc K →+* RatFunc K) = μ) :
    μ ∈ Polynomial.lifts (algebraMap (RatFunc F) (RatFunc K)) :=
  (Polynomial.lifts_iff_coeff_lifts μ).mpr fun n ↦ mem_range_of_forall_mapRingEquiv_eq hX hS
    fun σ hσ ↦ by simpa using congr($(hμ σ hσ).coeff n)

/-- *Polynomials over $`K(X)` fixed by a set of automorphisms.* Let {lean}`S` be a set of
automorphisms of {lean}`K` whose common fixed points are exactly the image of {lean}`F`. A
polynomial with coefficients in $`K(X)` is fixed by the coefficient map of every $`\sigma \in S`
exactly when it comes from a polynomial with coefficients in $`F(X)`, for any {lean}`F`-algebra map
$`F(X) \to K(X)` sending $`X` to $`X`. -/
theorem forall_map_mapRingEquiv_eq_iff_mem_lifts
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K ≃+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) ↔ c ∈ Set.range (algebraMap F K))
    {μ : (RatFunc K)[X]} :
    (∀ σ ∈ S, μ.map (mapRingEquiv σ : RatFunc K →+* RatFunc K) = μ) ↔
      μ ∈ Polynomial.lifts (algebraMap (RatFunc F) (RatFunc K)) := by
  refine ⟨mem_lifts_of_forall_map_mapRingEquiv_eq hX fun c ↦ (hS c).mp, ?_⟩
  rintro ⟨ν, rfl⟩ σ hσ
  rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
  congr 1
  exact RingHom.ext <| mapRingEquiv_algebraMap_ratFunc hX fun c ↦ (hS _).mpr ⟨c, rfl⟩ σ hσ

end TauCeti.RatFunc

namespace RatFunc

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

variable [IsGalois F K]

/-- A rational function over a Galois extension comes from the ground field exactly when all
coefficient automorphisms fix it. No finite-dimensionality assumption is needed. -/
theorem mem_range_mapRingHom_iff_fixed (z : RatFunc K) :
    z ∈ Set.range (TauCeti.ratFuncMapRingHom F K) ↔
      ∀ σ : K ≃ₐ[F] K,
        mapRingHom (Polynomial.mapRingHom σ.toRingHom)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ σ.injective)) z = z := by
  let _ := TauCeti.ratFuncMapAlgebra F K
  have := TauCeti.isScalarTower_ratFuncMapAlgebra F K
  let S := Set.range (fun σ : K ≃ₐ[F] K ↦ σ.toRingEquiv)
  have hS (c : K) : (∀ σ ∈ S, σ c = c) ↔ c ∈ Set.range (algebraMap F K) := by
    simpa only [S, Set.forall_mem_range, AlgEquiv.coe_toRingEquiv] using
      (InfiniteGalois.mem_range_algebraMap_iff_fixed c).symm
  simpa only [S, Set.forall_mem_range, TauCeti.RatFunc.coe_mapRingEquiv,
    TauCeti.algebraMap_ratFuncMapAlgebra, RingEquiv.toRingHom_eq_coe] using
    (TauCeti.RatFunc.forall_mapRingEquiv_eq_iff_mem_range
      (TauCeti.ratFuncMapRingHom_X F K) hS (z := z)).symm

end RatFunc

end
