/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
public import TauCeti.RepresentationTheory.Smooth.Averaging

import TauCeti.RepresentationTheory.Iwahori.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwahori–Hecke quadratic relation at pro-$`p` Iwahori level

Let $`K` be a valued field with valuation subring $`\mathcal{O}` and finite residue field $`k` of
cardinality $`q`, and let $`I_1 \subseteq \operatorname{GL}_m(K)` be the image of the pro-$`p`
Iwahori subgroup {name}`TauCeti.iwahoriOne`. For an adjacent pair $`a \lessdot b` in a finite linear
order $`m`, let $`s` be the corresponding simple reflection, {name}`TauCeti.permutationGL` of
{name}`Equiv.swap` $`a\ b`.

The rank-two factorization in $`\operatorname{GL}_2(K)` (embedded in $`\operatorname{GL}_m(K)` at
indices $`a, b`),
$`s \cdot x_{ab}(u) = x_{ab}(u^{-1}) \cdot \operatorname{diag}(-u^{-1}, u) \cdot x_{ba}(u^{-1})`
($`u \in K^x`), separates the $`q` residue classes of $`\mathcal{O}` into the single class of $`0`
(which conjugates across $`s` into $`I_1`) and the $`q - 1` unit classes (which factor into $`I_1`,
a unit diagonal matrix, and a lower transvection). Over any commutative ring $`R`, when $`I_1` is
compact and has invertible pro-order over $`R` ({name}`TauCeti.HasUnitProOrder`), averaging over
$`I_1` yields the pro-$`p` Iwahori quadratic relation for any smooth $`R`-linear representation
$`\rho` of $`\operatorname{GL}_m(K)` and any $`I_1`-invariant $`R`-linear map $`\varphi : V \to W`
into an arbitrary $`R`-module $`W`:
$`q \cdot \varphi(\rho(s, \operatorname{smoothAverage}_{I_1}(x))) = \varphi(\rho(s, x)) + \sum_{r \in k^\times} c(r)`,
whenever $`x` is fixed by the lower transvections $`x_{ba}(r)` ($`r \in \mathcal{O}`) and
$`\varphi(\rho(d, x)) = c(r)` on the unit diagonal matrices $`d = \operatorname{diag}(-u^{-1}, u)`
with $`\operatorname{residue}(u) = r`.

Specialising to constant $`c` recovers the $`(q - 1) \cdot c` form, while specialising to
$`\varphi = e_{I_1}` and $`x = \rho s v` ($`v \in V^{I_1}`) gives the quadratic relation on
$`V^{I_1}`:
$`q \cdot T_s(T_s(v)) = v + \sum_{r \in k^\times} \rho(\operatorname{diag}(-\operatorname{uLift}(r)^{-1}, \operatorname{uLift}(r)), T_s(v))`.

## Main results

* {forward}`Representation.card_residueField_nsmul_apply_permutationGL_swap_smoothAverage_sum`: the
  general residue-indexed quadratic relation
  $`q \cdot \varphi(\rho(s, \operatorname{smoothAverage}_{I_1}(x))) = \varphi(\rho(s, x)) + \sum_{r \in k^\times} c(r)`.
* {forward}`Representation.card_residueField_nsmul_apply_permutationGL_swap_smoothAverage`: the
  constant-$`c` quadratic relation
  $`q \cdot \varphi(\rho(s, \operatorname{smoothAverage}_{I_1}(x))) = \varphi(\rho(s, x)) + (q - 1) \cdot c`.
* {forward}`Representation.card_residueField_nsmul_smoothAverage_permutationGL_swap_sq`: the
  quadratic relation
  $`q \cdot T_s(T_s(v)) = v + \sum_{r \in k^\times} \rho(\operatorname{diag}(-\operatorname{uLift}(r)^{-1}, \operatorname{uLift}(r)), T_s(v))`
  on $`V^{I_1}`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of $`p`-adic Chevalley groups*, Publ. Math. IHÉS *25* (1965), 5–48.
* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from
  [src/Lib/LocalGL/Iwahori/QuadraticRelation.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean)
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the
  source's lemma conjugating across the swap into the pro-Iwahori subgroup, the source's quadratic
  relation theorem.
-/

public section

open Matrix

namespace Representation

variable {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [LinearOrder m]

private theorem apply_permutationGL_swap_mul_transvectionUnit {R V W : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [DecidableEq (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    (ρ : Representation R (GL m K) V) {a b : m} (hab : a < b) (φ : V →ₗ[R] W) {x : V}
    (c : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ → W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ z : V, φ (ρ g z) = φ z)
    (hx : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) x = x)
    (hc : ∀ (u : Kˣ) (hu : Valued.v (u : K) = 1)
        (r : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ),
      IsLocalRing.residue (Valued.v (R := K)).valuationSubring
        ⟨u, (Valuation.mem_valuationSubring_iff _ _).mpr hu.le⟩ = (r : _) →
      φ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c r)
    {w : (Valued.v (R := K)).valuationSubring} :
    φ (ρ (TauCeti.permutationGL (Equiv.swap a b) * TauCeti.transvectionUnit hab.ne (w : K)) x) =
      if h0 : IsLocalRing.residue (Valued.v (R := K)).valuationSubring w = 0 then
        φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) x)
      else c (Units.mk0 (IsLocalRing.residue (Valued.v (R := K)).valuationSubring w) h0) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hiff : IsLocalRing.residue 𝒪 w = 0 ↔ Valued.v (w : K) < 1 := by
    simpa [sub_zero] using
      Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K)) (x := w) (y := 0)
  by_cases h0 : IsLocalRing.residue 𝒪 w = 0
  · rw [dite_eq_left h0,
      TauCeti.permutationGL_swap_mul_transvectionUnit_eq_transvectionUnit_mul_permutationGL_swap
        hab.ne (w : K), map_mul, mul_apply_eq_comp]
    exact hφ _ (TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab.ne'
      (.inl (heq.lt_one_iff_lt_one.mp (hiff.mp h0)))) _
  · rw [dite_eq_right h0]
    have hw_eq : Valued.v (w : K) = 1 :=
      le_antisymm ((Valuation.mem_valuationSubring_iff _ _).mp w.prop) (not_lt.mp (mt hiff.mpr h0))
    let u : Kˣ := Units.mk0 (w : K) (fun h ↦ by simp [h] at hw_eq)
    have hu_val : (u : K) = w := Units.val_mk0 _
    have hu_inv : Valued.v ((u⁻¹ : Kˣ) : K) ≤ 1 := by simp [u, hw_eq]
    have hfac : TauCeti.permutationGL (Equiv.swap a b) * TauCeti.transvectionUnit hab.ne (w : K) =
        TauCeti.transvectionUnit hab.ne ((u⁻¹ : Kˣ) : K) *
          GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) *
          TauCeti.transvectionUnit hab.ne.symm ((u⁻¹ : Kˣ) : K) := by
      simpa only [hu_val] using TauCeti.permutationGL_swap_mul_transvectionUnit hab.ne u
    rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    rw [hx ⟨((u⁻¹ : Kˣ) : K), (Valuation.mem_valuationSubring_iff _ _).mpr hu_inv⟩,
      hφ _ (TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab.ne
        (.inr ⟨heq.le_one_iff_le_one.mp hu_inv, hab⟩))]
    exact hc u (hu_val.symm ▸ hw_eq) (Units.mk0 (IsLocalRing.residue 𝒪 w) h0)
      (by simp [u, 𝒪])

/-- The general residue-indexed Iwahori–Hecke quadratic relation at pro-$`p` Iwahori level:
$`q \cdot \varphi(\rho(s, \operatorname{smoothAverage}_{I_1}(x))) = \varphi(\rho(s, x)) + \sum_{r \in k^\times} c(r)`,
whenever {lean}`x` is fixed by all integral lower transvections $`x_{ba}(r)` ($`r \in \mathcal{O}`)
and $`\varphi(\rho(\operatorname{diag}(-u^{-1}, u), x)) = c(r)` for every unit $`u \in K^x` of
valuation $`1` lifting $`r \in k^x`. -/
theorem card_residueField_nsmul_apply_permutationGL_swap_smoothAverage_sum {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommMonoid W] [Module R W]
    [Fintype (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    [DecidableEq (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) (φ : V →ₗ[R] W) {x : V}
    (c : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ → W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ z : V, φ (ρ g z) = φ z)
    (hx : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) x = x)
    (hc : ∀ (u : Kˣ) (hu : Valued.v (u : K) = 1)
        (r : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ),
      IsLocalRing.residue (Valued.v (R := K)).valuationSubring
        ⟨u, (Valuation.mem_valuationSubring_iff _ _).mpr hu.le⟩ = (r : _) →
      φ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c r) :
    Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) •
        φ (ρ (TauCeti.permutationGL (Equiv.swap a b))
          (Representation.smoothAverage (σ := ρ.comp
            ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
              (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI x)) =
      φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) x) +
        ∑ r : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ, c r := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let k := IsLocalRing.ResidueField 𝒪
  let I₁ : Subgroup (GL m K) :=
    (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  choose f hf using (IsLocalRing.residue_surjective (R := 𝒪))
  let y : V := ∑ r : k, ρ (TauCeti.transvectionUnit hab.ne (f r : K)) x
  have h_mean : σ.smoothAverage hI y = Nat.card k • σ.smoothAverage hI x := by
    rw [map_sum, Finset.sum_congr rfl fun r _ ↦ ?_, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
    exact σ.smoothAverage_apply_apply hI ⟨_, TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪)
      hab.ne (.inr ⟨𝒪.valuation_le_one (f r), hab.lt⟩)⟩ x
  have h_const (g : I₁) : (φ ∘ₗ ρ τ) (σ g y) = φ (ρ τ x) + ∑ r : kˣ, c r := by
    obtain ⟨z, hz⟩ :=
      TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab g.prop
    have h_term (r : k) : φ (ρ (τ * g.val * TauCeti.transvectionUnit hab.ne (f r : K)) x) =
        if h0 : r = IsLocalRing.residue 𝒪 z then φ (ρ τ x)
        else c (Units.mk0 (r - IsLocalRing.residue 𝒪 z) (sub_ne_zero.mpr h0)) := by
      have h_prod : τ * g.val * TauCeti.transvectionUnit hab.ne (f r : K) =
          MulAut.conj τ (g.val * TauCeti.transvectionUnit hab.ne (z : K)) *
            (τ * TauCeti.transvectionUnit hab.ne ((f r - z : 𝒪) : K)) := by
        simp only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left]
        rw [← TauCeti.transvectionUnit_add, AddSubgroupClass.coe_sub, add_sub_cancel]
      rw [h_prod, map_mul, mul_apply_eq_comp, hφ _ hz,
        apply_permutationGL_swap_mul_transvectionUnit ρ hab.lt φ c hφ hx hc]
      have hres := (map_sub (IsLocalRing.residue 𝒪) (f r) z).trans (by rw [hf])
      by_cases h0 : r = IsLocalRing.residue 𝒪 z
      · rw [dite_eq_left (by rw [hres, h0, sub_self]), dite_eq_left h0]
      · rw [dite_eq_right (by rw [hres]; exact sub_ne_zero.mpr h0), dite_eq_right h0]
        exact congrArg c (Units.ext hres)
    simp only [y, σ, LinearMap.comp_apply, map_sum, MonoidHom.comp_apply,
      Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, h_term]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (IsLocalRing.residue 𝒪 z)), dite_eq_left rfl]
    refine congrArg (φ (ρ τ x) + ·) (Finset.sum_bij (fun r hr ↦ Units.mk0
      (r - IsLocalRing.residue 𝒪 z) (sub_ne_zero.mpr (Finset.mem_erase.mp hr).left))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg Units.val h))
      (fun u _ ↦ ⟨(u : k) + IsLocalRing.residue 𝒪 z, Finset.mem_erase.mpr
        ⟨fun h ↦ u.ne_zero (by simpa using congrArg (· - IsLocalRing.residue 𝒪 z) h),
          Finset.mem_univ _⟩, Units.ext (by simp)⟩)
      (fun r hr ↦ by rw [dite_eq_right (Finset.mem_erase.mp hr).left]))
  have havg := σ.map_smoothAverage_of_forall_apply_eq hI (φ ∘ₗ ρ τ) fun g ↦ by
    rw [h_const g, ← h_const 1]; simp
  have h1 := h_const 1
  simp only [map_one, one_apply_eq_self] at h1
  simpa only [h_mean, h1, LinearMap.comp_apply, map_nsmul] using havg

/-- The Iwahori–Hecke quadratic relation at pro-$`p` Iwahori level: let {lean}`ρ` be a smooth
{lean}`R`-linear representation of $`\operatorname{GL}_m(K)` ({lean}`IsSmooth ρ`), let
$`I_1 \subseteq \operatorname{GL}_m(K)` be the pro-$`p` Iwahori subgroup assumed compact with
invertible pro-order over {lean}`R` ({name}`TauCeti.HasUnitProOrder`), and let $`k` be the residue
field of $`\mathcal{O}` of cardinality $`q` (finite by compactness of $`I_1`). For adjacent indices
{lean}`a ⋖ b`, the simple reflection
$`s` = {lean}`TauCeti.permutationGL (k := K) (Equiv.swap a b)`, an $`I_1`-invariant {lean}`R`-linear
map {lean}`φ : V →ₗ[R] W`, and a vector $`x : V` fixed by all integral lower
transvections $`x_{ba}(r)` ($`r \in \mathcal{O}`) with $`\varphi(\rho(d, x)) = c` for every unit
diagonal matrix $`d = \operatorname{diag}(-u^{-1}, u)` ($`v(u) = 1`),
$`q \cdot \varphi(\rho(s, \operatorname{smoothAverage}_{I_1}(x))) = \varphi(\rho(s, x)) + (q - 1) \cdot c`.
-/
theorem card_residueField_nsmul_apply_permutationGL_swap_smoothAverage {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) (φ : V →ₗ[R] W) {x : V} (c : W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ z : V, φ (ρ g z) = φ z)
    (hx : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) x = x)
    (hc : ∀ u : Kˣ, Valued.v (u : K) = 1 →
      φ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c) :
    Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) •
        φ (ρ (TauCeti.permutationGL (Equiv.swap a b))
          (Representation.smoothAverage (σ := ρ.comp
            ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
              (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI x)) =
      φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) x) +
        (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1) • c := by
  classical
  let : Fintype (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) :=
    @Fintype.ofFinite _ (TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne hab.lt)
  have h := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage_sum ρ hI hab φ
    (fun _ ↦ c) hφ hx (fun u hu _ _ ↦ hc u hu)
  simpa [Finset.sum_const, Fintype.card_units, Nat.card_eq_fintype_card] using h

/-- *Pro-$`p` Iwahori quadratic relation on $`V^{I_1}`.* For adjacent {lean}`a ⋖ b`, simple
reflection $`s` = {lean}`TauCeti.permutationGL (k := K) (Equiv.swap a b)`, and any residue-class
lift $`\operatorname{uLift} : k^\times \to K^\times` with $`v(\operatorname{uLift}(r)) = 1` and
$`\operatorname{residue}(\operatorname{uLift}(r)) = r`, the operator $`T_s v = e_{I_1} (\rho s v)`
on $`V^{I_1}` satisfies
$`q \cdot T_s(T_s(v)) = v + \sum_{r \in k^\times} \rho(\operatorname{diag}(-\operatorname{uLift}(r)^{-1}, \operatorname{uLift}(r)), T_s(v))`.
-/
theorem card_residueField_nsmul_smoothAverage_permutationGL_swap_sq {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    [DecidableEq (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b)
    (uLift : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ → Kˣ)
    (huLift_val : ∀ r, Valued.v (uLift r : K) = 1)
    (huLift_res : ∀ r, IsLocalRing.residue (Valued.v (R := K)).valuationSubring
      ⟨uLift r, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val r).le⟩ = (r : _))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) •
        Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
          (ρ (TauCeti.permutationGL (Equiv.swap a b))
            (Representation.smoothAverage (σ := ρ.comp
              ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
                (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
              (ρ (TauCeti.permutationGL (Equiv.swap a b)) v))) =
      v + ∑ r : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ,
        ρ (GeneralLinearGroup.diagonal (Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-(uLift r)⁻¹) *
            Pi.mulSingle (M := fun _ : m ↦ Kˣ) b (uLift r)))
          (Representation.smoothAverage (σ := ρ.comp
            ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
              (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
            (ρ (TauCeti.permutationGL (Equiv.swap a b)) v)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  have hφ : ∀ g ∈ I₁, ∀ z : V, σ.smoothAverage hI (ρ g z) = σ.smoothAverage hI z :=
    fun g hg z ↦ σ.smoothAverage_apply_apply hI ⟨g, hg⟩ z
  have hx (r : 𝒪) : ρ (TauCeti.transvectionUnit hab.ne' (r : K)) (ρ τ v) = ρ τ v := by
    have hswap : Equiv.swap a b b < Equiv.swap a b a := by simp [hab.lt]
    simpa [τ, Equiv.swap_inv] using
      transvectionUnit_apply_permutationGL_inv_eq ρ hv hab.ne' (.inr ⟨𝒪.valuation_le_one r, hswap⟩)
  have hc (u : Kˣ) (hu : Valued.v (u : K) = 1) (r : (IsLocalRing.ResidueField 𝒪)ˣ)
      (hr : IsLocalRing.residue 𝒪 ⟨u, (Valuation.mem_valuationSubring_iff _ _).mpr hu.le⟩ =
        (r : _)) :
      σ.smoothAverage hI (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) *
          Pi.mulSingle b u)) (ρ τ v)) =
        ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-(uLift r)⁻¹) * Pi.mulSingle b (uLift r)))
          (σ.smoothAverage hI (ρ τ v)) := by
    have hu' : 𝒪.valuation (u : K) = 1 :=
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).eq_one_iff_eq_one.mp hu
    rw [smoothAverage_apply_comm_of_mem_normalizer ρ I₁ hI
      (TauCeti.diagGL_mulSingle_neg_inv_mul_mulSingle_mem_normalizer_map_iwahoriOne hu')]
    have hsub : 𝒪.valuation ((u : K) - (uLift r : K)) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_one_iff_lt_one.mp <|
        (Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mp
          (hr.trans (huLift_res r).symm)
    exact apply_diagGL_mulSingle_neg_inv_mul_mulSingle_eq_of_sub_lt_one ρ
      (σ.smoothAverage_apply_mem_invariants hI _) hu' hsub
  have h := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage_sum ρ hI hab
    (σ.smoothAverage hI)
    (fun r ↦ ρ (GeneralLinearGroup.diagonal (Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-(uLift r)⁻¹) *
        Pi.mulSingle (M := fun _ : m ↦ Kˣ) b (uLift r)))
      (σ.smoothAverage hI (ρ τ v))) hφ hx hc
  have hτ2 : ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ τ v) = v := by
    have h1 : TauCeti.permutationGL (Equiv.swap a b) * τ = (1 : GL m K) := by
      simp [τ, ← map_mul]
    rw [← mul_apply_eq_comp, ← map_mul, h1, map_one, one_apply_eq_self]
  rw [hτ2, σ.smoothAverage_apply_of_mem_invariants hI hv] at h
  exact h

end Representation
