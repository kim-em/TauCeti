/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis
public import TauCeti.RingTheory.Perfectoid.Chart.Local

import Mathlib.RingTheory.WittVector.Domain
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.WittVector.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological bases and coordinates of $`A_{\inf}` over the ring of a chart

For a chart $`c`, a {name}`TauCeti.Perfectoid.Chart` for $`p`, $`A` and $`f`, in
$`A_{\inf} = W(A^\flat)` with $`A^\flat = \operatorname{PreTilt}(A, p)` a domain,
{name}`TauCeti.Perfectoid.Chart.S` of $`c` is complete local with maximal ideal
$`\mathfrak{m} = (p, z)` ({module}`TauCeti.RingTheory.Perfectoid.Chart.Local`). This file proves
$`A_{\inf}` is $`\mathfrak{m}`-adically separated
({forward (full := TauCeti.Perfectoid.Chart.isHausdorff_maximalIdeal_S)}`isHausdorff_maximalIdeal_S`),
constructs an $`\mathfrak{m}`-adic topological basis
{forward}`TauCeti.Perfectoid.Chart.adicBasis` of $`c` of $`A_{\inf}` over
{name}`TauCeti.Perfectoid.Chart.S` of $`c` containing $`1` together with its coordinate retraction
{forward}`TauCeti.Perfectoid.Chart.coord₀` of $`c` whenever
{name}`TauCeti.Perfectoid.Chart.uniformizer` of $`c` is nonzero, deduces
{forward (full := TauCeti.Perfectoid.Chart.dvd_iff_coe_dvd)}`dvd_iff_coe_dvd`, and proves
{forward (full := TauCeti.Perfectoid.Chart.p_dvd_of_forall_constantCoeff_coord_eq_zero)}`p_dvd_of_forall_constantCoeff_coord_eq_zero`.

Mathematically, {forward}`TauCeti.Perfectoid.Chart.coord₀` of $`c` exhibits
{name}`TauCeti.Perfectoid.Chart.S` of $`c` as a {name}`TauCeti.Perfectoid.Chart.S` of $`c`-direct
summand of $`A_{\inf}`, allowing {name}`TauCeti.Perfectoid.Chart.S` of $`c`-linear maps to be
extended to $`A_{\inf}` and enabling $`p`-divisibility in $`A_{\inf}` to be detected through basis
coordinates.

## Provenance

Adapted from the source's analogue of
{forward}`TauCeti.Perfectoid.Chart.exists_adicBasis_coord_eq_self`,
{forward (full := TauCeti.Perfectoid.Chart.adicBasis)}`adicBasis`,
{forward (full := TauCeti.Perfectoid.Chart.oneIndex)}`oneIndex`,
{forward (full := TauCeti.Perfectoid.Chart.coord₀)}`coord₀`,
{forward (full := TauCeti.Perfectoid.Chart.coord₀_coe)}`coord₀_coe`, and
{forward (full := TauCeti.Perfectoid.Chart.dvd_iff_coe_dvd)}`dvd_iff_coe_dvd`
([src/Lib/PadicHodge/Kisin/Charts.lean][Charts]) and the source's analogue of
{forward}`TauCeti.Perfectoid.Chart.p_dvd_of_forall_constantCoeff_coord_eq_zero`
([src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean][PeriodMatrixFrame]) of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`O_C` to a $`p`-adically complete ring $`A` with $`p` not a unit in $`A` and
$`\operatorname{PreTilt}(A, p)` a domain.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006).

[Charts]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Charts.lean
[PeriodMatrixFrame]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Ideal IsLocalRing _root_.WittVector

namespace TauCeti.Perfectoid.Chart

universe u

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f) [IsDomain (PreTilt A p)]

/-- $`A_{\inf} = W(A^\flat)` is separated for the maximal ideal $`(p, z)` of the chart ring
{lean}`c.S`. -/
instance isHausdorff_maximalIdeal_S :
    IsHausdorff (maximalIdeal c.S) (WittVector p (PreTilt A p)) := by
  refine (IsHausdorff.map_algebraMap_iff (S := WittVector p (PreTilt A p))).mp ?_
  rw [c.map_maximalIdeal_S]
  exact WittVector.isHausdorff_span_p_teichmuller (p := p) c.uniformizer

/-- When {lean}`c.uniformizer ≠ 0`, {name}`z` is regular on $`A_{\inf} / p A_{\inf}`. -/
theorem isSMulRegular_quotSMulTop_z (hϖ : c.uniformizer ≠ 0) :
    IsSMulRegular (QuotSMulTop (p : c.S) (WittVector p (PreTilt A p)))
      (⟨c.z, c.z_mem_S⟩ : c.S) := by
  refine TauCeti.isSMulRegular_quotSMulTop_iff.2 fun m w hw ↦ ?_
  have hcoeff : c.uniformizer * m.coeff 0 = 0 := by
    simpa [c.z_def, Subring.smul_def, map_mul, map_natCast, CharP.cast_eq_zero] using
      congrArg (WittVector.constantCoeff (p := p)) hw.symm
  have hm0 : m.coeff 0 = 0 := (mul_eq_zero.mp hcoeff).resolve_left hϖ
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (by rwa [← WittVector.ker_constantCoeff, RingHom.mem_ker] :
      m ∈ Ideal.span {(p : WittVector p (PreTilt A p))})
  exact ⟨q, Submodule.mem_top, by simpa [Subring.smul_def] using hq.symm⟩

/-- *Existence of a $`(p, z)`-adic topological basis of $`A_{\inf}` over {lean}`c.S` containing
$`1`.* When {lean}`c.uniformizer ≠ 0` (in particular whenever $`(p : A) \ne 0`), $`A_{\inf}` admits
a $`(p, z)`-adic topological basis $`d` over {lean}`c.S` with a distinguished index $`i` such that
{name}`AdicBasis.b` of $`d` at $`i` equals $`1` and {name}`AdicBasis.coord` of $`d` at $`i`
restricts to the identity on {lean}`c.S`. -/
theorem exists_adicBasis_coord_eq_self (hϖ : c.uniformizer ≠ 0) :
    ∃ (ι : Type u) (d : AdicBasis ι (maximalIdeal c.S) (WittVector p (PreTilt A p))) (i : ι),
      d.b i = 1 ∧ ∀ s : c.S, d.coord i s = s := by
  have : IsAdicComplete (maximalIdeal c.S) c.S := c.maximalIdeal_S ▸ c.isAdicComplete_S
  have hp_ne := WittVector.p_ne_zero p (PreTilt A p)
  have hp_reg : IsSMulRegular (WittVector p (PreTilt A p)) (p : c.S) := fun a b hab ↦
    mul_left_cancel₀ hp_ne (by simpa [Subring.smul_def] using hab)
  have hindep : LinearIndepOn (c.S ⧸ maximalIdeal c.S)
      (maximalIdeal c.S • ⊤ : Submodule c.S (WittVector p (PreTilt A p))).mkQ {1} := by
    let : Field (c.S ⧸ maximalIdeal c.S) := Ideal.Quotient.field (maximalIdeal c.S)
    have hone : (1 : WittVector p (PreTilt A p)) ∉
        (maximalIdeal c.S • ⊤ : Submodule c.S (WittVector p (PreTilt A p))) := fun hmem ↦ by
      have h1 : (1 : WittVector p (PreTilt A p)) ∈
          Ideal.span {(p : WittVector p (PreTilt A p)), teichmuller p c.uniformizer} := by
        simpa [Ideal.smul_top_eq_map, c.map_maximalIdeal_S] using hmem
      exact c.not_isUnit_uniformizer
        (WittVector.span_p_teichmuller_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr h1))
    rw [linearIndepOn_iff_notMem_span]
    exact fun x hx ↦ by
      simpa [Set.mem_singleton_iff.mp hx, Submodule.Quotient.mk_eq_zero] using hone
  obtain ⟨ι, d, h1⟩ := TauCeti.exists_adicBasis c.maximalIdeal_S (.inr hp_reg)
    (c.isSMulRegular_quotSMulTop_z hϖ) {1} hindep
  obtain ⟨i, hi⟩ := h1 (Set.mem_singleton 1)
  refine ⟨ι, d, i, hi, fun s ↦ ?_⟩
  have hcomb : Finsupp.linearCombination c.S d.b (Finsupp.single i s) =
      (s : WittVector p (PreTilt A p)) := by simp [hi, Subring.smul_def]
  rw [← hcomb, d.dual i (Finsupp.single i s), Finsupp.single_eq_same]

/-- The index type of {lean}`c.adicBasis`. -/
def adicBasisIndex (hϖ : c.uniformizer ≠ 0) : Type u :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose

/-- A chosen $`(p, z)`-adic topological basis of $`A_{\inf}` over {lean}`c.S` containing $`1`. -/
def adicBasis (hϖ : c.uniformizer ≠ 0) :
    AdicBasis (c.adicBasisIndex hϖ) (maximalIdeal c.S) (WittVector p (PreTilt A p)) :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose

/-- The distinguished index of $`1` in {lean}`c.adicBasis`. -/
def oneIndex (hϖ : c.uniformizer ≠ 0) : c.adicBasisIndex hϖ :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose_spec.choose

/-- The basis element of {lean}`c.adicBasis` at {lean}`c.oneIndex` is $`1`. -/
@[simp]
theorem adicBasis_b_oneIndex (hϖ : c.uniformizer ≠ 0) :
    (c.adicBasis hϖ).b (c.oneIndex hϖ) = 1 :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose_spec.choose_spec.1

/-- The {lean}`c.S`-linear coordinate retraction from $`A_{\inf}` to {lean}`c.S` of
{lean}`c.adicBasis` at {lean}`c.oneIndex`. -/
def coord₀ (hϖ : c.uniformizer ≠ 0) : WittVector p (PreTilt A p) →ₗ[c.S] c.S :=
  (c.adicBasis hϖ).coord (c.oneIndex hϖ)

/-- Unfolding lemma identifying {lean}`c.coord₀` with the {lean}`c.oneIndex`-coordinate of
{lean}`c.adicBasis`. -/
theorem coord₀_def (hϖ : c.uniformizer ≠ 0) :
    c.coord₀ hϖ = (c.adicBasis hϖ).coord (c.oneIndex hϖ) := by
  rfl

/-- The coordinate retraction {lean}`c.coord₀` is the identity on {lean}`c.S`. -/
@[simp]
theorem coord₀_coe (hϖ : c.uniformizer ≠ 0) (s : c.S) : c.coord₀ hϖ s = s :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose_spec.choose_spec.2 s

/-- *Divisibility in {lean}`c.S` is detected in $`A_{\inf}`.* Since {lean}`c.S` is a direct summand
of $`A_{\inf}` via {lean}`c.coord₀`, $`a \mid b` in {lean}`c.S` iff $`a \mid b` in $`A_{\inf}`. -/
theorem dvd_iff_coe_dvd (hϖ : c.uniformizer ≠ 0) {a b : c.S} :
    a ∣ b ↔ (a : WittVector p (PreTilt A p)) ∣ (b : WittVector p (PreTilt A p)) := by
  refine ⟨map_dvd c.S.subtype, fun ⟨x, hx⟩ ↦ ⟨c.coord₀ hϖ x, ?_⟩⟩
  rw [← c.coord₀_coe hϖ b, hx]
  simpa [Subring.smul_def, smul_eq_mul] using map_smul (c.coord₀ hϖ) a x

/-- If every coordinate of $`a \in A_{\inf}` with respect to a $`(p, z)`-adic topological basis over
{lean}`c.S` has zero constant Witt coefficient (i.e. vanishes modulo {lean}`p`), then $`p \mid a` in
$`A_{\inf}`. -/
theorem p_dvd_of_forall_constantCoeff_coord_eq_zero {ι : Type*}
    (d : AdicBasis ι (maximalIdeal c.S) (WittVector p (PreTilt A p)))
    {a : WittVector p (PreTilt A p)}
    (ha : ∀ i : ι, WittVector.constantCoeff (d.coord i a : WittVector p (PreTilt A p)) = 0) :
    (p : WittVector p (PreTilt A p)) ∣ a := by
  rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
  refine c.isAdicComplete_span_uniformizer.toIsHausdorff.haus' _ fun n ↦ SModEq.zero.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let K : Submodule c.S (WittVector p (PreTilt A p)) :=
    ((Ideal.span {c.uniformizer} ^ n : Ideal (PreTilt A p)).comap
      (WittVector.constantCoeff (p := p))).restrictScalars c.S
  have hle : maximalIdeal c.S ^ n • (⊤ : Submodule c.S (WittVector p (PreTilt A p))) ≤ K := by
    intro x hx
    have hmap : ((maximalIdeal c.S ^ n).map (algebraMap c.S (WittVector p (PreTilt A p)))).map
        (WittVector.constantCoeff (p := p)) ≤ Ideal.span {c.uniformizer} ^ n := by
      rw [Ideal.map_pow, Ideal.map_pow, c.map_maximalIdeal_S, Ideal.map_span, Set.image_pair,
        map_natCast]
      simp [CharP.cast_eq_zero]
    exact hmap (Ideal.mem_map_of_mem _ (by simpa [Ideal.smul_top_eq_map] using hx))
  exact d.mem_of_coord hle fun i ↦ by
    simp only [K, Submodule.restrictScalars_mem, Ideal.mem_comap, Subring.smul_def, smul_eq_mul,
      map_mul, ha i, zero_mul, zero_mem]

end TauCeti.Perfectoid.Chart

end
