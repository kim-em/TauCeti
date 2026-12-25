/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Monomial
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Frame
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of the coordinate frame of the Leech lattice

The forty-eight vectors $`\pm4 e_i` of the Leech lattice
$`\Lambda \subseteq \mathbb{Q}^{\operatorname{Fin}(24)}` are the vectors of norm $`8` in one class
of $`\Lambda / 2\Lambda`, the _frame class_ {name}`TauCeti.leechFrameClass`
({name}`TauCeti.mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff`).

An isometry of $`\Lambda` fixing the frame class permutes the coordinate frame, so it is a signed
coordinate change, and by {name}`TauCeti.Sporadic.Co0.mem_monomialSubgroup_iff` it lies in the
monomial subgroup $`2^{12} : M_{24}`. Hence the monomial subgroup is the full stabilizer of the
frame class in $`\mathrm{Co}_0 = \operatorname{Aut}(\Lambda)`, and its image is the stabilizer in
$`\mathrm{Co}_1`. Two consequences reduce the structure of $`\mathrm{Co}_0` to the orbit of the
frame class, which consists of classes represented by vectors of norm $`8`:

* the order of $`\mathrm{Co}_0` is $`1002795171840 = 2^{12} \cdot |M_{24}|` times the length of that
  orbit;
* a subgroup of $`\mathrm{Co}_0` that contains the monomial subgroup and moves the frame class to
  each class of that orbit is all of $`\mathrm{Co}_0`.

Neither the length of the orbit nor a generating set of $`\mathrm{Co}_0` is determined here.

## Main declarations

* {forward}`TauCeti.Sporadic.Co0.reductionHom_apply_leechFrameClass_eq_iff`: an isometry of the
  Leech lattice fixes the frame class exactly when it lies in the monomial subgroup.
* {forward}`TauCeti.Sporadic.Co1.stabilizer_leechFrameClass`: the stabilizer of the frame class in
  $`\mathrm{Co}_1` is the image of the monomial subgroup.
* {forward}`TauCeti.Sporadic.Co0.index_monomialSubgroup_eq_ncard_orbit_leechFrameClass` and
  {forward}`TauCeti.Sporadic.Co0.natCard_eq_mul_ncard_orbit_leechFrameClass`: the index of the
  monomial subgroup and the order of $`\mathrm{Co}_0` in terms of the orbit of the frame class.
* {forward}`TauCeti.Sporadic.Co0.eq_top_of_monomialSubgroup_le`: the generation criterion.
* {forward}`TauCeti.Sporadic.Co0.mem_monomialSubgroup_of_apply_single_four`: an isometry carrying
  one frame vector $`4 e_i` to a frame vector is monomial.

## References

* J. H. Conway, _A group of order 8,315,553,613,086,720,000_, Bull. London Math. Soc. *1*
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 10, §3.
* R. A. Wilson, _The Finite Simple Groups_, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice

namespace Co0

/-- An isometry of the Leech lattice fixing the frame class sends each $`4 e_i` to some $`\pm4 e_j`.
-/
private theorem exists_apply_single_four_eq {g : Co0}
    (hg : Isometry.reductionHom leechLattice 2 g leechFrameClass = leechFrameClass) (i : Fin 24) :
    ∃ (j : Fin 24) (u : ℤˣ), g (Pi.single i 4) = (u : ℚ) • (Pi.single j 4 : Fin 24 → ℚ) := by
  have hnorm : g.carrierEquiv (leechFrameVector i) ∈ leechLattice.vectorsOfNorm 8 := by
    rw [mem_vectorsOfNorm, Isometry.coe_carrierEquiv_apply, Isometry.norm_apply,
      norm_leechFrameVector]
  have hclass : (Submodule.Quotient.mk (g.carrierEquiv (leechFrameVector i)) :
      QuotSMulTop (2 : ℤ) leechLattice) = leechFrameClass := by
    rw [← Isometry.reductionHom_apply_mk, mk_leechFrameVector, hg]
  obtain ⟨j, h | h⟩ := mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff.mp ⟨hnorm, hclass⟩
  · exact ⟨j, 1, by simpa [coe_leechFrameVector] using congrArg Subtype.val h⟩
  · exact ⟨j, -1, by simpa [coe_leechFrameVector] using congrArg Subtype.val h⟩

/-- *The monomial subgroup is the stabilizer of the frame class.* An isometry of the Leech lattice
fixes the class of the coordinate frame in $`\Lambda / 2\Lambda` exactly when it lies in the
monomial subgroup $`2^{12} : M_{24}`: it then permutes the vectors $`\pm4 e_i`, so it is a signed
coordinate change. -/
theorem reductionHom_apply_leechFrameClass_eq_iff (g : Co0) :
    Isometry.reductionHom leechLattice 2 g leechFrameClass = leechFrameClass ↔
      g ∈ monomialSubgroup := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · choose σ u hσ using exists_apply_single_four_eq hg
    have hu (i : Fin 24) : (u i : ℚ) * (u i : ℚ) = 1 := by
      rcases Int.units_eq_one_or (u i) with h | h <;> simp [h]
    -- The images of distinct frame vectors are orthogonal, so `σ` is injective.
    have hinj : Function.Injective σ := by
      intro i k hik
      by_contra hne
      have h := g.map_app (Pi.single i 4) (Pi.single k 4)
      rw [hσ i, hσ k, hik, leechLattice_form] at h
      simp only [ConstructionA.form_apply, smul_dotProduct, dotProduct_smul, single_dotProduct,
        Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul] at h
      rcases Int.units_eq_one_or (u i) with hi | hi <;>
        rcases Int.units_eq_one_or (u k) with hk | hk <;> norm_num [hi, hk] at h
    let τ : Equiv.Perm (Fin 24) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
    refine (mem_monomialSubgroup_iff g).mpr ⟨u, τ, fun x ↦ funext fun j ↦ ?_⟩
    -- The coordinate `j` of `g x` is read off by pairing with `4 eⱼ = ± g (4 eᵢ)`.
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨τ.symm j, Equiv.ofBijective_apply_symm_apply σ _ j⟩
    have hi : τ.symm (σ i) = i := Equiv.ofBijective_symm_apply_apply σ _ i
    have hframe : (Pi.single (σ i) 4 : Fin 24 → ℚ) = (u i : ℚ) • g (Pi.single i 4) := by
      rw [hσ i, smul_smul, hu, one_smul]
    have h := leechLattice_form_leechFrameVector_right (g x) (σ i)
    rw [coe_leechFrameVector, hframe, map_smul, g.map_app, ← coe_leechFrameVector i,
      leechLattice_form_leechFrameVector_right, smul_eq_mul] at h
    rw [signedEquiv_apply, hi]
    linarith
  · obtain ⟨u, σ, hσ⟩ := (mem_monomialSubgroup_iff g).mp hg
    -- A signed coordinate change sends `4 e₀` to `±4 e_(σ 0)`.
    have h0 : g.carrierEquiv (leechFrameVector 0) = leechFrameVector (σ 0) ∨
        g.carrierEquiv (leechFrameVector 0) = -leechFrameVector (σ 0) := by
      refine (Int.units_eq_one_or (u 0)).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
        refine Subtype.ext (funext fun j ↦ ?_) <;>
        by_cases hj : j = σ 0 <;>
        simp [coe_leechFrameVector, hσ, h, hj, Equiv.symm_apply_eq]
    rw [leechFrameClass_def, Isometry.reductionHom_apply_mk, ← leechFrameClass_def]
    exact (mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff.mpr ⟨σ 0, h0⟩).2

/-- *An isometry of the Leech lattice carrying a frame vector $`4 e_i` to a frame vector $`4 e_j` is
monomial*: it fixes the frame class of $`\Lambda / 2\Lambda`. -/
theorem mem_monomialSubgroup_of_apply_single_four {g : Co0} {i j : Fin 24}
    (h : g (Pi.single i 4) = Pi.single j 4) : g ∈ monomialSubgroup := by
  have hg : g.carrierEquiv (leechFrameVector i) = leechFrameVector j :=
    Subtype.ext (by
      rw [Isometry.coe_carrierEquiv_apply, coe_leechFrameVector, coe_leechFrameVector, h])
  refine (reductionHom_apply_leechFrameClass_eq_iff g).mp ?_
  rw [← mk_leechFrameVector i, Isometry.reductionHom_apply_mk, hg, mk_leechFrameVector,
    mk_leechFrameVector]

/-- *The generation criterion for $`\mathrm{Co}_0`.* A subgroup of the isometry group of the Leech
lattice that contains the monomial subgroup and moves the frame class to every class of its orbit is
the whole group. -/
theorem eq_top_of_monomialSubgroup_le {H : Subgroup Co0} (hH : monomialSubgroup ≤ H)
    (h : ∀ g : Co0, ∃ k ∈ H, Isometry.reductionHom leechLattice 2 k leechFrameClass =
      Isometry.reductionHom leechLattice 2 g leechFrameClass) : H = ⊤ := by
  -- `Co₀` acts on `Λ / 2Λ` through reduction modulo two.
  let : MulAction Co0 (QuotSMulTop (2 : ℤ) leechLattice) :=
    MulAction.compHom _ (Isometry.reductionHom leechLattice 2)
  have hsmul (g : Co0) (c : QuotSMulTop (2 : ℤ) leechLattice) :
      g • c = Isometry.reductionHom leechLattice 2 g c := by
    rw [MulAction.compHom_smul_def, Module.End.smul_def]
  refine Subgroup.eq_top_of_stabilizer_le (x := leechFrameClass) (fun g hg ↦ ?_) fun g ↦ ?_
  · rw [MulAction.mem_stabilizer_iff, hsmul] at hg
    exact hH ((reductionHom_apply_leechFrameClass_eq_iff g).mp hg)
  · simpa only [hsmul] using h g

end Co0

namespace Co1

/-- *The stabilizer of the frame class in $`\mathrm{Co}_1`* is the image of the monomial subgroup
$`2^{12} : M_{24}` of $`\mathrm{Co}_0`. -/
theorem stabilizer_leechFrameClass :
    MulAction.stabilizer Co1 leechFrameClass =
      Co0.monomialSubgroup.map (QuotientGroup.mk' _) := by
  ext g
  induction g using QuotientGroup.induction_on with
  | H e =>
    rw [MulAction.mem_stabilizer_iff, mk_smul_modTwo,
      Co0.reductionHom_apply_leechFrameClass_eq_iff]
    refine ⟨fun he ↦ Subgroup.mem_map_of_mem _ he, ?_⟩
    rintro ⟨k, hk, hke⟩
    -- Two representatives of one element of `Co₁` differ by `±1`, which is monomial.
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.zpowers (Isometry.neg leechLattice), e = k * z :=
      ⟨k⁻¹ * e, QuotientGroup.eq.mp hke, by group⟩
    exact mul_mem hk (Subgroup.zpowers_le.mpr Co0.neg_mem_monomialSubgroup hz)

/-- The orbit of the frame class under $`\mathrm{Co}_1` consists of classes represented by vectors
of norm $`8`. -/
theorem orbit_leechFrameClass_subset_normClassesModTwo :
    MulAction.orbit Co1 leechFrameClass ⊆ leechLattice.normClassesModTwo 8 := by
  intro c hc
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hc
  induction g using QuotientGroup.induction_on with
  | H e =>
    rw [mk_smul_modTwo, Isometry.reductionHom_mem_normClassesModTwo_iff]
    exact leechFrameClass_mem_normClassesModTwo

end Co1

namespace Co0

/-- The index of the monomial subgroup $`2^{12} : M_{24}` in $`\mathrm{Co}_0` is the length of the
orbit of the frame class. -/
theorem index_monomialSubgroup_eq_ncard_orbit_leechFrameClass :
    monomialSubgroup.index = (MulAction.orbit Co1 leechFrameClass).ncard := by
  rw [← MulAction.index_stabilizer, Co1.stabilizer_leechFrameClass,
    Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)
      ((QuotientGroup.ker_mk' _).trans_le (Subgroup.zpowers_le.mpr neg_mem_monomialSubgroup))]

/-- *The order of $`\mathrm{Co}_0` through the frame class.* The isometry group of the Leech lattice
has order $`1002795171840 = 2^{12} \cdot |M_{24}|` times the length of the orbit of the frame class.
-/
theorem natCard_eq_mul_ncard_orbit_leechFrameClass :
    Nat.card Co0 = 1002795171840 * (MulAction.orbit Co1 leechFrameClass).ncard := by
  rw [← index_monomialSubgroup_eq_ncard_orbit_leechFrameClass, ← natCard_monomialSubgroup,
    Subgroup.card_mul_index]

end Co0

end TauCeti.Sporadic
