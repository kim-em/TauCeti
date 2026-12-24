/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import TauCeti.Topology.Algebra.GroupAction.Transitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Genus-one coprime $`\operatorname{SU}(r)` moduli and orbit homeomorphism

Let $`\zeta : \mathbb{C}` be a primitive $`r`-th root of unity. By
{module}`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne`,
{forward_lean}`TauCeti.relationSet r ζ 1` is nonempty
({name}`TauCeti.nonempty_relationSet_genus_one`), and simultaneous conjugation by
$`\operatorname{SU}(r)` and $`\operatorname{PSU}(r)` acts pretransitively on it
({name}`TauCeti.isPretransitive_conjAct_relationSet_genus_one`,
{name}`TauCeti.isPretransitive_psu_relationSet_genus_one`).

Consequently, the genus-one representation model
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ 1` is a single point
({forward}`TauCeti.GaugeModuli.nonempty_relationModuli_genus_one`,
{forward}`TauCeti.GaugeModuli.subsingleton_relationModuli_genus_one`), hence simply connected, and
the induced $`\operatorname{PSU}(r)` action identifies $`\operatorname{PSU}(r)` homeomorphically
with {forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ 1`
({forward}`TauCeti.GaugeModuli.psuOrbitHomeomorphGenusOne`).

As immediate consequences (still for a primitive $`r`-th root of unity $`\zeta`), we also deduce
nonemptiness of {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ g` for every positive
genus $`g \ge 1` ({forward}`TauCeti.GaugeModuli.nonempty_relationModuli_of_pos`), triviality of the
central-twist action of $`(Z(\operatorname{SU}(r)) \times Z(\operatorname{SU}(r)))^1` (representing
$`H^1(T^2; \mu_r)` for $`r \ge 1`, and trivial at $`r = 0`) on the genus-one quotient
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ 1` (in contrast to its action on
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ 1`)
({forward}`TauCeti.GaugeModuli.centerTwist_smul_eq_self_relationModuli_genus_one`), and hence
non-freeness of the central-twist action on
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ 1` for every $`r \ge 2` and primitive
$`\zeta` ({forward}`TauCeti.GaugeModuli.exists_ne_one_centerTwist_smul_eq_self_genus_one`). At the
non-coprime parameter $`r = 2`, $`\zeta = 1`, the moduli
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli 2 1 1` is not a subsingleton
({forward}`TauCeti.GaugeModuli.not_subsingleton_relationModuli_two_one_one`).

## Main definitions

* {forward}`TauCeti.GaugeModuli.psuOrbitHomeomorphGenusOne`: for a primitive $`r`-th root of unity
  $`\zeta` and any basepoint $`x_0 : \operatorname{relationSet}(r, \zeta, 1)`, the orbit
  homeomorphism $`\operatorname{PSU}(r) \simeq_{t} \operatorname{relationSet}(r, \zeta, 1)`.

## Main results

* {forward}`TauCeti.GaugeModuli.nonempty_relationModuli_genus_one`,
  {forward}`TauCeti.GaugeModuli.subsingleton_relationModuli_genus_one`, and
  {forward}`TauCeti.GaugeModuli.simplyConnectedSpace_relationModuli_genus_one`: the genus-one moduli
  is a single point, hence simply connected.
* {forward}`TauCeti.GaugeModuli.nonempty_relationModuli_of_pos`: nonemptiness of
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ g` for every genus $`g \ge 1` and
  primitive $`r`-th root of unity $`\zeta`.
* {forward}`TauCeti.GaugeModuli.centerTwist_smul_eq_self_relationModuli_genus_one` and
  {forward}`TauCeti.GaugeModuli.exists_ne_one_centerTwist_smul_eq_self_genus_one`: the central-twist
  action on the genus-one quotient {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ 1`
  is trivial for primitive $`\zeta` (rather than on
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ 1`), hence not free for any $`r \ge 2`
  and primitive $`\zeta`.
* {forward}`TauCeti.GaugeModuli.not_subsingleton_relationModuli_two_one_one`: explicit rank-two
  non-coprime contrast at $`\zeta = 1`.

## References

* Katrin Wehrheim and Chris T. Woodward, _Floer field theory for coprime rank and degree_,
  arXiv:1601.04924, §3 (Theorem 3.3.3(c) and Remark 3.3.7).
* Aliakbar Daemi, Kenji Fukaya, and Maksim Lipyanskiy, *Lagrangians, SO(3)-instantons and the
  Atiyah–Floer conjecture*, arXiv:2109.07032, Remark 2.2 and Lemma 2.43.
-/

public section

open Matrix Matrix.specialUnitaryGroup

namespace TauCeti

namespace GaugeModuli

section GenusOneTheorems

/-- *Genus-one representation model (existence).* For a primitive {lean}`r`-th root of unity
{lean}`ζ`, the genus-one moduli space {lean}`relationModuli r ζ 1` is nonempty. -/
theorem nonempty_relationModuli_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    Nonempty (relationModuli r ζ 1) := by
  obtain ⟨x⟩ := nonempty_relationSet_genus_one r ζ hζ
  exact ⟨Quotient.mk _ x⟩

/-- *Genus-one representation model (uniqueness).* For a primitive {lean}`r`-th root of unity
{lean}`ζ`, any two solutions of $`[A, B] = \zeta \cdot 1` in $`\operatorname{SU}(r)` are
simultaneously $`\operatorname{SU}(r)`-conjugate, so the genus-one moduli space
{lean}`relationModuli r ζ 1` is a subsingleton. -/
theorem subsingleton_relationModuli_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    Subsingleton (relationModuli r ζ 1) :=
  haveI := isPretransitive_conjAct_relationSet_genus_one hζ
  (MulAction.pretransitive_iff_subsingleton_quotient
    (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ 1)).mp inferInstance

/-- At genus one, for a primitive {lean}`r`-th root of unity {lean}`ζ`, {lean}`relationModuli r ζ 1`
is simply connected. -/
theorem simplyConnectedSpace_relationModuli_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    SimplyConnectedSpace (relationModuli r ζ 1) := by
  -- `SimplyConnectedSpace.ofContractible` consumes both `Nonempty` and `Subsingleton` via
  -- Mathlib's `ContractibleSpace` instance.
  have : Nonempty (relationModuli r ζ 1) := nonempty_relationModuli_genus_one r ζ hζ
  have : Subsingleton (relationModuli r ζ 1) := subsingleton_relationModuli_genus_one r ζ hζ
  exact SimplyConnectedSpace.ofContractible _

/-- *Genus-one orbit homeomorphism.* For a primitive {lean}`r`-th root of unity {lean}`ζ` and any
basepoint {lean}`x₀ : relationSet r ζ 1`, the induced $`\operatorname{PSU}(r)` action induces a
homeomorphism $`\operatorname{PSU}(r) \simeq_{t} \operatorname{relationSet}(r, \zeta, 1)`. -/
noncomputable def psuOrbitHomeomorphGenusOne {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (x₀ : relationSet r ζ 1) :
    (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range ≃ₜ relationSet r ζ 1 :=
  letI : MulAction.IsPretransitive (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ 1) :=
    isPretransitive_psu_relationSet_genus_one hζ
  have htriv : ∀ ⦃p q : (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range⦄,
      QuotientGroup.leftRel (MulAction.stabilizer _ x₀) p q → p = q := by
    intro p q hpq
    rw [QuotientGroup.leftRel_apply, stabilizer_psu_relationSet_eq_bot hζ x₀,
      Subgroup.mem_bot, inv_mul_eq_one] at hpq
    exact hpq
  (Homeomorph.quotientTrivial (QuotientGroup.leftRel (MulAction.stabilizer _ x₀)) htriv).symm.trans
    (TauCeti.quotientStabilizerHomeomorph _ x₀ (continuous_id.smul continuous_const))

/-- The genus-one orbit homeomorphism evaluates to the $`\operatorname{PSU}(r)` action on
{lean}`x₀`. -/
@[simp]
theorem psuOrbitHomeomorphGenusOne_apply {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (x₀ : relationSet r ζ 1)
    (p : (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range) :
    psuOrbitHomeomorphGenusOne hζ x₀ p = p • x₀ := by
  have := isPretransitive_psu_relationSet_genus_one hζ
  dsimp only [psuOrbitHomeomorphGenusOne, Homeomorph.trans_apply,
    Homeomorph.quotientTrivial_symm_apply]
  exact TauCeti.quotientStabilizerHomeomorph_mk _ x₀ (continuous_id.smul continuous_const) p

/-- For every positive genus $`g \ge 1` and primitive {lean}`r`-th root of unity {lean}`ζ`, the
representation model {lean}`relationModuli r ζ g` is nonempty. -/
theorem nonempty_relationModuli_of_pos (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (g : ℕ) (hg : 1 ≤ g) : Nonempty (relationModuli r ζ g) := by
  obtain ⟨x⟩ := nonempty_relationSet_of_pos r ζ hζ g hg
  exact ⟨Quotient.mk _ x⟩

/-- At genus one, when {lean}`ζ` is a primitive {lean}`r`-th root of unity, the central-twist action
of $`(Z(\operatorname{SU}(r)) \times Z(\operatorname{SU}(r)))^1` (representing $`H^1(T^2; \mu_r)`
for $`r \ge 1`, and trivial at $`r = 0`) on {lean}`relationModuli r ζ 1` is trivial. -/
@[simp]
theorem centerTwist_smul_eq_self_relationModuli_genus_one (r : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ r)
    (ε : Fin 1 → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
    (q : relationModuli r ζ 1) : ε • q = q := by
  have := subsingleton_relationModuli_genus_one r ζ hζ
  exact Subsingleton.elim _ _

/-- For every $`r \ge 2` and primitive {lean}`r`-th root of unity {lean}`ζ`, the central-twist
$`H^1(T^2; \mu_r)` action on {lean}`relationModuli r ζ 1` is not free: the nontrivial twist
$`(\zeta \cdot 1, 1)` fixes the unique point of {lean}`relationModuli r ζ 1`. -/
theorem exists_ne_one_centerTwist_smul_eq_self_genus_one {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    ∃ (ε : Fin 1 → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
        Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
      (q : relationModuli r ζ 1), ε ≠ 1 ∧ ε • q = q := by
  let z : Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) :=
    Matrix.specialUnitaryGroup.scalarCenter (n := Fin r) (by simpa using hζ.pow_eq_one)
  let ε : Fin 1 → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) := fun _ => (z, 1)
  obtain ⟨q⟩ := nonempty_relationModuli_of_pos r ζ hζ 1 le_rfl
  refine ⟨ε, q, ?_, centerTwist_smul_eq_self_relationModuli_genus_one r ζ hζ ε q⟩
  intro h
  have h0 : z = 1 := congrArg Prod.fst (congrFun h 0)
  have hval := congr_fun₂ (congrArg
    (fun c : Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) =>
      ((c : Matrix.specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) h0)
    ⟨0, by omega⟩ ⟨0, by omega⟩
  have hζ1 : ζ = 1 := by
    simpa [z, Matrix.specialUnitaryGroup.coe_scalarCenter, Matrix.scalar_apply] using hval
  exact hζ.ne_one (by omega) hζ1

end GenusOneTheorems

section RankTwoChecks

/-- At the non-coprime parameter $`r = 2`, $`\zeta = 1`, $`g = 1`, the moduli space
{lean}`relationModuli 2 1 1` is not a subsingleton (distinguishing the classes of $`(1, 1)` and
{lean}`(TauCeti.SU2.binaryDihedralRotation 2, 1)`). -/
theorem not_subsingleton_relationModuli_two_one_one : ¬ Subsingleton (relationModuli 2 1 1) := by
  intro hsub
  let x₁ : relationSet 2 1 1 := ⟨1, one_mem_relationSet 2 1⟩
  let x₂ : relationSet 2 1 1 := ⟨fun _ => (TauCeti.SU2.binaryDihedralRotation 2, 1), by
    rw [mem_relationSet_one_iff]
    simp⟩
  have heq : (Quotient.mk _ x₁ : relationModuli 2 1 1) = Quotient.mk _ x₂ :=
    Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := (quotient_mk_relationModuli_eq_iff x₁ x₂).mp heq
  have h0 := congrArg Prod.fst (congrFun hu 0)
  simp only [Pi.smul_apply, Prod.smul_fst, x₁, x₂, Pi.one_apply, Prod.fst_one] at h0
  rw [smul_one] at h0
  refine TauCeti.SU2.binaryDihedralRotation_pow_self_ne_one 2 ?_
  rw [← h0, one_pow]

end RankTwoChecks

end GaugeModuli

end TauCeti
