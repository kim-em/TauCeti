/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Moduli without archimedean conditions and their residue-unit quotients

When the infinite part of a modulus $`\mathfrak{m}` of a number field $`K` is empty — as is
automatic for every modulus of a totally complex number field
({name (full := TauCeti.GlobalNumberFields.Modulus.infinitePart_eq_empty)}`Modulus.infinitePart_eq_empty`)
— no archimedean sign conditions appear in
{name (full := TauCeti.GlobalNumberFields.IsCongrOne)}`IsCongrOne` for 𝔪. The ray class exact
sequence of {module}`TauCeti.NumberTheory.NumberField.Global.RayClass.Exact` then simplifies to

$$`1 \to \operatorname{unitsCongruenceSubgroup}(\mathfrak{m}) \to (\mathcal{O} K)^\times
  \to (\mathcal{O} K / \operatorname{finitePart}(\mathfrak{m}))^\times
  \to \operatorname{RayClassGroup}(\mathfrak{m})
  \to \operatorname{ClassGroup}(\mathcal{O} K) \to 1.`

Using the purely finite moduli
{name (full := TauCeti.GlobalNumberFields.Modulus.ofIdeal)}`Modulus.ofIdeal` and
{name (full := TauCeti.GlobalNumberFields.Modulus.spanNat)}`Modulus.spanNat` from
{module}`TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus`, this file characterizes
{name (full := TauCeti.GlobalNumberFields.unitsCongruenceSubgroup)}`unitsCongruenceSubgroup` when
$`\operatorname{infinitePart}(\mathfrak{m}) = \emptyset`
({forward (full := TauCeti.GlobalNumberFields.unitsCongruenceSubgroup_eq_ker_of_infinitePart_eq_empty)}`unitsCongruenceSubgroup_eq_ker_of_infinitePart_eq_empty`,
{forward (full := TauCeti.GlobalNumberFields.mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty)}`mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty`),
and establishes the group isomorphism
{forward (full := TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerRayClassToClassGroup)}`residueUnitsQuotientEquivKerRayClassToClassGroup`
between $`(\mathcal{O} K / \operatorname{finitePart}(\mathfrak{m}))^\times` modulo the image of
$`(\mathcal{O} K)^x` and the kernel ({name (full := MonoidHom.ker)}`ker`) of
{name (full := TauCeti.GlobalNumberFields.rayClassToClassGroup)}`rayClassToClassGroup` for 𝔪 via
{name (full := TauCeti.GlobalNumberFields.residueRayClass)}`residueRayClass`. On a principal ideal
$`(\alpha)` prime to $`\mathfrak{m}`,
{name (full := TauCeti.GlobalNumberFields.residueRayClass)}`residueRayClass` at the reduction of
$`\alpha` is the ray class of $`(\alpha)`
({forward (full := TauCeti.GlobalNumberFields.idealClass_eq_residueRayClass_of_infinitePart_eq_empty)}`idealClass_eq_residueRayClass_of_infinitePart_eq_empty`).

For purely finite moduli $`\mathfrak{q} i` with pairwise coprime finite parts dividing
$`\mathfrak{n}`,
{forward (full := TauCeti.GlobalNumberFields.exists_mem_ker_rayClassToClassGroup_forall_classMap_eq)}`exists_mem_ker_rayClassToClassGroup_forall_classMap_eq`
lifts a family of classes in the kernels of
$`\operatorname{Cl}_{\mathfrak{q} i} \to \operatorname{Cl}` to one class in the kernel of
$`\operatorname{Cl}_{\mathfrak{n}} \to \operatorname{Cl}`, by the Chinese remainder theorem for
residue units.

At a purely finite prime modulus,
{forward (full := TauCeti.GlobalNumberFields.card_ker_rayClassToClassGroup_dvd_absNorm_sub_one)}`card_ker_rayClassToClassGroup_dvd_absNorm_sub_one`
shows that the order of the kernel of
{name (full := TauCeti.GlobalNumberFields.rayClassToClassGroup)}`rayClassToClassGroup` divides the
absolute norm of the prime minus one.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1.
-/

public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Integer units modulo the finite part -/

/-- When {lean}`𝔪` has empty infinite part, the sign component of any element of
{lean}`𝔪.infinitePart → ℤˣ` is trivial. -/
private theorem eq_one_of_infinitePart_eq_empty {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    (s : 𝔪.infinitePart → ℤˣ) : s = 1 := by
  ext w
  exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp h) w.val w.property)

/-- When {lean}`𝔪.infinitePart = ∅`, the units congruent to one modulo {lean}`𝔪` are the kernel of
reduction modulo {lean}`𝔪.finitePart`. -/
theorem unitsCongruenceSubgroup_eq_ker_of_infinitePart_eq_empty {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅) :
    unitsCongruenceSubgroup 𝔪 =
      (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).ker := by
  ext u
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker, MonoidHom.mem_ker, Prod.ext_iff,
    unitsResidueSignHom_fst]
  simp [eq_one_of_infinitePart_eq_empty h]

/-- When {lean}`𝔪.infinitePart = ∅`, an integer unit {lean}`u` is congruent to one modulo {lean}`𝔪`
if and only if {lean}`(u : 𝓞 K) - 1 ∈ 𝔪.finitePart`. -/
theorem mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅) {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceSubgroup 𝔪 ↔ (u : 𝓞 K) - 1 ∈ 𝔪.finitePart := by
  rw [unitsCongruenceSubgroup_eq_ker_of_infinitePart_eq_empty h, MonoidHom.mem_ker, Units.ext_iff,
    Units.coe_map, MonoidHom.coe_ofClass, Units.val_one,
    ← map_one (Ideal.Quotient.mk 𝔪.finitePart), Ideal.Quotient.eq]

/-- Membership in {lean}`unitsCongruenceSubgroup (Modulus.ofIdeal I hI)` is $`u - 1 \in I`. -/
theorem mem_unitsCongruenceSubgroup_ofIdeal_iff {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceSubgroup (Modulus.ofIdeal I hI) ↔ (u : 𝓞 K) - 1 ∈ I :=
  mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty (Modulus.ofIdeal_infinitePart I hI)

/-- Membership in {lean}`unitsCongruenceSubgroup (Modulus.spanNat K n)` is
{lean}`(n : 𝓞 K) ∣ u - 1`. -/
theorem mem_unitsCongruenceSubgroup_spanNat_iff {n : ℕ} [NeZero n] {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceSubgroup (Modulus.spanNat K n) ↔
      (n : 𝓞 K) ∣ (u : 𝓞 K) - 1 :=
  (mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty
    (Modulus.spanNat_infinitePart n)).trans Ideal.mem_span_singleton

/-! ### The purely finite residue-unit map to the ray class group -/

/-- When {lean}`𝔪.infinitePart = ∅`, the kernel of {lean}`residueRayClass 𝔪` is the image of
{lean}`(𝓞 K)ˣ` in {lean}`(𝓞 K ⧸ 𝔪.finitePart)ˣ`. -/
theorem ker_residueRayClass_of_infinitePart_eq_empty {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅) :
    (residueRayClass 𝔪).ker =
      (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).range := by
  ext u
  rw [MonoidHom.mem_ker, residueRayClass_apply, ← MonoidHom.mem_ker, ker_residueSignRayClass,
    MonoidHom.mem_range, MonoidHom.mem_range]
  refine exists_congr fun v ↦ ?_
  rw [Prod.ext_iff, unitsResidueSignHom_fst]
  simp [eq_one_of_infinitePart_eq_empty h]

/-- *The ray class of a principal ideal is the residue ray class of its generator.* When
{lean}`𝔪.infinitePart = ∅`, an integral ideal {lean}`J` prime to {lean}`𝔪` generated by {lean}`α`
has as ray class the residue ray class of the reduction {lean}`u` of {lean}`α` modulo
{lean}`𝔪.finitePart`. -/
theorem idealClass_eq_residueRayClass_of_infinitePart_eq_empty {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅) {J : integralIdealsPrimeTo 𝔪} {α : 𝓞 K}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {α}) {u : (𝓞 K ⧸ 𝔪.finitePart)ˣ}
    (hu : Ideal.Quotient.mk 𝔪.finitePart α = u) :
    idealClass 𝔪 J = residueRayClass 𝔪 u := by
  obtain ⟨x, hxα, hJx⟩ := exists_idealClass_eq_principalRayClass hJ
  rw [hJx, ← residueSignRayClass_residueSignHom, residueRayClass_apply]
  refine congrArg _ (Prod.ext (Units.ext ?_) (eq_one_of_infinitePart_eq_empty h _))
  rw [residueSignHom_fst, coe_residueHom, ← hu]
  exact residue_eq x (b := 1) (by simp) (by rw [map_one, one_mul, hxα])

/-- When {lean}`𝔪.infinitePart = ∅`, the image of {lean}`residueRayClass 𝔪` is the kernel of
{lean}`rayClassToClassGroup 𝔪`. -/
theorem range_residueRayClass_of_infinitePart_eq_empty {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅) :
    (residueRayClass 𝔪).range = (rayClassToClassGroup 𝔪).ker := by
  rw [← range_residueSignRayClass]
  ext c
  rw [MonoidHom.mem_range, MonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u, 1), ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a.1, ?_⟩⟩
  · rwa [← residueRayClass_apply]
  · rw [residueRayClass_apply, ← eq_one_of_infinitePart_eq_empty h a.2, Prod.mk.eta, ha]

/-- *Kernel classes at coprime purely finite moduli lift together.* Let the moduli $`\mathfrak{q} i`
have empty infinite parts and pairwise coprime finite parts, and let each divide {lean}`𝔫`. Then
every family of classes in the kernels of
$`\operatorname{Cl}_{\mathfrak{q} i} \to \operatorname{Cl}` is the image under {name}`classMap` of
one class in the kernel of $`\operatorname{Cl}_{\mathfrak{n}} \to \operatorname{Cl}`. -/
theorem exists_mem_ker_rayClassToClassGroup_forall_classMap_eq {ι : Type*} [Finite ι]
    {𝔫 : Modulus K} {𝔮 : ι → Modulus K} (h : ∀ i, 𝔮 i ∣ 𝔫)
    (hinf : ∀ i, (𝔮 i).infinitePart = ∅)
    (hcop : Pairwise fun i j ↦ IsCoprime (𝔮 i).finitePart (𝔮 j).finitePart)
    (x : ∀ i, (rayClassToClassGroup (𝔮 i)).ker) :
    ∃ y ∈ (rayClassToClassGroup 𝔫).ker, ∀ i, classMap (h i) y = x i := by
  have hx (i : ι) : (x i : RayClassGroup (𝔮 i)) ∈ (residueRayClass (𝔮 i)).range := by
    rw [range_residueRayClass_of_infinitePart_eq_empty (hinf i)]
    exact (x i).property
  choose u hu using hx
  -- Lift the residue units simultaneously by the Chinese remainder theorem.
  obtain ⟨v, hv⟩ := TauCeti.exists_units_map_quotient_factor_eq hcop
    (fun i ↦ Ideal.le_of_dvd (Modulus.dvd_iff.mp (h i)).1) 𝔫.finitePart_ne_bot u
  refine ⟨residueRayClass 𝔫 v, ?_, fun i ↦ ?_⟩
  · rw [← range_residueSignRayClass]
    exact ⟨(v, 1), (residueRayClass_apply 𝔫 v).symm⟩
  · rw [← hu i, residueRayClass_apply, classMap_residueSignRayClass, residueRayClass_apply]
    refine congrArg (residueSignRayClass (𝔮 i)) (Prod.ext (Units.ext ?_) rfl)
    rw [coe_finiteUnitsMap, ← hv i, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]

/-- For a modulus with prime finite part and empty infinite part, the order of the kernel of
{name}`rayClassToClassGroup` divides the absolute norm of the prime minus one.
By {name}`range_residueSignRayClass`, this bounds the residue image, as in Rubin,
_Euler Systems_, Chapter IV, §1. -/
theorem card_ker_rayClassToClassGroup_dvd_absNorm_sub_one {𝔪 : Modulus K}
    (hprime : 𝔪.finitePart.IsPrime) (hempty : 𝔪.infinitePart = ∅) :
    Nat.card (rayClassToClassGroup 𝔪).ker ∣ Ideal.absNorm 𝔪.finitePart - 1 := by
  have : 𝔪.finitePart.IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime 𝔪.finitePart_ne_bot hprime
  let _ := Ideal.Quotient.field 𝔪.finitePart
  exact Dvd.intro _ (by simpa only [Nat.card_units, ← Ideal.absNorm_eq_natCard] using
    card_ker_rayClassToClassGroup_mul_index_of_infinitePart_eq_empty hempty)

/-- *The kernel of {lean}`RayClassGroup 𝔪 → ClassGroup (𝓞 K)` when {lean}`𝔪.infinitePart = ∅`* is
canonically isomorphic to the quotient of {lean}`(𝓞 K ⧸ 𝔪.finitePart)ˣ` by the image of the global
integer units. -/
noncomputable def residueUnitsQuotientEquivKerRayClassToClassGroup {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅) :
    (𝓞 K ⧸ 𝔪.finitePart)ˣ ⧸
        (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).range ≃*
      (rayClassToClassGroup 𝔪).ker :=
  ((QuotientGroup.quotientMulEquivOfEq
      (ker_residueRayClass_of_infinitePart_eq_empty h).symm).trans
    (QuotientGroup.quotientKerEquivRange (residueRayClass 𝔪))).trans
    (MulEquiv.subgroupCongr (range_residueRayClass_of_infinitePart_eq_empty h))

/-- {name}`residueUnitsQuotientEquivKerRayClassToClassGroup` sends the coset of {lean}`u` to
{lean}`residueRayClass 𝔪 u`. -/
@[simp]
theorem coe_residueUnitsQuotientEquivKerRayClassToClassGroup_mk {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅) (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) :
    (residueUnitsQuotientEquivKerRayClassToClassGroup h u : RayClassGroup 𝔪) =
      residueRayClass 𝔪 u := by
  simp [residueUnitsQuotientEquivKerRayClassToClassGroup]

end TauCeti.GlobalNumberFields
