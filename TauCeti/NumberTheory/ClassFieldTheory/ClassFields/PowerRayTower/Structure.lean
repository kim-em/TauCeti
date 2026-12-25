/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Filtration
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion.Free
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Split
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathbb{Z}_p`-structure of the Galois group of $`K(p^{\infty} \mathfrak{f})`

Let $`K` be a number field, $`p` a prime and $`\mathfrak{f}` a modulus of $`K`, and write
$`G = \operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` and $`U_m` for the subgroup of automorphisms
trivial on the ray class field $`K(p^m \mathfrak{f})`. This file proves that, once $`m \ge 2` and no
unit $`u \ne 1` of $`\mathcal{O} K` is congruent to one modulo $`p^m \mathfrak{f}`, the open
subgroup $`U_m` is topologically isomorphic to $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`
({forward}`TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_ker_restrictNormalHom_rayTowerField`).
When $`\mathcal{O} K` has finitely many units, the quotient $`G / \Delta` of $`G` by its torsion
subgroup $`\Delta` is then topologically isomorphic to $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`
({forward}`TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_quotient_torsion_rayTowerField`).
For an imaginary quadratic field $`K` this says that the torsion-free quotient of the CM ray group
is $`\mathbb{Z}_p^2`, for every prime $`p`, $`p = 2` and $`p = 3` included
({forward (full := TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex)}`nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex`).
The quotient map $`G \to G / \Delta \cong \mathbb{Z}_p^{[K : \mathbb{Q}]}` has a continuous
homomorphic section ({name}`ContinuousMonoidHom.exists_continuousMonoidHom_comp_eq_id_pi_padicInt`),
so $`\Delta` has a complement and $`G \simeq_{t*} \Delta \times \mathbb{Z}_p^{[K : \mathbb{Q}]}` (a
topological group isomorphism)
({forward}`TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField`); for an
imaginary quadratic field, $`G \simeq_{t*} \Delta \times (\mathbb{Z}_p \times \mathbb{Z}_p)` (a
topological group isomorphism)
({forward (full := TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex)}`exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex`).

The subgroup $`U_m` is open, and its quotients $`U_m / U_n` have exponent dividing $`p^{n - m}`
({name}`TauCeti.ClassFieldTheory.pow_pow_mem_ker_restrictNormalHom_rayTowerField`), so $`U_m` is
pro-$`p` for every $`m \ge 1`. Under the hypothesis on units, $`U_m` is torsion-free
({name}`TauCeti.ClassFieldTheory.eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one`), its $`p`-th
powers form the open subgroup $`U_{m+1}`
({name}`TauCeti.ClassFieldTheory.range_powMonoidHom_ker_restrictNormalHom_rayTowerField`), and
$`[U_m : U_{m+1}] = p^{[K : \mathbb{Q}]}`
({name}`TauCeti.ClassFieldTheory.relIndex_ker_restrictNormalHom_rayTowerField`). So the Frattini
subgroup of $`U_m` is open of index $`p^{[K : \mathbb{Q}]}`, and Burnside's basis theorem together
with the structure theorem for finitely generated abelian pro-$`p` groups identifies $`U_m` with
$`\mathbb{Z}_p^{[K : \mathbb{Q}]}`. The torsion subgroup $`\Delta` meets $`U_m` trivially, so the
image of $`U_m` in the torsion-free group $`G / \Delta` is an open copy of
$`\mathbb{Z}_p^{[K : \mathbb{Q}]}`, and
{name}`TauCeti.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen` identifies $`G / \Delta` itself
with $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`.

The torsion subgroup $`\Delta` is {name}`CommGroup.torsion` of $`G`, for the commutative group
structure that the scoped instances of {name}`IsMulCommutative` put on the abelian Galois group
$`G`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.isProP_ker_restrictNormalHom_rayTowerField`: for $`m \ge 1` the
  automorphisms of $`K(p^{\infty} \mathfrak{f})` trivial on $`K(p^m \mathfrak{f})` form a pro-$`p`
  group.
* {forward}`TauCeti.ClassFieldTheory.topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField`:
  under the hypothesis on units, that group needs exactly $`[K : \mathbb{Q}]` topological
  generators.
* {forward}`TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_ker_restrictNormalHom_rayTowerField`:
  it is topologically isomorphic to $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`.
* {forward}`TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_quotient_torsion_rayTowerField`: if
  $`\mathcal{O} K` has finitely many units,
  $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K) / \Delta \simeq_{t*} \mathbb{Z}_p^{[K : \mathbb{Q}]}`
  (a topological group isomorphism).
* {forward (full := TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex)}`nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex`:
  for $`K` imaginary quadratic,
  $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K) / \Delta \simeq_{t*} \mathbb{Z}_p^2` (a
  topological group isomorphism).
* {forward}`TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField`: if
  $`\mathcal{O} K` has finitely many units,
  $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K) \simeq_{t*} \Delta \times \mathbb{Z}_p^{[K : \mathbb{Q}]}`
  (a topological group isomorphism), by an isomorphism that is the inclusion on $`\Delta`.
* {forward (full := TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex)}`exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex`:
  for $`K` imaginary quadratic,
  $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K) \simeq_{t*} \Delta \times (\mathbb{Z}_p \times \mathbb{Z}_p)`
  (a topological group isomorphism), by an isomorphism that is the inclusion on $`\Delta`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* K. Kato, _p-adic Hodge theory and values of zeta functions of modular forms_, Astérisque 295
  (2004), §15.1.
* L. Ribes and P. Zalesskii, _Profinite Groups_, Sections 2.8 and 4.3.
-/

public section

open IntermediateField NumberField TauCeti.GlobalNumberFields Topology
open scoped NumberField IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {𝔣 : Modulus K}

/-! ### The subgroups $`U_m` -/

section NeZero

variable [NeZero p]

/-- *The subgroups $`U_m` are pro-{lean}`p`.* For $`m \ge 1` the automorphisms of
$`K(p^{\infty} \mathfrak{f})` trivial on $`K(p^m \mathfrak{f})` form a pro-{lean}`p` group: an open
subgroup of it contains some $`U_n`, and $`U_m / U_n` has exponent dividing $`p^{n - m}`. No
condition on the units of {lean}`𝓞 K` is needed. -/
theorem isProP_ker_restrictNormalHom_rayTowerField {m : ℕ} (hm : 1 ≤ m) :
    IsProP p (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  set U := (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker
  refine isProP_iff.mpr fun V ↦ ?_
  -- The image of `V` in `Gal(K(p^∞ 𝔣)/K)` is a neighbourhood of `1`, so it contains some `Uₙ`.
  have hV : (V.toSubgroup.map U.subtype : Set Gal(rayTowerField p 𝔣/K)) ∈ 𝓝 1 :=
    ((isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 m).isOpenMap_subtypeVal _
      V.isOpen).mem_nhds ⟨1, V.one_mem, rfl⟩
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣).mem_iff.mp hV
  -- Every element of `Uₘ` has its `p ^ n`-th power in `U_{n + m} ≤ Uₙ`, hence in `V`.
  refine fun g ↦ ⟨n, ?_⟩
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have h := pow_pow_mem_ker_restrictNormalHom_rayTowerField (n := n + m) hm (by omega) hσ
  rw [Nat.add_sub_cancel] at h
  obtain ⟨τ, hτ, hτσ⟩ := hn (antitone_ker_restrictNormalHom_rayTowerField p 𝔣 (by omega) h)
  rwa [show τ = ⟨σ, hσ⟩ ^ p ^ n from Subtype.ext hτσ] at hτ

/-- *The subgroups $`U_m` are topologically finitely generated* once $`m \ge 2` and no unit
$`u \ne 1` of {lean}`𝓞 K` is congruent to one modulo $`p^m \mathfrak{f}`: their Frattini subgroup
$`U_{m+1}` is open. -/
theorem isTopologicallyFinitelyGenerated_ker_restrictNormalHom_rayTowerField (hp : p.Prime)
    {m : ℕ} (hm : 2 ≤ m) (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    IsTopologicallyFinitelyGenerated
      (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  have : Fact p.Prime := ⟨hp⟩
  refine (isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := m) (by omega)
    ).isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini.mpr ?_
  rw [proPFrattini_eq_range_powMonoidHom hp,
    range_powMonoidHom_ker_restrictNormalHom_rayTowerField hp hm hU]
  exact (isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 _).preimage continuous_subtypeVal

/-- *The subgroups $`U_m` have rank $`[K : \mathbb{Q}]`.* Once $`m \ge 2` and no unit $`u \ne 1` of
{lean}`𝓞 K` is congruent to one modulo $`p^m \mathfrak{f}`, the automorphisms of
$`K(p^{\infty} \mathfrak{f})` trivial on $`K(p^m \mathfrak{f})` need exactly $`[K : \mathbb{Q}]`
topological generators: their Frattini quotient is $`U_m / U_{m+1}`, of order
$`p^{[K : \mathbb{Q}]}`. -/
theorem topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField (hp : p.Prime) {m : ℕ}
    (hm : 2 ≤ m) (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    topologicalGeneratorRankNat _
        (isTopologicallyFinitelyGenerated_ker_restrictNormalHom_rayTowerField hp hm hU) =
      Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  refine Nat.pow_right_injective hp.two_le ?_
  dsimp only
  rw [← (isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := m)
      (by omega)).natCard_quotient_proPFrattini,
    ← Subgroup.index_eq_card, proPFrattini_eq_range_powMonoidHom hp,
    range_powMonoidHom_ker_restrictNormalHom_rayTowerField hp hm hU, ← Subgroup.relIndex,
    relIndex_ker_restrictNormalHom_rayTowerField (by omega) (Nat.le_add_right m 1) hU,
    Nat.add_sub_cancel_left, mul_one]

end NeZero

/-! ### The $`\mathbb{Z}_p`-structure -/

section PadicInt

variable [hp : Fact p.Prime]

/-- *The subgroups $`U_m` are $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`.* Let {lean}`p` be prime and
$`m \ge 2` be such that no unit $`u \ne 1` of {lean}`𝓞 K` is congruent to one modulo
$`p^m \mathfrak{f}`. Then the automorphisms of $`K(p^{\infty} \mathfrak{f})` trivial on
$`K(p^m \mathfrak{f})` form a group topologically isomorphic to $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`.
-/
theorem nonempty_continuousMulEquiv_ker_restrictNormalHom_rayTowerField {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    Nonempty ((inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker ≃ₜ*
      Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p])) := by
  have := isMulTorsionFree_ker_restrictNormalHom_rayTowerField hm hU
  rw [← topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField hp.out hm hU]
  exact (isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := m)
    (by omega)).nonempty_continuousMulEquiv_pi_padicInt _

/-- *The torsion-free quotient of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` is
$`\mathbb{Z}_p^{[K : \mathbb{Q}]}`*, when {lean}`𝓞 K` has finitely many units and {lean}`p` is
prime: the quotient of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` by its torsion subgroup
$`\Delta` is topologically isomorphic to $`\mathbb{Z}_p^{[K : \mathbb{Q}]}`. -/
theorem nonempty_continuousMulEquiv_quotient_torsion_rayTowerField [Finite (𝓞 K)ˣ] :
    Nonempty (Gal(rayTowerField p 𝔣/K) ⧸ CommGroup.torsion Gal(rayTowerField p 𝔣/K) ≃ₜ*
      Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p])) := by
  obtain ⟨m₀, hm₀⟩ := exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot p 𝔣 hp.out.ne_one
  have hm : 2 ≤ max m₀ 2 := le_max_right _ _
  have hU := hm₀ _ (le_max_left m₀ 2)
  set U := (inclusion (rayClassField_le_rayTowerField p 𝔣 (max m₀ 2))).restrictNormalHom.ker
  set Δ := CommGroup.torsion Gal(rayTowerField p 𝔣/K)
  -- `Δ` is finite, hence closed, so `G ⧸ Δ` is a torsion-free profinite group.
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have : T1Space Gal(rayTowerField p 𝔣/K) := T2Space.t1Space
  have : IsClosed (Δ : Set Gal(rayTowerField p 𝔣/K)) :=
    (finite_setOf_isOfFinOrder_rayTowerField p 𝔣 hp.out.ne_one).isClosed
  have hUp := isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := max m₀ 2)
    (by omega)
  have hUfg := isTopologicallyFinitelyGenerated_ker_restrictNormalHom_rayTowerField hp.out hm hU
  -- `Uₘ` maps isomorphically onto its image `V` in `G ⧸ Δ`, an open subgroup.
  let f : U →* U.map (QuotientGroup.mk' Δ) := (QuotientGroup.mk' Δ).subgroupMap U
  have hf : Continuous f :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _
  have hfs : Function.Surjective f := (QuotientGroup.mk' Δ).subgroupMap_surjective U
  have hVo : IsOpen (U.map (QuotientGroup.mk' Δ) : Set (Gal(rayTowerField p 𝔣/K) ⧸ Δ)) :=
    QuotientGroup.isOpenMap_coe _ (isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 _)
  -- `f` is injective, since `Uₘ` is torsion-free; in particular it preserves the rank.
  have hker : f.ker ≤ proPFrattini p U := fun σ hσ ↦ by
    have hσΔ : (σ : Gal(rayTowerField p 𝔣/K)) ∈ Δ := by
      rw [MonoidHom.mem_ker] at hσ
      exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hσ)
    rw [show σ = 1 from Subtype.ext (eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one hm hU
      σ.property ((CommGroup.mem_torsion _).mp hσΔ))]
    exact one_mem _
  have hrank := (hUp.topologicalGeneratorRankNat_eq_iff_ker_le_proPFrattini hUfg f hf hfs).mpr hker
  rw [← topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField hp.out hm hU, ← hrank]
  exact nonempty_continuousMulEquiv_pi_padicInt_of_isOpen hVo (hUp.of_surjective f hf hfs) _

/-- *The torsion-free quotient of the CM ray group is $`\mathbb{Z}_p^2`.* For an imaginary quadratic
field {lean}`K`, a prime {lean}`p` ($`p = 2` and $`p = 3` included) and a modulus {lean}`𝔣`, the
quotient of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` by its finite torsion subgroup
$`\Delta` is topologically isomorphic to $`\mathbb{Z}_p^2`. -/
theorem nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    Nonempty (Gal(rayTowerField p 𝔣/K) ⧸ CommGroup.torsion Gal(rayTowerField p 𝔣/K) ≃ₜ*
      Multiplicative (Fin 2 → ℤ_[p])) := by
  have := TauCeti.NumberField.Units.finite_units_of_isTotallyComplex hK
  rw [← hK]
  exact nonempty_continuousMulEquiv_quotient_torsion_rayTowerField

/-- *The torsion of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` has a complement
$`\mathbb{Z}_p^{[K : \mathbb{Q}]}`*, when {lean}`𝓞 K` has finitely many units and {lean}`p` is
prime: $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` is topologically isomorphic to
$`\Delta \times \mathbb{Z}_p^{[K : \mathbb{Q}]}`, for its torsion subgroup $`\Delta`, by an
isomorphism that is the inclusion on $`\Delta`. -/
theorem exists_continuousMulEquiv_torsion_prod_rayTowerField [Finite (𝓞 K)ˣ] :
    ∃ g : Gal(rayTowerField p 𝔣/K) ≃ₜ*
        CommGroup.torsion Gal(rayTowerField p 𝔣/K) ×
          Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p]),
      ∀ δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K), g δ = (δ, 1) := by
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_quotient_torsion_rayTowerField (p := p) (𝔣 := 𝔣)
  obtain ⟨g, hg, -⟩ := e.exists_continuousMulEquiv_prod_pi_padicInt_of_quotient
  exact ⟨g, hg⟩

/-- *The CM ray group is $`\Delta \times \mathbb{Z}_p^2`.* For an imaginary quadratic field
{lean}`K`, a prime {lean}`p` ($`p = 2` and $`p = 3` included) and a modulus {lean}`𝔣`,
$`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` is topologically isomorphic to
$`\Delta \times (\mathbb{Z}_p \times \mathbb{Z}_p)`, for its finite torsion subgroup $`\Delta`, by
an isomorphism that is the inclusion on $`\Delta`. The preimage of
$`\mathbb{Z}_p \times \mathbb{Z}_p` is a chosen complement $`\Gamma \cong \mathbb{Z}_p^2` of
$`\Delta`. -/
theorem exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    ∃ g : Gal(rayTowerField p 𝔣/K) ≃ₜ* CommGroup.torsion Gal(rayTowerField p 𝔣/K) ×
        (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]),
      ∀ δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K), g δ = (δ, 1) := by
  have := TauCeti.NumberField.Units.finite_units_of_isTotallyComplex hK
  have h := exists_continuousMulEquiv_torsion_prod_rayTowerField (p := p) (𝔣 := 𝔣)
  rw [hK] at h
  obtain ⟨g, hg⟩ := h
  -- Identify `ℤ_p ^ Fin 2` with `ℤ_p × ℤ_p`.
  let t : Multiplicative (Fin 2 → ℤ_[p]) ≃ₜ*
      Multiplicative ℤ_[p] × Multiplicative ℤ_[p] :=
    (ContinuousLinearEquiv.finTwoArrow ℤ_[p] ℤ_[p] |>.toContinuousAddEquiv.toMultiplicative.trans
      (ContinuousMulEquiv.prodMultiplicative ℤ_[p] ℤ_[p]))
  refine ⟨g.trans ((ContinuousMulEquiv.refl _).prodCongr t), fun δ ↦ ?_⟩
  simp [hg]

end PadicInt

end TauCeti.ClassFieldTheory
