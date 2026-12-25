/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.NumberTheory.HeckeRing.Associativity

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.Algebra
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke ring of the positive parahoric monoid

Let $`O` be a commutative ring, $`L` a commutative $`O`-algebra into which $`O` embeds,
$`b : I \to \beta` a ranking of the indices into blocks, $`K` an ideal of $`O` in its Jacobson
radical and $`\varpi` the image in $`L` of an element $`\pi` of $`O`. Write
$`\mathcal{Q} \subseteq \operatorname{GL}_I(L)` for the image of the parahoric
$`\operatorname{blockCongruenceSubgroup}(b, \top, K)` of integral matrices that are block upper
triangular modulo $`K`, and $`\Delta = \operatorname{positiveParahoricMonoid}(b, K, \varpi)` for the
monoid of the double cosets $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` of the antitone block-central
cocharacters $`a`. When $`(\Delta, \mathcal{Q})` is a Hecke pair, its Hecke ring
$`\operatorname{HeckeRing}(\Delta, \mathcal{Q}, R)` has the basis elements
$`T_a = [\mathcal{Q} \nu_a(\varpi) \mathcal{Q}]` ({forward}`TauCeti.positiveParahoricHeckeElem`),
and this file proves

$`T_a \cdot T_{a'} = T_{a + a'}` ({forward}`TauCeti.positiveParahoricHeckeElem_mul`).

As the $`T_a` span the Hecke ring ({forward}`TauCeti.span_range_positiveParahoricHeckeElem`), the
Hecke ring is commutative ({forward}`TauCeti.mul_comm_heckeRing_positiveParahoricMonoid`). The pair
$`(\Delta, \mathcal{Q})` is a Hecke pair when every quotient of $`O` by a nonzero ideal is finite,
$`L` is the fraction field of $`O` and $`K \ne \bot`
({forward}`TauCeti.isHeckeTriple_positiveParahoricMonoid`), as for the valuation ring of a
nonarchimedean local field with $`K` its maximal ideal.

The double coset $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` is $`N_0 \nu_a(\varpi) \mathcal{Q}`, where
$`N_0` is the group of integral block upper unitriangular matrices
({name}`TauCeti.exists_map_mul_blockCocharacter_mul_map_eq`), and its left cosets
$`u \nu_a(\varpi) \mathcal{Q}`, $`u \in N_0`, are indexed by
$`N_0 / \nu_a(\varpi) N_0 \nu_a(\varpi)^{-1}`. The product
$`u \nu_a(\varpi) u' \nu_{a'}(\varpi) \mathcal{Q} = u (\nu_a(\varpi) u' \nu_a(\varpi)^{-1}) \nu_{a + a'}(\varpi) \mathcal{Q}`
therefore determines the coset $`u \nu_a(\varpi) \mathcal{Q}` of its first factor
({forward}`TauCeti.mk_eq_mk_of_mk_mul_eq_mk_of_mem_doubleCoset_blockCocharacter`), which is the
statement that $`T_{a + a'}` occurs in $`T_a \cdot T_{a'}` with multiplicity one
({forward}`TauCeti.doubleCosetMultiplicity_le_one_of_mem_doubleCoset_blockCocharacter`). That no
other double coset occurs is the monoid property
{name}`TauCeti.exists_blockCocharacter_mul_map_mul_blockCocharacter`.

In the setting of Caraiani–Newton, $`O` is the valuation ring of the completion of the totally real
field at a place above $`p` that splits in the CM field, $`K = (\varpi)`, and the ranking $`b`
describes the blocks of a standard parabolic $`Q` of $`\operatorname{GL}_{2n}` contained in the
Siegel parabolic. Then $`\mathcal{Q}` is their parahoric of type $`Q` and $`\Delta` their monoid
written $`\Delta^Q` with a tilde. The identity $`T_a \cdot T_{a'} = T_{a + a'}` and the
commutativity of the Hecke ring are the content of part (3) of their Lemma 2.1.15 on the side of
$`(\Delta, \mathcal{Q})`; its comparison with the Hecke ring of the Levi factor of $`Q` is not
formalized here.

## Main definitions

* $`\operatorname{positiveParahoricHeckeElem}(R, \varpi, ha)`: the basis element
  $`T_a = [\mathcal{Q} \nu_a(\varpi) \mathcal{Q}]` of the Hecke ring of $`(\Delta, \mathcal{Q})`
  with coefficients in $`R`.

## Main results

* {forward}`TauCeti.isHeckeTriple_positiveParahoricMonoid`: $`(\Delta, \mathcal{Q})` is a Hecke pair
  when $`O` has finite quotients, $`L` is its fraction field and $`K \ne \bot`.
* {forward}`TauCeti.doubleCoset_blockCocharacter_mul_subset`:
  $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q} \cdot \mathcal{Q} \nu_{a'}(\varpi) \mathcal{Q}` lies in
  $`\mathcal{Q} \nu_{a + a'}(\varpi) \mathcal{Q}`.
* {forward}`TauCeti.mk_eq_mk_of_mk_mul_eq_mk_of_mem_doubleCoset_blockCocharacter`: for
  $`y, y' \in \mathcal{Q} \nu_a(\varpi) \mathcal{Q}` and
  $`z, z' \in \mathcal{Q} \nu_{a'}(\varpi) \mathcal{Q}`, $`y z \mathcal{Q} = y' z' \mathcal{Q}`
  implies $`y \mathcal{Q} = y' \mathcal{Q}`.
* {forward}`TauCeti.exists_antitone_eq_mk_blockCocharacter`: every double coset of $`\Delta` is
  $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` for some antitone $`a`.
* {forward}`TauCeti.positiveParahoricHeckeElem_mul`: $`T_a \cdot T_{a'} = T_{a + a'}`.
* {forward}`TauCeti.positiveParahoricHeckeElem_zero`: $`T_0 = 1`.
* {forward}`TauCeti.span_range_positiveParahoricHeckeElem`: the $`T_a` span the Hecke ring.
* {forward}`TauCeti.mul_comm_heckeRing_positiveParahoricMonoid`: the Hecke ring is commutative.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 and Lemma 2.1.15 (the monoid $`\Delta^Q` and its Hecke algebra).
* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995), §1.4, for the decomposition of the double cosets of positive
  elements into left cosets.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1, for the Hecke ring of a Hecke pair.
-/

public section

open Matrix DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {O I β : Type*} [CommRing O] [Fintype I] [DecidableEq I] [LinearOrder β] {b : I → β}
  {K : Ideal O}

/-! ### The Hecke pair -/

section HeckePair

/-- *The positive parahoric monoid and the parahoric form a Hecke pair* when every quotient of
{lean}`O` by a nonzero ideal is finite, {lean}`L` is the fraction field of {lean}`O` and
$`K \ne \bot`: the parahoric $`\mathcal{Q}` is commensurable with $`\operatorname{GL}_I(O)`, which
every element of $`\operatorname{GL}_I(L)` commensurates. -/
theorem isHeckeTriple_positiveParahoricMonoid {L : Type*} [Field L] [Algebra O L]
    [IsFractionRing O L] [Ring.HasFiniteQuotients O]
    (hK : K ≠ ⊥) (ϖ : Lˣ) :
    IsHeckeTriple (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) := by
  have : Finite (O ⧸ K ⊓ ⊤) := by
    rw [inf_top_eq]
    exact Ring.HasFiniteQuotients.finiteQuotient hK
  refine .of_diagonal (fun _ ⟨q, hq, hqg⟩ ↦ hqg ▸ map_mem_positiveParahoricMonoid hq ϖ) ?_
  -- `𝒬` is commensurable with `GL_I(O) = ⊤.map f`, whose commensurator is everything.
  have hc : Subgroup.Commensurable
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      (HeckeRing.GLn.integralGL O L I) := by
    rw [HeckeRing.GLn.integralGL, MonoidHom.range_eq_map,
      Subgroup.Commensurable.map_injective_iff
        (GeneralLinearGroup.map_injective (IsFractionRing.injective O L)),
      Subgroup.Commensurable.top_right_iff]
    infer_instance
  rw [Subgroup.Commensurable.eq hc, HeckeRing.GLn.commensurator_integralGL_eq_top]
  exact fun _ _ ↦ Subgroup.mem_top _

end HeckePair

/-! ### Left cosets in the double cosets of positive cocharacters -/

section Cosets

variable {L : Type*} [CommRing L] [Algebra O L] {π : O} {ϖ : Lˣ} {a a' : β → ℤ}

/-- The product of the double cosets of positive cocharacters {lean}`a` and {lean}`a'` lies in the
double coset of $`a + a'`, if {lean}`K` lies in the Jacobson radical and {lean}`ϖ` is the image of
$`\pi \in O`. This is the monoid property
{name}`TauCeti.exists_blockCocharacter_mul_map_mul_blockCocharacter` for sets. -/
theorem doubleCoset_blockCocharacter_mul_subset (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) (ha : Antitone a) (ha' : Antitone a') :
    doubleCoset (blockCocharacter b ϖ a)
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) *
      doubleCoset (blockCocharacter b ϖ a')
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) ⊆
      doubleCoset (blockCocharacter b ϖ (a + a'))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) := by
  rintro _ ⟨y, hy, z, hz, rfl⟩
  obtain ⟨_, ⟨q₁, hq₁, rfl⟩, _, ⟨q₂, hq₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hy
  obtain ⟨_, ⟨q₃, hq₃, rfl⟩, _, ⟨q₄, hq₄, rfl⟩, rfl⟩ := mem_doubleCoset.mp hz
  obtain ⟨p₁, hp₁, p₂, hp₂, h⟩ :=
    exists_blockCocharacter_mul_map_mul_blockCocharacter hK hπ (mul_mem hq₂ hq₃) ha ha'
  refine mem_doubleCoset.mpr ⟨_, ⟨q₁ * p₁, mul_mem hq₁ hp₁, rfl⟩, _,
    ⟨p₂ * q₄, mul_mem hp₂ hq₄, rfl⟩, ?_⟩
  rw [map_mul] at h
  calc _ = GeneralLinearGroup.map (algebraMap O L) q₁ * (blockCocharacter b ϖ a *
        (GeneralLinearGroup.map (algebraMap O L) q₂ * GeneralLinearGroup.map (algebraMap O L) q₃) *
          blockCocharacter b ϖ a') * GeneralLinearGroup.map (algebraMap O L) q₄ := by group
    _ = _ := by rw [h, map_mul, map_mul]; group

/-- An element of $`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` is $`u \nu_a(\varpi) q` with $`u`
integral block upper unitriangular and $`q \in \mathcal{Q}`, and its product with an element of
$`\mathcal{Q} \nu_{a'}(\varpi) \mathcal{Q}` is $`u \nu_a(\varpi) w \nu_{a'}(\varpi) r` with $`w`
integral block upper unitriangular and $`r \in \mathcal{Q}`. -/
private theorem exists_eq_mul_of_mem_doubleCoset (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) (ha : Antitone a) (ha' : Antitone a') {y z : GL I L}
    (hy : y ∈ doubleCoset (blockCocharacter b ϖ a)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (hz : z ∈ doubleCoset (blockCocharacter b ϖ a')
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ u ∈ unitriangularSubgroup b O, ∃ q ∈ blockCongruenceSubgroup b ⊤ K,
      ∃ w ∈ unitriangularSubgroup b O, ∃ r ∈ blockCongruenceSubgroup b ⊤ K,
        y = GeneralLinearGroup.map (algebraMap O L) u * blockCocharacter b ϖ a *
            GeneralLinearGroup.map (algebraMap O L) q ∧
          y * z = GeneralLinearGroup.map (algebraMap O L) u * blockCocharacter b ϖ a *
            GeneralLinearGroup.map (algebraMap O L) w * blockCocharacter b ϖ a' *
              GeneralLinearGroup.map (algebraMap O L) r := by
  obtain ⟨_, ⟨q₁, hq₁, rfl⟩, _, ⟨q₂, hq₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hy
  obtain ⟨_, ⟨q₃, hq₃, rfl⟩, _, ⟨q₄, hq₄, rfl⟩, rfl⟩ := mem_doubleCoset.mp hz
  obtain ⟨u, hu, q, hq, hy⟩ := exists_map_mul_blockCocharacter_mul_map_eq hK hπ hq₁ hq₂ ha
  obtain ⟨w, hw, r, hr, hz⟩ :=
    exists_map_mul_blockCocharacter_mul_map_eq (L := L) hK hπ (mul_mem hq hq₃) hq₄ ha'
  refine ⟨u, hu, q, hq, w, hw, r, hr, hy, ?_⟩
  rw [map_mul] at hz
  calc _ = GeneralLinearGroup.map (algebraMap O L) u * blockCocharacter b ϖ a *
        (GeneralLinearGroup.map (algebraMap O L) q * GeneralLinearGroup.map (algebraMap O L) q₃ *
          blockCocharacter b ϖ a' * GeneralLinearGroup.map (algebraMap O L) q₄) := by rw [hy]; group
    _ = _ := by rw [hz]; group

/-- If {lean}`x` is block upper unitriangular over {lean}`L`, {lean}`a` is antitone and
$`\nu_a(\varpi)^{-1} x \nu_a(\varpi) \in \mathcal{Q}`, then {lean}`x` is integral. -/
private theorem mem_map_of_inv_blockCocharacter_mul_mul_mem
    (hO : Function.Injective (algebraMap O L)) (hπ : algebraMap O L π = ϖ) (ha : Antitone a)
    {x : GL I L} (hx : x ∈ unitriangularSubgroup b L)
    (h : (blockCocharacter b ϖ a)⁻¹ * x * blockCocharacter b ϖ a ∈
      (blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) :
    x ∈ (unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)) := by
  obtain ⟨q, -, hq⟩ := h
  have hqU : q ∈ unitriangularSubgroup b O := by
    rw [← comap_generalLinearGroupMap_unitriangularSubgroup b hO, Subgroup.mem_comap, hq]
    exact conj_mem_unitriangularSubgroup
      (leviSubgroup_le_blockTriangularGroup (blockCocharacter_mem_leviSubgroup _ _)) hx
  obtain ⟨u, hu, hueq⟩ := blockCocharacter_mul_map_mul_inv_mem hπ ha hqU
  refine ⟨u, hu, ?_⟩
  rw [hueq, hq]
  group

/-- *The coset of a product determines the coset of the first factor.* Let {lean}`K` lie in the
Jacobson radical, {lean}`O` embed in {lean}`L`, {lean}`ϖ` be the image of $`\pi \in O` and
{lean}`a`, {lean}`a'` be antitone. If $`y, y' \in \mathcal{Q} \nu_a(\varpi) \mathcal{Q}` and
$`z, z' \in \mathcal{Q} \nu_{a'}(\varpi) \mathcal{Q}` satisfy
$`y z \mathcal{Q} = y' z' \mathcal{Q}`, then $`y \mathcal{Q} = y' \mathcal{Q}`. -/
theorem mk_eq_mk_of_mk_mul_eq_mk_of_mem_doubleCoset_blockCocharacter
    (hK : K ≤ Ring.jacobson O)
    (hO : Function.Injective (algebraMap O L)) (hπ : algebraMap O L π = ϖ) (ha : Antitone a)
    (ha' : Antitone a') {y y' z z' : GL I L}
    (hy : y ∈ doubleCoset (blockCocharacter b ϖ a)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (hy' : y' ∈ doubleCoset (blockCocharacter b ϖ a)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (hz : z ∈ doubleCoset (blockCocharacter b ϖ a')
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (hz' : z' ∈ doubleCoset (blockCocharacter b ϖ a')
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (h : ((y * z : GL I L) : GL I L ⧸
        (blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) =
      ((y' * z' : GL I L) : GL I L ⧸
        (blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    (y : GL I L ⧸ (blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) =
      y' := by
  obtain ⟨u, hu, q, hq, w, hw, r, hr, rfl, hyz⟩ :=
    exists_eq_mul_of_mem_doubleCoset hK hπ ha ha' hy hz
  obtain ⟨u', hu', q', hq', w', hw', r', hr', rfl, hyz'⟩ :=
    exists_eq_mul_of_mem_doubleCoset hK hπ ha ha' hy' hz'
  rw [QuotientGroup.eq, hyz, hyz'] at h
  rw [QuotientGroup.eq]
  set f := GeneralLinearGroup.map (n := I) (algebraMap O L) with hf
  set Q := (blockCongruenceSubgroup b ⊤ K).map f
  set ν := blockCocharacter b ϖ a
  set ν' := blockCocharacter b ϖ a'
  have hQ {q : GL I O} (hq : q ∈ blockCongruenceSubgroup b ⊤ K) : f q ∈ Q := ⟨q, hq, rfl⟩
  have hNQ {u : GL I O} (hu : u ∈ unitriangularSubgroup b O) : f u ∈ Q :=
    hQ (blockTriangularGroup_le_blockCongruenceSubgroup
      (unitriangularSubgroup_le_blockTriangularGroup b hu))
  have hNL {u : GL I O} (hu : u ∈ unitriangularSubgroup b O) : f u ∈ unitriangularSubgroup b L := by
    rwa [← Subgroup.mem_comap, comap_generalLinearGroupMap_unitriangularSubgroup b hO]
  -- `x = ν⁻¹ u⁻¹ u' ν` is block upper unitriangular, and so is `w⁻¹ x w'`.
  set x := ν⁻¹ * (f u⁻¹ * f u') * ν
  have hx : x ∈ unitriangularSubgroup b L := conj_mem_unitriangularSubgroup
    (leviSubgroup_le_blockTriangularGroup (blockCocharacter_mem_leviSubgroup _ _))
    (mul_mem (hNL (inv_mem hu)) (hNL hu'))
  have hx' : f w⁻¹ * x * f w' ∈ unitriangularSubgroup b L :=
    mul_mem (mul_mem (hNL (inv_mem hw)) hx) (hNL hw')
  -- The hypothesis says `ν'⁻¹ (w⁻¹ x w') ν' ∈ 𝒬`, so `w⁻¹ x w'` is integral, and then so is `x`.
  have h' : ν'⁻¹ * (f w⁻¹ * x * f w') * ν' ∈ Q := by
    have := mul_mem (mul_mem (hQ hr) h) (hQ (inv_mem hr'))
    convert this using 1
    simp only [x, map_inv]
    group
  obtain ⟨m, hm, hmeq⟩ := mem_map_of_inv_blockCocharacter_mul_mul_mem hO hπ ha' hx' h'
  rw [← hf] at hmeq
  have hxQ : x ∈ Q := by
    have := mul_mem (mul_mem (hNQ hw) (hNQ hm)) (hNQ (inv_mem hw'))
    convert this using 1
    simp only [hmeq, map_inv]
    group
  have := mul_mem (mul_mem (hQ (inv_mem hq)) hxQ) (hQ hq')
  convert this using 1
  simp only [x, map_inv]
  group

/-- *Multiplicity one.* If {lean}`K` lies in the Jacobson radical, {lean}`O` embeds in {lean}`L`,
{lean}`ϖ` is the image of $`\pi \in O` and {lean}`a`, {lean}`a'` are antitone, then for
$`g \in \mathcal{Q} \nu_a(\varpi) \mathcal{Q}` and $`h \in \mathcal{Q} \nu_{a'}(\varpi) \mathcal{Q}`
no left coset $`d \mathcal{Q}` arises from more than one pair of left cosets of the decompositions
of $`\mathcal{Q} g \mathcal{Q}` and $`\mathcal{Q} h \mathcal{Q}`: Shimura's multiplicity of
{lean}`d` in the product is at most one. -/
theorem doubleCosetMultiplicity_le_one_of_mem_doubleCoset_blockCocharacter
    (hK : K ≤ Ring.jacobson O)
    (hO : Function.Injective (algebraMap O L)) (hπ : algebraMap O L π = ϖ) (ha : Antitone a)
    (ha' : Antitone a') {g h : GL I L}
    (hg : g ∈ doubleCoset (blockCocharacter b ϖ a)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (hh : h ∈ doubleCoset (blockCocharacter b ϖ a')
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (d : GL I L) :
    multiplicity ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) g h d ≤
      1 := by
  set Q := (blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (n := I) (algebraMap O L))
  rw [multiplicity_def]
  have : Subsingleton {p : DecompQuotient Q Q g × DecompQuotient Q Q h |
      ((p.1.out : GL I L) * g * ((p.2.out : GL I L) * h) : GL I L ⧸ Q) = (d : GL I L ⧸ Q)} := by
    constructor
    rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂
    obtain rfl : i₁ = i₂ := mk_out_mul_injective _ _ g <|
      mk_eq_mk_of_mk_mul_eq_mk_of_mem_doubleCoset_blockCocharacter hK hO hπ ha ha'
        ((mul_mem_doubleCoset_iff i₁.out.property).mpr hg)
        ((mul_mem_doubleCoset_iff i₂.out.property).mpr hg)
        ((mul_mem_doubleCoset_iff j₁.out.property).mpr hh)
        ((mul_mem_doubleCoset_iff j₂.out.property).mpr hh) (hp₁.trans hp₂.symm)
    obtain rfl := snd_eq_of_fst_eq hp₁ hp₂
    rfl
  exact Finite.card_le_one_iff_subsingleton.mpr this

/-- If $`g = q_1 \nu_a(\varpi) q_2` with $`q_1, q_2 \in \mathcal{Q}`, the double coset
$`\mathcal{Q} g \mathcal{Q}` of $`\Delta` is that of $`\nu_a(\varpi)`. -/
theorem mk_blockCocharacter_eq_mk_of_map_mul_mul_map_eq (ha : Antitone a)
    {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O}
    (hq₁ : q₁ ∈ blockCongruenceSubgroup b ⊤ K) (hq₂ : q₂ ∈ blockCongruenceSubgroup b ⊤ K)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    HeckeCoset.mk ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      HeckeCoset.mk _ _ g := by
  refine (HeckeCoset.mk_eq_mk_of_mem ?_).symm
  exact mem_doubleCoset.mpr
    ⟨_, Subgroup.mem_map_of_mem _ hq₁, _, Subgroup.mem_map_of_mem _ hq₂, hg.symm⟩

/-- *Representatives of the double cosets of $`\Delta`.* If {lean}`K` lies in the Jacobson radical
and {lean}`ϖ` is the image of $`\pi \in O`, every double coset of $`\Delta` is
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` for some antitone $`a`. -/
theorem exists_antitone_eq_mk_blockCocharacter (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ)
    (D : HeckeCoset (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ a : β → ℤ, ∃ ha : Antitone a,
      D = HeckeCoset.mk _ _
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, a, ha, hg⟩ :=
    (mem_positiveParahoricMonoid_iff hK hπ).mp D.rep.property
  exact ⟨a, ha, (HeckeCoset.mk_rep D).symm.trans
    (mk_blockCocharacter_eq_mk_of_map_mul_mul_map_eq ha hq₁ hq₂ hg).symm⟩

end Cosets

/-! ### The Hecke ring -/

section HeckeRing

variable {L : Type*} [CommRing L] [Algebra O L] (R : Type*) [Semiring R] {π : O} (ϖ : Lˣ)
  {a a' : β → ℤ}

variable (b K) in
/-- The basis element $`T_a = [\mathcal{Q} \nu_a(\varpi) \mathcal{Q}]` of the Hecke ring of the
positive parahoric monoid $`\Delta` and the parahoric $`\mathcal{Q}`, with coefficients in
{lean}`R`, for an antitone cocharacter {lean}`a`. -/
noncomputable def positiveParahoricHeckeElem (ha : Antitone a) :
    HeckeRing (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R :=
  HeckeCosetModule.single R
    (HeckeCoset.mk _ _ ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩)
    1

/-- Unfolds {name}`TauCeti.positiveParahoricHeckeElem` to the basis element of the double coset of
$`\nu_a(\varpi)`. -/
theorem positiveParahoricHeckeElem_def (ha : Antitone a) :
    positiveParahoricHeckeElem b K R ϖ ha = HeckeCosetModule.single R
      (HeckeCoset.mk _ _
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩) 1 :=
  (rfl)

/-- $`T_a` depends only on the exponents $`a \circ b` of the rows. -/
theorem positiveParahoricHeckeElem_congr (ha : Antitone a) (ha' : Antitone a')
    (h : a ∘ b = a' ∘ b) :
    positiveParahoricHeckeElem b K R ϖ ha = positiveParahoricHeckeElem b K R ϖ ha' := by
  rw [positiveParahoricHeckeElem_def, positiveParahoricHeckeElem_def]
  congr 1
  exact HeckeCoset.mk_congr_val (blockCocharacter_congr ϖ h)

/-- $`T_0` is the identity of the Hecke ring. -/
@[simp]
theorem positiveParahoricHeckeElem_zero :
    positiveParahoricHeckeElem b K R ϖ (antitone_const : Antitone fun _ : β ↦ (0 : ℤ)) = 1 := by
  rw [positiveParahoricHeckeElem_def, HeckeCosetModule.one_def, HeckeCoset.one_def]
  congr 1
  exact HeckeCoset.mk_congr_val (by simp)

/-- *The Hecke ring is multiplicative in the cocharacter.* If {lean}`K` lies in the Jacobson
radical, {lean}`O` embeds in {lean}`L` and {lean}`ϖ` is the image of $`\pi \in O`, then
$`T_a \cdot T_{a'} = T_{a + a'}` for antitone {lean}`a` and {lean}`a'`, in the Hecke ring of the
Hecke pair $`(\Delta, \mathcal{Q})`. -/
theorem positiveParahoricHeckeElem_mul
    [IsHeckeTriple (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))]
    (hK : K ≤ Ring.jacobson O) (hO : Function.Injective (algebraMap O L))
    (hπ : algebraMap O L π = ϖ) (ha : Antitone a) (ha' : Antitone a') :
    positiveParahoricHeckeElem b K R ϖ ha * positiveParahoricHeckeElem b K R ϖ ha' =
      positiveParahoricHeckeElem b K R ϖ (a := a + a') (ha.add ha') := by
  rw [positiveParahoricHeckeElem_def, positiveParahoricHeckeElem_def,
    positiveParahoricHeckeElem_def, HeckeCosetModule.mul_def]
  refine HeckeCosetModule.mul_single_single_of_mulMap_eq R _ _ _ (fun p ↦ ?_) ?_
  · refine HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset ?_ p
    simp only [HeckeCoset.doubleCoset_rep_mk]
    exact doubleCoset_blockCocharacter_mul_subset hK hπ ha ha'
  · exact doubleCosetMultiplicity_le_one_of_mem_doubleCoset_blockCocharacter hK hO hπ ha ha'
      (HeckeCoset.rep_mk_mem_doubleCoset
        (⟨_, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ : positiveParahoricMonoid b K ϖ))
      (HeckeCoset.rep_mk_mem_doubleCoset
        (⟨_, blockCocharacter_mem_positiveParahoricMonoid ϖ ha'⟩ : positiveParahoricMonoid b K ϖ))
      _

/-- *The $`T_a` span the Hecke ring.* If {lean}`K` lies in the Jacobson radical and {lean}`ϖ` is the
image of $`\pi \in O`, every element of the Hecke ring of $`(\Delta, \mathcal{Q})` is a linear
combination of the basis elements $`T_a` with $`a` antitone. -/
theorem span_range_positiveParahoricHeckeElem (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) :
    Submodule.span R
        (Set.range fun a : {a : β → ℤ // Antitone a} ↦
          positiveParahoricHeckeElem b K R ϖ a.property) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro F
  rw [← HeckeCosetModule.sum_single R F]
  refine Submodule.finsuppSum_mem _ _ _ _ fun D _ ↦ ?_
  obtain ⟨a, ha, rfl⟩ := exists_antitone_eq_mk_blockCocharacter hK hπ D
  rw [← HeckeCosetModule.smul_single_one, ← positiveParahoricHeckeElem_def R ϖ ha]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)

/-- *The Hecke ring of the positive parahoric monoid is commutative*, if {lean}`K` lies in the
Jacobson radical, {lean}`O` embeds in {lean}`L` and {lean}`ϖ` is the image of $`\pi \in O`: by
{name}`TauCeti.positiveParahoricHeckeElem_mul`, the basis elements $`T_a` multiply like the antitone
cocharacters $`a` add. -/
theorem mul_comm_heckeRing_positiveParahoricMonoid (R : Type*) [CommSemiring R]
    [IsHeckeTriple (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))]
    (hK : K ≤ Ring.jacobson O) (hO : Function.Injective (algebraMap O L))
    (hπ : algebraMap O L π = ϖ)
    (x y : HeckeRing (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R) :
    x * y = y * x := by
  have hT (a a' : {a : β → ℤ // Antitone a}) :
      Commute (positiveParahoricHeckeElem b K R ϖ a.property)
        (positiveParahoricHeckeElem b K R ϖ a'.property) := by
    rw [Commute, SemiconjBy, positiveParahoricHeckeElem_mul R ϖ hK hO hπ,
      positiveParahoricHeckeElem_mul R ϖ hK hO hπ]
    refine positiveParahoricHeckeElem_congr R ϖ _ _ ?_
    rw [add_comm a.val]
  have hspan := span_range_positiveParahoricHeckeElem (b := b) (K := K) R ϖ hK hπ
  refine (Commute.span_left (R := R) (fun _ hu ↦ ?_) x (hspan ▸ Submodule.mem_top)).eq
  refine Commute.span_right (R := R) (fun _ hv ↦ ?_) y (hspan ▸ Submodule.mem_top)
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨a', rfl⟩ := hv
  exact hT a a'

end HeckeRing

end TauCeti
