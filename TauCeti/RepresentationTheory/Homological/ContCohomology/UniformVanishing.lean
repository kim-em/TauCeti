/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.ContinuousZModDual
public import TauCeti.Topology.Algebra.Group.Profinite.MazurFiniteness
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform vanishing of cocycles of bounded exponent

Let $`G` be a topological group, $`U` an open subgroup of finite index and $`m \ne 0`, and suppose
that $`U` has only finitely many continuous homomorphisms to $`\mathbb{Z}/m`. Then there is *one*
open normal subgroup $`N \le U` of $`G` on which every continuous $`1`-cocycle of $`G` vanishes, for
every discrete $`G`-module $`B` killed by $`m` on which $`U` acts trivially. Such a cocycle is then
constant on the cosets $`g N`, so it is determined by a function on the finite group $`G / N`. The
point is that $`N` depends on $`U` and $`m` only, not on $`B` or on the cocycle.

For a profinite group every open subgroup has finite index, and the finiteness hypothesis holds for
every open $`U` under Mazur's condition $`\Phi_m` ({name}`TauCeti.MazurFiniteness`). For the Galois
group $`G_{K,S}` of a number field $`K` unramified outside a finite set $`S` it is a consequence of
Hermite's theorem; see
{module -checked}`TauCeti.NumberTheory.NumberField.RestrictedRamification.UniformVanishing`.

The proof: a cocycle $`f` restricts to a continuous homomorphism on $`U`, since $`U` acts trivially.
Let $`W` be the common kernel of the finitely many continuous homomorphisms $`U \to \mathbb{Z}/m`,
an open normal subgroup of $`U` ({name}`TauCeti.continuousZModDualKer`), and $`N \le W` an open
normal subgroup of $`G` ({name}`OpenNormalSubgroup.exists_le_map_subtype`). For $`g \in N` and any
homomorphism $`\varphi : B \to \mathbb{Z}/m`, $`\varphi \circ f` is a continuous homomorphism
$`U \to \mathbb{Z}/m`, so it vanishes at $`g`; as the homomorphisms to $`\mathbb{Z}/m` separate the
points of a group killed by $`m` ({name}`TauCeti.exists_addMonoidHom_zmod_apply_ne_zero`),
$`f(g) = 0`.

## Main results

* {forward}`TauCeti.exists_openNormalSubgroup_forall_apply_eq_zero`: one open normal subgroup
  $`N \le U` on which every continuous function $`G \to B`, additive on $`U`, with values in a
  discrete group killed by $`m`, vanishes.
* {forward}`TauCeti.ContCohomology.exists_openNormalSubgroup_forall_mem_Z1`: the same for continuous
  $`1`-cocycles with values in discrete $`G`-modules killed by $`m` on which $`U` acts trivially;
  each of them vanishes on $`N` and is constant on the cosets of $`N`.
* {forward}`TauCeti.MazurFiniteness.exists_openNormalSubgroup_forall_mem_Z1`: the same under Mazur's
  condition $`\Phi_m` on a profinite group, for every open subgroup $`U`.

## Provenance

The uniformity argument is adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file src/New/Congruences/Selmer/OneSystem.lean, declarations the
source's uniformity theorem (an open normal subgroup on which all such cocycles vanish) and its
auxiliary lemma that an element killed by every homomorphism to $`\mathbb{Z}/m` is zero. There it is
stated for $`\operatorname{Gal}(\Omega/E)` and cocycles unramified outside $`S`, with the finiteness
of the cocycles as input; here the finiteness of the continuous $`\mathbb{Z}/m`-dual of $`U` is the
only input.
-/

public section

namespace TauCeti

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous function $`G \to B` into a discrete group, additive on {lean}`U`, followed by a
homomorphism $`\varphi : B \to \mathbb{Z}/m`, as a continuous character of {lean}`U`. -/
private def toZModDual {U : Subgroup G} {m : ℕ} {B : Type v} [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] (φ : B →+ ZMod m) (f : G → B) (hf : Continuous f)
    (hadd : ∀ g ∈ U, ∀ h ∈ U, f (g * h) = f g + f h) : continuousZModDual m U :=
  Additive.ofMul
    { toFun u := Multiplicative.ofAdd (φ (f u))
      map_one' := by
        have h := hadd 1 U.one_mem 1 U.one_mem
        rw [mul_one, left_eq_add] at h
        simp [h]
      map_mul' u w := by simp [hadd u u.property w w.property, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp
        ((continuous_of_discreteTopology (f := φ)).comp (hf.comp continuous_subtypeVal)) }

omit [IsTopologicalGroup G] in
/-- The character {lean}`toZModDual φ f` sends {lean}`u` to {lean}`φ (f u)`. -/
private theorem toZModDual_toMul_apply {U : Subgroup G} {m : ℕ} {B : Type v} [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] (φ : B →+ ZMod m) (f : G → B) (hf : Continuous f)
    (hadd : ∀ g ∈ U, ∀ h ∈ U, f (g * h) = f g + f h) (u : U) :
    (toZModDual φ f hf hadd).toMul u = Multiplicative.ofAdd (φ (f u)) :=
  rfl

/-- *Uniform vanishing of homomorphisms of bounded exponent.* Let {lean}`U` be an open subgroup of
finite index of {lean}`G` with only finitely many continuous homomorphisms to $`\mathbb{Z}/m`,
$`m \ne 0`. There is an open normal subgroup $`N \le U` of {lean}`G` such that every continuous
function $`f : G \to B` that is additive on {lean}`U`, with values in a discrete group $`B` killed
by {lean}`m`, vanishes on $`N`. -/
theorem exists_openNormalSubgroup_forall_apply_eq_zero {U : Subgroup G} (hU : IsOpen (U : Set G))
    [U.FiniteIndex] (m : ℕ) [NeZero m] [Finite (continuousZModDual m U)] :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ U ∧
      ∀ (B : Type v) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B],
        (∀ b : B, m • b = 0) → ∀ f : G → B, Continuous f →
          (∀ g ∈ U, ∀ h ∈ U, f (g * h) = f g + f h) → ∀ g ∈ N, f g = 0 := by
  obtain ⟨N, hN⟩ := OpenNormalSubgroup.exists_le_map_subtype hU (continuousZModDualKer m U)
  refine ⟨N, hN.trans (Subgroup.map_subtype_le _), fun B _ _ _ hB f hf hadd g hg ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 (hN hg)
  by_contra h
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_zmod_apply_ne_zero hB h
  -- `φ ∘ f` is a continuous character of `U`, so it vanishes on the common kernel
  have := mem_continuousZModDualKer_iff.1 hu (toZModDual φ f hf hadd)
  rw [toZModDual_toMul_apply, ofAdd_eq_one] at this
  exact hφ this

namespace ContCohomology

/-- *Uniform vanishing of cocycles of bounded exponent.* Let {lean}`U` be an open subgroup of finite
index of {lean}`G` with only finitely many continuous homomorphisms to $`\mathbb{Z}/m`, $`m \ne 0`.
There is one open normal subgroup $`N \le U` of {lean}`G` such that, for every discrete
{lean}`G`-module $`B` killed by {lean}`m` on which {lean}`U` acts trivially, every continuous
$`1`-cocycle $`f : G \to B` vanishes on $`N`, and so satisfies $`f(g \cdot n) = f(g)` for all
$`g : G` and $`n \in N`. -/
theorem exists_openNormalSubgroup_forall_mem_Z1 {U : Subgroup G} (hU : IsOpen (U : Set G))
    [U.FiniteIndex] (m : ℕ) [NeZero m] [Finite (continuousZModDual m U)] :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ U ∧
      ∀ (B : Type v) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
        [DistribMulAction G B], (∀ b : B, m • b = 0) → (∀ u ∈ U, ∀ b : B, u • b = b) →
          ∀ f ∈ Z1 G B, ∀ n ∈ N, f n = 0 ∧ ∀ g, f (g * n) = f g := by
  obtain ⟨N, hNU, hN⟩ := exists_openNormalSubgroup_forall_apply_eq_zero.{u, v} hU m
  refine ⟨N, hNU, fun B _ _ _ _ hB hU f hf n hn ↦ ?_⟩
  have hfn : f n = 0 := hN B hB f (mem_Z1_iff.1 hf).1
    (fun g hg h _ ↦ map_mul_of_smul_eq_self_of_mem_Z1 hf (hU g hg) h) n hn
  exact ⟨hfn, fun g ↦ apply_mul_eq_of_mem_Z1 hf g hfn⟩

end ContCohomology

/-- *Uniform vanishing of cocycles under Mazur's condition.* Let {lean}`G` be a compact group
satisfying $`\Phi_m` for some $`m \ne 0`: every open subgroup has finitely many continuous
homomorphisms to $`\mathbb{Z}/m`. For every open subgroup {lean}`U` there is one open normal
subgroup $`N \le U` on which every continuous $`1`-cocycle with values in a discrete
{lean}`G`-module killed by {lean}`m` and fixed by {lean}`U` vanishes; such a cocycle is constant on
the cosets of $`N`. -/
theorem MazurFiniteness.exists_openNormalSubgroup_forall_mem_Z1 [CompactSpace G] {m : ℕ}
    [NeZero m] (hG : MazurFiniteness m G) (U : OpenSubgroup G) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ U ∧
      ∀ (B : Type v) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
        [DistribMulAction G B], (∀ b : B, m • b = 0) → (∀ u ∈ U, ∀ b : B, u • b = b) →
          ∀ f ∈ ContCohomology.Z1 G B, ∀ n ∈ N, f n = 0 ∧ ∀ g, f (g * n) = f g :=
  have := mazurFiniteness_iff_forall_finite.1 hG U
  ContCohomology.exists_openNormalSubgroup_forall_mem_Z1 (U := U.toSubgroup) U.isOpen m

end TauCeti
