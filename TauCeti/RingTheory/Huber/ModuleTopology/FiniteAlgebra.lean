/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.Basic
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Norm.Projective
public import TauCeti.Topology.Algebra.Ring.Subring
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Topology.Algebra.Algebra
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.RingTheory.Huber.Matrix
import TauCeti.RingTheory.Huber.RingOfDefinition
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite algebras over a Huber ring

Let $`A` be a Huber ring and $`B` a commutative $`A`-algebra that is finite as an $`A`-module, with
its natural topology ({name}`IsModuleTopology` for $`A` and $`B`). Then $`B` is a topological ring
({name}`IsModuleTopology.isTopologicalRing`), and this file shows that it is again a Huber ring, and
a Tate ring when $`A` is. No completeness, noetherian, flatness or separatedness hypothesis is
needed. This is how a finite étale algebra over a complete Tate ring becomes a Tate ring, the first
step in making it a Huber pair over $`(A, A^+)`.

Fix a pair of definition $`(A_0, I)` of $`A` and a finitely generated $`A_0`-submodule
$`M_0 \subseteq B` containing $`1` and spanning $`B` over $`A`. The submodules $`I^n \cdot M_0` are
a neighbourhood basis of $`0`
({name}`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero_idealOfDefinition_pow_smul`). The
_multiplier ring_ $`B_0 = \{b \in B \mid b M_0 \subseteq M_0\}` is a subring of $`B`
({name}`AddSubgroup.multiplierRing`), the underlying subring of the left order $`O_l(M_0)`, an
$`A_0`-subalgebra ({name}`Submodule.leftOrder`). Since $`M_0 \cdot M_0` is finitely generated, a
power $`I^j` carries it into $`M_0` ({name}`TauCeti.Huber.PairOfDefinition.exists_pow_smul_le`), so
$`I^j \cdot M_0 \subseteq B_0` ({name}`Submodule.smul_subset_leftOrder`) and $`B_0` is open. With
the extension $`J` of $`I` along the structure map $`A_0 \to O_l(M_0)`, one gets
$`I^{n + j} \cdot M_0 \subseteq J^n \subseteq I^n \cdot M_0`
({name}`Submodule.smul_subset_coe_map_pow`, {name}`Submodule.coe_map_pow_subset`), the second
inclusion because $`1 \in M_0` and $`B_0 M_0 \subseteq M_0`. So the topology of $`B_0` is the
$`J`-adic one and $`(B_0, J)` is a pair of definition of $`B`. When $`A` is Tate, the image of a
pseudouniformiser of $`A` is one of $`B`.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.exists_pairOfDefinition_isIntegral`: every pair of
  definition $`(A_0, I)` of $`A` gives a pair of definition of $`B` whose ring of definition
  contains the image of $`A_0` and is integral over $`A_0`.
* {forward}`TauCeti.Huber.IsHuberRing.of_isModuleTopology`: a finite algebra over a Huber ring, with
  its natural topology, is a Huber ring.
* {forward}`TauCeti.Huber.IsTateRing.of_isModuleTopology`: a finite algebra over a Tate ring, with
  its natural topology, is a Tate ring.
* {forward}`TauCeti.Huber.IsPowerBounded.algebraMap_of_isModuleTopology`: the structure map
  $`A \to B` preserves power-boundedness.
* {forward}`TauCeti.Huber.isOpen_integralClosure_map_algebraMap`: the integral closure in $`B` of
  the image of an open subring of $`A` is open.
* {forward}`TauCeti.Huber.IsBounded.image_projectiveNorm`,
  {forward}`TauCeti.Huber.IsPowerBounded.projectiveNorm`: over a topological ring, the norm of a
  finite projective, not necessarily commutative, algebra maps bounded sets to bounded sets and
  power-bounded elements to power-bounded elements.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), §2, before Lemma 2.3.
* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  §2.2, Lemma 2.2.12, and §2.4, Remark 2.4.2.
-/

public section

open Filter Topology Pointwise

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] {B : Type*}

section CommRing

variable [CommRing B] [Algebra A B]

namespace PairOfDefinition

/-! ### The pair of definition -/

variable [IsTopologicalRing A] [TopologicalSpace B] [IsModuleTopology A B] [Module.Finite A B]

/-- *Pairs of definition of a finite algebra.* For every pair of definition $`(A_0, I)` of
{lean}`A`, a finite {lean}`A`-algebra {lean}`B` with its natural topology has a pair of definition
$`(B_0, J)` whose ring of definition contains the image of $`A_0` and is integral over $`A_0`. It is
the multiplier ring of a finitely generated spanning lattice containing $`1`, with the extension of
$`I` to it. -/
theorem exists_pairOfDefinition_isIntegral (P : PairOfDefinition A) :
    ∃ Q : PairOfDefinition B,
      (∀ a ∈ P.ringOfDefinition, algebraMap A B a ∈ Q.ringOfDefinition) ∧
        ∀ b ∈ Q.ringOfDefinition, IsIntegral P.ringOfDefinition b := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  -- the lattice `M₀`: the `A₀`-span of `1` and a finite set spanning `B` over `A`
  set T : Set B := insert 1 (s : Set B)
  have hT : T.Finite := (s.finite_toSet.insert 1)
  set M₀ : Submodule P.ringOfDefinition B := Submodule.span P.ringOfDefinition T
  have h1 : (1 : B) ∈ M₀ := Submodule.subset_span (Set.mem_insert 1 _)
  have hspan : Submodule.span A (M₀ : Set B) = ⊤ := by
    rw [Submodule.span_span_of_tower, eq_top_iff, ← hs]
    exact Submodule.span_mono (Set.subset_insert 1 _)
  have hbasis := P.hasBasis_nhds_zero_idealOfDefinition_pow_smul (Submodule.fg_span hT) hspan
  -- a power of `I` carries `M₀ * M₀` into `M₀`, so `Iʲ • M₀ ⊆ B₀`
  have hfg : (M₀ * M₀).FG := by
    rw [Submodule.span_mul_span]
    exact Submodule.fg_span (hT.mul hT)
  obtain ⟨j, hj⟩ := P.exists_pow_smul_le M₀ hfg (by simp [hspan])
  -- `B₀` is the underlying subring of the left order `O_l(M₀)`
  set B₀ := M₀.leftOrder.toSubring
  have hjB₀ := Submodule.smul_subset_leftOrder hj
  set J : Ideal M₀.leftOrder := P.idealOfDefinition.map (algebraMap _ M₀.leftOrder)
  refine ⟨{ ringOfDefinition := B₀
            isOpen_ringOfDefinition := B₀.toAddSubgroup.isOpen_of_mem_nhds
              (mem_of_superset (hbasis.mem_of_mem (i := j) trivial) hjB₀)
            idealOfDefinition := J
            fg_idealOfDefinition := P.fg_idealOfDefinition.map _
            isAdic_idealOfDefinition := isAdic_iff.mpr ⟨fun n ↦ ?_, fun U hU ↦ ?_⟩ },
    fun a ha ↦ M₀.leftOrder.algebraMap_mem ⟨a, ha⟩,
    fun b hb ↦ (Submodule.fg_span hT).isIntegral_of_mem_multiplierRing h1
      (by rwa [← Submodule.toSubring_leftOrder])⟩
  · -- `Jⁿ` contains the neighbourhood `I^(n + j) • M₀` of `0`
    refine (J ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hmem := continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (hbasis.mem_of_mem (i := n + j) trivial) (x := (0 : B₀))
    refine mem_of_superset hmem fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Submodule.smul_subset_coe_map_pow hjB₀ n hx
    rwa [← Subtype.ext hxy]
  · -- `Jⁿ` lies in `Iⁿ • M₀`, which lies in any given neighbourhood of `0` for large `n`
    rw [nhds_induced, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨n, -, hn⟩ := hbasis.mem_iff.mp hV
    exact ⟨n, fun x hx ↦ hVU (hn (Submodule.coe_map_pow_subset h1 _ n ⟨x, hx, rfl⟩))⟩

end PairOfDefinition

variable [IsTopologicalRing A] [TopologicalSpace B] [IsModuleTopology A B] [Module.Finite A B]

/-- *A finite algebra over a Huber ring is a Huber ring.* If {lean}`B` is a commutative
{lean}`A`-algebra, finite as an {lean}`A`-module and carrying its natural topology, then {lean}`B`
is a Huber ring. -/
theorem IsHuberRing.of_isModuleTopology [IsHuberRing A] :
    haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
    IsHuberRing B :=
  haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  ⟨IsHuberRing.nonempty_pairOfDefinition.elim fun P : PairOfDefinition A ↦
    let ⟨Q, _⟩ := P.exists_pairOfDefinition_isIntegral (B := B); ⟨Q⟩⟩

/-- *A finite algebra over a Tate ring is a Tate ring.* If {lean}`B` is a commutative
{lean}`A`-algebra, finite as an {lean}`A`-module and carrying its natural topology, then {lean}`B`
is a Tate ring; the image of a pseudouniformiser of {lean}`A` is a pseudouniformiser of {lean}`B`.
-/
theorem IsTateRing.of_isModuleTopology [IsTateRing A] :
    haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
    IsTateRing B :=
  haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  haveI : IsHuberRing B := IsHuberRing.of_isModuleTopology (A := A)
  IsTateRing.of_continuous (A := A) (φ := algebraMap A B) (continuous_algebraMap A B)

/-! ### Power-bounded and integral elements -/

/-- *The structure map of a finite algebra preserves power-boundedness.* A power-bounded {lean}`a`
lies in a ring of definition $`A_0` of {lean}`A`, and {lean}`algebraMap A B` carries $`A_0` into a
ring of definition of {lean}`B`. -/
theorem IsPowerBounded.algebraMap_of_isModuleTopology [IsHuberRing A] {a : A}
    (ha : IsPowerBounded a) : IsPowerBounded (algebraMap A B a) := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  have : IsHuberRing B := IsHuberRing.of_isModuleTopology (A := A)
  obtain ⟨P, haP⟩ := isPowerBounded_iff_exists_mem_ringOfDefinition.mp ha
  obtain ⟨Q, hQ, -⟩ := P.exists_pairOfDefinition_isIntegral (B := B)
  exact isPowerBounded_iff_exists_mem_ringOfDefinition.mpr ⟨Q, hQ a haP⟩

/-- *The integral closure of the image of an open subring is open.* If {lean}`C` is an open subring
of a Huber ring {lean}`A`, the integral closure of its image in a finite {lean}`A`-algebra {lean}`B`
with its natural topology is open: it contains a ring of definition of {lean}`B` that is integral
over a ring of definition $`A_0 \subseteq C` of {lean}`A`. -/
theorem isOpen_integralClosure_map_algebraMap [IsHuberRing A] {C : Subring A}
    (hC : IsOpen (C : Set A)) :
    IsOpen ((integralClosure (C.map (algebraMap A B)) B).toSubring : Set B) := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le hC
  obtain ⟨Q, -, hQ⟩ := P.exists_pairOfDefinition_isIntegral (B := B)
  refine AddSubgroup.isOpen_mono (H₁ := Q.ringOfDefinition.toAddSubgroup)
    (H₂ := (integralClosure (C.map (algebraMap A B)) B).toSubring.toAddSubgroup)
    (fun b hb ↦ ?_) Q.isOpen_ringOfDefinition
  -- `b` is integral over `A₀`, hence over the image of `C ⊇ A₀`
  let φ : P.ringOfDefinition →+* C.map (algebraMap A B) :=
    ((algebraMap A B).comp P.ringOfDefinition.subtype).codRestrict _
      fun a ↦ Subring.mem_map.mpr ⟨a, hP a.property, rfl⟩
  exact (hQ b hb).map_of_comp_eq φ (RingHom.id B) (RingHom.ext fun _ ↦ rfl)

end CommRing

section Norm

variable [Ring B] [Algebra A B]

/-- *Norms of a bounded set form a bounded set.* For a finite projective, not necessarily
commutative, algebra {lean}`B` over a topological ring {lean}`A`, with its natural topology, the
norms $`N_{B/A}(b)` of the elements $`b` of a bounded subset of {lean}`B` form a bounded subset of
{lean}`A`. -/
theorem IsBounded.image_projectiveNorm [IsTopologicalRing A]
    [TopologicalSpace B] [IsModuleTopology A B] [Module.Finite A B] [Module.Projective A B]
    {S : Set B} (hS : IsBounded S) : IsBounded (Algebra.projectiveNorm A '' S) := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A B
  -- the coordinates of a bounded subset of `B` form a bounded subset of `A`
  have hcoord (ℓ : B →ₗ[A] A) {S : Set B} (hS : IsBounded S) : IsBounded (ℓ '' S) :=
    isModuleBounded_self_iff.mp ((hS.isModuleBounded (continuous_algebraMap A B).continuousAt).image
      (IsModuleTopology.continuous_of_linearMap ℓ).continuousAt)
  -- `N_{B/A}(c)` is the determinant of `σ ∘ (c ·) ∘ π + (1 - σ ∘ π)` on `Aⁿ`, whose matrix
  -- entries lie in the bounded set `T` for `c ∈ S`
  set T : Set A := ⋃ i, ⋃ k, ({((1 - σ ∘ₗ π) (Pi.single k 1) : Fin n → A) i} +
    (LinearMap.proj i ∘ₗ σ) '' (S * {π (Pi.single k 1)}))
  have hT : IsBounded T := isBounded_iUnion fun i ↦ isBounded_iUnion fun k ↦
    (isBounded_singleton _).add (hcoord _ (hS.mul (isBounded_singleton _)))
  refine (isBounded_image_det (n := Fin n) hT).subset ?_
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨LinearMap.toMatrix' (σ ∘ₗ Algebra.lmul A B c ∘ₗ π + (1 - σ ∘ₗ π)),
    fun i k ↦ ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
    refine ⟨_, rfl, _, ⟨c * π (Pi.single k 1), ⟨_, hc, _, rfl, rfl⟩, rfl⟩, ?_⟩
    simp [LinearMap.toMatrix'_apply, add_comm]
  · rw [LinearMap.det_toMatrix', ← LinearMap.projectiveDet_eq_det_of_comp_eq_id π σ h,
      ← Algebra.projectiveNorm_apply]

/-- *The norm of a power-bounded element is power-bounded.* For a finite projective, not necessarily
commutative, algebra {lean}`B` over a topological ring {lean}`A`, with its natural topology, the
norm $`N_{B/A}(b)` of a power-bounded $`b \in B` is power-bounded in {lean}`A`. -/
theorem IsPowerBounded.projectiveNorm [IsTopologicalRing A]
    [TopologicalSpace B] [IsModuleTopology A B] [Module.Finite A B] [Module.Projective A B]
    {b : B} (hb : IsPowerBounded b) : IsPowerBounded (Algebra.projectiveNorm A b) := by
  refine isPowerBounded_iff.mpr ((isPowerBounded_iff.mp hb).image_projectiveNorm.subset ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨b ^ j, ⟨j, rfl⟩, map_pow _ _ _⟩

end Norm

end TauCeti.Huber

end
