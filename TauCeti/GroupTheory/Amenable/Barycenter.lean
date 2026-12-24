/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TauCeti.Analysis.Convex.AffineOn
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.Topology.Algebra.Group.UCB.Orbit

import TauCeti.GroupTheory.Amenable.FixedPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Barycenters of orbits and Day's fixed point theorem

Let a topological group $`G` act on a compact convex subset $`K` of a real vector space $`E` with a
topology, with the action map $`G \times K \to K` jointly continuous. A function
$`a : K \to \mathbb{R}` is _affine_ when $`a(s \cdot y + t \cdot z) = s \cdot a(y) + t \cdot a(z)`
for all $`y, z \in K` and $`s, t \ge 0` with $`s + t = 1` ({name}`TauCeti.IsAffineOn`).

For a mean $`m` on {name}`TauCeti.UCB` G and a point $`x_0 \in K`, some point $`x \in K` is a
barycenter of the orbit of $`x_0` with respect to $`m`: every continuous affine
$`a : K \to \mathbb{R}` satisfies

```
m (g ↦ a (g • x₀)) = a x,
```

where $`g \mapsto a (g \cdot x_0)` is the orbit function {name}`TauCeti.UCB.compOrbitAlgHom` applied
to x₀ and a. For finitely many continuous affine $`a_1, \ldots, a_r`, the image of $`K` under
$`(a_1, \ldots, a_r)` is a compact convex subset of $`\mathbb{R}^r`. A point outside it is strictly
separated from it by a linear form $`\lambda`, and the continuous affine function
$`\sum_j \lambda_j a_j` then contradicts $`m (f) \ge \inf f`. Hence the conditions
$`a x = m (\ldots)` have the finite intersection property, and compactness of $`K` gives the
barycenter. Neither the group action nor $`E` needs to be affine or locally convex for this.

If moreover $`m` is left invariant and every $`h \in G` acts on $`K` by an affine map, then for
every continuous linear functional $`\varphi` on $`E`, applying the barycenter identity to
$`\varphi` and to the continuous affine function $`y \mapsto \varphi (h \cdot y)` gives
$`\varphi (h \cdot x) = \varphi x`. When continuous linear functionals separate the points of $`E`
({name}`SeparatingDual` ℝ E), as they do in every Hausdorff locally convex space, $`x` is therefore
fixed by $`G`. This is the forward implication of Day's fixed point theorem: an amenable topological
group acting jointly continuously by affine maps on a nonempty compact convex subset of a Hausdorff
locally convex space has a fixed point. Together with the reverse implication
{name}`TauCeti.Amenable.of_forall_exists_smul_eq`, which applies the fixed point property to the
action of $`G` on its own means, it gives Day's theorem as an equivalence.

## Main results

* {forward}`TauCeti.Mean.exists_forall_apply_compOrbitAlgHom_eq`: barycenters of orbits exist.
* {forward}`TauCeti.exists_forall_smul_eq_of_amenable`: the forward implication of Day's fixed point
  theorem.
* {forward}`TauCeti.amenable_iff_forall_exists_smul_eq`: Day's fixed point theorem, a topological
  group is amenable exactly when its jointly continuous affine actions on nonempty compact convex
  subsets of Hausdorff locally convex real spaces have fixed points.

## References

* M. M. Day, _Fixed-point theorems for compact convex sets_, Illinois J. Math. 5 (1961).
* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Appendix G.1.
-/

public section

noncomputable section

namespace TauCeti

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : Set E}

namespace Mean

/-- *Barycenters of orbits.* Let {lean}`G` act jointly continuously on a compact convex set
{lean}`K`. For a mean {lean}`m` on {lean}`UCB G` and a point $`x_0 \in K` there is a point
$`x \in K` such that every continuous affine function $`a : K \to \mathbb{R}` takes at $`x` the
value of {lean}`m` at the orbit function $`g \mapsto a (g \cdot x_0)`. -/
theorem exists_forall_apply_compOrbitAlgHom_eq [CompactSpace K] (hKc : Convex ℝ K)
    [MulAction G K] [ContinuousSMul G K] (m : Mean G) (x₀ : K) :
    ∃ x : K, ∀ a : C(K, ℝ),
      IsAffineOn hKc a → m (UCB.compOrbitAlgHom x₀ a) = a x := by
  classical
  let ι := {a : C(K, ℝ) // IsAffineOn hKc a}
  let S : ι → Set K := fun a => {x | m (UCB.compOrbitAlgHom x₀ a.val) = a.val x}
  suffices H : ∀ u : Finset ι, (Set.univ ∩ ⋂ i ∈ u, S i).Nonempty by
    obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty S
      (fun a => isClosed_eq continuous_const a.val.continuous) H
    exact ⟨x, fun a ha => Set.mem_iInter.1 hx ⟨a, ha⟩⟩
  intro u
  -- The finite intersection property: the values `v` of `m` at the orbit functions of the
  -- `a ∈ u` are attained by the map `A = (a)_(a ∈ u) : K → ℝ^u`.
  let A : K → (u → ℝ) := fun x i => i.val.val x
  let v : u → ℝ := fun i => m (UCB.compOrbitAlgHom x₀ i.val.val)
  suffices hv : v ∈ Set.range A by
    obtain ⟨x, hx⟩ := hv
    exact ⟨x, Set.mem_univ _, Set.mem_iInter₂.2 fun i hi => (congr_fun hx ⟨i, hi⟩).symm⟩
  by_contra hv
  have hconv : Convex ℝ (Set.range A) := by
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ s t hs ht hst
    exact ⟨⟨_, hKc y.property z.property hs ht hst⟩,
      funext fun i => isAffineOn_iff.1 i.val.property y z s t hs ht hst⟩
  have hclosed : IsClosed (Set.range A) :=
    (isCompact_range (continuous_pi fun i => i.val.val.continuous)).isClosed
  obtain ⟨f, c, hfv, hfA⟩ := geometric_hahn_banach_point_closed hconv hclosed hv
  -- The separating form is `f w = ∑ᵢ wᵢ * cᵢ`; the affine function `b = ∑ᵢ cᵢ • aᵢ` is above `c`
  -- on `K`, while `m` takes the value `f v < c` at its orbit function.
  let e : u → ℝ := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w : u → ℝ, f w = ∑ i, w i * e i := fun w =>
    (f : (u → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ w
  let b : C(K, ℝ) := ∑ i, e i • i.val.val
  have hb : m (UCB.compOrbitAlgHom x₀ b) = f v := by
    rw [hf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  have hcb : c ≤ m (UCB.compOrbitAlgHom x₀ b) := m.le_apply_of_forall_le fun g => by
    have := (hfA _ ⟨g • x₀, rfl⟩).le
    rw [hf] at this
    simpa [b, A, mul_comm] using this
  linarith

end Mean

/-- *Day's fixed point theorem*, forward implication. An amenable topological group acting on a
nonempty compact convex subset {lean}`K` of a real vector space {lean}`E` with a topology by affine
maps, with the action map $`G \times K \to K` jointly continuous, has a fixed point in {lean}`K`,
provided the continuous linear functionals on {lean}`E` separate points. By the Hahn–Banach theorem
this is the case for every Hausdorff locally convex space. -/
theorem exists_forall_smul_eq_of_amenable [Amenable G] [SeparatingDual ℝ E] (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) [MulAction G K] [ContinuousSMul G K]
    (haff : ∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
        a • ((g • x : K) : E) + b • ((g • y : K) : E)) :
    ∃ x : K, ∀ g : G, g • x = x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨m, hm⟩ := (amenable_iff G).1 ‹_›
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x, hx⟩ := m.exists_forall_apply_compOrbitAlgHom_eq hKc ⟨y₀, hy₀⟩
  refine ⟨x, fun h => Subtype.ext <| (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_⟩
  -- Both `φ` and `y ↦ φ (h • y)` are continuous affine functions on `K`.
  let a : C(K, ℝ) := ⟨fun y => φ y, by fun_prop⟩
  have ha : IsAffineOn hKc a := (φ : E →ₗ[ℝ] ℝ).isAffineOn hKc
  let ah : C(K, ℝ) := a.comp (Homeomorph.smul h : K ≃ₜ K).toContinuousMap
  have hah : IsAffineOn hKc ah := isAffineOn_iff.2 fun y z s t hs ht hst => by
    simp [ah, a, haff h y z s t hs ht hst]
  -- The orbit function of `y ↦ φ (h • y)` is a left translate of that of `φ`.
  have htr : UCB.compOrbitAlgHom ⟨y₀, hy₀⟩ ah =
      UCB.leftTranslation h⁻¹ (UCB.compOrbitAlgHom ⟨y₀, hy₀⟩ a) := by
    rw [UCB.leftTranslation_compOrbitAlgHom, inv_inv]
  calc φ ((h • x : K) : E) = ah x := by simp [ah, a]
    _ = a x := by rw [← hx ah hah, htr, hm.apply_leftTranslation, hx a ha]
    _ = φ x := by simp [a]

universe u

/-- *Day's fixed point theorem.* A topological group {lean}`G` is amenable exactly when every action
of {lean}`G` by affine maps on a nonempty compact convex subset $`K` of a Hausdorff locally convex
real space $`E`, with jointly continuous action map $`G \times K \to K`, has a fixed point. The
spaces $`E` range over the universe of {lean}`G`; the forward implication
{name}`TauCeti.exists_forall_smul_eq_of_amenable` holds for spaces in every universe. -/
theorem amenable_iff_forall_exists_smul_eq (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    Amenable G ↔
      ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (K : Set E) (hKc : Convex ℝ K), IsCompact K → K.Nonempty →
        ∀ [MulAction G K] [ContinuousSMul G K],
          (∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
            ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) :
              E) = a • ((g • x : K) : E) + b • ((g • y : K) : E)) →
          ∃ x : K, ∀ g : G, g • x = x :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hKc hK hne _ _ haff =>
    exists_forall_smul_eq_of_amenable hK hKc hne haff, Amenable.of_forall_exists_smul_eq⟩

end TauCeti
