/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.Punctured
import TauCeti.AlgebraicTopology.Sphere.Zero
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Analysis.Normed.Module.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Rham cohomology of spheres through Mayer–Vietoris

The unit sphere $`S^n` of an $`(n + 1)`-dimensional real inner product space is covered by the
complements $`U = S^n \setminus \{v\}` and $`V = S^n \setminus \{-v\}` of two antipodal points.
Stereographic projection from $`v` is a diffeomorphism from $`U` onto $`\mathbb{R}^n`
({name}`TauCeti.stereographicDiffeomorph`), so $`U`, and likewise $`V`, has no de Rham cohomology in
positive degree ({forward}`TauCeti.subsingleton_deRhamCohomology_sphere_compl_singleton`), and it
maps $`U \sqcap V` diffeomorphically onto the punctured space $`\mathbb{R}^n \setminus \{0\}`
({name}`TauCeti.stereographicPuncturedDiffeomorph`), whose cohomology is that of the sphere
$`S^{n-1}` ({name}`TauCeti.deRhamCohomology.puncturedSpaceEquivSphere`).

The Mayer–Vietoris connecting map of this cover is therefore an isomorphism
$`H^k(U \sqcap V) \simeq H^{k+1}(S^n)` for $`k \ge 1`. Composing it with the identifications above
shows that $`H^k(S^{n-1})` and $`H^{k+1}(S^n)` are isomorphic for $`k \ge 1`
({forward}`TauCeti.nonempty_linearEquiv_deRhamCohomology_sphere_succ`, which records only that an
isomorphism exists). In degree $`k = 0` the connecting map is still surjective, and for $`n \ge 2`
the intersection $`U \sqcap V` is connected, so every class in $`H^0(U \sqcap V)` is constant and
the connecting map vanishes on it: $`H^1(S^n) = 0`
({forward}`TauCeti.subsingleton_deRhamCohomology_sphere_one`). Induction on the degree then gives
$`H^k(S^n) = 0` for $`0 < k < n` ({forward}`TauCeti.subsingleton_deRhamCohomology_sphere`).

For $`n = 1` the intersection $`U \sqcap V` is diffeomorphic to $`\mathbb{R} \setminus \{0\}`, whose
cohomology is that of the two-point sphere $`S^0`, so $`H^0(U \sqcap V)` is two-dimensional. Since
$`U` and $`V` are connected, the kernel of the degree-zero connecting map is the line of constant
classes ({name}`TauCeti.deRhamCohomology.ker_mayerVietorisδ_zero`), and the map is surjective, so
$`H^1(S^1)` is one-dimensional. The suspension isomorphism carries this to $`H^n(S^n)` for every
$`n \ge 1` ({forward}`TauCeti.finrank_deRhamCohomology_sphere_self`). Together with the
connectedness of $`S^n` and the vanishing of de Rham cohomology above the dimension, this computes
$`H^k(S^n)` in every degree ({forward}`TauCeti.rank_deRhamCohomology_sphere`).

## Main results

* {forward}`TauCeti.subsingleton_deRhamCohomology_sphere_compl_singleton`: the sphere minus a point
  has no de Rham cohomology in positive degree.
* {forward}`TauCeti.nonempty_linearEquiv_deRhamCohomology_sphere_succ`:
  $`H^{k+1}(S^n) \simeq H^{k+2}(S^{n+1})`.
* {forward}`TauCeti.subsingleton_deRhamCohomology_sphere_one`: $`H^1(S^n) = 0` for $`n \ge 2`.
* {forward}`TauCeti.subsingleton_deRhamCohomology_sphere`: $`H^k(S^n) = 0` for $`0 < k < n`.
* {forward}`TauCeti.finrank_deRhamCohomology_zero_sphere_of_finrank_eq_one`: $`H^0(S^0)` is
  two-dimensional.
* {forward}`TauCeti.finrank_deRhamCohomology_sphere_self`: $`H^n(S^n)` is one-dimensional for
  $`n \ge 1`.
* {forward}`TauCeti.rank_deRhamCohomology_sphere`: for $`n \ge 1`, $`H^k(S^n)` has rank one when
  $`k = 0` or $`k = n`, and rank zero, so vanishes, otherwise.
* {forward}`TauCeti.finrank_deRhamCohomology_sphere`: the {name}`Module.finrank` of $`H^k(S^n)` in
  every degree, for $`n \ge 1`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 17, Theorem 17.21 (the
  cohomology of spheres).
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, GTM 82, §4.
-/

public section

noncomputable section

open Set TopologicalSpace Metric Module
open scoped ContDiff Manifold

namespace TauCeti

section Cover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The unit sphere of a real inner product space of positive dimension is nonempty. -/
private theorem nonempty_sphere {m : ℕ} (hE : finrank ℝ E = m + 1) :
    Nonempty (sphere (0 : E) 1) :=
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

/-- The sphere minus a point has no de Rham cohomology in positive degree: stereographic projection
identifies it with $`\mathbb{R}^n`, where every closed form of positive degree is exact. -/
theorem subsingleton_deRhamCohomology_sphere_compl_singleton (v : sphere (0 : E) 1) (k : ℕ) :
    Subsingleton (deRhamCohomology (𝓡 n)
      (⟨{v}ᶜ, isOpen_compl_singleton⟩ : Opens (sphere (0 : E) 1)) (k + 1)) := by
  have := subsingleton_deRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin n)) k
  exact (deRhamCohomology.equivOfDiffeomorph (stereographicDiffeomorph v) (k + 1)).toEquiv.symm
    |>.subsingleton

/-- *The first de Rham cohomology of a sphere of dimension at least two vanishes.* For $`n \ge 2`,
$`H^1` of the unit sphere $`S^n` of an $`(n + 1)`-dimensional real inner product space is zero. -/
theorem subsingleton_deRhamCohomology_sphere_one (hn : 1 < n) :
    Subsingleton (deRhamCohomology (𝓡 n) (sphere (0 : E) 1) 1) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨v⟩ := nonempty_sphere (E := E) (m := n) Fact.out
  set U : Opens (sphere (0 : E) 1) := ⟨{v}ᶜ, isOpen_compl_singleton⟩
  set V : Opens (sphere (0 : E) 1) := ⟨{-v}ᶜ, isOpen_compl_singleton⟩
  -- The overlap is diffeomorphic to punctured Euclidean space, which is connected for `n ≥ 2`.
  have : ConnectedSpace (U ⊓ V : Opens (sphere (0 : E) 1)) := by
    have hUV : U ⊓ V = sphereWithoutPoles v :=
      compl_singleton_inf_compl_singleton_neg_eq_sphereWithoutPoles v
    rw [hUV]
    exact (stereographicPuncturedDiffeomorph v).toHomeomorph.connectedSpace_iff.mpr <|
      isConnected_iff_connectedSpace.mp <| by
        rw [coe_puncturedSpace]
        exact isConnected_compl_singleton_of_one_lt_rank
          (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn) 0
  rw [(deRhamCohomology.equivOfDiffeomorph
    (Diffeomorph.ofTop _ (compl_singleton_sup_compl_singleton_neg_eq_top v)) 1).toEquiv
      |>.subsingleton_congr]
  exact subsingleton_deRhamCohomology_one_sup
    (subsingleton_deRhamCohomology_sphere_compl_singleton v 0)
    (subsingleton_deRhamCohomology_sphere_compl_singleton (-v) 0)

end Cover

section Suspension

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- *The suspension isomorphism for the de Rham cohomology of spheres.* For every {lean}`k`, the de
Rham cohomology $`H^{k+1}(S^n)` of $`S^n`, the unit sphere of $`\mathbb{R}^{n+1}`, is isomorphic to
the de Rham cohomology $`H^{k+2}(S^{n+1})` of $`S^{n+1}`, the unit sphere of an
$`(n + 2)`-dimensional real inner product space. The statement only asserts that an isomorphism
exists. -/
theorem nonempty_linearEquiv_deRhamCohomology_sphere_succ [Fact (finrank ℝ E = n + 1 + 1)]
    (k : ℕ) :
    Nonempty (deRhamCohomology (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (k + 1) ≃ₗ[ℝ]
      deRhamCohomology (𝓡 (n + 1)) (sphere (0 : E) 1) (k + 2)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (n + 1)
  obtain ⟨v⟩ := nonempty_sphere (E := E) (m := n + 1) Fact.out
  have e := deRhamCohomology.mayerVietorisδEquiv
    (subsingleton_deRhamCohomology_sphere_compl_singleton (n := n + 1) v k)
    (subsingleton_deRhamCohomology_sphere_compl_singleton (-v) k)
    (subsingleton_deRhamCohomology_sphere_compl_singleton v (k + 1))
    (subsingleton_deRhamCohomology_sphere_compl_singleton (-v) (k + 1))
  -- Identify the intersection of the cover with the domain `{v}ᶜ ∩ {-v}ᶜ` of
  -- `stereographicPuncturedDiffeomorph v`.
  rw [compl_singleton_inf_compl_singleton_neg_eq_sphereWithoutPoles v] at e
  exact ⟨(deRhamCohomology.puncturedSpaceEquivSphere (EuclideanSpace ℝ (Fin (n + 1))) n
      (k + 1)).symm ≪≫ₗ
    deRhamCohomology.equivOfDiffeomorph (stereographicPuncturedDiffeomorph v) (k + 1) ≪≫ₗ e ≪≫ₗ
    (deRhamCohomology.equivOfDiffeomorph
      (Diffeomorph.ofTop _ (compl_singleton_sup_compl_singleton_neg_eq_top v))
      (k + 2)).symm⟩

/-- One suspension step: if $`H^{k+1}(S^n)` vanishes for the unit sphere of $`\mathbb{R}^{n+1}`,
then $`H^{k+2}(S^{n+1})` vanishes for the unit sphere of an $`(n + 2)`-dimensional space. -/
private theorem subsingleton_deRhamCohomology_sphere_succ_succ [Fact (finrank ℝ E = n + 1 + 1)]
    {k : ℕ} (_ : Subsingleton
      (deRhamCohomology (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (k + 1))) :
    Subsingleton (deRhamCohomology (𝓡 (n + 1)) (sphere (0 : E) 1) (k + 2)) :=
  (nonempty_linearEquiv_deRhamCohomology_sphere_succ (E := E) k).some.toEquiv.symm.subsingleton

-- The induction on the degree passes through the spheres of the spaces `ℝⁿ⁺¹`, which all live in
-- one universe; `TauCeti.subsingleton_deRhamCohomology_sphere` transfers the result to any `E`.
/-- $`H^k(S^n) = 0` for $`0 < k < n`, for the unit sphere $`S^n` of $`\mathbb{R}^{n+1}`. -/
private theorem subsingleton_deRhamCohomology_sphere_euclideanSpace {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) :
    Subsingleton (deRhamCohomology (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) k) := by
  induction k generalizing n with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases k with _ | k
    · exact subsingleton_deRhamCohomology_sphere_one hkn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact subsingleton_deRhamCohomology_sphere_succ_succ
        (E := EuclideanSpace ℝ (Fin (m + 1 + 1))) (ih k.succ_pos (by omega))

/-- *The de Rham cohomology of $`S^n` vanishes in degrees $`0 < k < n`*, for the unit sphere $`S^n`
of any $`(n + 1)`-dimensional real inner product space. -/
theorem subsingleton_deRhamCohomology_sphere [Fact (finrank ℝ E = n + 1)] {k : ℕ} (hk : 0 < k)
    (hkn : k < n) : Subsingleton (deRhamCohomology (𝓡 n) (sphere (0 : E) 1) k) := by
  rcases k with _ | _ | k
  · exact absurd hk (lt_irrefl 0)
  · exact subsingleton_deRhamCohomology_sphere_one hkn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact subsingleton_deRhamCohomology_sphere_succ_succ (E := E)
      (subsingleton_deRhamCohomology_sphere_euclideanSpace k.succ_pos (by omega))

end Suspension

section TopDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- *The de Rham cohomology of $`S^0` in degree zero.* The unit sphere $`S^0` of a one-dimensional
real inner product space consists of two points, so $`H^0(S^0)` is two-dimensional. -/
theorem finrank_deRhamCohomology_zero_sphere_of_finrank_eq_one [Fact (finrank ℝ E = 1)] :
    finrank ℝ (deRhamCohomology (𝓡 0) (sphere (0 : E) 1) 0) = 2 := by
  obtain ⟨e⟩ := nonempty_sphere (E := E) (m := 0) Fact.out
  have hS := sphere_eq_pair_of_finrank_eq_one Fact.out e.property
  have := discreteTopology_sphere_of_finrank_eq_one (E := E) Fact.out 0 1
  rw [finrank_deRhamCohomology_zero_of_discreteTopology, Nat.card_coe_set_eq, hS,
    Set.ncard_pair (fun h ↦ ne_neg_of_mem_unit_sphere ℝ e (Subtype.ext h) : (e : E) ≠ -e)]

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- $`H^1(S^1)` is one-dimensional, for the unit circle $`S^1` of a two-dimensional real inner
product space. -/
private theorem finrank_deRhamCohomology_sphere_one_one [Fact (finrank ℝ E = 1 + 1)] :
    finrank ℝ (deRhamCohomology (𝓡 1) (sphere (0 : E) 1) 1) = 1 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 1
  obtain ⟨v⟩ := nonempty_sphere (E := E) (m := 1) Fact.out
  set U : Opens (sphere (0 : E) 1) := ⟨{v}ᶜ, isOpen_compl_singleton⟩
  set V : Opens (sphere (0 : E) 1) := ⟨{-v}ᶜ, isOpen_compl_singleton⟩
  -- `U` and `V` are diffeomorphic to `ℝ`, hence connected.
  have hℝ : ConnectedSpace (EuclideanSpace ℝ (Fin 1)) := inferInstance
  have : PreconnectedSpace U :=
    ((stereographicDiffeomorph v).toHomeomorph.connectedSpace_iff.mpr hℝ).toPreconnectedSpace
  have : PreconnectedSpace V :=
    ((stereographicDiffeomorph (-v)).toHomeomorph.connectedSpace_iff.mpr hℝ).toPreconnectedSpace
  have hUV : U ⊓ V = sphereWithoutPoles v :=
    compl_singleton_inf_compl_singleton_neg_eq_sphereWithoutPoles v
  -- `U ⊓ V` is diffeomorphic to `ℝ \ {0}`, whose cohomology is that of `S⁰`.
  have h₂ : finrank ℝ (deRhamCohomology (𝓡 1) (U ⊓ V : Opens (sphere (0 : E) 1)) 0) = 2 := by
    rw [hUV]
    rw [← (deRhamCohomology.equivOfDiffeomorph (stereographicPuncturedDiffeomorph v) 0).finrank_eq,
      (deRhamCohomology.puncturedSpaceEquivSphere (EuclideanSpace ℝ (Fin 1)) 0 0).finrank_eq]
    exact finrank_deRhamCohomology_zero_sphere_of_finrank_eq_one
  have : Nonempty (U ⊓ V : Opens (sphere (0 : E) 1)) := by
    rw [hUV]
    exact ⟨(stereographicPuncturedDiffeomorph v).symm
      ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩⟩
  have : FiniteDimensional ℝ (deRhamCohomology (𝓡 1) (U ⊓ V : Opens (sphere (0 : E) 1)) 0) :=
    Module.finite_of_finrank_eq_succ h₂
  -- The connecting map `H⁰(U ⊓ V) → H¹(S¹)` is surjective, and its kernel is the line of
  -- constant classes.
  have h := LinearMap.finrank_range_add_finrank_ker (deRhamCohomology.mayerVietorisδ (𝓡 1) U V 0)
  rw [LinearMap.range_eq_top.mpr (deRhamCohomology.mayerVietorisδ_surjective
      (subsingleton_deRhamCohomology_sphere_compl_singleton v 0)
      (subsingleton_deRhamCohomology_sphere_compl_singleton (-v) 0)), finrank_top,
    deRhamCohomology.ker_mayerVietorisδ_zero,
    LinearMap.finrank_range_of_inj deRhamCohomology.const_injective, Module.finrank_self, h₂] at h
  rw [(deRhamCohomology.equivOfDiffeomorph
    (Diffeomorph.ofTop _ (compl_singleton_sup_compl_singleton_neg_eq_top v)) 1).finrank_eq]
  -- `h` reads `dim H¹(U ⊔ V) + 1 = 2`.
  exact Nat.add_right_cancel h

/-- $`H^{n+1}(S^{n+1})` is one-dimensional, for the unit sphere $`S^{n+1}` of $`\mathbb{R}^{n+2}`.
-/
private theorem finrank_deRhamCohomology_sphere_euclideanSpace_self (m : ℕ) :
    finrank ℝ (deRhamCohomology (𝓡 (m + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) (m + 1)) = 1 := by
  induction m with
  | zero => exact finrank_deRhamCohomology_sphere_one_one
  | succ m ih =>
    exact (nonempty_linearEquiv_deRhamCohomology_sphere_succ
      (E := EuclideanSpace ℝ (Fin (m + 1 + 1 + 1))) m).some.finrank_eq.symm.trans ih

/-- *The top de Rham cohomology of a sphere.* For $`n \ge 1`, $`H^n(S^n)` is one-dimensional, for
the unit sphere $`S^n` of an $`(n + 1)`-dimensional real inner product space. -/
theorem finrank_deRhamCohomology_sphere_self [Fact (finrank ℝ E = n + 1)] (hn : 0 < n) :
    finrank ℝ (deRhamCohomology (𝓡 n) (sphere (0 : E) 1) n) = 1 := by
  rcases n with _ | _ | m
  · exact absurd hn (lt_irrefl 0)
  · exact finrank_deRhamCohomology_sphere_one_one
  · exact (nonempty_linearEquiv_deRhamCohomology_sphere_succ (E := E) m).some.finrank_eq.symm.trans
      (finrank_deRhamCohomology_sphere_euclideanSpace_self m)

/-- *The de Rham cohomology of spheres.* For $`n \ge 1`, the de Rham cohomology $`H^k(S^n)` of the
unit sphere $`S^n` of an $`(n + 1)`-dimensional real inner product space has rank one in degrees
$`0` and {lean}`n`, and rank zero in every other degree: it is a line in degrees $`0` and {lean}`n`
and vanishes in every other degree. -/
theorem rank_deRhamCohomology_sphere [Fact (finrank ℝ E = n + 1)] (hn : 0 < n) (k : ℕ) :
    Module.rank ℝ (deRhamCohomology (𝓡 n) (sphere (0 : E) 1) k) =
      if k = 0 ∨ k = n then 1 else 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  split_ifs with h
  · rw [rank_eq_one_iff_finrank_eq_one]
    rcases h with rfl | rfl
    · -- The sphere of a space of dimension at least two is connected.
      have : ConnectedSpace (sphere (0 : E) 1) :=
        isConnected_iff_connectedSpace.mp <| isConnected_sphere
          (by rw [← finrank_eq_rank, (Fact.out : finrank ℝ E = n + 1)]; exact_mod_cast by omega)
          0 zero_le_one
      exact finrank_deRhamCohomology_zero _ _
    · exact finrank_deRhamCohomology_sphere_self hn
  · rw [not_or] at h
    have : Subsingleton (deRhamCohomology (𝓡 n) (sphere (0 : E) 1) k) := by
      rcases lt_or_gt_of_ne h.2 with hk | hk
      · exact subsingleton_deRhamCohomology_sphere (Nat.pos_of_ne_zero h.1) hk
      · exact subsingleton_deRhamCohomology_of_finrank_lt (𝓡 n) (sphere (0 : E) 1)
          (by rwa [finrank_euclideanSpace_fin])
    exact rank_subsingleton' ℝ _

/-- *The dimension of the de Rham cohomology of spheres.* For $`n \ge 1`, the de Rham cohomology
$`H^k(S^n)` of the unit sphere $`S^n` of an $`(n + 1)`-dimensional real inner product space has
{name}`finrank` one in degrees $`0` and {lean}`n` and {name}`finrank` zero in every other degree. As
{name}`finrank` is also zero on an infinite-dimensional space, this alone does not say that the
cohomology vanishes in the other degrees; that is {name}`TauCeti.rank_deRhamCohomology_sphere`. -/
theorem finrank_deRhamCohomology_sphere [Fact (finrank ℝ E = n + 1)] (hn : 0 < n) (k : ℕ) :
    finrank ℝ (deRhamCohomology (𝓡 n) (sphere (0 : E) 1) k) = if k = 0 ∨ k = n then 1 else 0 :=
  finrank_eq_of_rank_eq <| (rank_deRhamCohomology_sphere hn k).trans <| by split_ifs <;> simp

end TopDegree

end TauCeti
