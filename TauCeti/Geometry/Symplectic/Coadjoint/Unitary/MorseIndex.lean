/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Betti
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane
import TauCeti.Analysis.CStarAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse indices of heights on the coadjoint orbits of $`U(n)`

Let $`U(n) = \operatorname{unitary}(\operatorname{Matrix}(\iota, \iota, \mathbb{C}))`, for a finite
linearly ordered index type $`\iota`, and read covectors on the Lie algebra of $`U(n)` through
{name}`TauCeti.unitaryLieAlgebraEquiv`. Write
$`\nu_{\theta} = \langle\operatorname{diag}(\theta), \cdot\rangle` for the diagonal covector of
$`\theta : \iota \to \mathbb{R}` ({name}`TauCeti.unitaryTorusDualInclusion`), and
$`f_x = \langle\mu, X\rangle` for the height of $`X = i \operatorname{diag}(x)`
({name}`TauCeti.unitaryGroupTorusPoint`) on a coadjoint orbit $`O = U(n) / U(n)_{\nu}`, with orbit
map $`\mu`. This file computes the Morse data of these heights as statements about the orbit
manifold, by specializing the root-plane computations for compact Lie groups
({module}`TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane`) to the root-plane decomposition
of the Lie algebra of $`U(n)` for the trace form
({name}`TauCeti.isRootPlaneDecomposition_unitaryGroupTraceForm`), whose roots are
$`\alpha_{a b}(i \operatorname{diag}(\theta)) = \theta_a - \theta_b` for $`a < b`.

* *The index formula.* At a point $`y` of any coadjoint orbit with $`\mu y = \nu_{\theta}`, the
  Morse index of $`f_x` is $`2 \#\{a < b \mid (\theta_a - \theta_b) (x_a - x_b) > 0\}`, for every
  $`x` ({forward}`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card`).
* *Regular heights.* If $`x` has distinct entries, the critical points of $`f_x` are exactly the
  points lying over diagonal covectors
  ({forward}`TauCeti.criticalPoints_orbitMap_unitaryGroupTorusPoint`), and $`f_x` is a Morse
  function on every coadjoint orbit ({forward}`TauCeti.isMorse_orbitMap_unitaryGroupTorusPoint`).
* *The diagonal covectors of an orbit.* For {forward_lean}`ι = Fin n`, the orbit of $`\nu_s`
  contains $`\nu_{\theta}` exactly when $`\theta = s \circ \sigma` is a rearrangement of $`s`
  ({forward}`TauCeti.exists_orbitMap_unitaryTorusDualInclusion_comp_eq_iff`). So the critical points
  of a regular height on the orbit of $`\nu_s` are the points over the rearrangements of $`s`
  ({forward}`TauCeti.mem_criticalPoints_orbitMap_unitaryGroupTorusPoint_iff`).
* *The full flag manifold.* For $`s` and $`x` strictly increasing, the index of $`f_x` at the point
  over $`s \circ \sigma` is $`n (n - 1) - 2 \mathcal{l}(\sigma)`, the dimension of $`U(n) / T` minus
  twice the Coxeter length of $`\sigma`
  ({forward}`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_add_two_mul_length_of_strictMono`),
  and for $`x` strictly decreasing it is $`2 \mathcal{l}(\sigma)`
  ({forward}`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_length_of_strictAnti`).
  For every regular $`s` and $`x`, the number of critical points of index $`j` is the number of
  permutations with $`2 \mathcal{l}(\sigma) = j`
  ({forward}`TauCeti.ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_of_injective`);
  for $`U(3)` the indices are $`6, 4, 4, 2, 2, 0`, counted by $`1 + 2 t^2 + 2 t^4 + t^6`
  ({forward}`TauCeti.ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_fin_three`).
* *Projective space.* At the point over the rank-one projector $`\nu_{E_l}` the index of $`f_x` is
  $`2 \#\{k \mid x_k < x_l\}`
  ({forward}`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card_single`). On
  the orbit $`\mathbb{C}P^{n-1}` of $`\nu_{E_i}`, a regular height has exactly one critical point of
  each index $`0, 2, \ldots, 2n - 2`
  ({forward}`TauCeti.ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_single`).

All indices are those of Tau Ceti's intrinsic {name}`TauCeti.manifoldMorseIndex` on the orbit
manifold. The counts of critical points by index use that heights on coadjoint orbits are perfect
Morse functions
({name}`Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard`) and the Betti
numbers of the orbits of $`U(n)` in {module}`TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Betti`.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281, Proposition 11.4 and Theorem III.
* M. Audin, _Torus Actions on Symplectic Manifolds_, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits of $`U(n)` and their height functions).
-/

public section

noncomputable section

open Manifold Module Matrix Polynomial
open scoped Matrix.Norms.L2Operator Finset

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)))}

/-- *The Morse index of a height on a coadjoint orbit of $`U(n)`.* Let {lean}`y` be a point of a
coadjoint orbit of $`U(n)` lying over the diagonal covector
$`\langle\operatorname{diag}(\theta), \cdot\rangle`. For every {lean}`x`, the Morse index of the
height $`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` at {lean}`y` is twice the number of
pairs $`a < b` with $`(\theta_a - \theta_b) (x_a - x_b) > 0`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card
    {y : unitary (Matrix ι ι ℂ) ⧸ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer ν} {θ : ι → ℝ}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion ι θ ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap)
    (x : ι → ℝ) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
            (unitary (Matrix ι ι ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y =
      2 * #{p : ι × ι | p.1 < p.2 ∧ 0 < (θ p.1 - θ p.2) * (x p.1 - x p.2)} := by
  rw [← unitaryGroupTraceForm_unitaryGroupTorusPoint] at hy
  rw [isRootPlaneDecomposition_unitaryGroupTraceForm
      |>.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card
      (Lie.lieInvariant_of_isInvariantForm_adjointRepresentation
        isInvariantForm_unitaryGroupTraceForm)
      (fun p ↦ finrank_unitaryGroupRootPlane p.property.ne) hy,
    card_filter_unitaryGroupRoot_mul_pos]

/-- A height $`f_x` with {lean}`x` injective is regular: no root of $`U(n)` vanishes at
$`i \operatorname{diag}(x)`.
-/
private theorem unitaryGroupRoot_unitaryGroupTorusPoint_ne_zero {x : ι → ℝ}
    (hx : Function.Injective x) (p : {p : ι × ι // p.1 < p.2}) :
    unitaryGroupRoot p.val.1 p.val.2 (unitaryGroupTorusPoint x) ≠ 0 := by
  rw [unitaryGroupRoot_unitaryGroupTorusPoint, sub_ne_zero]
  exact hx.ne p.property.ne

/-- *The critical points of a regular height on a coadjoint orbit of $`U(n)`.* If {lean}`x` has
distinct entries, the critical points of the height
$`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` on a coadjoint orbit of $`U(n)` are the
points lying over diagonal covectors $`\langle\operatorname{diag}(\theta), \cdot\rangle`. -/
theorem criticalPoints_orbitMap_unitaryGroupTorusPoint {x : ι → ℝ} (hx : Function.Injective x) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
            (unitary (Matrix ι ι ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) =
      {y | ∃ θ : ι → ℝ, (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).orbitMap ν y =
          unitaryTorusDualInclusion ι θ ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap} := by
  rw [isRootPlaneDecomposition_unitaryGroupTraceForm
      |>.criticalPoints_eq_preimage_orbitMap_coadjointRepresentation
      (Lie.lieInvariant_of_isInvariantForm_adjointRepresentation
        isInvariantForm_unitaryGroupTraceForm)
      separatingLeft_unitaryGroupTraceForm
      (fun i _ ↦ unitaryGroupRoot_unitaryGroupTorusPoint_ne_zero hx i)]
  ext y
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, hy⟩
    obtain ⟨θ, hθ⟩ := unitaryGroupTorusPoint_surjective (⟨q, hq⟩ : unitaryGroupTorusLieSubspace ι)
    refine ⟨θ, hy ▸ ?_⟩
    rw [← unitaryGroupTraceForm_unitaryGroupTorusPoint, hθ]
  · rintro ⟨θ, hy⟩
    exact ⟨_, (unitaryGroupTorusPoint θ).property,
      hy ▸ unitaryGroupTraceForm_unitaryGroupTorusPoint θ⟩

/-- *Regular heights on coadjoint orbits of $`U(n)` are Morse functions.* If {lean}`x` has distinct
entries, the height $`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` is a Morse function on
every coadjoint orbit of $`U(n)`. -/
theorem isMorse_orbitMap_unitaryGroupTorusPoint {x : ι → ℝ} (hx : Function.Injective x) :
    IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer ν))
      fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x) :=
  isRootPlaneDecomposition_unitaryGroupTraceForm.isMorse_orbitMap_coadjointRepresentation_apply
    (fun i _ ↦ unitaryGroupRoot_unitaryGroupTorusPoint_ne_zero hx i)

omit [Fintype ι] in
/-- A pair $`a < b` is ordered the same way by the indicator $`E_l` and by {lean}`x` exactly when it
is $`(l, b)` with $`x_b < x_l` or $`(a, l)` with $`x_a < x_l`. -/
private theorem lt_and_single_mul_pos_iff (x : ι → ℝ) {l a b : ι} :
    a < b ∧ 0 < ((Pi.single l 1 : ι → ℝ) a - (Pi.single l 1 : ι → ℝ) b) * (x a - x b) ↔
      a < b ∧ (a = l ∧ x b < x l ∨ b = l ∧ x a < x l) := by
  by_cases ha : a = l <;> by_cases hb : b = l
  · simp [ha, hb]
  all_goals simp [ha, hb]

/-- The pairs $`a < b` on which the indicator $`E_l` and {lean}`x` are ordered the same way are the
pairs $`\{k, l\}` with $`x_k < x_l`. -/
private theorem card_filter_lt_and_single_mul_pos (x : ι → ℝ) (l : ι) :
    #{p : ι × ι | p.1 < p.2 ∧
        0 < ((Pi.single l 1 : ι → ℝ) p.1 - (Pi.single l 1 : ι → ℝ) p.2) * (x p.1 - x p.2)} =
      #{k | x k < x l} := by
  -- Send a pair to its entry other than `l`, and `k` back to the pair `{k, l}` in order.
  refine Finset.card_bij' (fun p _ ↦ if p.1 = l then p.2 else p.1)
    (fun k _ ↦ if l < k then (l, k) else (k, l)) (fun p hp ↦ ?_) (fun k hk ↦ ?_)
    (fun p hp ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_and_single_mul_pos_iff] at hp ⊢
    obtain ⟨hlt, ⟨h₁, h⟩ | ⟨h₂, h⟩⟩ := hp
    · simpa [h₁] using h
    · simpa [show p.1 ≠ l from h₂ ▸ hlt.ne] using h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_and_single_mul_pos_iff] at hk ⊢
    have hkl : k ≠ l := by
      rintro rfl
      exact lt_irrefl _ hk
    split_ifs with h
    · exact ⟨h, Or.inl ⟨rfl, hk⟩⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp h) hkl, Or.inr ⟨rfl, hk⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_and_single_mul_pos_iff] at hp
    obtain ⟨hlt, ⟨h₁, -⟩ | ⟨h₂, -⟩⟩ := hp
    · have h : l < p.2 := h₁ ▸ hlt
      ext <;> simp [h₁, h]
    · have h₁ : p.1 ≠ l := h₂ ▸ hlt.ne
      have h : ¬l < p.1 := not_lt.mpr (h₂ ▸ hlt).le
      ext <;> simp [h₁, h, h₂]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkl : k ≠ l := by
      rintro rfl
      exact lt_irrefl _ hk
    by_cases h : l < k <;> simp [h, hkl]

/-- *The Morse index of a height at a point over a rank-one projector.* At a point of a coadjoint
orbit of $`U(n)` lying over the covector $`\langle E_{l l}, \cdot\rangle` of the diagonal projector
$`E_{l l}`, such as a critical point of a height on the orbit $`\mathbb{C}P^{n-1}` of
$`\langle E_{i i}, \cdot\rangle`, the Morse index of the height
$`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` is twice the number of $`k` with
$`x_k < x_l`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card_single
    {y : unitary (Matrix ι ι ℂ) ⧸ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer ν} {l : ι}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion ι (Pi.single l 1) ∘ₗ
          (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap)
    (x : ι → ℝ) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
            (unitary (Matrix ι ι ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y =
      2 * #{k | x k < x l} := by
  rw [manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card hy,
    card_filter_lt_and_single_mul_pos]

end General

section Fin

variable {n : ℕ}

/-- *The diagonal covectors of a coadjoint orbit of $`U(n)`.* The coadjoint orbit of $`U(n)` through
$`\langle\operatorname{diag}(s), \cdot\rangle` contains the diagonal covector
$`\langle\operatorname{diag}(\theta), \cdot\rangle` exactly when $`\theta = s \circ \sigma` is a
rearrangement of {lean}`s`. -/
theorem exists_orbitMap_unitaryTorusDualInclusion_comp_eq_iff (s θ : Fin n → ℝ) :
    (∃ y, (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y =
        unitaryTorusDualInclusion (Fin n) θ ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) ↔
      ∃ σ : Equiv.Perm (Fin n), θ = s ∘ σ := by
  have h := Lie.orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint
    isMaximalTorus_unitaryTorus isInvariantForm_unitaryGroupTraceForm
    separatingLeft_unitaryGroupTraceForm unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup
    (unitaryTorusLieSubalgebraPoint s) (unitaryGroupTorusPoint θ)
  rw [unitaryGroupTraceForm_unitaryTorusLieSubalgebraPoint,
    unitaryGroupTraceForm_unitaryGroupTorusPoint,
    range_weylOrbitPoint_unitaryTorusLieSubalgebraPoint] at h
  rw [← Set.mem_range, Representation.range_orbitMap]
  refine (Set.mem_range.trans ((Representation.orbitRel_apply _).symm.trans
    ((Setoid.comm' _).trans h))).trans ?_
  simp only [Set.mem_range, unitaryGroupTorusPoint_injective.eq_iff, eq_comm]

/-- *The critical points of a regular height on a coadjoint orbit of $`U(n)`.* If {lean}`x` has
distinct entries, a point {lean}`y` of the coadjoint orbit of $`U(n)` through
$`\langle\operatorname{diag}(s), \cdot\rangle` is a critical point of the height
$`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` exactly when it lies over
$`\langle\operatorname{diag}(s \circ \sigma), \cdot\rangle` for a permutation $`\sigma`. -/
theorem mem_criticalPoints_orbitMap_unitaryGroupTorusPoint_iff (s : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x)
    (y : unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        (unitaryTorusDualInclusion (Fin n) s ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) :
    y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) ↔
      ∃ σ : Equiv.Perm (Fin n),
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y =
          unitaryTorusDualInclusion (Fin n) (s ∘ σ) ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap := by
  rw [criticalPoints_orbitMap_unitaryGroupTorusPoint hx, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, hy⟩
    obtain ⟨σ, rfl⟩ := (exists_orbitMap_unitaryTorusDualInclusion_comp_eq_iff s θ).mp ⟨y, hy⟩
    exact ⟨σ, hy⟩
  · rintro ⟨σ, hy⟩
    exact ⟨_, hy⟩

/-- *Morse indices on the full flag manifold of $`U(n)`, decreasing height.* Let {lean}`s` and
{lean}`x` be strictly increasing and strictly decreasing respectively. On the full flag manifold
$`U(n) / T`, the coadjoint orbit of $`U(n)` through $`\langle\operatorname{diag}(s), \cdot\rangle`,
the Morse index of the height $`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` at the
critical point over $`\langle\operatorname{diag}(s \circ \sigma), \cdot\rangle` is twice the Coxeter
length $`\mathcal{l}(\sigma)` of {lean}`σ`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_length_of_strictAnti
    {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ)))} {s x : Fin n → ℝ} (hs : StrictMono s)
    (hx : StrictAnti x) {σ : Equiv.Perm (Fin n)}
    {y : unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion (Fin n) (s ∘ σ) ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y =
      2 * (permCoxeterSystem n).length σ := by
  rw [manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card hy,
    permCoxeterSystem_length_eq_card_inversion]
  -- For `a < b`, `x_a - x_b > 0`, so the sign condition says that `σ` inverts `a, b`.
  congr 2
  refine Finset.filter_congr fun p _ ↦ and_congr_right fun hp ↦ ?_
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr (hx hp)), Function.comp_apply, Function.comp_apply,
    sub_pos, hs.lt_iff_lt]

/-- *Morse indices on the full flag manifold of $`U(n)`, increasing height.* Let {lean}`s` and
{lean}`x` be strictly increasing. On the full flag manifold $`U(n) / T`, the coadjoint orbit of
$`U(n)` through $`\langle\operatorname{diag}(s), \cdot\rangle`, of dimension $`n(n - 1)`, the Morse
index of the height $`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` at the critical point
over $`\langle\operatorname{diag}(s \circ \sigma), \cdot\rangle` is
$`n (n - 1) - 2 \mathcal{l}(\sigma)`, where $`\mathcal{l}(\sigma)` is the Coxeter length of
{lean}`σ`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_add_two_mul_length_of_strictMono
    {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ)))} {s x : Fin n → ℝ} (hs : StrictMono s)
    (hx : StrictMono x) {σ : Equiv.Perm (Fin n)}
    {y : unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion (Fin n) (s ∘ σ) ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y +
        2 * (permCoxeterSystem n).length σ =
      n * (n - 1) := by
  -- For `a < b`, `x_a - x_b < 0`, so the sign condition says that `σ` keeps `a, b` in order; the
  -- pairs that `σ` keeps in order and those it inverts make up all `n.choose 2` pairs `a < b`.
  have hfilter : #{p : Fin n × Fin n |
      p.1 < p.2 ∧ 0 < ((s ∘ σ) p.1 - (s ∘ σ) p.2) * (x p.1 - x p.2)} =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ σ p.1 < σ p.2} := by
    refine congrArg Finset.card (Finset.filter_congr fun p _ ↦ and_congr_right fun hp ↦ ?_)
    rw [← neg_mul_neg, mul_pos_iff_of_pos_right (neg_pos.mpr (sub_neg.mpr (hx hp))), neg_pos,
      Function.comp_apply, Function.comp_apply, sub_neg, hs.lt_iff_lt]
  -- Every permutation is a minimal coset representative for the trivial stabilizer of `id`.
  have h := card_filter_lt_and_lt_add_permCoxeterSystem_length (w := σ) monotone_id
    ((isMinimalCosetRep_levelParabolicSet_iff monotone_id).mpr fun _ _ h e ↦ absurd e h.ne)
  simp only [id] at h
  rw [manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card hy, hfilter, ← mul_add,
    h, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

/-- *Critical points of a regular height on the full flag manifold of $`U(n)`, by index.* Let
{lean}`s` and {lean}`x` have distinct entries. On the full flag manifold $`U(n) / T`, the coadjoint
orbit of $`U(n)` through $`\langle\operatorname{diag}(s), \cdot\rangle`, the number of critical
points of index {lean}`j` of the height $`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` is
the number of permutations $`\sigma` with $`2 \mathcal{l}(\sigma) = j`, where $`\mathcal{l}` is the
Coxeter length. -/
theorem ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_of_injective
    {s x : Fin n → ℝ} (hs : Function.Injective s) (hx : Function.Injective x) (j : ℕ) :
    {y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) |
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin n) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
          (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
              (unitaryTorusDualInclusion (Fin n) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
              (unitaryGroupTorusPoint x)) y = j}.ncard =
      {σ : Equiv.Perm (Fin n) | 2 * (permCoxeterSystem n).length σ = j}.ncard := by
  rw [← Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ ℚ
      (isMorse_orbitMap_unitaryGroupTorusPoint hx),
    bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard_of_injective ℚ hs]

/-- *The Morse indices of a regular height on the full flag manifold of $`U(3)`.* Let {lean}`s` and
{lean}`x` have distinct entries. On the full flag manifold $`U(3) / T`, the coadjoint orbit of
$`U(3)` through $`\langle\operatorname{diag}(s), \cdot\rangle`, the height
$`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` has six critical points, of Morse indices
$`0, 2, 2, 4, 4, 6`: the number of critical points of index {lean}`j` is the coefficient of $`t^j`
in $`1 + 2 t^2 + 2 t^4 + t^6`. -/
theorem ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_fin_three
    {s x : Fin 3 → ℝ} (hs : Function.Injective s) (hx : Function.Injective x) (j : ℕ) :
    {y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
            (unitary (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
          (unitary (Matrix (Fin 3) (Fin 3) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) |
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
            ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
              (unitary (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap)))
          (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
            (unitary (Matrix (Fin 3) (Fin 3) ℂ))).orbitMap
              (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap) y
              (unitaryGroupTorusPoint x)) y = j}.ncard =
      (1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 : ℕ[X]).coeff j := by
  rw [← Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ ℚ
      (isMorse_orbitMap_unitaryGroupTorusPoint hx),
    bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_fin_three ℚ hs]

/-- *The Morse indices of a regular height on $`\mathbb{C}P^{n-1}`.* Let {lean}`x` have distinct
entries. On the coadjoint orbit $`\mathbb{C}P^{n-1}` of $`U(n)` through the covector
$`\langle E_{i i}, \cdot\rangle` of a rank-one diagonal projector, the height
$`f_x = \langle \cdot, i \operatorname{diag}(x) \rangle` has exactly one critical point of each
index $`0, 2, \ldots, 2n - 2`, and none of any other index. -/
theorem ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_single (i : Fin n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (j : ℕ) :
    {y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) |
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
          (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
              (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
              (unitaryGroupTorusPoint x)) y = j}.ncard =
      if Even j ∧ j < 2 * n then 1 else 0 := by
  rw [← Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ ℚ
      (isMorse_orbitMap_unitaryGroupTorusPoint hx),
    bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_single_comp ℚ i]

end Fin

end TauCeti
