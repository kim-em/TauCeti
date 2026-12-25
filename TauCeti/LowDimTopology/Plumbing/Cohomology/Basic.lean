/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Polynomial.Laurent.Tower
public import TauCeti.LowDimTopology.Plumbing.Signed.Genus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Némethi's lattice cohomology cochain complex

Let $`w` be a weight on the cubes of the lattice $`V \to \mathbb{Z}`, face monotone: a face never
weighs more than the cube ({name}`TauCeti.PlumbingCube.IsFaceMonotone`). Némethi's lattice
cohomology of $`w` (Némethi, §3.1.4) is the cohomology of the cochains

$`F^q = \operatorname{Hom}(C_q, T^+)`,

the _full_ linear dual of the free module $`C_q` on the oriented $`q`-cubes, with values in the
tower $`T^+ = R[U, U^{-1}] / U \cdot R[U]` ({name}`TauCeti.TowerPlus`). Such a cochain is an
arbitrary function from the $`q`-cubes to $`T^+`, with no finiteness condition on its support, and
here the cochains of all dimensions are the functions
$`\operatorname{PlumbingCube}(V) \to \operatorname{TowerPlus}(R)`; those of dimension $`q` are the
functions vanishing off the $`q`-cubes ({forward}`TauCeti.PlumbingCube.latticeCochains`). They form
an $`R[U]`-module through the action of $`U` on values, and the coboundary evaluates a cochain on
the weighted faces of a cube ({forward}`TauCeti.PlumbingCube.latticeCoboundary`):

$`(\delta_w \varphi)(C) = \Sigma_v (-1)^i (U^{w C - w C^-_v} \varphi(C^-_v) - U^{w C - w C^+_v} \varphi(C^+_v))`,

where $`C^-_v` and $`C^+_v` are the lower and upper faces of $`C` in its direction $`v`, in position
$`i` of the directions of $`C`. This is Némethi's $`\delta_w`, with the orientation sign $`(-1)^i`
of the homological complex {name}`TauCeti.PlumbingCube.signedWeightedBoundary`, which counts the
position $`i` from one; the convention $`(-1)^{i - 1}` negates every coboundary and gives an
isomorphic complex.

*The coboundary is the dual of the weighted boundary.* Evaluating a cochain $`\varphi` on chains, by
{name}`Finsupp.linearCombination`, makes it an $`R[U]`-linear map $`C_* \otimes R[U] \to T^+`, and
evaluating $`\delta_w \varphi` is evaluating $`\varphi` after the weighted boundary
({forward}`TauCeti.PlumbingCube.linearCombination_latticeCoboundary`). So
$`\delta_w \circ \delta_w = 0` ({forward}`TauCeti.PlumbingCube.latticeCoboundary_comp_self`) because
the weighted boundary squares to zero, which is Némethi's Lemma 3.1.5. The coboundary raises the
dimension of cochains by one
({forward}`TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochains`), and the cochains form a
cochain complex of $`R[U]`-modules ({forward}`TauCeti.PlumbingCube.latticeCochainComplex`), whose
cohomology is the lattice cohomology ({forward}`TauCeti.PlumbingCube.latticeCohomology`).

*The grading.* A cochain is homogeneous of degree $`n` when its value on every cube $`C` is
homogeneous of degree $`n - 2 w(C)` in $`T^+`, where $`U^{-d}` has degree $`2 d`
({forward}`TauCeti.PlumbingCube.latticeCochainGrading`). The coboundary is homogeneous of degree
zero ({forward}`TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochainGrading`), since the drop
of weight along a face is the power of $`U` it carries, and $`U` lowers degrees by two.

*The augmentation.* For an integer $`m` bounding the weights of the lattice points from below, the
augmentation sends $`t \in T^+` to the $`0`-cochain $`l \mapsto U^{w(l) - m} t`
({forward}`TauCeti.PlumbingCube.latticeCochainAugmentation`). Its coboundary vanishes, and it is
injective when $`m` is attained
({forward}`TauCeti.PlumbingCube.latticeCoboundary_comp_latticeCochainAugmentation`,
{forward}`TauCeti.PlumbingCube.latticeCochainAugmentation_injective`): this is Némethi's Lemma
3.1.7, for his $`m_w = \min w`. It raises degrees by $`2 m`, matching Némethi's source $`T^+_{2 m}`.

*Plumbing graphs.* For a plumbing graph with a characteristic covector $`k` and genus decorations
$`g`, Némethi's weights are the genus-corrected cube weights
{name}`TauCeti.PlumbingGraph.genusCubeWeight` of the integral chain model (§3.2.1): the lattice
point $`l` weighs $`\chi_k(l)`, the edge from $`l` to $`l + E_v` weighs
$`\max (\chi_k(l), \chi_k(l + E_v)) + M^{g_v}(|\chi_k(l + E_v) - \chi_k(l)|)`, and a higher cube
weighs the most of its edges. The resulting cochain complex is
{forward}`TauCeti.PlumbingGraph.genusLatticeCochainComplex`, with cohomology
{forward}`TauCeti.PlumbingGraph.genusLatticeCohomology`, Némethi's $`H^*(\Gamma, k)` over $`R`. On a
negative-definite plumbing only finitely many cubes have weight at most $`n`
({name}`TauCeti.PlumbingGraph.IsNegativeDefinite.finite_setOfPred_genusCubeWeight_le`), so every
sublevel set is a finite cube complex: Némethi's finiteness condition (3.1.4)(a), for cubes.

## Main definitions

* {forward}`TauCeti.PlumbingCube.latticeCochains`: the cochains of dimension $`q`, vanishing off the
  $`q`-cubes.
* {forward}`TauCeti.PlumbingCube.latticeCoboundary`: Némethi's weighted coboundary $`\delta_w`.
* {forward}`TauCeti.PlumbingCube.latticeCochainComplex`: the cochain complex of $`R[U]`-modules.
* {forward}`TauCeti.PlumbingCube.latticeCohomology`: its cohomology.
* {forward}`TauCeti.PlumbingCube.latticeCochainGrading`: the homogeneous cochains of degree $`n`.
* {forward}`TauCeti.PlumbingCube.latticeCochainAugmentation`: the augmentation $`T^+ \to F^0`.
* {forward}`TauCeti.PlumbingGraph.genusLatticeCochainComplex` and
  {forward}`TauCeti.PlumbingGraph.genusLatticeCohomology`: the complex and cohomology of a plumbing
  graph with genus decorations.

## Main results

* {forward}`TauCeti.PlumbingCube.latticeCoboundary_apply_eq_sum`: the face-evaluation formula for
  $`\delta_w`.
* {forward}`TauCeti.PlumbingCube.linearCombination_latticeCoboundary`: $`\delta_w` is dual to the
  weighted boundary.
* {forward}`TauCeti.PlumbingCube.latticeCoboundary_comp_self`: $`\delta_w \circ \delta_w = 0`.
* {forward}`TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochains`: $`\delta_w` raises the
  dimension by one.
* {forward}`TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochainGrading`: $`\delta_w` preserves
  degrees.
* {forward}`TauCeti.PlumbingCube.latticeCoboundary_comp_latticeCochainAugmentation` and
  {forward}`TauCeti.PlumbingCube.latticeCochainAugmentation_injective`: the augmentation is
  injective with vanishing coboundary.

## References

* A. Némethi, _Lattice cohomology of normal surface singularities_, Publ. RIMS *44* (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.2–§3.1.8 (the tower $`T^+`, the cochains
  $`F^q`, the coboundary $`\delta_w`, the grading and the augmentation) and §3.2.1 (the weights of a
  plumbing graph).
-/

public section

open Polynomial CategoryTheory

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} {R : Type*} [CommRing R]

/-! ### Cochains of a fixed dimension -/

variable (R) in
/-- The *cochains of dimension {lean}`q`*, Némethi's $`F^q = \operatorname{Hom}(C_q, T^+)`: the
functions on cubes vanishing off the cubes of dimension {lean}`q`. The index is an integer, so that
the cochains of negative dimension are zero. -/
def latticeCochains (q : ℤ) : Submodule R[X] (PlumbingCube V → TowerPlus R) where
  carrier := {φ | ∀ C : PlumbingCube V, (C.dimension : ℤ) ≠ q → φ C = 0}
  add_mem' hφ hψ C hC := by rw [Pi.add_apply, hφ C hC, hψ C hC, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' p φ hφ C hC := by rw [Pi.smul_apply, hφ C hC, smul_zero]

theorem mem_latticeCochains_iff {q : ℤ} {φ : PlumbingCube V → TowerPlus R} :
    φ ∈ latticeCochains R q ↔ ∀ C : PlumbingCube V, (C.dimension : ℤ) ≠ q → φ C = 0 :=
  Iff.rfl

/-! ### The grading -/

variable (R) in
/-- The *homogeneous cochains of degree {lean}`n`*: the cochains whose value on each cube {name}`C`
is homogeneous of degree $`n - 2 w(C)` in the tower, where $`U^{-d}` has degree $`2 d`. -/
def latticeCochainGrading (w : PlumbingCube V → ℤ) (n : ℤ) :
    Submodule R (PlumbingCube V → TowerPlus R) where
  carrier := {φ | ∀ C : PlumbingCube V, φ C ∈ TowerPlus.piece (n - 2 * w C)}
  add_mem' hφ hψ C := add_mem (hφ C) (hψ C)
  zero_mem' _ := zero_mem _
  smul_mem' a _ hφ C := Submodule.smul_mem _ a (hφ C)

theorem mem_latticeCochainGrading_iff {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : PlumbingCube V → TowerPlus R} :
    φ ∈ latticeCochainGrading R w n ↔ ∀ C : PlumbingCube V, φ C ∈ TowerPlus.piece (n - 2 * w C) :=
  Iff.rfl

/-- $`U` lowers the degree of cochains by two. -/
theorem X_smul_mem_latticeCochainGrading {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : PlumbingCube V → TowerPlus R} (hφ : φ ∈ latticeCochainGrading R w n) :
    (X : R[X]) • φ ∈ latticeCochainGrading R w (n - 2) := fun C => by
  rw [Pi.smul_apply, show n - 2 - 2 * w C = n - 2 * w C - 2 by ring]
  exact TowerPlus.X_smul_mem_piece (hφ C)

/-! ### The augmentation -/

variable (R) in
/-- The *augmentation* of the lattice cochains for an integer {lean}`m`, meant to bound the weights
of the lattice points from below: it sends $`t \in T^+` to the $`0`-cochain
$`l \mapsto U^{w(l) - m} t`. For {lean}`m = min w` this is Némethi's augmentation
$`T^+_{2m} \to F^0`, with $`t` standing for $`U^{-m} t`. -/
noncomputable def latticeCochainAugmentation (w : PlumbingCube V → ℤ) (m : ℤ) :
    TowerPlus R →ₗ[R[X]] PlumbingCube V → TowerPlus R :=
  LinearMap.pi fun C =>
    if C.dimension = 0 then (X : R[X]) ^ (w C - m).toNat • LinearMap.id else 0

theorem latticeCochainAugmentation_apply_of_dimension_eq_zero (w : PlumbingCube V → ℤ) (m : ℤ)
    (t : TowerPlus R) {C : PlumbingCube V} (hC : C.dimension = 0) :
    latticeCochainAugmentation R w m t C = (X : R[X]) ^ (w C - m).toNat • t := by
  simp [latticeCochainAugmentation, hC]

theorem latticeCochainAugmentation_apply_of_dimension_ne_zero (w : PlumbingCube V → ℤ) (m : ℤ)
    (t : TowerPlus R) {C : PlumbingCube V} (hC : C.dimension ≠ 0) :
    latticeCochainAugmentation R w m t C = 0 := by
  simp [latticeCochainAugmentation, hC]

/-- The augmentation takes values in the cochains of dimension zero. -/
theorem latticeCochainAugmentation_mem_latticeCochains (w : PlumbingCube V → ℤ) (m : ℤ)
    (t : TowerPlus R) : latticeCochainAugmentation R w m t ∈ latticeCochains R 0 := fun C hC =>
  latticeCochainAugmentation_apply_of_dimension_ne_zero w m t (by exact_mod_cast hC)

/-- *The augmentation is injective* when {lean}`m` is the weight of some lattice point. -/
theorem latticeCochainAugmentation_injective (w : PlumbingCube V → ℤ) {m : ℤ} {C : PlumbingCube V}
    (hC : C.dimension = 0) (hm : w C = m) :
    Function.Injective (latticeCochainAugmentation R w m) := fun s t h => by
  have h' := congrFun h C
  rwa [latticeCochainAugmentation_apply_of_dimension_eq_zero w m s hC,
    latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hC, hm, sub_self, Int.toNat_zero,
    pow_zero, one_smul, one_smul] at h'

/-- *The augmentation raises degrees by $`2 m`*, for {lean}`m` bounding the weights of the lattice
points from below: it is homogeneous of degree zero from Némethi's $`T^+_{2m}`. -/
theorem latticeCochainAugmentation_mem_latticeCochainGrading (w : PlumbingCube V → ℤ) {m : ℤ}
    (hm : ∀ C : PlumbingCube V, C.dimension = 0 → m ≤ w C) {n : ℤ} {t : TowerPlus R}
    (ht : t ∈ TowerPlus.piece n) :
    latticeCochainAugmentation R w m t ∈ latticeCochainGrading R w (n + 2 * m) := fun C => by
  by_cases hC : C.dimension = 0
  · rw [latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hC]
    have h := TowerPlus.X_pow_smul_mem_piece ht (w C - m).toNat
    rwa [Int.toNat_of_nonneg (by linarith [hm C hC]),
      show n - 2 * (w C - m) = n + 2 * m - 2 * w C by ring] at h
  · rw [latticeCochainAugmentation_apply_of_dimension_ne_zero w m t hC]
    exact zero_mem _

variable [LinearOrder V]

/-! ### The coboundary -/

variable (R) in
/-- *Némethi's weighted coboundary* $`\delta_w` on the cochains
$`\operatorname{PlumbingCube}(V) \to T^+`: the value of $`\delta_w \varphi` on a cube {name}`C` is
the value of $`\varphi` on the weighted oriented boundary of {name}`C`,
$`\Sigma_v (-1)^i (U^{w C - w C^-_v} \varphi(C^-_v) - U^{w C - w C^+_v} \varphi(C^+_v))`. -/
noncomputable def latticeCoboundary (w : PlumbingCube V → ℤ) :
    (PlumbingCube V → TowerPlus R) →ₗ[R[X]] PlumbingCube V → TowerPlus R where
  toFun φ C := Finsupp.linearCombination R[X] φ (signedWeightedBoundaryOnGenerator R w C)
  map_add' φ ψ := funext fun C => by
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
  map_smul' p φ := funext fun C => by
    simp only [Finsupp.linearCombination_apply, Pi.smul_apply, RingHom.id_apply, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => smul_comm _ _ _

/-- The value of $`\delta_w \varphi` on a cube is the value of {lean}`φ`, extended linearly, on the
weighted oriented boundary of the cube. -/
theorem latticeCoboundary_apply (w : PlumbingCube V → ℤ) (φ : PlumbingCube V → TowerPlus R)
    (C : PlumbingCube V) :
    latticeCoboundary R w φ C =
      Finsupp.linearCombination R[X] φ (signedWeightedBoundaryOnGenerator R w C) :=
  (rfl)

/-- *The face-evaluation formula* for Némethi's coboundary: the value of $`\delta_w \varphi` on
{name}`C` is the signed sum, over the directions $`v` of {name}`C`, of the values of {lean}`φ` on
its two faces in the direction $`v`, each multiplied by the power of $`U` given by the drop in
weight. -/
theorem latticeCoboundary_apply_eq_sum (w : PlumbingCube V → ℤ) (φ : PlumbingCube V → TowerPlus R)
    (C : PlumbingCube V) :
    latticeCoboundary R w φ C =
      C.directions.attach.sum fun v =>
        (-1 : R[X]) ^ C.directionIndex v •
          ((X : R[X]) ^ (w C - w (C.lowerFace v v.property)).toNat •
              φ (C.lowerFace v v.property) -
            (X : R[X]) ^ (w C - w (C.upperFace v v.property)).toNat •
              φ (C.upperFace v v.property)) := by
  simp only [latticeCoboundary_apply, signedWeightedBoundaryOnGenerator_def, map_sum, map_smul,
    map_sub, Finsupp.linearCombination_single]

/-- *The coboundary is dual to the weighted boundary*: evaluating $`\delta_w \varphi` on chains is
evaluating {lean}`φ` on their weighted boundary. -/
theorem linearCombination_latticeCoboundary (w : PlumbingCube V → ℤ)
    (φ : PlumbingCube V → TowerPlus R) :
    Finsupp.linearCombination R[X] (latticeCoboundary R w φ) =
      Finsupp.linearCombination R[X] φ ∘ₗ signedWeightedBoundary R w := by
  refine Finsupp.lhom_ext fun C a => ?_
  rw [LinearMap.comp_apply, signedWeightedBoundary_single, map_smul,
    Finsupp.linearCombination_single, latticeCoboundary_apply]

/-- *$`\delta_w \circ \delta_w = 0`* for a face-monotone weight (Némethi, Lemma 3.1.5). -/
theorem latticeCoboundary_comp_self {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) :
    latticeCoboundary R w ∘ₗ latticeCoboundary R w = 0 := by
  refine LinearMap.ext fun φ => funext fun C => ?_
  rw [LinearMap.comp_apply, latticeCoboundary_apply, linearCombination_latticeCoboundary,
    LinearMap.comp_apply, signedWeightedBoundary_signedWeightedBoundaryOnGenerator_eq_zero hw,
    map_zero, LinearMap.zero_apply, Pi.zero_apply]

/-- $`\delta_w(\delta_w \varphi) = 0` for a face-monotone weight. -/
@[simp]
theorem latticeCoboundary_latticeCoboundary {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (φ : PlumbingCube V → TowerPlus R) :
    latticeCoboundary R w (latticeCoboundary R w φ) = 0 :=
  LinearMap.congr_fun (latticeCoboundary_comp_self hw) φ


/-- *The coboundary raises the dimension of cochains by one*: the faces of a cube have one
dimension less. -/
theorem latticeCoboundary_mem_latticeCochains (w : PlumbingCube V → ℤ) {q : ℤ}
    {φ : PlumbingCube V → TowerPlus R} (hφ : φ ∈ latticeCochains R q) :
    latticeCoboundary R w φ ∈ latticeCochains R (q + 1) := fun C hC => by
  rw [latticeCoboundary_apply_eq_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hpos : 0 < C.dimension := Finset.card_pos.mpr ⟨v, v.property⟩
  have hface : ((C.dimension - 1 : ℕ) : ℤ) ≠ q := by omega
  rw [hφ _ (by rwa [dimension_lowerFace_of_mem]), hφ _ (by rwa [dimension_upperFace_of_mem]),
    smul_zero, smul_zero, sub_zero, smul_zero]

/-- The coboundary as a homogeneous map of degree one for the dimension of cochains. -/
theorem isHomogeneous_latticeCoboundary (w : PlumbingCube V → ℤ) :
    LinearMap.IsHomogeneous (latticeCoboundary R w) (latticeCochains R) (latticeCochains R) 1 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hφ => latticeCoboundary_mem_latticeCochains w hφ

variable (R) in
/-- *Némethi's lattice cochain complex* of a face-monotone weight: the cochains of dimension $`q`
in degree $`q`, with the weighted coboundary $`\delta_w`. -/
noncomputable def latticeCochainComplex {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) :
    CochainComplex (ModuleCat R[X]) ℤ :=
  gradedCochainComplex (latticeCochains R) (latticeCoboundary R w)
    (isHomogeneous_latticeCoboundary w) fun _ φ =>
      latticeCoboundary_latticeCoboundary hw (φ : PlumbingCube V → TowerPlus R)

/-- The term of degree {lean}`q` of the lattice cochain complex is the module of cochains of
dimension {lean}`q`. -/
theorem latticeCochainComplex_X {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ) :
    (latticeCochainComplex R hw).X q = ModuleCat.of R[X] (latticeCochains (V := V) R q) :=
  gradedCochainComplex_X q

/-- The term of degree {lean}`q` of the lattice cochain complex, as a linear equivalence with the
cochains of dimension {lean}`q`. -/
noncomputable def latticeCochainComplexXEquiv {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (q : ℤ) : (latticeCochainComplex R hw).X q ≃ₗ[R[X]] latticeCochains (V := V) R q :=
  gradedCochainComplexXEquiv q

/-- Under {name}`TauCeti.PlumbingCube.latticeCochainComplexXEquiv`, the differential of the lattice
cochain complex is the weighted coboundary. -/
theorem latticeCochainComplexXEquiv_d {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ)
    (φ : (latticeCochainComplex R hw).X q) :
    (latticeCochainComplexXEquiv hw (q + 1) (((latticeCochainComplex R hw).d q (q + 1)).hom φ) :
        PlumbingCube V → TowerPlus R) =
      latticeCoboundary R w (latticeCochainComplexXEquiv hw q φ) :=
  gradedCochainComplexXEquiv_d q φ

variable (R) in
/-- *Némethi's lattice cohomology* $`H^q` of a face-monotone weight, an $`R[U]`-module. -/
noncomputable def latticeCohomology {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ) :
    ModuleCat R[X] :=
  (latticeCochainComplex R hw).homology q

/-- The lattice cohomology is the cohomology of the lattice cochain complex. -/
theorem latticeCohomology_def {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ) :
    latticeCohomology R hw q = (latticeCochainComplex R hw).homology q :=
  (rfl)

/-! ### The coboundary preserves degrees and kills the augmentation -/

omit [LinearOrder V] in
private theorem X_pow_smul_mem_piece_sub {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : PlumbingCube V → TowerPlus R} (hφ : φ ∈ latticeCochainGrading R w n)
    {C F : PlumbingCube V} (hF : w F ≤ w C) :
    (X : R[X]) ^ (w C - w F).toNat • φ F ∈ TowerPlus.piece (n - 2 * w C) := by
  have h := TowerPlus.X_pow_smul_mem_piece (hφ F) (w C - w F).toNat
  rwa [Int.toNat_of_nonneg (by omega), show n - 2 * w F - 2 * (w C - w F) = n - 2 * w C by ring]
    at h

/-- *The coboundary preserves degrees* for a face-monotone weight: the drop of weight along a
face is the power of $`U` it carries, and $`U` lowers degrees by two. -/
theorem latticeCoboundary_mem_latticeCochainGrading {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) {n : ℤ} {φ : PlumbingCube V → TowerPlus R}
    (hφ : φ ∈ latticeCochainGrading R w n) :
    latticeCoboundary R w φ ∈ latticeCochainGrading R w n := fun C => by
  rw [latticeCoboundary_apply_eq_sum]
  refine Submodule.sum_mem _ fun v _ => TowerPlus.neg_one_pow_smul_mem_piece (sub_mem ?_ ?_) _
  · exact X_pow_smul_mem_piece_sub hφ ((isFaceMonotone_iff w).1 hw C v v.property).1
  · exact X_pow_smul_mem_piece_sub hφ ((isFaceMonotone_iff w).1 hw C v v.property).2

/-- *The coboundary of the augmentation vanishes* (Némethi, Lemma 3.1.7): along an edge from $`a` to
$`b`, both faces contribute $`U^{w(\mathrm{edge}) - m} t`, for a face-monotone weight bounded below
by {lean}`m` on the lattice points. -/
theorem latticeCoboundary_comp_latticeCochainAugmentation {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) {m : ℤ} (hm : ∀ C : PlumbingCube V, C.dimension = 0 → m ≤ w C) :
    latticeCoboundary R w ∘ₗ latticeCochainAugmentation R w m = 0 := by
  refine LinearMap.ext fun t => funext fun C => ?_
  rw [LinearMap.comp_apply, latticeCoboundary_apply_eq_sum, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hpos : 0 < C.dimension := Finset.card_pos.mpr ⟨v, v.property⟩
  have hl := dimension_lowerFace_of_mem C v.property
  have hu := dimension_upperFace_of_mem C v.property
  have hmono := (isFaceMonotone_iff w).1 hw C v v.property
  by_cases he : C.dimension = 1
  · have hl0 : (C.lowerFace v v.property).dimension = 0 := by omega
    have hu0 : (C.upperFace v v.property).dimension = 0 := by omega
    have hlm := hm _ hl0
    have hum := hm _ hu0
    -- Both faces carry the power `U ^ (w C - m)`.
    have hexp : (w C - w (C.lowerFace v v.property)).toNat +
          (w (C.lowerFace v v.property) - m).toNat =
        (w C - w (C.upperFace v v.property)).toNat + (w (C.upperFace v v.property) - m).toNat := by
      omega
    rw [latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hl0,
      latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hu0, smul_smul, smul_smul,
      ← pow_add, ← pow_add, hexp, sub_self, smul_zero]
  · rw [latticeCochainAugmentation_apply_of_dimension_ne_zero w m t (by omega),
      latticeCochainAugmentation_apply_of_dimension_ne_zero w m t (by omega), smul_zero, smul_zero,
      sub_zero, smul_zero]

end PlumbingCube

/-! ### Plumbing graphs with genus decorations -/

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] (P : PlumbingGraph V)
  (k : P.characteristicVectors) (g : V → ℕ) (R : Type*) [CommRing R]

/-- *Némethi's lattice cochain complex* of a plumbing graph with genus decorations {lean}`g`, for a
characteristic covector {lean}`k`: the cochains of the cubes of the lattice with values in the tower
$`T^+`, with the coboundary weighted by the genus-corrected cube weights (Némethi, §3.2.1). -/
noncomputable def genusLatticeCochainComplex : CochainComplex (ModuleCat R[X]) ℤ :=
  PlumbingCube.latticeCochainComplex R (P.isFaceMonotone_genusCubeWeight k g)

/-- *Némethi's lattice cohomology* $`H^q(\Gamma, k)` over {lean}`R` of a plumbing graph with genus
decorations {lean}`g`. -/
noncomputable def genusLatticeCohomology (q : ℤ) : ModuleCat R[X] :=
  PlumbingCube.latticeCohomology R (P.isFaceMonotone_genusCubeWeight k g) q

/-- The lattice cochain complex of a plumbing graph is that of its genus-corrected weights. -/
theorem genusLatticeCochainComplex_def :
    P.genusLatticeCochainComplex k g R =
      PlumbingCube.latticeCochainComplex R (P.isFaceMonotone_genusCubeWeight k g) :=
  (rfl)

/-- The lattice cohomology of a plumbing graph is the cohomology of its cochain complex. -/
theorem genusLatticeCohomology_def (q : ℤ) :
    P.genusLatticeCohomology k g R q = (P.genusLatticeCochainComplex k g R).homology q :=
  (rfl)

end PlumbingGraph

end TauCeti
