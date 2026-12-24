/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Commutativity
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cube
public import TauCeti.Geometry.Symplectic.Annulus.PairDeformation
import scripts.DocRoles

set_option doc.verso true

/-!
# The shifted cup module of the closing block of a chain of twist maps

Let $`F_0, \ldots, F_{n-1}` be maps of the strip $`\mathbb{R} \times [0, 1]` commuting with the deck
translation, with first components strictly increasing in the position, strictly increasing in the
momentum for the positive factors $`k \in P` and strictly decreasing for the negative ones, such
that the composite chain displaces the lower boundary line to the left and the upper one to the
right. Their _closing block_ is the zero level set
$`B \subseteq ((\mathbb{R} / \mathbb{Z}) \times [0, 1]^{n \setminus P}) \times [0, 1]^P` of the
closing defect ({name}`TauCeti.cubeLevelSet` of {name}`TauCeti.annulusClosingDefect` at $`F`, $`n`,
$`P`), the configurations $`(x, v, u)` whose broken orbit closes up, and its _exit set_ is the
subset $`L = \pi^{-1}((\mathbb{R} / \mathbb{Z}) \times \partial[0, 1]^{n \setminus P})` where some
negative momentum lies on a boundary line, for the projection $`\pi (x, v, u) = (x, v)`. Write $`K`
for the number of negative factors and $`\alpha : B \to \mathbb{R} / \mathbb{Z}`,
$`(x, v, u) \mapsto x`, for the circle coordinate.

The closing block is fibre homotopy equivalent to
$`(\mathbb{R} / \mathbb{Z}) \times [0, 1]^{n \setminus P}` over it
({name}`TauCeti.annulusClosingBlockFiberHomotopyEquiv`), so the pair $`(B, L)` is homotopy
equivalent to the cube pair $`(S^1 \times [0, 1]^K, S^1 \times \partial[0, 1]^K)`. Transporting the
class of the cube pair along this equivalence
({name}`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_preimage_cubeBoundary`)
gives the *shifted cup module* of the closing block: a class $`u \in H^K(B, L; \Lambda)` of
Alexander–Spanier cohomology such that in every degree $`j` both

$`H^j(\mathbb{R} / \mathbb{Z}; \Lambda) \to H^{j+K}(B, L; \Lambda)`,
$`v \mapsto \alpha^* v \smile u`, and $`H^j(B; \Lambda) \to H^{j+K}(B, L; \Lambda)`,
$`w \mapsto w \smile u`

are bijective ({forward}`TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock`).
Moreover $`\alpha` has a continuous section, through the diagonal roots at any fixed negative
momenta, so its angle class in $`H^1(B; \mathbb{R})` is nonzero
({forward}`TauCeti.angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero`).

The exit set is essential. Without it the closing block simply has the cohomology of the circle
({forward}`TauCeti.bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect`), so
$`H^m(B; \Lambda) = 0` for $`m \ge 2`
({forward}`TauCeti.subsingleton_cohomology_cubeLevelSet_annulusClosingDefect`). Hence, when
$`K \ge 1`, no class $`u \in H^K(B, \emptyset; \Lambda)` makes $`v \mapsto \alpha^* v \smile u`
injective on $`H^1(\mathbb{R} / \mathbb{Z}; \Lambda) \cong \Lambda`
({forward}`TauCeti.not_injective_relativeCohomologyCup_empty_annulusClosingBlock`): the pair
$`(B, \emptyset)` of a block that a flow enters through every face has no shifted cup module.

These are the cohomological inputs of the cup-length count of rest points of a gradient-like flow in
an isolating block
({name (scope := "TauCeti.Dynamics.Flow.ExitTime.CupLength")}`TauCeti.Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`):
injectivity of cup product with $`u` on the cohomology of the block, and a map of the block to a
circle with nonzero angle class. In the generating-function proof of the Poincaré–Birkhoff theorem
the flow is the cut-off negative gradient flow of the discrete action, and the two rest points are
two fixed points of the composite twist map.

The cup products above take the pullback class on the left, $`\alpha^* v \smile u`; this is the
order of the cube-pair class and of the cup-length count. For commutative coefficients the other
order differs by the Koszul sign, $`u \smile \alpha^* v = (-1)^{jK} \alpha^* v \smile u`
({name}`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`), so
$`v \mapsto u \smile \alpha^* v` is bijective too
({forward}`TauCeti.exists_bijective_relativeCohomologyCupRight_annulusClosingBlock`).

## Main results

* {forward}`TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock`: the shifted cup
  module of the closing block.
* {forward}`TauCeti.exists_bijective_relativeCohomologyCupRight_annulusClosingBlock`: the same, with
  the relative class on the left, for commutative coefficients.
* {forward}`TauCeti.bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect`,
  {forward}`TauCeti.subsingleton_cohomology_cubeLevelSet_annulusClosingDefect`: the closing block
  has the cohomology of the circle.
* {forward}`TauCeti.not_injective_relativeCohomologyCup_empty_annulusClosingBlock`: relative to the
  empty set instead of the exit set, cup product with no class is injective on
  $`H^1(\mathbb{R} / \mathbb{Z}; \Lambda)`.
* {forward}`TauCeti.angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero`: the circle
  coordinate of the closing block has nonzero angle class.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6.
-/

public noncomputable section

open Set unitInterval

namespace TauCeti

open AlexanderSpanier

variable {F : ℕ → ℝ × ℝ → ℝ × ℝ} {n : ℕ} {P : Set ℕ} [DecidablePred (· ∈ P)]

/-- *The shifted cup module of the closing block.* Under the hypotheses of the deformation of the
closing block $`B` onto its circle of diagonal roots, with $`K` negative factors, there is a class
$`u \in H^K(B, L; \Lambda)` relative to the exit set
$`L = \pi^{-1}((\mathbb{R} / \mathbb{Z}) \times \partial[0, 1]^{n \setminus P})` such that, in every
degree $`j`, cup product with $`u` is bijective both from the pullbacks along the circle coordinate
$`\alpha (x, v, u) = x`,

$`H^j(\mathbb{R} / \mathbb{Z}; \Lambda) \to H^{j+K}(B, L; \Lambda)`,
$`v \mapsto \alpha^* v \smile u`,

and from all of $`H^j(B; \Lambda)`. -/
theorem exists_bijective_relativeCohomologyCup_annulusClosingBlock {R : Type*} [CommRing R]
    {Λ : Type*} [Ring Λ] [Algebra R Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1) :
    ∃ u : relativeCohomology R Λ
        (cubeLevelSetProj (annulusClosingDefect F n P) ⁻¹' (univ ×ˢ Cube.boundary _))
        (Fintype.card {i : Fin n // (i : ℕ) ∉ P}),
      ∀ j, Function.Bijective (fun v : cohomology R (AddCircle (1 : ℝ)) Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
            (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl ((cohomologyMap R Λ
              (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) j).hom v)
            u) ∧
        Function.Bijective fun w : cohomology R (cubeLevelSet (annulusClosingDefect F n P)) Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
            (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl w u := by
  -- The closing block is closed in the compact space of all configurations.
  have hB : cubeLevelSet (annulusClosingDefect F n P) =
      {q | Function.uncurry (annulusClosingDefect F n P) q = 0} :=
    Set.ext fun _ ↦ mem_cubeLevelSet
  have : CompactSpace (cubeLevelSet (annulusClosingDefect F n P)) := by
    rw [← isCompact_iff_compactSpace, hB]
    exact (isClosed_eq (continuous_uncurry_annulusClosingDefect hc hF) continuous_const).isCompact
  exact exists_bijective_relativeCohomologyCup_preimage_cubeBoundary
    (annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁)

/-- *The shifted cup module of the closing block, with the relative class on the left.* Under the
hypotheses of {name}`exists_bijective_relativeCohomologyCup_annulusClosingBlock` and for commutative
coefficients, there is a class $`u \in H^K(B, L; \Lambda)` such that, in every degree $`j`, cup
product with $`u` on the left of the pullbacks along the circle coordinate $`\alpha (x, v, u) = x`,

$`H^j(\mathbb{R} / \mathbb{Z}; \Lambda) \to H^{j+K}(B, L; \Lambda)`,
$`v \mapsto u \smile \alpha^* v`,

is bijective. This is deduced from
{name}`exists_bijective_relativeCohomologyCup_annulusClosingBlock` by graded commutativity,
$`u \smile \alpha^* v = (-1)^{jK} \alpha^* v \smile u`; the statement itself does not identify the
two existential classes. -/
theorem exists_bijective_relativeCohomologyCupRight_annulusClosingBlock {R : Type*} [CommRing R]
    {Λ : Type*} [CommRing Λ] [Algebra R Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1) :
    ∃ u : relativeCohomology R Λ
        (cubeLevelSetProj (annulusClosingDefect F n P) ⁻¹' (univ ×ˢ Cube.boundary _))
        (Fintype.card {i : Fin n // (i : ℕ) ∉ P}),
      ∀ j, Function.Bijective fun v : cohomology R (AddCircle (1 : ℝ)) Λ j ↦
        relativeCohomologyCupRight R Λ _ (Fintype.card {i : Fin n // (i : ℕ) ∉ P}) j
          (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) (add_comm _ _) u
          ((cohomologyMap R Λ
            (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) j).hom v) := by
  obtain ⟨u, hu⟩ := exists_bijective_relativeCohomologyCup_annulusClosingBlock (R := R) (Λ := Λ)
    hc hF hx hP hN h₀ h₁
  refine ⟨u, fun j ↦ ?_⟩
  -- Multiplication by the Koszul sign `(-1)^(jK)` is an involution.
  have hsign : Function.Bijective fun x : relativeCohomology R Λ
      (cubeLevelSetProj (annulusClosingDefect F n P) ⁻¹' (univ ×ˢ Cube.boundary _))
      (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) ↦
        (-1 : ℤ) ^ (j * Fintype.card {i : Fin n // (i : ℕ) ∉ P}) • x :=
    Function.Involutive.bijective fun x ↦ by
      rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  convert hsign.comp (hu j).1 using 1
  funext v
  exact relativeCohomologyCupRight_comm _ rfl _ _ u

/-- *The closing block has the cohomology of the circle.* Under the hypotheses of the
deformation of the closing block $`B` onto its circle of diagonal roots, pullback along the circle
coordinate $`\alpha (x, v, u) = x` is bijective in every degree {lean}`j`:

$`H^j(\mathbb{R} / \mathbb{Z}; M) \cong H^j(B; M)`, $`v \mapsto \alpha^* v`. -/
theorem bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect (R : Type*)
    [Ring R] (M : Type*) [AddCommGroup M] [Module R M]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
    (j : ℕ) :
    Function.Bijective (cohomologyMap R M
      (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) j).hom := by
  have := isCompact_iff_compactSpace.1 <|
    isCompact_cubeLevelSet (continuous_uncurry_annulusClosingDefect (P := P) hc hF)
  exact bijective_cohomologyMap_fst_comp_of_fiberHomotopyEquiv R M
    (annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁) j

/-- *The cohomology of the closing block vanishes above degree one.* Under the hypotheses of the
deformation of the closing block $`B` onto its circle of diagonal roots, $`H^m(B; \Lambda) = 0` for
$`m \ge 2`, as for the circle. -/
theorem subsingleton_cohomology_cubeLevelSet_annulusClosingDefect (R : Type*) [CommRing R]
    (Λ : Type*) [Ring Λ] [Algebra R Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
    {m : ℕ} (hm : 2 ≤ m) :
    Subsingleton (cohomology R (cubeLevelSet (annulusClosingDefect F n P)) Λ m) := by
  have := subsingleton_cohomology_addCircle (p := 1) R Λ hm
  exact (Equiv.ofBijective _
    (bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect R Λ hc hF hx hP hN
      h₀ h₁ m)).symm.subsingleton

/-- *Without its exit set the closing block has no shifted cup module.* Under the hypotheses of
{name}`TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock`, let the chain have
$`K \ge 1` negative factors and let {lean}`Λ` be nontrivial. Relative to the empty set instead of
the exit set $`L`, cup product with any class $`u \in H^K(B, \emptyset; \Lambda)` of the pullbacks
along the circle coordinate $`\alpha (x, v, u) = x` is not injective in degree one:

$`H^1(\mathbb{R} / \mathbb{Z}; \Lambda) \to H^{1+K}(B, \emptyset; \Lambda)`,
$`v \mapsto \alpha^* v \smile u`.

Indeed $`H^1(\mathbb{R} / \mathbb{Z}; \Lambda) \cong \Lambda` is nontrivial, while
$`H^{1+K}(B, \emptyset; \Lambda) \cong H^{1+K}(B; \Lambda)` vanishes, as the closing block has the
cohomology of the circle. So the shifted cup module of the closing block is a property of the pair
$`(B, L)`: it fails for an isolating block with empty exit set, such as the block of a flow entering
it through every face. -/
theorem not_injective_relativeCohomologyCup_empty_annulusClosingBlock (R : Type*) [CommRing R]
    {Λ : Type*} [Ring Λ] [Algebra R Λ] [Nontrivial Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
    (hK : 1 ≤ Fintype.card {i : Fin n // (i : ℕ) ∉ P})
    (u : relativeCohomology R Λ (∅ : Set (cubeLevelSet (annulusClosingDefect F n P)))
      (Fintype.card {i : Fin n // (i : ℕ) ∉ P})) :
    ¬ Function.Injective fun v : cohomology R (AddCircle (1 : ℝ)) Λ 1 ↦
      relativeCohomologyCup R Λ _ 1 (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
        (1 + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl ((cohomologyMap R Λ
          (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) 1).hom v) u := by
  intro hinj
  -- The target `H^{1+K}(B, ∅; Λ) ≅ H^{1+K}(B; Λ)` vanishes.
  have := subsingleton_cohomology_cubeLevelSet_annulusClosingDefect R Λ hc hF hx hP hN h₀ h₁
    (m := 1 + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) (by omega)
  have := (Equiv.ofBijective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso
    (relativeCohomologyMap R Λ (∅ : Set (cubeLevelSet (annulusClosingDefect F n P)))
      (1 + Fintype.card {i : Fin n // (i : ℕ) ∉ P})))).subsingleton
  -- The source `H¹(ℝ / ℤ; Λ) ≅ Λ` does not.
  have : Nontrivial (cohomology R (AddCircle (1 : ℝ)) Λ 1) :=
    (nonempty_linearEquiv_cohomology_one_addCircle R Λ).some.symm.toEquiv.nontrivial
  exact not_subsingleton _ hinj.subsingleton

/-- *The circle coordinate of the closing block has nonzero angle class.* Under the hypotheses of
the deformation of the closing block onto its circle of diagonal roots, the map
$`(x, v, u) \mapsto x` from the closing block to $`\mathbb{R} / \mathbb{Z}` has a continuous
section, through the diagonal roots at the negative momenta $`v = 0`, so its class in
$`H^1(B; \mathbb{R})` is nonzero. -/
theorem angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero (R : Type*) [Ring R]
    [Module R ℝ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1) :
    angleClass R (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) ≠ 0 := by
  set Φ := annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁
  refine angleClass_ne_zero_of_comp_eq_id R
    (s := Φ.invFun.comp ⟨fun x ↦ (x, 0), by fun_prop⟩)
    (ContinuousMap.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun Φ.comp_invFun (x, 0)))

end TauCeti
