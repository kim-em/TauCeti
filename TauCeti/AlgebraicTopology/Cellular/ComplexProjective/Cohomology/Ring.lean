/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.Algebra.Module.Equiv.SpanSingleton
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Divisible
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.LineSphereBundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Gysin
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomology ring of complex projective space

Let $`K` be a commutative ring. The cohomology of $`CP^n` with coefficients in $`K` is $`K` in the
degrees $`0, 2, \ldots, 2n` and zero otherwise
({name}`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`,
{name}`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd`), so all of it lies in the
even cohomology ring $`\bigoplus_i H^{2i}(CP^n; K)`
({name}`TopCat.evenSingularCohomologyGCommRing`), a commutative $`K`-algebra graded by $`i`. This
file computes its products: for every class $`c` spanning $`H^2(CP^n; K)` (one exists:
{forward}`TauCeti.ComplexProjectiveSpace.exists_span_singleton_eq_top`), the cup power $`c^i` is a
basis of $`H^{2i}(CP^n; K)` for $`i \le n`
({forward}`TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`,
{forward}`TauCeti.ComplexProjectiveSpace.smul_left_injective_of_one_pow_apply`; for the cup power
{name}`TopCat.singularCohomologyPow`,
{forward}`TauCeti.ComplexProjectiveSpace.span_singularCohomologyPow_eq_top`,
{forward}`TauCeti.ComplexProjectiveSpace.smul_left_injective_singularCohomologyPow`), and
$`c^{n+1} = 0` ({forward}`TauCeti.ComplexProjectiveSpace.of_one_pow_eq_zero_of_lt`). So the
cohomology ring is a truncated polynomial ring (Hatcher, Theorem 3.12):

$`H^*(CP^n; K) \cong K[X] / (X^{n + 1})`,  $`X \mapsto c`

({forward}`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`). With $`K = \mathbb{Z}`
this is $`\mathbb{Z}[c] / (c^{n+1})`; the finite models $`BT_n = (CP^n)^\iota` of the classifying
space of a torus are products of these spaces.

A class of $`H^{2i}(CP^n; K)`, $`i \le n`, generates it exactly when its evaluation on the generator
of $`H_{2i}(CP^n; K)` is a unit
({forward}`TauCeti.ComplexProjectiveSpace.span_singleton_eq_top_iff_isUnit`). The cup product of
generators of complementary degrees generates the top cohomology $`H^{2n}(CP^n; K)`
({forward}`TauCeti.ComplexProjectiveSpace.span_singularCup_eq_top`), a form of Poincaré duality over
any commutative ring: $`CP^n` has a homological orientation
({name}`TauCeti.ComplexProjectiveSpace.nonempty_homologicalOrientation`), capping with its
fundamental class is an isomorphism $`H^{2i}(CP^n; K) \to H_{2j}(CP^n; K)` for $`i + j = n`, and
$`\langle x \smile y, [CP^n] \rangle = \langle y, [CP^n] \frown x \rangle`.

## The argument

The products come from the *Gysin sequence* of the Hopf line
$`L = S^{2n+1} \times_{U(1)} \mathbb{C} \to CP^n`, a complex line bundle whose unit sphere bundle is
the Hopf sphere: $`x \mapsto [x, 1]` is a homeomorphism $`S^{2n+1} \simeq S(L)` over the Hopf
projection ({name}`TauCeti.ComplexProjectiveSpace.hopfLineSphereBundleHomeomorph`). The complex
orientation of $`L` gives a Thom class $`u` with coefficients in $`K`
({name}`TauCeti.VectorBundleOrientation.exists_isThomClass`), whose Thom map is bijective because
$`CP^n` is compact ({name}`TauCeti.bijective_thomMap_of_compactSpace`). For its Euler class
$`e \in H^2(CP^n; K)` the Gysin sequence
({name}`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj`)

$`H^{2i}(CP^n; K) \to H^{2i+2}(CP^n; K) \to H^{2i+2}(S^{2n+1}; K)`,  $`a \mapsto a \smile e`,

is exact, and the last group vanishes, since a sphere of odd dimension has no cohomology in positive
even degrees. So $`a \mapsto a \smile e` is onto $`H^{2i+2}(CP^n; K)` for every $`i`. Starting from
the unit class, which spans $`H^0` of the path-connected space $`CP^n`, every class of degree $`2i`
is a multiple of $`e^i`. In particular the Euler class of every Thom class of the Hopf line spans
$`H^2(CP^n; K)` ({forward}`TauCeti.ComplexProjectiveSpace.span_eulerClass_eq_top`). A class $`c`
spanning $`H^2(CP^n; K)` is a multiple of $`e` and conversely, so the powers of $`c` span as well.
Since $`H^{2i}(CP^n; K) \cong K` for $`i \le n`, a spanning class there is a basis. Above the
dimension the cohomology vanishes, so $`c^{n+1} = 0`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.12 (the cohomology ring of $`CP^n`), Section 3.3, Theorem 3.30 and Proposition 3.38
  (Poincaré duality and the cup product pairing), and Section 4.D (the Gysin sequence).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module MonoidalCategory Polynomial
open scoped DirectSum

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- The unit sphere bundle of the Hopf line, a sphere of dimension $`2n + 1`, has no cohomology in
positive even degrees. -/
private theorem isZero_singularCohomology_hopfLineSphereBundle (K : Type) [CommRing K]
    (M : ModuleCat.{0} K) {m : ℕ} (hm : Even m) (hm₀ : m ≠ 0) :
    IsZero (TopCat.singularCohomology (ModuleCat.of K K) K M
      (TopCat.of (sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ))) m) :=
  ContinuousMap.HomotopyEquiv.isZero_singularCohomology_of_sphere_of_ne K M
    (hopfLineSphereBundleHomeomorph n).symm.toHomotopyEquiv (n := 2 * n + 1)
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; ring)
    hm₀ (by rintro rfl; exact Nat.not_even_two_mul_add_one n hm)

variable {K : Type} [CommRing K]

local notation "H" K:max n:max i:max => TopCat.singularCohomology (𝟙_ (ModuleCat K)) K
  (𝟙_ (ModuleCat K)) (TopCat.of (ComplexProjectiveSpace n)) (2 * i)

/-- *The Gysin step.* For a Thom class {lean}`u` of the Hopf line, its Euler class
$`e \in H^2(CP^n; K)` satisfies $`H^{2i}(CP^n; K) \smile e = H^{2(i+1)}(CP^n; K)` for every $`i`.
The class $`e` is returned in the degree $`2 \cdot 1` of the even cohomology ring, together with the
transfer of spanning back to the Euler class in its own degree {lean}`finrank ℝ ℂ`. -/
private theorem exists_forall_exists_of_mul_of_eulerClass
    {u : (thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ)}
    (hu : IsThomClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) u) :
    ∃ e : H K n 1, (∀ (i : ℕ) (y : H K n (i + 1)),
      ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
        DirectSum.of _ (i + 1) y) ∧
      (Submodule.span K {e} = ⊤ → Submodule.span K {(eulerClass (ModuleCat.of K K) K
        (ModuleCat.of K K) ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u)} =
          ⊤) := by
  -- Read the algebraic structure of the fibres through their normed structure, the form in which
  -- the Gysin sequence of the sphere bundle takes it.
  let _ (b : ComplexProjectiveSpace n) :
      AddCommGroup (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) :=
    SeminormedAddCommGroup.toAddCommGroup
  let _ (b : ComplexProjectiveSpace n) :
      Module ℝ (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) := NormedSpace.toModule
  -- Restate the claim, so that the Thom class and its Euler class are elaborated with these fibre
  -- instances rather than the bundle's default ones. The two are definitionally equal, which is
  -- what `key u hu` checks, but the Gysin sequence below only elaborates in this form.
  suffices key : ∀ u : (thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ),
      IsThomClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) u →
      ∃ e : H K n 1, (∀ (i : ℕ) (y : H K n (i + 1)),
        ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
          DirectSum.of _ (i + 1) y) ∧
        (Submodule.span K {e} = ⊤ → Submodule.span K {(eulerClass (ModuleCat.of K K) K
          (ModuleCat.of K K) ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u)} = ⊤)
    from key u hu
  clear hu u
  intro u hu
  -- In the Gysin sequence `H²ⁱ(CPⁿ) ⟶ H²ⁱ⁺²(CPⁿ) ⟶ H²ⁱ⁺²(S²ⁿ⁺¹)` of the sphere bundle, whose first
  -- map is `a ↦ a ⌣ e`, the last group vanishes.
  have hex := fun i (h : 2 * i + finrank ℝ ℂ = 2 * (i + 1)) ↦
    exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj ℂ
      (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (𝟙_ (ModuleCat.{0} K))
      ContinuousFiberNorm.continuous_norm h u
      (bijective_thomMap_of_compactSpace _ (2 * i) (2 * (i + 1)) h hu).2
  generalize eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ
    (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u = e at hex ⊢
  clear hu u
  -- Substitute the degree `finrank ℝ ℂ = 2 * 1` of `e`, so that `e` becomes a class of `H K n 1`,
  -- the summand of index one of the even cohomology ring. The class itself is unchanged, so the
  -- spanning transfer back to the Euler class is the identity.
  have hd : finrank ℝ ℂ = 2 * 1 := Complex.finrank_real_complex
  revert e hex
  generalize finrank ℝ ℂ = d at hd ⊢
  subst hd
  intro e hex
  refine ⟨e, fun i y ↦ ?_, id⟩
  have hZ := isZero_singularCohomology_hopfLineSphereBundle (n := n) K (𝟙_ (ModuleCat.{0} K))
    (m := 2 * (i + 1)) (even_two_mul _) (by omega)
  have := ModuleCat.isZero_iff_subsingleton.1 hZ
  obtain ⟨a, ha⟩ := (hex i (by omega) y).1 (Subsingleton.elim _ _)
  refine ⟨a, ?_⟩
  rw [TopCat.of_mul_of_evenSingularCohomology, ← ha, LinearMap.flip_apply, unitors_equal]

/-- If cupping with $`e \in H^2(CP^n; K)` maps $`H^{2i}(CP^n; K)` onto $`H^{2(i+1)}(CP^n; K)` for
every {lean}`i`, the powers of {lean}`e` span every even degree. -/
private theorem span_of_one_pow_apply_eq_top_of_forall_exists {e : H K n 1} :
    (∀ (i : ℕ) (y : H K n (i + 1)),
      ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
        DirectSum.of _ (i + 1) y) →
    ∀ i, Submodule.span K {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 e ^ i) i} = ⊤ := by
  intro he i
  -- Every class of degree `2 i` is `r • eⁱ`, by induction on `i`.
  have key : ∀ i (y : H K n i), ∃ r : K,
      DirectSum.of (fun i ↦ (H K n i : Type)) i y = r • DirectSum.of _ 1 e ^ i := by
    intro i
    induction i with
    | zero =>
      intro y
      obtain ⟨x₀⟩ := (inferInstance : PathConnectedSpace (ComplexProjectiveSpace n)).nonempty
      have h0 := eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ y
      refine ⟨singularCohomologyZeroEval x₀ y, ?_⟩
      rw [pow_zero, TopCat.one_evenSingularCohomology, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (fun i ↦ (H K n i : Type)) 0) h0
    | succ i ih =>
      intro y
      obtain ⟨a, ha⟩ := he i y
      obtain ⟨r, hr⟩ := ih a
      refine ⟨r, ?_⟩
      rw [← ha, hr, pow_succ, smul_mul_assoc]
  refine eq_top_iff.2 fun y _ ↦ Submodule.mem_span_singleton.2 ?_
  obtain ⟨r, hr⟩ := key i y
  refine ⟨r, ?_⟩
  rw [← DirectSum.smul_apply, ← hr, DirectSum.of_eq_same]

/-- *The Euler class of the Hopf line spans $`H^2(CP^n; K)`*: for every Thom class {lean}`u` of the
Hopf line $`S^{2n+1} \times_{U(1)} \mathbb{C} \to CP^n` with coefficients in {lean}`K`, its Euler
class, of degree {lean}`finrank ℝ ℂ = 2`, generates the cohomology of $`CP^n` in that degree. -/
theorem span_eulerClass_eq_top
    {u : (thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ)}
    (hu : IsThomClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) u) :
    Submodule.span K {(eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ
      (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u)} = ⊤ := by
  obtain ⟨e, he, hspan⟩ := exists_forall_exists_of_mul_of_eulerClass hu
  exact hspan (by simpa using span_of_one_pow_apply_eq_top_of_forall_exists he 1)

/-- Some class $`e \in H^2(CP^n; K)`, the Euler class of the Hopf line, has powers spanning every
even degree. -/
private theorem exists_forall_span_of_one_pow_apply_eq_top :
    ∃ e : H K n 1, ∀ i, Submodule.span K
      {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 e ^ i) i} = ⊤ := by
  -- The complex orientation of the Hopf line gives it a Thom class.
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass (F := ℂ)
    (E := AssociatedBundle Circle (MapFiber (mk n)) ℂ)
    (by simp [Complex.finrank_real_complex]) (VectorBundleOrientation.complex ℂ _) K
  obtain ⟨e, he, -⟩ := exists_forall_exists_of_mul_of_eulerClass hu
  exact ⟨e, span_of_one_pow_apply_eq_top_of_forall_exists he⟩

/-- *The cohomology $`H^{2i}(CP^n; K)` is generated by a single class*, in every degree $`2i`: for
$`i \le n` it is free of rank one, and above the dimension it vanishes. -/
theorem exists_span_singleton_eq_top (i : ℕ) : ∃ c : H K n i, Submodule.span K {c} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_span_of_one_pow_apply_eq_top (n := n) (K := K)
  exact ⟨_, he i⟩

/-- *The generators of $`H^{2i}(CP^n; K)`.* For $`i \le n`, a class generates the free module
$`H^{2i}(CP^n; K)` of rank one exactly when its evaluation on the generator of $`H_{2i}(CP^n; K)`
({name}`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`) is a unit. -/
theorem span_singleton_eq_top_iff_isUnit {i : ℕ} (hi : i ≤ n) {x : H K n i} :
    Submodule.span K {x} = ⊤ ↔ IsUnit (singularCohomologyEquivSelf K (ModuleCat.of K K) hi x) :=
  LinearEquiv.span_singleton_eq_top_iff_isUnit _

/-- *The powers of a generator of $`H^2(CP^n; K)` span the even cohomology.* If {lean}`c` spans
$`H^2(CP^n; K)`, then $`c^i` spans $`H^{2i}(CP^n; K)` for every {lean}`i`. -/
theorem span_of_one_pow_apply_eq_top {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (i : ℕ) :
    Submodule.span K {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_span_of_one_pow_apply_eq_top (n := n) (K := K)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hc ▸ Submodule.mem_top : e ∈ _)
  refine eq_top_iff.2 ((he i).symm.le.trans (Submodule.span_singleton_le_iff_mem _ _ |>.2 ?_))
  rw [DirectSum.of_smul, _root_.smul_pow, DirectSum.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The cohomology $`H^{2i}(CP^n; K)` vanishes above the dimension, for $`n < i`. -/
private theorem eq_zero_of_lt {i : ℕ} (hi : n < i) (y : H K n i) : y = 0 :=
  (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_of_lt (𝟙_ (ModuleCat K))
    (𝟙_ (ModuleCat K)) (by omega : 2 * n < 2 * i))).elim y 0

/-- *The powers of a class of $`H^2(CP^n; K)` vanish above the dimension*: $`c^d = 0` in the even
cohomology ring for $`n < d`, since $`H^{2d}(CP^n; K) = 0`. -/
theorem of_one_pow_eq_zero_of_lt (c : H K n 1) {d : ℕ} (hd : n < d) :
    DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d = 0 := by
  rw [DirectSum.of_one_pow_eq_of_apply,
    eq_zero_of_lt hd ((DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d) d), map_zero]

/-- *The powers of a generator of $`H^2(CP^n; K)` are free up to the dimension.* If {lean}`c` spans
$`H^2(CP^n; K)` and $`i \le n`, then $`r \mapsto r \cdot c^i` is injective, so $`c^i` is a basis of
$`H^{2i}(CP^n; K) \cong K`. -/
theorem smul_left_injective_of_one_pow_apply {c : H K n 1} (hc : Submodule.span K {c} = ⊤) {i : ℕ}
    (hi : i ≤ n) :
    Function.Injective fun r : K ↦ r • (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i := by
  set x := (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i
  let φ := singularCohomologyEquivSelf K (𝟙_ (ModuleCat K)) (n := n) hi
  -- `x` spans `H²ⁱ ≅ K`, so some `s` satisfies `s • φ x = 1`.
  obtain ⟨s, hs⟩ : ∃ s : K, s • φ x = 1 := by
    obtain ⟨y, hy⟩ := φ.surjective (1 : K)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_of_one_pow_apply_eq_top hc i) ▸ Submodule.mem_top : y ∈ _)
    exact ⟨s, (φ.map_smul s x).symm.trans hy⟩
  intro r r' h
  have h' := congrArg (fun y ↦ s • φ y) h
  simp only [map_smul, smul_comm s, hs] at h'
  simpa using h'

/-- *The cup powers of a generator of $`H^2(CP^n; K)` span the even cohomology.* If {lean}`c` spans
$`H^2(CP^n; K)`, then the cup power $`c^i` ({name}`TopCat.singularCohomologyPow`) spans
$`H^{2i}(CP^n; K)` for every {lean}`i`. -/
theorem span_singularCohomologyPow_eq_top {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (i : ℕ) :
    Submodule.span K {TopCat.singularCohomologyPow c i (mul_comm i 2)} = ⊤ := by
  rw [TopCat.singularCohomologyPow_eq_of_one_pow_apply]
  exact span_of_one_pow_apply_eq_top hc i

/-- *The cup powers of a generator of $`H^2(CP^n; K)` are free up to the dimension.* If {lean}`c`
spans $`H^2(CP^n; K)` and $`i \le n`, then $`r \mapsto r \cdot c^i` is injective for the cup power
$`c^i` ({name}`TopCat.singularCohomologyPow`), so $`c^i` is a basis of $`H^{2i}(CP^n; K) \cong K`.
-/
theorem smul_left_injective_singularCohomologyPow {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    {i : ℕ} (hi : i ≤ n) :
    Function.Injective fun r : K ↦ r • TopCat.singularCohomologyPow c i (mul_comm i 2) := by
  rw [TopCat.singularCohomologyPow_eq_of_one_pow_apply]
  exact smul_left_injective_of_one_pow_apply hc hi

/-- *The powers of a generator of $`H^2(CP^n; K)` vanish exactly above the dimension.* For a class
{lean}`c` spanning $`H^2(CP^n; K)`, over a nontrivial ring, $`c^d = 0` in the even cohomology ring
exactly when $`n < d`. -/
theorem of_one_pow_eq_zero_iff [Nontrivial K] {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    {d : ℕ} : DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d = 0 ↔ n < d := by
  refine ⟨fun h ↦ not_le.1 fun hd ↦ one_ne_zero (smul_left_injective_of_one_pow_apply hc hd ?_),
    of_one_pow_eq_zero_of_lt c⟩
  simp [h]

/-- The polynomials in a generator {lean}`c` of $`H^2(CP^n; K)` exhaust the even cohomology ring. -/
theorem surjective_aeval_of_one {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    Function.Surjective (aeval (R := K) (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c)) :=
  DirectSum.surjective_aeval_of_one (span_of_one_pow_apply_eq_top hc)

/-- The relations among the powers of a generator {lean}`c` of $`H^2(CP^n; K)` are the multiples of
$`c^{n+1} = 0`: the kernel of evaluation at {lean}`c` is generated by $`X^{n + 1}`. -/
theorem ker_aeval_of_one {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    RingHom.ker (aeval (R := K) (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) :
        K[X] →+* ⨁ i, (H K n i : Type)) = Ideal.span {X ^ (n + 1)} :=
  DirectSum.ker_aeval_of_one (of_one_pow_eq_zero_of_lt c (Nat.lt_succ_self n)) fun _ ↦
    smul_left_injective_of_one_pow_apply hc

/-- *The cohomology ring of complex projective space is a truncated polynomial ring*: for a class
{lean}`c` spanning $`H^2(CP^n; K)`, evaluating polynomials at {lean}`c` is an isomorphism of
{lean}`K`-algebras $`K[X] / (X^{n + 1}) \simeq \bigoplus_i H^{2i}(CP^n; K)`. -/
def evenSingularCohomologyAlgEquiv {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    (K[X] ⧸ Ideal.span {(X : K[X]) ^ (n + 1)}) ≃ₐ[K] ⨁ i, (H K n i : Type) :=
  DirectSum.truncatedPolynomialAlgEquiv (surjective_aeval_of_one hc)
    (of_one_pow_eq_zero_of_lt c (Nat.lt_succ_self n)) fun _ ↦
      smul_left_injective_of_one_pow_apply hc

/-- The isomorphism $`K[X] / (X^{n + 1}) \simeq H^*(CP^n; K)` evaluates a polynomial at {lean}`c`.
-/
@[simp]
theorem evenSingularCohomologyAlgEquiv_mk {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    (p : K[X]) :
    evenSingularCohomologyAlgEquiv hc (Ideal.Quotient.mk _ p) =
      aeval (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) p :=
  DirectSum.truncatedPolynomialAlgEquiv_mk ..

/-! ### Poincaré duality -/

/-- *The cup product of generators of complementary degrees generates the top cohomology of
$`CP^n`*, a form of Poincaré duality over any commutative ring {lean}`K`: for $`i + j = n`, if
{lean}`x` generates $`H^{2i}(CP^n; K)` and {lean}`y` generates $`H^{2j}(CP^n; K)`, then
$`x \smile y` generates $`H^{2n}(CP^n; K)`.
-/
theorem span_singularCup_eq_top {i j : ℕ}
    {x : (TopCat.of (ComplexProjectiveSpace (i + j))).singularCohomology (𝟙_ (ModuleCat K)) K
      (𝟙_ (ModuleCat K)) (2 * i)}
    {y : (TopCat.of (ComplexProjectiveSpace (i + j))).singularCohomology (𝟙_ (ModuleCat K)) K
      (𝟙_ (ModuleCat K)) (2 * j)}
    (hx : Submodule.span K {x} = ⊤) (hy : Submodule.span K {y} = ⊤) :
    Submodule.span K {((TopCat.of (ComplexProjectiveSpace (i + j))).singularCup K (λ_ _).inv
      (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm x y)} = ⊤ := by
  let X := TopCat.of (ComplexProjectiveSpace (i + j))
  have hn : finrank ℝ (Fin (i + j) → ℂ) = 2 * (i + j) := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  obtain ⟨o⟩ := nonempty_homologicalOrientation (i + j)
  set μ := o.fundamentalClassOver hn K
  have h : 2 * i + 2 * j = 2 * (i + j) := (mul_add 2 i j).symm
  -- Capping with `μ` is an isomorphism `H²ⁱ ≅ H₂ⱼ`, so `μ ⌢ x` generates `H₂ⱼ ≅ K`.
  have hcap : Submodule.span K {X.singularCapLinearMap K h μ x} = ⊤ :=
    (LinearEquiv.span_singleton_apply_eq_top_iff (LinearEquiv.ofBijective _
      (o.bijective_singularCapLinearMap_fundamentalClassOver hn K h))).2 hx
  let ψ := (singularHomologyIso (ModuleCat.of K K) (n := i + j) (i := j) (by omega)).toLinearEquiv
  have hu : IsUnit (ψ (X.singularCapLinearMap K h μ x)) :=
    ψ.span_singleton_eq_top_iff_isUnit.1 hcap
  have hc : X.singularCapLinearMap K h μ x = ψ (X.singularCapLinearMap K h μ x) • ψ.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  -- So `⟨x ⌣ y, μ⟩ = ⟨y, μ ⌢ x⟩` is a unit times the evaluation of `y`, which is a unit.
  have hP : IsUnit (X.singularCupPairing K h μ x y) := by
    rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap, hc, map_smul,
      smul_eq_mul]
    refine hu.mul ?_
    have := (span_singleton_eq_top_iff_isUnit (n := i + j) (by omega)).1 hy
    rwa [singularCohomologyEquivSelf_apply] at this
  -- This pairing is the evaluation of `x ⌣ y` on `μ`, a linear form on `H²⁽ⁱ⁺ʲ⁾ ≅ K`.
  let ev := LinearMap.applyₗ μ ∘ₗ X.singularKroneckerDual (𝟙_ (ModuleCat.{0} K)) (2 * (i + j))
  refine LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top ev
    (singularCohomologyEquivSelf K (ModuleCat.of K K) (i := i + j) le_rfl) (LinearEquiv.refl K K)
    (Ideal.span_singleton_eq_top.2 ?_)
  rwa [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, TopCat.singularKroneckerDual_apply,
    ← TopCat.singularCupPairing_apply]

end TauCeti.ComplexProjectiveSpace
