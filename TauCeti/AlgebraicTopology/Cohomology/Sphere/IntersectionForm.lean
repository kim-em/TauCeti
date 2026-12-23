/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.LinearAlgebra.QuadraticForm.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The indices of inertia of the intersection form of $`S^{d+1} \times Y`

Let $`k` be a linearly ordered field, such as $`\mathbb{R}`, and write $`H^n(Z)` for the singular
cohomology of $`Z` with coefficients in $`k`. For a homology class $`z \in H_n(X; k)` and
$`p + p = n`, the cup pairing $`(x, y) \mapsto \langle x \smile y, z \rangle` is a bilinear form on
$`H^p(X)` ({name}`TopCat.singularCupPairing` with $`q = p`). For a closed oriented four-manifold
$`X`, $`p = 2` and $`z` its fundamental class, this is the real intersection form, and its positive
index of inertia is $`b_2^+(X)`.

This file computes both indices of inertia of this form on a product $`X = S^{d+1} \times Y` with a
compact manifold $`Y` of dimension below $`2(p + d + 1)`, in degree $`p + d + 1` even. Write a class
$`x` as
$`(b, c) = \operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c` in
the slant decomposition $`H^{p+d+1}(S^{d+1} \times Y) \cong H^{p+d+1}(Y) \times H^p(Y)`
({name}`TopCat.singularCohomologySphereProdSlantEquiv`), where $`\theta \in H^{d+1}(S^{d+1})` is
dual to the standard generator. The cup square of $`x` is
$`2 \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (b \smile c)`
({name}`TopCat.singularCup_self_eq_two_smul_of_compactSpace`), so the quadratic form of the cup
pairing is

$`\langle x \smile x, z \rangle = 2 \psi_z(b, c)`,
$`\psi_z(b, c) = \langle \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (b \smile c), z \rangle`

({forward}`TopCat.singularCupPairing_apply_self_sphere`), with $`\psi_z` the pairing of
$`H^{p+d+1}(Y)` with $`H^p(Y)` given by {forward}`TopCat.sphereProdCupPairing`. This is twice the
quadratic form of a pairing, so when $`H^{p+d+1}(Y)` and $`H^p(Y)` are finite dimensional both of
its indices of inertia are the rank of $`\psi_z` ({name}`TauCeti.sigPos_dualProd_comp_prodMap`):

* {forward}`TopCat.sigPos_singularCupPairing_sphere`,
  {forward}`TopCat.sigNeg_singularCupPairing_sphere`: both indices of inertia of the cup pairing
  against $`z` are the rank of $`\psi_z`;
* {forward}`TopCat.sigPos_singularCupPairing_sphere_of_injective_flip`,
  {forward}`TopCat.sigNeg_singularCupPairing_sphere_of_injective_flip`: if every nonzero
  $`c \in H^p(Y)` pairs nontrivially with some $`b` under $`\psi_z`, both indices are
  $`\dim H^p(Y)`.

When $`z = [S^{d+1}] \times y` is the homology cross product of the standard generator of
$`H^{d+1}(S^{d+1}; k)` with a class $`y` of $`Y`, read with coefficients $`k`, the pairing $`\psi_z`
is the cup pairing $`(b, c) \mapsto \langle b \smile c, y \rangle` of $`Y`, with no sign
({forward}`TopCat.sphereProdCupPairing_singularHomologyCross`). This follows from
$`\langle \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* \beta, [S^{d+1}] \times y \rangle = \langle \theta, [S^{d+1}] \rangle \langle \beta, y \rangle = \langle \beta, y \rangle`
({name}`TopCat.singularKronecker_singularCup_fst_snd_singularHomologyCross`). So both indices of
inertia against $`[S^{d+1}] \times y` are the rank of this pairing of $`Y`, and they are
$`\dim H^p(Y)` when it is nondegenerate on $`H^p(Y)`
({forward}`TopCat.sigPos_singularCupPairing_sphere_singularHomologyCross_of_injective_flip`,
{forward}`TopCat.sigNeg_singularCupPairing_sphere_singularHomologyCross_of_injective_flip`).

For a closed oriented three-manifold $`Y`, $`d = 0`, $`p = 1`, $`k = \mathbb{R}` and $`y = [Y]`, the
pairing of $`Y` is the Poincaré duality pairing $`(b, c) \mapsto \langle b \smile c, [Y] \rangle` of
$`H^2(Y; \mathbb{R})` with $`H^1(Y; \mathbb{R})`. It is then perfect, and once $`[S^1] \times [Y]`
is known to be a fundamental class of $`S^1 \times Y` the theorems say
$`b_2^+(S^1 \times Y) = b_2^-(S^1 \times Y) = b_1(Y)`. Poincaré duality on $`Y` is not proved here,
so the nondegeneracy of the pairing of $`Y` is a hypothesis; nor is it proved here that
$`[S^1] \times [Y]` is a fundamental class of $`S^1 \times Y`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (cup products) and Section 3.3 (Poincaré duality).
* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Module

universe w

namespace TopCat

variable {k : Type w}

section CommRing

variable [CommRing k]

/-- *The pairing of $`H^{p+d+1}(Y)` with $`H^p(Y)` cut out by a class of $`S^{d+1} \times Y`*: for a
homology class {lean}`z` of $`S^{d+1} \times Y` of degree $`2(p + d + 1)`, the pairing
$`(b, c) \mapsto \langle \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (b \smile c), z \rangle`,
where $`\theta \in H^{d+1}(S^{d+1}; k)` is dual to the standard generator. When {lean}`Y` is a
compact manifold of dimension below $`2(p + d + 1)` and $`p + d + 1` is even, twice its value at the
slant components $`(b, c)` of a class $`x` is $`\langle x \smile x, z \rangle`
({forward}`TopCat.singularCupPairing_apply_self_sphere`). -/
def sphereProdCupPairing (Y : TopCat.{w}) (d p : ℕ)
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ Y)) :
    Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)) →ₗ[k]
      Dual k (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :=
  (Y.singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) p (p + p + (d + 1)) (by omega)).compr₂
    ((sphere.{w} (d + 1) ⊗ Y).singularCupPairing k (by omega) z
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y) (d + 1)
          (TauCeti.singularCohomologyTopCatSphereGenerator k d)) ∘ₗ
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) (p + p + (d + 1))).hom)

@[simp]
lemma sphereProdCupPairing_apply (Y : TopCat.{w}) (d p : ℕ)
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ Y))
    (b : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))
    (c : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    sphereProdCupPairing Y d p z b c =
      (sphere.{w} (d + 1) ⊗ Y).singularCupPairing k (by omega) z
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y) (d + 1)
          (TauCeti.singularCohomologyTopCatSphereGenerator k d))
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) (p + p + (d + 1))
          (Y.singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) p (p + p + (d + 1)) (by omega)
            b c)) :=
  (rfl)

/-- *$`\psi_z` on a cross product with the sphere generator is the cup pairing of {lean}`Y`*: let
$`z = [S^{d+1}] \times y` be the homology cross product of the standard generator $`[S^{d+1}]` of
$`H^{d+1}(S^{d+1}; k)` with a class {lean}`y` of {lean}`Y`, read with coefficients {lean}`k` instead
of $`k \otimes k`. Then $`\psi_z(b, c) = \langle b \smile c, y \rangle`, with no sign. For {lean}`y`
the fundamental class of a closed oriented three-manifold {lean}`Y`, $`d = 0` and $`p = 1`, this is
the Poincaré duality pairing of $`H^2(Y)` with $`H^1(Y)`. -/
@[simp]
theorem sphereProdCupPairing_singularHomologyCross (Y : TopCat.{w}) (d p : ℕ)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y) :
    sphereProdCupPairing Y d p
        (((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).map
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (sphere.{w} (d + 1) ⊗ Y)
          (singularHomologyCross (sphere.{w} (d + 1)) Y (𝟙_ (ModuleCat.{w} k))
            (𝟙_ (ModuleCat.{w} k)) (d + 1) (p + p + (d + 1)) (p + p + (d + 1) + (d + 1))
            (by omega) (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ y))) =
      Y.singularCupPairing k (p := p + (d + 1)) (q := p) (by omega) y := by
  ext b c
  rw [sphereProdCupPairing_apply, singularCupPairing_apply,
    singularKronecker_singularCup_fst_snd_singularHomologyCross,
    TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator, one_mul,
    singularCupPairing_apply]

variable {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M]

/-- *The quadratic form of the cup pairing on $`S^{d+1} \times Y`*: if $`Y` is a compact manifold of
dimension below $`2(p + d + 1)` and $`p + d + 1` is even, then for every class {lean}`x` of
$`S^{d+1} \times Y` of degree $`p + d + 1`, with slant components $`(b, c)` at any point {lean}`x₀`,
$`\langle x \smile x, z \rangle = 2 \psi_z(b, c)`. -/
theorem singularCupPairing_apply_self_sphere
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] {d n p : ℕ} (x₀ : sphere.{w} (d + 1))
    (hn : finrank ℝ E = n) (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ TopCat.of M))
    (x : (sphere.{w} (d + 1) ⊗ TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1))) :
    (sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (by omega) z x x =
      2 * sphereProdCupPairing (TopCat.of M) d p z
        (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) _ x₀ p x).1
        (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) _ x₀ p x).2 := by
  rw [singularCupPairing_apply, singularCup_self_eq_two_smul_of_compactSpace x₀ hn hnp hp x,
    singularCohomologySphereProdSlantEquiv_symm_apply]
  simp [sphereProdCupPairing_apply, singularCupPairing_apply]

end CommRing

section Signature

variable [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] {M E : Type w} [TopologicalSpace M]
  [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [CompactSpace M]

omit [LinearOrder k] [IsStrictOrderedRing k] in
/-- The quadratic form of the cup pairing on $`S^{d+1} \times Y` is equivalent to twice the
quadratic form $`(b, c) \mapsto \psi_z(b, c)` of the pairing $`\psi_z`. -/
private theorem equivalent_toQuadraticMap_singularCupPairing_sphere {d n p : ℕ}
    (hn : finrank ℝ E = n) (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ TopCat.of M)) :
    (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega) z)).Equivalent
      ((2 : k) • (QuadraticForm.dualProd k _).comp
        ((sphereProdCupPairing (TopCat.of M) d p z).prodMap LinearMap.id)) := by
  obtain ⟨x₀⟩ : Nonempty (sphere.{w} (d + 1)) := inferInstance
  let e := singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) (TopCat.of M) x₀ p
  refine ⟨{ toLinearEquiv := e, map_app' := fun x ↦ ?_ }⟩
  simp [singularCupPairing_apply_self_sphere x₀ hn hnp hp z x, e]

/-- *The positive index of inertia of the cup pairing on $`S^{d+1} \times Y`*: if $`Y` is a compact
manifold of dimension below $`2(p + d + 1)`, $`p + d + 1` is even and $`H^{p+d+1}(Y)` and $`H^p(Y)`
are finite dimensional, the cup pairing $`(x, y) \mapsto \langle x \smile y, z \rangle` on
$`H^{p+d+1}(S^{d+1} \times Y)` has positive index of inertia the rank of the pairing $`\psi_z` of
$`H^{p+d+1}(Y)` with $`H^p(Y)`. -/
theorem sigPos_singularCupPairing_sphere {d n p : ℕ} (hn : finrank ℝ E = n)
    (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) p)]
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ TopCat.of M)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega) z)) =
      finrank k (LinearMap.range (sphereProdCupPairing (TopCat.of M) d p z)) := by
  rw [(equivalent_toQuadraticMap_singularCupPairing_sphere hn hnp hp z).sigPos_eq,
    QuadraticForm.sigPos_smul_of_pos _ two_pos, TauCeti.sigPos_dualProd_comp_prodMap]

/-- *The negative index of inertia of the cup pairing on $`S^{d+1} \times Y`*: under the hypotheses
of {name}`TopCat.sigPos_singularCupPairing_sphere`, the cup pairing on
$`H^{p+d+1}(S^{d+1} \times Y)` has negative index of inertia the rank of the pairing $`\psi_z`. -/
theorem sigNeg_singularCupPairing_sphere {d n p : ℕ} (hn : finrank ℝ E = n)
    (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) p)]
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ TopCat.of M)) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega) z)) =
      finrank k (LinearMap.range (sphereProdCupPairing (TopCat.of M) d p z)) := by
  rw [(equivalent_toQuadraticMap_singularCupPairing_sphere hn hnp hp z).sigNeg_eq,
    QuadraticForm.sigNeg_smul_of_pos _ two_pos, TauCeti.sigNeg_dualProd_comp_prodMap]

/-- *Positive index $`\dim H^p(Y)` for a nondegenerate pairing*: under the hypotheses of
{name}`TopCat.sigPos_singularCupPairing_sphere`, if every nonzero $`c \in H^p(Y)` pairs nontrivially
with some $`b \in H^{p+d+1}(Y)` under $`\psi_z`, as Poincaré duality gives for the fundamental class
{lean}`z` of $`S^1 \times Y` with $`Y` a closed oriented three-manifold, $`d = 0` and $`p = 1`, then
the cup pairing on $`H^{p+d+1}(S^{d+1} \times Y)` has positive index of inertia $`\dim H^p(Y)`; for
$`S^1 \times Y` this is $`b_2^+(S^1 \times Y) = b_1(Y)`. -/
theorem sigPos_singularCupPairing_sphere_of_injective_flip {d n p : ℕ} (hn : finrank ℝ E = n)
    (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) p)]
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ TopCat.of M))
    (hz : Function.Injective (sphereProdCupPairing (TopCat.of M) d p z).flip) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega) z)) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) p) := by
  rw [sigPos_singularCupPairing_sphere hn hnp hp z, ← LinearMap.finrank_range_flip,
    LinearMap.finrank_range_of_inj hz]

/-- *Negative index $`\dim H^p(Y)` for a nondegenerate pairing*: under the hypotheses of
{name}`TopCat.sigPos_singularCupPairing_sphere_of_injective_flip`, the cup pairing on
$`H^{p+d+1}(S^{d+1} \times Y)` has negative index of inertia $`\dim H^p(Y)`. -/
theorem sigNeg_singularCupPairing_sphere_of_injective_flip {d n p : ℕ} (hn : finrank ℝ E = n)
    (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) p)]
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ TopCat.of M))
    (hz : Function.Injective (sphereProdCupPairing (TopCat.of M) d p z).flip) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega) z)) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) p) := by
  rw [sigNeg_singularCupPairing_sphere hn hnp hp z, ← LinearMap.finrank_range_flip,
    LinearMap.finrank_range_of_inj hz]

/-- *Positive index $`\dim H^p(Y)` against $`[S^{d+1}] \times y`*: under the hypotheses of
{name}`TopCat.sigPos_singularCupPairing_sphere`, if every nonzero $`c \in H^p(Y)` has some
$`b \in H^{p+d+1}(Y)` with $`\langle b \smile c, y \rangle \ne 0`, then the cup pairing on
$`H^{p+d+1}(S^{d+1} \times Y)` against $`[S^{d+1}] \times y` has positive index of inertia
$`\dim H^p(Y)`. For $`y = [Y]` the fundamental class of a closed oriented three-manifold, $`d = 0`
and $`p = 1`, the hypothesis is Poincaré duality on $`Y`, and the conclusion is
$`b_2^+(S^1 \times Y) = b_1(Y)` once $`[S^1] \times [Y]` is known to be a fundamental class of
$`S^1 \times Y`, which is not proved here.
-/
theorem sigPos_singularCupPairing_sphere_singularHomologyCross_of_injective_flip {d n p : ℕ}
    (hn : finrank ℝ E = n)
    (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) p)]
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M))
    (hy : Function.Injective
      ((TopCat.of M).singularCupPairing k (p := p + (d + 1)) (q := p) (by omega) y).flip) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega)
        (((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).map
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (sphere.{w} (d + 1) ⊗ TopCat.of M)
          (singularHomologyCross (sphere.{w} (d + 1)) (TopCat.of M) (𝟙_ (ModuleCat.{w} k))
            (𝟙_ (ModuleCat.{w} k)) (d + 1) (p + p + (d + 1)) (p + p + (d + 1) + (d + 1))
            (by omega) (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ y))))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) p) := by
  rw [sigPos_singularCupPairing_sphere_of_injective_flip hn hnp hp _
    (by rwa [sphereProdCupPairing_singularHomologyCross])]

/-- *Negative index $`\dim H^p(Y)` against $`[S^{d+1}] \times y`*: under the hypotheses of
{name}`TopCat.sigPos_singularCupPairing_sphere_singularHomologyCross_of_injective_flip`, the cup
pairing on $`H^{p+d+1}(S^{d+1} \times Y)` against $`[S^{d+1}] \times y` has negative index of
inertia $`\dim H^p(Y)`. -/
theorem sigNeg_singularCupPairing_sphere_singularHomologyCross_of_injective_flip {d n p : ℕ}
    (hn : finrank ℝ E = n)
    (hnp : n < p + p + (d + 1) + (d + 1)) (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) p)]
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M))
    (hy : Function.Injective
      ((TopCat.of M).singularCupPairing k (p := p + (d + 1)) (q := p) (by omega) y).flip) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((sphere.{w} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega)
        (((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).map
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (sphere.{w} (d + 1) ⊗ TopCat.of M)
          (singularHomologyCross (sphere.{w} (d + 1)) (TopCat.of M) (𝟙_ (ModuleCat.{w} k))
            (𝟙_ (ModuleCat.{w} k)) (d + 1) (p + p + (d + 1)) (p + p + (d + 1) + (d + 1))
            (by omega) (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ y))))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) p) := by
  rw [sigNeg_singularCupPairing_sphere_of_injective_flip hn hnp hp _
    (by rwa [sphereProdCupPairing_singularHomologyCross])]

end Signature

end TopCat
