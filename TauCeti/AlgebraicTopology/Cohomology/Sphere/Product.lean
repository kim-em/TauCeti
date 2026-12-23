/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Prod
public import TauCeti.AlgebraicTopology.Cohomology.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomology of $`S^{d+1} \times Y`

Let $`k` be a commutative ring and $`M` a $`k`-module, and write $`H^n(Z; M)` for the singular
cohomology of $`Z` with coefficients in $`M`, computed from the singular chains with coefficients in
$`k`. For spaces $`X` and $`Y`, slant products by the homology of $`X` turn classes on $`X \times Y`
into classes on $`Y` ({name}`TopCat.singularSlant`); here they are taken along the multiplication
$`k \otimes k \cong k`, so that they act on $`H^n(X \times Y; M)`.

*Classes pulled back from $`Y`* (in {module}`TauCeti.AlgebraicTopology.Cohomology.Slant`). Let $`X`
be path-connected with projective homology $`H_p(X; k)`, and $`x_0 \in X`. Slanting by the class of
the point $`x_0` recovers a class pulled back from $`Y`, $`\operatorname{pr}_2^* b / [x_0] = b`
({name}`TopCat.singularSlant_singularHomology₀Section_singularCohomologyMap_snd`), and pulled-back
classes have no slant products by classes of positive degree. Conversely a class $`\varphi` whose
slant products by all classes of positive degree vanish is
$`\operatorname{pr}_2^* (\varphi / [x_0])`
({name}`TopCat.singularCohomologyMap_snd_singularSlant_of_forall_ne_zero`), because slant products
by the homology of $`X` detect the cohomology of $`X \times Y`
({name}`TopCat.eq_zero_of_forall_singularSlant_eq_zero_of_isIso`). So the image of
$`\operatorname{pr}_2^* : H^n(Y; M) \to H^n(X \times Y; M)` is cut out by the vanishing of these
slant products ({name}`TopCat.mem_range_singularCohomologyMap_snd_iff`).

*Spheres.* For $`X = S^{d+1}` the only homology of positive degree is
$`H_{d+1}(S^{d+1}; k) = k \gamma`, where $`\gamma` is the standard generator
({name}`TauCeti.singularHomologyTopCatSphereGenerator`,
{name}`TauCeti.exists_eq_smul_singularHomologyTopCatSphereGenerator`). Let
$`\theta \in H^{d+1}(S^{d+1}; k)` be the dual class
({name}`TauCeti.singularCohomologyTopCatSphereGenerator`), with $`\langle\theta, \gamma\rangle = 1`
({name}`TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator`). Slanting
$`\operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c` by $`[x_0]`
gives $`b`
({name}`TopCat.singularSlant_singularHomology₀Section_singularCohomologyMap_snd_add_singularCup`),
and slanting it by $`\gamma` gives $`c`
({name}`TopCat.singularSlant_singularCohomologyMap_snd_add_singularCup`). Then:

* a class $`\varphi \in H^{n+d+1}(S^{d+1} \times Y; M)` is pulled back from $`Y` if and only if
  $`\varphi / \gamma = 0` ({forward}`TopCat.mem_range_singularCohomologyMap_snd_sphere_iff`), and it
  is zero if moreover $`\varphi / [x_0] = 0`
  ({forward}`TopCat.eq_zero_of_singularSlant_sphere_eq_zero`);
* every such class decomposes as
  $`\varphi = \operatorname{pr}_2^* (\varphi / [x_0]) + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (\varphi / \gamma)`
  ({forward}`TopCat.singularCohomologyMap_snd_add_singularCup_sphere`), and the two slant products
  give a $`k`-linear equivalence
  $`H^{n+d+1}(S^{d+1} \times Y; M) \simeq H^{n+d+1}(Y; M) \times H^n(Y; M)` whose inverse is
  $`(b, c) \mapsto \operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c`
  ({forward}`TopCat.singularCohomologySphereProdSlantEquiv`). This is the analogue, for an arbitrary
  coefficient module $`M`, of the equivalence {name}`TopCat.singularCohomologySphereProdEquiv` with
  coefficients in $`k`; combining it with {name}`TopCat.singularCohomologySphereZeroProdEquiv` at
  $`d = 0` gives the uniform decomposition {forward}`TopCat.singularCohomologySphereTopProdEquiv`
  across all $`d \ge 0`;
* for a map $`\gamma : S^{d+1} \longrightarrow X` and $`\varphi \in H^{n+d+1}(X \times Y; M)`, the
  two components of $`(\gamma \times \mathbb{1})^* \varphi` are the restriction of $`\varphi` to the
  slice $`\{\gamma(x_0)\} \times Y`, since the slant product by a point is restriction
  ({name}`TopCat.singularSlant_singularHomology₀Section`), and, by naturality, the slant product
  $`\varphi / \gamma_* [S^{d+1}]` by the image of the standard generator $`[S^{d+1}]` (written
  $`\gamma` above), so
  $`(\gamma \times \mathbb{1})^* \varphi = \operatorname{pr}_2^* (\varphi \text{ restricted to } \{\gamma(x_0)\} \times Y) + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (\varphi / \gamma_* [S^{d+1}])`
  ({forward}`TopCat.singularCohomologyMap_tensorHom_eq_singularCohomologyMap_snd_add_singularCup_sphere`,
  stated more generally for $`\gamma \times g` with $`g : Y' \longrightarrow Y`, whose components
  are pulled back along $`g`). For a loop $`\gamma : S^1 \longrightarrow X` this expresses the
  pullback of a class on $`X \times Y` to $`S^1 \times Y` through its point and loop slant products.

*Cup products.* With coefficients $`M = k`, the decomposition turns the cup product into a
multiplication table. The generator satisfies $`\theta \smile \theta = 0`
({name}`TopCat.singularCup_singularCohomologyTopCatSphereGenerator_self`), so by the interchange law
for cross products ({name}`TopCat.singularCup_singularCohomologyMap_snd_add_singularCup`), for
$`b \in H^{p+d+1}(Y)` and $`c \in H^p(Y)`,
$`(b, c) \smile (b', c') = (b \smile b', c \smile b' + (-1)^{(d + 1)(p + d + 1)} b \smile c')`
({forward}`TopCat.singularCohomologySphereProdSlantEquiv_singularCup`). On $`H^2(S^1 \times Y)` the
cup product therefore pairs the summand pulled back from $`Y` with the summand
$`\theta \smile \operatorname{pr}_2^* H^1(Y)`, which is isotropic. When $`Y` is a compact manifold
whose dimension is below the degree of $`b \smile b'`, the component $`b \smile b'` vanishes
({forward}`TopCat.singularCohomologySphereProdSlantEquiv_singularCup_of_compactSpace`); for a closed
three-manifold $`Y` the cup product on $`H^2(S^1 \times Y)` is thus off-diagonal in the
decomposition.

*Cup squares.* For a class $`x = (b, c)` of even degree $`p + d + 1`, the two cross terms
$`c \smile b` and $`b \smile c` of $`x \smile x` agree by graded commutativity and carry the same
sign, so $`x \smile x = (b \smile b, 2 (b \smile c))`
({forward}`TopCat.singularCohomologySphereProdSlantEquiv_singularCup_self`). When $`Y` is a compact
manifold whose dimension is below the degree of $`x \smile x`, the component $`b \smile b` vanishes,
so $`x \smile x = 2 (\operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (b \smile c))`
({forward}`TopCat.singularCup_self_eq_two_smul_of_compactSpace`), and
$`\langle x \smile x, z\rangle` is divisible by $`2` for every homology class $`z`
({forward}`TopCat.two_dvd_singularKronecker_singularCup_self_of_compactSpace`). For a closed
three-manifold $`Y`, $`d = 0`, $`p = 1`, $`k = \mathbb{Z}` and $`z` a fundamental class of
$`S^1 \times Y`, this says that the intersection form of the four-manifold $`S^1 \times Y` is even:
no class of $`H^2(S^1 \times Y; \mathbb{Z})` has square $`-1`, so no class of $`S^1 \times Y` is
that of an exceptional sphere. Here homology is computed from chains with coefficients in the unit
$`k`-module, so the fundamental class of
{name (scope := "TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological")}`TauCeti.HomologicalOrientation`,
built from chains with coefficients in {lean}`ULift ℤ`, enters through the isomorphism of these
coefficient modules, which is not made here.

For the circle $`S^1` ($`d = 0`), with $`k = M = \mathbb{Z}` and $`n = 1` this is the integral
decomposition
$`H^2(S^1 \times Y; \mathbb{Z}) = \operatorname{pr}_2^* H^2(Y; \mathbb{Z}) \oplus (\theta \smile \operatorname{pr}_2^* H^1(Y; \mathbb{Z}))`
of the second cohomology of a product with a circle, torsion included; $`\theta` generates
$`H^1(S^1; \mathbb{Z})`. Under $`S^1 \cong \mathbb{R} / \mathbb{Z}`, $`\theta` corresponds to
$`\pm[ds]` for the angular form $`ds`, with the sign fixed by orientations. The module
{module -checked}`TauCeti.AlgebraicTopology.Cohomology.AddCircle` states the decomposition directly
on $`(\mathbb{R} / p\mathbb{Z}) \times Y` with the angular class $`\theta_p`, given by
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.AddCircle")}`AddCircle.angularClass` at $`p`
in place of $`\theta`, oriented by $`\langle\theta_p, [\mathbb{R} / p\mathbb{Z}]\rangle = 1` for the
circuit class $`[\mathbb{R} / p\mathbb{Z}]`
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.AddCircle")}`TopCat.singularCohomologyAddCircleProdSlantEquiv`).
The cross quotient $`H^1(Y; \mathbb{Z})` is torsion-free, which the following makes precise for any
coefficient change. A map $`g : M \longrightarrow M'` of coefficient modules which is injective
induces an injective map $`H^1(Y; M) \to H^1(Y; M')`, because $`H_0(Y; k)` is free and so
$`H^1(Y; M) = \operatorname{Hom}(H_1(Y; k), M)`
({name}`TopCat.injective_homologyMap_linearYonedaObjMap_one`). Since slant products commute with
coefficient changes ({name}`TopCat.singularSlant_linearYonedaObjMap`), a class
$`\varphi \in H^{1+d+1}(S^{d+1} \times Y; M)` whose image in $`H^{1+d+1}(S^{d+1} \times Y; M')` is
pulled back from $`Y` is itself pulled back from $`Y`
({forward}`TopCat.mem_range_singularCohomologyMap_snd_sphere_one_add_of_injective`, the case
$`n = 1` of {forward}`TopCat.mem_range_singularCohomologyMap_snd_sphere_of_injective`, which asks
for $`g` to be injective on $`H^n(Y; -)`). For $`d = 0` and $`\mathbb{Z} \to \mathbb{R}`: an
integral class of $`H^2(S^1 \times Y)` whose real class is pulled back from $`Y` is pulled back from
$`Y` integrally.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.15 and Section 3.B, the Künneth formulas.
* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6 (slant products).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)

section Sphere

variable {M}

/-- *Classes of $`S^{d+1} \times Y` pulled back from {lean}`Y`*: a class
$`\varphi \in H^{n+d+1}(S^{d+1} \times Y; M)` is pulled back from {lean}`Y` if and only if its slant
product $`\varphi / \gamma` by the standard generator $`\gamma` of $`H_{d+1}(S^{d+1}; k)` vanishes.
-/
theorem mem_range_singularCohomologyMap_snd_sphere_iff (Y : TopCat.{w}) {d n : ℕ}
    (φ : (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (n + (d + 1))) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd (sphere.{w} (d + 1)) Y)
        (n + (d + 1))).hom ↔
      singularSlant k M (sphere.{w} (d + 1)) Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n
        (n + (d + 1)) (add_comm (d + 1) n)
        (TauCeti.singularHomologyTopCatSphereGenerator k d) φ = 0 := by
  rw [mem_range_singularCohomologyMap_snd_iff]
  refine ⟨fun hφ ↦ hφ _ _ _ _ d.succ_ne_zero, fun hφ p q h x hp ↦ ?_⟩
  obtain _ | p := p
  · exact absurd rfl hp
  obtain rfl | hpd := eq_or_ne p d
  · obtain rfl : q = n := by omega
    obtain ⟨r, rfl⟩ := TauCeti.exists_eq_smul_singularHomologyTopCatSphereGenerator k p x
    rw [map_smul, LinearMap.smul_apply, hφ, smul_zero]
  · -- the homology of the sphere vanishes in the other positive degrees
    have := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne
        (𝟙_ (ModuleCat.{w} k)) (n := d + 1) (q := p) (by omega))
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- *Classes of $`S^{d+1} \times Y` are detected by two slant products*: for $`x_0 \in S^{d+1}` and
the standard generator $`\gamma` of $`H_{d+1}(S^{d+1}; k)`, a class
$`\varphi \in H^{n+d+1}(S^{d+1} \times Y; M)` with $`\varphi / [x_0] = 0` and
$`\varphi / \gamma = 0` is zero. -/
theorem eq_zero_of_singularSlant_sphere_eq_zero (Y : TopCat.{w}) {d : ℕ}
    (x₀ : sphere.{w} (d + 1)) {n : ℕ}
    (φ : (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (n + (d + 1)))
    (h₀ : singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 (n + (d + 1)) (n + (d + 1))
      (zero_add _) (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k)) φ = 0)
    (h₁ : singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n (n + (d + 1))
      (add_comm (d + 1) n) (TauCeti.singularHomologyTopCatSphereGenerator k d) φ = 0) :
    φ = 0 := by
  obtain ⟨b, rfl⟩ := (mem_range_singularCohomologyMap_snd_sphere_iff Y φ).2 h₁
  rw [singularSlant_singularHomology₀Section_singularCohomologyMap_snd] at h₀
  rw [h₀, map_zero]

variable (M)

/-- *The decomposition of the cohomology of $`S^{d+1} \times Y`*: for $`x_0 \in S^{d+1}`, the
standard generator $`\gamma` of $`H_{d+1}(S^{d+1}; k)` and the dual class
$`\theta \in H^{d+1}(S^{d+1}; k)`, $`\langle\theta, \gamma\rangle = 1`, every
$`\varphi \in H^{n+d+1}(S^{d+1} \times Y; M)` is
$`\operatorname{pr}_2^* (\varphi / [x_0]) + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (\varphi / \gamma)`.
-/
theorem singularCohomologyMap_snd_add_singularCup_sphere (Y : TopCat.{w}) {d : ℕ}
    (x₀ : sphere.{w} (d + 1)) {n : ℕ}
    (φ : (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (n + (d + 1))) :
    TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) (n + (d + 1))
        (singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 (n + (d + 1)) (n + (d + 1))
          (zero_add _) (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k)) φ) +
      (sphere.{w} (d + 1) ⊗ Y).singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
        (d + 1) n (n + (d + 1)) (add_comm (d + 1) n)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y) (d + 1)
          (TauCeti.singularCohomologyTopCatSphereGenerator k d))
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) n
          (singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n (n + (d + 1))
            (add_comm (d + 1) n) (TauCeti.singularHomologyTopCatSphereGenerator k d) φ)) = φ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_singularSlant_sphere_eq_zero Y x₀ _ ?_ ?_
  · rw [map_sub, singularSlant_singularHomology₀Section_singularCohomologyMap_snd_add_singularCup
      M _ Y x₀ _ d.succ_ne_zero, sub_self]
  · rw [map_sub, singularSlant_singularCohomologyMap_snd_add_singularCup M _ Y _ d.succ_ne_zero,
      TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator, one_smul, sub_self]

/-- *The cohomology of $`S^{d+1} \times Y`*: for $`x_0 \in S^{d+1}`, the slant products by the class
of {lean}`x₀` and by the standard generator $`\gamma` of $`H_{d+1}(S^{d+1}; k)` give a
{lean}`k`-linear equivalence
$`H^{n+d+1}(S^{d+1} \times Y; M) \simeq H^{n+d+1}(Y; M) \times H^n(Y; M)`. Its inverse sends
$`(b, c)` to
$`\operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c`, where
$`\theta \in H^{d+1}(S^{d+1}; k)` is dual to $`\gamma`
({name}`TopCat.singularCohomologyMap_snd_add_singularCup_sphere`). -/
def singularCohomologySphereProdSlantEquiv (Y : TopCat.{w}) {d : ℕ} (x₀ : sphere.{w} (d + 1))
    (n : ℕ) :
    (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
        (n + (d + 1)) ≃ₗ[k]
      Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + (d + 1)) ×
        Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n where
  toFun φ :=
    (singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 (n + (d + 1)) (n + (d + 1))
        (zero_add _) (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k)) φ,
      singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n (n + (d + 1))
        (add_comm (d + 1) n) (TauCeti.singularHomologyTopCatSphereGenerator k d) φ)
  map_add' φ ψ := by simp
  map_smul' r φ := by simp
  invFun bc :=
    TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) (n + (d + 1)) bc.1 +
      (sphere.{w} (d + 1) ⊗ Y).singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
        (d + 1) n (n + (d + 1)) (add_comm (d + 1) n)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y) (d + 1)
          (TauCeti.singularCohomologyTopCatSphereGenerator k d))
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) n bc.2)
  left_inv φ := singularCohomologyMap_snd_add_singularCup_sphere M Y x₀ φ
  right_inv bc := Prod.ext
    (singularSlant_singularHomology₀Section_singularCohomologyMap_snd_add_singularCup M _ Y x₀ _
      d.succ_ne_zero _ _ _)
    ((singularSlant_singularCohomologyMap_snd_add_singularCup M _ Y _ d.succ_ne_zero _ _ _
      _).trans (by rw [TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator,
        one_smul]))

/-- The decomposition of $`H^{n+d+1}(S^{d+1} \times Y; M)` records the slant products by the class
of {lean}`x₀` and by the standard generator of $`H_{d+1}(S^{d+1}; k)`. -/
@[simp]
lemma singularCohomologySphereProdSlantEquiv_apply (Y : TopCat.{w}) {d : ℕ}
    (x₀ : sphere.{w} (d + 1)) (n : ℕ)
    (φ : (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (n + (d + 1))) :
    singularCohomologySphereProdSlantEquiv M Y x₀ n φ =
      (singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 (n + (d + 1)) (n + (d + 1))
          (zero_add _) (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k)) φ,
        singularSlant k M _ Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n (n + (d + 1))
          (add_comm (d + 1) n) (TauCeti.singularHomologyTopCatSphereGenerator k d) φ) :=
  (rfl)

/-- The inverse of the decomposition of $`H^{n+d+1}(S^{d+1} \times Y; M)` sends $`(b, c)` to
$`\operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c`. -/
@[simp]
lemma singularCohomologySphereProdSlantEquiv_symm_apply (Y : TopCat.{w}) {d : ℕ}
    (x₀ : sphere.{w} (d + 1)) (n : ℕ)
    (bc : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + (d + 1)) ×
      Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    (singularCohomologySphereProdSlantEquiv M Y x₀ n).symm bc =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) (n + (d + 1)) bc.1 +
        (sphere.{w} (d + 1) ⊗ Y).singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
          (d + 1) n (n + (d + 1)) (add_comm (d + 1) n)
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y) (d + 1)
            (TauCeti.singularCohomologyTopCatSphereGenerator k d))
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) n bc.2) :=
  (rfl)

/-- *The slant decomposition of a class pulled back along a sphere*: for maps
$`\gamma : S^{d+1} \longrightarrow X` and $`g : Y' \longrightarrow Y` and
$`\varphi \in H^{n+d+1}(X \times Y; M)`, the components of $`(\gamma \times g)^* \varphi` in the
decomposition of $`H^{n+d+1}(S^{d+1} \times Y'; M)` at {lean}`x₀` are the pullback of {lean}`φ`
along $`y' \mapsto (\gamma x_0, g y')` and the pullback along {lean}`g` of the slant product
$`\varphi / \gamma_* [S^{d+1}]` by the image of the standard generator. For $`g = \mathbb{1}_Y` the
first component is the restriction of {lean}`φ` to the slice $`\{\gamma(x_0)\} \times Y`. -/
theorem singularCohomologySphereProdSlantEquiv_singularCohomologyMap_tensorHom
    {X Y Y' : TopCat.{w}} {d : ℕ} (γ : TopCat.sphere.{w} (d + 1) ⟶ X) (g : Y' ⟶ Y)
    (x₀ : TopCat.sphere.{w} (d + 1)) (n : ℕ)
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + (d + 1))) :
    singularCohomologySphereProdSlantEquiv M Y' x₀ n
        (TopCat.singularCohomologyMap (γ ⊗ₘ g) (n + (d + 1)) φ) =
      (TopCat.singularCohomologyMap
          (CartesianMonoidalCategory.lift (ofHom (ContinuousMap.const Y' (γ x₀))) g)
          (n + (d + 1)) φ,
        TopCat.singularCohomologyMap g n
          (singularSlant k M X Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n (n + (d + 1))
            (add_comm (d + 1) n)
            (((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ _)).map γ
              (TauCeti.singularHomologyTopCatSphereGenerator k d)) φ)) := by
  have hg : g ≫ CartesianMonoidalCategory.lift (ofHom (ContinuousMap.const Y (γ x₀))) (𝟙 Y) =
      CartesianMonoidalCategory.lift (ofHom (ContinuousMap.const Y' (γ x₀))) g := by
    -- a constant map precomposed with `g` is constant
    exact CartesianMonoidalCategory.hom_ext _ _ (TopCat.ext fun _ ↦ by simp) (by simp)
  refine Prod.ext ?_ ?_
  · -- `γ` sends the point class of `x₀` to that of `γ x₀`, where slanting is restriction
    have hx₀ : ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj (𝟙_ _)).map γ
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k)) =
          TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) (γ x₀) (1 : k) := by
      simp [← ConcreteCategory.comp_apply]
    simp only [singularCohomologySphereProdSlantEquiv_apply]
    rw [singularSlant_naturality, hx₀,
      singularSlant_singularHomology₀Section M X Y _ _ _ _ (fun s ↦ by simp), ← hg,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  · -- slanting by the generator commutes with pulling back along `γ × g`
    exact singularSlant_naturality M γ g _ _ _ _ _ _ φ

/-- *A class pulled back along a sphere*: for maps $`\gamma : S^{d+1} \longrightarrow X` and
$`g : Y' \longrightarrow Y`, a point $`x_0 \in S^{d+1}` and $`\varphi \in H^{n+d+1}(X \times Y; M)`,
$`(\gamma \times g)^* \varphi = \operatorname{pr}_2^* (\iota^* \varphi) + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* g^* (\varphi / \gamma_* [S^{d+1}])`,
where $`\iota : y' \mapsto (\gamma x_0, g y')` and $`\theta` is dual to the standard generator
$`[S^{d+1}]` of $`H_{d+1}(S^{d+1}; k)`. For $`g = \mathbb{1}_Y`, $`\iota` is the inclusion of the
slice through {lean}`γ x₀`; for a loop {lean}`γ` ($`d = 0`) and a line bundle $`U` on $`X \times Y`,
the restriction of $`c_1(U)` to $`S^1 \times Y` is thus determined by the point class of $`U` and
its loop class $`c_1(U) / \gamma_* [S^1]`. -/
theorem singularCohomologyMap_tensorHom_eq_singularCohomologyMap_snd_add_singularCup_sphere
    {X Y Y' : TopCat.{w}} {d : ℕ} (γ : TopCat.sphere.{w} (d + 1) ⟶ X) (g : Y' ⟶ Y)
    (x₀ : TopCat.sphere.{w} (d + 1)) {n : ℕ}
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + (d + 1))) :
    TopCat.singularCohomologyMap (γ ⊗ₘ g) (n + (d + 1)) φ =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y') (n + (d + 1))
          (TopCat.singularCohomologyMap
            (CartesianMonoidalCategory.lift (ofHom (ContinuousMap.const Y' (γ x₀))) g)
            (n + (d + 1)) φ) +
        (TopCat.sphere.{w} (d + 1) ⊗ Y').singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
          (λ_ M).hom (d + 1) n (n + (d + 1)) (add_comm (d + 1) n)
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y') (d + 1)
            (TauCeti.singularCohomologyTopCatSphereGenerator k d))
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y') n
            (TopCat.singularCohomologyMap g n
              (singularSlant k M X Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom (d + 1) n (n + (d + 1))
                (add_comm (d + 1) n)
                (((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ _)).map γ
                  (TauCeti.singularHomologyTopCatSphereGenerator k d)) φ))) := by
  rw [← (singularCohomologySphereProdSlantEquiv M Y' x₀ n).symm_apply_apply
      (TopCat.singularCohomologyMap (γ ⊗ₘ g) (n + (d + 1)) φ),
    singularCohomologySphereProdSlantEquiv_singularCohomologyMap_tensorHom,
    singularCohomologySphereProdSlantEquiv_symm_apply]

/-- *The cohomology of $`S^d \times Y` across all sphere dimensions $`d \ge 0`*: a {lean}`k`-linear
equivalence $`H^{n+d}(S^d \times Y; M) \simeq H^{n+d}(Y; M) \times H^n(Y; M)`, given by
{name}`TopCat.singularCohomologySphereZeroProdEquiv` for $`d = 0` and
{name}`TopCat.singularCohomologySphereProdSlantEquiv` at {lean}`TauCeti.sphereBasePoint d` for
$`d + 1`. In every dimension $`d \ge 0`, its inverse sends $`(b, c)` to
$`\operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c`, where
$`\theta \in H^d(S^d; k)` is {name}`TauCeti.singularCohomologyTopCatSphereTopClass`. -/
def singularCohomologySphereTopProdEquiv (Y : TopCat.{w}) :
    (d : ℕ) → (n : ℕ) →
      (sphere.{w} d ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + d) ≃ₗ[k]
        Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + d) ×
          Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n
  | 0, n => singularCohomologySphereZeroProdEquiv M Y n
  | d + 1, n => singularCohomologySphereProdSlantEquiv M Y (TauCeti.sphereBasePoint d) n

/-- For $`d = 0`, {name}`TopCat.singularCohomologySphereTopProdEquiv` is
{name}`TopCat.singularCohomologySphereZeroProdEquiv`. -/
@[simp]
lemma singularCohomologySphereTopProdEquiv_zero (Y : TopCat.{w}) (n : ℕ) :
    singularCohomologySphereTopProdEquiv M Y 0 n =
      singularCohomologySphereZeroProdEquiv M Y n :=
  (rfl)

/-- For $`d + 1`, {name}`TopCat.singularCohomologySphereTopProdEquiv` is
{name}`TopCat.singularCohomologySphereProdSlantEquiv` at {lean}`TauCeti.sphereBasePoint d`. -/
@[simp]
lemma singularCohomologySphereTopProdEquiv_succ (Y : TopCat.{w}) (d n : ℕ) :
    singularCohomologySphereTopProdEquiv M Y (d + 1) n =
      singularCohomologySphereProdSlantEquiv M Y (TauCeti.sphereBasePoint d) n :=
  (rfl)

/-- For every $`d \ge 0`, the inverse of {name}`TopCat.singularCohomologySphereTopProdEquiv` sends
$`(b, c)` to
$`\operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c`, where
$`\theta` = {lean}`TauCeti.singularCohomologyTopCatSphereTopClass k d`. -/
@[simp]
lemma singularCohomologySphereTopProdEquiv_symm_apply (Y : TopCat.{w}) (d n : ℕ)
    (bc : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + d) ×
      Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    (singularCohomologySphereTopProdEquiv M Y d n).symm bc =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) (n + d) bc.1 +
        (sphere.{w} d ⊗ Y).singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
          d n (n + d) (add_comm d n)
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ Y) d
            (TauCeti.singularCohomologyTopCatSphereTopClass k d))
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) n bc.2) := by
  cases d with
  | zero =>
    rw [singularCohomologySphereTopProdEquiv_zero,
      singularCohomologySphereZeroProdEquiv_symm_apply,
      TauCeti.singularCohomologyTopCatSphereTopClass_zero]
    rfl
  | succ d =>
    rw [singularCohomologySphereTopProdEquiv_succ,
      singularCohomologySphereProdSlantEquiv_symm_apply,
      TauCeti.singularCohomologyTopCatSphereTopClass_succ]

end Sphere

section Coefficients

variable {M}

/-- *Pulled-back classes of $`S^{d+1} \times Y` under a change of coefficients*: let
$`g : M \longrightarrow M'` induce an injective map $`H^n(Y; M) \to H^n(Y; M')`. If the image of
$`\varphi \in H^{n+d+1}(S^{d+1} \times Y; M)` in $`H^{n+d+1}(S^{d+1} \times Y; M')` is pulled back
from {lean}`Y`, then so is {lean}`φ`. -/
theorem mem_range_singularCohomologyMap_snd_sphere_of_injective (Y : TopCat.{w}) {d n : ℕ}
    {M' : ModuleCat.{w} k} (g : M ⟶ M')
    (hg : Function.Injective (homologyMap (((toSSet.obj Y).chainComplex
      (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) n))
    (φ : (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (n + (d + 1)))
    (hφ : homologyMap (((toSSet.obj (sphere.{w} (d + 1) ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) (n + (d + 1)) φ ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M') (CartesianMonoidalCategory.snd (sphere.{w} (d + 1)) Y)
        (n + (d + 1))).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd (sphere.{w} (d + 1)) Y)
        (n + (d + 1))).hom := by
  rw [mem_range_singularCohomologyMap_snd_sphere_iff, singularSlant_linearYonedaObjMap] at hφ
  rw [mem_range_singularCohomologyMap_snd_sphere_iff]
  exact hg (hφ.trans (map_zero _).symm)

/-- *Classes of $`S^{d+1} \times Y` pulled back after an injective change of coefficients*: if
$`g : M \longrightarrow M'` is injective and the image of
$`\varphi \in H^{1+d+1}(S^{d+1} \times Y; M)` in $`H^{1+d+1}(S^{d+1} \times Y; M')` is pulled back
from {lean}`Y`, then so is {lean}`φ`. For $`d = 0` and $`\mathbb{Z} \to \mathbb{R}`: an integral
class of $`H^2(S^1 \times Y)` whose real class is pulled back from {lean}`Y` is pulled back from
{lean}`Y` integrally, because the cross quotient $`H^1(Y; \mathbb{Z})` is torsion-free. -/
theorem mem_range_singularCohomologyMap_snd_sphere_one_add_of_injective (Y : TopCat.{w})
    {d : ℕ} {M' : ModuleCat.{w} k} (g : M ⟶ M') (hg : Function.Injective g)
    (φ : (sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (1 + (d + 1)))
    (hφ : homologyMap (((toSSet.obj (sphere.{w} (d + 1) ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) (1 + (d + 1)) φ ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M') (CartesianMonoidalCategory.snd (sphere.{w} (d + 1)) Y)
        (1 + (d + 1))).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd (sphere.{w} (d + 1)) Y)
        (1 + (d + 1))).hom := by
  exact mem_range_singularCohomologyMap_snd_sphere_of_injective (n := 1) Y g
    (Y.injective_homologyMap_linearYonedaObjMap_one g hg) φ hφ

end Coefficients

section Cup

/-- *The cup product on $`S^{d+1} \times Y` in the slant decomposition*: with coefficients in a
commutative ring {lean}`k`, write classes of $`S^{d+1} \times Y` as
$`(b, c) = \operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* c`
through {name}`TopCat.singularCohomologySphereProdSlantEquiv`. Then for $`b \in H^{p+d+1}(Y)`,
$`c \in H^p(Y)`, $`b' \in H^{q+d+1}(Y)` and $`c' \in H^q(Y)`,

$`(b, c) \smile (b', c') = (b \smile b', c \smile b' + (-1)^{(d + 1)(p + d + 1)} b \smile c')`.

For $`d = 0` and $`p = q = 1` this is the cup product
$`H^2(S^1 \times Y) \times H^2(S^1 \times Y) \to H^4(S^1 \times Y)`: the summands
$`\operatorname{pr}_2^* H^2(Y)` and
$`\operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* H^1(Y)` are paired by
$`(b, c') \mapsto b \smile c' \in H^3(Y)`, the second summand is isotropic, and the first is
isotropic whenever $`H^4(Y) = 0`, for instance when {lean}`Y` is a closed three-manifold
({name}`TauCeti.isZero_singularCohomology_of_compactSpace`). -/
theorem singularCohomologySphereProdSlantEquiv_singularCup {d : ℕ}
    (x₀ : TopCat.sphere.{w} (d + 1)) (p q : ℕ)
    (bc : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)) ×
      Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (bc' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (q + (d + 1)) ×
      Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ (p + q + (d + 1))
        ((TopCat.sphere.{w} (d + 1) ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1))
          (q + (d + 1)) (p + q + (d + 1) + (d + 1)) (by omega)
          ((singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p).symm bc)
          ((singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ q).symm bc')) =
      (Y.singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) (q + (d + 1))
          (p + q + (d + 1) + (d + 1)) (by omega) bc.1 bc'.1,
        Y.singularCup k (λ_ _).inv (λ_ _).hom p (q + (d + 1)) (p + q + (d + 1)) (by omega)
            bc.2 bc'.1 +
          ((-1 : ℤ) ^ ((d + 1) * (p + (d + 1)))) •
            Y.singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) q (p + q + (d + 1)) (by omega)
              bc.1 bc'.2) := by
  rw [← LinearEquiv.eq_symm_apply, singularCohomologySphereProdSlantEquiv_symm_apply,
    singularCohomologySphereProdSlantEquiv_symm_apply,
    singularCohomologySphereProdSlantEquiv_symm_apply]
  exact singularCup_singularCohomologyMap_snd_add_singularCup (add_comm (d + 1) p)
    (add_comm (d + 1) q) _ (add_comm (d + 1) _) _
    (singularCup_singularCohomologyTopCatSphereGenerator_self d) _ _ _ _

/-- *The cup product on $`S^{d+1} \times Y` for a compact manifold $`Y`*: if $`Y` is a compact
manifold of dimension {lean}`n` and the cup product lands above degree {lean}`n`, its component
pulled back from $`Y` vanishes, so in the slant decomposition
$`(b, c) \smile (b', c') = (0, c \smile b' + (-1)^{(d + 1)(p + d + 1)} b \smile c')`. Here {lean}`k`
is a commutative ring over which every module has projective dimension at most one, such as
$`\mathbb{Z}` or a field. For a closed three-manifold $`Y`, $`d = 0` and $`p = q = 1`, this says
that the cup product
$`H^2(S^1 \times Y) \times H^2(S^1 \times Y) \to H^4(S^1 \times Y) \cong H^3(Y)` is off-diagonal: it
vanishes on each of the summands $`\operatorname{pr}_2^* H^2(Y)` and
$`\theta \smile \operatorname{pr}_2^* H^1(Y)` and pairs them by $`(b, c') \mapsto b \smile c'`. -/
theorem singularCohomologySphereProdSlantEquiv_singularCup_of_compactSpace
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] {M E : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [CompactSpace M] {d : ℕ} (x₀ : TopCat.sphere.{w} (d + 1)) {n p q : ℕ}
    (hn : Module.finrank ℝ E = n) (hpq : n < p + q + (d + 1) + (d + 1))
    (bc : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
        (p + (d + 1)) ×
      (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (bc' : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
        (q + (d + 1)) ×
      (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) (TopCat.of M) x₀
        (p + q + (d + 1))
        ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M).singularCup k (λ_ _).inv (λ_ _).hom
          (p + (d + 1)) (q + (d + 1)) (p + q + (d + 1) + (d + 1)) (by omega)
          ((singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) _ x₀ p).symm bc)
          ((singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) _ x₀ q).symm bc')) =
      (0, (TopCat.of M).singularCup k (λ_ _).inv (λ_ _).hom p (q + (d + 1)) (p + q + (d + 1))
            (by omega) bc.2 bc'.1 +
          ((-1 : ℤ) ^ ((d + 1) * (p + (d + 1)))) •
            (TopCat.of M).singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) q (p + q + (d + 1))
              (by omega) bc.1 bc'.2) := by
  have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_compactSpace
    (M := M) (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) hn hpq)
  rw [singularCohomologySphereProdSlantEquiv_singularCup]
  exact Prod.ext (Subsingleton.elim _ _) rfl

end Cup

section CupSquare

/-- *Cup squares on $`S^{d+1} \times Y` in the slant decomposition*: let {lean}`x` be a class of
even degree $`p + d + 1` on $`S^{d+1} \times Y`, with components $`(b, c) = (x / [x_0], x / \gamma)`
in the decomposition {name}`TopCat.singularCohomologySphereProdSlantEquiv`. Then the components of
$`x \smile x` are $`(b \smile b, 2 (b \smile c))`. The cross terms $`c \smile b` and $`b \smile c`
of the product formula {name}`TopCat.singularCohomologySphereProdSlantEquiv_singularCup` agree by
graded commutativity, because $`b` has even degree, and they enter with the same sign because
{lean}`x` has even degree.
-/
theorem singularCohomologySphereProdSlantEquiv_singularCup_self (Y : TopCat.{w}) {d : ℕ}
    (x₀ : TopCat.sphere.{w} (d + 1)) {p : ℕ} (hp : Even (p + (d + 1)))
    (x : (TopCat.sphere.{w} (d + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1))) :
    singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ (p + p + (d + 1))
        ((TopCat.sphere.{w} (d + 1) ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1))
          (p + (d + 1)) (p + p + (d + 1) + (d + 1)) (by omega) x x) =
      (Y.singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) (p + (d + 1))
          (p + p + (d + 1) + (d + 1)) (by omega)
          (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p x).1
          (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p x).1,
        (2 : k) • Y.singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) p (p + p + (d + 1))
          (by omega) (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p x).1
          (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p x).2) := by
  set bc := singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p x
  have hx : x = (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) Y x₀ p).symm bc :=
    ((singularCohomologySphereProdSlantEquiv _ Y x₀ p).symm_apply_apply x).symm
  rw [hx, singularCohomologySphereProdSlantEquiv_singularCup]
  refine Prod.ext rfl ?_
  -- `c ⌣ b = (-1)^((p + d + 1) p) b ⌣ c`, and both signs are `1` since `p + d + 1` is even
  rw [Y.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom) (IsCommMonObj.mul_comm _)
      (show p + (d + 1) + p = p + p + (d + 1) by omega) bc.1 bc.2,
    (hp.mul_right p).neg_one_pow, (hp.mul_left (d + 1)).neg_one_pow, one_smul,
    two_smul]

/-- *Cup squares on $`S^{d+1} \times Y` are divisible by two* when $`Y` is a compact manifold of
dimension below the degree of the square: for a class {lean}`x` of even degree $`p + d + 1` on
$`S^{d+1} \times Y`, with components $`(b, c) = (x / [x_0], x / \gamma)`, the component
$`b \smile b` lies in a vanishing cohomology group of $`Y`, so
$`x \smile x = 2 (\operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* (b \smile c))`. Here
{lean}`k` is a commutative ring over which every module has projective dimension at most one, such
as $`\mathbb{Z}` or a field. For a closed three-manifold $`Y`, $`d = 0` and $`p = 1` this is the cup
square $`H^2(S^1 \times Y) \to H^4(S^1 \times Y)`. -/
theorem singularCup_self_eq_two_smul_of_compactSpace
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] {M E : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [CompactSpace M] {d : ℕ} (x₀ : TopCat.sphere.{w} (d + 1)) {n p : ℕ}
    (hn : Module.finrank ℝ E = n) (hnp : n < p + p + (d + 1) + (d + 1))
    (hp : Even (p + (d + 1)))
    (x : (TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1))) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M).singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1))
        (p + (d + 1)) (p + p + (d + 1) + (d + 1)) (by omega) x x =
      (2 : k) • (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) (TopCat.of M) x₀
        (p + p + (d + 1))).symm
        (0, (TopCat.of M).singularCup k (λ_ _).inv (λ_ _).hom (p + (d + 1)) p (p + p + (d + 1))
          (by omega)
          (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) _ x₀ p x).1
          (singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{w} k)) _ x₀ p x).2) := by
  have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_compactSpace
    (M := M) (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) hn hnp)
  rw [← map_smul, LinearEquiv.eq_symm_apply, singularCohomologySphereProdSlantEquiv_singularCup_self
    _ x₀ hp]
  exact Prod.ext ((Subsingleton.elim _ _).trans (smul_zero _).symm) rfl

/-- *The intersection form of $`S^{d+1} \times Y` is even*: if $`Y` is a compact manifold of
dimension below the degree of the cup square, then for a class {lean}`x` of even degree on
$`S^{d+1} \times Y`, the cup square $`x \smile x` takes values divisible by $`2` on every homology
class {lean}`z` of $`S^{d+1} \times Y`. For a closed three-manifold $`Y`, $`d = 0`, $`p = 1`,
$`k = \mathbb{Z}` and {lean}`z` a fundamental class of $`S^1 \times Y`, this says that the
intersection form of the four-manifold $`S^1 \times Y` is even, so no class of
$`H^2(S^1 \times Y; \mathbb{Z})` has square $`-1`. -/
theorem two_dvd_singularKronecker_singularCup_self_of_compactSpace
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] {M E : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [CompactSpace M] {d n p : ℕ}
    (hn : Module.finrank ℝ E = n) (hnp : n < p + p + (d + 1) + (d + 1))
    (hp : Even (p + (d + 1)))
    (x : (TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (p + (d + 1)))
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + p + (d + 1) + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M)) :
    (2 : k) ∣ ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M).singularKronecker k
      (p + p + (d + 1) + (d + 1))
      ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.of M).singularCup k (λ_ _).inv (λ_ _).hom
        (p + (d + 1)) (p + (d + 1)) (p + p + (d + 1) + (d + 1)) (by omega) x x)).hom z := by
  obtain ⟨x₀⟩ : Nonempty (TopCat.sphere.{w} (d + 1)) := inferInstance
  rw [singularCup_self_eq_two_smul_of_compactSpace x₀ hn hnp hp x, map_smul, ModuleCat.hom_smul,
    LinearMap.smul_apply]
  exact Dvd.intro _ rfl

end CupSquare

end TopCat
