/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulled-back classes on a product under a change of coefficients

Let $`X` be a path-connected space whose singular homology $`H_p(X; k)` is projective in every
degree, over a commutative ring $`k`, for instance a sphere or a torus over $`\mathbb{Z}`. For every
space $`Y`, a class $`\varphi \in H^n(X \times Y; M)` is pulled back along the projection
$`pr_2 : X \times Y \longrightarrow Y` exactly when its slant products $`\varphi / x \in H^q(Y; M)`
by the classes $`x \in H_p(X; k)` with $`p \ne 0` vanish
({name}`TopCat.mem_range_singularCohomologyMap_snd_iff`). These slant products lie in degrees
$`q < n`, and they commute with a change of coefficients $`g : M \longrightarrow M'`
({name}`TopCat.singularSlant_linearYonedaObjMap`). Hence, if $`g` is injective on $`H^q(Y; -)` for
$`q < n`, a class whose image under $`g` is pulled back from $`Y` is itself pulled back from $`Y`
({forward}`TopCat.mem_range_singularCohomologyMap_snd_of_injective`).

An injective map $`g` of coefficient modules is injective on $`H^q(Y; -)` when $`H_j(Y; k)` is
projective for $`j < q`
({name}`TopCat.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt`). As $`H_0(Y; k)`
is free, this holds for $`q \le 1` and every space $`Y`. So the descent holds for injective $`g`
whenever $`H_j(Y; k)` is projective for $`j + 2 \le n`
({forward}`TopCat.mem_range_singularCohomologyMap_snd_of_projective_homology`), in particular in
degrees $`n \le 2` for every space $`Y`
({forward}`TopCat.mem_range_singularCohomologyMap_snd_of_le_two`). For
$`g : \mathbb{Z} \longrightarrow \mathbb{R}` and $`n = 2`: an integral class on $`X \times Y` whose
real image is pulled back from $`Y` is the pullback of an integral class of $`Y`, torsion included.
The bound $`n \le 2` is sharp: for a nonzero torsion class $`t \in H^2(Y; \mathbb{Z})` and the
generator $`u \in H^1(S^1; \mathbb{Z})`, the cross product
$`u \times t \in H^3(S^1 \times Y; \mathbb{Z})` has real image zero but slant product $`t` by the
fundamental class of $`S^1`, so it is not pulled back from $`Y`. For spheres the slant products by
positive-degree classes lie in a single degree, which gives the sharper
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Sphere.Product")}`TopCat.mem_range_singularCohomologyMap_snd_sphere_of_injective`.

Applied to the coefficient map $`r \cdot 𝟙 : M \longrightarrow M`, which acts on cohomology as
multiplication by $`r` ({name}`ChainComplex.linearYonedaObjMap_smul`), the descent says that in
degrees $`n \le 2` a class $`\varphi` with $`r \cdot \varphi` pulled back from $`Y` is pulled back
from $`Y`, as soon as $`r` is $`M`-regular
({forward}`TopCat.mem_range_singularCohomologyMap_snd_of_smul_mem`). Hence if $`\psi` is pulled back
from $`Y` and the image of $`\psi + r \cdot \varphi` under an injective coefficient map is pulled
back from $`Y`, so is $`\varphi`
({forward}`TopCat.mem_range_singularCohomologyMap_snd_of_add_smul_mem_of_injective`). On
$`S^1 \times Y`, a $`\operatorname{Spin}^c` structure $`s_0 \otimes E` twisted by a Hermitian line
$`E` from a reference $`s_0` pulled back from $`Y` has determinant class $`l = l_0 + 2 c_1(E)` with
$`l_0` pulled back from $`Y`. If the real class of $`l` is pulled back from $`Y`, then the integral
class $`c_1(E)` is pulled back from $`Y`, two-torsion included.

## Main results

* {forward}`TopCat.mem_range_singularCohomologyMap_snd_of_injective`: descent along a coefficient
  map that is injective on $`H^q(Y; -)` for $`q < n`.
* {forward}`TopCat.mem_range_singularCohomologyMap_snd_of_projective_homology`: descent along an
  injective coefficient map when $`H_j(Y; k)` is projective for $`j + 2 \le n`.
* {forward}`TopCat.mem_range_singularCohomologyMap_snd_of_le_two`: descent along an injective
  coefficient map in degrees $`n \le 2`, for every space $`Y`.
* {forward}`TopCat.mem_range_singularCohomologyMap_snd_of_smul_mem`: in degrees $`n \le 2`, a class
  whose multiple by an $`M`-regular scalar is pulled back is itself pulled back.
* {forward}`TopCat.mem_range_singularCohomologyMap_snd_of_add_smul_mem_of_injective`: if $`\psi` is
  pulled back and the image of $`\psi + r \cdot \varphi` under an injective coefficient map is
  pulled back, then $`\varphi` is pulled back.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.15 and Section 3.B (the Künneth formula), Section 3.1 (universal coefficients).
* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6 (the slant product).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X Y : TopCat.{w}) [PathConnectedSpace X]
  [∀ p, Projective (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (𝟙_ (ModuleCat.{w} k))).obj X)]
  {M M' : ModuleCat.{w} k}

/-- *Pulled-back classes descend along a change of coefficients*: let {name}`X` be path-connected
with projective singular homology $`H_p(X; k)`, and let $`g : M \longrightarrow M'` induce injective
maps $`H^q(Y; M) \to H^q(Y; M')` for $`q < n`. If the image of $`\varphi \in H^n(X \times Y; M)` in
$`H^n(X \times Y; M')` is pulled back from {lean}`Y`, then so is {lean}`φ`: the slant products of
{lean}`φ` by classes of positive degree lie in degrees $`q < n`, and they vanish because their
images under {lean}`g` do. -/
theorem mem_range_singularCohomologyMap_snd_of_injective {n : ℕ} (g : M ⟶ M')
    (hg : ∀ q < n, Function.Injective (homologyMap (((toSSet.obj Y).chainComplex
      (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) q))
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
    (hφ : homologyMap (((toSSet.obj (X ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) n φ ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M') (CartesianMonoidalCategory.snd X Y) n).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd X Y) n).hom := by
  rw [mem_range_singularCohomologyMap_snd_iff] at hφ ⊢
  intro p q h x hp
  have hgx := hφ p q h x hp
  rw [singularSlant_linearYonedaObjMap] at hgx
  exact hg q (by omega) (hgx.trans (map_zero _).symm)

/-- *Pulled-back classes descend along injective coefficient maps*: let {name}`X` be path-connected
with projective singular homology $`H_p(X; k)`, let $`g : M \longrightarrow M'` be injective, and
let $`H_j(Y; k)` be projective for $`j + 2 \le n`. If the image of $`\varphi \in H^n(X \times Y; M)`
in $`H^n(X \times Y; M')` is pulled back from {lean}`Y`, then so is {lean}`φ`. -/
theorem mem_range_singularCohomologyMap_snd_of_projective_homology {n : ℕ} (g : M ⟶ M')
    (hg : Function.Injective g)
    (hY : ∀ j, j + 2 ≤ n → Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y))
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
    (hφ : homologyMap (((toSSet.obj (X ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) n φ ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M') (CartesianMonoidalCategory.snd X Y) n).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd X Y) n).hom := by
  have : Module.Free k (𝟙_ (ModuleCat.{w} k)) := inferInstanceAs (Module.Free k k)
  exact mem_range_singularCohomologyMap_snd_of_injective X Y g (fun q hq ↦
    Y.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt g hg q fun j hj ↦
      hY j (by omega)) φ hφ

/-- *Pulled-back classes of degree at most two descend along injective coefficient maps*: let
{name}`X` be path-connected with projective singular homology $`H_p(X; k)`, for instance $`X = S^1`,
and let $`g : M \longrightarrow M'` be injective. If $`n \le 2` and the image of
$`\varphi \in H^n(X \times Y; M)` in $`H^n(X \times Y; M')` is pulled back from {lean}`Y`, then so
is {lean}`φ`, for every space {lean}`Y`. For $`g : \mathbb{Z} \longrightarrow \mathbb{R}` and
$`n = 2`: an integral class on $`X \times Y` whose real image is pulled back from {lean}`Y` is the
pullback of an integral class of {lean}`Y`. In degree $`3` torsion classes of $`H^2(Y; \mathbb{Z})`
give counterexamples. -/
theorem mem_range_singularCohomologyMap_snd_of_le_two {n : ℕ} (hn : n ≤ 2) (g : M ⟶ M')
    (hg : Function.Injective g)
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
    (hφ : homologyMap (((toSSet.obj (X ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) n φ ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M') (CartesianMonoidalCategory.snd X Y) n).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd X Y) n).hom :=
  mem_range_singularCohomologyMap_snd_of_projective_homology X Y g hg (fun j hj ↦ by
    -- only `H₀(Y; k)` is involved, and it is free
    obtain rfl : j = 0 := by omega
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis k _)) φ hφ

/-- *Classes of degree at most two whose multiples are pulled back*: let {name}`X` be path-connected
with projective singular homology $`H_p(X; k)`, and let {lean}`r` be {lean}`M`-regular, that is,
$`r \cdot \cdot : M \to M` injective. If $`n \le 2` and $`r \cdot \varphi` is pulled back from
{lean}`Y` for $`\varphi \in H^n(X \times Y; M)`, then so is {lean}`φ`. For $`X = S^1`,
$`M = \mathbb{Z}` and $`r = 2`: an integral class of $`H^2(S^1 \times Y)` whose double is pulled
back from {lean}`Y` is itself pulled back, two-torsion included, because the cross quotient
$`H^1(Y; \mathbb{Z})` has no two-torsion.
-/
theorem mem_range_singularCohomologyMap_snd_of_smul_mem {n : ℕ} (hn : n ≤ 2) {r : k}
    (hr : IsSMulRegular M r)
    {φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n}
    (hφ : r • φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k))
      (k := k) (M := M) (CartesianMonoidalCategory.snd X Y) n).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd X Y) n).hom := by
  refine mem_range_singularCohomologyMap_snd_of_le_two X Y hn (r • 𝟙 M) hr φ ?_
  -- the coefficient map `r • 𝟙` acts on cohomology as multiplication by `r`
  rwa [ChainComplex.linearYonedaObjMap_smul, ChainComplex.linearYonedaObjMap_id,
    HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id]

/-- *A class is pulled back if a pulled-back class plus a multiple of it is pulled back after a
change of coefficients*: let {name}`X` be path-connected with projective singular homology
$`H_p(X; k)`, let {lean}`r` be {lean}`M`-regular, let $`g : M \longrightarrow M'` be injective, and
let $`n \le 2`. If $`\psi \in H^n(X \times Y; M)` is pulled back from {lean}`Y`, and the image of
$`\psi + r \cdot \varphi` in $`H^n(X \times Y; M')` is pulled back from {lean}`Y`, then {lean}`φ` is
pulled back from {lean}`Y`. For $`X = S^1`, $`g : \mathbb{Z} \longrightarrow \mathbb{R}` and
$`r = 2`: if the real determinant class $`l = l_0 + 2 c_1(E)` of a $`\operatorname{Spin}^c`
structure $`s_0 \otimes E` on $`S^1 \times Y`, with $`l_0` pulled back from {lean}`Y`, is pulled
back from {lean}`Y`, then the integral class $`c_1(E)` is pulled back from {lean}`Y`, two-torsion
included. -/
theorem mem_range_singularCohomologyMap_snd_of_add_smul_mem_of_injective {n : ℕ} (hn : n ≤ 2)
    {r : k} (hr : IsSMulRegular M r) (g : M ⟶ M') (hg : Function.Injective g)
    {ψ φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n}
    (hψ : ψ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k))
      (k := k) (M := M) (CartesianMonoidalCategory.snd X Y) n).hom)
    (h : homologyMap (((toSSet.obj (X ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{w} k))).linearYonedaObjMap k g) n (ψ + r • φ) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M') (CartesianMonoidalCategory.snd X Y) n).hom) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := M) (CartesianMonoidalCategory.snd X Y) n).hom :=
  mem_range_singularCohomologyMap_snd_of_smul_mem X Y hn hr (by
    simpa using Submodule.sub_mem _ (mem_range_singularCohomologyMap_snd_of_le_two X Y hn g hg _ h)
      hψ)

end TopCat
