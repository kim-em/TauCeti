/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# Shriek maps through Poincaré duality

Let $`f : X \to Y` be a continuous map, $`z_X \in H_m(X; T)` and $`z_Y \in H_n(Y; T)` homology
classes, and write $`D_X(\alpha) = z_X \frown \alpha` and $`D_Y(\alpha) = z_Y \frown \alpha` for
capping with them ({name}`TopCat.singularCapAddHom`). When $`D_Y : H^p(Y) \to H_q(Y)` is bijective,
as it is by Poincaré duality for the fundamental class of a closed oriented manifold, the *shriek
map* (Umkehr map, wrong-way map) of $`f` is

$`f_! = D_X \circ f^* \circ D_Y^{-1} : H_q(Y) \to H_{q'}(X)`, $`p + q = n`, $`p + q' = m`

({forward}`TopCat.shriek`), characterized by $`f_!(z_Y \frown \alpha) = z_X \frown f^*\alpha`
({forward}`TopCat.shriek_singularCapAddHom`). It shifts degrees by $`m - n`. Shriek maps are
functorial: the shriek map of the identity is the identity ({forward}`TopCat.shriek_id`), and
$`(g \circ f)_! = f_! \circ g_!` ({forward}`TopCat.shriek_comp`).

By the projection formula $`f_*(z_X \frown f^*\alpha) = f_*z_X \frown \alpha`
({name}`TopCat.singularCap_naturality`), if $`f_* z_X = d \cdot z_Y` for an integer $`d`, then

$`f_* \circ f_! = d \cdot \operatorname{id}`

({forward}`TopCat.map_shriek`). So the kernel of $`f_!` consists of classes killed by $`d`
({forward}`TopCat.zsmul_eq_zero_of_shriek_eq_zero`), and $`f_!` is injective when $`d = \pm1`
({forward}`TopCat.injective_shriek_of_isUnit`). The other composite $`f_! \circ f_*` is not
$`d \cdot id` in general: for a map $`T^2 \to S^2` of degree $`\pm1`, such as the collapse of the
complement of a disc, $`f_!` vanishes on $`H_1(S^2) = 0`, so $`f_! \circ f_*` kills
$`H_1(T^2) = \mathbb{Z}^2`
({forward}`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_of_isZero`,
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Shriek.Collapse")}`TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_ne_degree_smul_torus`).

If capping with the class of the constant unit cocycle is the identity, as it is for the coefficient
morphisms of fundamental classes, then $`z_Y = z_Y \frown 1` and $`f^*1 = 1`, so $`f_!` sends $`z_Y`
to $`z_X` ({forward}`TopCat.shriek_apply_self`). In degree zero, for classes of the same degree with
$`f_* z_X = d \cdot z_Y`, the augmentation $`\varepsilon : H_0 \to M` satisfies
$`\varepsilon(f_! y) = d \cdot \varepsilon(y)` ({forward}`TopCat.singularHomology₀ε_shriek`):
writing $`y = z_Y \frown \alpha`, both sides are Kronecker pairings,
$`\langle f^*\alpha, z_X\rangle = \langle \alpha, f_* z_X\rangle`.

For closed oriented manifolds $`M` and $`N` of dimensions $`m` and $`n`, cap product with the
fundamental class is bijective by Poincaré duality
({name}`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`), so every
continuous map $`f : M \to N` has a shriek map $`f_! : H_q(N; L) \to H_{q'}(M; L)` with coefficients
in every abelian group $`L` ({forward}`TauCeti.HomologicalOrientation.shriek`). If $`M` and $`N`
have the same dimension and $`f` has degree $`d`, that is $`f_*[M] = d \cdot [N]`, then
$`f_* \circ f_! = d \cdot \operatorname{id}` on $`H_*(N; L)`
({forward}`TauCeti.HomologicalOrientation.map_shriek`), and the kernel of $`f_!` is $`d`-torsion
({forward}`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriek_eq_zero`). When $`N` is
preconnected, $`d` is the degree $`\deg f` of $`f` ({name}`TauCeti.HomologicalOrientation.degree`),
so $`f_* \circ f_! = \deg f \cdot \operatorname{id}`
({forward}`TauCeti.HomologicalOrientation.map_shriek_eq_degree_smul`). For instance, for the double
cover $`z \mapsto z^2` of the circle, of degree $`2`, $`f_* \circ f_!` is multiplication by $`2` on
$`H_*(S^1)`.

For every map of closed oriented manifolds, of any dimensions, $`f_![N] = [M]`
({forward}`TauCeti.HomologicalOrientation.shriek_fundamentalClass`). In degree zero, for manifolds
of the same dimension, the augmentation of $`f_!(y)` is $`\deg f` times that of $`y`
({forward}`TauCeti.HomologicalOrientation.singularHomology₀ε_shriek_eq_degree_smul`); so when $`M`
is path-connected, $`f_!` sends the class of a point of $`N` to $`\deg f` times the class of a point
of $`M` ({forward}`TauCeti.HomologicalOrientation.shriek_singularHomology₀Section_eq_degree_smul`).
For an orientation-preserving covering with $`d` sheets this is the sum of the classes of the $`d`
preimages of the point. Applied to $`[N] \frown \alpha` for a class $`\alpha \in H^n(N; L)`, this
computes the cap product of $`[M]` with the pulled-back class:
$`[M] \frown f^*\alpha = \deg f \cdot [x] \langle \alpha, [N]\rangle`
({forward}`TauCeti.HomologicalOrientation.singularCapAddHom_singularCohomologyMap_eq_degree_smul`).

## Main definitions

* {forward}`TopCat.shriek`: the shriek map $`D_X \circ f^* \circ D_Y^{-1}`.
* {forward}`TauCeti.HomologicalOrientation.shriek`: the shriek map of a continuous map between
  closed oriented manifolds.

## Main results

* {forward}`TopCat.shriek_singularCapAddHom`: $`f_!(z_Y \frown \alpha) = z_X \frown f^*\alpha`.
* {forward}`TopCat.shriek_id`, {forward}`TopCat.shriek_comp`: functoriality.
* {forward}`TopCat.map_shriek`: if $`f_* z_X = d \cdot z_Y`, then $`f_*(f_! y) = d \cdot y`.
* {forward}`TopCat.shriek_apply_self`: $`f_!(z_Y) = z_X` when capping with the unit class is the
  identity.
* {forward}`TopCat.singularHomology₀ε_shriek`: if $`f_* z_X = d \cdot z_Y`, then
  $`\varepsilon(f_! y) = d \cdot \varepsilon(y)` in degree zero.
* {forward}`TauCeti.HomologicalOrientation.map_shriek` and
  {forward}`TauCeti.HomologicalOrientation.map_shriek_eq_degree_smul`:
  $`f_* \circ f_! = \deg(f) \cdot \operatorname{id}` for a map of closed oriented manifolds of the
  same dimension.
* {forward}`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriek_eq_zero`: the kernel of $`f_!` is
  $`\deg(f)`-torsion.
* {forward}`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_of_isZero`:
  $`f_! \circ f_*` vanishes in a degree in which the target has no homology.
* {forward}`TauCeti.HomologicalOrientation.shriek_fundamentalClass`: $`f_![N] = [M]`.
* {forward}`TauCeti.HomologicalOrientation.singularHomology₀ε_shriek_eq_degree_smul` and
  {forward}`TauCeti.HomologicalOrientation.shriek_singularHomology₀Section_eq_degree_smul`: in
  degree zero $`f_!` multiplies augmentations, and the classes of points, by $`\deg(f)`.
* {forward}`TauCeti.HomologicalOrientation.singularCapAddHom_singularCohomologyMap_eq_degree_smul`:
  $`[M] \frown f^*\alpha = \deg f \cdot [x] \langle \alpha, [N]\rangle` for a top-degree class
  $`\alpha`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (Poincaré duality, the cap product and its naturality).
* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VIII (the Umkehr
  homomorphism of a map of manifolds).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1 and
  Proposition 11.3.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w

namespace TopCat

section Shriek

variable {R₀ : Type w} [CommRing R₀] (k : Type*) [Ring k] [Linear k (ModuleCat.{w} R₀)]
  [MonoidalLinear k (ModuleCat.{w} R₀)] {R S T M P : ModuleCat.{w} R₀}
  (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ P)

variable {X Y Z : TopCat.{w}} {p q q' q'' m n l : ℕ}

/-- *The shriek map* $`f_! = D_X \circ f^* \circ D_Y^{-1} : H_q(Y; P) \to_{+} H_{q'}(X; P)`
of $`f : X \longrightarrow Y`, for classes $`z_X \in H_m(X; T)` and $`z_Y \in H_n(Y; T)` with
$`p + q' = m` and $`p + q = n`, such that capping with $`z_Y` is a bijection
$`D_Y : H^p(Y; R, M) \to H_q(Y; P)`. Here $`D_X` caps with $`z_X`. -/
def shriek (f : X ⟶ Y) (hX : p + q' = m) (hY : p + q = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) m).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY)) :
    ((singularHomologyFunctor (ModuleCat.{w} R₀) q).obj P).obj Y →+
      ((singularHomologyFunctor (ModuleCat.{w} R₀) q').obj P).obj X :=
  (X.singularCapAddHom k u μ hX zX).comp <|
    (TopCat.singularCohomologyMap f p).hom.toAddMonoidHom.comp
      (AddEquiv.ofBijective _ hzY).symm.toAddMonoidHom

variable {k u μ}

/-- *Characteristic property of the shriek map*: $`f_!(z_Y \frown \alpha) = z_X \frown f^*\alpha`.
-/
@[simp]
theorem shriek_singularCapAddHom (f : X ⟶ Y) (hX : p + q' = m) (hY : p + q = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) m).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY))
    (α : Y.singularCohomology R k M p) :
    shriek k u μ f hX hY zX zY hzY (Y.singularCapAddHom k u μ hY zY α) =
      X.singularCapAddHom k u μ hX zX ((TopCat.singularCohomologyMap f p).hom α) := by
  have hα : (AddEquiv.ofBijective _ hzY).symm (Y.singularCapAddHom k u μ hY zY α) = α :=
    (AddEquiv.ofBijective _ hzY).symm_apply_apply α
  simp [shriek, hα]

/-- The shriek map is determined by its characteristic property: an additive map {lean}`g` with
$`g(z_Y \frown \alpha) = z_X \frown f^*\alpha` for every $`\alpha` is $`f_!`. -/
theorem shriek_unique (f : X ⟶ Y) (hX : p + q' = m) (hY : p + q = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) m).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY))
    {g : ((singularHomologyFunctor (ModuleCat.{w} R₀) q).obj P).obj Y →+
      ((singularHomologyFunctor (ModuleCat.{w} R₀) q').obj P).obj X}
    (hg : ∀ α : Y.singularCohomology R k M p, g (Y.singularCapAddHom k u μ hY zY α) =
      X.singularCapAddHom k u μ hX zX ((TopCat.singularCohomologyMap f p).hom α)) :
    g = shriek k u μ f hX hY zX zY hzY := by
  ext y
  obtain ⟨α, rfl⟩ := hzY.2 y
  rw [hg, shriek_singularCapAddHom]

/-- *The shriek map of the identity* is the identity. -/
@[simp]
theorem shriek_id (hY : p + q = n)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY)) :
    shriek k u μ (𝟙 Y) hY hY zY zY hzY = AddMonoidHom.id _ := by
  refine (shriek_unique (𝟙 Y) hY hY zY zY hzY fun α ↦ ?_).symm
  rw [TopCat.singularCohomologyMap_id, ModuleCat.id_apply, AddMonoidHom.id_apply]

/-- *Functoriality of shriek maps*: $`(g \circ f)_! = f_! \circ g_!`. -/
theorem shriek_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hX : p + q'' = m) (hY : p + q' = l)
    (hZ : p + q = n) (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) m).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) l).obj T).obj Y)
    (zZ : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Z)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY))
    (hzZ : Function.Bijective (Z.singularCapAddHom k u μ hZ zZ)) :
    shriek k u μ (f ≫ g) hX hZ zX zZ hzZ =
      (shriek k u μ f hX hY zX zY hzY).comp (shriek k u μ g hY hZ zY zZ hzZ) := by
  refine (shriek_unique (f ≫ g) hX hZ zX zZ hzZ fun α ↦ ?_).symm
  rw [AddMonoidHom.comp_apply, shriek_singularCapAddHom, shriek_singularCapAddHom,
    TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]

/-- *$`f_* \circ f_! = d \cdot \operatorname{id}`*: if $`f_* z_X = d \cdot z_Y`, then pushing
forward the shriek image of a class {lean}`y` gives $`d \cdot y`. -/
theorem map_shriek (f : X ⟶ Y) (hY : p + q = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY)) {d : ℤ}
    (hd : (((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).map f).hom zX = d • zY)
    (y : ((singularHomologyFunctor (ModuleCat.{w} R₀) q).obj P).obj Y) :
    (((singularHomologyFunctor (ModuleCat.{w} R₀) q).obj P).map f).hom
        (shriek k u μ f hY hY zX zY hzY y) = d • y := by
  obtain ⟨α, rfl⟩ := hzY.2 y
  rw [shriek_singularCapAddHom, singularCapAddHom_naturality, hd, singularCapAddHom_zsmul,
    AddMonoidHom.smul_apply]

/-- If $`f_* z_X = d \cdot z_Y`, the kernel of the shriek map consists of classes killed by
{lean}`d`. -/
theorem zsmul_eq_zero_of_shriek_eq_zero (f : X ⟶ Y) (hY : p + q = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY)) {d : ℤ}
    (hd : (((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).map f).hom zX = d • zY)
    {y : ((singularHomologyFunctor (ModuleCat.{w} R₀) q).obj P).obj Y}
    (hy : shriek k u μ f hY hY zX zY hzY y = 0) :
    d • y = 0 := by
  rw [← map_shriek f hY zX zY hzY hd y, hy, map_zero]

/-- If $`f_* z_X = d \cdot z_Y` with $`d = \pm1`, the shriek map is injective. -/
theorem injective_shriek_of_isUnit (f : X ⟶ Y) (hY : p + q = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY)) {d : ℤ} (hd₁ : IsUnit d)
    (hd : (((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).map f).hom zX = d • zY) :
    Function.Injective (shriek k u μ f hY hY zX zY hzY) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  exact hd₁.smul_eq_zero.1 (zsmul_eq_zero_of_shriek_eq_zero f hY zX zY hzY hd hy)

end Shriek

section Unit

variable {R₀ : Type w} [CommRing R₀] {k : Type*} [Ring k] [Linear k (ModuleCat.{w} R₀)]
  [MonoidalLinear k (ModuleCat.{w} R₀)] {R S T M : ModuleCat.{w} R₀}

variable {X Y : TopCat.{w}} {m n : ℕ}

/-- *The shriek map sends $`z_Y` to $`z_X`*: if the coefficient morphisms make the class of the
constant $`0`-cocycle with value {lean}`e` a unit for the cap product, {lean}`u ≫ e ▷ S ≫ μ = 𝟙 _`,
then $`f_!(z_Y) = z_X`. For fundamental classes this is $`f_![Y] = [X]`. -/
theorem shriek_apply_self (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ T) (e : R ⟶ M)
    (he : u ≫ e ▷ S ≫ μ = 𝟙 T) (f : X ⟶ Y) (hX : 0 + m = m) (hY : 0 + n = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) m).obj T).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj T).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k u μ hY zY)) :
    shriek k u μ f hX hY zX zY hzY zY = zX := by
  refine (congrArg (shriek k u μ f hX hY zX zY hzY)
    (singularCapAddHom_constSingularCocycle_of_comp_eq_id k he hY zY)).symm.trans ?_
  rw [shriek_singularCapAddHom, singularCohomologyMap_homologyπ_constSingularCocycle,
    singularCapAddHom_constSingularCocycle_of_comp_eq_id k he]

/-- *The shriek map in degree zero*: for classes $`z_X`, $`z_Y` of the same degree {lean}`n` with
$`f_* z_X = d \cdot z_Y`, the augmentation of $`f_!(y)` is {lean}`d` times that of {lean}`y`, for
every $`y \in H_0(Y; M)`. -/
theorem singularHomology₀ε_shriek (f : X ⟶ Y) (hn : n + 0 = n)
    (zX : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj R).obj X)
    (zY : ((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj R).obj Y)
    (hzY : Function.Bijective (Y.singularCapAddHom k (ρ_ R).inv (ρ_ M).hom hn zY)) {d : ℤ}
    (hd : (((singularHomologyFunctor (ModuleCat.{w} R₀) n).obj R).map f).hom zX = d • zY)
    (y : ((singularHomologyFunctor (ModuleCat.{w} R₀) 0).obj M).obj Y) :
    (X.singularHomology₀ε M).hom (shriek k (ρ_ R).inv (ρ_ M).hom f hn hn zX zY hzY y) =
      d • (Y.singularHomology₀ε M).hom y := by
  obtain ⟨α, rfl⟩ := hzY.2 y
  -- Both augmentations are Kronecker pairings: `ε(z_X ⌢ f^*α) = ⟨f^*α, z_X⟩` and
  -- `ε(z_Y ⌢ α) = ⟨α, z_Y⟩`.
  rw [shriek_singularCapAddHom]
  simp only [singularCapAddHom_apply, ← ModuleCat.comp_apply, singularCap_comp_singularHomology₀ε]
  -- Then `⟨f^*α, z_X⟩ = ⟨α, f_* z_X⟩ = d • ⟨α, z_Y⟩`.
  rw [singularKronecker_naturality, ModuleCat.comp_apply, hd, map_zsmul]

end Unit

end TopCat

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HomologicalOrientation

open Module

variable {M N O E F G : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [TopologicalSpace O] [T2Space O] [CompactSpace O]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G O]
  {m n l : ℕ} {p q q' q'' : ℕ}

section Shriek

variable (oM : HomologicalOrientation M E m) (hm : finrank ℝ E = m)
  (oN : HomologicalOrientation N F n) (hn : finrank ℝ F = n) (L : ModuleCat.{0} ℤ)

/-- *The shriek map* $`f_! = D_M \circ f^* \circ D_N^{-1} : H_q(N; L) \to_{+} H_{q'}(M; L)` of a
continuous map $`f : M \to N` between closed oriented manifolds of dimensions {lean}`m` and
{lean}`n`, for $`p + q = n` and $`p + q' = m`, where $`D_M` and $`D_N` cap with the fundamental
classes; $`D_N` is invertible by Poincaré duality
({name}`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`). It lowers
degrees by $`n - m`. -/
def shriek (f : C(M, N)) (hq : p + q = n) (hq' : p + q' = m) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of N) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj (TopCat.of M) :=
  TopCat.shriek ℤ (ρ_ _).inv (ρ_ L).hom (TopCat.ofHom f) hq' hq (oM.fundamentalClass hm)
    (oN.fundamentalClass hn) (oN.bijective_singularCapAddHom_fundamentalClass hn L p q hq)

/-- Unfolding {name}`HomologicalOrientation.shriek` to the shriek map {name}`TopCat.shriek` of the
fundamental classes. -/
theorem shriek_def (f : C(M, N)) (hq : p + q = n) (hq' : p + q' = m) :
    oM.shriek hm oN hn L f hq hq' =
      TopCat.shriek ℤ (ρ_ _).inv (ρ_ L).hom (TopCat.ofHom f) hq' hq (oM.fundamentalClass hm)
        (oN.fundamentalClass hn) (oN.bijective_singularCapAddHom_fundamentalClass hn L p q hq) :=
  (rfl)

/-- *Characteristic property of the shriek map*: $`f_!([N] \frown \alpha) = [M] \frown f^*\alpha`.
-/
@[simp]
theorem shriek_singularCapAddHom (f : C(M, N)) (hq : p + q = n) (hq' : p + q' = m)
    (α : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    oM.shriek hm oN hn L f hq hq'
        ((TopCat.of N).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq (oN.fundamentalClass hn) α) =
      (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq' (oM.fundamentalClass hm)
        ((TopCat.singularCohomologyMap (TopCat.ofHom f) p).hom α) :=
  TopCat.shriek_singularCapAddHom _ _ _ _ _ _ _

/-- The shriek map of a continuous map $`f : M \to N` of closed oriented manifolds is determined by
its characteristic property: an additive map {lean}`g` with
$`g([N] \frown \alpha) = [M] \frown f^*\alpha` for every $`\alpha` is $`f_!`. -/
theorem shriek_unique (f : C(M, N)) (hq : p + q = n) (hq' : p + q' = m)
    {g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of N) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj (TopCat.of M)}
    (hg : ∀ α : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
      g ((TopCat.of N).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq (oN.fundamentalClass hn) α) =
        (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq' (oM.fundamentalClass hm)
          ((TopCat.singularCohomologyMap (TopCat.ofHom f) p).hom α)) :
    g = oM.shriek hm oN hn L f hq hq' :=
  TopCat.shriek_unique _ _ _ _ _ _ hg

/-- *The shriek map of the identity* is the identity. -/
@[simp]
theorem shriek_id (hq : p + q = n) :
    oN.shriek hn oN hn L (ContinuousMap.id N) hq hq = AddMonoidHom.id _ :=
  TopCat.shriek_id hq _ _

/-- *Functoriality of shriek maps*: $`(g \circ f)_! = f_! \circ g_!` for continuous maps
$`f : M \to N` and $`g : N \to O` of closed oriented manifolds. -/
theorem shriek_comp (oO : HomologicalOrientation O G l) (hl : finrank ℝ G = l) (f : C(M, N))
    (g : C(N, O)) (hq : p + q = l) (hq' : p + q' = n) (hq'' : p + q'' = m) :
    oM.shriek hm oO hl L (g.comp f) hq hq'' =
      (oM.shriek hm oN hn L f hq' hq'').comp (oN.shriek hn oO hl L g hq hq') :=
  TopCat.shriek_comp (TopCat.ofHom f) (TopCat.ofHom g) hq'' hq' hq _ _ _ _ _

/-- *$`f_! \circ f_*` vanishes where the target has no homology.* For a map $`f : M \to N` of closed
oriented manifolds and a degree {lean}`q` with $`H_q(N; L) = 0`, the composite of $`f_*` with the
shriek map $`f_! : H_q(N; L) \to H_{q'}(M; L)` is zero. -/
theorem shriek_singularHomologyMap_eq_zero_of_isZero (f : C(M, N)) (hq : p + q = n)
    (hq' : p + q' = m)
    (hN : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of N)))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of M)) :
    oM.shriek hm oN hn L f hq hq'
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom f)).hom y) =
      0 := by
  have := ModuleCat.isZero_iff_subsingleton.1 hN
  rw [Subsingleton.elim ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
    (TopCat.ofHom f)).hom y) 0, map_zero]

end Shriek

section Degree

variable (oM : HomologicalOrientation M E n) (hm : finrank ℝ E = n)
  (oN : HomologicalOrientation N F n) (hn : finrank ℝ F = n) (L : ModuleCat.{0} ℤ)

/-- *$`f_* \circ f_! = \deg(f) \cdot \operatorname{id}`*: for a continuous map $`f : M \to N` of
closed oriented manifolds of the same dimension {lean}`n` with $`f_*[M] = d \cdot [N]`, pushing
forward the shriek image of a class $`y \in H_q(N; L)` gives $`d \cdot y`. -/
theorem map_shriek (f : C(M, N)) (hq : p + q = n) {d : ℤ}
    (hd : oM.mapFundamentalClass hm f = d • oN.fundamentalClass hn)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of N)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom f)).hom
        (oM.shriek hm oN hn L f hq hq y) = d • y :=
  TopCat.map_shriek (TopCat.ofHom f) hq _ _ _ ((oM.mapFundamentalClass_def hm f).symm.trans hd) y

/-- For a continuous map $`f : M \to N` of closed oriented manifolds of the same dimension with
$`f_*[M] = d \cdot [N]`, the kernel of the shriek map consists of classes killed by {lean}`d`. -/
theorem zsmul_eq_zero_of_shriek_eq_zero (f : C(M, N)) (hq : p + q = n) {d : ℤ}
    (hd : oM.mapFundamentalClass hm f = d • oN.fundamentalClass hn)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of N)}
    (hy : oM.shriek hm oN hn L f hq hq y = 0) :
    d • y = 0 :=
  TopCat.zsmul_eq_zero_of_shriek_eq_zero (TopCat.ofHom f) hq _ _ _
    ((oM.mapFundamentalClass_def hm f).symm.trans hd) hy

/-- The shriek map of a continuous map of degree $`\pm1` between closed oriented manifolds of the
same dimension is injective. -/
theorem injective_shriek_of_isUnit (f : C(M, N)) (hq : p + q = n) {d : ℤ} (hd₁ : IsUnit d)
    (hd : oM.mapFundamentalClass hm f = d • oN.fundamentalClass hn) :
    Function.Injective (oM.shriek hm oN hn L f hq hq) :=
  TopCat.injective_shriek_of_isUnit (TopCat.ofHom f) hq _ _ _ hd₁
    ((oM.mapFundamentalClass_def hm f).symm.trans hd)

/-- *$`f_* \circ f_! = \deg(f) \cdot \operatorname{id}`*: for a continuous map $`f : M \to N` of
closed oriented manifolds of the same dimension {lean}`n` with {lean}`N` preconnected, pushing
forward the shriek image of a class $`y \in H_q(N; L)` gives $`\deg f \cdot y`, where $`\deg f` is
{name}`TauCeti.HomologicalOrientation.degree`. -/
theorem map_shriek_eq_degree_smul [PreconnectedSpace N] (f : C(M, N)) (hq : p + q = n)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of N)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom f)).hom
        (oM.shriek hm oN hn L f hq hq y) = oM.degree oN hm f • y :=
  oM.map_shriek hm oN hn L f hq (oM.mapFundamentalClass_eq_degree_smul oN hm hn f) y

end Degree

section Unit

variable (oM : HomologicalOrientation M E m) (hm : finrank ℝ E = m)
  (oN : HomologicalOrientation N F n) (hn : finrank ℝ F = n)

/-- *The shriek map sends the fundamental class to the fundamental class*: $`f_![N] = [M]` for
every continuous map $`f : M \to N` of closed oriented manifolds, of any dimensions. -/
@[simp]
theorem shriek_fundamentalClass (f : C(M, N)) :
    oM.shriek hm oN hn (ModuleCat.of ℤ (ULift.{0} ℤ)) f (Nat.zero_add n) (Nat.zero_add m)
      (oN.fundamentalClass hn) = oM.fundamentalClass hm :=
  TopCat.shriek_apply_self _ _ (𝟙 _) (by simp) _ _ _ _ _ _

end Unit

section DegreeZero

variable (oM : HomologicalOrientation M E n) (hm : finrank ℝ E = n)
  (oN : HomologicalOrientation N F n) (hn : finrank ℝ F = n) (L : ModuleCat.{0} ℤ)

/-- *The shriek map in degree zero*: for a continuous map $`f : M \to N` of closed oriented
manifolds of the same dimension with $`f_*[M] = d \cdot [N]`, the augmentation of $`f_!(y)` is
{lean}`d` times that of {lean}`y`, for every $`y \in H_0(N; L)`. -/
theorem singularHomology₀ε_shriek (f : C(M, N)) {d : ℤ}
    (hd : oM.mapFundamentalClass hm f = d • oN.fundamentalClass hn)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj L).obj (TopCat.of N)) :
    ((TopCat.of M).singularHomology₀ε L).hom (oM.shriek hm oN hn L f (Nat.add_zero n)
        (Nat.add_zero n) y) = d • ((TopCat.of N).singularHomology₀ε L).hom y :=
  TopCat.singularHomology₀ε_shriek _ _ _ _ _ ((oM.mapFundamentalClass_def hm f).symm.trans hd) y

/-- *The shriek map in degree zero*: for a continuous map $`f : M \to N` of closed oriented
manifolds of the same dimension with {lean}`N` preconnected, the augmentation of $`f_!(y)` is
$`\deg f` times that of {lean}`y`, for every $`y \in H_0(N; L)`. -/
theorem singularHomology₀ε_shriek_eq_degree_smul [PreconnectedSpace N] (f : C(M, N))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj L).obj (TopCat.of N)) :
    ((TopCat.of M).singularHomology₀ε L).hom (oM.shriek hm oN hn L f (Nat.add_zero n)
        (Nat.add_zero n) y) = oM.degree oN hm f • ((TopCat.of N).singularHomology₀ε L).hom y :=
  oM.singularHomology₀ε_shriek hm oN hn L f (oM.mapFundamentalClass_eq_degree_smul oN hm hn f) y

/-- *The shriek map of the class of a point*: for a continuous map $`f : M \to N` of closed oriented
manifolds of the same dimension with $`f_*[M] = d \cdot [N]` and {lean}`M` path-connected, $`f_!`
sends the class $`[y]\, r \in H_0(N; L)` of a point {lean}`y` with coefficient {lean}`r` to
$`d \cdot [x] r` for any point {lean}`x` of {lean}`M`. -/
theorem shriek_singularHomology₀Section [PathConnectedSpace M] (f : C(M, N)) {d : ℤ}
    (hd : oM.mapFundamentalClass hm f = d • oN.fundamentalClass hn) (x : M) (y : N) (r : L) :
    oM.shriek hm oN hn L f (Nat.add_zero n) (Nat.add_zero n)
        ((singularHomology₀Section L (X := TopCat.of N) y).hom r) =
      d • (singularHomology₀Section L (X := TopCat.of M) x).hom r := by
  -- On a path-connected space the augmentation of zeroth homology is injective.
  refine (ConcreteCategory.injective_of_mono_of_preservesPullback
    ((TopCat.of M).singularHomology₀ε L)) ?_
  rw [oM.singularHomology₀ε_shriek hm oN hn L f hd]
  simp

/-- *The shriek map of the class of a point*: for a continuous map $`f : M \to N` of closed oriented
manifolds of the same dimension, {lean}`M` path-connected and {lean}`N` preconnected, $`f_!` sends
the class $`[y]\, r \in H_0(N; L)` of a point {lean}`y` to $`\deg f \cdot [x] r` for any point
{lean}`x` of {lean}`M`. -/
theorem shriek_singularHomology₀Section_eq_degree_smul [PathConnectedSpace M] [PreconnectedSpace N]
    (f : C(M, N)) (x : M) (y : N) (r : L) :
    oM.shriek hm oN hn L f (Nat.add_zero n) (Nat.add_zero n)
        ((singularHomology₀Section L (X := TopCat.of N) y).hom r) =
      oM.degree oN hm f • (singularHomology₀Section L (X := TopCat.of M) x).hom r :=
  oM.shriek_singularHomology₀Section hm oN hn L f
    (oM.mapFundamentalClass_eq_degree_smul oN hm hn f) x y r

/-- *Capping the fundamental class with a pulled-back top-degree class*: for a continuous map
$`f : M \to N` of closed oriented manifolds of the same dimension {lean}`n` with {lean}`M`
path-connected and {lean}`N` preconnected, and a class $`\alpha \in H^n(N; L)`,
$`[M] \frown f^*\alpha = \deg f \cdot [x] \langle \alpha, [N]\rangle` for any point {lean}`x` of
{lean}`M`. Here $`\langle\alpha, [N]\rangle \in L` is the augmentation of $`[N] \frown \alpha`, and
$`[x]\, r \in H_0(M; L)` is the class of {lean}`x` with coefficient $`r`. -/
theorem singularCapAddHom_singularCohomologyMap_eq_degree_smul [PathConnectedSpace M]
    [PreconnectedSpace N] (f : C(M, N))
    (α : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L n) (x : M) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom (Nat.add_zero n)
        (oM.fundamentalClass hm) ((TopCat.singularCohomologyMap (TopCat.ofHom f) n).hom α) =
      oM.degree oN hm f • (singularHomology₀Section L (X := TopCat.of M) x).hom
        (((TopCat.of N).singularHomology₀ε L).hom ((TopCat.of N).singularCapAddHom ℤ (ρ_ _).inv
          (ρ_ L).hom (Nat.add_zero n) (oN.fundamentalClass hn) α)) := by
  rw [← oM.shriek_singularCapAddHom hm oN hn L f (Nat.add_zero n) (Nat.add_zero n)]
  -- On a path-connected space the augmentation of zeroth homology is injective.
  refine (ConcreteCategory.injective_of_mono_of_preservesPullback
    ((TopCat.of M).singularHomology₀ε L)) ?_
  rw [oM.singularHomology₀ε_shriek_eq_degree_smul hm oN hn L f, map_zsmul]
  simp

end DegreeZero

end HomologicalOrientation

end TauCeti
