/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Algebra.Group.ZMultiples
import scripts.DocRoles

set_option doc.verso true

/-!
# The absolute Hurewicz theorem

The Hurewicz homomorphism {name}`HomotopyGroup.hurewiczHom` sends the class of a generalized loop
$`p : (I^m, \partial I^m) \to (X, x)` to the image of the generator of $`H_m(I^m, \partial I^m)`
under $`p`. This file proves the *Hurewicz theorem* for it in {lean}`Type 0` and in an arbitrary
universe $`u`: if $`X` is $`(m - 1)`-connected at $`x` and $`m \ge 2`, then with integer
coefficients it is an isomorphism $`\pi_m(X, x) \cong H_m(X; \mathbb{Z})`
({forward}`HomotopyGroup.hurewiczAddEquiv`, {forward}`HomotopyGroup.bijective_hurewicz` in
{lean}`Type 0`, and {forward}`HomotopyGroup.hurewiczUliftAddEquiv`,
{forward}`HomotopyGroup.bijective_hurewicz_ulift` in {forward_lean}`Type u` with coefficients in
{forward_lean}`ModuleCat.of ℤ (ULift.{u} ℤ)`).

The isomorphism is deduced from the cubical Hurewicz isomorphism
({name}`HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv`,
{name}`HomotopyGroup.cubicalHurewiczSingularHomologyUliftAddEquiv`), by comparing the two Hurewicz
maps. They agree up to a sign $`\varepsilon = \pm1` that does not depend on the space
({forward}`HomotopyGroup.exists_hurewicz_eq_units_smul_cubicalHurewicz`,
{forward}`HomotopyGroup.exists_hurewicz_ulift_eq_units_smul_cubicalHurewicz`). Both maps are natural
in based maps, and every generalized loop $`p` is the image of the tautological loop of the sphere
({forward_lean}`TauCeti.sphereGenLoop m` in {lean}`Type 0`,
{forward_lean}`TauCeti.diskBoundaryGenLoop m` in {forward_lean}`Type u`) under a based map
({name}`GenLoop.map_toSphere_sphereGenLoop`,
{name}`GenLoop.map_diskBoundaryMap_diskBoundaryGenLoop`), so it suffices to compare them on that
loop. On $`\pi_m(S^m)` the cubical Hurewicz map is an isomorphism onto $`H_m(S^m; \mathbb{Z})`,
because $`S^m` is $`(m - 1)`-connected ({name}`TauCeti.subsingleton_homotopyGroup_sphere_of_lt`),
and the Hurewicz class of the tautological loop generates $`H_m(S^m; \mathbb{Z}) \cong \mathbb{Z}`
({name}`TauCeti.isIso_hurewicz_sphereGenLoop`, {name}`TauCeti.isIso_hurewicz_diskBoundaryGenLoop`).
An additive map $`\mathbb{Z} \to \mathbb{Z}` whose image contains a generator is multiplication by a
unit, so the two maps differ by a unit of $`\mathbb{Z}` on $`\pi_m(S^m)`, and hence everywhere. The
unit is $`(-1)^{n(n+1)/2}` in degree $`n + 1`
({name (scope := "TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Sign")}`HomotopyGroup.hurewicz_hom_one_eq_neg_one_pow_smul_cubicalHurewicz`).

## Main results

* {forward}`HomotopyGroup.exists_hurewicz_eq_units_smul_cubicalHurewicz`,
  {forward}`HomotopyGroup.exists_hurewicz_ulift_eq_units_smul_cubicalHurewicz`: the Hurewicz map is
  $`\varepsilon` times the cubical Hurewicz map, transported to simplicial singular homology, for a
  universal sign $`\varepsilon`.
* {forward}`HomotopyGroup.bijective_hurewicz`, {forward}`HomotopyGroup.hurewiczAddEquiv`,
  {forward}`HomotopyGroup.bijective_hurewicz_ulift`, and
  {forward}`HomotopyGroup.hurewiczUliftAddEquiv`: *the Hurewicz theorem*,
  $`\pi_{n+2}(X, x) \cong H_{n+2}(X; \mathbb{Z})` for an $`(n + 1)`-connected space in
  {lean}`Type 0` and in an arbitrary universe $`u`.
* {forward}`HomotopyGroup.isIso_hurewiczModuleCatHom`: the same theorem for the Hurewicz morphism
  {name}`HomotopyGroup.hurewiczModuleCatHom` of {lean}`ModuleCat ℤ`.
* {forward}`HomotopyGroup.bijective_hurewiczIntHom_of_simplyConnectedSpace`: its degree-two case,
  $`\pi_2(X, x) \cong H_2(X; \mathbb{Z})` for a simply connected space.
* {forward}`HomotopyGroup.hurewiczLift`, {forward}`HomotopyGroup.hurewiczLift_hurewiczIntHom`: on a
  simply connected space, a family of homomorphisms on $`\pi_2` invariant under base-point change
  descends to $`H_2(X; \mathbb{Z})` and agrees with the family on Hurewicz classes.
* {forward}`HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom`,
  {forward}`HomotopyGroup.isIso_hurewicz_ulift_iff_bijective_zmultiplesHom`: in that range, the
  Hurewicz class of a generalized loop generates $`H_{n+2}(X; \mathbb{Z})` freely exactly when its
  homotopy class generates $`\pi_{n+2}(X, x)` freely.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, Theorems 4.32 and 4.37 (the Hurewicz theorem).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Metric
open scoped Topology.Homotopy

universe u

namespace HomotopyGroup

open TauCeti

section Small

/-- The cubical Hurewicz class of a generalized loop {lean}`p`, read in simplicial singular
homology, is the image of that of the tautological loop {lean}`TauCeti.sphereGenLoop (n + 2)` under
the map induced in homology by {lean}`GenLoop.toSphere p`. -/
private lemma singularCubicalHomologyIso_inv_cubicalHurewicz_mk {X : Type} [TopologicalSpace X]
    {x : X} {n : ℕ} (p : Ω^ (Fin (n + 2)) X x) :
    (singularCubicalHomologyIso ℤ (TopCat.of X) (n + 2)).inv
        (cubicalHurewicz ℤ (n + 1) (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x)) =
      HomologicalComplex.homologyMap
        ((singularChains ℤ).map (TopCat.ofHom (GenLoop.toSphere p))) (n + 2)
        ((singularCubicalHomologyIso ℤ _ (n + 2)).inv (cubicalHurewicz ℤ (n + 1)
          (⟦sphereGenLoop (n + 2)⟧ : HomotopyGroup (Fin (n + 2)) _ _))) := by
  have h := singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality ℤ (GenLoop.toSphere p)
    (GenLoop.toSphere_sphereNorthPole p) (Additive.ofMul ⟦sphereGenLoop (n + 2)⟧)
  rw [cubicalHurewiczHom_apply, cubicalHurewiczHom_apply] at h
  have hp : (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x) = HomotopyGroup.map (GenLoop.toSphere p)
      (GenLoop.toSphere_sphereNorthPole p) ⟦sphereGenLoop (n + 2)⟧ := by
    rw [HomotopyGroup.map_mk, GenLoop.map_toSphere_sphereGenLoop]
  rw [hp]
  exact h.symm

/-- *On the sphere, the two Hurewicz classes of the tautological loop differ by a unit.* The
Hurewicz class of {lean}`TauCeti.sphereGenLoop (n + 2)` with integer coefficients is a unit multiple
of its cubical Hurewicz class, read in simplicial singular homology. -/
private lemma exists_hurewicz_sphereGenLoop_eq_units_smul (n : ℕ) :
    ∃ ε : ℤˣ, (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 2))).hom 1 =
      (ε : ℤ) • (singularCubicalHomologyIso ℤ _ (n + 2)).inv (cubicalHurewicz ℤ (n + 1)
        (⟦sphereGenLoop (n + 2)⟧ : HomotopyGroup (Fin (n + 2)) _ _)) := by
  let ι := sphereGenLoop (n + 2)
  have hS (k : ℕ) (hk : k < n + 2) : Subsingleton (HomotopyGroup (Fin k)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) (sphereNorthPole (n + 2))) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _
  -- The cubical Hurewicz isomorphism `c` of the sphere, read in the same homology group.
  let c : Additive (HomotopyGroup (Fin (n + 2))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) (sphereNorthPole (n + 2))) ≃+
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1 + 1)).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)) :=
    cubicalHurewiczSingularHomologyAddEquiv hS
  -- The Hurewicz class `g` of `ι` generates `Hₙ₊₂(Sⁿ⁺²; ℤ)`: `k ↦ k • g` is bijective.
  let e := (asIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι)).toLinearEquiv
  let g := (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι).hom 1
  have he : ⇑e = fun k : ℤ ↦ k • g := by
    funext k
    rw [← map_zsmul, smul_eq_mul, mul_one, CategoryTheory.Iso.toLinearEquiv_apply, asIso_hom]
  -- `h ∘ c⁻¹` sends `c ⟦ι⟧` to `h ⟦ι⟧ = g`, so `g` is a unit multiple of `c ⟦ι⟧`.
  let h := hurewiczIntHom (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) (sphereNorthPole (n + 2))
    (n + 1)
  obtain ⟨ε, hε⟩ := (h.comp c.symm.toAddMonoidHom).exists_eq_units_smul_of_map_eq
    (he ▸ e.bijective) (x := c (Additive.ofMul ⟦ι⟧)) <| by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      hurewiczIntHom_apply]
    exact congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : ℤ)) (hurewicz_mk (ModuleCat.of ℤ ℤ) (n + 1) ι)
  exact ⟨ε, hε.trans (congrArg _ ((cubicalHurewiczSingularHomologyAddEquiv_apply hS _).trans
    (congrArg _ (cubicalHurewiczHom_apply ℤ (n + 1) _))))⟩

/-- *The Hurewicz map is the cubical Hurewicz map up to a universal sign.* There is a unit
$`\varepsilon` of $`\mathbb{Z}` such that for every space $`X`, point $`x` and class
$`a \in \pi_{n+2}(X, x)`, the Hurewicz class of $`a` with integer coefficients is $`\varepsilon`
times the cubical Hurewicz class of $`a`, read in simplicial singular homology through the inverse
cubical--simplicial comparison. -/
theorem exists_hurewicz_eq_units_smul_cubicalHurewicz (n : ℕ) :
    ∃ ε : ℤˣ, ∀ (X : Type) [TopologicalSpace X] (x : X) (a : HomotopyGroup (Fin (n + 2)) X x),
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1 =
        (ε : ℤ) • (singularCubicalHomologyIso ℤ (TopCat.of X) (n + 2)).inv
          (cubicalHurewicz ℤ (n + 1) a) := by
  obtain ⟨ε, hε⟩ := exists_hurewicz_sphereGenLoop_eq_units_smul n
  refine ⟨ε, fun X _ x a ↦ ?_⟩
  -- Every class is the image of the tautological class of the sphere under a based map, and both
  -- maps are natural.
  induction a using Quotient.inductionOn with | h p => ?_
  rw [hurewicz_mk, GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, hε, singularCubicalHomologyIso_inv_cubicalHurewicz_mk p]
  -- The map induced on singular homology is, by definition, the homology map of the induced chain
  -- map.
  exact map_zsmul (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1 + 1)).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (GenLoop.toSphere p))).hom _ _

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ}

/-- *The Hurewicz theorem.* If $`\pi_k(X, x)` is trivial for every $`k < n + 2`, then the Hurewicz
map $`\pi_{n+2}(X, x) \to H_{n+2}(X; \mathbb{Z})`, $`[p] \mapsto p_*[I^{n+2}]`, is bijective. -/
theorem bijective_hurewicz (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Bijective fun a : HomotopyGroup (Fin (n + 2)) X x ↦
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1 := by
  obtain ⟨ε, hε⟩ := exists_hurewicz_eq_units_smul_cubicalHurewicz n
  have hfun : (fun a : HomotopyGroup (Fin (n + 2)) X x ↦
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1) =
        (fun y ↦ (ε : ℤ) • y) ∘ cubicalHurewiczSingularHomologyAddEquiv hX ∘ Additive.ofMul := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, cubicalHurewiczSingularHomologyAddEquiv_apply,
      cubicalHurewiczHom_apply, toMul_ofMul]
    exact hε X x a
  rw [hfun]
  exact (MulAction.bijective ε).comp
    ((cubicalHurewiczSingularHomologyAddEquiv hX).bijective.comp Additive.ofMul.bijective)

/-- *The Hurewicz isomorphism* $`\pi_{n+2}(X, x) \cong H_{n+2}(X; \mathbb{Z})` for a space {lean}`X`
with $`\pi_k(X, x)` trivial for every $`k < n + 2`. Its forward map is the Hurewicz homomorphism
{name}`HomotopyGroup.hurewiczHom` with integer coefficients, evaluated at $`1 : \mathbb{Z}`
({forward}`HomotopyGroup.hurewiczAddEquiv_apply`). -/
def hurewiczAddEquiv (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X) :=
  AddEquiv.ofBijective (hurewiczIntHom X x (n + 1)) <| by
    convert (bijective_hurewicz hX).comp Additive.toMul.bijective using 1
    funext a
    exact hurewiczIntHom_apply X x (n + 1) a

@[simp]
theorem hurewiczAddEquiv_apply (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    hurewiczAddEquiv hX a = (hurewiczHom (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ _).trans <| by rw [hurewiczIntHom_apply, hurewiczHom_apply]

/-- The forward map of the Hurewicz isomorphism is the integral Hurewicz homomorphism
{name}`HomotopyGroup.hurewiczIntHom`. -/
theorem hurewiczAddEquiv_apply_eq_hurewiczIntHom
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    hurewiczAddEquiv hX a = hurewiczIntHom X x (n + 1) a :=
  AddEquiv.ofBijective_apply _ _ _

/-- *The Hurewicz theorem in {lean}`ModuleCat ℤ`.* If $`\pi_k(X, x)` is trivial for every
$`k < n + 2`, then the Hurewicz morphism {name}`HomotopyGroup.hurewiczModuleCatHom`,
$`\pi_{n+2}(X, x) \longrightarrow H_{n+2}(X; \mathbb{Z})`, is an isomorphism. -/
theorem isIso_hurewiczModuleCatHom (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    IsIso (hurewiczModuleCatHom X x n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 <| by
    convert (hurewiczAddEquiv hX).bijective using 1
    funext a
    exact (hurewiczModuleCatHom_apply X x n a).trans
      (hurewiczAddEquiv_apply_eq_hurewiczIntHom hX a).symm

/-- *The Hurewicz theorem in degree two for a simply connected space*: the integral Hurewicz
homomorphism $`\pi_2(X, x) \to H_2(X; \mathbb{Z})` is bijective at every base point. -/
theorem bijective_hurewiczIntHom_of_simplyConnectedSpace [SimplyConnectedSpace X] (x : X) :
    Function.Bijective (hurewiczIntHom X x 1) := by
  convert (hurewiczAddEquiv (n := 0) fun _ => subsingleton_homotopyGroup_of_lt_two x).bijective
    using 1
  funext a
  exact (hurewiczAddEquiv_apply_eq_hurewiczIntHom _ a).symm

/-- *A family of homomorphisms on $`\pi_2` descends to $`H_2(X; \mathbb{Z})`* for a simply connected
space {lean}`X`: the homomorphism $`f x_0` at a base point $`x_0`, transported along the Hurewicz
isomorphism $`\pi_2(X, x_0) \cong H_2(X; \mathbb{Z})`. When the family is invariant under base-point
change, it agrees with $`f(x)` on the Hurewicz class of every sphere, at every base point $`x`
({forward}`HomotopyGroup.hurewiczLift_hurewiczIntHom`). -/
def hurewiczLift [SimplyConnectedSpace X] {G : Type*} [AddZeroClass G]
    (f : ∀ x : X, Additive (HomotopyGroup (Fin 2) X x) →+ G) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) →+
      G :=
  (f (Classical.arbitrary X)).comp
    (hurewiczAddEquiv (n := 0) fun _ ↦ subsingleton_homotopyGroup_of_lt_two _).symm.toAddMonoidHom

/-- *A family of homomorphisms on $`\pi_2` invariant under base-point change agrees with its descent
to $`H_2(X; \mathbb{Z})` on Hurewicz classes*, at every base point. -/
theorem hurewiczLift_hurewiczIntHom [SimplyConnectedSpace X] {G : Type*} [AddZeroClass G]
    {f : ∀ x : X, Additive (HomotopyGroup (Fin 2) X x) →+ G}
    (hf : ∀ {x y : X} (γ : Path x y) (a : HomotopyGroup (Fin 2) X x),
      f y (Additive.ofMul (homotopyGroupTransport γ a)) = f x (Additive.ofMul a))
    (x : X) (a : Additive (HomotopyGroup (Fin 2) X x)) :
    hurewiczLift f (hurewiczIntHom X x 1 a) = f x a := by
  -- Transport the class to the base point of the definition; both sides are invariant.
  let γ : Path x (Classical.arbitrary X) := PathConnectedSpace.somePath _ _
  rw [← ofMul_toMul a, ← hurewiczIntHom_homotopyGroupTransport γ a.toMul,
    ← hurewiczAddEquiv_apply_eq_hurewiczIntHom (n := 0)
      fun _ ↦ subsingleton_homotopyGroup_of_lt_two _]
  -- Keep `hurewiczAddEquiv` folded, so that it cancels against its inverse.
  simp [hurewiczLift, -hurewiczAddEquiv_apply, hf]

/-- The Hurewicz isomorphism sends the class of a generalized loop {lean}`p` to its Hurewicz class
{name}`GenLoop.hurewicz`, evaluated at $`1 : \mathbb{Z}`. -/
theorem hurewiczAddEquiv_ofMul_mk (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (p : Ω^ (Fin (n + 2)) X x) :
    hurewiczAddEquiv hX (Additive.ofMul ⟦p⟧) = (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
  rw [hurewiczAddEquiv_apply, hurewiczHom_apply]
  exact congrArg (fun f ↦ ModuleCat.Hom.hom f 1) (hurewicz_mk (ModuleCat.of ℤ ℤ) (n + 1) p)

/-- The Hurewicz isomorphism is natural in based maps between $`(n + 1)`-connected spaces. -/
theorem hurewiczAddEquiv_naturality
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y))
    (f : C(X, Y)) (hf : f x = y)
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (hurewiczAddEquiv hX a) =
      hurewiczAddEquiv hY (Additive.ofMul (HomotopyGroup.map f hf a.toMul)) := by
  rw [hurewiczAddEquiv_apply, hurewiczAddEquiv_apply, hurewiczHom_apply, hurewiczHom_apply,
    toMul_ofMul, hurewicz_map, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- *The Hurewicz class of a generalized loop generates exactly when its homotopy class does.* For
an $`(n + 1)`-connected space, the Hurewicz class of {lean}`p` is an isomorphism
$`\mathbb{Z} \cong H_{n+2}(X; \mathbb{Z})` exactly when the class of {lean}`p` generates
$`\pi_{n+2}(X, x)` freely: $`k \mapsto [p]^k` is bijective. -/
theorem isIso_hurewicz_iff_bijective_zmultiplesHom
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) (p : Ω^ (Fin (n + 2)) X x) :
    IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p) ↔
      Function.Bijective
        (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x)) (Additive.ofMul ⟦p⟧)) := by
  have h : ⇑(GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom =
      zmultiplesHom _ ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1) := by
    funext t
    rw [zmultiplesHom_apply, ← map_zsmul, smul_eq_mul, mul_one]
  rw [ConcreteCategory.isIso_iff_bijective, h,
    ← (hurewiczAddEquiv hX).bijective_zmultiplesHom_apply_iff, hurewiczAddEquiv_ofMul_mk]

end Small

/-! ### Arbitrary universes -/

section Universe

/-- In universe $`u`, the cubical Hurewicz class of a generalized loop {lean}`p`, read in singular
homology with coefficients in {lean}`ModuleCat.of ℤ (ULift.{u} ℤ)`, is the image of that of
{lean}`TauCeti.diskBoundaryGenLoop (n + 2)` under $`(\operatorname{diskBoundaryMap}(p))_*`. -/
private lemma singularHomologyUliftAddEquiv_symm_cubicalHurewicz_mk
    {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ} (p : Ω^ (Fin (n + 2)) X x) :
    ((TopCat.of X).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm
        ((singularCubicalHomologyIso (ULift.{u} ℤ) (TopCat.of X) (n + 2)).inv
          (cubicalHurewicz (ULift.{u} ℤ) (n + 1) (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x))) =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (GenLoop.diskBoundaryMap (X := TopCat.of X) p)).hom
        (((TopCat.diskBoundary.{u} (n + 3)).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm
          ((singularCubicalHomologyIso (ULift.{u} ℤ) (TopCat.diskBoundary.{u} (n + 3)) (n + 2)).inv
            (cubicalHurewicz (ULift.{u} ℤ) (n + 1)
              (⟦diskBoundaryGenLoop.{u} (n + 2)⟧ : HomotopyGroup (Fin (n + 2)) _ _)))) := by
  let f := GenLoop.diskBoundaryMap (X := TopCat.of X) p
  let f₀ : C(TopCat.diskBoundary.{u} (n + 3), X) := f.hom
  let ι : HomotopyGroup (Fin (n + 2)) (TopCat.diskBoundary.{u} (n + 3))
      (diskBoundaryNorthPole.{u} (n + 2)) := ⟦diskBoundaryGenLoop.{u} (n + 2)⟧
  have h := singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality (ULift.{u} ℤ) f₀
    (GenLoop.diskBoundaryMap_diskBoundaryNorthPole (X := TopCat.of X) p) (Additive.ofMul ι)
  rw [cubicalHurewiczHom_apply, cubicalHurewiczHom_apply] at h
  have hp : (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x) =
      HomotopyGroup.map f₀ (GenLoop.diskBoundaryMap_diskBoundaryNorthPole (X := TopCat.of X) p) ι :=
    (HomotopyGroup.map_mk f₀ _ _).symm ▸
      (congrArg Quotient.mk''
        (GenLoop.map_diskBoundaryMap_diskBoundaryGenLoop (X := TopCat.of X) p)).symm
  rw [hp]
  -- `TopCat.ofHom f₀` and `f` coincide by definition in `TopCat`.
  exact (congrArg ((TopCat.of X).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm h.symm).trans
    (TopCat.singularHomologyUliftAddEquiv_symm_naturality.{u, 0} ℤ f (n + 2) _)

/-- *On $`\partial\mathbb{D} (n + 3)`, the two Hurewicz classes of the tautological loop differ by a
unit.* -/
private lemma exists_hurewicz_diskBoundaryGenLoop_eq_units_smul (n : ℕ) :
    ∃ ε : ℤˣ,
      (GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) (diskBoundaryGenLoop.{u} (n + 2))).hom 1 =
        (ε : ℤ) •
          ((TopCat.diskBoundary.{u} (n + 3)).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm
            ((singularCubicalHomologyIso (ULift.{u} ℤ) (TopCat.diskBoundary.{u} (n + 3))
              (n + 2)).inv (cubicalHurewicz (ULift.{u} ℤ) (n + 1)
                (⟦diskBoundaryGenLoop.{u} (n + 2)⟧ : HomotopyGroup (Fin (n + 2)) _ _))) := by
  let ι := diskBoundaryGenLoop.{u} (n + 2)
  have hS (k : ℕ) (hk : k < n + 2) : Subsingleton (HomotopyGroup (Fin k)
      (TopCat.diskBoundary.{u} (n + 3)) (diskBoundaryNorthPole.{u} (n + 2))) :=
    (homeomorphEquiv (Homeomorph.ulift : TopCat.diskBoundary.{u} (n + 3) ≃ₜ _)
      _).subsingleton_congr.mpr
        (subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _)
  let c := cubicalHurewiczSingularHomologyUliftAddEquiv hS
  -- Precomposing the `ULift.{u} ℤ`-module isomorphism `GenLoop.hurewicz` with `ULift.up` gives a
  -- `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] H_{n+2}(∂𝔻 (n + 3); ULift.{u} ℤ)` sending `k` to `k • g`.
  let e := (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm.trans
    (asIso (GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) ι)).toLinearEquiv
  let g := (GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) ι).hom 1
  have he : ⇑e = fun k : ℤ ↦ k • g := by
    funext k
    have hk : (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm k = k • (1 : ULift.{u} ℤ) :=
      ULift.ext (by simp)
    rw [LinearEquiv.trans_apply, hk, CategoryTheory.Iso.toLinearEquiv_apply, asIso_hom, map_zsmul]
  let h := hurewiczUliftIntHom (TopCat.diskBoundary.{u} (n + 3))
    (diskBoundaryNorthPole.{u} (n + 2)) (n + 1)
  obtain ⟨ε, hε⟩ := (h.comp c.symm.toAddMonoidHom).exists_eq_units_smul_of_map_eq
    (he ▸ e.bijective) (x := c (Additive.ofMul ⟦ι⟧)) (by simp [h, g])
  exact ⟨ε, hε.trans (congrArg _ ((cubicalHurewiczSingularHomologyUliftAddEquiv_apply hS _).trans
    (congrArg _ (congrArg _ (cubicalHurewiczHom_apply (ULift.{u} ℤ) (n + 1) _)))))⟩

/-- *In every universe, the Hurewicz map agrees with the cubical Hurewicz map up to a universal
sign.* There is a unit $`\varepsilon` of $`\mathbb{Z}` such that for every space $`X` in
{lean}`Type u`, point $`x : X`, and class $`a \in \pi_{n+2}(X, x)`, the Hurewicz class of $`a` with
coefficients in {lean}`ModuleCat.of ℤ (ULift.{u} ℤ)` is $`\varepsilon` times its cubical Hurewicz
class over {lean}`ULift.{u} ℤ`, transported to singular homology. -/
theorem exists_hurewicz_ulift_eq_units_smul_cubicalHurewicz (n : ℕ) :
    ∃ ε : ℤˣ, ∀ (X : Type u) [TopologicalSpace X] (x : X)
      (a : HomotopyGroup (Fin (n + 2)) X x),
      (hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1) a).hom 1 =
        (ε : ℤ) • ((TopCat.of X).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm
          ((singularCubicalHomologyIso (ULift.{u} ℤ) (TopCat.of X) (n + 2)).inv
            (cubicalHurewicz (ULift.{u} ℤ) (n + 1) a)) := by
  obtain ⟨ε, hε⟩ := exists_hurewicz_diskBoundaryGenLoop_eq_units_smul.{u} n
  refine ⟨ε, fun X _ x a ↦ ?_⟩
  induction a using Quotient.inductionOn with | h p => ?_
  rw [hurewicz_mk, GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, hε, singularHomologyUliftAddEquiv_symm_cubicalHurewicz_mk p]
  exact map_zsmul (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (GenLoop.diskBoundaryMap (X := TopCat.of X) p)).hom _ _

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ}

/-- *The absolute Hurewicz theorem in every universe.* If $`\pi_k(X, x)` is trivial for every
$`k < n + 2`, then for a space {lean}`X : Type u` the Hurewicz map
$`\pi_{n+2}(X, x) \to H_{n+2}(X; \operatorname{ULift}_u(\mathbb{Z}))`, $`[p] \mapsto p_*[I^{n+2}]`,
is bijective. -/
theorem bijective_hurewicz_ulift
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Bijective fun a : HomotopyGroup (Fin (n + 2)) X x ↦
      (hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1) a).hom 1 := by
  obtain ⟨ε, hε⟩ := exists_hurewicz_ulift_eq_units_smul_cubicalHurewicz.{u} n
  have hfun : (fun a : HomotopyGroup (Fin (n + 2)) X x ↦
      (hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1) a).hom 1) =
        (fun y ↦ (ε : ℤ) • y) ∘
          cubicalHurewiczSingularHomologyUliftAddEquiv hX ∘ Additive.ofMul := by
    funext a
    rw [Function.comp_apply, Function.comp_apply,
      cubicalHurewiczSingularHomologyUliftAddEquiv_apply, cubicalHurewiczHom_apply, toMul_ofMul]
    exact hε X x a
  rw [hfun]
  exact (MulAction.bijective ε).comp
    ((cubicalHurewiczSingularHomologyUliftAddEquiv hX).bijective.comp Additive.ofMul.bijective)

/-- *The Hurewicz isomorphism in an arbitrary universe* $`u`,
$`\pi_{n+2}(X, x) \cong H_{n+2}(X; \operatorname{ULift}_u(\mathbb{Z}))`, for a space
{lean}`X : Type u` with $`\pi_k(X, x)` trivial for every $`k < n + 2`. Its forward map is
{name}`HomotopyGroup.hurewiczHom` with coefficients in {lean}`ModuleCat.of ℤ (ULift.{u} ℤ)`,
evaluated at {lean}`1 : ULift.{u} ℤ` ({forward}`HomotopyGroup.hurewiczUliftAddEquiv_apply`). -/
def hurewiczUliftAddEquiv (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) :=
  AddEquiv.ofBijective (hurewiczUliftIntHom X x (n + 1)) <| by
    convert (bijective_hurewicz_ulift hX).comp Additive.toMul.bijective using 1
    funext a
    exact hurewiczUliftIntHom_apply X x (n + 1) a

/-- The forward homomorphism of the integral Hurewicz equivalence is the integral Hurewicz map. -/
theorem hurewiczUliftAddEquiv_toAddMonoidHom
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    (hurewiczUliftAddEquiv hX).toAddMonoidHom = hurewiczUliftIntHom X x (n + 1) := (rfl)

/-- {name}`HomotopyGroup.hurewiczUliftAddEquiv` evaluates {name}`hurewiczHom` at
{lean}`1 : ULift.{u} ℤ`. -/
@[simp]
theorem hurewiczUliftAddEquiv_apply (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    hurewiczUliftAddEquiv hX a =
      (hurewiczHom (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1) a).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ _).trans <| by rw [hurewiczUliftIntHom_apply, hurewiczHom_apply]

/-- {name}`HomotopyGroup.hurewiczUliftAddEquiv` sends the class of a generalized loop {lean}`p` to
its Hurewicz class {name}`GenLoop.hurewicz`, evaluated at {lean}`1 : ULift.{u} ℤ`. -/
theorem hurewiczUliftAddEquiv_ofMul_mk (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (p : Ω^ (Fin (n + 2)) X x) :
    hurewiczUliftAddEquiv hX (Additive.ofMul ⟦p⟧) =
      (GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) p).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ _).trans (hurewiczUliftIntHom_mk p)

/-- {name}`HomotopyGroup.hurewiczUliftAddEquiv` is natural in based maps between
$`(n + 1)`-connected spaces in universe $`u`. -/
theorem hurewiczUliftAddEquiv_naturality
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y))
    (f : C(X, Y)) (hf : f x = y)
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom (hurewiczUliftAddEquiv hX a) =
      hurewiczUliftAddEquiv hY (Additive.ofMul (HomotopyGroup.map f hf a.toMul)) := by
  rw [hurewiczUliftAddEquiv_apply, hurewiczUliftAddEquiv_apply, hurewiczHom_apply,
    hurewiczHom_apply, toMul_ofMul, hurewicz_map, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- *In every universe, the Hurewicz class of a generalized loop generates exactly when its homotopy
class does.* For an $`(n + 1)`-connected space {lean}`X : Type u`, the Hurewicz class of {lean}`p`
is an isomorphism
$`\operatorname{ULift}_u(\mathbb{Z}) \cong H_{n+2}(X; \operatorname{ULift}_u(\mathbb{Z}))` in
{lean}`ModuleCat.{u} ℤ` if and only if the class of {lean}`p` generates $`\pi_{n+2}(X, x)` freely
($`k \mapsto [p]^k` is bijective). -/
theorem isIso_hurewicz_ulift_iff_bijective_zmultiplesHom
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) (p : Ω^ (Fin (n + 2)) X x) :
    IsIso (GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) p) ↔
      Function.Bijective
        (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x)) (Additive.ofMul ⟦p⟧)) := by
  have h : ⇑(GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) p).hom ∘ ⇑Equiv.ulift.symm =
      zmultiplesHom _ ((GenLoop.hurewicz (ModuleCat.of ℤ (ULift.{u} ℤ)) p).hom 1) := by
    funext k
    have hk : (Equiv.ulift : ULift.{u} ℤ ≃ ℤ).symm k = k • (1 : ULift.{u} ℤ) :=
      ULift.ext (by simp)
    rw [Function.comp_apply, zmultiplesHom_apply, hk, map_zsmul]
  rw [ConcreteCategory.isIso_iff_bijective, ← Equiv.ulift.symm.bijective_comp, h,
    ← (hurewiczUliftAddEquiv hX).bijective_zmultiplesHom_apply_iff, hurewiczUliftAddEquiv_ofMul_mk]

end Universe

end HomotopyGroup
