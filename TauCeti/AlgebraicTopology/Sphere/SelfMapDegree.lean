/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Singular.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-maps of spheres of every degree

For every integer $`m` and every sphere $`S^{n+1}` of positive dimension, this file constructs a
pointed map $`S^{n+1} \to S^{n+1}` of degree $`m` ({forward_lean}`TauCeti.sphereMapOfDegree n m`).
Let $`\iota` be the tautological generalized loop {forward_lean}`TauCeti.sphereGenLoop (n + 1)`, the
collapse $`I^{n+1} \to S^{n+1}` of the boundary of the cube to the north pole. The map is
{name}`GenLoop.toSphere` applied to $`p` for a representative $`p` of the class
$`[\iota]^m \in \pi_{n+1}(S^{n+1})`; it is pointed, and it sends $`[\iota]` to $`[\iota]^m` on
$`\pi_{n+1}` ({forward}`TauCeti.homotopyGroupMap_sphereMapOfDegree`).

Its degree is computed with the Hurewicz map. The Hurewicz class of every generalized loop $`p` is
the image of the Hurewicz class of $`\iota` under $`(\operatorname{toSphere}(p))_*`
({name}`GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp`), the Hurewicz map is additive, and the
Hurewicz class of $`\iota` is an isomorphism $`R \cong H_{n+1}(S^{n+1}; R)`
({name}`TauCeti.isIso_hurewicz_sphereGenLoop`). So the map induces multiplication by $`m` on
$`H_{n+1}(S^{n+1}; R)` and on $`H^{\mathrm{red}}_{n+1}(S^{n+1}; R)`, for coefficients $`R` in every
abelian category with coproducts ({forward}`TauCeti.singularHomologyFunctor_map_sphereMapOfDegree`,
{forward}`TauCeti.reducedSingularHomologyFunctor_map_sphereMapOfDegree`).

In the form used for attaching cells, the map sends the standard generator of
$`H^{\mathrm{red}}_{n+1}(-; R)` of {forward_lean}`TopCat.sphere (n + 1)` to $`m` times the generator
determined by the standard basis of
{forward_lean}`EuclideanSpace ℝ (Fin (n + 2))`
({forward}`TauCeti.reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree`). This is
the degree hypothesis of the cones $`S^{n+1} \cup_f D^{n+2}` of
{name (scope := "TauCeti.Topology.CWComplex.Classical.Sphere.MappingCone")}`TauCeti.sphereMappingCone`,
so it holds for $`f` = {forward_lean}`TauCeti.sphereMapOfDegree n m` for every $`m` and every $`n`.

## Main declarations

* {forward_lean}`TauCeti.sphereMapOfDegree n m`: a pointed self-map of $`S^{n+1}` of degree $`m`.
* {forward}`TauCeti.homotopyGroupMap_sphereMapOfDegree`: it sends the class of the tautological loop
  to its $`m`-th power.
* {forward}`TauCeti.singularHomologyFunctor_map_sphereMapOfDegree`,
  {forward}`TauCeti.reducedSingularHomologyFunctor_map_sphereMapOfDegree`: it acts on the top
  homology and reduced homology of $`S^{n+1}` by $`m`.
* {forward}`TauCeti.reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree`: it sends
  the standard generator of $`H^{\mathrm{red}}_{n+1}` of {forward_lean}`TopCat.sphere (n + 1)` to
  $`m` times the generator of the standard basis.
* {forward}`TauCeti.exists_singularHomologyFunctor_map_sphere_eq_zsmul`,
  {forward}`TauCeti.exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul`: $`S^{n+1}` has a
  based self-map of every degree $`m`, in both forms.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.2 (the degree of a
  map of spheres, and maps of every degree) and Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology

universe v u

namespace TauCeti

variable (n : ℕ)

/-- *A self-map of the sphere $`S^{n+1}` of degree {lean}`m`.* It is {name}`GenLoop.toSphere` of a
representative of the {lean}`m`-th power of the class {lean}`TauCeti.sphereGenLoopClass (n + 1)` of
the tautological loop in $`\pi_{n+1}(S^{n+1})`. It acts on the top homology of $`S^{n+1}` by
{lean}`m` ({forward}`TauCeti.singularHomologyFunctor_map_sphereMapOfDegree`). -/
def sphereMapOfDegree (m : ℤ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
  GenLoop.toSphere (Quotient.out (sphereGenLoopClass (n + 1) ^ m))

/-- {lean}`TauCeti.sphereMapOfDegree n m` fixes the north pole. -/
@[simp]
theorem sphereMapOfDegree_sphereNorthPole (m : ℤ) :
    sphereMapOfDegree n m (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) :=
  GenLoop.toSphere_sphereNorthPole _

/-- *{lean}`TauCeti.sphereMapOfDegree n m` sends the class $`[\iota]` of the tautological loop to
$`[\iota]^m`* on $`\pi_{n+1}(S^{n+1})`. -/
theorem homotopyGroupMap_sphereMapOfDegree (m : ℤ) :
    HomotopyGroup.map (sphereMapOfDegree n m) (sphereMapOfDegree_sphereNorthPole n m)
        (sphereGenLoopClass (n + 1)) =
      sphereGenLoopClass (n + 1) ^ m := by
  -- The proof that the map is pointed mentions `sphereMapOfDegree`, so the map is not unfolded by
  -- rewriting; `GenLoop.map_toSphere_sphereGenLoop` applies to it as `GenLoop.toSphere` of the
  -- chosen representative.
  conv_lhs => rw [sphereGenLoopClass_def, HomotopyGroup.map_mk]
  exact (congrArg (fun p ↦ (⟦p⟧ : HomotopyGroup (Fin (n + 1)) _ (sphereNorthPole (n + 1))))
    (GenLoop.map_toSphere_sphereGenLoop _)).trans (Quotient.out_eq _)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- *{lean}`TauCeti.sphereMapOfDegree n m` acts on $`H_{n+1}(S^{n+1}; R)` by {lean}`m`*, for
coefficients {lean}`R` in every abelian category with coproducts. -/
theorem singularHomologyFunctor_map_sphereMapOfDegree (m : ℤ) :
    ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom (sphereMapOfDegree n m)) =
      m • 𝟙 _ := by
  -- Precompose with the Hurewicz class of the tautological loop, an isomorphism: the composite is
  -- the Hurewicz class of `[ι]ᵐ`, which is `m` times that of `ι`.
  have hout : (⟦Quotient.out (sphereGenLoopClass (n + 1) ^ m)⟧ :
      HomotopyGroup (Fin (n + 1)) _ (sphereNorthPole (n + 1))) = sphereGenLoopClass (n + 1) ^ m :=
    Quotient.out_eq _
  rw [← cancel_epi (GenLoop.hurewicz R (sphereGenLoop (n + 1))), Preadditive.comp_zsmul,
    Category.comp_id, sphereMapOfDegree, ← GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp,
    ← HomotopyGroup.hurewicz_mk, hout, ← HomotopyGroup.hurewicz_mk, ← sphereGenLoopClass_def]
  simpa using map_zsmul (HomotopyGroup.hurewiczHom R n) m (Additive.ofMul (sphereGenLoopClass _))

/-- *{lean}`TauCeti.sphereMapOfDegree n m` acts on $`H^{\mathrm{red}}_{n+1}(S^{n+1}; R)` by
{lean}`m`*: in positive degree, reduced homology is ordinary homology
({name}`TauCeti.reducedSingularHomologySuccIso`). -/
theorem reducedSingularHomologyFunctor_map_sphereMapOfDegree (m : ℤ) :
    (reducedSingularHomologyFunctor R (n + 1)).map (TopCat.ofHom (sphereMapOfDegree n m)) =
      m • 𝟙 _ := by
  rw [← cancel_mono ((reducedSingularHomologySuccIso R n).hom.app _),
    (reducedSingularHomologySuccIso R n).hom.naturality,
    singularHomologyFunctor_map_sphereMapOfDegree, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- *{lean}`TauCeti.sphereMapOfDegree n m` has degree {lean}`m` on {lean}`TopCat.sphere (n + 1)`.*
Read along {name}`ULift.down`, it sends the standard generator of
$`H^{\mathrm{red}}_{n+1}(-; R)` of {lean}`TopCat.sphere (n + 1)`
({name}`TauCeti.reducedSingularHomologyTopCatSphereIso`) to
{lean}`m` times the generator determined by the standard basis of
{lean}`EuclideanSpace ℝ (Fin (n + 2))` ({name}`TauCeti.reducedSingularHomologySphereIso`). This is
the degree hypothesis of the cellular computations for
{name (scope := "TauCeti.Topology.CWComplex.Classical.Sphere.MappingCone")}`TauCeti.sphereMappingCone`.
-/
theorem reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree (m : ℤ) :
    (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
        (reducedSingularHomologyFunctor R (n + 1)).map
          (TopCat.ofHom ((sphereMapOfDegree n m).comp ⟨ULift.down, continuous_uliftDown⟩)) =
      m • (reducedSingularHomologySphereIso R
        (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ)).inv := by
  -- The composite factors through `ULift.down`, whose source is `TopCat.sphere (n + 1)`, as in the
  -- goal; `TopCat.ofHom_comp` would present that source as `TopCat.of (ULift _)` instead.
  refine (congrArg ((reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫ ·)
    ((reducedSingularHomologyFunctor R (n + 1)).map_comp (X := TopCat.sphere.{0} (n + 1))
      (TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩)
      (TopCat.ofHom (sphereMapOfDegree n m)))).trans ?_
  rw [reducedSingularHomologyFunctor_map_sphereMapOfDegree, Preadditive.comp_zsmul,
    Category.comp_id, Preadditive.comp_zsmul,
    reducedSingularHomologyTopCatSphereIso_inv_comp_map_uliftDown]

/-- *The sphere has a self-map of every degree.* For every integer {lean}`m` there is a continuous
self-map $`f` of $`S^{n+1}`, the unit sphere of {lean}`EuclideanSpace ℝ (Fin (n + 2))`, fixing the
north pole, which acts on $`H_{n+1}(S^{n+1}; R)` by multiplication by {lean}`m`, for every
coefficient object $`R` of every abelian category with coproducts. One such map is
{lean}`TauCeti.sphereMapOfDegree n m`. -/
theorem exists_singularHomologyFunctor_map_sphere_eq_zsmul (m : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C),
        ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom f) = m • 𝟙 _ :=
  ⟨sphereMapOfDegree n m, sphereMapOfDegree_sphereNorthPole n m,
    fun R ↦ singularHomologyFunctor_map_sphereMapOfDegree n R m⟩

/-- *The sphere has a self-map of every degree, on reduced homology.* For every integer {lean}`m`
there is a continuous self-map $`f` of $`S^{n+1}`, the unit sphere of
{lean}`EuclideanSpace ℝ (Fin (n + 2))`, fixing the north pole, such that, for every coefficient
object $`R`, the map from {lean}`TopCat.sphere (n + 1)` to $`S^{n+1}` given by $`f` after
{name}`ULift.down` sends the standard generator of $`H^{\mathrm{red}}_{n+1}` to {lean}`m` times the
generator determined by the standard basis. One such map is
{lean}`TauCeti.sphereMapOfDegree n m`. -/
theorem exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul (m : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C),
        (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
            (reducedSingularHomologyFunctor R (n + 1)).map
              (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
          m • (reducedSingularHomologySphereIso R
            (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)).inv :=
  ⟨sphereMapOfDegree n m, sphereMapOfDegree_sphereNorthPole n m,
    fun R ↦ reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree n R m⟩

end TauCeti
