/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat base change of singular homology

Let $`S` be a flat $`R`-algebra. Extension of scalars $`M \mapsto S \otimes_{R} M` is then an exact
functor $`\operatorname{ModuleCat}(R) \to \operatorname{ModuleCat}(S)` which preserves coproducts,
so it commutes with singular homology
({name}`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`). Since it sends the coefficient
module $`R` to $`S \otimes_{R} R \cong S` (the unit isomorphism of the monoidal functor
{name}`ModuleCat.extendScalars`), this gives the universal coefficient isomorphism for flat
coefficients,

$`S \otimes_{R} H_n(X; R) \simeq_{S} H_n(X; S)`

({forward}`TopCat.singularHomologyBaseChangeEquiv`), natural in the space $`X`: it intertwines the
base change of $`f_* : H_n(X; R) \to H_n(Y; R)` with $`f_* : H_n(X; S) \to H_n(Y; S)`
({forward}`TopCat.singularHomologyBaseChangeEquiv_baseChange`). The simplicial version with
coefficient object {forward_lean}`ULift R`, without the naturality, is
{name (scope := "TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients")}`SSet.homologyExtendScalarsIso`.

The main example is $`\mathbb{Z} \to k` for a field $`k` of characteristic zero, which is flat
because $`k` is torsion-free. If $`H_n(X; \mathbb{Z})` is free of finite rank, then $`H_n(X; k)` is
finite-dimensional, and the determinant over $`k` of $`\mathbb{1} - f_*` for a self-map $`f` of $`X`
is the image of the integral determinant
({forward}`TopCat.det_id_sub_singularHomologyMap_eq_algebraMap`). Since $`\mathbb{Z} \to k` is
injective, the two determinants vanish together. This is how an integral determinant condition on
the monodromy of a mapping torus is compared with its rational or real first Betti number.

When moreover $`R \to S` is injective and $`H_n(Y; R)` is flat, for instance free, base change to
$`S` loses nothing about maps into $`Y`: two continuous maps $`f g : X \longrightarrow Y` induce the
same map on $`H_n(-; S)` exactly when they induce the same map on $`H_n(-; R)`
({forward}`TopCat.singularHomologyMap_eq_iff_of_flat`). For $`\mathbb{Z} \to \mathbb{R}` this
compares the actions of self-maps on integral and on real homology when the integral homology is
torsion-free.

## Main declarations

* {forward}`TopCat.singularHomologyBaseChangeEquiv`: $`S \otimes_{R} H_n(X; R) \simeq_{S} H_n(X; S)`
  for a flat $`R`-algebra $`S`.
* {forward}`TopCat.singularHomologyBaseChangeEquiv_baseChange`: its naturality in $`X`.
* {forward}`TopCat.det_id_sub_singularHomologyMap_eq_algebraMap`: for a self-map $`f` and
  $`H_n(X; R)` free, $`\det(\mathbb{1} - f_*)` over $`S` is the image of $`\det(\mathbb{1} - f_*)`
  over $`R`.
* {forward}`TopCat.singularHomologyMap_eq_iff_of_flat`: for $`R \to S` injective and $`H_n(Y; R)`
  flat, two maps into $`Y` agree on $`H_n(-; S)` exactly when they agree on $`H_n(-; R)`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A, the universal coefficient theorem for homology.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct

universe w

namespace TopCat

variable {R S : Type w} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- The isomorphism $`S \otimes_{R} H_n(X; R) \cong H_n(X; S)` in {lean}`ModuleCat S`, natural in
$`X`. -/
private def singularHomologyBaseChangeIso (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R) ⋙
        ModuleCat.extendScalars.{w, w, w} (algebraMap R S) ≅
      (singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S) :=
  -- Extension of scalars along a flat algebra is exact, so it preserves homology.
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{w, w, w} (algebraMap R S)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 ‹_›)
  Functor.singularHomologyFunctorObjCompIso _ _ n ≪≫
    (singularHomologyFunctor (ModuleCat.{w} S) n).mapIso
      (Functor.Monoidal.εIso (ModuleCat.extendScalars.{w, w, w} (algebraMap R S))).symm

variable (R S) in
/-- *Flat base change of singular homology*: for a flat {lean}`R`-algebra {lean}`S`, the universal
coefficient isomorphism $`S \otimes_{R} H_n(X; R) \simeq_{S} H_n(X; S)`. It is natural in {lean}`X`
({forward}`TopCat.singularHomologyBaseChangeEquiv_baseChange`). -/
def singularHomologyBaseChangeEquiv (X : TopCat.{w}) (n : ℕ) :
    S ⊗[R] (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) ≃ₗ[S]
      ((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).obj X :=
  ((ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    (singularHomologyBaseChangeIso n).app X).toLinearEquiv

/-- *Naturality of flat base change*: for a continuous map $`f : X \longrightarrow Y`, the
isomorphism $`S \otimes_{R} H_n(-; R) \simeq H_n(-; S)` carries the base change of $`f_*` over
{lean}`R` to $`f_*` over {lean}`S`. -/
@[simp]
theorem singularHomologyBaseChangeEquiv_baseChange {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (x : S ⊗[R] (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)) :
    singularHomologyBaseChangeEquiv R S Y n
        ((((singularHomologyFunctor (ModuleCat.{w} R) n).obj
          (ModuleCat.of R R)).map f).hom.baseChange S x) =
      (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f).hom
        (singularHomologyBaseChangeEquiv R S X n x) := by
  set g := ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f
  have h₁ : (ModuleCat.extendScalarsAlgebraMapIso _).inv (g.hom.baseChange S x) =
      (ModuleCat.extendScalars (algebraMap R S)).map g
        ((ModuleCat.extendScalarsAlgebraMapIso _).inv x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      simp only [LinearMap.baseChange_tmul]
      rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
        ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
      exact (ModuleCat.ExtendScalars.map_tmul _ g s m).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ := ConcreteCategory.congr_hom
    ((singularHomologyBaseChangeIso (S := S) n).hom.naturality f)
    ((ModuleCat.extendScalarsAlgebraMapIso _).inv x)
  rw [singularHomologyBaseChangeEquiv, singularHomologyBaseChangeEquiv, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h₁]
  exact h₂

/-- *Determinants under flat base change*: for a self-map {lean}`f` of {lean}`X` and $`H_n(X; R)`
free, the determinant of $`\mathbb{1} - f_*` on $`H_n(X; S)` is the image in {lean}`S` of the
determinant of $`\mathbb{1} - f_*` on $`H_n(X; R)`. (When $`H_n(X; R)` has infinite rank, both
determinants are $`1` by convention.) -/
theorem det_id_sub_singularHomologyMap_eq_algebraMap {X : TopCat.{w}} (f : X ⟶ X) (n : ℕ)
    [Module.Free R (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)] :
    (LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f).hom).det =
      algebraMap R S (LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} R) n).obj
          (ModuleCat.of R R)).map f).hom).det := by
  set e := singularHomologyBaseChangeEquiv R S X n
  set g := ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f
  nontriviality S
  by_cases hfin : Module.Finite R
    (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
  · have h : LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f).hom =
        e.toLinearMap ∘ₗ (LinearMap.id - g.hom).baseChange S ∘ₗ e.symm.toLinearMap := by
      ext y
      simp [LinearMap.baseChange_sub, e, g, singularHomologyBaseChangeEquiv_baseChange]
    rw [h, LinearMap.det_conj, LinearMap.det_baseChange]
  · -- A free module whose base change to the nontrivial ring `S` is finite is finite.
    rw [LinearMap.det_eq_one_of_not_module_finite hfin, map_one]
    refine LinearMap.det_eq_one_of_not_module_finite (fun hS ↦ hfin ?_) _
    let b := Module.Free.chooseBasis R
      (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    have := Module.Finite.equiv e.symm
    have := Module.Finite.finite_basis (Algebra.TensorProduct.basis S b)
    exact Module.Finite.of_basis b

/-- *Flat base change detects equality of induced maps.* Let {lean}`S` be a flat {lean}`R`-algebra
with $`R \to S` injective, such as $`\mathbb{R}` over $`\mathbb{Z}`, and suppose $`H_n(Y; R)` is a
flat {lean}`R`-module, for instance a free one. Then two continuous maps
$`f g : X \longrightarrow Y` induce the same map $`H_n(X; S) \to H_n(Y; S)` exactly when they induce
the same map $`H_n(X; R) \to H_n(Y; R)`. -/
theorem singularHomologyMap_eq_iff_of_flat [FaithfulSMul R S] {X Y : TopCat.{w}} (f g : X ⟶ Y)
    (n : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj Y)] :
    ((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f =
        ((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map g ↔
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f =
        ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map g := by
  set eX := singularHomologyBaseChangeEquiv R S X n
  set eY := singularHomologyBaseChangeEquiv R S Y n
  refine ⟨fun h ↦ ModuleCat.hom_ext ?_, fun h ↦ ModuleCat.hom_ext ?_⟩
  · -- The base changes of `f_*` and `g_*` agree, and base change to `S` is injective on maps
    -- into the flat module `Hₙ(Y; R)`.
    refine (LinearMap.baseChange_inj R _ S).1 (LinearMap.ext fun x ↦ eY.injective ?_)
    rw [singularHomologyBaseChangeEquiv_baseChange, singularHomologyBaseChangeEquiv_baseChange, h]
  · refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := eX.surjective y
    rw [← singularHomologyBaseChangeEquiv_baseChange, ← singularHomologyBaseChangeEquiv_baseChange,
      h]

end TopCat
