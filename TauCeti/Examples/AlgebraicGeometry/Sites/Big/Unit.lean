/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import TauCeti.AlgebraicGeometry.Sites.Big.Unit

set_option doc.verso true

/-!
# Examples: values of the big-site module of the structure sheaf

Let $`S` be a scheme. The big-site module
$`(\mathcal{O}_S)^a : (T, h) \mapsto \Gamma(T, h^* \mathcal{O}_S)` of the structure sheaf is the
unit module over the big structure sheaf ({name}`AlgebraicGeometry.Scheme.bigSheafUnitIso`), so its
value on an affine test scheme $`\operatorname{Spec} R \longrightarrow S` is $`R`, as a module over
the value $`\Gamma(\operatorname{Spec} R, \mathcal{O}) \cong R` of the big structure sheaf:

* for every $`S`-scheme $`T`, $`(\mathcal{O}_S)^a(T) = \Gamma(T, \mathcal{O}_T)` as
  $`\Gamma(T, \mathcal{O}_T)`-modules, and for every affine $`S`-scheme $`\operatorname{Spec} R`,
  $`(\mathcal{O}_S)^a(\operatorname{Spec} R) = R`, are the library equivalences
  {name}`AlgebraicGeometry.Scheme.bigSheafUnitObjLinearEquiv` and
  {name}`AlgebraicGeometry.Scheme.bigSheafUnitObjSpecEquiv`; this file specialises them:
* for $`S = \operatorname{Spec} k` and a ring $`L` over $`k`,
  $`(\mathcal{O}_S)^a(\operatorname{Spec} L) = L`: the value at $`\operatorname{Spec} k` over itself
  is $`k`, and the value at $`\operatorname{Spec} k[t]` is $`k[t]`;
* over $`\operatorname{Spec} \mathbb{Q}`,
  $`(\mathcal{O}_S)^a(\operatorname{Spec} \mathbb{Q}(i)) = \mathbb{Q}(i)`, here
  $`\mathbb{Q}(i) = \mathbb{Q} \oplus \mathbb{Q}i` with $`i^2 = -1`, a two-dimensional
  $`\mathbb{Q}`-vector space. The topological inverse image of
  $`\mathcal{O}_{\operatorname{Spec} \mathbb{Q}}` along
  $`\operatorname{Spec} \mathbb{Q}(i) \longrightarrow \operatorname{Spec} \mathbb{Q}` has global
  sections $`\mathbb{Q}`, while the big-site value is not even additively isomorphic to
  $`\mathbb{Q}`, so the big-site module is not computed by the topological inverse image.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Polynomial

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.AlgebraicGeometry.BigSheafUnitExamples

universe u

/-- *$`F^a(\operatorname{Spec} L) = L` for $`F = \mathcal{O}_S`, $`S = \operatorname{Spec} k`.* For
a commutative {lean}`k`-algebra {lean}`L`, the big-site module of the structure sheaf of
$`\operatorname{Spec} k` has value {lean}`L` on
$`\operatorname{Spec} L \longrightarrow \operatorname{Spec} k`. -/
noncomputable def bigSheafUnitObjSpecAlgebraEquiv (k L : Type u) [CommRing k] [CommRing L]
    [Algebra k L] :
    (Scheme.Modules.bigSheaf (MonoidalCategoryStruct.tensorUnit (Spec (.of k)).Modules)).val.obj
      (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ≃ₛₗ[RingHomClass.toRingHom
        (Scheme.bigRingCatSheafObjSpecRingEquiv _ (.of L)
          (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
      L :=
  Scheme.bigSheafUnitObjSpecEquiv _ (.of L) _

/-- *Evaluation at $`\operatorname{Spec} k` over itself is {lean}`k`.* -/
noncomputable def bigSheafUnitObjSpecSelfEquiv (k : Type u) [CommRing k] :
    (Scheme.Modules.bigSheaf (MonoidalCategoryStruct.tensorUnit (Spec (.of k)).Modules)).val.obj
      (op (Over.mk (𝟙 (Spec (.of k))))) ≃ₛₗ[RingHomClass.toRingHom
        (Scheme.bigRingCatSheafObjSpecRingEquiv _ (.of k) (𝟙 (Spec (.of k))))] k :=
  Scheme.bigSheafUnitObjSpecEquiv _ (.of k) _

/-- *Over $`\operatorname{Spec} k`, evaluation at $`\operatorname{Spec} k[t]` is $`k[t]`.* -/
noncomputable def bigSheafUnitObjSpecPolynomialEquiv (k : Type u) [CommRing k] :
    (Scheme.Modules.bigSheaf (MonoidalCategoryStruct.tensorUnit (Spec (.of k)).Modules)).val.obj
      (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))))) ≃ₛₗ[RingHomClass.toRingHom
        (Scheme.bigRingCatSheafObjSpecRingEquiv _ (.of k[X])
          (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))))]
      k[X] :=
  bigSheafUnitObjSpecAlgebraEquiv k k[X]

/-- The Gaussian rationals $`\mathbb{Q}(i) = \mathbb{Q} \oplus \mathbb{Q}i`, $`i^2 = -1`, as
Mathlib's quadratic algebra. -/
abbrev GaussianRat : Type := QuadraticAlgebra ℚ (-1) 0

/-- *$`(\mathcal{O}_{\mathrm{Spec} \mathbb{Q}})^a(\mathrm{Spec} \mathbb{Q}(i)) = \mathbb{Q}(i)`.*
-/
noncomputable def bigSheafUnitObjSpecGaussianRatEquiv :
    (Scheme.Modules.bigSheaf (MonoidalCategoryStruct.tensorUnit (Spec (.of ℚ)).Modules)).val.obj
      (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ GaussianRat))))) ≃ₛₗ[
        RingHomClass.toRingHom (Scheme.bigRingCatSheafObjSpecRingEquiv _ (.of GaussianRat)
          (Spec.map (CommRingCat.ofHom (algebraMap ℚ GaussianRat))))] GaussianRat :=
  bigSheafUnitObjSpecAlgebraEquiv ℚ GaussianRat

/-- *$`(\mathcal{O}_{\operatorname{Spec} \mathbb{Q}})^a(\operatorname{Spec} \mathbb{Q}(i))` is not
the topological inverse image's $`\mathbb{Q}`.* The topological inverse image of
$`\mathcal{O}_{\operatorname{Spec} \mathbb{Q}}` along
$`\operatorname{Spec} \mathbb{Q}(i) \longrightarrow \operatorname{Spec} \mathbb{Q}` has global
sections $`\mathbb{Q}` (the underlying space of $`\operatorname{Spec} \mathbb{Q}(i)` is a point),
whereas the big-site value is not even additively isomorphic to $`\mathbb{Q}`, since it is the
two-dimensional $`\mathbb{Q}`-vector space $`\mathbb{Q}(i)`. -/
theorem isEmpty_bigSheafUnitObjSpecGaussianRat_addEquiv_rat :
    IsEmpty ((Scheme.Modules.bigSheaf
      (MonoidalCategoryStruct.tensorUnit (Spec (.of ℚ)).Modules)).val.obj
        (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ GaussianRat))))) ≃+ ℚ) := by
  refine ⟨fun e ↦ ?_⟩
  let f : GaussianRat ≃+ ℚ := bigSheafUnitObjSpecGaussianRatEquiv.toAddEquiv.symm.trans e
  have := (LinearEquiv.ofBijective f.toAddMonoidHom.toRatLinearMap f.bijective).finrank_eq
  rw [QuadraticAlgebra.finrank_eq_two, Module.finrank_self] at this
  exact absurd this (by norm_num)

end TauCeti.AlgebraicGeometry.BigSheafUnitExamples
