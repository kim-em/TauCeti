/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semidirect
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.OneCocycle
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of vector-group semidirect products by a diagonalizable group

Let $`D = D(G)` be the diagonalizable group with coordinate Hopf algebra $`R[G]` and let $`V` be a
comodule over $`R[G]`, so that $`D` acts linearly on the vector group of $`V`. On $`A`-points the
semidirect product $`V_a \rtimes D` is the ordinary semidirect product of the additive group
$`A \otimes_{R} V` by $`D(A)`, acting through {name}`TauCeti.Comodule.pointsRepresentation`.

A regular one-cocycle $`b : V \otimes_{R} R[G]` ({name}`TauCeti.Comodule.IsRegularCocycle₁`) defines
a section $`g \mapsto (b(g), g)` of the projection $`V_a \rtimes D \to D` on the points over every
commutative $`R`-algebra $`A`, and this section is a group homomorphism. Since $`b` is the
coboundary of a vector $`v : V`
({name}`TauCeti.Comodule.eq_regularCoboundary_tensorComponent_monoidCoeff_one`), that splitting is
the conjugate of the standard splitting $`g \mapsto (0, g)` by the element $`1 \otimes v` of the
normal factor. The conjugating vector is a single vector of $`V`, independent of $`A`. Conversely,
when $`R` is a ring and $`G` is commutative, a regular cochain satisfying the cocycle identity on
all points is a regular cocycle; when moreover $`G` is a group, this says that the sections are
multiplicative on all points. Both follow from the universal pair of points of
$`R[G] \otimes_{R} R[G]`.

Combined with the Yoneda description of natural sections
({name}`TauCeti.Comodule.eq_pointSection_of_naturality`), this classifies all splittings of
$`V_a \rtimes D` defined on the functor of points: for a commutative group $`G`, every family of
splittings natural in the value algebra is the splitting of a regular cocycle, hence the conjugate
of the standard splitting by a single vector of $`V`. Conversely, the splitting of a regular cocycle
is natural in the value algebra.

This is the vector-group step in the conjugacy of maximal tori in a connected solvable group:
two tori complementary to a normal vector subgroup on which they act linearly are images of two
splittings, which are then conjugate by a rational point of the vector subgroup.

## Main declarations

* {forward}`TauCeti.Comodule.IsRegularCocycle₁.pointCochain_eq`: on every point, a regular cocycle
  is the coboundary of its identity-character coefficient.
* {forward}`TauCeti.Comodule.IsRegularCocycle₁.pointCochain_mul`: a regular cocycle satisfies the
  cocycle identity on points.
* {forward}`TauCeti.Comodule.isRegularCocycle₁_iff_forall_pointCochain_mul`: conversely, the cocycle
  identity on points characterizes regular cocycles.
* {forward}`TauCeti.Comodule.IsRegularCocycle₁.pointSplitting`: the splitting of the points
  semidirect product defined by a regular cocycle.
* {forward}`TauCeti.Comodule.IsRegularCocycle₁.pointSplitting_apply`: this splitting is the
  conjugate of the standard splitting by a vector independent of the value algebra.
* {forward}`TauCeti.Comodule.IsRegularCocycle₁.isConj_pointSplitting`: it is conjugate to the
  standard splitting by an element of the normal factor.
* {forward}`TauCeti.Comodule.IsRegularCocycle₁.pointSemidirectMap_pointSplitting`: the splitting of
  a regular cocycle is natural in the value algebra.
* {forward}`TauCeti.Comodule.isRegularCocycle₁_of_naturality`: a family of splittings natural in the
  value algebra is the splitting of a regular cocycle.
* {forward}`TauCeti.Comodule.exists_splitting_eq_conj_of_naturality`: such a family is the conjugate
  of the standard splitting by a single vector, independent of the value algebra.

## References

* A. Borel, _Linear Algebraic Groups_, 2nd ed. (1991), §10.6.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., Part I, Chapter 4.
-/

public section

open scoped TensorProduct
open WithConv SemidirectProduct

namespace TauCeti.Comodule

universe u v w x

section Monoid

variable {R : Type u} [CommSemiring R] {G : Type v} [Monoid G]
  {V : Type w} [AddCommGroup V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
  {A : Type x} [CommRing A] [Algebra R A]

/-- The value of a regular coboundary at a point {lean}`g` is
$`1 \otimes v - g \cdot (1 \otimes v)`. -/
@[simp]
theorem pointCochain_regularCoboundary (g : MonoidAlgebra R G →ₐ[R] A) (v : V) :
    pointCochain V g (regularCoboundary (R := R) (G := G) v) =
      1 ⊗ₜ[R] v - endOfPoint V g (1 ⊗ₜ[R] v) := by
  rw [regularCoboundary_apply]
  simp [← MonoidAlgebra.one_def, endOfPoint_tmul, pointCochain_apply]

namespace IsRegularCocycle₁

variable {b : V ⊗[R] MonoidAlgebra R G}

/-- On the points over every commutative {lean}`R`-algebra, a regular cocycle is the coboundary
$`g \mapsto 1 \otimes v - g \cdot (1 \otimes v)` of its identity-character coefficient $`v`. -/
theorem pointCochain_eq (hb : IsRegularCocycle₁ b) (g : MonoidAlgebra R G →ₐ[R] A) :
    pointCochain V g b =
      1 ⊗ₜ[R] LinearMap.tensorComponent (monoidCoeff R G 1) b -
        endOfPoint V g (1 ⊗ₜ[R] LinearMap.tensorComponent (monoidCoeff R G 1) b) := by
  conv_lhs => rw [eq_regularCoboundary_tensorComponent_monoidCoeff_one hb]
  exact pointCochain_regularCoboundary g _

/-- A regular cocycle satisfies the cocycle identity $`b(gh) = b(g) + g \cdot b(h)` on the points
over every commutative {lean}`R`-algebra. -/
theorem pointCochain_mul (hb : IsRegularCocycle₁ b)
    (g h : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointCochain V (g * h).ofConv b =
      pointCochain V g.ofConv b + endOfPoint V g.ofConv (pointCochain V h.ofConv b) := by
  simp only [hb.pointCochain_eq, endOfPoint_convMul, LinearMap.comp_apply, map_sub]
  abel

end IsRegularCocycle₁

end Monoid

section Group

variable {R : Type u} [CommSemiring R] {G : Type v} [Group G]
  {V : Type w} [AddCommGroup V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
  {A : Type x} [CommRing A] [Algebra R A]

namespace IsRegularCocycle₁

variable {b : V ⊗[R] MonoidAlgebra R G}

variable (A) in
/-- The splitting of the points semidirect product $`(A \otimes_{R} V) \rtimes D(A)` defined by a
regular cocycle: the section $`g \mapsto (b(g), g)` as a group homomorphism, which is
{name}`TauCeti.CrossedCocycle.toSplitting` of the crossed cocycle $`g \mapsto b(g)`. -/
noncomputable def pointSplitting (hb : IsRegularCocycle₁ b) :
    (toGroupExtension
      (pointsRepresentation (R := R) (H := MonoidAlgebra R G) (A := A) V).toMulAut).Splitting :=
  CrossedCocycle.toSplitting
    { toFun g := Multiplicative.ofAdd (pointCochain V g.ofConv b)
      map_mul' g h := by simp [hb.pointCochain_mul g h, ofAdd_add] }

variable (A) in
@[simp]
theorem coe_pointSplitting (hb : IsRegularCocycle₁ b) :
    ⇑(hb.pointSplitting A) = pointSection V A b :=
  funext fun g ↦ SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by simp [pointSplitting])) (by simp)

/-- *Splittings by regular cocycles are conjugate to the standard splitting.* On the points over
every commutative {lean}`R`-algebra {lean}`A`, the splitting defined by a regular cocycle {lean}`b`
is the conjugate of the standard splitting $`g \mapsto (0, g)` by $`1 \otimes v`, where $`v` is the
identity-character coefficient of {lean}`b`. The vector $`v` does not depend on {lean}`A`. -/
theorem pointSplitting_apply (hb : IsRegularCocycle₁ b)
    (g : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    hb.pointSplitting A g =
      inl (Multiplicative.ofAdd (1 ⊗ₜ[R] LinearMap.tensorComponent (monoidCoeff R G 1) b)) *
        inr g *
        (inl (Multiplicative.ofAdd (1 ⊗ₜ[R] LinearMap.tensorComponent (monoidCoeff R G 1) b)))⁻¹ :=
  (congrFun (hb.coe_pointSplitting A) g).trans <|
    (pointSection_eq_conj_iff b _ g).2 (hb.pointCochain_eq g.ofConv)

variable (A) in
/-- On the points over every commutative {lean}`R`-algebra, the splitting defined by a regular
cocycle is conjugate to the standard splitting by an element of the normal factor. -/
theorem isConj_pointSplitting (hb : IsRegularCocycle₁ b) :
    (toGroupExtension
      (pointsRepresentation (R := R) (H := MonoidAlgebra R G) (A := A) V).toMulAut).IsConj
        (hb.pointSplitting A) (inr_splitting _) :=
  ⟨_, funext hb.pointSplitting_apply⟩

/-- The splitting defined by a regular cocycle is natural in the value algebra. -/
theorem pointSemidirectMap_pointSplitting (hb : IsRegularCocycle₁ b) {B : Type*} [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (g : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointSemidirectMap V φ (hb.pointSplitting A g) =
      hb.pointSplitting B (AlgHom.mapValue φ g) := by
  rw [coe_pointSplitting, coe_pointSplitting]
  exact pointSemidirectMap_pointSection φ b g

end IsRegularCocycle₁

end Group

section CommMonoid

variable {R : Type u} [CommRing R] {G : Type v} [CommMonoid G]
  {V : Type w} [AddCommGroup V] [Module R V] [Comodule R (MonoidAlgebra R G) V]

/-- *The cocycle identity on points characterizes regular cocycles.* A regular cochain satisfies the
regular cocycle identity exactly when it satisfies $`b(gh) = b(g) + g \cdot b(h)` on the points over
every commutative {lean}`R`-algebra. It suffices to test the universal pair of points of
$`R[G] \otimes_{R} R[G]`. -/
theorem isRegularCocycle₁_iff_forall_pointCochain_mul (b : V ⊗[R] MonoidAlgebra R G) :
    IsRegularCocycle₁ b ↔
      ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g h : WithConv (MonoidAlgebra R G →ₐ[R] A)),
        pointCochain V (g * h).ofConv b =
          pointCochain V g.ofConv b + endOfPoint V g.ofConv (pointCochain V h.ofConv b) := by
  refine ⟨fun hb A _ _ g h ↦ hb.pointCochain_mul g h, fun H ↦ ?_⟩
  have h := H (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)
    (toConv Algebra.TensorProduct.includeLeft) (toConv Algebra.TensorProduct.includeRight)
  rw [← TauCeti.Bialgebra.comulPoint_eq_include_mul] at h
  simp only [endOfPoint_includeLeft_pointCochain_includeRight,
    pointCochain_includeLeft] at h
  have htransport :
      TensorProduct.comm R V _ (Coalgebra.comul.lTensor V b) =
        TensorProduct.comm R V _ (TensorProduct.assoc R V (MonoidAlgebra R G)
          (MonoidAlgebra R G) ((coact (R := R) (C := MonoidAlgebra R G) (M := V)).rTensor _ b +
            b ⊗ₜ[R] 1)) := by
    simpa only [pointCochain_apply, Bialgebra.toLinearMap_comulAlgHom, map_add, add_comm] using h
  rw [isRegularCocycle₁_iff, ← MonoidAlgebra.one_def]
  exact (TensorProduct.comm R V _).injective htransport

end CommMonoid

section CommGroup

variable {R : Type u} [CommRing R] {G : Type v} [CommGroup G]
  {V : Type w} [AddCommGroup V] [Module R V] [Comodule R (MonoidAlgebra R G) V]

/-- A regular cochain is a regular cocycle exactly when its sections of the points semidirect
products $`(A \otimes_{R} V) \rtimes D(A)` are multiplicative for every commutative
{lean}`R`-algebra $`A`. -/
theorem isRegularCocycle₁_iff_forall_pointSection_mul (b : V ⊗[R] MonoidAlgebra R G) :
    IsRegularCocycle₁ b ↔
      ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g h : WithConv (MonoidAlgebra R G →ₐ[R] A)),
        pointSection V A b (g * h) = pointSection V A b g * pointSection V A b h := by
  simp only [pointSection_mul_eq_iff]
  exact isRegularCocycle₁_iff_forall_pointCochain_mul b

/-- *Natural splittings come from regular cocycles.* Let {lean}`s` be a family of splittings of the
points semidirect products $`(A \otimes_{R} V) \rtimes D(A) \to D(A)`, natural in the commutative
{lean}`R`-algebra $`A`. The regular cochain read off from {lean}`s` at the universal point
{lean}`(AlgHom.id R (MonoidAlgebra R G) : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G)` is a regular
cocycle. By {name}`TauCeti.Comodule.eq_pointSection_of_naturality`, {lean}`s` is the splitting
$`g \mapsto (b(g), g)` of this cocycle $`b`. -/
theorem isRegularCocycle₁_of_naturality
    (s : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A],
      (toGroupExtension
        (pointsRepresentation (R := R) (H := MonoidAlgebra R G) (A := A) V).toMulAut).Splitting)
    (hs : ∀ (A B : Type (max u v)) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (φ : A →ₐ[R] B) (g : WithConv (MonoidAlgebra R G →ₐ[R] A)),
      pointSemidirectMap V φ (s A g) = s B (AlgHom.mapValue φ g)) :
    IsRegularCocycle₁ (TensorProduct.comm R (MonoidAlgebra R G) V
      (s (MonoidAlgebra R G) (toConv (AlgHom.id R (MonoidAlgebra R G)))).left.toAdd) := by
  refine (isRegularCocycle₁_iff_forall_pointSection_mul _).2 fun A _ _ g g' ↦ ?_
  have h (g : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
      s A g = pointSection V A (TensorProduct.comm R (MonoidAlgebra R G) V
        (s (MonoidAlgebra R G) (toConv (AlgHom.id R (MonoidAlgebra R G)))).left.toAdd) g :=
    eq_pointSection_of_naturality (fun A _ _ ↦ (s A).toSection) hs A g
  rw [← h (g * g'), ← h g, ← h g']
  exact map_mul (s A) g g'

/-- *Natural splittings of $`V_a \rtimes D` are conjugate to the standard splitting.* Let {lean}`s`
be a family of splittings of the points semidirect products
$`(A \otimes_{R} V) \rtimes D(A) \to D(A)`, natural in the commutative {lean}`R`-algebra $`A`. Then
a single vector $`y : V` conjugates the standard splitting $`g \mapsto (0, g)` to {lean}`s` on the
points over every $`A`: the splitting is conjugation by $`1 \otimes y`. -/
theorem exists_splitting_eq_conj_of_naturality
    (s : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A],
      (toGroupExtension
        (pointsRepresentation (R := R) (H := MonoidAlgebra R G) (A := A) V).toMulAut).Splitting)
    (hs : ∀ (A B : Type (max u v)) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (φ : A →ₐ[R] B) (g : WithConv (MonoidAlgebra R G →ₐ[R] A)),
      pointSemidirectMap V φ (s A g) = s B (AlgHom.mapValue φ g)) :
    ∃ y : V, ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
      (g : WithConv (MonoidAlgebra R G →ₐ[R] A)),
      s A g = inl (Multiplicative.ofAdd ((1 : A) ⊗ₜ[R] y)) * inr g *
        (inl (Multiplicative.ofAdd ((1 : A) ⊗ₜ[R] y)))⁻¹ := by
  set b := TensorProduct.comm R (MonoidAlgebra R G) V
    (s (MonoidAlgebra R G) (toConv (AlgHom.id R (MonoidAlgebra R G)))).left.toAdd
  have hb : IsRegularCocycle₁ b := isRegularCocycle₁_of_naturality s hs
  refine ⟨LinearMap.tensorComponent (monoidCoeff R G 1) b, fun A _ _ g ↦ ?_⟩
  have h : s A g = pointSection V A b g :=
    eq_pointSection_of_naturality (fun A _ _ ↦ (s A).toSection) hs A g
  rw [h, ← IsRegularCocycle₁.coe_pointSplitting A hb]
  exact hb.pointSplitting_apply g

/-- On the points over every commutative {lean}`R`-algebra, a family of splittings of
$`V_a \rtimes D \to D` natural in the value algebra is conjugate to the standard splitting by an
element of the normal factor. -/
theorem isConj_inr_splitting_of_naturality
    (s : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A],
      (toGroupExtension
        (pointsRepresentation (R := R) (H := MonoidAlgebra R G) (A := A) V).toMulAut).Splitting)
    (hs : ∀ (A B : Type (max u v)) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (φ : A →ₐ[R] B) (g : WithConv (MonoidAlgebra R G →ₐ[R] A)),
      pointSemidirectMap V φ (s A g) = s B (AlgHom.mapValue φ g))
    (A : Type (max u v)) [CommRing A] [Algebra R A] :
    (toGroupExtension
      (pointsRepresentation (R := R) (H := MonoidAlgebra R G) (A := A) V).toMulAut).IsConj
        (s A) (inr_splitting _) := by
  obtain ⟨y, hy⟩ := exists_splitting_eq_conj_of_naturality s hs
  exact ⟨_, funext (hy A)⟩

end CommGroup

end TauCeti.Comodule
