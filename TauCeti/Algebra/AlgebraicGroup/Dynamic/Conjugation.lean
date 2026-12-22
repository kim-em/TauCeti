/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugate cocharacters and the Levi subgroups of a dynamic parabolic

Let $`\lambda : \mathbb{G}_m \to G` be a cocharacter of an affine group
$`G = \operatorname{Spec} H`, with dynamic parabolic $`P(\lambda)`, dynamic unipotent subgroup
$`U(\lambda)` and dynamic Levi subgroup $`Z(\lambda)`. A rational point $`g` of $`G` conjugates
$`\lambda` to the cocharacter $`g\lambda g^{-1} : t \mapsto g \lambda(t) g^{-1}`
({forward}`BialgHom.conjCocharacter`), and the dynamic subgroups of $`g\lambda g^{-1}` are the
$`g`-conjugates of those of $`\lambda`, on points over every value algebra and as closed subgroup
schemes.

If $`p` is a rational point of $`P(\lambda)`, conjugation by $`p` preserves $`P(\lambda)` and
$`U(\lambda)`. Hence $`P(p\lambda p^{-1}) = P(\lambda)` and $`U(p\lambda p^{-1}) = U(\lambda)`, and
$`Z(p\lambda p^{-1}) = pZ(\lambda)p^{-1}` is another Levi factor of the same parabolic,
complementary to the same unipotent subgroup. The main theorem says that the normalizer of
$`Z(\lambda)` in $`P(\lambda)` is $`Z(\lambda)` itself: a rational point of $`P(\lambda)`
conjugating $`Z(\lambda)` to itself lies in $`Z(\lambda)`. Consequently $`U(\lambda)` acts freely by
conjugation on the Levi factors $`Z(u\lambda u^{-1})`: distinct rational points of $`U(\lambda)`
give distinct Levi subgroups.

The pointwise heart of the argument is the following. Write $`p = uz` with $`u \in U(\lambda)` and
$`z \in Z(\lambda)`. If $`p` conjugates the generic point $`\lambda(T)` into $`Z(\lambda)`, so does
$`u`, and then the commutator $`u \lambda(T) u^{-1} \lambda(T)^{-1}` lies both in $`Z(\lambda)` and,
since $`\lambda(T)` normalizes $`U(\lambda)`, in $`U(\lambda)`. These meet trivially, so $`u`
commutes with $`\lambda(T)`, that is $`u \in Z(\lambda) \cap U(\lambda) = 1`.

No field, smoothness, connectedness or reductivity hypothesis is needed. The statements about
points hold over every commutative value semiring; those about closed subgroup schemes hold
over a commutative base ring.

## Main declarations

* {forward}`BialgHom.conjCocharacter`: the conjugate of a cocharacter by a rational point.
* {forward}`BialgHom.conj_mem_parabolic_conjCocharacter_iff`,
  {forward}`BialgHom.conj_mem_levi_conjCocharacter_iff` and
  {forward}`BialgHom.conj_mem_unipotent_conjCocharacter_iff`: the dynamic subgroups of a conjugate
  cocharacter are the conjugate subgroups, with
  {forward}`BialgHom.mem_parabolic_conjCocharacter_iff`,
  {forward}`BialgHom.mem_levi_conjCocharacter_iff` and
  {forward}`BialgHom.mem_unipotent_conjCocharacter_iff` testing membership by conjugating back.
* {forward}`BialgHom.limit_conjCocharacter`: the limit along a conjugate cocharacter.
* {forward}`BialgHom.parabolicDefiningHopfIdeal_conjCocharacter`,
  {forward}`BialgHom.leviDefiningHopfIdeal_conjCocharacter` and
  {forward}`BialgHom.unipotentDefiningHopfIdeal_conjCocharacter`: the same for the closed subgroup
  schemes.
* {forward}`BialgHom.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic` and
  {forward}`BialgHom.unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic`: conjugating by a
  rational point of $`P(\lambda)` does not change $`P(\lambda)` or $`U(\lambda)`.
* {forward}`BialgHom.conjugate_leviDefiningHopfIdeal_eq_self_iff` and
  {forward}`BialgHom.stabilizer_leviDefiningHopfIdeal_inf_parabolic`: the normalizer of
  $`Z(\lambda)` in $`P(\lambda)` is $`Z(\lambda)`, on rational points.
* {forward}`BialgHom.exists_subset_levi_conjCocharacter_iff`: a set of rational points of
  $`P(\lambda)` lies in some $`Z(p\lambda p^{-1})` exactly when the limit map agrees on it with
  conjugation by a point of $`P(\lambda)`.
* {forward}`BialgHom.injOn_conjugate_leviDefiningHopfIdeal`: rational points of $`U(\lambda)` act
  freely by conjugation on the Levi factors of $`P(\lambda)` conjugate to $`Z(\lambda)`.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 13.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

/-! ### Conjugate cocharacters -/

section Points

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
variable [CommSemiring A] [Algebra R A]

/-- The *conjugate* $`t \mapsto g \lambda(t) g^{-1}` of a cocharacter $`\lambda` by a rational point
{lean}`g`. On coordinate rings it is $`\lambda` precomposed with the coordinate automorphism of
$`x \mapsto g x g^{-1}`.
-/
noncomputable def conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) : H →ₐc[R] LaurentPolynomial R :=
  l.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom

/-- On coordinates, the conjugate cocharacter precomposes with point conjugation. -/
@[simp]
theorem conjCocharacter_apply (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    (h : H) : l.conjCocharacter g h = l (HopfAlgebra.pointConjugationAlgHom g h) := by
  rw [conjCocharacter, comp_apply]
  exact congrArg l (DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) h)

/-- Conjugating by the identity point does not change a cocharacter. -/
@[simp]
theorem conjCocharacter_one (l : H →ₐc[R] LaurentPolynomial R) : l.conjCocharacter 1 = l := by
  ext h : 1
  rw [conjCocharacter_apply, HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply]

/-- Conjugating by {lean}`g` and then by {lean}`g'` is conjugating by $`g' \cdot g`. -/
@[simp]
theorem conjCocharacter_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g g' : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).conjCocharacter g' = l.conjCocharacter (g' * g) := by
  ext h : 1
  rw [conjCocharacter_apply, conjCocharacter_apply, conjCocharacter_apply,
    HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply]

/-- The conjugate cocharacter sends a unit {lean}`t` to $`g \lambda(t) g^{-1}`. -/
theorem pointsHom_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (t : Aˣ) :
    pointsHom A (l.conjCocharacter g) t =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g * pointsHom A l t *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  rw [pointsHom_apply, pointsHom_apply, conjCocharacter, mapDomain_comp, MonoidHom.comp_apply,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv]

/-- The generic point of the conjugate cocharacter is $`g \lambda(T) g^{-1}`. -/
theorem genericPoint_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    genericPoint A (l.conjCocharacter g) =
      AlgHom.mapValue (H := H) (Algebra.ofId R (LaurentPolynomial A)) g * genericPoint A l *
        (AlgHom.mapValue (H := H) (Algebra.ofId R (LaurentPolynomial A)) g)⁻¹ := by
  rw [genericPoint_eq_pointsHom, genericPoint_eq_pointsHom, pointsHom_conjCocharacter]

/-- *The dynamic parabolic of a conjugate cocharacter* is the conjugate parabolic:
$`P(g\lambda g^{-1}) = gP(\lambda)g^{-1}`. -/
theorem conj_mem_parabolic_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        parabolic A (l.conjCocharacter g) ↔ x ∈ parabolic A l := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, conjCocharacter]
  exact (mem_parabolic_iff_of_surjective _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) l x).symm

/-- *The dynamic Levi of a conjugate cocharacter* is the conjugate Levi:
$`Z(g\lambda g^{-1}) = gZ(\lambda)g^{-1}`. -/
theorem conj_mem_levi_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        levi A (l.conjCocharacter g) ↔ x ∈ levi A l := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, conjCocharacter]
  exact (mem_levi_iff_of_surjective _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) l x).symm

/-- *The dynamic unipotent subgroup of a conjugate cocharacter* is the conjugate subgroup:
$`U(g\lambda g^{-1}) = gU(\lambda)g^{-1}`. -/
theorem conj_mem_unipotent_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        unipotent A (l.conjCocharacter g) ↔ x ∈ unipotent A l := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, conjCocharacter]
  exact (mem_unipotent_iff_of_surjective _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) l x).symm

/-- A point lies in $`P(g\lambda g^{-1})` exactly when its conjugate by $`g^{-1}` lies in
$`P(\lambda)`. -/
theorem mem_parabolic_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    x ∈ parabolic A (l.conjCocharacter g) ↔
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
        AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈ parabolic A l := by
  rw [← conj_mem_parabolic_conjCocharacter_iff l g, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]

/-- *The limit along a conjugate cocharacter* is the conjugate of the limit along the cocharacter
at the point conjugated back: $`\lim_{g\lambda g^{-1}}(x) = g \lim_{\lambda}(g^{-1} x g) g^{-1}`. -/
theorem limit_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    {x : WithConv (H →ₐ[R] A)} (hx : x ∈ parabolic A (l.conjCocharacter g)) :
    limit A (l.conjCocharacter g) ⟨x, hx⟩ =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g *
        limit A l ⟨(AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
          AlgHom.mapValue (H := H) (Algebra.ofId R A) g,
          (mem_parabolic_conjCocharacter_iff l g x).mp hx⟩ *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, mapDomain_limit]
  -- `conjCocharacter` is this composite by definition.
  refine congrArg (limit A (l.comp _)) (Subtype.ext ?_)
  simp only [HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  group

/-- A point lies in $`Z(g\lambda g^{-1})` exactly when its conjugate by $`g^{-1}` lies in
$`Z(\lambda)`. -/
theorem mem_levi_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    x ∈ levi A (l.conjCocharacter g) ↔
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
        AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈ levi A l := by
  rw [← conj_mem_levi_conjCocharacter_iff l g, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]

/-- A point lies in $`U(g\lambda g^{-1})` exactly when its conjugate by $`g^{-1}` lies in
$`U(\lambda)`. -/
theorem mem_unipotent_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    x ∈ unipotent A (l.conjCocharacter g) ↔
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
        AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈ unipotent A l := by
  rw [← conj_mem_unipotent_conjCocharacter_iff l g, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]

/-- Conjugating by a point of the dynamic parabolic does not change it:
$`P(p\lambda p^{-1}) = P(\lambda)` for a rational point {lean}`p` of $`P(\lambda)`. -/
@[simp]
theorem parabolic_conjCocharacter_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    parabolic A (l.conjCocharacter p) = parabolic A l := by
  set q := AlgHom.mapValue (H := H) (Algebra.ofId R A) p
  have hq : q ∈ parabolic A l := parabolic_le_comap (Algebra.ofId R A) hp
  ext x
  rw [mem_parabolic_conjCocharacter_iff, Subgroup.mul_mem_cancel_right _ hq,
    Subgroup.mul_mem_cancel_left _ (inv_mem hq)]

/-- Conjugating by a point of the dynamic parabolic does not change the dynamic unipotent
subgroup: $`U(p\lambda p^{-1}) = U(\lambda)` for a rational point {lean}`p` of $`P(\lambda)`. -/
@[simp]
theorem unipotent_conjCocharacter_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    unipotent A (l.conjCocharacter p) = unipotent A l := by
  set q := AlgHom.mapValue (H := H) (Algebra.ofId R A) p
  have hq : q ∈ parabolic A l := parabolic_le_comap (Algebra.ofId R A) hp
  ext x
  -- `q` also lies in `P(pλp⁻¹) = P(λ)`, so it normalizes `U(pλp⁻¹)` as well.
  have hq' : q ∈ parabolic A (l.conjCocharacter p) := by
    rwa [parabolic_conjCocharacter_of_mem_parabolic l hp]
  refine ⟨fun h => (conj_mem_unipotent_conjCocharacter_iff l p x).mp (conj_mem_unipotent hq' h),
    fun h => (mem_unipotent_conjCocharacter_iff l p x).mpr ?_⟩
  simpa only [inv_inv] using conj_mem_unipotent (inv_mem hq) h

/-- The rational points of $`P(g\lambda g^{-1})`, for a rational point {lean}`g`, are the {lean}`x`
with $`g^{-1} x g` in $`P(\lambda)`. -/
theorem mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem {l : H →ₐc[R] LaurentPolynomial R}
    {g x : WithConv (H →ₐ[R] R)} :
    x ∈ parabolic R (l.conjCocharacter g) ↔ g⁻¹ * x * g ∈ parabolic R l := by
  rw [mem_parabolic_conjCocharacter_iff, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- The rational points of $`Z(g\lambda g^{-1})`, for a rational point {lean}`g`, are the {lean}`x`
with $`g^{-1} x g` in $`Z(\lambda)`. -/
theorem mem_levi_conjCocharacter_iff_inv_mul_mul_mem {l : H →ₐc[R] LaurentPolynomial R}
    {g x : WithConv (H →ₐ[R] R)} :
    x ∈ levi R (l.conjCocharacter g) ↔ g⁻¹ * x * g ∈ levi R l := by
  rw [mem_levi_conjCocharacter_iff, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- A set of rational points of $`P(\lambda)` lies in a Levi subgroup $`Z(p\lambda p^{-1})`, for a
rational point $`p` of $`P(\lambda)`, exactly when the limit map of $`P(\lambda)` agrees on it with
conjugation by a rational point of $`P(\lambda)`. -/
theorem exists_subset_levi_conjCocharacter_iff {l : H →ₐc[R] LaurentPolynomial R}
    {S : Set (WithConv (H →ₐ[R] R))} (hS : S ⊆ parabolic R l) :
    (∃ p ∈ parabolic R l, S ⊆ levi R (l.conjCocharacter p)) ↔
      ∃ q ∈ parabolic R l, ∀ x (hx : x ∈ S), limit R l ⟨x, hS hx⟩ = q * x * q⁻¹ := by
  constructor
  · rintro ⟨p, hp, hle⟩
    refine ⟨limit R l ⟨p, hp⟩ * p⁻¹,
      mul_mem (levi_le_parabolic (limit_mem_levi _)) (inv_mem hp), fun x hx ↦ ?_⟩
    have hy := mem_levi_conjCocharacter_iff_inv_mul_mul_mem.mp (hle hx)
    have hxy : (⟨x, hS hx⟩ : parabolic R l) =
        ⟨p, hp⟩ * ⟨p⁻¹ * x * p, levi_le_parabolic hy⟩ * ⟨p, hp⟩⁻¹ :=
      Subtype.ext (by simp [mul_assoc])
    rw [hxy, map_mul, map_mul, map_inv, limit_of_mem_levi hy]
    group
  · rintro ⟨q, hq, h⟩
    refine ⟨q⁻¹, inv_mem hq, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_levi_conjCocharacter_iff_inv_mul_mul_mem, inv_inv, ← h x hx]
    exact limit_mem_levi _

end Points

/-! ### The closed subgroup schemes -/

section HopfIdeal

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The defining Hopf ideal of $`P(g\lambda g^{-1})` is the {lean}`g`-conjugate of that of
$`P(\lambda)`. -/
theorem parabolicDefiningHopfIdeal_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    parabolicDefiningHopfIdeal (l.conjCocharacter g) = (parabolicDefiningHopfIdeal l).conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g <| by
    rintro ⟨A⟩ x
    rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
      quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    exact conj_mem_parabolic_conjCocharacter_iff l g x

/-- The defining Hopf ideal of $`Z(g\lambda g^{-1})` is the {lean}`g`-conjugate of that of
$`Z(\lambda)`. -/
theorem leviDefiningHopfIdeal_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    leviDefiningHopfIdeal (l.conjCocharacter g) = (leviDefiningHopfIdeal l).conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g fun A x => by
    rw [quotientPointsSubgroup_leviDefiningHopfIdeal, quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact conj_mem_levi_conjCocharacter_iff l g x

/-- The defining Hopf ideal of $`U(g\lambda g^{-1})` is the {lean}`g`-conjugate of that of
$`U(\lambda)`. -/
theorem unipotentDefiningHopfIdeal_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).unipotentDefiningHopfIdeal = l.unipotentDefiningHopfIdeal.conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g <| by
    rintro ⟨A⟩ x
    rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal,
      quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact conj_mem_unipotent_conjCocharacter_iff l g x

/-- For a rational point {lean}`p` of $`P(\lambda)`, the closed subgroup schemes
$`P(p\lambda p^{-1})` and $`P(\lambda)` coincide. -/
@[simp]
theorem parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    parabolicDefiningHopfIdeal (l.conjCocharacter p) = parabolicDefiningHopfIdeal l := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    parabolic_conjCocharacter_of_mem_parabolic l hp]

/-- For a rational point {lean}`p` of $`P(\lambda)`, the closed subgroup schemes
$`U(p\lambda p^{-1})` and $`U(\lambda)` coincide. -/
@[simp]
theorem unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    (l.conjCocharacter p).unipotentDefiningHopfIdeal = l.unipotentDefiningHopfIdeal := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    unipotent_conjCocharacter_of_mem_parabolic l hp]

/-- A rational point of $`P(\lambda)` normalizes $`P(\lambda)`. -/
theorem conjugate_parabolicDefiningHopfIdeal_eq_self_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    (parabolicDefiningHopfIdeal l).conjugate p = parabolicDefiningHopfIdeal l := by
  rw [← parabolicDefiningHopfIdeal_conjCocharacter,
    parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp]

/-- A rational point of $`P(\lambda)` normalizes $`U(\lambda)`. -/
theorem conjugate_unipotentDefiningHopfIdeal_eq_self_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    l.unipotentDefiningHopfIdeal.conjugate p = l.unipotentDefiningHopfIdeal := by
  rw [← unipotentDefiningHopfIdeal_conjCocharacter,
    unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp]

/-- *The normalizer of the dynamic Levi in the dynamic parabolic is the Levi.* A rational point
{lean}`p` of $`P(\lambda)` conjugates the closed subgroup $`Z(\lambda)` to itself exactly when
{lean}`p` lies in $`Z(\lambda)`. -/
theorem conjugate_leviDefiningHopfIdeal_eq_self_iff (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    (leviDefiningHopfIdeal l).conjugate p = leviDefiningHopfIdeal l ↔ p ∈ levi R l := by
  constructor
  · intro h
    -- Test the conjugate of the generic point `λ(T)`, a point of `Z(λ)` over `R[T;T⁻¹]`.
    have hmem := (CommHopfAlgCat.pointConjugation_mem_conjugate_iff (leviDefiningHopfIdeal l) p
      (CommAlgCat.of R (LaurentPolynomial R)) (genericPoint R l)).mpr (by
        rw [quotientPointsSubgroup_leviDefiningHopfIdeal]
        exact genericPoint_mem_levi l)
    rw [h, quotientPointsSubgroup_leviDefiningHopfIdeal] at hmem
    rw [← constPoint_mapValue_ofId, Algebra.ofId_self, AlgHom.mapValue_id,
      MonoidHom.id_apply] at hmem
    exact (conj_genericPoint_mem_levi_iff l hp).mp hmem
  · intro hz
    refine (HopfIdeal.eq_conjugate_of_forall_mem_iff p fun A x => ?_).symm
    have hq : AlgHom.mapValue (H := H) (Algebra.ofId R A) p ∈ levi A l :=
      levi_le_comap (Algebra.ofId R A) hz
    rw [quotientPointsSubgroup_leviDefiningHopfIdeal,
      Subgroup.mul_mem_cancel_right _ (inv_mem hq), Subgroup.mul_mem_cancel_left _ hq]

/-- *The normalizer of the dynamic Levi in the dynamic parabolic*, as a stabilizer: the rational
points of $`P(\lambda)` whose conjugation action fixes $`Z(\lambda)` are the rational points of
$`Z(\lambda)`. -/
theorem stabilizer_leviDefiningHopfIdeal_inf_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    MulAction.stabilizer (WithConv (H →ₐ[R] R)) (leviDefiningHopfIdeal l) ⊓ parabolic R l =
      levi R l := by
  ext p
  rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate]
  exact ⟨fun h => (conjugate_leviDefiningHopfIdeal_eq_self_iff l h.2).mp h.1,
    fun h => ⟨(conjugate_leviDefiningHopfIdeal_eq_self_iff l (levi_le_parabolic h)).mpr h,
      levi_le_parabolic h⟩⟩

/-- A rational point of $`U(\lambda)` fixes $`Z(\lambda)` under conjugation only if it is the
identity. -/
theorem conjugate_leviDefiningHopfIdeal_eq_self_iff_of_mem_unipotent
    (l : H →ₐc[R] LaurentPolynomial R) {u : WithConv (H →ₐ[R] R)} (hu : u ∈ unipotent R l) :
    (leviDefiningHopfIdeal l).conjugate u = leviDefiningHopfIdeal l ↔ u = 1 := by
  rw [conjugate_leviDefiningHopfIdeal_eq_self_iff l (unipotent_le_parabolic hu)]
  exact ⟨eq_one_of_mem_unipotent_of_mem_levi hu, fun h => h ▸ one_mem _⟩

/-- *The unipotent subgroup acts freely on the conjugates of the Levi.* Distinct rational points
$`u` of $`U(\lambda)` give distinct Levi factors $`uZ(\lambda)u^{-1} = Z(u\lambda u^{-1})` of
$`P(\lambda)`. -/
theorem injOn_conjugate_leviDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    Set.InjOn (leviDefiningHopfIdeal l).conjugate (unipotent R l) := by
  intro u₁ hu₁ u₂ hu₂ h
  have hfix : (leviDefiningHopfIdeal l).conjugate (u₂⁻¹ * u₁) = leviDefiningHopfIdeal l := by
    rw [HopfIdeal.conjugate_mul, h, HopfIdeal.conjugate_inv_conjugate]
  rw [conjugate_leviDefiningHopfIdeal_eq_self_iff_of_mem_unipotent l
    (mul_mem (inv_mem hu₂) hu₁), inv_mul_eq_one] at hfix
  exact hfix.symm

end HopfIdeal

end BialgHom
