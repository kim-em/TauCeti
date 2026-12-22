/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwoSidedTranslation
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugation action of an affine group on itself as a comodule algebra

Let $`H` be a commutative Hopf algebra over a commutative semiring $`R`, the coordinate ring of the
affine group $`G = \operatorname{Spec} H`. The group $`G` acts on itself on the right by
conjugation, $`(x, g) \mapsto g^{-1} \cdot x \cdot g`. This file records that action as a right
comodule algebra structure on $`H` over itself
({forward}`TauCeti.HopfAlgebra.conjugationComoduleAlgebra`), and names its coinvariants: the
*conjugation-invariant functions* $`O(G)^G` ({forward}`TauCeti.HopfAlgebra.conjugationInvariants`),
the coordinate ring of the conjugation quotient $`G // G`.

The left-action coordinate morphism {name}`TauCeti.HopfAlgebra.conjugationAlgHom` puts the
conjugating variable first. The right coaction here puts the acted-on variable first, as the
convention of {name}`TauCeti.ComoduleAlgebra` requires, and conjugates by the inverse point so that
coassociativity holds without commutativity of $`G`. Both actions have the same invariants
({forward}`TauCeti.HopfAlgebra.mem_conjugationInvariants_iff_conjugationAlgHom`).

An invariant function takes the same value at conjugate points: for every commutative $`R`-algebra
$`A` and all $`g, x \in G(A)`, $`f(g x g^{-1}) = f(x)`
({forward}`TauCeti.HopfAlgebra.conjugationInvariants_apply_conj`). Restricting points of $`G` to the
invariants is therefore constant on $`G(A)`-conjugacy classes
({forward}`TauCeti.HopfAlgebra.comp_val_conjugationInvariants_conj`); this is the conjugation
invariance of the quotient map $`\chi_G : G \to G // G` on points.

## Main declarations

* {forward}`TauCeti.HopfAlgebra.conjugationCoactAlgHom`: the coordinate morphism of right
  conjugation.
* {forward}`TauCeti.HopfAlgebra.productMap_comp_conjugationCoactAlgHom`: on points it is
  $`(x, g) \mapsto g^{-1} \cdot x \cdot g`.
* {forward}`TauCeti.HopfAlgebra.conjugationComoduleAlgebra`: the conjugation action as a comodule
  algebra.
* {forward}`TauCeti.HopfAlgebra.conjugationInvariants`: the conjugation-invariant functions.
* {forward}`TauCeti.HopfAlgebra.mem_conjugationInvariants_iff_forall_conj`: a function is invariant
  exactly when it is constant on conjugacy classes of points with values in every commutative
  algebra.
* {forward}`TauCeti.HopfAlgebra.conjugationInvariants_eq_classFunctions`: the invariant functions
  are the class functions.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §3.5 and §10.20.
* R. Steinberg, _Regular elements of semisimple algebraic groups_, Publ. Math. IHÉS *25* (1965),
  §6.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

universe u v w

variable {R : Type u} {H : Type v} [CommSemiring R] [CommSemiring H]
variable [_root_.HopfAlgebra R H]

variable (R H) in
/-- The coordinate algebra morphism $`H \to H \otimes_{R} H` of the right conjugation action
$`(x, g) \mapsto g^{-1} \cdot x \cdot g` of an affine group on itself. The first tensor factor is
the acted-on variable and the second the acting variable: as a universal point it is
$`i_2^{-1} \cdot i_1 \cdot i_2`. -/
noncomputable def conjugationCoactAlgHom : H →ₐ[R] H ⊗[R] H :=
  BialgHom.twoSidedTranslationCoactAlgHom (BialgHom.id R H) (BialgHom.id R H)

/-- Translation along two identity maps is right conjugation. -/
theorem _root_.BialgHom.twoSidedTranslationCoactAlgHom_id :
    BialgHom.twoSidedTranslationCoactAlgHom (BialgHom.id R H) (BialgHom.id R H) =
      conjugationCoactAlgHom R H :=
  (rfl)

/-- The conjugation coaction is the convolution product $`i_2^{-1} \cdot i_1 \cdot i_2` of the two
universal tensor-factor points. -/
theorem toConv_conjugationCoactAlgHom :
    toConv (conjugationCoactAlgHom R H) =
      (toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H))⁻¹ *
        toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) *
        toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) := by
  rw [← BialgHom.twoSidedTranslationCoactAlgHom_id,
    BialgHom.toConv_twoSidedTranslationCoactAlgHom, BialgHom.mapDomain_id,
    MonoidHom.id_apply]

/-- Evaluating the conjugation coaction at an acted-on point {lean}`x` and an acting point {lean}`g`
gives $`g^{-1} \cdot x \cdot g`. -/
@[simp]
theorem productMap_comp_conjugationCoactAlgHom {A : Type w} [CommSemiring A] [Algebra R A]
    (x g : WithConv (H →ₐ[R] A)) :
    (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp (conjugationCoactAlgHom R H) =
      (g⁻¹ * x * g).ofConv := by
  simpa only [BialgHom.twoSidedTranslationCoactAlgHom_id, BialgHom.mapDomain_id,
    MonoidHom.id_apply] using
    BialgHom.productMap_comp_twoSidedTranslationCoactAlgHom
      (BialgHom.id R H) (BialgHom.id R H) x g

/-- *The conjugation action of an affine group on itself, as a comodule algebra structure on
{lean}`H` over itself.* Its coaction is {name}`TauCeti.HopfAlgebra.conjugationCoactAlgHom`. It is
not an instance, since {lean}`H` already carries the regular comodule algebra structure
{name}`TauCeti.ComoduleAlgebra.instSelf` of right translation. -/
@[implicit_reducible]
noncomputable def conjugationComoduleAlgebra : ComoduleAlgebra R H H :=
  BialgHom.twoSidedTranslationComoduleAlgebra (BialgHom.id R H) (BialgHom.id R H)

/-- The coaction of the conjugation comodule algebra is the conjugation coaction. -/
-- Not `@[simp]`: the instance unfolds to a corestricted biregular comodule, so `simp` already
-- rewrites the left-hand side by `Comodule.corestrict_coact`.
theorem conjugationComoduleAlgebra_coact_apply (a : H) :
    letI := conjugationComoduleAlgebra (R := R) (H := H)
    Comodule.coact (R := R) (C := H) a = conjugationCoactAlgHom R H a := by
  simpa only [conjugationComoduleAlgebra, BialgHom.twoSidedTranslationCoactAlgHom_id] using
    BialgHom.twoSidedTranslationComoduleAlgebra_coact_apply
      (BialgHom.id R H) (BialgHom.id R H) a

/-- The coaction algebra morphism of the conjugation comodule algebra is the conjugation
coaction. -/
-- Priority `high`: it goes before `BialgHom.twoSidedTranslationComoduleAlgebra_coactAlgHom`, which
-- also matches because `conjugationComoduleAlgebra` unfolds to the two-sided translation instance.
@[simp high]
theorem conjugationComoduleAlgebra_coactAlgHom :
    letI := conjugationComoduleAlgebra (R := R) (H := H)
    ComoduleAlgebra.coactAlgHom R H H = conjugationCoactAlgHom R H := by
  simpa only [conjugationComoduleAlgebra, BialgHom.twoSidedTranslationCoactAlgHom_id] using
    BialgHom.twoSidedTranslationComoduleAlgebra_coactAlgHom
      (BialgHom.id R H) (BialgHom.id R H)

variable (R H) in
/-- The *conjugation-invariant functions* $`O(G)^G` on the affine group
$`G = \operatorname{Spec} H`: the coinvariants of the conjugation comodule algebra. They are the
coordinate ring of the conjugation quotient $`G // G`. -/
noncomputable def conjugationInvariants : Subalgebra R H :=
  letI := conjugationComoduleAlgebra (R := R) (H := H)
  ComoduleAlgebra.coinvariants R H H

variable (R H) in
/-- The conjugation invariants are the coinvariants of the conjugation comodule algebra. -/
theorem conjugationInvariants_def :
    conjugationInvariants R H =
      letI := conjugationComoduleAlgebra (R := R) (H := H)
      ComoduleAlgebra.coinvariants R H H :=
  (rfl)

/-- A function is conjugation invariant exactly when the conjugation coaction sends it to
$`f \otimes 1`. -/
theorem mem_conjugationInvariants {f : H} :
    f ∈ conjugationInvariants R H ↔ conjugationCoactAlgHom R H f = f ⊗ₜ[R] 1 := by
  let := conjugationComoduleAlgebra (R := R) (H := H)
  rw [conjugationInvariants_def, ComoduleAlgebra.mem_coinvariants,
    conjugationComoduleAlgebra_coact_apply]

/-- A conjugation invariant is a unit of the invariants exactly when it is a unit of {lean}`H`: the
inverse of an invariant unit is again invariant
({name}`TauCeti.ComoduleAlgebra.isUnit_coinvariants_iff`).
-/
theorem isUnit_conjugationInvariants_iff {f : conjugationInvariants R H} :
    IsUnit f ↔ IsUnit (f : H) :=
  letI := conjugationComoduleAlgebra (R := R) (H := H)
  ComoduleAlgebra.isUnit_coinvariants_iff

/-- *An invariant function is constant on conjugacy classes of points*: for every commutative
{lean}`R`-algebra {lean}`A` and all {lean}`A`-points {lean}`g` and {lean}`x`,
$`f(g \cdot x \cdot g^{-1}) = f(x)`. -/
theorem conjugationInvariants_apply_conj {f : H} (hf : f ∈ conjugationInvariants R H)
    {A : Type w} [CommSemiring A] [Algebra R A] (g x : WithConv (H →ₐ[R] A)) :
    (g * x * g⁻¹).ofConv f = x.ofConv f := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, inv_inv] using
    BialgHom.apply_eq_of_twoSidedTranslationCoactAlgHom_eq_tmul_one
      (BialgHom.id R H) (BialgHom.id R H) (mem_conjugationInvariants.mp hf) x g⁻¹

/-- *The quotient map is conjugation invariant on points.* Restricting an {lean}`A`-point of $`G` to
the conjugation-invariant functions, the {lean}`A`-point of $`G // G` it defines, is constant on
$`G(A)`-conjugacy classes. -/
theorem comp_val_conjugationInvariants_conj {A : Type w} [CommSemiring A] [Algebra R A]
    (g x : WithConv (H →ₐ[R] A)) :
    (g * x * g⁻¹).ofConv.comp (conjugationInvariants R H).val =
      x.ofConv.comp (conjugationInvariants R H).val :=
  AlgHom.ext fun f ↦ conjugationInvariants_apply_conj f.property g x

/-- A function is conjugation invariant exactly when it is constant on conjugacy classes of
points with values in every commutative {lean}`R`-algebra in the universe of {lean}`H`. -/
theorem mem_conjugationInvariants_iff_forall_conj {f : H} :
    f ∈ conjugationInvariants R H ↔
      ∀ (A : Type v) [CommSemiring A] [Algebra R A] (g x : WithConv (H →ₐ[R] A)),
        (g * x * g⁻¹).ofConv f = x.ofConv f := by
  refine ⟨fun hf A _ _ g x ↦ conjugationInvariants_apply_conj hf g x, fun h ↦ ?_⟩
  apply mem_conjugationInvariants.mpr
  apply (BialgHom.twoSidedTranslationCoactAlgHom_eq_tmul_one_iff
    (BialgHom.id R H) (BialgHom.id R H)).mpr
  intro A _ _ x g
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, inv_inv] using h A g⁻¹ x

/-- The conjugation invariants are also the invariants of the left conjugation coaction
{name}`TauCeti.HopfAlgebra.conjugationAlgHom`, whose conjugating variable comes first. -/
theorem mem_conjugationInvariants_iff_conjugationAlgHom {f : H} :
    f ∈ conjugationInvariants R H ↔
      conjugationAlgHom (R := R) (H := H) f = (1 : H) ⊗ₜ[R] f := by
  rw [mem_conjugationInvariants_iff_forall_conj]
  refine ⟨fun h ↦ ?_, fun h A _ _ g x ↦ ?_⟩
  · have hc := h (H ⊗[R] H) (toConv Algebra.TensorProduct.includeLeft)
      (toConv Algebra.TensorProduct.includeRight)
    rw [← ofConv_toConv (conjugationAlgHom (R := R) (H := H)), toConv_conjugationAlgHom]
    simpa [Bialgebra.TensorProduct.includeLeft_toAlgHom,
      Bialgebra.TensorProduct.includeRight_toAlgHom] using hc
  · have hc := AlgHom.congr_fun
      (productMap_comp_conjugationAlgHom (R := R) (H := H) g x) f
    rw [AlgHom.comp_apply, h] at hc
    simpa using hc.symm

variable (R H) in
/-- *The conjugation-invariant functions are the class functions*: the coinvariants of the right
conjugation coaction are the equalizer {name}`TauCeti.HopfAlgebra.classFunctions` of the left
conjugation coordinate map and the second-factor inclusion. -/
theorem conjugationInvariants_eq_classFunctions :
    conjugationInvariants R H = classFunctions R H :=
  SetLike.ext fun _ ↦
    mem_conjugationInvariants_iff_conjugationAlgHom.trans mem_classFunctions_iff.symm

end HopfAlgebra

end TauCeti
