/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius endomorphism of the additive group

Over a base commutative semiring $`R` of exponential characteristic $`p`, the additive group
$`\mathbb{G}_a = \operatorname{Spec} R[x]` (here $`x = \iota R R 1` in {name}`SymmetricAlgebra` (of
$`R` over $`R`)) carries the *Frobenius endomorphism* $`F : \mathbb{G}_a \to \mathbb{G}_a`, which on
every commutative $`R`-algebra $`A` raises a point to its $`p`-th power, $`a \mapsto a^p`. This is a
homomorphism of additive-monoid-valued functors precisely because of the freshman's dream: raising
to the $`p`-th power is additive in exponential characteristic $`p`. Contravariantly it is induced
by the bialgebra endomorphism of the coordinate bialgebra $`R[x]` sending the primitive generator
$`x` to $`x^p` (again primitive, $`\Delta(x^p) = x^p \otimes 1 + 1 \otimes x^p`).

The exponential-characteristic hypothesis {name}`ExpChar` (for $`R` and $`p`) covers both the
interesting case of prime characteristic $`p` (where $`F` is the genuine Frobenius) and the
degenerate case $`p = 1` (characteristic zero, where $`F` is the identity), so the API applies
verbatim to the Frobenius kernel group scheme $`\alpha_p` of
{module -checked}`TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic`, where $`R` has
prime characteristic $`p`.

## Main declarations

* {forward}`TauCeti.AdditiveGroup.comul_ι_pow`: in exponential characteristic $`p` the Frobenius
  power $`x^p` is primitive, $`\Delta(x^p) = x^p \otimes 1 + 1 \otimes x^p`.
* {forward}`TauCeti.AdditiveGroup.frobeniusBialgHom`: the Frobenius bialgebra endomorphism
  $`x \mapsto x^p` of the coordinate bialgebra $`R[x]` of $`\mathbb{G}_a`.
* {forward}`TauCeti.AdditiveGroup.frobeniusEnd`: the Frobenius endomorphism of $`\mathbb{G}_a` on
  the functor of points, the contravariant image of
  {forward (full := TauCeti.AdditiveGroup.frobeniusBialgHom)}`frobeniusBialgHom`.
* {forward}`TauCeti.AdditiveGroup.toAdd_gaPointsMulEquiv_frobeniusEnd`: the Frobenius endomorphism
  acts as $`a \mapsto a^p` on points.
* {forward}`TauCeti.AdditiveGroup.mapValue_frobeniusEnd`: the Frobenius endomorphism is natural in
  the value algebra.
* {forward}`TauCeti.AdditiveGroup.frobeniusHom`: the relative Frobenius as a group-scheme morphism,
  with its parameter formula on scheme-valued points.

## References

The additive-group points dictionary {name}`TauCeti.AdditiveGroup.gaPointsMulEquiv` and the
coordinate-bialgebra functoriality {name}`BialgHom.mapDomain` are Tau Ceti's. The freshman's
dream {name}`add_pow_expChar`, the symmetric-algebra bialgebra structure, and the bialgebra-hom
constructor {name}`BialgHom.ofAlgHom` are Mathlib's.
-/

public section

open _root_.Coalgebra HopfAlgebra SymmetricAlgebra WithConv
open scoped TensorProduct

namespace TauCeti

namespace AdditiveGroup

universe u v w

variable (R : Type u) [CommSemiring R] (p : ℕ)

/-- The coordinate {lean}`R`-algebra endomorphism of $`R[x]` = {lean}`SymmetricAlgebra R R` sending
the generator $`x = \iota R R 1` to $`x^p`. It underlies the Frobenius endomorphism of the additive
group $`\mathbb{G}_a`. -/
private noncomputable def frobeniusAlgHom :
    SymmetricAlgebra R R →ₐ[R] SymmetricAlgebra R R :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton R (SymmetricAlgebra R R) ((ι R R 1) ^ p))

private theorem frobeniusAlgHom_ι (r : R) :
    frobeniusAlgHom R p (ι R R r) = r • (ι R R 1) ^ p := by
  rw [frobeniusAlgHom, SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply]

private theorem frobeniusAlgHom_ι_one :
    frobeniusAlgHom R p (ι R R 1) = (ι R R 1) ^ p := by
  rw [frobeniusAlgHom_ι, one_smul]

variable [ExpChar R p]

/-- The tensor-square ring of the additive-group bialgebra has the same exponential characteristic
{lean}`p` as {lean}`R`: the structure map $`R \to R[x] \otimes R[x]` is a section of the counit,
hence injective. -/
private theorem expChar_tensorSquare :
    ExpChar (SymmetricAlgebra R R ⊗[R] SymmetricAlgebra R R) p :=
  expChar_of_injective_algebraMap
    (Bialgebra.algebraMap_injective (R := R)
      (SymmetricAlgebra R R ⊗[R] SymmetricAlgebra R R)) p

/-- *The Frobenius power $`x^p` is primitive.* In exponential characteristic {lean}`p` the
comultiplication of $`x^p` is $`x^p \otimes 1 + 1 \otimes x^p`, by the freshman's dream applied to
the primitive generator $`x`. -/
theorem comul_ι_pow :
    Coalgebra.comul (R := R) ((ι R R 1 : SymmetricAlgebra R R) ^ p) =
      ((ι R R 1 : SymmetricAlgebra R R) ^ p) ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ p) := by
  have := expChar_tensorSquare R p
  rw [Bialgebra.comul_pow, comul_ι, add_pow_expChar, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]

/-- *The Frobenius bialgebra endomorphism $`x \mapsto x^p` of the coordinate bialgebra of
$`\mathbb{G}_a`.* In exponential characteristic {lean}`p` the generator $`x` is primitive, hence so
is $`x^p` ($`\Delta(x^p) = x^p \otimes 1 + 1 \otimes x^p` by the freshman's dream), and the counit
still vanishes on $`x^p`, so the algebra endomorphism $`x \mapsto x^p` is a bialgebra endomorphism.
It induces the Frobenius endomorphism of $`\mathbb{G}_a` on the functor of points. -/
noncomputable def frobeniusBialgHom :
    SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  BialgHom.ofAlgHom (frobeniusAlgHom R p)
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext_ring
      simp [frobeniusAlgHom_ι_one, algebraMapInv_ι, zero_pow (expChar_ne_zero R p)])
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext_ring
      simp [frobeniusAlgHom_ι_one, comul_ι_pow R p, comul_ι])

@[simp]
theorem frobeniusBialgHom_ι (r : R) :
    frobeniusBialgHom R p (ι R R r) = r • (ι R R 1) ^ p :=
  frobeniusAlgHom_ι R p r

theorem frobeniusBialgHom_ι_one :
    frobeniusBialgHom R p (ι R R 1) = (ι R R 1) ^ p :=
  frobeniusAlgHom_ι_one R p

variable {A : Type v} [CommSemiring A] [Algebra R A]

/-- *The Frobenius endomorphism of $`\mathbb{G}_a`, on the functor of points.* For every commutative
{lean}`R`-algebra {lean}`A` it is the homomorphism of the convolution monoid of points induced
(contravariantly) by the Frobenius bialgebra endomorphism $`x \mapsto x^p`; on points it raises a
point to its {lean}`p`-th power, $`a \mapsto a^p`. -/
noncomputable def frobeniusEnd :
    WithConv (SymmetricAlgebra R R →ₐ[R] A) →* WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
  BialgHom.mapDomain (frobeniusBialgHom R p)

/-- *The Frobenius endomorphism acts as $`a \mapsto a^p` on points.* Reading a $`\mathbb{G}_a`-point
off on the generator $`x = \iota 1`, the Frobenius endomorphism raises the resulting element of
{lean}`A` to its {lean}`p`-th power.

This is not a {tactic}`simp` lemma: the {attr}`@[simp]` lemma {name}`toAdd_gaPointsMulEquiv` already
rewrites the left-hand side {lean}`Multiplicative.toAdd (gaPointsMulEquiv F)`, so the statement is
not in simp-normal form. -/
theorem toAdd_gaPointsMulEquiv_frobeniusEnd (F : WithConv (SymmetricAlgebra R R →ₐ[R] A)) :
    Multiplicative.toAdd (gaPointsMulEquiv (frobeniusEnd R p F)) =
      Multiplicative.toAdd (gaPointsMulEquiv F) ^ p := by
  simp only [toAdd_gaPointsMulEquiv, frobeniusEnd, BialgHom.mapDomain_apply_apply,
    frobeniusBialgHom_ι_one, map_pow]

variable {B : Type w} [CommSemiring B] [Algebra R B]

/-- *Naturality in the value algebra.* The Frobenius endomorphism of $`\mathbb{G}_a` commutes with
the value-algebra functoriality {name}`AlgHom.mapValue`. -/
theorem mapValue_frobeniusEnd (χ : A →ₐ[R] B) :
    (frobeniusEnd R p (A := B)).comp (AlgHom.mapValue (H := SymmetricAlgebra R R) χ) =
      (AlgHom.mapValue (H := SymmetricAlgebra R R) χ).comp (frobeniusEnd R p (A := A)) :=
  BialgHom.mapValue_mapDomain (frobeniusBialgHom R p) χ

end AdditiveGroup

namespace AdditiveGroup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p]

/-- The relative Frobenius of the additive group scheme, induced by the coordinate map
$`x \mapsto x^p`. The coefficients in the base ring are fixed. -/
noncomputable def frobeniusHom : groupScheme R ⟶ groupScheme R :=
  eqToHom (groupScheme_def R) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
      (CommHopfAlgCat.ofHom (frobeniusBialgHom R p)).op ≫
    eqToHom (groupScheme_def R).symm

/-- The additive relative Frobenius is relative spectrum of the coordinate map $`x \mapsto x^p`. -/
theorem frobeniusHom_def :
    frobeniusHom R p =
      eqToHom (groupScheme_def R) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (CommHopfAlgCat.ofHom (frobeniusBialgHom R p)).op ≫
        eqToHom (groupScheme_def R).symm :=
  (rfl)

/-- On scheme-valued points, relative Frobenius raises the additive parameter to its
{lean}`p`th power, including over nonreduced value rings. -/
@[simp]
theorem toAdd_schemePointsMulEquiv_comp_frobeniusHom
    (A : Type u) [CommRing A] [Algebra R A]
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (groupScheme R).X) :
    Multiplicative.toAdd (schemePointsMulEquiv A (q ≫ (frobeniusHom R p).hom.hom)) =
      Multiplicative.toAdd (schemePointsMulEquiv A q) ^ p := by
  obtain ⟨f, rfl⟩ := (groupSchemePointMulEquiv A).surjective q
  have hf := CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain (R := R) A
    (groupScheme_def R) (groupScheme_def R)
    (groupSchemePointMulEquiv A) (groupSchemePointMulEquiv A)
    (groupSchemePointMulEquiv_apply_left A) (groupSchemePointMulEquiv_apply_left A)
    (CommHopfAlgCat.ofHom (frobeniusBialgHom R p)) f
  rw [← frobeniusHom_def, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hf
  rw [hf, schemePointsMulEquiv_groupSchemePointMulEquiv,
    schemePointsMulEquiv_groupSchemePointMulEquiv]
  simpa only [frobeniusEnd, BialgHom.mapDomain_apply, CommHopfAlgCat.hom_ofHom] using
    toAdd_gaPointsMulEquiv_frobeniusEnd R p f

end AdditiveGroup

end TauCeti
