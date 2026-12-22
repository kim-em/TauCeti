/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat base change of the homology of a graded matrix complex

Let $`D \in \operatorname{Matrix}(\iota, \iota, R)` be a square matrix over a commutative ring,
raising the degrees $`e : \iota \to A` of the generators by one and squaring to zero, so that it is
the differential of the complex of free modules $`\operatorname{gradedMatrixComplex}(e, D)`. For an
$`R`-algebra $`S`, reading the entries of $`D` in $`S` gives the complex
$`\operatorname{gradedMatrixComplex}(e, D.\operatorname{map}(\operatorname{algebraMap}(R, S)))` of
free $`S`-modules on the same generators. It is the extension of scalars of the complex of $`D`
({forward}`TauCeti.gradedMatrixComplexExtendScalarsIso`): the basis vectors $`1 \otimes i` of
$`S \otimes_{R} R^{e^{-1}(a)}` are matched with the generators $`i`, and the differential of
$`S \otimes_{R} -` sends $`1 \otimes i` to $`\sum_k D(i, k) \cdot (1 \otimes k)`.

Extension of scalars along a flat algebra is exact, so it commutes with homology. Hence when $`S` is
flat over $`R` the homology of the complex of $`D` over $`S` is the extension of scalars of the
homology of the complex of $`D` over $`R` ({forward}`TauCeti.gradedMatrixComplexHomologyTensorIso`,
the flat base change of homology {name}`HomologicalComplex.homologyTensorIso` of an arbitrary
complex followed by {forward}`TauCeti.gradedMatrixComplexExtendScalarsIso`):

$`S \otimes_{R} H^a(\operatorname{gradedMatrixComplex}(e, D)) \cong
H^a(\operatorname{gradedMatrixComplex}(e, D.\operatorname{map}(\operatorname{algebraMap}(R, S))))`.

The identification is natural in the chain maps given by graded matrices
({forward}`TauCeti.gradedMatrixComplexHomologyTensorIso_hom_naturality`): the map induced on
homology by a matrix $`\Phi` read in $`S` is the base change of the map induced by $`\Phi` over
$`R`.

Without flatness this fails: for $`D = (2)` from a generator of degree $`0` to one of degree $`1`
over $`\mathbb{Z}`, the homology is $`\mathbb{Z} / 2` in degree $`1` and zero in degree $`0`, while
over $`S = \mathbb{Z} / 2` the matrix vanishes and both degrees have homology $`\mathbb{Z} / 2`,
although $`\mathbb{Z} / 2 \otimes_{\mathbb{Z}} 0 = 0`.

In Floer theory $`D` is a Morse differential over $`R` and $`S` is a Novikov ring of $`R`, flat over
$`R` when $`R` is coherent, for instance a field or $`\mathbb{Z}`; this identifies the homology of
the Morse complex with Novikov coefficients with the Novikov extension of Morse homology, which is
how the homology of a Floer complex over the Novikov ring is read off from a chain homotopy
equivalence with the Morse complex.

## Main definitions

* {forward}`TauCeti.gradedMatrixComplexExtendScalarsIso`: the extension of scalars of the complex of
  $`D` is the complex of $`D.\operatorname{map}(\operatorname{algebraMap}(R, S))`.
* {forward}`TauCeti.gradedMatrixComplexHomologyTensorIso`: for a flat $`R`-algebra $`S`, the
  homology of the complex of
  $`D.\operatorname{map}(\operatorname{algebraMap}(R, S))` is $`S \otimes_{R}` the homology of the
  complex of $`D`.

## References

* C. A. Weibel, _An introduction to homological algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §3.2 (flat modules and the exactness of
  $`S \otimes_{R} -`).
-/

public section

noncomputable section

open CategoryTheory Module TensorProduct

namespace TauCeti

universe u v

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {A : Type*}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι κ : Type v} [Fintype ι] [Fintype κ]
  {e : ι → A} {D : Matrix ι ι R} {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

variable (S e D hD hDD) in
/-- *The extension of scalars of a graded matrix complex.* Extending the scalars of
{lean}`gradedMatrixComplex e D` along an {lean}`R`-algebra {lean}`S` gives the complex of free
{lean}`S`-modules of the matrix {lean}`D` with its entries read in {lean}`S`. The vector
$`1 \otimes i` goes to the generator $`i`
({forward}`TauCeti.gradedMatrixComplexExtendScalarsIso_hom_f_oneTmul`). -/
def gradedMatrixComplexExtendScalarsIso :
    ((ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).mapHomologicalComplex _).obj
        (gradedMatrixComplex e D hD hDD) ≅
      gradedMatrixComplex e (D.map (algebraMap R S)) (gradedMatrix_degree_map hD (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hDD _) :=
  isoGradedMatrixComplexOfBasis _ _ _ _
    (fun a ↦ ModuleCat.ExtendScalars.basis (algebraMap R S) (gradedMatrixComplexBasis e D hD hDD a))
    fun a a' i ↦ by
      rw [Functor.mapHomologicalComplex_obj_d, ModuleCat.ExtendScalars.map_basis _ _ _ _
        (fun (i : {i // e i = a}) (k : {k // e k = a'}) ↦ D i k)
        (gradedMatrixComplex_d_basis (hD := hD) (hDD := hDD) a a') i]
      simp only [Matrix.map_apply]

/-- The isomorphism {name}`TauCeti.gradedMatrixComplexExtendScalarsIso` sends $`1 \otimes i` to the
generator {lean}`i`. -/
@[simp]
theorem gradedMatrixComplexExtendScalarsIso_hom_f_oneTmul (a : A) (i : {i // e i = a}) :
    -- The source is written as the extension of scalars of the term of degree `a`, the simp
    -- normal form of the term of degree `a` of the extended complex.
    ConcreteCategory.hom (X := (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).obj
        ((gradedMatrixComplex e D hD hDD).X a))
        ((gradedMatrixComplexExtendScalarsIso S e D hD hDD).hom.f a)
        (ModuleCat.ExtendScalars.oneTmul (algebraMap R S) _
          (gradedMatrixComplexBasis e D hD hDD a i)) =
      gradedMatrixComplexBasis e _ (gradedMatrix_degree_map hD (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hDD _) a i := by
  rw [← ModuleCat.ExtendScalars.basis_apply, gradedMatrixComplexExtendScalarsIso,
    isoGradedMatrixComplexOfBasis_hom_f_basis]

/-- The inverse of {name}`TauCeti.gradedMatrixComplexExtendScalarsIso` sends the generator {lean}`i`
to $`1 \otimes i`. -/
@[simp]
theorem gradedMatrixComplexExtendScalarsIso_inv_f_basis (a : A) (i : {i // e i = a}) :
    -- The target is written as the extension of scalars of the term of degree `a`, the simp
    -- normal form of the term of degree `a` of the extended complex.
    ConcreteCategory.hom (Y := (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).obj
        ((gradedMatrixComplex e D hD hDD).X a))
        ((gradedMatrixComplexExtendScalarsIso S e D hD hDD).inv.f a)
        (gradedMatrixComplexBasis e _ (gradedMatrix_degree_map hD (map_zero _))
          (gradedMatrix_map_mul_map_eq_zero hDD _) a i) =
      ModuleCat.ExtendScalars.oneTmul (algebraMap R S) _
        (gradedMatrixComplexBasis e D hD hDD a i) := by
  rw [gradedMatrixComplexExtendScalarsIso, isoGradedMatrixComplexOfBasis_inv_f_basis,
    ModuleCat.ExtendScalars.basis_apply]

variable {e' : κ → A} {D' : Matrix κ κ R} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1}
  {hDD' : D' * D' = 0} {Φ : Matrix ι κ R} {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i}
  {hΦD : D * Φ = Φ * D'}

/-- *Naturality of the extension of scalars of a graded matrix complex.* Under
{name}`TauCeti.gradedMatrixComplexExtendScalarsIso`, the extension of scalars of the chain map of a
matrix {lean}`Φ` is the chain map of {lean}`Φ` with its entries read in {lean}`S`. -/
@[reassoc]
theorem gradedMatrixComplexExtendScalarsIso_hom_naturality :
    ((ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).mapHomologicalComplex _).map
        (gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') Φ hΦ hΦD) ≫
        (gradedMatrixComplexExtendScalarsIso S e' D' hD' hDD').hom =
      (gradedMatrixComplexExtendScalarsIso S e D hD hDD).hom ≫
        gradedMatrixComplexHom (Φ.map (algebraMap R S))
          (gradedMatrix_hom_degree_map hΦ (map_zero _))
          (gradedMatrix_map_mul_map_eq_map_mul_map hΦD _) := by
  refine HomologicalComplex.hom_ext _ _ fun a ↦ ModuleCat.hom_ext <|
    (ModuleCat.ExtendScalars.basis (algebraMap R S) (gradedMatrixComplexBasis e D hD hDD a)).ext
      fun i ↦ ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [ModuleCat.ExtendScalars.map_basis _ _ _ _
    (fun (i : {i // e i = a}) (k : {k // e' k = a}) ↦ Φ i k)
    (gradedMatrixComplexHom_f_basis (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD')
      (hΦ := hΦ) (hΦD := hΦD) a) i]
  simp only [ModuleCat.ExtendScalars.basis_apply, map_sum, map_smul,
    Functor.mapHomologicalComplex_obj_X, gradedMatrixComplexExtendScalarsIso_hom_f_oneTmul,
    gradedMatrixComplexHom_f_basis, Matrix.map_apply]

variable (S e D hD hDD) in
/-- *Flat base change of the homology of a graded matrix complex.* For a flat {lean}`R`-algebra
{lean}`S`, the homology of the complex of the matrix {lean}`D` with its entries read in {lean}`S` is
the extension of scalars of the homology of the complex of {lean}`D`:
$`S \otimes_{R} H^a(\operatorname{gradedMatrixComplex}(e, D)) \cong
H^a(\operatorname{gradedMatrixComplex}(e,
D.\operatorname{map}(\operatorname{algebraMap}(R, S))))`. -/
def gradedMatrixComplexHomologyTensorIso [Module.Flat R S] (a : A) :
    ModuleCat.of S (S ⊗[R] (gradedMatrixComplex e D hD hDD).homology a) ≅
      (gradedMatrixComplex e (D.map (algebraMap R S)) (gradedMatrix_degree_map hD (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hDD _)).homology a :=
  (gradedMatrixComplex e D hD hDD).homologyTensorIso S a ≪≫
    HomologicalComplex.homologyMapIso (gradedMatrixComplexExtendScalarsIso S e D hD hDD) a

/-- The identification {name}`TauCeti.gradedMatrixComplexHomologyTensorIso` is the flat base change
of homology {name}`HomologicalComplex.homologyTensorIso` followed by the map induced on homology by
{name}`TauCeti.gradedMatrixComplexExtendScalarsIso`. -/
theorem gradedMatrixComplexHomologyTensorIso_hom [Module.Flat R S] (a : A) :
    (gradedMatrixComplexHomologyTensorIso S e D hD hDD a).hom =
      ((gradedMatrixComplex e D hD hDD).homologyTensorIso S a).hom ≫
        HomologicalComplex.homologyMap (gradedMatrixComplexExtendScalarsIso S e D hD hDD).hom a :=
  (rfl)

/-- *Naturality of flat base change.* Under {name}`TauCeti.gradedMatrixComplexHomologyTensorIso`,
the map induced on homology by the chain map of a matrix {lean}`Φ` with its entries read in
{lean}`S` is the base change of the map induced by the chain map of {lean}`Φ`. -/
@[reassoc]
theorem gradedMatrixComplexHomologyTensorIso_hom_naturality [Module.Flat R S] (a : A) :
    (gradedMatrixComplexHomologyTensorIso S e D hD hDD a).hom ≫
        HomologicalComplex.homologyMap (gradedMatrixComplexHom (Φ.map (algebraMap R S))
          (gradedMatrix_hom_degree_map hΦ (map_zero _))
          (gradedMatrix_map_mul_map_eq_map_mul_map hΦD _)) a =
      ModuleCat.ofHom ((HomologicalComplex.homologyMap
          (gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') Φ hΦ hΦD) a).hom.baseChange S) ≫
        (gradedMatrixComplexHomologyTensorIso S e' D' hD' hDD' a).hom := by
  rw [gradedMatrixComplexHomologyTensorIso_hom, gradedMatrixComplexHomologyTensorIso_hom,
    Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← gradedMatrixComplexExtendScalarsIso_hom_naturality (hΦ := hΦ) (hΦD := hΦD),
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyTensorIso_hom_naturality_assoc]

end TauCeti
