/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Edge
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Kunneth.SpectralSequence
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import scripts.DocRoles

set_option doc.verso true

/-!
# The edge map of the singular Künneth spectral sequence

Let $`X` and $`Y` be topological spaces and $`R` a commutative ring. The *edge map*
{forward}`TopCat.singularKunnethEdge` applied to $`X`, $`Y`, $`R`, $`r`, hr and $`q` of the singular
Künneth spectral sequence {name}`TopCat.singularKunnethSpectralSequence` of $`X`, $`Y` and $`R` goes
from the column $`0` of the page $`r \ge 2`, in degree $`q`, to $`H_q(X \times Y; R)`: it is the
edge map {name}`HomologicalComplex₂.columnFiltrationEdge` of the column filtration of the singular
Künneth bicomplex onto the homology of its total complex, followed by the identification
{name}`TopCat.singularKunnethTotalHomologyIso` of the latter with $`H_q(X \times Y; R)`.
Equivalently, it is the edge map {name}`HomologicalComplex.kunnethEdge` of the algebraic Künneth
spectral sequence of the singular chain complexes onto $`H_q(C(X; R) \otimes C(Y; R))`, followed by
the map induced by the simplicial cross product ({forward}`TopCat.singularKunnethEdge_eq`).

On the second page, whose column $`0` in degree $`q` is
$`\bigoplus_{i + j = q} \operatorname{Tor}_0(H_i(X; R), H_j(Y; R)) \cong \bigoplus_{i + j = q} H_i(X; R) \otimes H_j(Y; R)`,
the edge map is the Künneth map {name}`TopCat.singularHomologyKunneth` of $`X` and $`Y` with
coefficients $`R` and $`R`, in degree $`q`, followed by the coefficient change along the unitor
$`R \otimes R \cong R`
({forward}`TopCat.singularKunnethSpectralSequenceSecondPageXIso_inv_singularKunnethEdge`).

*Collapse.*

* If $`\operatorname{Tor}_p(H_i(X; R), H_j(Y; R))` vanishes for all $`p \ge 1`, the edge map from
  every page $`r \ge 3` is an isomorphism
  ({forward}`TopCat.isIso_singularKunnethEdge_of_isZero_Tor`). This is the case over a commutative
  semisimple ring, for instance a field ({forward}`TopCat.isIso_singularKunnethEdge`).
* If $`\operatorname{Tor}_p(H_i(X; R), H_j(Y; R))` vanishes for all $`p \ge 2`, the sequence
  $`0 \to \bigoplus_{i + j = n + 1} H_i(X; R) \otimes H_j(Y; R) \to H_{n+1}(X \times Y; R)`
  $`\to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(X; R), H_j(Y; R)) \to 0` of the Künneth map
  and of the projection {forward}`TopCat.singularKunnethToTorOne` onto the column $`1` of the second
  page is short exact
  ({forward}`TopCat.singularHomologyKunneth_singularKunnethToTorOne_shortExact`). This is the case
  over a hereditary ring, every module of which has projective dimension at most one
  ({forward}`TopCat.singularHomologyKunneth_singularKunnethToTorOne_shortExact_of_hereditary`). The
  comparison of {forward}`TopCat.singularKunnethToTorOne` with the map
  {name (scope := "TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence")}`TopCat.singularHomologyToTor`
  of {module -checked}`TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence` is not treated here.

## Main definitions and results

* {forward}`TopCat.singularKunnethEdge`: the edge map of the singular Künneth spectral sequence.
* {forward}`TopCat.singularKunnethSpectralSequenceSecondPageXIso_inv_singularKunnethEdge`: on the
  second page, the edge map is the Künneth map.
* {forward}`TopCat.isIso_singularKunnethEdge_of_isZero_Tor`,
  {forward}`TopCat.isIso_singularKunnethEdge`: collapse when the higher $`\operatorname{Tor}`
  vanish, for instance over a field.
* {forward}`TopCat.singularKunnethToTorOne`,
  {forward}`TopCat.singularHomologyKunneth_singularKunnethToTorOne_shortExact`,
  {forward}`TopCat.singularHomologyKunneth_singularKunnethToTorOne_shortExact_of_hereditary`: the
  Künneth short exact sequence when the $`\operatorname{Tor}_p`, $`p \ge 2`, vanish, for instance
  over a hereditary ring.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Theorem 5.6.4 (the Künneth spectral sequence) and Application 5.6.5.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3B.6 (the algebraic Künneth formula) and Section 3.B.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe u

namespace TopCat

variable (X Y : TopCat.{u}) (R : Type u) [CommRing R]

/-- *The edge map of the singular Künneth spectral sequence.* From the column $`0` of the page
$`r \ge 2`, in degree {lean}`q`, it is the edge map of the column filtration of the singular Künneth
bicomplex onto the homology of its total complex, followed by the identification
{name}`TopCat.singularKunnethTotalHomologyIso` of the latter with $`H_q(X \times Y; R)`. -/
def singularKunnethEdge (r : ℤ) (hr : 2 ≤ r) (q : ℕ) :
    ((singularKunnethSpectralSequence X Y R).page r).X
        (-(q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ⟶
      ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{u} R))).obj (X ⊗ Y) :=
  (singularKunnethBicomplex X Y R).columnFiltrationEdge r hr _ q (Prod.ext (by simp) (by simp)) ≫
    (singularKunnethTotalHomologyIso X Y R q).hom

/-- The edge map {name}`TopCat.singularKunnethEdge` is the edge map of the column filtration
followed by {name}`TopCat.singularKunnethTotalHomologyIso`. -/
lemma singularKunnethEdge_def (r : ℤ) (hr : 2 ≤ r) (q : ℕ) :
    singularKunnethEdge X Y R r hr q =
      (singularKunnethBicomplex X Y R).columnFiltrationEdge r hr _ q
          (Prod.ext (by simp) (by simp)) ≫
        (singularKunnethTotalHomologyIso X Y R q).hom :=
  (rfl)

/-- The edge map of the singular Künneth spectral sequence is the edge map
{name}`HomologicalComplex.kunnethEdge` of the algebraic Künneth spectral sequence of the singular
chain complexes onto $`H_q(C(X; R) \otimes C(Y; R))`, followed by the map induced by the simplicial
cross product {name}`TauCeti.singularCrossProduct`. -/
lemma singularKunnethEdge_eq (r : ℤ) (hr : 2 ≤ r) (q : ℕ) :
    singularKunnethEdge X Y R r hr q =
      kunnethEdge ((TauCeti.singularChains R).obj X) ((TauCeti.singularChains R).obj Y) r hr q ≫
        homologyMap (TauCeti.singularCrossProduct R X Y) q := by
  rw [singularKunnethEdge_def, singularKunnethTotalHomologyIso_hom, kunnethEdge_def,
    Category.assoc]
  -- `TopCat.singularKunnethBicomplex X Y R` is the Künneth bicomplex of the singular chain
  -- complexes by definition
  rfl

/-- The Künneth map of singular homology with coefficients {lean}`R` in both factors, followed by
the coefficient change along the unitor $`R \otimes R \cong R`, is the Künneth map of the singular
chain complexes followed by the map induced by the simplicial cross product. -/
private lemma singularHomologyKunneth_comp_leftUnitor (q : ℕ) :
    singularHomologyKunneth X Y (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) q ≫
        ((singularHomologyFunctor _ q).map (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app (X ⊗ Y) =
      homologyKunneth ((TauCeti.singularChains R).obj X) ((TauCeti.singularChains R).obj Y) q ≫
        homologyMap (TauCeti.singularCrossProduct R X Y) q := by
  rw [singularHomologyKunneth_def, TauCeti.singularCrossProduct_def]
  -- the singular chain complex with coefficients in `R` is `TauCeti.singularChains R`, and the map
  -- induced on singular homology by a map of coefficients is that induced on the singular chains,
  -- by definition
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homologyMap_comp _ _ q).symm)

/-- *The edge map of the singular Künneth spectral sequence is the Künneth map.* Under the
identification of the column $`0` of the second page in degree {lean}`q` with
$`\bigoplus_{i + j = q} \operatorname{Tor}_0(H_i(X; R), H_j(Y; R)) \cong \bigoplus_{i + j = q} H_i(X; R) \otimes H_j(Y; R)`,
the edge map onto $`H_q(X \times Y; R)` is the Künneth map {name}`TopCat.singularHomologyKunneth`,
with coefficients {lean}`R` in both factors, followed by the map induced by the unitor
$`R \otimes R \cong R`. -/
theorem singularKunnethSpectralSequenceSecondPageXIso_inv_singularKunnethEdge (q : ℕ) :
    (singularKunnethSpectralSequenceSecondPageXIso X Y R 0 q).inv ≫
        singularKunnethEdge X Y R 3 (by norm_num) q =
      (GradedObject.mapBifunctorMapObjTorZeroIso
          (fun i ↦ ((singularHomologyFunctor _ i).obj (𝟙_ (ModuleCat.{u} R))).obj X)
          (fun j ↦ ((singularHomologyFunctor _ j).obj (𝟙_ (ModuleCat.{u} R))).obj Y) q).hom ≫
        singularHomologyKunneth X Y (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) q ≫
        ((singularHomologyFunctor _ q).map (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app (X ⊗ Y) := by
  rw [singularKunnethEdge_eq, singularHomologyKunneth_comp_leftUnitor]
  -- the homology of the singular chain complexes is singular homology by definition, so the second
  -- page isomorphisms agree
  exact kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge_assoc _ _ q _

/-- *Collapse of the singular Künneth spectral sequence.* If
$`\operatorname{Tor}_p(H_i(X; R), H_j(Y; R))` vanishes for all $`p \ge 1`, the edge map from the
page $`r \ge 3` onto $`H_q(X \times Y; R)` is an isomorphism. -/
theorem isIso_singularKunnethEdge_of_isZero_Tor (r : ℤ) (hr : 3 ≤ r) (q : ℕ)
    (h : ∀ p i j : ℕ, 1 ≤ p → IsZero (((Tor (ModuleCat.{u} R) p).obj
      (((singularHomologyFunctor _ i).obj (𝟙_ (ModuleCat.{u} R))).obj X)).obj
        (((singularHomologyFunctor _ j).obj (𝟙_ (ModuleCat.{u} R))).obj Y))) :
    IsIso (singularKunnethEdge X Y R r (by omega) q) := by
  -- singular homology is by definition the homology of the singular chain complex
  have := isIso_kunnethEdge_of_isZero_Tor ((TauCeti.singularChains R).obj X)
    ((TauCeti.singularChains R).obj Y) r hr q h
  rw [singularKunnethEdge_eq, ← isoOfQuasiIsoAt_hom]
  exact IsIso.comp_isIso' this (Iso.isIso_hom _)

/-- *The Künneth theorem from the singular Künneth spectral sequence.* Over a commutative semisimple
ring {lean}`R`, for instance a field, every module is projective, so the higher {name}`Tor` of the
homology vanish and the edge map from the second page onto $`H_q(X \times Y; R)` is an isomorphism.
-/
instance isIso_singularKunnethEdge [IsSemisimpleRing R] (q : ℕ) :
    IsIso (singularKunnethEdge X Y R 3 (by norm_num) q) :=
  isIso_singularKunnethEdge_of_isZero_Tor X Y R 3 le_rfl q fun p i j hp ↦ by
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have := Module.projective_of_isSemisimpleRing R
      (((singularHomologyFunctor _ j).obj (𝟙_ (ModuleCat.{u} R))).obj Y)
    exact isZero_Tor_succ_of_projective _ _ _ p

/-! ### The two-column case -/

section ShortExact

variable (h : ∀ p i j : ℕ, 2 ≤ p → IsZero (((Tor (ModuleCat.{u} R) p).obj
  (((singularHomologyFunctor _ i).obj (𝟙_ (ModuleCat.{u} R))).obj X)).obj
    (((singularHomologyFunctor _ j).obj (𝟙_ (ModuleCat.{u} R))).obj Y)))

/-- *The map onto $`\operatorname{Tor}_1` from the singular Künneth spectral sequence.* If
$`\operatorname{Tor}_p(H_i(X; R), H_j(Y; R))` vanishes for all $`p \ge 2`, for instance over a
hereditary ring, the map
$`H_{n+1}(X \times Y; R) \to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(X; R), H_j(Y; R))`: the
inverse of the isomorphism induced on homology by the simplicial cross product, followed by the map
{name}`HomologicalComplex.kunnethToTorOne` of the singular chain complexes, which projects onto the
column $`1` of the second page of the Künneth spectral sequence. -/
def singularKunnethToTorOne (n : ℕ) :
    ((singularHomologyFunctor _ (n + 1)).obj (𝟙_ (ModuleCat.{u} R))).obj (X ⊗ Y) ⟶
      GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
        (fun i ↦ ((singularHomologyFunctor _ i).obj (𝟙_ (ModuleCat.{u} R))).obj X)
        (fun j ↦ ((singularHomologyFunctor _ j).obj (𝟙_ (ModuleCat.{u} R))).obj Y) n :=
  (isoOfQuasiIsoAt (TauCeti.singularCrossProduct R X Y) (n + 1)).inv ≫
    -- singular homology is by definition the homology of the singular chain complex
    kunnethToTorOne ((TauCeti.singularChains R).obj X) ((TauCeti.singularChains R).obj Y) n h

/-- The map {name}`TopCat.singularKunnethToTorOne` is the inverse of the map induced on homology by
the simplicial cross product, followed by the map {name}`HomologicalComplex.kunnethToTorOne` of the
singular chain complexes. -/
lemma singularKunnethToTorOne_def (n : ℕ) :
    singularKunnethToTorOne X Y R h n =
      (isoOfQuasiIsoAt (TauCeti.singularCrossProduct R X Y) (n + 1)).inv ≫
        kunnethToTorOne ((TauCeti.singularChains R).obj X) ((TauCeti.singularChains R).obj Y) n h :=
  (rfl)

/-- The Künneth map, followed by the coefficient change along the unitor $`R \otimes R \cong R` and
by {name}`TopCat.singularKunnethToTorOne`, vanishes. -/
@[reassoc (attr := simp)]
lemma singularHomologyKunneth_singularKunnethToTorOne (n : ℕ) :
    singularHomologyKunneth X Y (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) (n + 1) ≫
      ((singularHomologyFunctor _ (n + 1)).map (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app (X ⊗ Y) ≫
      singularKunnethToTorOne X Y R h n = 0 := by
  rw [← Category.assoc, singularHomologyKunneth_comp_leftUnitor]
  -- singular homology is by definition the homology of the singular chain complex
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (isoOfQuasiIsoAt_hom_inv_id_assoc _ _ _)).trans (homologyKunneth_kunnethToTorOne
      ((TauCeti.singularChains R).obj X) ((TauCeti.singularChains R).obj Y) n h))

/-- *The Künneth short exact sequence from the singular Künneth spectral sequence.* If
$`\operatorname{Tor}_p(H_i(X; R), H_j(Y; R))` vanishes for all $`p \ge 2`, for instance over a
hereditary ring, the sequence

$`0 \to \bigoplus_{i + j = n + 1} H_i(X; R) \otimes H_j(Y; R) \to H_{n+1}(X \times Y; R)`
$`\to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(X; R), H_j(Y; R)) \to 0`

of the Künneth map (followed by the unitor $`R \otimes R \cong R`) and of
{name}`TopCat.singularKunnethToTorOne` is short exact. -/
theorem singularHomologyKunneth_singularKunnethToTorOne_shortExact (n : ℕ) :
    (ShortComplex.mk _ _ ((Category.assoc _ _ _).trans
      (singularHomologyKunneth_singularKunnethToTorOne X Y R h n))).ShortExact := by
  -- the algebraic Künneth short exact sequence of the singular chain complexes, transported along
  -- the simplicial cross product
  have e : ShortComplex.mk _ _ (homologyKunneth_kunnethToTorOne ((TauCeti.singularChains R).obj X)
      ((TauCeti.singularChains R).obj Y) n h) ≅
      ShortComplex.mk _ _ ((Category.assoc _ _ _).trans
        (singularHomologyKunneth_singularKunnethToTorOne X Y R h n)) :=
    ShortComplex.isoMk (Iso.refl _)
      (isoOfQuasiIsoAt (TauCeti.singularCrossProduct R X Y) (n + 1)) (Iso.refl _)
      (by
        rw [isoOfQuasiIsoAt_hom]
        exact (Category.id_comp _).trans (singularHomologyKunneth_comp_leftUnitor X Y R (n + 1)))
      ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
  exact ShortComplex.shortExact_of_iso e (homologyKunneth_kunnethToTorOne_shortExact
    ((TauCeti.singularChains R).obj X) ((TauCeti.singularChains R).obj Y) n h)

end ShortExact

/-- *The Künneth short exact sequence over a hereditary ring*, from the singular Künneth spectral
sequence: when every {lean}`R`-module has projective dimension at most one, the higher
$`\operatorname{Tor}_p`, $`p \ge 2`, vanish, and the sequence
$`0 \to \bigoplus_{i + j = n + 1} H_i(X; R) \otimes H_j(Y; R) \to H_{n+1}(X \times Y; R)`
$`\to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(X; R), H_j(Y; R)) \to 0` of
{name}`TopCat.singularHomologyKunneth_singularKunnethToTorOne_shortExact` is short exact. -/
theorem singularHomologyKunneth_singularKunnethToTorOne_shortExact_of_hereditary
    [∀ V : ModuleCat.{u} R, HasProjectiveDimensionLE V 1] (n : ℕ) :
    (ShortComplex.mk _ _ ((Category.assoc _ _ _).trans
      (singularHomologyKunneth_singularKunnethToTorOne X Y R (fun p _ _ hp ↦ by
        obtain ⟨p, rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
        exact isZero_Tor_add_two_of_hasProjectiveDimensionLE_one _ _ p) n))).ShortExact :=
  singularHomologyKunneth_singularKunnethToTorOne_shortExact X Y R _ n

end TopCat
