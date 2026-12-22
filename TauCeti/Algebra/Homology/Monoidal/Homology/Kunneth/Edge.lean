/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.SpectralSequence
public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Edge
public import TauCeti.CategoryTheory.Monoidal.Tor.LowDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The edge map of the Künneth spectral sequence

Let $`K` and $`L` be chain complexes of modules over a commutative ring $`R`, indexed by
$`\mathbb{N}`. The Künneth spectral sequence {name}`HomologicalComplex.kunnethSpectralSequence` of
$`K` and $`L` is the spectral sequence of the column filtration of the Künneth bicomplex, whose
total complex maps to $`K \otimes L` by the augmentation
{name}`HomologicalComplex.kunnethBicomplexAugmentation`, a quasi-isomorphism when the terms of $`K`
are flat. Its *edge map* {forward}`HomologicalComplex.kunnethEdge` of $`K`, $`L`, $`r`, $`q` (with
hr a proof of $`r \ge 2`) goes from the column $`0` of the page $`r \ge 2`, in degree $`q`, to
$`H_q(K \otimes L)`: it is the edge map {name}`HomologicalComplex₂.columnFiltrationEdge` of the
column filtration, followed by the augmentation.

On the second page (numbered $`3`), whose column $`0` in degree $`q` is
$`\bigoplus_{i + j = q} \operatorname{Tor}_0(H_i(K), H_j(L)) \cong \bigoplus_{i + j = q} H_i(K) \otimes H_j(L)`
({name}`HomologicalComplex.kunnethSpectralSequenceSecondPageXIso`,
{name}`CategoryTheory.GradedObject.mapBifunctorMapObjTorZeroIso`), the edge map is the Künneth map
{name}`HomologicalComplex.homologyKunneth` of $`K`, $`L` and $`q`
({forward}`HomologicalComplex.kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge`). No flatness
assumption is needed for this identification.

The proof computes both sides on the classes of the cycles of the first page. On the first page, the
edge map is the map induced by the augmentation $`K \otimes Q_0 \to K \otimes L` of the column $`0`,
which by naturality of the Künneth map is the Künneth map of $`K` and $`L` after the maps
$`H_j(Q_0) \to H_j(L)`
({forward}`HomologicalComplex.kunnethSpectralSequenceFirstPageXIso_inv_kunnethEdge`). On the other
side, the identification of the second page with $`\operatorname{Tor}_0` is, in degree $`0` of the
complexes {name}`HomologicalComplex.kunnethTorSumComplex` of $`K`, $`L` and $`q`, induced by these
same maps ({forward}`HomologicalComplex.homologyπ_kunnethTorSumComplexHomologyIso_hom_torZero`).

*Collapse.* Suppose that the terms of $`K` are flat, so that the augmentation is a
quasi-isomorphism.

* If $`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge 1`, for instance over a field,
  the second page vanishes in the columns $`\ge 1`
  ({forward}`HomologicalComplex.isZero_kunnethSpectralSequence_page_X`), the edge map is an
  isomorphism ({forward}`HomologicalComplex.isIso_kunnethEdge_of_isZero_Tor`), and so is the Künneth
  map ({forward}`HomologicalComplex.isIso_homologyKunneth_of_isZero_Tor`).
* If $`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge 2`, for instance over a
  hereditary ring, the spectral sequence lives in the columns $`0` and $`1` from the second page on,
  and gives the short exact sequence
  $`0 \to \bigoplus_{i + j = n + 1} H_i(K) \otimes H_j(L) \to H_{n+1}(K \otimes L)`
  $`\to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(K), H_j(L)) \to 0` whose first map is the
  Künneth map and whose second map {forward}`HomologicalComplex.kunnethToTorOne` is the projection
  onto the column $`1` ({forward}`HomologicalComplex.homologyKunneth_kunnethToTorOne_shortExact`).
  This is the case when the homology of $`L` has projective dimension at most one, for instance over
  a hereditary ring
  ({forward}`HomologicalComplex.homologyKunneth_kunnethToTorOne_shortExact_of_hasProjectiveDimensionLE_one`).

## Main definitions and results

* {forward}`HomologicalComplex.kunnethEdge`: the edge map of the Künneth spectral sequence.
* {forward}`HomologicalComplex.kunnethSpectralSequenceFirstPageXIso_inv_kunnethEdge`: on the first
  page, the edge map is the Künneth map after the augmentation of the Cartan–Eilenberg resolution.
* {forward}`HomologicalComplex.kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge`: on the second
  page, the edge map is the Künneth map.
* {forward}`HomologicalComplex.homologyπ_kunnethTorSumComplexHomologyIso_hom_torZero`: the
  identification of $`H_0` of {name}`HomologicalComplex.kunnethTorSumComplex` for $`K`, $`L` in
  degree $`q` with $`\bigoplus_{i + j = q} H_i(K) \otimes H_j(L)`.
* {forward}`HomologicalComplex.isZero_kunnethSpectralSequence_page_X`: the pages $`r \ge 3` vanish
  in the columns $`\ge s` when the $`\operatorname{Tor}_p`, $`p \ge s`, of the homology vanish.
* {forward}`HomologicalComplex.isIso_kunnethEdge_of_isZero_Tor`,
  {forward}`HomologicalComplex.isIso_homologyKunneth_of_isZero_Tor`: collapse when the higher
  $`\operatorname{Tor}` vanish.
* {forward}`HomologicalComplex.kunnethToTorOne`,
  {forward}`HomologicalComplex.homologyKunneth_kunnethToTorOne_shortExact`,
  {forward}`HomologicalComplex.homologyKunneth_kunnethToTorOne_shortExact_of_hasProjectiveDimensionLE_one`:
  the Künneth short exact sequence when $`\operatorname{Tor}_p` vanishes for $`p \ge 2`, for
  instance over a hereditary ring.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Theorem 5.6.4 (the Künneth spectral sequence), Section 5.2 (edge maps and collapse) and
  Theorem 3.6.3 (the Künneth formula).
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Theorem 2.20 (the algebraic Künneth spectral sequence).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChainComplex cartanEilenbergResolution

universe u

namespace HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

/-- *$`H_0` of the complexes computing {name}`Tor`.* In degree $`0`, every element of
{lean}`HomologicalComplex.kunnethTorSumComplex K L q` is a cycle, and its class, identified with an
element of
$`\bigoplus_{i + j = q} \operatorname{Tor}_0(H_i(K), H_j(L)) \cong \bigoplus_{i + j = q} H_i(K) \otimes H_j(L)`,
is its image in $`\bigoplus_{i + j = q} H_i(K) \otimes H_j(Q_0)` followed by the maps
$`H_i(K) \otimes H_j(Q_0) \to H_i(K) \otimes H_j(L)` induced by the augmentation of the
Cartan–Eilenberg resolution $`Q` of {lean}`L`. -/
@[reassoc]
lemma homologyπ_kunnethTorSumComplexHomologyIso_hom_torZero (q : ℕ) :
    (kunnethTorSumComplex K L q).homologyπ 0 ≫ (kunnethTorSumComplexHomologyIso K L q 0).hom ≫
        (GradedObject.mapBifunctorMapObjTorZeroIso (fun i ↦ K.homology i)
          (fun j ↦ L.homology j) q).hom =
      (kunnethTorSumComplex K L q).iCycles 0 ≫ (tensorObjIsoKunnethTorSumComplexX K L q 0).inv ≫
        GradedObject.Monoidal.whiskerLeft (fun i ↦ K.homology i)
          (fun j ↦ homologyMap (cartanEilenbergResolutionπ L) j) q := by
  -- in degree `0` every element is a cycle
  rw [← cancel_epi ((kunnethTorSumComplex K L q).iCyclesIso 0 0 (by simp) (by simp)).inv,
    iCyclesIso_inv_hom_id_assoc, ← cancel_epi (tensorObjIsoKunnethTorSumComplexX K L q 0).hom,
    Iso.hom_inv_id_assoc]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h ↦ ?_
  -- the inclusion of a summand commutes with the identifications of the cycles in degree `0`
  have hι : (biproduct.ι (fun x : Finset.antidiagonal q ↦ kunnethTorComplex K L x.val.1 x.val.2)
        ⟨(i, j), Finset.mem_antidiagonal.2 h⟩).f 0 ≫
        ((kunnethTorSumComplex K L q).iCyclesIso 0 0 (by simp) (by simp)).inv =
      ((kunnethTorComplex K L i j).iCyclesIso 0 0 (by simp) (by simp)).inv ≫
        cyclesMap (biproduct.ι (fun x : Finset.antidiagonal q ↦
          kunnethTorComplex K L x.val.1 x.val.2) ⟨(i, j), Finset.mem_antidiagonal.2 h⟩) 0 := by
    rw [← cancel_mono ((kunnethTorSumComplex K L q).iCycles 0)]
    simp
  simp only [ιTensorObj_tensorObjIsoKunnethTorSumComplexX_hom_assoc, reassoc_of% hι,
    GradedObject.Monoidal.ι_tensorHom]
  -- `Tor₀` computed on the projective resolution `homologyResolution L j` of `Hⱼ(L)`, whose
  -- augmentation is the map induced on `Hⱼ` by that of the Cartan–Eilenberg resolution
  have hT : (kunnethTorComplex K L i j).homologyπ 0 ≫
        (kunnethTorComplexHomologyIso K L i j 0).hom ≫
        (torZeroIso (K.homology i) (L.homology j)).hom =
      (kunnethTorComplex K L i j).iCycles 0 ≫
        K.homology i ◁ homologyMap (cartanEilenbergResolutionπ L) j := by
    rw [kunnethTorComplexHomologyIso_hom, ← homologyResolution_π_f_zero]
    -- `kunnethTorComplex K L i j` is `Hᵢ(K) ⊗ homologyResolution L j` and `Tor` is the left
    -- derived functor of the tensor product, by definition
    exact homologyπ_isoLeftDerivedObj_inv_torZeroIso_hom _ _
  -- the comparison: the summand `(i, j)` of the homology of the sum is the homology of the summand,
  -- and its `Tor₀` is computed by `hT`
  rw [← homologyπ_naturality_assoc,
    homologyMap_ι_kunnethTorSumComplexHomologyIso_hom_assoc K L q 0 i j h,
    GradedObject.ι_mapBifunctorMapObjTorZeroIso_hom _ _ _ i j h, reassoc_of% hT]
  simp only [iCyclesIso_inv_hom_id_assoc, kunnethTorComplexXIso_def, Iso.refl_inv]
  -- the identity of the graded object `i ↦ Hᵢ(K)` is the identity of `Hᵢ(K)` in degree `i`, and the
  -- identity of `(kunnethTorComplex K L i j).X 0` is that of `Hᵢ(K) ⊗ Hⱼ(Q.X 0)`, by definition
  exact (Category.id_comp _).trans (congrArg (· ≫ _) (id_tensorHom _ _).symm)

/-- *The edge map of the Künneth spectral sequence.* From the column $`0` of the page $`r \ge 2`, in
degree {lean}`q`, it is the edge map {name}`HomologicalComplex₂.columnFiltrationEdge` of the column
filtration of the Künneth bicomplex onto the homology of its total complex, followed by the map
induced by the augmentation {name}`HomologicalComplex.kunnethBicomplexAugmentation` to
$`K \otimes L`. -/
def kunnethEdge (r : ℤ) (hr : 2 ≤ r) (q : ℕ) :
    ((kunnethSpectralSequence K L).page r).X (-(q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ⟶
      (K ⊗ L).homology q :=
  (kunnethBicomplex K L).columnFiltrationEdge r hr _ q (Prod.ext (by simp) (by simp)) ≫
    homologyMap (kunnethBicomplexAugmentation K L) q

/-- The edge map {name}`HomologicalComplex.kunnethEdge` is the edge map of the column filtration of
the Künneth bicomplex, followed by the map induced by the augmentation. -/
lemma kunnethEdge_def (r : ℤ) (hr : 2 ≤ r) (q : ℕ) :
    kunnethEdge K L r hr q =
      (kunnethBicomplex K L).columnFiltrationEdge r hr _ q (Prod.ext (by simp) (by simp)) ≫
        homologyMap (kunnethBicomplexAugmentation K L) q :=
  (rfl)

/-- The Künneth map of {lean}`K` and the row $`0` of the Cartan–Eilenberg resolution $`Q` of
{lean}`L`, followed by the map induced by the augmentation $`K \otimes Q_0 \to K \otimes L`, is the
Künneth map of {lean}`K` and {lean}`L` after the maps $`H_j(Q_0) \to H_j(L)`. -/
private lemma kunnethColumnHomologyKunneth_zero_homologyMap_kunnethBicomplexε (q : ℕ) :
    kunnethColumnHomologyKunneth K L 0 q ≫ homologyMap (kunnethBicomplexε K L) q =
      GradedObject.Monoidal.whiskerLeft (fun i ↦ K.homology i)
        (fun j ↦ homologyMap (cartanEilenbergResolutionπ L) j) q ≫ homologyKunneth K L q := by
  have h := homologyKunneth_naturality (𝟙 K) (cartanEilenbergResolutionπ L) q
  -- `tensorHom` is the tensor product of morphisms of the monoidal structure on complexes by
  -- definition
  have e : tensorHom (𝟙 K) (cartanEilenbergResolutionπ L) = K ◁ cartanEilenbergResolutionπ L :=
    MonoidalCategory.id_tensorHom K (cartanEilenbergResolutionπ L)
  simp only [homologyMap_id, e] at h
  rw [kunnethColumnHomologyKunneth_eq, kunnethBicomplexε_def]
  -- `𝟙` of a graded object is the family of identities and the column `0` of the Künneth
  -- bicomplex is `K ⊗ Q.X 0`, by definition
  exact h.symm

open HomologicalComplex₂ in
/-- *The edge map of the Künneth spectral sequence on the first page.* Under the identification of
the column $`0` of the first page in degree {lean}`q` with
$`\bigoplus_{i + j = q} H_i(K) \otimes H_j(Q_0)`, for the Cartan–Eilenberg resolution $`Q` of
{lean}`L`, the edge map onto $`H_q(K \otimes L)` is the Künneth map of {lean}`K` and {lean}`L` after
the maps $`H_j(Q_0) \to H_j(L)` induced by the augmentation of $`Q`. -/
@[reassoc]
theorem kunnethSpectralSequenceFirstPageXIso_inv_kunnethEdge (q : ℕ) :
    (kunnethSpectralSequenceFirstPageXIso K L 0 q).inv ≫ kunnethEdge K L 2 le_rfl q =
      GradedObject.Monoidal.whiskerLeft (fun i ↦ K.homology i)
        (fun j ↦ homologyMap (cartanEilenbergResolutionπ L) j) q ≫ homologyKunneth K L q := by
  simp only [kunnethSpectralSequenceFirstPageXIso_eq, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Category.assoc, kunnethEdge_def, kunnethBicomplexAugmentation_def]
  -- the comparison: the Künneth map of the column `0` followed by its augmentation, and the edge
  -- map of the bicomplex on the first page
  rw [← kunnethColumnHomologyKunneth_zero_homologyMap_kunnethBicomplexε]
  congr 1
  -- the name of this lemma fills a whole line
  apply
columnFiltrationSpectralSequenceFirstPageXIso_inv_columnFiltrationEdge_homologyMap_totalAugmentation

/-- *The edge map of the Künneth spectral sequence is the Künneth map.* Under the identification of
the column $`0` of the second page in degree {lean}`q` with
$`\bigoplus_{i + j = q} \operatorname{Tor}_0(H_i(K), H_j(L)) \cong \bigoplus_{i + j = q} H_i(K) \otimes H_j(L)`,
the edge map onto $`H_q(K \otimes L)` is the Künneth map
{lean}`HomologicalComplex.homologyKunneth K L q`. -/
@[reassoc]
theorem kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge (q : ℕ) :
    (kunnethSpectralSequenceSecondPageXIso K L 0 q).inv ≫ kunnethEdge K L 3 (by norm_num) q =
      (GradedObject.mapBifunctorMapObjTorZeroIso (fun i ↦ K.homology i)
        (fun j ↦ L.homology j) q).hom ≫ homologyKunneth K L q := by
  rw [← cancel_epi (((kunnethSpectralSequence K L).page 2).homologyπ
      (-(q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ≫
    ((kunnethSpectralSequence K L).iso 2 3 (-(q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ))).hom ≫
    (kunnethSpectralSequenceSecondPageXIso K L 0 q).hom)]
  -- the comparison: on the right, the class of a cycle of the first page in `Tor₀`, from
  -- `homologyπ_kunnethTorSumComplexHomologyIso_hom_torZero`; on the left, the edge map of the
  -- second page on that class, from the edge map of the first page
  simp only [Category.assoc, Iso.hom_inv_id_assoc, kunnethFirstPageXIsoTorSum_eq, Iso.trans_hom,
    reassoc_of% (homologyπ_kunnethSpectralSequenceSecondPageXIso_hom K L 0 q),
    homologyπ_kunnethTorSumComplexHomologyIso_hom_torZero_assoc, liftCycles_i_assoc,
    kunnethEdge_def,
    (kunnethBicomplex K L).homologyπ_iso_hom_columnFiltrationEdge_assoc 2 3 rfl le_rfl]
  congr 1
  rw [← Iso.inv_comp_eq, ← kunnethEdge_def]
  exact kunnethSpectralSequenceFirstPageXIso_inv_kunnethEdge K L q

/-- If $`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge s`, the pages $`r \ge 3` of
the Künneth spectral sequence, from the second one (numbered $`3`) on, vanish in the columns
$`\ge s`. -/
lemma isZero_kunnethSpectralSequence_page_X (r : ℤ) (hr : 3 ≤ r) (s : ℕ) (pq : ℤ × ℤ)
    (hpq : s ≤ pq.2) (h : ∀ p i j : ℕ, s ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    IsZero (((kunnethSpectralSequence K L).page r).X pq) := by
  -- a zero object stays zero on the later pages
  refine (kunnethSpectralSequence K L).isZero_page_X_of_le (r := 3) (by norm_num) ?_ r hr
  obtain ⟨p, q, rfl⟩ | hq :
      (∃ p q : ℕ, pq = (-(q : ℤ) - 2 * p, (p : ℤ))) ∨ 0 < pq.1 + 2 * pq.2 := by
    by_cases hq : 0 < pq.1 + 2 * pq.2
    · exact Or.inr hq
    · exact Or.inl ⟨pq.2.toNat, (-(pq.1 + 2 * pq.2)).toNat, Prod.ext (by simp; omega)
        (by simp; omega)⟩
  · refine IsZero.of_iso ?_ (kunnethSpectralSequenceSecondPageXIso K L p q)
    refine (IsZero.iff_id_eq_zero _).2 (GradedObject.mapBifunctorMapObj_ext _ _ fun i j _ ↦ ?_)
    exact (h p i j (by simpa using hpq)).eq_of_src _ _
  · exact (kunnethBicomplex K L).flip.isZero_rowFiltrationSpectralSequence_page_X 3 (by norm_num)
      _ _ (Or.inr (by omega))

/-- *Collapse of the Künneth spectral sequence.* If the terms of {lean}`K` are flat and
$`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge 1`, for instance over a field, the
edge map from the page $`r \ge 3` onto $`H_q(K \otimes L)` is an isomorphism. -/
theorem isIso_kunnethEdge_of_isZero_Tor [∀ p, Module.Flat R (K.X p)] (r : ℤ) (hr : 3 ≤ r)
    (q : ℕ) (h : ∀ p i j : ℕ, 1 ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    IsIso (kunnethEdge K L r (by omega) q) := by
  have := (kunnethBicomplex K L).isIso_columnFiltrationEdge_of_isZero r (by omega)
    (-(q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) q (Prod.ext (by simp) (by simp))
    (fun pq hpq ↦ isZero_kunnethSpectralSequence_page_X K L r hr 1 pq (by exact_mod_cast hpq) h)
  have := quasiIso_kunnethBicomplexAugmentation K L
  rw [kunnethEdge_def]
  infer_instance

/-- *The Künneth theorem from the Künneth spectral sequence.* If the terms of {lean}`K` are flat and
$`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge 1`, for instance over a field, the
Künneth map $`\bigoplus_{i + j = q} H_i(K) \otimes H_j(L) \to H_q(K \otimes L)` is an isomorphism.
-/
theorem isIso_homologyKunneth_of_isZero_Tor [∀ p, Module.Flat R (K.X p)] (q : ℕ)
    (h : ∀ p i j : ℕ, 1 ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    IsIso (homologyKunneth K L q) := by
  have := isIso_kunnethEdge_of_isZero_Tor K L 3 le_rfl q h
  have e := kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge K L q
  rw [← Iso.inv_comp_eq] at e
  rw [← e]
  infer_instance

section ShortExact

variable [∀ p, Module.Flat R (K.X p)]

/-- *The map onto $`\operatorname{Tor}_1` from the Künneth spectral sequence.* If the terms of
{lean}`K` are flat and $`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge 2`, for
instance over a hereditary ring, the map
$`H_{n+1}(K \otimes L) \to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(K), H_j(L))`: through the
augmentation, it is the map {name}`HomologicalComplex₂.columnFiltrationToColumnOne` of the Künneth
bicomplex onto the column $`1` of the second page, identified with $`\operatorname{Tor}_1` by
{name}`HomologicalComplex.kunnethSpectralSequenceSecondPageXIso`. -/
def kunnethToTorOne (n : ℕ)
    (h : ∀ p i j : ℕ, 2 ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    (K ⊗ L).homology (n + 1) ⟶ GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
      (fun x ↦ x.1 + x.2) (fun i ↦ K.homology i) (fun j ↦ L.homology j) n :=
  have := quasiIso_kunnethBicomplexAugmentation K L
  inv (homologyMap (kunnethBicomplexAugmentation K L) (n + 1)) ≫
    (kunnethBicomplex K L).columnFiltrationToColumnOne 3 (by norm_num)
      (-((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) (n + 1)
      (Prod.ext (by simp) (by simp))
      (fun pq hpq ↦
        isZero_kunnethSpectralSequence_page_X K L 3 le_rfl 2 pq (by exact_mod_cast hpq) h) ≫
    (((kunnethSpectralSequence K L).page 3).XIsoOfEq
      (Prod.ext (by simp; omega) (by simp))).hom ≫
    (kunnethSpectralSequenceSecondPageXIso K L 1 n).hom

/-- The map {name}`HomologicalComplex.kunnethToTorOne` is the inverse of the map induced by the
augmentation, followed by the map onto the column $`1` of the column filtration and the
identification of the column $`1` of the second page with $`\operatorname{Tor}_1`. -/
lemma kunnethToTorOne_def (n : ℕ)
    (h : ∀ p i j : ℕ, 2 ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    have := quasiIso_kunnethBicomplexAugmentation K L
    kunnethToTorOne K L n h =
      inv (homologyMap (kunnethBicomplexAugmentation K L) (n + 1)) ≫
        (kunnethBicomplex K L).columnFiltrationToColumnOne 3 (by norm_num)
          (-((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) (n + 1)
          (Prod.ext (by simp) (by simp))
          (fun pq hpq ↦
            isZero_kunnethSpectralSequence_page_X K L 3 le_rfl 2 pq (by exact_mod_cast hpq) h) ≫
        (((kunnethSpectralSequence K L).page 3).XIsoOfEq
          (Prod.ext (by simp; omega) (by simp))).hom ≫
        (kunnethSpectralSequenceSecondPageXIso K L 1 n).hom :=
  (rfl)

/-- The Künneth map followed by {name}`HomologicalComplex.kunnethToTorOne` vanishes. -/
@[reassoc (attr := simp)]
lemma homologyKunneth_kunnethToTorOne (n : ℕ)
    (h : ∀ p i j : ℕ, 2 ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    homologyKunneth K L (n + 1) ≫ kunnethToTorOne K L n h = 0 := by
  have := quasiIso_kunnethBicomplexAugmentation K L
  rw [(Iso.eq_inv_comp _).2
    (kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge K L (n + 1)).symm, kunnethEdge_def]
  simp [kunnethToTorOne_def]

/-- *The Künneth short exact sequence from the Künneth spectral sequence.* If the terms of {lean}`K`
are flat and $`\operatorname{Tor}_p(H_i(K), H_j(L))` vanishes for all $`p \ge 2`, for instance over
a hereditary ring, the sequence

$`0 \to \bigoplus_{i + j = n + 1} H_i(K) \otimes H_j(L) \to H_{n+1}(K \otimes L) \to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(K), H_j(L)) \to 0`

of the Künneth map and of {name}`HomologicalComplex.kunnethToTorOne` is short exact. -/
theorem homologyKunneth_kunnethToTorOne_shortExact (n : ℕ)
    (h : ∀ p i j : ℕ, 2 ≤ p →
      IsZero (((Tor (ModuleCat.{u} R) p).obj (K.homology i)).obj (L.homology j))) :
    (ShortComplex.mk _ _ (homologyKunneth_kunnethToTorOne K L n h)).ShortExact := by
  have := quasiIso_kunnethBicomplexAugmentation K L
  refine ShortComplex.shortExact_of_iso ?_ ((kunnethBicomplex K L).columnFiltrationEdge_shortExact 3
    (by norm_num) (-((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) (n + 1)
    (Prod.ext (by simp) (by simp)) (fun pq hpq ↦
      isZero_kunnethSpectralSequence_page_X K L 3 le_rfl 2 pq (by exact_mod_cast hpq) h))
  refine ShortComplex.isoMk (kunnethSpectralSequenceSecondPageXIso K L 0 (n + 1) ≪≫
      GradedObject.mapBifunctorMapObjTorZeroIso _ _ _)
    (asIso (homologyMap (kunnethBicomplexAugmentation K L) (n + 1)))
    ((((kunnethSpectralSequence K L).page 3).XIsoOfEq (Prod.ext (by simp; omega) (by simp))) ≪≫
      kunnethSpectralSequenceSecondPageXIso K L 1 n) ?_ ?_
  · have e := kunnethSpectralSequenceSecondPageXIso_inv_kunnethEdge K L (n + 1)
    rw [Iso.inv_comp_eq] at e
    simp only [Iso.trans_hom, Category.assoc, asIso_hom, ← e, kunnethEdge_def]
  · simp [kunnethToTorOne_def]

/-- *The Künneth short exact sequence over a hereditary ring*, from the Künneth spectral sequence:
if the terms of {lean}`K` are flat and the homology of {lean}`L` has projective dimension at most
one, for instance over a hereditary ring, the higher $`\operatorname{Tor}_p(H_i(K), H_j(L))`,
$`p \ge 2`, vanish, and the sequence

$`0 \to \bigoplus_{i + j = n + 1} H_i(K) \otimes H_j(L) \to H_{n+1}(K \otimes L) \to \bigoplus_{i + j = n} \operatorname{Tor}_1(H_i(K), H_j(L)) \to 0`

of {name}`HomologicalComplex.homologyKunneth_kunnethToTorOne_shortExact` is short exact. -/
theorem homologyKunneth_kunnethToTorOne_shortExact_of_hasProjectiveDimensionLE_one
    [∀ j, HasProjectiveDimensionLE (L.homology j) 1] (n : ℕ) :
    (ShortComplex.mk _ _ (homologyKunneth_kunnethToTorOne K L n (fun p _ _ hp ↦ by
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
      exact isZero_Tor_add_two_of_hasProjectiveDimensionLE_one _ _ p))).ShortExact :=
  homologyKunneth_kunnethToTorOne_shortExact K L n _

end ShortExact

end HomologicalComplex
