/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.HeckeRing.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset

import Mathlib.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The arithmetic Hecke triple for $`\operatorname{GL}_n`

The canonical arithmetic Hecke triple in $`\operatorname{GL}_n(\mathbb{Q})`, following
{cite "shimura1971"}[Shimura] §3.2: $`H = \operatorname{SL}_n(\mathbb{Z})` (embedded via
$`\operatorname{mapGL}(\mathbb{Q})`) and $`\Delta` the submonoid of integral matrices with positive
determinant. The heart is *Shimura's Lemma 3.10*
({forward (full := HeckeRing.GLn.posDetInt_le_commensurator)}`posDetInt_le_commensurator`):
$`\Delta` lies in the commensurator of $`\operatorname{SL}_n(\mathbb{Z})`, because for an integral
$`\alpha` with $`\det \alpha = d \ne 0` the congruence subgroup
$`\Gamma(d) = \ker(\operatorname{SL}_n(\mathbb{Z}) \to \operatorname{SL}_n(\mathbb{Z}/d\mathbb{Z}))`
has finite index and has conjugates in both directions contained in
$`\operatorname{SL}_n(\mathbb{Z})` — since $`\alpha^{-1} = \operatorname{adj}(\alpha)/d` and
$`\gamma \equiv 1 \bmod d`. The file ends with the resulting {name}`IsHeckeTriple` instance, on
which the Hecke ring $`\mathbb{T} \Delta \operatorname{SL}_n(\mathbb{Z}) \mathbb{Z}` of
$`\operatorname{GL}_n` is founded.

Ported from the AINTLIB LeanModularForms project
(LeanModularForms/HeckeRIngs/GLn/Basic.lean, Chris Birkbeck); the AINTLIB HeckePair bundle
is replaced by Mathlib's {name}`IsHeckeTriple`.

## Main definitions

* {forward (full := HeckeRing.GLn.SLnZ)}`SLnZ`: $`\operatorname{SL}_n(\mathbb{Z})` as a subgroup of
  $`\operatorname{GL}_n(\mathbb{Q})`, via $`\operatorname{mapGL}(\mathbb{Q})`.
* {forward (full := HeckeRing.GLn.GLnZ)}`GLnZ`: $`\operatorname{GL}_n(\mathbb{Z})` as a subgroup of
  $`\operatorname{GL}_n(\mathbb{Q})`, via {name}`Matrix.GeneralLinearGroup.map` applied to
  {lean}`Int.castRingHom ℚ`.
* {forward (full := HeckeRing.GLn.posDetInt)}`posDetInt`: integral matrices with positive
  determinant, Shimura's $`\Delta`.
* {forward (full := HeckeRing.GLn.intMatrix)}`intMatrix`: the integral matrix underlying an element
  of {forward_lean (ns := HeckeRing.GLn.HasIntEntries)}`intEntries n`, as a monoid homomorphism,
  characterised by {forward (full := HeckeRing.GLn.map_intMatrix)}`map_intMatrix` and
  {forward (full := HeckeRing.GLn.intMatrix_eq_iff)}`intMatrix_eq_iff`.

## Main results

* {forward (full := HeckeRing.GLn.SLnZ_le_posDetInt)}`SLnZ_le_posDetInt`:
  $`\operatorname{SL}_n(\mathbb{Z}) \le \Delta`.
* {forward (full := HeckeRing.GLn.SLnZ_eq_GLnZ_inf_glpos)}`SLnZ_eq_GLnZ_inf_glpos`,
  {forward (full := HeckeRing.GLn.commensurable_GLnZ_SLnZ)}`commensurable_GLnZ_SLnZ`:
  $`\operatorname{SL}_n(\mathbb{Z}) = \operatorname{GL}_n(\mathbb{Z}) \sqcap \operatorname{GL}_n^+(\mathbb{Q})`
  has finite index inside $`\operatorname{GL}_n(\mathbb{Z})`, together with the parity behavior of
  $`-I_n` ({forward (full := HeckeRing.GLn.neg_one_mem_SLnZ_iff)}`neg_one_mem_SLnZ_iff`,
  {forward (full := HeckeRing.GLn.neg_mem_doubleCoset_SLnZ_iff)}`neg_mem_doubleCoset_SLnZ_iff`,
  {forward (full := HeckeRing.GLn.doubleCoset_neg_GLnZ)}`doubleCoset_neg_GLnZ`).
* {forward (full := HeckeRing.GLn.mem_SLnZ_of_hasIntEntries)}`mem_SLnZ_of_hasIntEntries`: an element
  of positive determinant which, with its inverse, has integer entries lies in
  $`\operatorname{SL}_n(\mathbb{Z})`.
* {forward (full := HeckeRing.GLn.mul_mul_inv_mem_SLnZ)}`mul_mul_inv_mem_SLnZ`,
  {forward (full := HeckeRing.GLn.mul_mul_inv_mem_posDetInt)}`mul_mul_inv_mem_posDetInt`:
  conjugation by $`\operatorname{GL}_n(\mathbb{Z})` preserves $`\operatorname{SL}_n(\mathbb{Z})` and
  $`\Delta`.
* {forward (full := HeckeRing.GLn.posDetInt_le_commensurator)}`posDetInt_le_commensurator`:
  $`\Delta \le \operatorname{commensurator}(\operatorname{SL}_n(\mathbb{Z}))` (Shimura's Lemma
  3.10).
* {forward (full := HeckeRing.GLn.commensurable_map_SLnZ)}`commensurable_map_SLnZ`: the image of a
  finite-index subgroup of $`\operatorname{SL}_n(\mathbb{Z})` is commensurable with
  $`\operatorname{SL}_n(\mathbb{Z})` — the step by which each congruence subgroup inherits Lemma
  3.10 and so sits in a Hecke triple of its own.
* {forward (full := HeckeRing.GLn.mem_doubleCoset_of_intMatrix_eq_of_mem)}`mem_doubleCoset_of_intMatrix_eq_of_mem`:
  double-coset membership from an integral identity $`\tau \cdot A \cdot \delta = B` between the
  witnesses, for any two subgroups containing the images of $`\tau` and $`\delta`.
  {forward (full := HeckeRing.GLn.mem_doubleCoset_SLnZ_of_intMatrix_eq)}`mem_doubleCoset_SLnZ_of_intMatrix_eq`
  is its $`\operatorname{SL}_n(\mathbb{Z})` case, and
  {forward (full := HeckeRing.GLn.det_eq_of_mem_doubleCoset_of_le_SLnZ)}`det_eq_of_mem_doubleCoset_of_le_SLnZ`
  extracts the determinant invariant in the other direction.
* {forward (full := HeckeRing.GLn.mem_intEntries_of_mem_doubleCoset)}`mem_intEntries_of_mem_doubleCoset`:
  the double coset of an integral matrix between images of subgroups of
  $`\operatorname{SL}_n(\mathbb{Z})` consists of integral matrices;
  {forward (full := HeckeRing.GLn.mem_intEntries_of_rightCoset_eq)}`mem_intEntries_of_rightCoset_eq`,
  {forward (full := HeckeRing.GLn.mem_intEntries_of_cover)}`mem_intEntries_of_cover` and
  {forward (full := HeckeRing.GLn.mem_intEntries_of_mem_doubleCoset_mul_doubleCoset)}`mem_intEntries_of_mem_doubleCoset_mul_doubleCoset`
  read this off a right coset, a family covering the double coset, and a product of two double
  cosets.
* {forward (full := HeckeRing.GLn.posDetInt_le_commensurator_map)}`posDetInt_le_commensurator_map`
  and the {name}`IsHeckeTriple` instance for the images of any two finite-index subgroups of
  $`\operatorname{SL}_n(\mathbb{Z})`;
* the
  {forward_lean (ns := HeckeRing.GLn.HasIntEntries)}`IsHeckeTriple (posDetInt n) (SLnZ n) (SLnZ n)`
  instance, and the Hecke ring
  {forward_lean (ns := HeckeRing.GLn.HasIntEntries)}`IntegralHeckeRing n` it founds.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic functions_]
-/

public section

open Matrix Subgroup.Commensurable Pointwise Matrix.SpecialLinearGroup

namespace HeckeRing.GLn

variable (n : ℕ)

section Embedding

/-- $`\operatorname{SL}_n(\mathbb{Z})` as a subgroup of $`\operatorname{GL}_n(\mathbb{Q})`, via
{lean}`(mapGL ℚ : SpecialLinearGroup (Fin n) ℤ →* GL (Fin n) ℚ)`.
Following mathlib's pattern for arithmetic subgroups. -/
noncomputable def SLnZ : Subgroup (GL (Fin n) ℚ) :=
  (mapGL ℚ : SpecialLinearGroup (Fin n) ℤ →* GL (Fin n) ℚ).range

/-- Coercion from $`\operatorname{SL}_n(\mathbb{Z})` to $`\operatorname{GL}_n(\mathbb{Q})` via
$`\operatorname{mapGL}(\mathbb{Q})`. -/
noncomputable scoped instance coeMapGLRat :
    Coe (SpecialLinearGroup (Fin n) ℤ) (GL (Fin n) ℚ) :=
  ⟨mapGL ℚ⟩

/-- The canonical membership: integral special-linear matrices land in
$`\operatorname{SL}_n(\mathbb{Z})`. Not a {tactic}`simp` lemma: {forward}`mem_SLnZ_iff` subsumes it
as a normal form. -/
lemma coe_mem_SLnZ (σ : SpecialLinearGroup (Fin n) ℤ) :
    (σ : GL (Fin n) ℚ) ∈ SLnZ n := ⟨σ, rfl⟩

/-- Membership in $`\operatorname{SL}_n(\mathbb{Z})` characterised by an integral special-linear
witness: the elimination principle paired with {name}`coe_mem_SLnZ`. {name}`SLnZ` is a sealed
definition, so modules downstream cannot unfold it to {name}`MonoidHom.range`; this lemma is how
they extract the witness. -/
@[simp] lemma mem_SLnZ_iff {g : GL (Fin n) ℚ} :
    g ∈ SLnZ n ↔ ∃ σ : SpecialLinearGroup (Fin n) ℤ, (σ : GL (Fin n) ℚ) = g := by
  rw [SLnZ, MonoidHom.mem_range]

/-- An element of $`\operatorname{SL}_n(\mathbb{Z})` has matrix determinant one over $`\mathbb{Q}`.

{name}`SpecialLinearGroup.det_mapGL` is the same fact for {name}`GeneralLinearGroup.det`, which is
$`\mathbb{Q}^x`-valued; every consumer needs the {name}`Matrix.det` of the coerced matrix, so this
is the {name}`Units.val` bridge rather than a second proof. -/
lemma det_eq_one_of_mem_SLnZ {g : GL (Fin n) ℚ} (hg : g ∈ SLnZ n) :
    (↑g : Matrix (Fin n) (Fin n) ℚ).det = 1 := by
  obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff n).mp hg
  exact congrArg Units.val (SpecialLinearGroup.det_mapGL (S := ℚ) σ)

/-- *Integral representatives survive two-sided integral translation.* If {lean}`A` represents
$`g \in \operatorname{GL}_n(\mathbb{Q})` entrywise over $`\mathbb{Z}`, then
$`\tau \cdot A \cdot \delta` represents
$`\operatorname{mapGL}(\tau) \cdot g \cdot \operatorname{mapGL}(\delta)` for any
$`\tau \delta : \operatorname{SL}_n(\mathbb{Z})`.

Nothing here is specific to a level or a dimension: it is the statement that the entrywise
$`\mathbb{Z} \to \mathbb{Q}` cast is multiplicative, packaged for the two-sided translations that
every change-of-representative argument performs. -/
lemma mapGL_mul_coe_eq_intMatrix (τ δ : SpecialLinearGroup (Fin n) ℤ)
    (g : GL (Fin n) ℚ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ)) :
    (↑(mapGL ℚ τ * g * mapGL ℚ δ) : Matrix (Fin n) (Fin n) ℚ) =
      ((τ : Matrix (Fin n) (Fin n) ℤ) * A * (δ : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℚ) := by
  have h₁ := map_mul (Int.castRingHom ℚ).mapMatrix
    ((τ : Matrix (Fin n) (Fin n) ℤ) * A) (δ : Matrix (Fin n) (Fin n) ℤ)
  have h₂ := map_mul (Int.castRingHom ℚ).mapMatrix (τ : Matrix (Fin n) (Fin n) ℤ) A
  simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom] at h₁ h₂
  simp only [GeneralLinearGroup.coe_mul, mapGL_coe_matrix, map_apply_coe,
    algebraMap_int_eq, Int.coe_castRingHom, hA]
  rw [h₁, h₂]

-- Adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
-- `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0, Chris Birkbeck,
-- `LeanModularForms/HeckeRIngs/GLn/CongruenceHecke/AtkinLehner.lean`, declaration
-- `gl_eq_of_intMat_eq`. The source states it privately at `Fin 2` and proves it entrywise; at
-- general `n` it is a consequence of `mapGL_mul_coe_eq_intMatrix` above, and the double-coset
-- form its callers want is added alongside.
/-- *Lifting an integral equivalence to $`\operatorname{GL}_n(\mathbb{Q})`.* The converse reading of
{name}`mapGL_mul_coe_eq_intMatrix`: if the integral witnesses of {lean}`g` and {lean}`h` are related
by $`\tau \cdot A \cdot \delta = B` with {lean}`τ`, {lean}`δ` of determinant one, then {lean}`h`
_is_ the two-sided translate of {lean}`g`.

{name}`mapGL_mul_coe_eq_intMatrix` computes the matrix of a translate; this recovers the translate
from its matrix, which is what a change-of-representative argument actually needs — such an argument
produces an integral identity and must conclude an identity in $`\operatorname{GL}_n(\mathbb{Q})`.
-/
lemma eq_mapGL_mul_mul_mapGL_of_intMatrix_eq (τ δ : SpecialLinearGroup (Fin n) ℤ)
    (g h : GL (Fin n) ℚ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hB : (↑h : Matrix (Fin n) (Fin n) ℚ) = B.map (Int.cast : ℤ → ℚ))
    (hτδ : (τ : Matrix (Fin n) (Fin n) ℤ) * A * (δ : Matrix (Fin n) (Fin n) ℤ) = B) :
    h = mapGL ℚ τ * g * mapGL ℚ δ :=
  Units.ext (by rw [hB, ← hτδ, ← mapGL_mul_coe_eq_intMatrix n τ δ g A hA])

/-- *Double-coset membership from an integral equivalence.* Integral matrices of determinant one
relating the witnesses of {lean}`g` and {lean}`h` put {lean}`h` in the {lean}`H₁`-{lean}`H₂`-double
coset of {lean}`g`, for any two subgroups containing the images of those matrices.

This is the shape every "same double coset" argument ends in: the work is done over $`\mathbb{Z}`,
by exhibiting the two determinant-one factors, and this converts that into the membership statement.
Nothing forces the subgroups to be $`\operatorname{SL}_n(\mathbb{Z})` — all that is used is that
each factor lies in its own subgroup, which is a hypothesis here, so the lemma applies equally to
images of congruence subgroups. {forward}`det_eq_of_mem_doubleCoset_of_le_SLnZ` is the companion in
the other direction, extracting the determinant invariant from such a membership. -/
lemma mem_doubleCoset_of_intMatrix_eq_of_mem {H₁ H₂ : Subgroup (GL (Fin n) ℚ)}
    (τ δ : SpecialLinearGroup (Fin n) ℤ) (hτ : mapGL ℚ τ ∈ H₁) (hδ : mapGL ℚ δ ∈ H₂)
    (g h : GL (Fin n) ℚ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hB : (↑h : Matrix (Fin n) (Fin n) ℚ) = B.map (Int.cast : ℤ → ℚ))
    (hτδ : (τ : Matrix (Fin n) (Fin n) ℤ) * A * (δ : Matrix (Fin n) (Fin n) ℤ) = B) :
    h ∈ DoubleCoset.doubleCoset g H₁ H₂ :=
  DoubleCoset.mem_doubleCoset.mpr
    ⟨mapGL ℚ τ, hτ, mapGL ℚ δ, hδ,
      eq_mapGL_mul_mul_mapGL_of_intMatrix_eq n τ δ g h A B hA hB hτδ⟩

/-- The $`\operatorname{SL}_n(\mathbb{Z})` case of {name}`mem_doubleCoset_of_intMatrix_eq_of_mem`,
where the two factors lie in the subgroups for free. -/
lemma mem_doubleCoset_SLnZ_of_intMatrix_eq (τ δ : SpecialLinearGroup (Fin n) ℤ)
    (g h : GL (Fin n) ℚ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hB : (↑h : Matrix (Fin n) (Fin n) ℚ) = B.map (Int.cast : ℤ → ℚ))
    (hτδ : (τ : Matrix (Fin n) (Fin n) ℤ) * A * (δ : Matrix (Fin n) (Fin n) ℤ) = B) :
    h ∈ DoubleCoset.doubleCoset g (SLnZ n) (SLnZ n) :=
  mem_doubleCoset_of_intMatrix_eq_of_mem n τ δ (coe_mem_SLnZ n τ) (coe_mem_SLnZ n δ)
    g h A B hA hB hτδ

/-- The case of coefficient subgroups inside $`\operatorname{SL}_n(\mathbb{Z})`, which is how the
congruence subgroups get it. -/
lemma det_eq_of_mem_doubleCoset_of_le_SLnZ {H₁ H₂ : Subgroup (GL (Fin n) ℚ)}
    (h₁ : H₁ ≤ SLnZ n) (h₂ : H₂ ≤ SLnZ n) {a b : GL (Fin n) ℚ}
    (hb : b ∈ DoubleCoset.doubleCoset a H₁ H₂) :
    (↑b : Matrix (Fin n) (Fin n) ℚ).det = (↑a : Matrix (Fin n) (Fin n) ℚ).det :=
  DoubleCoset.det_eq_of_mem_doubleCoset_of_det_eq_one
    (fun _ hγ ↦ det_eq_one_of_mem_SLnZ n (h₁ hγ)) (fun _ hγ ↦ det_eq_one_of_mem_SLnZ n (h₂ hγ)) hb

/-- The $`\operatorname{SL}_n(\mathbb{Z})` case of {name}`det_eq_of_mem_doubleCoset_of_le_SLnZ`. -/
lemma det_eq_of_mem_doubleCoset_SLnZ {a b : GL (Fin n) ℚ}
    (hb : b ∈ DoubleCoset.doubleCoset a (SLnZ n) (SLnZ n)) :
    (↑b : Matrix (Fin n) (Fin n) ℚ).det = (↑a : Matrix (Fin n) (Fin n) ℚ).det :=
  det_eq_of_mem_doubleCoset_of_le_SLnZ n le_rfl le_rfl hb

/-- The image in $`\operatorname{GL}_n(\mathbb{Q})` of a finite-index subgroup of
$`\operatorname{SL}_n(\mathbb{Z})` is commensurable with $`\operatorname{SL}_n(\mathbb{Z})`. Since
$`\operatorname{mapGL}(\mathbb{Q})` is injective, both relative indices transport along it: one is
the index of {lean}`H`, finite by hypothesis, and the other is $`1`.

This is the commensurability every congruence subgroup needs in order to sit in a Hecke
triple, so it is stated once here for an arbitrary finite-index subgroup rather than
re-proved at each of $`\Gamma_0(N)`, $`\Gamma_1(N)`, $`\Gamma(N)`. -/
lemma commensurable_map_SLnZ (H : Subgroup (SpecialLinearGroup (Fin n) ℤ)) [H.FiniteIndex] :
    Subgroup.Commensurable (H.map (mapGL ℚ)) (SLnZ n) := by
  constructor
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, SLnZ, MonoidHom.range_eq_map,
      Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective, Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, SLnZ, MonoidHom.range_eq_map,
      Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective, Subgroup.relIndex_top_left]
    exact one_ne_zero

end Embedding

section PosDetInt

/-- An element of $`\operatorname{GL}_n(\mathbb{Q})` has integer matrix entries if its underlying
matrix is the image of an integer matrix under $`\mathbb{Z} \to \mathbb{Q}`. -/
def HasIntEntries (g : GL (Fin n) ℚ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ,
    (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ)

/-- Characteristic lemma for {name}`HasIntEntries`: introduction and elimination via the
integer-matrix witness, without exposing the definition body. -/
@[simp]
lemma hasIntEntries_iff {g : GL (Fin n) ℚ} :
    HasIntEntries n g ↔ ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ) :=
  (Iff.rfl)

lemma hasIntEntries_of_mem_SLnZ {g : GL (Fin n) ℚ} (hg : g ∈ SLnZ n) :
    HasIntEntries n g :=
  let ⟨σ, hσ⟩ := hg
  ⟨σ.val, hσ ▸ by simp [mapGL_coe_matrix, algebraMap_int_eq]⟩

/-- The identity matrix has integer entries. -/
lemma hasIntEntries_one : HasIntEntries n (1 : GL (Fin n) ℚ) :=
  ⟨1, by ext i j; simp [Matrix.map_apply, Matrix.one_apply]⟩

/-- Product of integer-entry matrices has integer entries. -/
lemma HasIntEntries.mul {a b : GL (Fin n) ℚ} (ha : HasIntEntries n a) (hb : HasIntEntries n b) :
    HasIntEntries n (a * b) :=
  let ⟨A, hA⟩ := ha; let ⟨B, hB⟩ := hb
  ⟨A * B, by ext i j; simp [hA, hB, Matrix.mul_apply, Matrix.map_apply]⟩

/-- The submonoid of $`\operatorname{GL}_n(\mathbb{Q})` with integer matrix entries. -/
noncomputable def intEntries : Submonoid (GL (Fin n) ℚ) where
  carrier := {g | HasIntEntries n g}
  one_mem' := hasIntEntries_one n
  mul_mem' := fun ha hb ↦ HasIntEntries.mul (n := n) ha hb

@[simp]
lemma mem_intEntries {g : GL (Fin n) ℚ} : g ∈ intEntries n ↔ HasIntEntries n g := (Iff.rfl)

/-- The submonoid of $`\operatorname{GL}_n(\mathbb{Q})` consisting of invertible matrices with
integer entries and positive determinant — Shimura's $`\Delta`, as the integral-entry part of
Mathlib's positive-determinant subgroup {name}`Matrix.GLPos`. -/
noncomputable def posDetInt : Submonoid (GL (Fin n) ℚ) :=
  intEntries n ⊓ (Matrix.GLPos (Fin n) ℚ).toSubmonoid

/-- Membership in $`\Delta`: integer entries and positive determinant. -/
@[simp]
lemma mem_posDetInt_iff {g : GL (Fin n) ℚ} :
    g ∈ posDetInt n ↔
      HasIntEntries n g ∧ 0 < (↑g : Matrix (Fin n) (Fin n) ℚ).det := by
  simp [posDetInt, Submonoid.mem_inf, Matrix.mem_glpos,
    Matrix.GeneralLinearGroup.val_det_apply]

/-- {lean}`posDetInt n` is contained in the positive-determinant submonoid, forgetting integrality.
{lean}`posDetInt n` is defined as a meet, so this is one projection of it — but the meet is not
visible outside this file ({name}`posDetInt` is not {attr}`@[expose]`), so consumers that need only
positivity, and not integrality, must go through this lemma. -/
lemma posDetInt_le_glpos : posDetInt n ≤ (Matrix.GLPos (Fin n) ℚ).toSubmonoid := inf_le_right

/-- {lean}`posDetInt n` is contained in the integral-entry submonoid, forgetting positivity — the
other projection of the meet, for consumers that need only integrality. -/
lemma posDetInt_le_intEntries : posDetInt n ≤ intEntries n := inf_le_left

/-- The image of $`\operatorname{SL}_n(\mathbb{Z})` has integer entries. -/
lemma mapGL_mem_intEntries (σ : SpecialLinearGroup (Fin n) ℤ) : mapGL ℚ σ ∈ intEntries n :=
  hasIntEntries_of_mem_SLnZ n (coe_mem_SLnZ n σ)

/-- The image in $`\operatorname{GL}_n(\mathbb{Q})` of a subgroup of
$`\operatorname{SL}_n(\mathbb{Z})` has integer entries. -/
lemma map_mapGL_le_intEntries (Γ : Subgroup (SpecialLinearGroup (Fin n) ℤ)) :
    (Γ.map (mapGL ℚ)).toSubmonoid ≤ intEntries n := by
  rintro _ ⟨σ, -, rfl⟩
  exact mapGL_mem_intEntries n σ

/-- The double coset $`\Gamma_1' \delta \Gamma_2'` of an integral matrix {lean}`δ` between the
images $`\Gamma_i'`, given by {lean}`Γ₁.map (mapGL ℚ)` and {lean}`Γ₂.map (mapGL ℚ)`, of two
subgroups of $`\operatorname{SL}_n(\mathbb{Z})` consists of integral matrices. -/
lemma mem_intEntries_of_mem_doubleCoset {Γ₁ Γ₂ : Subgroup (SpecialLinearGroup (Fin n) ℤ)}
    {δ x : GL (Fin n) ℚ} (hδ : δ ∈ intEntries n)
    (hx : x ∈ DoubleCoset.doubleCoset δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ))) :
    x ∈ intEntries n := by
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  exact mul_mem (mul_mem (map_mapGL_le_intEntries n Γ₁ hg₁) hδ) (map_mapGL_le_intEntries n Γ₂ hg₂)

/-- A matrix generating the same right coset of $`\Gamma'` = {lean}`Γ.map (mapGL ℚ)` as an integral
matrix is integral: $`\Gamma' \delta_1 = \Gamma' \delta_2` puts
$`\delta_2 = (\delta_2 \delta_1^{-1}) \delta_1` with $`\delta_2 \delta_1^{-1} \in \Gamma'`. -/
lemma mem_intEntries_of_rightCoset_eq {Γ : Subgroup (SpecialLinearGroup (Fin n) ℤ)}
    {δ₁ δ₂ : GL (Fin n) ℚ} (h₁ : δ₁ ∈ intEntries n)
    (h : MulOpposite.op δ₁ • (Γ.map (mapGL ℚ) : Set (GL (Fin n) ℚ)) =
      MulOpposite.op δ₂ • (Γ.map (mapGL ℚ) : Set (GL (Fin n) ℚ))) :
    δ₂ ∈ intEntries n := by
  have hγ : δ₂ * δ₁⁻¹ ∈ Γ.map (mapGL ℚ) := (rightCoset_eq_iff _).mp h
  have := mul_mem (map_mapGL_le_intEntries n Γ hγ) h₁
  rwa [inv_mul_cancel_right] at this

/-- Every member of a family whose right cosets cover the double coset $`\Gamma_1' \delta \Gamma_2'`
of an integral matrix {lean}`δ` is integral: it lies in its own right coset, hence in the double
coset. Membership of the family in {lean}`intEntries n` is therefore not an extra hypothesis on
statements that assume such a covering. -/
lemma mem_intEntries_of_cover {Γ₁ Γ₂ : Subgroup (SpecialLinearGroup (Fin n) ℤ)}
    {δ : GL (Fin n) ℚ} {ι : Type*} {a : ι → GL (Fin n) ℚ} (hδ : δ ∈ intEntries n)
    (hcover : DoubleCoset.doubleCoset δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) =
      ⋃ i, MulOpposite.op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin n) ℚ))) (i : ι) :
    a i ∈ intEntries n :=
  mem_intEntries_of_mem_doubleCoset n hδ
    (hcover ▸ Set.mem_iUnion_of_mem i (mem_own_rightCoset _ _))

/-- The product $`\Gamma_1' \delta_1 \Gamma_2' \cdot \Gamma_2' \delta_2 \Gamma_3'` of the double
cosets of two integral matrices consists of integral matrices. -/
lemma mem_intEntries_of_mem_doubleCoset_mul_doubleCoset
    {Γ₁ Γ₂ Γ₃ : Subgroup (SpecialLinearGroup (Fin n) ℤ)} {δ₁ δ₂ x : GL (Fin n) ℚ}
    (hδ₁ : δ₁ ∈ intEntries n) (hδ₂ : δ₂ ∈ intEntries n)
    (hx : x ∈ DoubleCoset.doubleCoset δ₁ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) *
      DoubleCoset.doubleCoset δ₂ (Γ₂.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ))) :
    x ∈ intEntries n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
  exact mul_mem (mem_intEntries_of_mem_doubleCoset n hδ₁ hy)
    (mem_intEntries_of_mem_doubleCoset n hδ₂ hz)

/-! ### The integral matrix underlying an element of {forward_lean}`intEntries n`

Membership in {forward_lean}`intEntries n` is an existential over integral matrices, so reading off
_the_ integral matrix of an element chooses a witness. The choice is harmless: the entrywise cast
$`\mathbb{Z} \to \mathbb{Q}` is injective, so the witness is unique ({forward}`intMatrix_eq_iff`),
and {forward}`intMatrix` is a monoid homomorphism. It is the interface through which integral
structures — binary forms with integer coefficients, modular symbols — receive the action of a Hecke
coset representative. -/

/-- The integral matrix underlying an element of {lean}`intEntries n`: the chosen witness of its
membership, unique because the cast $`\mathbb{Z} \to \mathbb{Q}` is injective
({forward}`intMatrix_eq_iff`). -/
private noncomputable def intMatrixFun (g : intEntries n) : Matrix (Fin n) (Fin n) ℤ :=
  Classical.choose ((mem_intEntries n).mp g.property)

private lemma map_intMatrixFun (g : intEntries n) :
    (intMatrixFun n g).map (Int.cast : ℤ → ℚ) = ((g : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) :=
  (Classical.choose_spec ((mem_intEntries n).mp g.property)).symm

private lemma intMatrixFun_eq_iff {g : intEntries n} {A : Matrix (Fin n) (Fin n) ℤ} :
    intMatrixFun n g = A ↔
      ((g : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ) :=
  ⟨fun h ↦ h ▸ (map_intMatrixFun n g).symm,
    fun h ↦ Matrix.map_injective Int.cast_injective ((map_intMatrixFun n g).trans h)⟩

/-- *The integral matrix underlying an element of {lean}`intEntries n`*, as a monoid homomorphism
{lean}`intEntries n →* Matrix (Fin n) (Fin n) ℤ`. It is characterised by {forward}`map_intMatrix`
(its cast to $`\mathbb{Q}` is the matrix of $`g`) and {forward}`intMatrix_eq_iff`. -/
noncomputable def intMatrix : intEntries n →* Matrix (Fin n) (Fin n) ℤ where
  toFun := intMatrixFun n
  map_one' := (intMatrixFun_eq_iff n).mpr <| by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, OneMemClass.coe_one, Units.val_one]
  map_mul' g h := (intMatrixFun_eq_iff n).mpr <| by
    rw [Submonoid.coe_mul, Units.val_mul, ← map_intMatrixFun n g, ← map_intMatrixFun n h]
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply]

/-- The cast to $`\mathbb{Q}` of the integral matrix of {lean}`g` is the matrix of {lean}`g`. -/
@[simp] lemma map_intMatrix (g : intEntries n) :
    (intMatrix n g).map (Int.cast : ℤ → ℚ) = ((g : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) :=
  map_intMatrixFun n g

/-- *The integral matrix is characterised by its cast*: {lean}`intMatrix n g = A` exactly when the
matrix of {lean}`g` is the cast of {lean}`A`. This is the introduction rule for computing
{name}`intMatrix` at an element given by an explicit integral matrix. -/
lemma intMatrix_eq_iff {g : intEntries n} {A : Matrix (Fin n) (Fin n) ℤ} :
    intMatrix n g = A ↔
      ((g : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ) :=
  intMatrixFun_eq_iff n

/-- The integral matrix of the image of $`\sigma \in \operatorname{SL}_n(\mathbb{Z})` is {lean}`σ`
itself. -/
@[simp] lemma intMatrix_mapGL (σ : SpecialLinearGroup (Fin n) ℤ) :
    intMatrix n ⟨mapGL ℚ σ, mapGL_mem_intEntries n σ⟩ = σ :=
  (intMatrix_eq_iff n).mpr <| by simp [mapGL_coe_matrix, algebraMap_int_eq]

end PosDetInt

section Pair

/-- $`\operatorname{SL}_n(\mathbb{Z}) \subseteq \Delta`: elements of
$`\operatorname{SL}_n(\mathbb{Z})` have integer entries and det = 1 > 0. -/
lemma SLnZ_le_posDetInt : (SLnZ n).toSubmonoid ≤ posDetInt n := by
  rintro g ⟨A, rfl⟩
  refine ⟨⟨A.val, by simp [mapGL_coe_matrix, algebraMap_int_eq]⟩, ?_⟩
  simp

/-- $`\operatorname{SL}_n(\mathbb{Z})` has positive determinant, forgetting integrality — the
composite of {name}`SLnZ_le_posDetInt` with {name}`posDetInt_le_glpos`, for consumers that need only
the determinant. -/
lemma SLnZ_le_glpos : SLnZ n ≤ Matrix.GLPos (Fin n) ℚ := fun _ h ↦
  posDetInt_le_glpos n (SLnZ_le_posDetInt n h)

end Pair

section GLnZ

/-- $`\operatorname{GL}_n(\mathbb{Z})` as a subgroup of $`\operatorname{GL}_n(\mathbb{Q})`, embedded
entrywise via {name}`Matrix.GeneralLinearGroup.map` applied to {lean}`Int.castRingHom ℚ`. -/
noncomputable def GLnZ : Subgroup (GL (Fin n) ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) : GL (Fin n) ℤ →* GL (Fin n) ℚ).range

/-- Canonical membership of an integral invertible matrix in {lean}`GLnZ n`. -/
theorem map_intCast_mem_GLnZ (γ : GL (Fin n) ℤ) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) γ ∈ GLnZ n := ⟨γ, rfl⟩

/-- Membership in {lean}`GLnZ n` characterised by an integral $`\operatorname{GL}_n(\mathbb{Z})`
witness. -/
@[simp]
theorem mem_GLnZ_iff {g : GL (Fin n) ℚ} :
    g ∈ GLnZ n ↔ ∃ γ : GL (Fin n) ℤ, Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) γ = g :=
  Iff.rfl

/-- Every element of $`\operatorname{GL}_n(\mathbb{Z})` has integer matrix entries. -/
theorem hasIntEntries_of_mem_GLnZ {g : GL (Fin n) ℚ} (hg : g ∈ GLnZ n) : HasIntEntries n g := by
  obtain ⟨γ, rfl⟩ := (mem_GLnZ_iff n).mp hg
  exact (hasIntEntries_iff n).mpr ⟨γ, by ext i j; simp [Matrix.GeneralLinearGroup.map_apply]⟩

/-- $`\operatorname{GL}_n(\mathbb{Z})` lies in the integral-entry submonoid {lean}`intEntries n`. -/
theorem GLnZ_le_intEntries : (GLnZ n).toSubmonoid ≤ intEntries n :=
  fun _ hg ↦ (mem_intEntries n).mpr (hasIntEntries_of_mem_GLnZ n hg)

/-- Every element of $`\operatorname{GL}_n(\mathbb{Z})` has rational determinant $`1` or $`-1`. -/
theorem det_eq_one_or_neg_one_of_mem_GLnZ {g : GL (Fin n) ℚ} (hg : g ∈ GLnZ n) :
    (↑g : Matrix (Fin n) (Fin n) ℚ).det = 1 ∨ (↑g : Matrix (Fin n) (Fin n) ℚ).det = -1 := by
  obtain ⟨γ, rfl⟩ := (mem_GLnZ_iff n).mp hg
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.map_det, Units.coe_map]
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det γ) with h | h <;> simp [h]

/-- Inverting an element of $`\operatorname{GL}_n(\mathbb{Z})` preserves its rational determinant
($`\pm1`). -/
theorem det_inv_of_mem_GLnZ {g : GL (Fin n) ℚ} (hg : g ∈ GLnZ n) :
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ).det = (↑g : Matrix (Fin n) (Fin n) ℚ).det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val,
    Matrix.GeneralLinearGroup.val_det_apply]
  rcases det_eq_one_or_neg_one_of_mem_GLnZ n hg with h | h <;> simp [h]

/-- Entrywise and determinant characterization of $`\operatorname{GL}_n(\mathbb{Z})` inside
$`\operatorname{GL}_n(\mathbb{Q})`: an invertible rational matrix belongs to
$`\operatorname{GL}_n(\mathbb{Z})` if and only if it has integer entries and determinant $`\pm1`. -/
theorem mem_GLnZ_iff_hasIntEntries_and_det {g : GL (Fin n) ℚ} :
    g ∈ GLnZ n ↔ HasIntEntries n g ∧
      ((↑g : Matrix (Fin n) (Fin n) ℚ).det = 1 ∨ (↑g : Matrix (Fin n) (Fin n) ℚ).det = -1) := by
  refine ⟨fun hg ↦ ⟨hasIntEntries_of_mem_GLnZ n hg, det_eq_one_or_neg_one_of_mem_GLnZ n hg⟩, ?_⟩
  rintro ⟨hint, hdet⟩
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hint
  rw [hA, ← Int.cast_det] at hdet
  have hAunit : IsUnit A.det := by
    rcases hdet with h | h <;> exact (by exact_mod_cast h : A.det = _) ▸ by simp
  refine (mem_GLnZ_iff n).mpr ⟨Matrix.nonsingInvUnit A hAunit, Units.ext ?_⟩
  ext i j; simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.nonsingInvUnit] using
    (congrFun (congrFun hA i) j).symm

/-- $`\operatorname{SL}_n(\mathbb{Z})` is the positive-determinant part of
$`\operatorname{GL}_n(\mathbb{Z})`:
$`\operatorname{SL}_n(\mathbb{Z}) = \operatorname{GL}_n(\mathbb{Z}) \sqcap \operatorname{GL}_n^+(\mathbb{Q})`.
-/
theorem SLnZ_eq_GLnZ_inf_glpos : SLnZ n = GLnZ n ⊓ Matrix.GLPos (Fin n) ℚ := by
  ext g; rw [Subgroup.mem_inf]
  refine ⟨fun hg ↦ ⟨?_, SLnZ_le_glpos n hg⟩, fun ⟨hgZ, hgPos⟩ ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff n).mp hg
    refine (mem_GLnZ_iff n).mpr ⟨σ.toGL, Units.ext ?_⟩
    rw [mapGL_coe_matrix]; ext i j; simp [algebraMap_int_eq, Matrix.GeneralLinearGroup.map_apply]
  · rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply] at hgPos
    have hdet1 := (det_eq_one_or_neg_one_of_mem_GLnZ n hgZ).resolve_right (by linarith)
    obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp (hasIntEntries_of_mem_GLnZ n hgZ)
    have hAdet : A.det = 1 := by rw [hA, ← Int.cast_det] at hdet1; exact_mod_cast hdet1
    let σ : SpecialLinearGroup (Fin n) ℤ := .mk A hAdet
    refine (mem_SLnZ_iff n).mpr ⟨σ, Units.ext ?_⟩
    rw [hA, mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe]; rfl

/-- An element of $`\operatorname{GL}_n(\mathbb{Z})` with determinant $`1` belongs to
$`\operatorname{SL}_n(\mathbb{Z})`. -/
theorem mem_SLnZ_of_mem_GLnZ_of_det_eq_one {g : GL (Fin n) ℚ} (hg : g ∈ GLnZ n)
    (hdet : (↑g : Matrix (Fin n) (Fin n) ℚ).det = 1) : g ∈ SLnZ n := by
  rw [SLnZ_eq_GLnZ_inf_glpos, Subgroup.mem_inf, Matrix.mem_glpos,
    Matrix.GeneralLinearGroup.val_det_apply, hdet]
  exact ⟨hg, one_pos⟩

/-- $`\operatorname{SL}_n(\mathbb{Z})` is a subgroup of $`\operatorname{GL}_n(\mathbb{Z})`. -/
theorem SLnZ_le_GLnZ : SLnZ n ≤ GLnZ n := SLnZ_eq_GLnZ_inf_glpos n ▸ inf_le_left

/-- An element of $`\operatorname{GL}_n(\mathbb{Q})` of positive determinant which, with its
inverse, has integer entries lies in $`\operatorname{SL}_n(\mathbb{Z})`. -/
theorem mem_SLnZ_of_hasIntEntries {g : GL (Fin n) ℚ}
    (hdet : 0 < (g : Matrix (Fin n) (Fin n) ℚ).det) (hg : HasIntEntries n g)
    (hg' : HasIntEntries n g⁻¹) : g ∈ SLnZ n := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  obtain ⟨B, hB⟩ := (hasIntEntries_iff n).mp hg'
  have hAB : A.det * B.det = 1 := by
    have h : (g : Matrix (Fin n) (Fin n) ℚ).det * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [hA, hB, ← Int.cast_det, ← Int.cast_det] at h
    exact_mod_cast h
  have hA1 : A.det = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hAB with h | h
    · exact h
    · rw [hA, ← Int.cast_det, h] at hdet
      norm_num at hdet
  refine mem_SLnZ_of_mem_GLnZ_of_det_eq_one n
    ((mem_GLnZ_iff_hasIntEntries_and_det n).mpr ⟨hg, Or.inl ?_⟩) ?_ <;>
  rw [hA, ← Int.cast_det, hA1, Int.cast_one]

/-- $`\operatorname{GL}_n(\mathbb{Z})` normalizes $`\operatorname{SL}_n(\mathbb{Z})`. -/
theorem mul_mul_inv_mem_SLnZ {u : GL (Fin n) ℚ} (hu : u ∈ GLnZ n) {σ : GL (Fin n) ℚ}
    (hσ : σ ∈ SLnZ n) : u * σ * u⁻¹ ∈ SLnZ n := by
  refine mem_SLnZ_of_mem_GLnZ_of_det_eq_one n
    (mul_mem (mul_mem hu (SLnZ_le_GLnZ n hσ)) (inv_mem hu)) ?_
  rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, det_eq_one_of_mem_SLnZ n hσ]

/-- Conjugation by $`\operatorname{GL}_n(\mathbb{Z})` preserves Shimura's $`\Delta`: the conjugate
has integer entries and the same determinant. -/
theorem mul_mul_inv_mem_posDetInt {u : GL (Fin n) ℚ} (hu : u ∈ GLnZ n) {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ posDetInt n) : u * γ * u⁻¹ ∈ posDetInt n := by
  obtain ⟨hint, hdet⟩ := (mem_posDetInt_iff n).mp hγ
  refine (mem_posDetInt_iff n).mpr ⟨((hasIntEntries_of_mem_GLnZ n hu).mul n hint).mul n
    (hasIntEntries_of_mem_GLnZ n (inv_mem hu)), ?_⟩
  rwa [Units.val_mul, Units.val_mul, Matrix.det_units_conj]

/-- $`-I_n` belongs to $`\operatorname{GL}_n(\mathbb{Z})` in every rank {lean}`n`. -/
theorem neg_one_mem_GLnZ : (-1 : GL (Fin n) ℚ) ∈ GLnZ n :=
  (mem_GLnZ_iff n).mpr ⟨-1, Units.ext (by
    ext i j; by_cases hij : i = j <;> simp [Matrix.GeneralLinearGroup.map_apply, hij])⟩

/-- Negating a matrix leaves its $`\operatorname{GL}_n(\mathbb{Z})`-double coset unchanged
(Rhodes–Shemanske, §2). -/
@[simp]
theorem doubleCoset_neg_GLnZ (g : GL (Fin n) ℚ) :
    DoubleCoset.doubleCoset (-g) (GLnZ n) (GLnZ n) = DoubleCoset.doubleCoset g (GLnZ n) (GLnZ n) :=
  DoubleCoset.doubleCoset_neg_of_neg_one_mem_left (neg_one_mem_GLnZ n) g

/-- $`-I_n` belongs to $`\operatorname{SL}_n(\mathbb{Z})` if and only if {lean}`n` is even. -/
theorem neg_one_mem_SLnZ_iff : (-1 : GL (Fin n) ℚ) ∈ SLnZ n ↔ Even n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · have hdet := det_eq_one_of_mem_SLnZ n h
    rw [Units.val_neg, Units.val_one, Matrix.det_neg, Fintype.card_fin, Matrix.det_one,
      mul_one] at hdet
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℚ) ≠ 1)).mp hdet
  · have : Fact (Even (Fintype.card (Fin n))) := ⟨by simpa using hn⟩
    exact (mem_SLnZ_iff n).mpr ⟨-1, mapGL_neg_one⟩

/-- $`-g` lies in the $`\operatorname{SL}_n(\mathbb{Z})`-double coset of
$`g \in \operatorname{GL}_n(\mathbb{Q})` if and only if {lean}`n` is even (Rhodes–Shemanske, §2).
-/
theorem neg_mem_doubleCoset_SLnZ_iff (g : GL (Fin n) ℚ) :
    -g ∈ DoubleCoset.doubleCoset g (SLnZ n) (SLnZ n) ↔ Even n := by
  refine ⟨fun hmem ↦ ?_, fun hn ↦ ?_⟩
  · have hdet := det_eq_of_mem_doubleCoset_SLnZ n hmem
    rw [Units.val_neg, Matrix.det_neg, Fintype.card_fin] at hdet
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℚ) ≠ 1)).mp
      (mul_right_cancel₀ g.det_ne_zero (hdet.trans (one_mul _).symm))
  · rw [← DoubleCoset.doubleCoset_neg_of_neg_one_mem_left ((neg_one_mem_SLnZ_iff n).mpr hn) g]
    exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- In even rank {lean}`n`, negating a matrix leaves its $`\operatorname{SL}_n(\mathbb{Z})`-double
coset unchanged. -/
theorem doubleCoset_neg_SLnZ_of_even (hn : Even n) (g : GL (Fin n) ℚ) :
    DoubleCoset.doubleCoset (-g) (SLnZ n) (SLnZ n) = DoubleCoset.doubleCoset g (SLnZ n) (SLnZ n) :=
  DoubleCoset.doubleCoset_neg_of_neg_one_mem_left ((neg_one_mem_SLnZ_iff n).mpr hn) g

/-- $`\operatorname{SL}_n(\mathbb{Z})` has finite index (at most $`2`) inside
$`\operatorname{GL}_n(\mathbb{Z})`. -/
instance finiteIndex_SLnZ_subgroupOf_GLnZ : ((SLnZ n).subgroupOf (GLnZ n)).FiniteIndex := by
  let φ := (Matrix.GeneralLinearGroup.det.comp (GLnZ n).subtype).rangeRestrict
  have : Finite (Matrix.GeneralLinearGroup.det.comp (GLnZ n).subtype).range :=
    ((Set.finite_singleton (1 : ℚˣ)).insert (-1)).subset (by
      rintro _ ⟨g, rfl⟩
      simpa [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, or_comm] using
        det_eq_one_or_neg_one_of_mem_GLnZ n g.property) |>.to_subtype
  have hker : (SLnZ n).subgroupOf (GLnZ n) = φ.ker := by
    ext g; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff]
    exact ⟨det_eq_one_of_mem_SLnZ n, mem_SLnZ_of_mem_GLnZ_of_det_eq_one n g.property⟩
  exact hker ▸ Subgroup.finiteIndex_ker φ

/-- $`\operatorname{GL}_n(\mathbb{Z})` and $`\operatorname{SL}_n(\mathbb{Z})` are commensurable in
$`\operatorname{GL}_n(\mathbb{Q})`. -/
theorem commensurable_GLnZ_SLnZ : Subgroup.Commensurable (GLnZ n) (SLnZ n) :=
  ⟨Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [Subgroup.relIndex_eq_one.mpr (SLnZ_le_GLnZ n)]; exact one_ne_zero),
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero⟩

end GLnZ

section Pair

/-- When $`d \mid (\gamma - I)` entry-wise, decompose $`\gamma = I + d \cdot M`. -/
private lemma gamma_decompose (d : ℤ) (gamma : Matrix (Fin n) (Fin n) ℤ)
    (hgamma : ∀ i j : Fin n, d ∣ (gamma i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j)) :
    gamma = 1 + d • Matrix.of fun i j ↦ (gamma i j - (1 : Matrix _ _ ℤ) i j) / d := by
  ext i j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  simp only [Matrix.one_apply] at hgamma
  nlinarith [mul_comm ((gamma i j - if i = j then 1 else 0) / d) d,
    Int.ediv_mul_cancel (hgamma i j)]

/-- If $`d | (\gamma - I)` entry-wise, then $`d \mid (\operatorname{adj}(A) \cdot \gamma \cdot A)`
entry-wise. Key:
$`\operatorname{adj}(A) \cdot (I + dM) \cdot A = d \cdot I + d \cdot (\operatorname{adj}(A) \cdot M \cdot A)`.
-/
private lemma adjugate_conj_dvd (A gamma : Matrix (Fin n) (Fin n) ℤ)
    (hgamma : ∀ i j : Fin n, A.det ∣ (gamma i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j))
    (i j : Fin n) :
    A.det ∣ (A.adjugate * gamma * A) i j := by
  set M := Matrix.of fun i j ↦ (gamma i j - (1 : Matrix _ _ ℤ) i j) / A.det
  have : A.adjugate * gamma * A = A.adjugate * A + A.det • (A.adjugate * M * A) := by
    rw [gamma_decompose n A.det gamma hgamma]
    conv_lhs => rw [mul_add, Matrix.mul_one, mul_smul_comm]
    rw [add_mul, smul_mul_assoc]
  rw [this, adjugate_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- If $`d \mid P_{ij}` for all entries and $`\det(P) = d^n`, then
    $`\det(P / d) = 1`, where the division is entry-wise integer division. -/
private lemma det_entrywise_div_eq_one (d : ℤ) (P : Matrix (Fin n) (Fin n) ℤ)
    (hdvd : ∀ i j : Fin n, d ∣ P i j) (hd : d ≠ 0) (hdet : (P.det : ℚ) = (d : ℚ) ^ n) :
    (Matrix.of fun i j ↦ P i j / d).det = 1 := by
  suffices h : ((Matrix.of fun i j ↦ P i j / d).det : ℚ) = 1 by exact_mod_cast h
  have h_mat_eq : (Matrix.of fun i j ↦ P i j / d).map (Int.cast : ℤ → ℚ) =
      (d : ℚ)⁻¹ • (P.map (Int.cast : ℤ → ℚ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Int.cast_div (hdvd i j) (Int.cast_ne_zero.mpr hd)]
    ring
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hdetc : ∀ B : Matrix (Fin n) (Fin n) ℤ,
      (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := fun B => by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℚ) B).symm
  rw [← hdetc, h_mat_eq, det_smul, Fintype.card_fin, hdetc, hdet, inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero n hdQ)

/-- The integer matrix $`(\operatorname{adj}(A) \cdot \gamma \cdot A) / \det(A)` has determinant 1
    when $`\det(\gamma) = 1`. -/
private lemma conj_mat_det_one (A gamma : Matrix (Fin n) (Fin n) ℤ) (hgamma_det : gamma.det = 1)
    (hdvd : ∀ i j : Fin n, A.det ∣ (A.adjugate * gamma * A) i j) (hAdet : A.det ≠ 0) :
    (Matrix.of fun i j ↦ (A.adjugate * gamma * A) i j / A.det).det = 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Matrix.det_isEmpty
  apply det_entrywise_div_eq_one n A.det _ hdvd hAdet
  simp only [Matrix.det_mul, det_adjugate, hgamma_det]
  push_cast
  rw [mul_one, Fintype.card_fin, ← pow_succ, Nat.sub_one_add_one_eq_of_pos hn]

/-- The entrywise quotient $`\delta = (\operatorname{adj}(A) \cdot \gamma \cdot A) / \det(A)`
satisfies $`A \cdot \delta = \gamma \cdot A`, given the entrywise divisibility and $`\det(A) \ne 0`.
-/
private lemma int_mul_eq (A gamma : Matrix (Fin n) (Fin n) ℤ) (hAdet : A.det ≠ 0)
    (hdvd : ∀ i j : Fin n, A.det ∣ (A.adjugate * gamma * A) i j) :
    A * (Matrix.of fun i j ↦ (A.adjugate * gamma * A) i j / A.det) = gamma * A := by
  set delta := Matrix.of fun i j ↦ (A.adjugate * gamma * A) i j / A.det
  have ha : A.det • delta = A.adjugate * gamma * A := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, delta]
    exact Int.mul_ediv_cancel' (hdvd i j)
  suffices h : A.det • (A * delta) = A.det • (gamma * A) by
    ext i j
    exact mul_left_cancel₀ hAdet
      (by simpa [Matrix.smul_apply, smul_eq_mul] using congr_fun₂ h i j)
  rw [← mul_smul_comm, ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_adjugate, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- The integral matrix beneath an element of $`\operatorname{GL}_n(\mathbb{Q})` has nonzero
determinant. -/
private lemma det_ne_zero_of_val_eq (g : GL (Fin n) ℚ) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : (↑g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ)) : A.det ≠ 0 := by
  have h := g.det_ne_zero
  rwa [hA, ← Int.cast_det, Int.cast_ne_zero] at h

/-- If {lean}`g` has integer matrix {lean}`A` and $`\gamma \in \operatorname{SL}_n(\mathbb{Z})` is
congruent to the identity modulo {lean}`|det A|`, then $`g^{-1} \gamma g` is again in
$`\operatorname{SL}_n(\mathbb{Z})`. -/
lemma inv_conjugate_mem_SLnZ_of_mem_ker (g : GL (Fin n) ℚ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix _ _ ℚ) = A.map (Int.cast : ℤ → ℚ))
    (γ : SpecialLinearGroup (Fin n) ℤ)
    (hγ : γ ∈ (SpecialLinearGroup.map (Int.castRingHom (ZMod A.det.natAbs))).ker) :
    g⁻¹ * (γ : GL (Fin n) ℚ) * g ∈ SLnZ n := by
  have hAdet : A.det ≠ 0 := det_ne_zero_of_val_eq n g hA
  have h_entry : ∀ i j, A.det ∣ (γ.val i j - (1 : Matrix _ _ ℤ) i j) :=
    fun i j ↦ by
      rw [Matrix.one_apply]
      exact Int.natAbs_dvd.mp (SpecialLinearGroup.mem_ker_map_intCast_zmod_iff.mp hγ i j)
  have hdvd := adjugate_conj_dvd n A γ.val h_entry
  set delta_mat := Matrix.of fun i j ↦ (A.adjugate * γ.val * A) i j / A.det
  have hdelta_det : delta_mat.det = 1 := conj_mat_det_one n A γ.val γ.prop hdvd hAdet
  set delta : SpecialLinearGroup (Fin n) ℤ := ⟨delta_mat, hdelta_det⟩
  rw [SLnZ, MonoidHom.mem_range]
  refine ⟨delta, ?_⟩
  have h_int_eq : A * delta_mat = γ.val * A := int_mul_eq n A γ.val hAdet hdvd
  have h_mat_eq : (g * (delta : GL (Fin n) ℚ)).val = ((γ : GL (Fin n) ℚ) * g).val := by
    -- unit multiplication is definitionally matrix multiplication of the coordinates;
    -- `change` states it since no rewriting lemma unfolds `Units.val` products here
    change (g.val * (delta : GL (Fin n) ℚ).val : Matrix _ _ ℚ) =
      ((γ : GL (Fin n) ℚ).val * g.val : Matrix _ _ ℚ)
    simp only [mapGL_coe_matrix, algebraMap_int_eq,
      map_apply_coe, Int.coe_castRingHom] at hA ⊢
    rw [hA]
    simp only [← Int.coe_castRingHom, ← Matrix.map_mul]
    rw [h_int_eq]
  have h_unit_eq : g * (delta : GL (Fin n) ℚ) = (γ : GL (Fin n) ℚ) * g := Units.ext h_mat_eq
  have h_delta : (delta : GL (Fin n) ℚ) = g⁻¹ * ((γ : GL (Fin n) ℚ) * g) := by
    rw [← h_unit_eq, inv_mul_cancel_left]
  rw [h_delta, mul_assoc]

/-- Reverse direction of {name}`inv_conjugate_mem_SLnZ_of_mem_ker`: if {lean}`g` has integer matrix
{lean}`A` and $`\gamma \in \operatorname{SL}_n(\mathbb{Z})` is congruent to the identity modulo
{lean}`|det A|`, then $`g \gamma g^{-1}` is again in $`\operatorname{SL}_n(\mathbb{Z})`. -/
lemma conjugate_mem_SLnZ_of_mem_ker (g : GL (Fin n) ℚ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix _ _ ℚ) = A.map (Int.cast : ℤ → ℚ))
    (γ : SpecialLinearGroup (Fin n) ℤ)
    (hγ : γ ∈ (SpecialLinearGroup.map (Int.castRingHom (ZMod A.det.natAbs))).ker) :
    g * (γ : GL (Fin n) ℚ) * g⁻¹ ∈ SLnZ n := by
  set gT := (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop
  have hγT : γ.transpose ∈ (SpecialLinearGroup.map (Int.castRingHom (ZMod Aᵀ.det.natAbs))).ker := by
    rw [det_transpose, SpecialLinearGroup.mem_ker_map_intCast_zmod_iff] at *
    intro i j
    simpa [SpecialLinearGroup.coe_transpose, eq_comm] using hγ j i
  obtain ⟨σ, hσ⟩ := (mem_SLnZ_iff n).1 (inv_conjugate_mem_SLnZ_of_mem_ker n gT Aᵀ
    (by simp [gT, hA, Matrix.transpose_map]) γ.transpose hγT)
  refine (mem_SLnZ_iff n).2 ⟨σ.transpose, Units.ext ?_⟩
  have h := congrArg (fun x : GL (Fin n) ℚ ↦ (x : Matrix (Fin n) (Fin n) ℚ)ᵀ) hσ
  simpa [gT, SpecialLinearGroup.coe_transpose, Matrix.coe_units_inv,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.transpose_map] using h

/-- The image in $`\operatorname{GL}_n(\mathbb{Q})` of the congruence kernel
$`\Gamma(d) = \ker(\operatorname{SL}_n(\mathbb{Z}) \to \operatorname{SL}_n(\mathbb{Z}/d\mathbb{Z}))`
has nonzero relative index in $`\operatorname{SL}_n(\mathbb{Z})`: it is a finite-index congruence
subgroup. -/
private lemma congruence_ker_image_relIndex_ne_zero (d : ℕ) [NeZero d] :
    (Subgroup.map (mapGL ℚ) (SpecialLinearGroup.map (Int.castRingHom (ZMod d))).ker).relIndex
      (SLnZ n) ≠ 0 := by
  set phi : SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) (ZMod d) :=
    SpecialLinearGroup.map (Int.castRingHom (ZMod d))
  have h_map : SLnZ n =
      Subgroup.map (mapGL ℚ : SpecialLinearGroup (Fin n) ℤ →* GL (Fin n) ℚ) ⊤ := by
    simp [SLnZ, MonoidHom.range_eq_map]
  rw [h_map, Subgroup.relIndex_map_map_of_injective _ _ SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]
  exact (Subgroup.finiteIndex_ker phi).index_ne_zero

/-- The image of the congruence kernel lies inside $`g \cdot \operatorname{SL}_n(\mathbb{Z})`:
conjugating a kernel element by $`g^{-1}` keeps it integral
({name}`inv_conjugate_mem_SLnZ_of_mem_ker`). -/
private lemma congruence_ker_image_le_conj (g : GL (Fin n) ℚ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix _ _ ℚ) = A.map (Int.cast : ℤ → ℚ)) :
    Subgroup.map (mapGL ℚ) (SpecialLinearGroup.map (Int.castRingHom (ZMod A.det.natAbs))).ker ≤
      ConjAct.toConjAct g • SLnZ n := by
  rintro x ⟨γ, hγ_ker, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  -- the pointwise-smul membership unfolds definitionally to a `ConjAct` action on the
  -- element; `change` states it so the `ConjAct.smul_def` rewrite applies
  change (ConjAct.toConjAct g)⁻¹ • (γ : GL (Fin n) ℚ) ∈ SLnZ n
  rw [ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct]
  exact inv_conjugate_mem_SLnZ_of_mem_ker n g A hA γ hγ_ker

/-- The image of the congruence kernel lies inside $`g^{-1} \cdot \operatorname{SL}_n(\mathbb{Z})`:
conjugating a kernel element by {lean}`g` keeps it integral ({name}`conjugate_mem_SLnZ_of_mem_ker`).
-/
private lemma congruence_ker_image_le_conj_inv (g : GL (Fin n) ℚ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (↑g : Matrix _ _ ℚ) = A.map (Int.cast : ℤ → ℚ)) :
    Subgroup.map (mapGL ℚ) (SpecialLinearGroup.map (Int.castRingHom (ZMod A.det.natAbs))).ker ≤
      ConjAct.toConjAct g⁻¹ • SLnZ n := by
  rintro x ⟨γ, hγ_ker, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [ConjAct.toConjAct_inv, inv_inv]
  -- the pointwise-smul membership unfolds definitionally to a `ConjAct` action on the
  -- element; `change` states it so the `ConjAct.smul_def` rewrite applies
  change ConjAct.toConjAct g • (γ : GL (Fin n) ℚ) ∈ SLnZ n
  rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  exact conjugate_mem_SLnZ_of_mem_ker n g A hA γ hγ_ker

/-- Every integral-entry element of $`\operatorname{GL}_n(\mathbb{Q})` lies in the commensurator of
$`\operatorname{SL}_n(\mathbb{Z})` (Shimura Lemma 3.10): if $`\alpha` has integer entries with
$`|\det(\alpha)| = d` — nonzero, since invertibility already forces the determinant of an integral
witness to be nonzero, so positivity is not needed — then the congruence subgroup
$`\Gamma(d) = \ker(\operatorname{SL}_n(\mathbb{Z}) \to \operatorname{SL}_n(\mathbb{Z}/d\mathbb{Z}))`
has finite index in $`\operatorname{SL}_n(\mathbb{Z})` and is contained in both
$`\operatorname{SL}_n(\mathbb{Z}) \cap \alpha\cdot\operatorname{SL}_n(\mathbb{Z})\cdot\alpha^{-1}`
and
$`\operatorname{SL}_n(\mathbb{Z}) \cap \alpha^{-1}\cdot\operatorname{SL}_n(\mathbb{Z})\cdot\alpha`,
establishing commensurability. -/
lemma mem_commensurator_of_hasIntEntries {g : GL (Fin n) ℚ} (hg : HasIntEntries n g) :
    g ∈ commensurator (SLnZ n) := by
  obtain ⟨A, hA⟩ := hg
  rw [commensurator_mem_iff]
  set H := SLnZ n
  have hAdet_ne : A.det ≠ 0 := det_ne_zero_of_val_eq n g hA
  have hnatAbs_ne : NeZero A.det.natAbs := ⟨Int.natAbs_ne_zero.mpr hAdet_ne⟩
  set K := (SpecialLinearGroup.map (Int.castRingHom (ZMod A.det.natAbs))).ker.map
    (mapGL ℚ : SpecialLinearGroup (Fin n) ℤ →* GL (Fin n) ℚ)
  have hK_relIndex : K.relIndex H ≠ 0 := congruence_ker_image_relIndex_ne_zero n A.det.natAbs
  have hK_le_gH : K ≤ ConjAct.toConjAct g • H := congruence_ker_image_le_conj n g A hA
  have hK_le_ginvH : K ≤ ConjAct.toConjAct g⁻¹ • H :=
    congruence_ker_image_le_conj_inv n g A hA
  have hbridge : ConjAct.toConjAct g • H = MulAut.conj g • H := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv MulAut.conj, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul_eq_mulAut_conj]
    rw [MulAut.smul_def]
  have hgH_relIndex : (ConjAct.toConjAct g • H).relIndex H ≠ 0 :=
    ne_zero_of_dvd_ne_zero hK_relIndex (Subgroup.relIndex_dvd_of_le_left H hK_le_gH)
  have h1 : ConjAct.toConjAct g⁻¹ • (ConjAct.toConjAct g • H) = H := by
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hH_relIndex : H.relIndex (ConjAct.toConjAct g • H) ≠ 0 := by
    rw [(Subgroup.relIndex_pointwise_smul (ConjAct.toConjAct g⁻¹) H
      (ConjAct.toConjAct g • H)).symm.trans (by rw [h1])]
    exact ne_zero_of_dvd_ne_zero hK_relIndex (Subgroup.relIndex_dvd_of_le_left H hK_le_ginvH)
  rw [hbridge] at hgH_relIndex hH_relIndex
  exact ⟨Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr hgH_relIndex,
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr hH_relIndex⟩

/-- $`\Delta \subseteq \operatorname{commensurator}(\operatorname{SL}_n(\mathbb{Z}))`, by
projection: a positive-determinant integral matrix is in particular integral. -/
lemma posDetInt_le_commensurator :
    posDetInt n ≤ (commensurator (SLnZ n)).toSubmonoid := fun _ hg ↦
  (Subgroup.mem_toSubmonoid _ _).mpr
    (mem_commensurator_of_hasIntEntries n hg.1)

/-- *The arithmetic Hecke triple for $`\operatorname{GL}_n`*:
$`\operatorname{SL}_n(\mathbb{Z}) \le \Delta \le \operatorname{commensurator}(\operatorname{SL}_n(\mathbb{Z}))`
in $`\operatorname{GL}_n(\mathbb{Q})`, where $`\Delta` is the positive-determinant integral
submonoid. This is the Hecke triple underlying the classical Hecke operators, following Shimura
§3.2. -/
instance : IsHeckeTriple (posDetInt n) (SLnZ n) (SLnZ n) :=
  IsHeckeTriple.of_diagonal (SLnZ_le_posDetInt n) (posDetInt_le_commensurator n)

/-- $`\Delta` lies in the commensurator of the image of any finite-index subgroup of
$`\operatorname{SL}_n(\mathbb{Z})`: that image is commensurable with
$`\operatorname{SL}_n(\mathbb{Z})` ({name}`commensurable_map_SLnZ`), so the two commensurators
agree. -/
lemma posDetInt_le_commensurator_map (Γ : Subgroup (SpecialLinearGroup (Fin n) ℤ))
    [Γ.FiniteIndex] : posDetInt n ≤ (commensurator (Γ.map (mapGL ℚ))).toSubmonoid := by
  rw [Subgroup.Commensurable.eq (commensurable_map_SLnZ n Γ)]
  exact posDetInt_le_commensurator n

/-- *Any two finite-index subgroups of $`\operatorname{SL}_n(\mathbb{Z})` form a Hecke triple with
$`\Delta`.* Their images in $`\operatorname{GL}_n(\mathbb{Q})` lie in
$`\operatorname{SL}_n(\mathbb{Z}) \le \Delta`, are commensurable with
$`\operatorname{SL}_n(\mathbb{Z})` and hence with each other, and $`\Delta` lies in their
commensurator ({name}`posDetInt_le_commensurator_map`). The two subgroups may differ, as for the
degeneracy maps between two levels. -/
instance (Γ₁ Γ₂ : Subgroup (SpecialLinearGroup (Fin n) ℤ)) [Γ₁.FiniteIndex] [Γ₂.FiniteIndex] :
    IsHeckeTriple (posDetInt n) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) where
  left_le _ hx := SLnZ_le_posDetInt n (Subgroup.map_le_range _ _ hx)
  right_le _ hx := SLnZ_le_posDetInt n (Subgroup.map_le_range _ _ hx)
  commensurable := (commensurable_map_SLnZ n Γ₁).trans (commensurable_map_SLnZ n Γ₂).symm
  le_commensurator_right := posDetInt_le_commensurator_map n Γ₂

end Pair

section API

open scoped HeckeCosetModule

/-- The Hecke ring of $`\operatorname{GL}_n` over $`\mathbb{Z}`: the Hecke ring of the arithmetic
triple. -/
abbrev IntegralHeckeRing := 𝕋 (posDetInt n) (SLnZ n) ℤ

end API

end HeckeRing.GLn
