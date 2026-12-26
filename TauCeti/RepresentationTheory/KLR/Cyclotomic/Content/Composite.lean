/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors
import scripts.DocRoles

set_option doc.verso true

/-!
# Composites of cyclotomic restriction

Restricting a graded $`R^{\Lambda}(\beta + \nu + \mu)`-module first to $`R^{\Lambda}(\beta + \nu)`
(cutting by $`e(\beta + \nu, \mu)`) and then to $`R^{\Lambda}(\beta)` (cutting by $`e(\beta, \nu)`)
is the same as restricting it to $`R^{\Lambda}(\beta)` along $`\nu + \mu` in one step, provided
every colour sequence of content $`\nu + \mu` begins with a sequence of content $`\nu`. This holds
when $`\nu` and $`\mu` are multiples of a single simple root $`\alpha_i`, and fails in general: a
sequence of content $`\alpha_i + \alpha_j` may start with $`j`.

The two routes start from modules over fixed-content algebras whose strand counts,
$`\operatorname{degree}(\beta + \nu) + \operatorname{degree}(\mu)` and
$`\operatorname{degree}(\beta) + \operatorname{degree}(\nu + \mu)`, and contents,
$`\beta + \nu + \mu` and $`\beta + (\nu + \mu)`, agree only propositionally. They are compared
through
{forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastAlgEquiv)}`contentCastAlgEquiv`,
the isomorphism placing the strands of one cyclotomic quotient in the same positions of the other,
and the induced transport
{forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastFunctor)}`contentCastFunctor`
of graded modules, which keeps underlying vectors and gradings.

Applied to $`E_i`, this identifies the composite of $`E_i` at $`\beta + m\alpha_i` with graded
restriction along $`m\alpha_i`, shifted by
$`d_i(m(1 - \langle h_i, \Lambda - \beta\rangle) + m(m - 1))`, with graded restriction along
$`(m + 1)\alpha_i` and the corresponding shift. This is the inductive step identifying the $`m`-fold
composite $`E_i^m` of Kang–Kashiwara with graded restriction along $`m\alpha_i` with this shift,
which
{name (scope := "TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Basic")}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_iso_directSumObj_gradedDividedPowerRestriction`
decomposes as $`[m]_i!` shifted copies of the divided power $`E_i^m`; the induction is
{forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionPowIso)}`gradedColorRestrictionPowIso`
below. The decomposition is in
{module -checked}`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Composite`. The
base case is
{forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionIsoOfEqZero)}`gradedRestrictionIsoOfEqZero`:
graded restriction along the zero content is the identity, up to the transport
{forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastFunctor)}`contentCastFunctor`.

Everything holds over every commutative coefficient ring and for all parameters.

## Main definitions

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionIsoOfEqZero`: graded
  restriction along the zero content is the transport of modules.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionCompIso`: transitivity of
  graded restriction.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionCompIso`: $`E_i` followed
  by the shifted restriction along $`m\alpha_i` is the shifted restriction along $`(m + 1)\alpha_i`.

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionPow`: the composite
  $`E_i^m`.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionPowIso`: its comparison
  with shifted restriction along $`m\alpha_i`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the functors $`E_i` and their shifts.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

section Zero

variable (β : I →₀ ℕ) {ν : I →₀ ℕ} (hν : ν = 0)

/-- *Restriction along the zero content.* Graded restriction along a content $`\nu = 0` is the
transport {name}`contentCastFunctor` of modules from $`R^{\Lambda}(\beta + \nu)` to
$`R^{\Lambda}(\beta)`: the block projection $`e(\beta, \nu)` is the unit and the initial-block
action is the transport of scalars. The content is only required to be propositionally zero, as for
{forward_lean}`ν = Finsupp.single i 0`. The isomorphism does not change underlying vectors. -/
def gradedRestrictionIsoOfEqZero :
    gradedRestriction.{v} P Λ β ν ≅
      contentCastFunctor P Λ (by rw [hν, map_zero, add_zero]) (by rw [hν, add_zero]) :=
  NatIso.ofComponents (fun M ↦ isoMk
    { toFun x := (contentCastObjAddEquiv P Λ _ _ M).symm (gradedRestrictionInclusion P Λ β ν M x)
      invFun y := gradedRestrictionMk P Λ β ν M (contentCastObjAddEquiv P Λ _ _ M y) <| by
        rw [compressAlgHom_concatIdempotent_eq_one (by rw [hν, map_zero]) hν, one_smul]
      map_add' x y := by simp
      map_smul' a x := by
        apply (contentCastObjAddEquiv P Λ _ _ M).injective
        rw [RingHom.id_apply, contentCastObjAddEquiv_smul, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply, gradedRestrictionInclusion_smul,
          compressAlgHom_val_contentInitialBlockMap_eq_contentCastAlgEquiv
            (by rw [hν, map_zero]) hν]
      left_inv x := by ext; simp
      right_inv y := by simp }
    fun p x ↦ by simp) fun f ↦ by
    ext x
    apply (contentCastObjAddEquiv P Λ _ _ _).injective
    simp

variable {β} {M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))}

/-- The components of {name}`gradedRestrictionIsoOfEqZero` do not change underlying vectors. -/
@[simp]
theorem contentCastObjAddEquiv_gradedRestrictionIsoOfEqZero_hom_app
    (x : (gradedRestriction P Λ β ν).obj M) :
    contentCastObjAddEquiv P Λ _ _ M (((gradedRestrictionIsoOfEqZero P Λ β hν).hom.app M).hom x) =
      gradedRestrictionInclusion P Λ β ν M x := by
  simp [gradedRestrictionIsoOfEqZero]

/-- The inverse components of {name}`gradedRestrictionIsoOfEqZero` do not change underlying vectors.
-/
@[simp]
theorem gradedRestrictionInclusion_gradedRestrictionIsoOfEqZero_inv_app
    (y : (contentCastFunctor P Λ (by rw [hν, map_zero, add_zero]) (by rw [hν, add_zero])).obj M) :
    gradedRestrictionInclusion P Λ β ν M
        (((gradedRestrictionIsoOfEqZero P Λ β hν).inv.app M).hom y) =
      contentCastObjAddEquiv P Λ _ _ M y := by
  simp [gradedRestrictionIsoOfEqZero]

end Zero

section Transitivity

variable (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ} (hρ : ν + μ = ρ)
  (hνμ : ∀ j : Fin (ν.degree + μ.degree) → I, content j = ν + μ →
    content (fun r : Fin ν.degree ↦ j (Fin.castAdd μ.degree r)) = ν)

variable {M : GradedModuleCat.{v} (contentGradedPiece P Λ
  (n := (β + ν).degree + μ.degree) (β + ν + μ))}

/-- The vector of {lean}`M` underlying a vector of the iterated restriction. -/
private abbrev iterIncl
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) : M :=
  gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _
    (gradedRestrictionInclusion P Λ β ν _ x))

/-- The vector of {lean}`M` underlying a vector of the restriction of the transported module. -/
private abbrev directIncl
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) : M :=
  contentCastObjAddEquiv P Λ _ _ M (gradedRestrictionInclusion P Λ β ρ _ z)

variable {β ν μ} in
/-- Through the transport {name}`contentCastFunctor`, an element {lean}`w` of
$`R^{\Lambda}(\beta + \nu)` acts on the graded restriction $`e(\beta + \nu, \mu)M` as the ambient
element $`w \otimes e(\mu)` of $`R^{\Lambda}(\beta + \nu + \mu)`. -/
private theorem gradedRestrictionInclusion_contentCast_smul
    (w : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner)
    (y : (contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl).obj
      ((gradedRestriction P Λ (β + ν) μ).obj M)) :
    gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _ (w • y)) =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := (β + ν).degree + μ.degree) (Λ := Λ) (β + ν + μ)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν + μ))
        (initialBlockMap P Λ (β.degree + ν.degree) ((β + ν).degree + μ.degree)
            (by rw [Finsupp.degree.map_add β ν]; omega) w.val *
          finalBlockMap P Λ (β + ν).degree μ.degree (contentIdempotent μ)) •
        gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _ y) := by
  rw [contentCastObjAddEquiv_smul, gradedRestrictionInclusion_smul,
    val_contentInitialBlockMap_apply, val_contentCastAlgEquiv_apply,
    initialBlockMap_initialBlockMap]

/-- Compression to the total content $`\beta + \nu + \mu`. -/
private abbrev totalCompress :=
  (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := (β + ν).degree + μ.degree) (Λ := Λ) (β + ν + μ)).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent (β + ν + μ))

/-- The ambient projection through which $`e(\beta, \nu)` acts on the iterated restriction. -/
private abbrev iterProjection : CyclotomicQuiverHeckeAlgebra P ((β + ν).degree + μ.degree) Λ :=
  initialBlockMap P Λ (β.degree + ν.degree) ((β + ν).degree + μ.degree)
    (by rw [Finsupp.degree.map_add β ν]; omega) (concatIdempotent P Λ β.degree ν.degree β ν) *
    finalBlockMap P Λ (β + ν).degree μ.degree (contentIdempotent μ)

/-- The ambient projection through which $`e(\beta, \rho)` acts on the transported module. -/
private abbrev directProjection : CyclotomicQuiverHeckeAlgebra P ((β + ν).degree + μ.degree) Λ :=
  initialBlockMap P Λ (β.degree + ρ.degree) ((β + ν).degree + μ.degree)
    (Finsupp.degree_add_add_eq_of_add_eq β hρ).ge (concatIdempotent P Λ β.degree ρ.degree β ρ)

/-- Through the transport, the block projection $`e(\beta, \nu)` acts on the restriction
$`e(\beta + \nu, \mu)M` as {name}`iterProjection`. -/
private theorem iterProjection_smul
    (w : (contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl).obj
      ((gradedRestriction P Λ (β + ν) μ).obj M)) :
    totalCompress P Λ β ν μ (iterProjection P Λ β ν μ) •
        gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _ w) =
      gradedRestrictionInclusion P Λ (β + ν) μ M (contentCastObjAddEquiv P Λ _ _ _
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
          (concatIdempotent P Λ β.degree ν.degree β ν) • w)) := by
  rw [gradedRestrictionInclusion_contentCast_smul, IsIdempotentElem.val_compressAlgHom,
    mkAlgHom_contentIdempotent_mul_concatIdempotent]

/-- The block projection $`e(\beta, \rho)` acts on the transported module as
{name}`directProjection`. -/
private theorem contentCastObjAddEquiv_concatIdempotent_smul
    (w : (contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M) :
    contentCastObjAddEquiv P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)) M
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ρ)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ρ))
          (concatIdempotent P Λ β.degree ρ.degree β ρ) • w) =
      totalCompress P Λ β ν μ (directProjection P Λ β ν μ hρ) •
        contentCastObjAddEquiv P Λ _ _ M w := by
  rw [contentCastObjAddEquiv_smul, contentCastAlgEquiv_compressAlgHom]

/-- The iterated restriction is fixed by {name}`iterProjection`. -/
private theorem iterProjection_smul_iterIncl
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    totalCompress P Λ β ν μ (iterProjection P Λ β ν μ) • iterIncl P Λ β ν μ x =
      iterIncl P Λ β ν μ x := by
  rw [iterIncl, iterProjection_smul, concatIdempotent_smul_gradedRestrictionInclusion]

include hνμ in
/-- The iterated restriction is fixed by {name}`directProjection`. -/
private theorem directProjection_smul_iterIncl
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    totalCompress P Λ β ν μ (directProjection P Λ β ν μ hρ) • iterIncl P Λ β ν μ x =
      iterIncl P Λ β ν μ x := by
  rw [directProjection,
    ← initialBlockMap_concatIdempotent_mul_finalBlockMap_mul_concatIdempotent β ν μ hνμ
      (Finsupp.degree.map_add β ν).symm (hρ ▸ (Finsupp.degree.map_add ν μ).symm) hρ, map_mul,
    mul_smul, iterIncl,
    concatIdempotent_smul_gradedRestrictionInclusion]
  exact iterProjection_smul_iterIncl P Λ β ν μ x

/-- The restriction of the transported module is fixed by {name}`directProjection`. -/
private theorem directProjection_smul_directIncl
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) :
    totalCompress P Λ β ν μ (directProjection P Λ β ν μ hρ) • directIncl P Λ β ν μ hρ z =
      directIncl P Λ β ν μ hρ z := by
  rw [directIncl, ← contentCastObjAddEquiv_concatIdempotent_smul,
    concatIdempotent_smul_gradedRestrictionInclusion]

/-- On the iterated restriction, $`b \in R^{\Lambda}(\beta)` acts as its initial-block image. -/
private theorem iterIncl_smul
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    iterIncl P Λ β ν μ (b • x) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ β.degree ((β + ν).degree + μ.degree)
        (by rw [Finsupp.degree.map_add β ν]; omega) b.val) • iterIncl P Λ β ν μ x := by
  rw [iterIncl, gradedRestrictionInclusion_smul, gradedRestrictionInclusion_contentCast_smul,
    IsIdempotentElem.val_compressAlgHom,
    mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap]
  simp only [map_mul, initialBlockMap_initialBlockMap, mul_smul]
  refine congrArg (_ • ·) ?_
  rw [← mul_smul, ← map_mul]
  exact iterProjection_smul_iterIncl P Λ β ν μ x

/-- On the restriction of the transported module, $`b \in R^{\Lambda}(\beta)` acts as its
initial-block image. -/
private theorem directIncl_smul
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) :
    directIncl P Λ β ν μ hρ (b • z) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ β.degree ((β + ν).degree + μ.degree)
        (by rw [Finsupp.degree.map_add β ν]; omega) b.val) • directIncl P Λ β ν μ hρ z := by
  -- Multiplying by the content projection of `β + ρ` does not change compressions.
  have hdeg := Finsupp.degree_add_add_eq_of_add_eq β hρ
  have hcomp (y) : totalCompress P Λ β ν μ (initialBlockMap P Λ _ _ hdeg.ge
      (mkAlgHom (contentIdempotent (β + ρ)) * y)) =
      totalCompress P Λ β ν μ (initialBlockMap P Λ _ _ hdeg.ge y) := by
    rw [map_mul, map_mul, ← castAlgEquiv_apply (P := P) (Λ := Λ) hdeg.symm,
      castAlgEquiv_mkAlgHom_contentIdempotent P Λ _
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)).symm,
      IsIdempotentElem.compressAlgHom_self, one_mul]
  rw [directIncl, gradedRestrictionInclusion_smul, contentCastObjAddEquiv_smul,
    contentCastAlgEquiv_compressAlgHom, ← hcomp,
    mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap, map_mul,
    initialBlockMap_initialBlockMap, map_mul, mul_smul]
  exact congrArg (_ • ·) (directProjection_smul_directIncl P Λ β ν μ hρ z)

variable (M) in
include hνμ in
/-- The components of {forward}`gradedRestrictionCompIso`: both restrictions are the vectors of
{lean}`M` fixed by {name}`directProjection`. -/
private def gradedRestrictionCompObjIso :
    (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl).obj
      ((gradedRestriction P Λ (β + ν) μ).obj M)) ≅
    (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M) :=
  isoMk
    { toFun x := gradedRestrictionMk P Λ β ρ _
        ((contentCastObjAddEquiv P Λ _ _ M).symm (iterIncl P Λ β ν μ x)) <| by
          apply (contentCastObjAddEquiv P Λ _ _ M).injective
          rw [contentCastObjAddEquiv_concatIdempotent_smul P Λ β ν μ hρ, AddEquiv.apply_symm_apply,
            directProjection_smul_iterIncl P Λ β ν μ hρ hνμ]
      invFun z := gradedRestrictionMk P Λ β ν _
        ((contentCastObjAddEquiv P Λ _ _ _).symm
          (gradedRestrictionMk P Λ (β + ν) μ M (directIncl P Λ β ν μ hρ z) <| by
            rw [← directProjection_smul_directIncl P Λ β ν μ hρ z, ← mul_smul, ← map_mul,
              concatIdempotent_mul_initialBlockMap_concatIdempotent β ν μ hνμ
                (Finsupp.degree.map_add β ν).symm (hρ ▸ (Finsupp.degree.map_add ν μ).symm)
                hρ])) <| by
          apply (contentCastObjAddEquiv P Λ _ _ _).injective
          apply gradedRestrictionInclusion_injective
          rw [← iterProjection_smul, AddEquiv.apply_symm_apply,
            gradedRestrictionInclusion_gradedRestrictionMk,
            ← directProjection_smul_directIncl P Λ β ν μ hρ z, ← mul_smul, ← map_mul,
            initialBlockMap_concatIdempotent_mul_finalBlockMap_mul_initialBlockMap_concatIdempotent
              β ν μ hνμ (Finsupp.degree.map_add β ν).symm
              (hρ ▸ (Finsupp.degree.map_add ν μ).symm) hρ]
      map_add' x y := by
        ext
        simp [iterIncl]
      map_smul' b x := by
        ext
        apply (contentCastObjAddEquiv P Λ _ _ M).injective
        have h := directIncl_smul P Λ β ν μ hρ (M := M) b
        simp only [directIncl] at h
        rw [RingHom.id_apply, h]
        simp only [gradedRestrictionInclusion_gradedRestrictionMk, AddEquiv.apply_symm_apply]
        exact iterIncl_smul P Λ β ν μ b x
      left_inv x := by
        ext
        apply (contentCastObjAddEquiv P Λ _ _ _).injective
        ext
        simp [directIncl]
      right_inv z := by
        ext
        apply (contentCastObjAddEquiv P Λ _ _ _).injective
        simp [iterIncl] } fun p x ↦ by simp [iterIncl]

include hνμ in
/-- The components of {name}`gradedRestrictionCompObjIso` do not change underlying vectors. -/
private theorem directIncl_gradedRestrictionCompObjIso_hom
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    directIncl P Λ β ν μ hρ ((gradedRestrictionCompObjIso P Λ β ν μ hρ hνμ M).hom.hom x) =
      iterIncl P Λ β ν μ x := by
  rw [gradedRestrictionCompObjIso, isoMk_hom_hom]
  simp [directIncl]

/-- *Transitivity of graded cyclotomic restriction.* Restricting a graded
$`R^{\Lambda}(\beta + \nu + \mu)`-module to $`R^{\Lambda}(\beta + \nu)` and then to
$`R^{\Lambda}(\beta)` is restricting it to $`R^{\Lambda}(\beta)` along $`\rho = \nu + \mu` directly,
provided every colour sequence of content $`\nu + \mu` starts with a sequence of content {lean}`ν`
(for instance when {lean}`ν` and {lean}`μ` are multiples of one simple root). The strand counts and
contents of the two routes agree only propositionally; {name}`contentCastFunctor` transports between
them. The isomorphism does not change underlying vectors. -/
def gradedRestrictionCompIso :
    gradedRestriction.{v} P Λ (β + ν) μ ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β ν) rfl ⋙ gradedRestriction P Λ β ν ≅
      contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)) ⋙
        gradedRestriction P Λ β ρ :=
  NatIso.ofComponents (fun M ↦ gradedRestrictionCompObjIso P Λ β ν μ hρ hνμ M) fun {_ Y} f ↦ by
    ext x
    apply gradedRestriction_ext
    refine (contentCastObjAddEquiv P Λ _ _ Y).injective ?_
    simp only [Functor.comp_map, GradedModuleCat.hom_comp, LinearMap.comp_apply]
    refine (directIncl_gradedRestrictionCompObjIso_hom P Λ β ν μ hρ hνμ _).trans ?_
    rw [gradedRestrictionInclusion_map, contentCastObjAddEquiv_map]
    refine Eq.trans ?_
      (congrArg f.hom (directIncl_gradedRestrictionCompObjIso_hom P Λ β ν μ hρ hνμ x)).symm
    simp [iterIncl]

include hνμ in
/-- The components of {name}`gradedRestrictionCompIso` do not change underlying vectors. Not
{attr}`@[simp]`: the types in its left-hand side mention composite functors, which {tactic}`simp`
unfolds. -/
theorem contentCastObjAddEquiv_gradedRestrictionCompIso_hom_app
    (x : (gradedRestriction P Λ β ν).obj ((contentCastFunctor P Λ
      (Finsupp.degree.map_add β ν) rfl).obj ((gradedRestriction P Λ (β + ν) μ).obj M))) :
    contentCastObjAddEquiv P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)) M
        (gradedRestrictionInclusion P Λ β ρ _
          (((gradedRestrictionCompIso P Λ β ν μ hρ hνμ).hom.app M).hom x)) =
      gradedRestrictionInclusion P Λ (β + ν) μ M
        (contentCastObjAddEquiv P Λ _ _ _ (gradedRestrictionInclusion P Λ β ν _ x)) := by
  exact directIncl_gradedRestrictionCompObjIso_hom P Λ β ν μ hρ hνμ x

include hνμ in
/-- The inverse components of {name}`gradedRestrictionCompIso` do not change underlying vectors. Not
{attr}`@[simp]`, for the same reason. -/
theorem gradedRestrictionInclusion_gradedRestrictionCompIso_inv_app
    (z : (gradedRestriction P Λ β ρ).obj
      ((contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
        ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).obj M)) :
    gradedRestrictionInclusion P Λ (β + ν) μ M
        (contentCastObjAddEquiv P Λ _ _ _ (gradedRestrictionInclusion P Λ β ν _
          (((gradedRestrictionCompIso P Λ β ν μ hρ hνμ).inv.app M).hom z))) =
      contentCastObjAddEquiv P Λ _ _ M (gradedRestrictionInclusion P Λ β ρ _ z) := by
  simp only [gradedRestrictionCompIso, NatIso.ofComponents_inv_app, gradedRestrictionCompObjIso,
    isoMk_inv_hom]
  simp [iterIncl]

end Transitivity

section Color

variable (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- *$`E_i` followed by the shifted restriction along $`m\alpha_i`.* Applying $`E_i` at
$`\beta + m\alpha_i` and then graded restriction along $`m\alpha_i`, shifted by
$`d_i(m(1 - \langle h_i, \Lambda - \beta\rangle) + m(m - 1))` (the shift of $`E_i^m`), is graded
restriction along $`(m + 1)\alpha_i` with the corresponding shift of $`E_i^{m+1}`. This is the
inductive step identifying the {lean}`m`-fold composite $`E_i^m` with the shifted restriction that
{name (scope := "TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Basic")}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_iso_directSumObj_gradedDividedPowerRestriction`
decomposes. The strand counts and contents of the two sides agree only propositionally;
{name}`contentCastFunctor` transports between them. -/
def gradedColorRestrictionCompIso :
    gradedColorRestriction.{v} P Λ (β + Finsupp.single i m) i ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
        gradedRestriction P Λ β (Finsupp.single i m) ⋙
        shiftFunctor
          ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)) ≅
      contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm)
          ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm)) ⋙
        gradedRestriction P Λ β (Finsupp.single i (m + 1)) ⋙
        shiftFunctor ((A.symmetrizer i : ℤ) *
          (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2)) :=
  Functor.isoWhiskerLeft (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1))
      (Functor.isoWhiskerRight (contentCastShiftIso P Λ
        (Finsupp.degree.map_add β (Finsupp.single i m)) rfl
        ((A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i)))
        (gradedRestriction P Λ β (Finsupp.single i m) ⋙
          shiftFunctor ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) +
            2 * m.choose 2)))) ≪≫
    Functor.isoWhiskerLeft
      (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1) ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl)
      (Functor.isoWhiskerRight (gradedRestrictionShiftIso P Λ β (Finsupp.single i m)
        ((A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i)))
        (shiftFunctor
          ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)))) ≪≫
    Functor.isoWhiskerLeft
      (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1) ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
        gradedRestriction P Λ β (Finsupp.single i m))
      (shiftFunctorAddIso _ _ _ ≪≫
        eqToIso (congrArg shiftFunctor (A.symmetrizer_mul_add_symmetrizer_mul Λ β i m))) ≪≫
    Functor.isoWhiskerRight
      (gradedRestrictionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i 1)
        (Finsupp.single_add i m 1).symm (content_castAdd_eq_single i m 1)) _

/-- {name}`gradedColorRestrictionCompIso` is assembled from the shift comparisons
{name}`contentCastShiftIso` and {name}`gradedRestrictionShiftIso`, the additivity of shifts, and the
transitivity isomorphism {name}`gradedRestrictionCompIso`; their component formulas compute its
components. -/
theorem gradedColorRestrictionCompIso_def :
    gradedColorRestrictionCompIso.{v} P Λ β i m =
      Functor.isoWhiskerLeft (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1))
          (Functor.isoWhiskerRight (contentCastShiftIso P Λ
            (Finsupp.degree.map_add β (Finsupp.single i m)) rfl
            ((A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i)))
            (gradedRestriction P Λ β (Finsupp.single i m) ⋙
              shiftFunctor ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) +
                2 * m.choose 2)))) ≪≫
        Functor.isoWhiskerLeft
          (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1) ⋙
            contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl)
          (Functor.isoWhiskerRight (gradedRestrictionShiftIso P Λ β (Finsupp.single i m)
            ((A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i)))
            (shiftFunctor
              ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)))) ≪≫
        Functor.isoWhiskerLeft
          (gradedRestriction P Λ (β + Finsupp.single i m) (Finsupp.single i 1) ⋙
            contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
            gradedRestriction P Λ β (Finsupp.single i m))
          (shiftFunctorAddIso _ _ _ ≪≫
            eqToIso (congrArg shiftFunctor (A.symmetrizer_mul_add_symmetrizer_mul Λ β i m))) ≪≫
        Functor.isoWhiskerRight
          (gradedRestrictionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i 1)
            (Finsupp.single_add i m 1).symm (content_castAdd_eq_single i m 1)) _ :=
  (rfl)

end Color

section Power

variable (β : I →₀ ℕ) (i : I)

/-- *The {lean}`m`-fold composite $`E_i^m`.* It takes graded
$`R^{\Lambda}(\beta + m\alpha_i)`-modules to graded $`R^{\Lambda}(\beta)`-modules. For $`m = 0` it
is the transport from $`R^{\Lambda}(\beta + 0\alpha_i)` to $`R^{\Lambda}(\beta)`; $`E_i^{m+1}`
applies $`E_i` at $`\beta + m\alpha_i` and then $`E_i^m`, joined by transports of modules between
equal contents and strand counts. -/
def gradedColorRestrictionPow : (m : ℕ) →
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
      (β + Finsupp.single i m)) ⥤ GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)
  | 0 => contentCastFunctor P Λ (by simp) (by simp)
  | m + 1 =>
    contentCastFunctor P Λ
        (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm).symm
        ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm)).symm ⋙
      gradedColorRestriction P Λ (β + Finsupp.single i m) i ⋙
      contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
      gradedColorRestrictionPow m

/-- $`E_i^0` is the transport from $`R^{\Lambda}(\beta + 0\alpha_i)` to $`R^{\Lambda}(\beta)`. -/
theorem gradedColorRestrictionPow_zero :
    gradedColorRestrictionPow.{v} P Λ β i 0 = contentCastFunctor P Λ (by simp) (by simp) :=
  (rfl)

/-- $`E_i^{m+1}` is $`E_i` at $`\beta + m\alpha_i` followed by $`E_i^m`. -/
theorem gradedColorRestrictionPow_succ (m : ℕ) :
    gradedColorRestrictionPow.{v} P Λ β i (m + 1) =
      contentCastFunctor P Λ
          (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm).symm
          ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm)).symm ⋙
        gradedColorRestriction P Λ (β + Finsupp.single i m) i ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl ⋙
        gradedColorRestrictionPow P Λ β i m :=
  (rfl)

/-- *$`E_i^m` is shifted restriction along $`m\alpha_i`.* The {lean}`m`-fold composite of $`E_i` is
graded restriction $`M \mapsto e(\beta, m\alpha_i)M` followed by the shift
$`d_i(m(1 - \langle h_i, \Lambda - \beta\rangle) + m(m - 1))`, the sum of the shifts of its factors.
-/
def gradedColorRestrictionPowIso : (m : ℕ) →
    gradedColorRestrictionPow.{v} P Λ β i m ≅
      gradedRestriction P Λ β (Finsupp.single i m) ⋙
        shiftFunctor ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))
  | 0 => (gradedRestrictionIsoOfEqZero P Λ β (Finsupp.single_zero i)).symm ≪≫
      (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _
        ((shiftFunctorZeroIso _).symm ≪≫ eqToIso (congrArg shiftFunctor (by simp)))
  | m + 1 =>
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (gradedColorRestrictionPowIso m))) ≪≫
    Functor.isoWhiskerLeft _ (gradedColorRestrictionCompIso P Λ β i m) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (contentCastFunctorCompIso P Λ _ _ _ _ ≪≫ contentCastFunctorReflIso P Λ) _ ≪≫
    Functor.leftUnitor _

/-- The zero-fold comparison is the inverse zero-content restriction comparison, followed by
its zero-shift comparison. -/
theorem gradedColorRestrictionPowIso_zero :
    gradedColorRestrictionPowIso.{v} P Λ β i 0 =
      eqToIso (gradedColorRestrictionPow_zero P Λ β i) ≪≫
      (gradedRestrictionIsoOfEqZero P Λ β (Finsupp.single_zero i)).symm ≪≫
      (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _
        ((shiftFunctorZeroIso _).symm ≪≫ eqToIso (congrArg shiftFunctor (by simp))) := by
  exact (Iso.refl_trans _).symm

/-- The successor comparison is obtained by whiskering the preceding comparison, absorbing
one more factor with {name}`gradedColorRestrictionCompIso`, and cancelling the content transports.
The source is transported along {name}`gradedColorRestrictionPow_succ`. -/
theorem gradedColorRestrictionPowIso_succ (m : ℕ) :
    cast (congrArg (fun F ↦ F ≅
      gradedRestriction.{v} P Λ β (Finsupp.single i (m + 1)) ⋙
        shiftFunctor ((A.symmetrizer i : ℤ) *
          (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2)))
      (gradedColorRestrictionPow_succ P Λ β i m))
      (gradedColorRestrictionPowIso P Λ β i (m + 1)) =
      Functor.isoWhiskerLeft
        (contentCastFunctor P Λ
          (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm).symm
          ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm)).symm)
        (Functor.isoWhiskerLeft (gradedColorRestriction P Λ (β + Finsupp.single i m) i)
          (Functor.isoWhiskerLeft
            (contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)) rfl)
            (gradedColorRestrictionPowIso P Λ β i m))) ≪≫
      Functor.isoWhiskerLeft _ (gradedColorRestrictionCompIso P Λ β i m) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (contentCastFunctorCompIso P Λ _ _ _ _ ≪≫ contentCastFunctorReflIso P Λ) _ ≪≫
      Functor.leftUnitor _ :=
  (rfl)

instance (m : ℕ) : (gradedColorRestrictionPow.{v} P Λ β i m).Additive :=
  Functor.additive_of_iso (gradedColorRestrictionPowIso P Λ β i m).symm

end Power

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
