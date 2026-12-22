/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.HomCoordinate
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.MinimalResolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective coordinates of linear resolution terms

The object
{forward (full := TauCeti.GradedProjectiveResolution.finiteProjectiveTerm)}`GradedProjectiveResolution.finiteProjectiveTerm`
packages any finitely generated resolution term as a finite graded projective. Its class shifts by
$`q^d` under regrading by $`d`
({forward (full := TauCeti.GradedProjectiveResolution.of_finiteProjectiveTerm_shiftObj)}`of_finiteProjectiveTerm_shiftObj`).
For minimal resolutions with bounded-below terms,
{forward (full := TauCeti.GradedProjectiveResolution.IsMinimal.finiteProjectiveTermIso)}`IsMinimal.finiteProjectiveTermIso`
identifies these objects degree by degree.

For a projective basis $`[A e_i]` and a finite-dimensional degree-zero target $`N` with vanishing
off-diagonal idempotent dimensions $`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i`, a finite
term $`P_n` of a linear resolution satisfies

$`d_i \cdot \operatorname{coordinate}_i(P_n) = \dim_k \operatorname{Ext}^n(M, N\{n\})\, q^n`, where
$`d_i = \dim_k(e_i \cdot N)`.

The unweighted coordinate formula requires $`d_i = 1`. When $`N` is the simple head of $`A e_i` and
the canonical map $`A e_i \to N` is a projective cover, $`d_i = \dim_k \operatorname{End}_A(N)`;
this interpretation is not assumed for the arbitrary finite-dimensional target accepted here. The
calculation includes homological degree zero and requires neither finite-dimensionality of the
algebra, a nonnegative algebra grading, nor termination or Euler-admissibility of the resolved
module. Together with degreewise Euler cancellation it supplies the resolution-term multiplicities
in Cartan--Poincaré identities for infinite linear resolutions.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, _Koszul duality patterns in representation theory_,
  Sections 1.2 and 2.11, for linear resolutions and the Hilbert-matrix identity.
* P. Webb, _A Course in Finite Group Representation Theory_, Proposition 7.4.1, for the
  division-endomorphism dimension factor in projective/simple pairings.

The coordinate calculation uses {name}`TauCeti.smulGradedDimension_mul_repr_of_isGeneratedInDegree`
and the linear-resolution Ext equivalence
{name}`TauCeti.GradedProjectiveResolution.IsLinear.extLinearEquivShiftObj`.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian LaurentPolynomial

universe uk uA uI

section Terms

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}

/-- A finitely generated term of a concrete graded projective resolution, as an object of the
finite graded projective category. -/
def finiteProjectiveTerm
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading) (n : ℕ)
    [Module.Finite A (r.X n)] : (gradedFiniteProjectiveModules 𝒜).FullSubcategory :=
  ⟨r.termObj n, gradedFiniteProjectiveModules_iff.mpr ⟨inferInstance, r.projective n⟩⟩

/-- The underlying graded object of the finite projective term is the original resolution term. -/
@[simp]
theorem finiteProjectiveTerm_obj
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading) (n : ℕ)
    [Module.Finite A (r.X n)] : (r.finiteProjectiveTerm n).obj = r.termObj n := (rfl)

variable (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)

/-- Shifting a resolution to $`M\{d\}` multiplies the class of each resolution term by $`q^d`. -/
@[simp]
theorem of_finiteProjectiveTerm_shiftObj (d : ℤ) (n : ℕ) [Module.Finite A (r.X n)] :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ((r.shiftObj d).finiteProjectiveTerm n) =
      (T d : LaurentPolynomial ℤ) •
        LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (r.finiteProjectiveTerm n) := by
  have hterm : (r.shiftObj d).finiteProjectiveTerm n =
      ⟨(r.finiteProjectiveTerm n).obj.shiftObj d,
        gradedFiniteProjectiveModules_shiftObj (r.finiteProjectiveTerm n).property d⟩ :=
    ObjectProperty.FullSubcategory.ext (by simp)
  rw [hterm]
  exact laurentK0_projective_of_shiftObj (r.finiteProjectiveTerm n) d

variable [DirectSum.Decomposition 𝒜]
  {r₁ r₂ : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}

section TermIso

variable (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal)
  (hb₁ : ∀ m, ∃ b : ℤ, ∀ p < b, (r₁.grading m).piece p = ⊥)
  (hb₂ : ∀ m, ∃ b : ℤ, ∀ p < b, (r₂.grading m).piece p = ⊥) (n : ℕ)
  [Module.Finite A (r₁.X n)] [Module.Finite A (r₂.X n)]

include hr₁ hr₂ hb₁ hb₂

/-- Any two minimal graded projective resolutions of {lean}`M` with bounded-below terms have
isomorphic finite-projective terms in any homological degree {lean}`n` where both {lean}`n`th terms
are finitely generated. -/
def IsMinimal.finiteProjectiveTermIso :
    r₁.finiteProjectiveTerm n ≅ r₂.finiteProjectiveTerm n :=
  (gradedFiniteProjectiveModules 𝒜).fullyFaithfulι.preimageIso <|
    eqToIso (r₁.finiteProjectiveTerm_obj n) ≪≫
      hr₁.termObjIso hr₂ hb₁ hb₂ n ≪≫
      eqToIso (r₂.finiteProjectiveTerm_obj n).symm

/-- The underlying morphism of {lean}`(hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n).hom` is the
forward map of {name}`IsMinimal.termObjIso` conjugated by {name}`eqToHom` along
{name}`finiteProjectiveTerm_obj`. -/
@[simp]
theorem IsMinimal.finiteProjectiveTermIso_hom_hom :
    (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n).hom.hom =
      eqToHom (r₁.finiteProjectiveTerm_obj n) ≫
        (hr₁.termObjIso hr₂ hb₁ hb₂ n).hom ≫
        eqToHom (r₂.finiteProjectiveTerm_obj n).symm := by
  rw [← ObjectProperty.ι_map]
  exact ((gradedFiniteProjectiveModules 𝒜).fullyFaithfulι.map_preimage _).trans
    (by simp only [Iso.trans_hom, eqToIso.hom])

/-- Including
{name (full := TauCeti.GradedProjectiveResolution.IsMinimal.finiteProjectiveTermIso)}`finiteProjectiveTermIso`
into {lean}`GradedModuleCat 𝒜` recovers
{name (full := TauCeti.GradedProjectiveResolution.IsMinimal.termObjIso)}`termObjIso` conjugated by
{name}`eqToIso` along {name}`finiteProjectiveTerm_obj`. -/
@[simp]
theorem IsMinimal.mapIso_finiteProjectiveTermIso :
    (gradedFiniteProjectiveModules 𝒜).ι.mapIso
        (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n) =
      eqToIso (r₁.finiteProjectiveTerm_obj n) ≪≫
        hr₁.termObjIso hr₂ hb₁ hb₂ n ≪≫
        eqToIso (r₂.finiteProjectiveTerm_obj n).symm :=
  Iso.ext <| by
    rw [Functor.mapIso_hom, ObjectProperty.ι_map, finiteProjectiveTermIso_hom_hom]
    simp only [Iso.trans_hom, eqToIso.hom]

/-- The underlying morphism of {lean}`(hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n).inv` is the
inverse of {name}`IsMinimal.termObjIso` conjugated by {name}`eqToHom` along
{name}`finiteProjectiveTerm_obj`. -/
@[simp]
theorem IsMinimal.finiteProjectiveTermIso_inv_hom :
    (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n).inv.hom =
      eqToHom (r₂.finiteProjectiveTerm_obj n) ≫
        (hr₁.termObjIso hr₂ hb₁ hb₂ n).inv ≫
        eqToHom (r₁.finiteProjectiveTerm_obj n).symm := by
  rw [← ObjectProperty.ι_map]
  exact (congrArg Iso.inv (hr₁.mapIso_finiteProjectiveTermIso hr₂ hb₁ hb₂ n)).trans
    (by simp only [Iso.trans_inv, eqToIso.inv, Category.assoc])

/-- Any two minimal graded projective resolutions of {lean}`M` with bounded-below terms have equal
term classes in $`K_0^{\mathrm{gr}}(\operatorname{proj} A)` in any homological degree {lean}`n`
where both {lean}`n`th terms are finitely generated. -/
theorem IsMinimal.of_finiteProjectiveTerm_eq :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₁.finiteProjectiveTerm n) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₂.finiteProjectiveTerm n) :=
  LaurentK0.of_congr.{uA} _ (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n)

end TermIso

section Nonnegative

variable [∀ n, Module.Finite A (r₁.X n)] [∀ n, Module.Finite A (r₂.X n)]

/-- Over a nonnegatively graded algebra, any two minimal graded projective resolutions of {lean}`M`
with finitely generated terms have isomorphic finite-projective terms in every homological degree.
-/
def IsMinimal.finiteProjectiveTermIsoOfNonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    r₁.finiteProjectiveTerm n ≅ r₂.finiteProjectiveTerm n :=
  hr₁.finiteProjectiveTermIso hr₂
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) n

/-- {name}`IsMinimal.finiteProjectiveTermIsoOfNonneg`
specializes
{name (full := TauCeti.GradedProjectiveResolution.IsMinimal.finiteProjectiveTermIso)}`finiteProjectiveTermIso`
using the automatic lower bounds on finitely generated modules over a nonnegatively graded algebra.
-/
@[simp]
theorem IsMinimal.finiteProjectiveTermIsoOfNonneg_eq_finiteProjectiveTermIso
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    hr₁.finiteProjectiveTermIsoOfNonneg hneg hr₂ n =
      hr₁.finiteProjectiveTermIso hr₂
        (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
        (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) n :=
  (rfl)

/-- Over a nonnegatively graded algebra, any two minimal graded projective resolutions of {lean}`M`
with finitely generated terms have equal term classes in $`K_0^{\mathrm{gr}}(\operatorname{proj} A)`
in every homological degree. -/
theorem IsMinimal.of_finiteProjectiveTerm_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₁.finiteProjectiveTerm n) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₂.finiteProjectiveTerm n) :=
  LaurentK0.of_congr.{uA} _ (hr₁.finiteProjectiveTermIsoOfNonneg hneg hr₂ n)

end Nonnegative

end GradedProjectiveResolution

end Terms

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  [HasExt.{uA} (GradedModuleCat.{uA} 𝒜)]
  {I : Type uI} {e : I → A}
  (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
  (hbP : ∀ i, bP i = LaurentK0.of.{uA} _
    (gradedIdempotentProjective (he i) (he₀ i)))

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}

include hbP in
/-- *Ext dimensions compute the projective coordinates of every linear resolution term.* For a
finite-dimensional degree-zero target {lean}`N` with $`\operatorname{gdim}(e_j \cdot N) = 0` for
every $`j \ne i`, the weighted coordinate $`\operatorname{gdim}(e_i \cdot N) \cdot [P_n]_i` equals
$`\dim_k \operatorname{Ext}^n(M, N\{n\}) \cdot q^n`. The diagonal idempotent dimension retains the
nonsplitting-field correction. Neither finite-dimensionality of {lean}`A` nor cohomological
boundedness is assumed, and $`n = 0` is included. -/
theorem IsLinear.smulGradedDimension_mul_repr_finiteProjectiveTerm (hr : r.IsLinear)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (n : ℕ)
    [Module.Finite A (r.X n)] (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0) :
    N.smulGradedDimension (e i) *
        bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i =
      C (Module.finrank k (Ext.{uA} M (N.shiftObj n) n) : ℤ) * T n := by
  have hgen : (r.finiteProjectiveTerm n).obj.grading.IsGeneratedInDegree A (n : ℤ) := by
    rw [finiteProjectiveTerm_obj]
    exact (isLinear_iff.mp hr) n
  rw [smulGradedDimension_mul_repr_of_isGeneratedInDegree he he₀ bP hbP
    (r.finiteProjectiveTerm n) hgen N hconc i hne, finiteProjectiveTerm_obj]
  suffices Module.finrank k (r.termObj n ⟶ N.shiftObj n) =
      Module.finrank k (Ext.{uA} M (N.shiftObj n) n) by rw [this]
  cases n with
  | zero =>
      let aug := r.augmentationLinearEquiv fun f ↦ hr.hom_eq_zero 1
        (GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated hconc 0 1 (by omega))
        (r.differential 0 ≫ f)
      exact (aug.symm.trans (Ext.linearEquiv₀ (R := k)).symm).finrank_eq
  | succ n =>
      exact (hr.extLinearEquivShiftObj hconc n).finrank_eq

include hbP in
/-- For a normalized degree-zero target {lean}`N` ($`\operatorname{gdim}(e_i \cdot N) = 1` and
$`\operatorname{gdim}(e_j \cdot N) = 0` for $`j \ne i`), the {lean}`i`th coordinate of $`P_n` is
$`\dim_k \operatorname{Ext}^n(M, N\{n\})\, q^n`. -/
theorem IsLinear.repr_finiteProjectiveTerm (hr : r.IsLinear)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) = 1)
    (n : ℕ) [Module.Finite A (r.X n)] :
    bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i =
      C (Module.finrank k (Ext.{uA} M (N.shiftObj n) n) : ℤ) * T n := by
  simpa only [hself, one_mul] using
    hr.smulGradedDimension_mul_repr_finiteProjectiveTerm he he₀ bP hbP N hconc n i hne

include hbP in
/-- The class of a finite term of a linear resolution is the sum of its projective basis
classes with coefficients given by diagonal Ext dimensions and the internal shift $`q^n`. -/
theorem IsLinear.of_finiteProjectiveTerm_eq_sum [Fintype I] (hr : r.IsLinear)
    (S : I → GradedModuleCat.{uA} 𝒜) [∀ i, Module.Finite k (S i)]
    (hne : Pairwise fun i j => (S j).smulGradedDimension (e i) = 0)
    (hconc : ∀ i p, p ≠ 0 → (S i).grading.piece p = ⊥)
    (hself : ∀ i, (S i).smulGradedDimension (e i) = 1)
    (n : ℕ) [Module.Finite A (r.X n)] :
    LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n) =
      ∑ i, (C (Module.finrank k (Ext.{uA} M ((S i).shiftObj n) n) : ℤ) * T n) • bP i := by
  classical
  conv_lhs => rw [← bP.sum_repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr.repr_finiteProjectiveTerm he he₀ bP hbP (S i) (hconc i) i (fun j hji => hne hji)
    (hself i)]

end GradedProjectiveResolution

end TauCeti
