/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Exceptional curves of the first kind

An *exceptional curve of the first kind* on a scheme $`X` is a closed subscheme $`E \subseteq X`
such that

* $`E` is an effective Cartier divisor on $`X`,
* $`E` is isomorphic to the projective line $`\mathbb{P}^1_{\kappa}` over some field $`\kappa`, and
* the normal bundle $`\mathcal{O}_X(E)|_E` is $`\mathcal{O}_{\mathbb{P}^1_{\kappa}}(-1)`;
  equivalently, the conormal bundle $`\mathcal{O}_X(-E)|_E`, the restriction of the ideal sheaf of
  $`E`, is $`\mathcal{O}_{\mathbb{P}^1_{\kappa}}(1)`.

These are the curves that Castelnuovo's criterion contracts to a regular point, and a regular model
of a curve over a discrete valuation ring is relatively minimal when its special fibre contains none
of them. The field $`\kappa` is not part of the data: it is recovered as the field
$`\Gamma(E, \mathcal{O}_E)` of global functions on $`E`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.isField_globalSections`).
The normal bundle condition is stated with the conormal bundle, the pullback of the invertible sheaf
$`I` itself, because that is how Tau Ceti represents an effective Cartier divisor
({name}`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf`). In terms of
intersection numbers it says $`(E \cdot E) = -1` over $`\kappa`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.isExceptionalCurveOfFirstKind_iff_intersectionNumber`).

The cohomological and numerical invariants of an exceptional curve do not depend on the chosen
field:

* $`E` is an integral curve, and its structure sheaf has no higher cohomology,
  $`H^n(E, \mathcal{O}_E) = 0` for $`n \ge 1`; in particular $`E` has genus zero over its constant
  field and over every field $`k` over which $`E` lies;
* whenever $`E` is regarded as a scheme over a field $`k`, for instance the residue field of a
  discrete valuation ring through the special fibre of a model, its self-intersection over $`k` is
  minus its weight, $`(E \cdot E) = -\dim_k H^0(E, \mathcal{O}_E)`, and the conormal bundle has
  degree $`\dim_k H^0(E, \mathcal{O}_E)`.

For a component $`C_j` of the special fibre of a regular model, these say that $`j` is a
$`(-1)`-index of the numerical type
({name (scope := "TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.Minimal")}`TauCeti.NumericalType.IsMinusOneIndex`);
see {module -checked}`TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.SpecialFiber`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind`: the closed
  subscheme cut out by $`I` is an exceptional curve of the first kind.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isExceptionalCurveOfFirstKind_iff_intersectionNumber`:
  the normal bundle condition is the self-intersection $`(E \cdot E) = -1` over $`\kappa`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.isField_globalSections`:
  the global functions on $`E` form a field.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.isIntegral_subscheme)}`IsExceptionalCurveOfFirstKind.isIntegral_subscheme`
  and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.topologicalKrullDim_subscheme)}`IsExceptionalCurveOfFirstKind.topologicalKrullDim_subscheme`:
  $`E` is an integral curve, so in particular $`I \ne \top`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.not_isExceptionalCurveOfFirstKind_top)}`not_isExceptionalCurveOfFirstKind_top`).
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isExceptionalCurveOfFirstKind_comap_iff_of_isIso`:
  being an exceptional curve of the first kind is invariant under isomorphisms of schemes.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.subsingleton_cohomology_succ_trivial)}`IsExceptionalCurveOfFirstKind.subsingleton_cohomology_succ_trivial`:
  $`H^n(E, \mathcal{O}_E) = 0` for $`n \ge 1`, with the genus-zero consequences
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.finrank_globalSections_cohomology_one_trivial_eq_zero)}`IsExceptionalCurveOfFirstKind.finrank_globalSections_cohomology_one_trivial_eq_zero`
  and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.finrank_cohomology_one_trivial_eq_zero)}`IsExceptionalCurveOfFirstKind.finrank_cohomology_one_trivial_eq_zero`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.intersectionNumber_self`:
  $`(E \cdot E) = -\dim_k H^0(E, \mathcal{O}_E)` over every field $`k` over which $`E` lies, and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.intersectionNumber_mk_toInvertibleSheaf)}`IsExceptionalCurveOfFirstKind.intersectionNumber_mk_toInvertibleSheaf`:
  the conormal bundle has degree $`\dim_k H^0(E, \mathcal{O}_E)`.

## References

* The Stacks Project, Chapter _Resolution of Surfaces_, the definition of exceptional curves of
  the first kind and Castelnuovo's contractibility criterion.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Section 9.3, on exceptional divisors and
  Castelnuovo's criterion on regular fibred surfaces.
* The comparison along a Cartier pullback identifying the curves follows
  [QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Comparison.lean](https://github.com/q-painleve-lean/QPainleve/blob/HEAD/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Comparison.lean)
  in [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The closed subscheme $`E` cut out by the ideal sheaf {lean}`I` is an *exceptional curve of the
first kind*: $`E` is an effective Cartier divisor, there is an isomorphism
$`e : \mathbb{P}^1_{\kappa} \cong E` for some field $`\kappa`, and the conormal bundle
$`\mathcal{O}_X(-E)|_E` pulls back along $`e` to the twisting sheaf $`\mathcal{O}(1)`. Dually, the
normal bundle $`\mathcal{O}_X(E)|_E` is $`\mathcal{O}(-1)`. -/
structure IsExceptionalCurveOfFirstKind (I : X.IdealSheafData) : Prop where
  /-- An exceptional curve of the first kind is an effective Cartier divisor. -/
  isEffectiveCartier : I.IsEffectiveCartier
  /-- An exceptional curve of the first kind is a projective line whose conormal bundle is
  $`\mathcal{O}(1)`. -/
  exists_iso : ∃ (κ : Type u) (_ : Field κ) (e : projectiveLine κ ≅ I.subscheme),
    Nonempty (((InvertibleSheaf.pullback (e.hom ≫ I.subschemeι)).obj
      isEffectiveCartier.toInvertibleSheaf).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) 1)

/-- The conormal bundle of $`E` is $`\mathcal{O}(1)` along an isomorphism
$`e : \mathbb{P}^1_{\kappa} \cong E` exactly when the self-intersection of $`E`, computed on
$`\mathbb{P}^1_{\kappa}` over {lean}`κ`, is $`-1`. -/
private lemma nonempty_iso_twistingSheaf_iff_intersectionNumber {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {κ : Type u} [Field κ] (e : projectiveLine κ ≅ I.subscheme) :
    Nonempty (((InvertibleSheaf.pullback (e.hom ≫ I.subschemeι)).obj
      hI.toInvertibleSheaf).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) 1) ↔
      LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  rw [projectiveLine.nonempty_iso_twistingSheaf_iff, LineBundleClass.intersectionNumber_def,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_mk, projectiveLine.eulerDegree_inv,
    LineBundleClass.eulerDegree_mk, neg_inj]

/-- *Exceptional curves of the first kind by their self-intersection.* The closed subscheme $`E` cut
out by {lean}`I` is an exceptional curve of the first kind exactly when it is an effective Cartier
divisor isomorphic, by some $`e : \mathbb{P}^1_{\kappa} \cong E`, to a projective line over a field
$`\kappa` on which the normal bundle $`\mathcal{O}_X(E)|_E` has degree $`-1`, that is,
$`(E \cdot E) = -1` over $`\kappa`. -/
theorem isExceptionalCurveOfFirstKind_iff_intersectionNumber {I : X.IdealSheafData} :
    I.IsExceptionalCurveOfFirstKind ↔
      ∃ hI : I.IsEffectiveCartier, ∃ (κ : Type u) (_ : Field κ)
        (e : projectiveLine κ ≅ I.subscheme),
        LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι)
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  refine ⟨fun ⟨hI, κ, _, e, he⟩ ↦ ⟨hI, κ, _, e, ?_⟩, fun ⟨hI, κ, _, e, he⟩ ↦ ⟨hI, κ, _, e, ?_⟩⟩
  · exact (nonempty_iso_twistingSheaf_iff_intersectionNumber hI e).mp he
  · exact (nonempty_iso_twistingSheaf_iff_intersectionNumber hI e).mpr he

namespace IsExceptionalCurveOfFirstKind

variable {I : X.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- An exceptional curve of the first kind is quasi-compact. -/
theorem compactSpace : CompactSpace I.subscheme := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  exact QuasiCompact.compactSpace_of_compactSpace (e.inv ≫ (projectiveLine κ ↘ Spec (.of κ)))

/-- An exceptional curve of the first kind is quasi-separated. -/
theorem quasiSeparatedSpace : QuasiSeparatedSpace I.subscheme := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  exact quasiSeparatedSpace_of_quasiSeparated (e.inv ≫ (projectiveLine κ ↘ Spec (.of κ)))

/-- An exceptional curve of the first kind is Noetherian, as the projective line over a field
is. -/
theorem isNoetherian_subscheme : IsNoetherian I.subscheme := by
  have := hE.compactSpace
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  have := LocallyOfFiniteType.isLocallyNoetherian (e.inv ≫ (projectiveLine κ ↘ Spec (.of κ)))
  exact ⟨⟩

/-- An exceptional curve of the first kind is integral, as the projective line is. -/
theorem isIntegral_subscheme : IsIntegral I.subscheme := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  exact .of_isIso e.hom

/-- *The constant field of an exceptional curve.* The global functions on an exceptional curve
of the first kind $`E \cong \mathbb{P}^1_{\kappa}` form a field, isomorphic to $`\kappa`. -/
theorem isField_globalSections : IsField Γ(I.subscheme, ⊤) := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  have := hE.isIntegral_subscheme
  exact isField_of_universallyClosed κ (e.inv ≫ (projectiveLine κ ↘ Spec (.of κ)))

/-- An exceptional curve of the first kind is one-dimensional, as the projective line is. -/
theorem topologicalKrullDim_subscheme : topologicalKrullDim I.subscheme = 1 := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  rw [← IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  exact (projectiveLine.isCurveOver κ).topologicalKrullDim_eq_one

/-- *An exceptional curve has no higher cohomology of the structure sheaf*:
$`H^n(E, \mathcal{O}_E) = 0` for $`n \ge 1`, as on the projective line. In particular $`E` has genus
zero, and its higher cohomology is finite-dimensional over every field over which $`E` lies. -/
theorem subsingleton_cohomology_succ_trivial (n : ℕ) :
    Subsingleton (Cohomology (InvertibleSheaf.trivial I.subscheme).obj (n + 1)) := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  -- Regard `E` as a curve over `κ` through `e`, and compare with `ℙ¹_κ` over `κ`.
  let := projectiveLine.overOfIso e
  have := projectiveLine.isOver_hom_of_iso e
  exact (e.inv.cohomologyTrivialBaseLinearEquivOfIsIso κ (n + 1)).toEquiv.subsingleton

/-- *An exceptional curve has genus zero over its constant field*:
$`\dim_{\Gamma(E, \mathcal{O}_E)} H^1(E, \mathcal{O}_E) = 0`. This is the genus $`g_i` of a
component of the numerical type of a regular model. -/
theorem finrank_globalSections_cohomology_one_trivial_eq_zero :
    finrank Γ(I.subscheme, ⊤) (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 :=
  have := hE.subsingleton_cohomology_succ_trivial 0
  have : Nontrivial Γ(I.subscheme, ⊤) := ⟨hE.isField_globalSections.exists_pair_ne⟩
  Module.finrank_zero_of_subsingleton

variable (k : Type u) [Field k] [I.subscheme.Over (Spec (.of k))]

/-- *An exceptional curve has genus zero*: $`\dim_k H^1(E, \mathcal{O}_E) = 0` over every field
{lean}`k` over which $`E` lies. -/
theorem finrank_cohomology_one_trivial_eq_zero :
    finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 :=
  have := hE.subsingleton_cohomology_succ_trivial 0
  Module.finrank_zero_of_subsingleton

omit hE in
/-- Intersection numbers with a closed subscheme $`E` over a field {lean}`k` are those computed over
{lean}`κ` on $`\mathbb{P}^1_{\kappa}` through an isomorphism $`e : \mathbb{P}^1_{\kappa} \cong E`,
scaled by $`\dim_k H^0(E, \mathcal{O}_E)`. -/
private lemma intersectionNumber_eq_mul {κ : Type u} [Field κ]
    (e : projectiveLine κ ≅ I.subscheme) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber k I.subschemeι a =
      LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι) a *
        finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  -- Regard `ℙ¹_κ` as a scheme over `k` through `e`, and compute there.
  let : (projectiveLine κ).Over (Spec (.of k)) := ⟨e.hom ≫ (I.subscheme ↘ Spec (.of k))⟩
  have : e.hom.IsOver (Spec (.of k)) := ⟨rfl⟩
  have h := LineBundleClass.eulerDegree_mul_finrank_cohomology_zero_trivial k κ
    (isField_of_universallyClosed κ (projectiveLine κ ↘ Spec (.of κ)))
    (LineBundleClass.pullback (e.hom ≫ I.subschemeι) a)
  rw [projectiveLine.finrank_cohomology_zero_trivial, Nat.cast_one, mul_one,
    Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom k 0,
    ← LineBundleClass.pullback_comp, LineBundleClass.eulerDegree_pullback_of_isIso e.hom rfl] at h
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def, h, mul_comm,
    LineBundleClass.pullback_comp]

/-- *The self-intersection of an exceptional curve is minus its weight.* Over every field {lean}`k`
over which an exceptional curve of the first kind $`E` lies,
$`(E \cdot E) = \deg_k \mathcal{O}_X(E)|_E = -\dim_k H^0(E, \mathcal{O}_E)`. -/
theorem intersectionNumber_self :
    LineBundleClass.intersectionNumber k I.subschemeι
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      -(finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) : ℤ) := by
  obtain ⟨_, κ, _, e, he⟩ := isExceptionalCurveOfFirstKind_iff_intersectionNumber.mp hE
  rw [intersectionNumber_eq_mul k e, he, neg_one_mul]

/-- *The conormal bundle of an exceptional curve has degree its weight.* Over every field {lean}`k`
over which an exceptional curve of the first kind $`E` lies,
$`(-E \cdot E) = \deg_k \mathcal{O}_X(-E)|_E = \dim_k H^0(E, \mathcal{O}_E)`. -/
theorem intersectionNumber_mk_toInvertibleSheaf :
    LineBundleClass.intersectionNumber k I.subschemeι
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf) =
      finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  obtain ⟨κ, _, e, he⟩ := hE.exists_iso
  rw [intersectionNumber_eq_mul k e, LineBundleClass.intersectionNumber_mk,
    (projectiveLine.nonempty_iso_twistingSheaf_iff κ _ 1).mp he, one_mul]

omit k in
/-- *The conormal bundle of an exceptional curve has degree one on every projective-line
parametrization.* For every isomorphism $`e : \mathbb{P}^1_{\kappa} \cong E` with the projective
line over a field {lean}`κ`, the conormal bundle $`\mathcal{O}_X(-E)|_E` has degree $`1` over
{lean}`κ` on $`\mathbb{P}^1_{\kappa}`. -/
theorem intersectionNumber_comp_mk_toInvertibleSheaf {κ : Type u} [Field κ]
    (e : projectiveLine κ ≅ I.subscheme) :
    LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι)
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf) = 1 := by
  -- Regard `E` as a scheme over `κ` through `e`, so that `e` is an isomorphism over `κ`.
  let := projectiveLine.overOfIso e
  have := projectiveLine.isOver_hom_of_iso e
  have h := intersectionNumber_eq_mul κ e
    (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)
  rw [hE.intersectionNumber_mk_toInvertibleSheaf κ,
    ← Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom κ 0,
    projectiveLine.finrank_cohomology_zero_trivial, Nat.cast_one, mul_one] at h
  exact h.symm

/-- A Cartier inverse image of an exceptional curve of the first kind is exceptional of the
first kind whenever the projection of the inverse image to the original curve is an isomorphism. -/
theorem comap_of_isIso_subschemeMap {Y : Scheme.{u}} (g : Y ⟶ X)
    (hI' : (I.comap g).IsEffectiveCartier)
    [IsIso (subschemeMap (I.comap g) I g (I.le_map_comap g))] :
    (I.comap g).IsExceptionalCurveOfFirstKind := by
  obtain ⟨hI, κ, _, e, he⟩ := isExceptionalCurveOfFirstKind_iff_intersectionNumber.mp hE
  let ψ : (I.comap g).subscheme ≅ I.subscheme :=
    asIso (subschemeMap (I.comap g) I g (I.le_map_comap g))
  have hψ : ψ.inv ≫ (I.comap g).subschemeι ≫ g = I.subschemeι := by
    rw [← subschemeMap_subschemeι (I.comap g) I g (I.le_map_comap g)]
    exact ψ.inv_hom_id_assoc _
  refine isExceptionalCurveOfFirstKind_iff_intersectionNumber.mpr
    ⟨hI', κ, _, e ≪≫ ψ.symm, ?_⟩
  rw [← hI.pullback_mk_toInvertibleSheaf hI', ← LineBundleClass.pullback_inv,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_comp, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Category.assoc, hψ, ← LineBundleClass.intersectionNumber_def, he]

/-- *Exceptional curves are invariant under isomorphisms.* The inverse image of an exceptional curve
of the first kind along an isomorphism of schemes $`g : Y \longrightarrow X` is an exceptional curve
of the first kind. -/
theorem comap_of_isIso {Y : Scheme.{u}} (g : Y ⟶ X) [IsIso g] :
    (I.comap g).IsExceptionalCurveOfFirstKind := by
  have := (I.isPullback_comap_subschemeι g).flip.isIso_fst_of_isIso (inferInstance : IsIso g)
  exact hE.comap_of_isIso_subschemeMap g (hE.isEffectiveCartier.comap g)

end IsExceptionalCurveOfFirstKind

/-- Being an exceptional curve of the first kind is invariant under isomorphisms of schemes. -/
@[simp]
theorem isExceptionalCurveOfFirstKind_comap_iff_of_isIso {Y : Scheme.{u}} {I : X.IdealSheafData}
    (g : Y ⟶ X) [IsIso g] :
    (I.comap g).IsExceptionalCurveOfFirstKind ↔ I.IsExceptionalCurveOfFirstKind := by
  refine ⟨fun hE ↦ ?_, fun hE ↦ hE.comap_of_isIso g⟩
  simpa only [← comap_comp, IsIso.inv_hom_id, comap_id] using hE.comap_of_isIso (inv g)

/-- The empty closed subscheme is not an exceptional curve of the first kind: the unit ideal
sheaf {lean}`(⊤ : X.IdealSheafData)` cuts out the empty subscheme. -/
@[simp]
theorem not_isExceptionalCurveOfFirstKind_top :
    ¬ (⊤ : X.IdealSheafData).IsExceptionalCurveOfFirstKind := fun hE ↦
  have := hE.isIntegral_subscheme
  IsEmpty.false (α := (⊤ : X.IdealSheafData).subscheme) (Classical.arbitrary _)

end AlgebraicGeometry.Scheme.IdealSheafData
