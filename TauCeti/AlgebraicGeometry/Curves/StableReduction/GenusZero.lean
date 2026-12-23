/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
import scripts.DocRoles

set_option doc.verso true

/-!
# Nodal reduction of curves of genus zero

Let $`R` be a discrete valuation ring with fraction field $`K`. The projective line
$`\mathbb{P}^1_R` is a smooth proper model over $`R` of the projective line $`\mathbb{P}^1_K`
({name}`TauCeti.Model.projectiveLine`). Consequently $`\mathbb{P}^1_K` has nodal reduction, indeed
good reduction, over $`R`.

A regular proper curve of genus zero over $`K` with a divisor of degree one, for instance with a
$`K`-rational point, and with $`K` integrally closed in its function field, is isomorphic to
$`\mathbb{P}^1_K`
({name}`AlgebraicGeometry.Scheme.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one`).
Since nodal reduction only depends on the curve up to isomorphism over $`K`, every such curve has
nodal reduction over $`R`, without any extension of $`R`. This is the case of a curve of genus zero
whose generic fibre already has a divisor of degree one.

In general a smooth proper geometrically integral curve $`C` of genus zero over $`K` acquires a
rational point only after a finite separable extension of $`K`, and one of degree at most two
suffices: $`C` has a closed point $`x` whose residue field $`\kappa(x)` is separable of degree at
most two over $`K`, and $`C` becomes $`\mathbb{P}^1` over every extension of $`K` receiving a
$`K`-embedding of $`\kappa(x)`
({name}`AlgebraicGeometry.Scheme.exists_iso_projectiveLine_of_isPullback_of_genus_eq_zero`). For
every place of such an extension above the closed point of $`R`, with local ring $`R'`, the base
change of $`C` therefore has the smooth proper model $`\mathbb{P}^1_{R'}`. This gives nodal
reduction simultaneously at all places above $`R` of the single extension $`\kappa(x)`, and of every
further finite separable extension.

## Main results

* {forward}`TauCeti.HasNodalReduction.projectiveLine`: $`\mathbb{P}^1_K` has nodal reduction over
  $`R`.
* {forward}`TauCeti.HasNodalReduction.of_genus_eq_zero_of_divisor_degree_eq_one`: a regular proper
  curve of genus zero over $`K` with a divisor of degree one has nodal reduction over $`R`.
* {forward (full := TauCeti.HasNodalReduction.exists_finrank_residueField_le_two_and_forall_iso_projectiveLine_of_genus_eq_zero)}`exists_finrank_residueField_le_two_and_forall_iso_projectiveLine_of_genus_eq_zero`,
  in the namespace {name}`TauCeti.HasNodalReduction`: a smooth proper geometrically integral curve
  of genus zero over $`K` has a closed point with residue field separable of degree at most two over
  $`K`, such that the curve becomes $`\mathbb{P}^1` and has nodal reduction at every chosen place of
  every finite separable extension of $`K` into which that residue field embeds.
* {forward}`TauCeti.HasNodalReduction.exists_finrank_le_two_and_iso_projectiveLine_of_genus_eq_zero`:
  a smooth proper geometrically integral curve of genus zero over $`K` becomes $`\mathbb{P}^1` and
  has nodal reduction after a finite separable extension of $`K` of degree at most two, with a
  chosen place above the closed point of $`R`. Both conclusions use the same extension.

## References

* [The Stacks Project, Chapter 55, Semistable Reduction](https://stacks.math.columbia.edu/tag/0C2P)
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Oxford University Press, 2002,
  Section 10.1: models of curves.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Module (finrank)

namespace TauCeti

universe u

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

namespace HasNodalReduction

/-- *The projective line has nodal reduction*: $`\mathbb{P}^1_R` is a smooth proper model of
$`\mathbb{P}^1_K`. -/
theorem projectiveLine :
    HasNodalReduction R K (AlgebraicGeometry.projectiveLine K)
      (AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) :=
  of_smooth_model (Model.projectiveLine R K) (Model.isProper_projectiveLine R K)

variable {R K}

/-- *A curve of genus zero with a divisor of degree one has nodal reduction.* Let {lean}`C` be a
regular proper curve over the fraction field {lean}`K` of a discrete valuation ring {lean}`R`, with
{lean}`K` integrally closed in $`K(C)`. If $`\dim_K H^1(C, \mathcal{O}_C) = 0` and some divisor on
{lean}`C` has degree one, then {lean}`C` has a proper at-worst-nodal model over {lean}`R`; indeed
$`C \cong \mathbb{P}^1_K`, which has the smooth proper model $`\mathbb{P}^1_R`. -/
theorem of_genus_eq_zero_of_divisor_degree_eq_one (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [C.IsCurveOver K]
    [∀ y : AlgebraicGeometry.CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (hk : IsIntegrallyClosedIn K C.functionField)
    (hg : finrank K (AlgebraicGeometry.Scheme.Modules.Cohomology
      (AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) = 0)
    {D : AlgebraicGeometry.SchemeWeilDivisor C}
    (hD : AlgebraicGeometry.SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of K)) D = 1) :
    HasNodalReduction R K C (C ↘ Spec (.of K)) := by
  obtain ⟨e, _⟩ := C.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one hk hg hD
  exact (projectiveLine R K).of_iso
    (Over.isoMk (f := Over.mk (AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)))
      (g := Over.mk (C ↘ Spec (.of K))) e.symm (by simp))

/-- *A smooth curve of genus zero becomes the projective line and has nodal reduction at every place
of one separable extension of degree at most two.* Let {lean}`C` be a smooth proper geometrically
integral curve over the fraction field {lean}`K` of a discrete valuation ring {lean}`R`, with
$`\dim_K H^1(C, \mathcal{O}_C) = 0`. Then {lean}`C` has a closed point $`x` whose residue field
$`\kappa(x)` is a separable extension of {lean}`K` of degree at most two, such that for every finite
separable extension $`K'` of {lean}`K` admitting a {lean}`K`-embedding $`\kappa(x) \to K'` and every
place of $`K'` above the closed point of {lean}`R`, with local ring $`R'`, the curve $`C_{K'}` has a
proper at-worst-nodal model over $`R'`; indeed $`C_{K'} \cong \mathbb{P}^1_{K'}`, which has the
smooth proper model $`\mathbb{P}^1_{R'}`.

In particular $`C_{\kappa(x)}` has nodal reduction at every place of $`\kappa(x)` above the closed
point of {lean}`R`, and keeps it after every further finite separable extension of $`\kappa(x)`. -/
theorem exists_finrank_residueField_le_two_and_forall_iso_projectiveLine_of_genus_eq_zero
    (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [GeometricallyIntegral (C ↘ Spec (.of K))]
    (hg : finrank K (AlgebraicGeometry.Scheme.Modules.Cohomology
      (AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) = 0) :
    ∃ x : C, FiniteDimensional K (C.residueField x) ∧ finrank K (C.residueField x) ≤ 2 ∧
      Algebra.IsSeparable K (C.residueField x) ∧
      ∀ E : FiniteDVRExtension R K, (C.residueField x →ₐ[K] E.extensionField) →
        Nonempty (genericFiber K E.extensionField (C ↘ Spec (.of K)) ≅
          Over.mk (AlgebraicGeometry.projectiveLine E.extensionField ↘
            Spec (.of E.extensionField))) ∧
        HasNodalReduction E.localRing E.extensionField
          (genericFiber K E.extensionField (C ↘ Spec (.of K))).left
          (genericFiber K E.extensionField (C ↘ Spec (.of K))).hom := by
  obtain ⟨x, hfin, hx, hsep⟩ :=
    C.exists_finrank_residueField_le_two_and_isSeparable_of_genus_eq_zero hg
  refine ⟨x, hfin, hx, hsep, fun E φ ↦ ?_⟩
  let _ : (genericFiber K E.extensionField (C ↘ Spec (.of K))).left.Over
      (Spec (.of E.extensionField)) := ⟨(genericFiber K E.extensionField (C ↘ Spec (.of K))).hom⟩
  obtain ⟨f, hf⟩ := C.exists_iso_projectiveLine_of_isPullback_of_genus_eq_zero
    (isPullback_genericFiber K E.extensionField (C ↘ Spec (.of K))) hg x φ
  let e : genericFiber K E.extensionField (C ↘ Spec (.of K)) ≅
      Over.mk (AlgebraicGeometry.projectiveLine E.extensionField ↘ Spec (.of E.extensionField)) :=
    Over.isoMk f hf.comp_over
  exact ⟨⟨e⟩, (projectiveLine E.localRing E.extensionField).of_iso e.symm⟩

/-- *A smooth curve of genus zero becomes the projective line and has nodal reduction after a
separable extension of degree at most two.* Let {lean}`C` be a smooth proper geometrically integral
curve over the fraction field {lean}`K` of a discrete valuation ring {lean}`R`, with
$`\dim_K H^1(C, \mathcal{O}_C) = 0`. Then there is a finite separable extension $`K'` of {lean}`K`
of degree at most two, with a chosen place above the closed point of {lean}`R` and local ring $`R'`,
such that $`C_{K'}` has a proper at-worst-nodal model over $`R'`; indeed
$`C_{K'} \cong \mathbb{P}^1_{K'}`, which has the smooth proper model $`\mathbb{P}^1_{R'}`. -/
theorem exists_finrank_le_two_and_iso_projectiveLine_of_genus_eq_zero (C : Scheme.{u})
    [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    (hg : finrank K (AlgebraicGeometry.Scheme.Modules.Cohomology
      (AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) = 0) :
    ∃ E : FiniteDVRExtension R K, finrank K E.extensionField ≤ 2 ∧
      Nonempty (genericFiber K E.extensionField (C ↘ Spec (.of K)) ≅
        Over.mk (AlgebraicGeometry.projectiveLine E.extensionField ↘
          Spec (.of E.extensionField))) ∧
      HasNodalReduction E.localRing E.extensionField
        (genericFiber K E.extensionField (C ↘ Spec (.of K))).left
        (genericFiber K E.extensionField (C ↘ Spec (.of K))).hom := by
  obtain ⟨x, _, hx, _, h⟩ :=
    exists_finrank_residueField_le_two_and_forall_iso_projectiveLine_of_genus_eq_zero (R := R) C hg
  obtain ⟨E, ⟨e⟩⟩ := FiniteDVRExtension.exists_algEquiv_extensionField R K (C.residueField x)
  exact ⟨E, e.toLinearEquiv.finrank_eq ▸ hx, h E e.symm.toAlgHom⟩

end HasNodalReduction

end TauCeti
