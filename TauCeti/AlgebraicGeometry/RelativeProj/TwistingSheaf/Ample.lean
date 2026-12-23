/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative ampleness of the twisting sheaves of a relative $`\operatorname{Proj}`

Let $`A` be a graded algebra on a scheme $`X` with quasi-coherent homogeneous components, and let
$`p : \operatorname{Proj}_X(A) \longrightarrow X` be its relative $`\operatorname{Proj}`. When the
standard opens of the degree-one elements cover every chart of $`\operatorname{Proj}_X(A)`, for
instance when $`A` is generated in degree one, the twisting sheaves $`\mathcal{O}(n)` are
invertible, and this file proves that every positive twist $`\mathcal{O}(n)` is relatively ample for
$`p` exactly when $`p` is quasi-compact
({forward}`CategoryTheory.CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff_of_iSup_eq_top`,
and {forward}`CategoryTheory.CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff` for $`A`
generated in degree one). Quasi-compactness is necessary because a morphism carrying a relatively
ample line bundle is quasi-compact. In particular $`\mathcal{O}(1)` is relatively ample when
moreover $`A_1` is of finite type
({forward (full := CategoryTheory.CommMon.isRelativelyAmple_relativeProjTwistingSheaf_of_isGeneratedInDegreeOne_of_isFiniteType)}`isRelativelyAmple_relativeProjTwistingSheaf_of_isGeneratedInDegreeOne_of_isFiniteType`).

This is the positivity of the tautological line bundle $`\mathcal{O}(1)` of a relative
$`\operatorname{Proj}`. It is the source of the relatively ample line bundles on closed subschemes
of relative $`\operatorname{Proj}`s, and the polarization carried by a scheme recovered as the
relative $`\operatorname{Proj}` of a graded section algebra.

## Main results

* {forward}`CategoryTheory.CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff_of_iSup_eq_top`:
  if the degree-one standard opens cover every chart, a positive twist $`\mathcal{O}(n)` is
  relatively ample exactly when $`p` is quasi-compact.
* {forward}`CategoryTheory.CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff`: for $`A`
  generated in degree one and $`n > 0`, $`\mathcal{O}(n)` is relatively ample exactly when $`p` is
  quasi-compact.
* {forward (full := CategoryTheory.CommMon.isRelativelyAmple_relativeProjTwistingSheaf_of_isGeneratedInDegreeOne_of_isFiniteType)}`isRelativelyAmple_relativeProjTwistingSheaf_of_isGeneratedInDegreeOne_of_isFiniteType`:
  for $`A` generated in degree one with $`A_1` of finite type, every positive twist is relatively
  ample.

## References

* The Stacks Project, _Morphisms of Schemes_, Section _Relatively ample sheaves_.
* A. Grothendieck, _EGA II_, Section 4.6.
-/

public section

open CategoryTheory DirectSum

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- *Positive twists of a relative {name}`Proj` are relatively ample exactly when it is
quasi-compact over the base.* If, over every affine open $`U` of {name}`X`, the standard opens
$`D_+(f)` of the elements $`f` of degree one cover the chart
$`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U))`, then for $`n > 0` the twisting sheaf
$`\mathcal{O}(n)` is relatively ample for the structure morphism
$`\operatorname{Proj}_X(A) \longrightarrow X` if and only if this morphism is quasi-compact. -/
theorem isRelativelyAmple_relativeProjTwistingSheaf_iff_of_iSup_eq_top
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.mk ⟨A.relativeProjTwistingSheaf n,
        A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h n⟩).IsRelativelyAmple
        A.relativeProjToBase ↔
      QuasiCompact A.relativeProjToBase := by
  refine ⟨LineBundleClass.IsRelativelyAmple.quasiCompact, fun _ ↦ ⟨fun V hV ↦ ?_⟩⟩
  lift n to ℕ using hn.le
  let U : X.AffineZariskiSite := ⟨V, hV⟩
  let 𝒜 := A.gradedSectionsGrading V
  have hcover := h V hV
  -- the chart over `U` is an open immersion onto the preimage of `U`
  have hrange : Set.range (A.relativeProjCover.f U) =
      Set.range (A.relativeProjToBase ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι, A.relativeProjToBase_preimage U, Scheme.Hom.coe_opensRange]
  let e := IsOpenImmersion.isoOfRangeEq _ _ hrange
  have : CompactSpace (A.relativeProjToBase ⁻¹ᵁ V) := isCompact_iff_compactSpace.mp
    (quasiCompact_iff_forall_isAffineOpen.mp inferInstance V hV)
  have : CompactSpace (Proj 𝒜) := (Scheme.homeoOfIso e.symm).compactSpace
  rw [← LineBundleClass.isAmple_pullback_iff_of_isIso e.hom, LineBundleClass.pullback_comp,
    IsOpenImmersion.isoOfRangeEq_hom_fac,
    A.pullback_relativeProjCover_f_mk_relativeProjTwistingSheaf U n _
      (Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun f : 𝒜 1 ↦ (f : ⨁ n, Γ(A.X n, V)))
        (fun f ↦ f.property) hcover n)]
  exact Proj.isAmple_twistingSheaf (fun f : 𝒜 1 ↦ (f : ⨁ n, Γ(A.X n, V))) (fun f ↦ f.property)
    hcover (by exact_mod_cast hn)

/-- *For an algebra generated in degree one, the positive twists of its relative {name}`Proj` are
relatively ample exactly when the relative {name}`Proj` is quasi-compact over the base.* If
{lean}`A` is generated in degree one and $`n > 0`, then the twisting sheaf $`\mathcal{O}(n)` is
relatively ample for the structure morphism $`\operatorname{Proj}_X(A) \longrightarrow X` if and
only if this morphism is quasi-compact. -/
theorem isRelativelyAmple_relativeProjTwistingSheaf_iff (h : A.IsGeneratedInDegreeOne)
    {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.mk ⟨A.relativeProjTwistingSheaf n,
        A.isInvertible_relativeProjTwistingSheaf h n⟩).IsRelativelyAmple A.relativeProjToBase ↔
      QuasiCompact A.relativeProjToBase :=
  A.isRelativelyAmple_relativeProjTwistingSheaf_iff_of_iSup_eq_top (fun U hU ↦
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp h U hU))
    hn

/-- *Positive twists are relatively ample on the relative {name}`Proj` of an algebra generated by a
degree-one part of finite type.* If {lean}`A` is generated in degree one and $`A_1` is of finite
type, then every twisting sheaf $`\mathcal{O}(n)` with $`n > 0` is relatively ample for
$`\operatorname{Proj}_X(A) \longrightarrow X`. -/
theorem isRelativelyAmple_relativeProjTwistingSheaf_of_isGeneratedInDegreeOne_of_isFiniteType
    (h : A.IsGeneratedInDegreeOne) [(A.X 1).IsFiniteType] {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.mk ⟨A.relativeProjTwistingSheaf n,
        A.isInvertible_relativeProjTwistingSheaf h n⟩).IsRelativelyAmple A.relativeProjToBase :=
  have := A.isProper_relativeProjToBase_of_isGeneratedInDegreeOne h
  (A.isRelativelyAmple_relativeProjTwistingSheaf_iff h hn).mpr inferInstance

end CategoryTheory.CommMon
