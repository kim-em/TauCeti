/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.StarProjectionAlgebra
public import TauCeti.Analysis.InnerProductSpace.Spectral.CongruenceModule
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence module of a subspace through its canonical augmentation

Let $`\mathfrak{o}` be a commutative ring with fraction field $`\mathbb{C}`, $`V` a complex inner
product space that is also an $`\mathfrak{o}`-module through $`\mathbb{C}`, $`Z \ne 0` a subspace
with orthogonal projection $`pr_Z`, and $`L` a finitely generated $`\mathfrak{o}`-submodule spanning
$`V`. The algebra $`\mathcal{H}_Z` of the maps $`a \cdot pr_Z + b \cdot (1 - pr_Z)` preserving $`L`
and its augmentation $`\operatorname{aug}_Z` ({name}`Submodule.starProjectionAlgebra`,
{name}`Submodule.starProjectionAugmentation`) satisfy the hypotheses of
{name}`AlgHom.quotientTorsionBySetEquiv`: $`\mathcal{H}_Z` is commutative, acts faithfully on $`V`
as a subalgebra of $`\operatorname{End}_{\mathbb{C}}(V)`, the complex span of its action is stable
under adjoints, and the joint eigenspace of $`\operatorname{aug}_Z` is $`Z`. So the quotient of $`L`
by the sum of its elements killed by $`\mathfrak{p} = \ker \operatorname{aug}_Z` and by
$`\operatorname{Ann}(\mathfrak{p})` is isomorphic, through $`pr_Z`, to the congruence module
$`pr_Z(L) / (L \cap Z)` ({forward}`Submodule.starProjectionAugmentationQuotientEquiv`). By
{name}`AlgHom.quotientTorsionBySetEquiv`, every augmentation of a commutative algebra satisfying
those hypotheses with joint eigenspace $`Z` gives a quotient isomorphic to the same module. Tau
Ceti's {name (scope := "TauCeti.RingTheory.CongruenceModule.Basic")}`AlgHom.congruenceModule`, the
Iyengar–Khare–Manning module
$`\operatorname{coker}(L[\mathfrak{p}] \to (L / \mathfrak{p} L)_{\mathrm{tf}})`, is a different
construction and is not compared here.

## Main definitions

* {forward}`Submodule.starProjectionAugmentationQuotientEquiv`: for $`Z \ne 0`, $`\mathfrak{o}` with
  fraction field $`\mathbb{C}` and a finitely generated $`L` spanning the complex space $`V`,
  $`L / (L[\ker \operatorname{aug}_Z] + L[\operatorname{Ann}(\ker \operatorname{aug}_Z)]) \simeq pr_Z(L) / (L \cap Z)`,
  the class of $`y` going to the class of $`pr_Z y`.

## References

The references for the congruence module of a joint eigenspace are in
{module}`TauCeti.Analysis.InnerProductSpace.Spectral.CongruenceModule` and
{module}`TauCeti.LinearAlgebra.Quotient.Idempotent`.
-/

public section

namespace Submodule

variable {𝔬 V : Type*} [CommRing 𝔬] [Algebra 𝔬 ℂ] [IsFractionRing 𝔬 ℂ] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module 𝔬 V] [IsScalarTower 𝔬 ℂ V]
  {Z : Submodule ℂ V} [Z.HasOrthogonalProjection] {L : Submodule 𝔬 V}

/-- For $`Z \ne 0`, {lean}`𝔬` with fraction field $`\mathbb{C}` and a finitely generated {lean}`L`
spanning {lean}`V`, the orthogonal projection $`pr_Z` induces an isomorphism from the quotient of
{lean}`L` by the sum of its elements killed by $`\mathfrak{p} = \ker \operatorname{aug}_Z` and by
$`\operatorname{Ann}(\mathfrak{p})` onto the congruence module $`pr_Z(L) / (L \cap Z)`; the class of
$`y` goes to the class of $`pr_Z y`. It is {name}`AlgHom.quotientTorsionBySetEquiv` for
$`\operatorname{aug}_Z`, followed by the identification of the joint eigenspace of
$`\operatorname{aug}_Z` with {lean}`Z`. -/
noncomputable def starProjectionAugmentationQuotientEquiv (hZ : Z ≠ ⊥) (hfg : L.FG)
    (hL : span ℂ (L : Set V) = ⊤) :
    (L ⧸ (((torsionBySet (Z.starProjectionAlgebra L) V
      (RingHom.ker (Z.starProjectionAugmentation L hZ :
        Z.starProjectionAlgebra L →+* 𝔬))).restrictScalars 𝔬).comap L.subtype ⊔
      ((torsionBySet (Z.starProjectionAlgebra L) V
        ((RingHom.ker (Z.starProjectionAugmentation L hZ :
          Z.starProjectionAlgebra L →+* 𝔬)).annihilator : Set _)).restrictScalars 𝔬).comap
            L.subtype)) ≃ₗ[𝔬]
      L.map ((Z.starProjection : Module.End ℂ V).restrictScalars 𝔬) ⧸
        L.comap (L.map ((Z.starProjection : Module.End ℂ V).restrictScalars 𝔬)).subtype :=
  -- a finitely generated `L` spanning `V` makes `V` finite-dimensional
  haveI : FiniteDimensional ℂ V := Module.finite_def.2 (hL ▸ hfg.span (A := ℂ))
  have hP : (((Z.starProjectionAugmentation L hZ).jointEigenspace ℂ V).starProjection :
      Module.End ℂ V).restrictScalars 𝔬 =
        (Z.starProjection : Module.End ℂ V).restrictScalars 𝔬 := by
    simp only [jointEigenspace_starProjectionAugmentation hZ hfg hL]
  (Z.starProjectionAugmentation L hZ).quotientTorsionBySetEquiv
      adjoint_mem_span_starProjectionAlgebra L ≪≫ₗ
    Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by rw [hP])) (by
      ext x
      simp [map_equiv_eq_comap_symm])

/-- The isomorphism {name}`Submodule.starProjectionAugmentationQuotientEquiv` sends the class of
{lean}`y` to the class of $`pr_Z y`. -/
@[simp]
theorem starProjectionAugmentationQuotientEquiv_mk (hZ : Z ≠ ⊥) (hfg : L.FG)
    (hL : span ℂ (L : Set V) = ⊤) (y : L) :
    starProjectionAugmentationQuotientEquiv hZ hfg hL (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (((Z.starProjection : Module.End ℂ V).restrictScalars
        𝔬).submoduleMap L y) := by
  have : FiniteDimensional ℂ V := Module.finite_def.2 (hL ▸ hfg.span (A := ℂ))
  rw [starProjectionAugmentationQuotientEquiv, LinearEquiv.trans_apply,
    AlgHom.quotientTorsionBySetEquiv_mk, Quotient.equiv_apply, mapQ_apply]
  congr 1
  ext
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply, LinearMap.submoduleMap_coe_apply,
    LinearMap.submoduleMap_coe_apply]
  -- the joint eigenspace of `aug_Z` is `Z`, so the two projections agree
  simp only [jointEigenspace_starProjectionAugmentation hZ hfg hL]

end Submodule
