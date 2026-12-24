/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChange

import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.QuotSMulTop

set_option doc.verso true

/-!
# Completed base change for functor cohomology modulo $`\pi`

Let $`W` be a discrete valuation ring, $`\pi : W` an arbitrary element (not required to be a
uniformiser) for which $`W` is derived $`\pi`-complete, $`S` a flat $`W`-algebra which is derived
$`\operatorname{algebraMap}_{W,S}(\pi)`-complete, and
$`\Phi, \Psi \colon C \to \mathrm{ModuleCat}_w(W)` coefficient functors whose values are
$`\pi`-torsion-free and derived $`\pi`-complete, together with
$`j : S \otimes_{W} \Phi \longrightarrow \Psi`.

If $`N \colon C \to \mathrm{AddCommGrpCat}_w` has flat base change
({name (full := CategoryTheory.Functor.HasFlatBaseChange)}`HasFlatBaseChange`), $`j` carries the
canonical reduction modulo $`\pi` on $`\Psi` back to a reduction modulo $`\pi` on
$`S \otimes_{W} \Phi`, and $`\operatorname{Ext}^n(N, \Phi)` has finite rank over $`W` whenever the
kernel of $`\operatorname{Ext}^n(N, j)` is $`\pi`-divisible, then $`j` induces bijections
$`\operatorname{Ext}^n(N, S \otimes_{W} \Phi) \to \operatorname{Ext}^n(N, \Psi)` in every degree
$`n`.

## Main results

* {forward}`CategoryTheory.Functor.HasFlatBaseChange.isExtComparisonBijective_of_isSMulReductionMod`:
  completed base change — bijectivity of
  $`\operatorname{Ext}^n(N, S \otimes_{W} \Phi) \to \operatorname{Ext}^n(N, \Psi)` from
  bijectivity modulo $`\pi`.

## References

* \[ShortProof\]: grh-lean, https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
  [grh/src/Lib/PadicComparison/Completion.lean][Completion]
  ([New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod][Completion-414]); Apache 2.0,
  Copyright 2026 Anthropic, PBC. Generalized from $`p`-complete torsion-free algebra functors to
  derived $`\pi`-complete, $`\pi`-torsion-free module functors over any discrete valuation ring
  $`W` and arbitrary $`\pi : W` (dropping the uniformiser hypothesis).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Completion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Completion.lean
[Completion-414]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Completion.lean#L414
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory Abelian Limits TauCeti TauCeti.Abelian
open scoped Pointwise TensorProduct

universe t w v u

namespace CategoryTheory.Functor

/-- *Completed base change.* Let {lean}`W` be a discrete valuation ring, $`\pi : W` an element for
which {lean}`W` is derived {lean}`π`-complete, {lean}`S` a flat {lean}`W`-algebra which is derived
{lean}`(algebraMap W S π)`-complete, and $`\Phi, \Psi` : {lean}`C ⥤ ModuleCat W` coefficient
functors whose values are {lean}`π`-torsion-free and derived {lean}`π`-complete. If {lean}`N` has
flat base change, $`j : S \otimes_{W} \Phi \longrightarrow \Psi` pulls back the canonical
mod-{lean}`π` reduction on {lean}`Ψ` to a mod-{lean}`π` reduction on $`S \otimes_{W} \Phi`, and
$`\operatorname{Ext}^n(N, \Phi)` has finite rank over {lean}`W` whenever
$`\ker (\operatorname{Ext}^n(N, j))` is {lean}`π`-divisible, then {lean}`j` induces bijections
$`\operatorname{Ext}^n(N, S \otimes_{W} \Phi) \to \operatorname{Ext}^n(N, \Psi)` in every degree
{lean}`n`. -/
theorem HasFlatBaseChange.isExtComparisonBijective_of_isSMulReductionMod
    {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (Discrete C) AddCommGrpCat.{w}]
    [∀ a b : C, HasCoproductsOfShape (a ⟶ b) AddCommGrpCat.{w}]
    {W S : Type w} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CommRing S] [Algebra W S] [Module.Flat W S] {π : W}
    {N : C ⥤ AddCommGrpCat.{w}} (hN : HasFlatBaseChange.{t} N)
    {Φ Ψ : C ⥤ ModuleCat.{w} W}
    (hW : IsDerivedComplete (Ideal.span {π}) W)
    (hS : IsDerivedComplete (Ideal.span {algebraMap W S π}) S)
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {π}) (Φ.obj A))
    (hΨ : ∀ A : C, IsDerivedComplete (Ideal.span {π}) (Ψ.obj A))
    (hregΦ : ∀ A : C, IsSMulRegular (Φ.obj A) π)
    (hregΨ : ∀ A : C, IsSMulRegular (Ψ.obj A) π)
    (j : 𝟭 C ⋙ (Φ ⋙ tensorLeft (ModuleCat.of W S)) ⟶ Ψ)
    (hrank : ∀ n : ℕ, IsSMulDivisible π (LinearMap.ker (extComparisonLinearMap j (𝟙 N) n)) →
      Module.rank W (ExtWithAction (moduleScalarAction Φ) N n) < Cardinal.aleph0)
    (hj : ∀ A : C, IsSMulReductionMod π
      (fun x : (Φ ⋙ tensorLeft (ModuleCat.of W S)).obj A ↦
        (π • (⊤ : Submodule W (Ψ.obj A))).mkQ (j.app A x))) :
    IsExtComparisonBijective.{t, t} (𝟭 C) (moduleCoeffMap j) (𝟙 N) := by
  let q : 𝟭 C ⋙ Ψ ⟶ Ψ ⋙ TauCeti.ModuleCat.quotSMulTopFunctor W π :=
    Ψ.whiskerLeft (TauCeti.ModuleCat.quotSMulTopNatTrans W π)
  have h_src : ModShortExact π (moduleCoeffMap (j ≫ q)) :=
    modShortExact_of_isSMulRegular_of_isSMulReductionMod
      (fun A ↦ IsSMulRegular.lTensor S (hregΦ A)) fun A ↦ by
        rw [isSMulReductionMod_iff]
        obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).mp (hj A)
        have hq (x : (Φ ⋙ tensorLeft (ModuleCat.of W S)).obj A) :
            (moduleCoeffMap (j ≫ q)).app A x = (π • (⊤ : Submodule W (Ψ.obj A))).mkQ (j.app A x) :=
          (moduleCoeffMap_app_apply (j ≫ q) A x).trans <|
            TauCeti.ModuleCat.quotSMulTopNatTrans_app_apply W π (Ψ.obj A) (j.app A x)
        refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
        · obtain ⟨x, hx⟩ := hsurj y
          exact ⟨x, (hq x).trans hx⟩
        · dsimp only
          rw [hq y]
          exact hexact y
  have h_tgt : ModShortExact π (moduleCoeffMap q) :=
    modShortExact_of_isSMulRegular_of_isSMulReductionMod hregΨ fun A ↦
      TauCeti.ModuleCat.isSMulReductionMod_quotSMulTopNatTrans_app W π (Ψ.obj A)
  refine IsExtComparisonBijective.of_mod (q := moduleCoeffMap (j ≫ q)) (q' := moduleCoeffMap q)
    (γ := 𝟙 _) h_src h_tgt (by ext A x; simp) (fun n hdiv ↦ ?_)
    (fun n ↦ isDerivedComplete_extWithAction hΨ N n)
    (isExtComparisonBijective_id_of_isIso (𝟙 _) (𝟙 N))
  have hmap : (Ideal.span {π}).map (algebraMap W S) = Ideal.span {algebraMap W S π} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h_ten : IsDerivedComplete (Ideal.span {π})
      (S ⊗[W] ExtWithAction (moduleScalarAction Φ) N n) :=
    IsDerivedComplete.of_map <| hmap.symm ▸
      IsDerivedComplete.baseChange (π := π) hW (isDerivedComplete_extWithAction hΦ N n)
        (hrank n hdiv) S hS
  exact h_ten.of_linearEquiv (LinearEquiv.ofBijective _ (hN.bijective W S Φ n))

end CategoryTheory.Functor
