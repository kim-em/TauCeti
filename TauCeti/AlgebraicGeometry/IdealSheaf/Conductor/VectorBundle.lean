/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
public import TauCeti.AlgebraicGeometry.VectorBundle.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector bundles along a finite modification in dimension at most one

Let $`f : Y \longrightarrow X` be a finite scheme-theoretically dominant modification of a
Noetherian scheme $`X` of Krull dimension at most one, for instance the normalization of a curve,
and let $`E` be a vector bundle of constant rank $`r` on $`X`. Tensoring the conductor sequence
$`0 \longrightarrow \mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y \longrightarrow Q \longrightarrow 0`
with $`E` gives the short exact sequence

$`0 \longrightarrow E \longrightarrow E \otimes f_* \mathcal{O}_Y \longrightarrow E \otimes Q \longrightarrow 0`.

Its middle term is $`f_* (f^* E)` by the projection formula, whose cohomology is that of $`f^* E` on
$`Y` because $`f` is affine. Its last term is $`Q^{\oplus r}`, since $`Q` is pushed forward from the
Artinian, hence affine and semilocal, conductor subscheme, on which $`E` is trivial
({name}`AlgebraicGeometry.Scheme.Hom.tensorPushforwardIsoBiproduct`); so $`E \otimes Q` has no
cohomology in positive degrees and its Euler characteristic is $`r \cdot \dim_k \Gamma(Q, \top)`.

This extends the comparison of the structure sheaves in
{module}`TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology` to vector bundles. Over a field
$`k`, if $`X` is locally of finite type over $`k` and $`H^0(Y, f^* E)` and $`H^1(Y, f^* E)` are
finite-dimensional, then $`\chi(Y, f^* E) = \chi(X, E) + r \cdot \dim_k \Gamma(Q, \top)` for the
Euler characteristics truncated at degree $`2`, where, as for the structure sheaf, no vanishing of
$`H^2(X, E)` is needed. Together with
$`\chi(Y, \mathcal{O}_Y) = \chi(X, \mathcal{O}_X) + \dim_k \Gamma(Q, \top)` this shows that the
degree of a vector bundle on a curve is unchanged by pulling back to its normalization.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_iff_of_two_le_of_isModification)}`FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_iff_of_two_le_of_isModification`:
  $`H^n(X, E)` vanishes if and only if $`H^n(Y, f^* E)` does, for every $`n \ge 2`.
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_pullback_eq_add_of_isModification)}`FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_pullback_eq_add_of_isModification`:
  over a field $`k`, if $`X` is locally of finite type over $`k` and $`H^0(Y, f^* E)` and
  $`H^1(Y, f^* E)` are finite-dimensional, then
  $`\chi(Y, f^* E) = \chi(X, E) + r \cdot \dim_k \Gamma(Q, \top)` for the Euler characteristics
  truncated at degree $`2`.

## References

* [Stacks Project, Lemma 33.44.11](https://stacks.math.columbia.edu/tag/0AYZ), the degree of a
  pullback, here for a finite birational morphism.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

variable {X Y : Scheme.{u}} {r : ℕ} (E : FixedRank X r) [IsNoetherian X]
  (hX : topologicalKrullDim X ≤ 1) (f : Y ⟶ X) [IsFinite f] [IsModification f]

/-- Twisting the conductor-cokernel
$`Q = \operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y)` by a vector bundle
{lean}`E` of constant rank {lean}`r` gives $`E \otimes Q \cong Q^{\oplus r}`, as $`Q` is pushed
forward from the Artinian conductor subscheme. -/
private def tensorCokernelIsoBiproduct :
    E.obj.obj ⊗
        (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules) ≅
      ⨁ fun _ : Fin r ↦
        (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules) :=
  have : IsArtinianScheme f.conductor.subscheme := f.isArtinianScheme_conductor_subscheme hX
  whiskerLeftIso E.obj.obj f.cokernelUnitToPushforwardIsoPushforward ≪≫
    f.conductor.subschemeι.tensorPushforwardIsoBiproduct E _ ≪≫
    biproduct.mapIso fun _ ↦ f.cokernelUnitToPushforwardIsoPushforward.symm

include hX in
/-- Twisting the conductor-cokernel
$`Q = \operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y)` by a vector bundle
{lean}`E` keeps its cohomology zero in positive degrees. -/
private theorem subsingleton_cohomology_succ_tensor_cokernel (n : ℕ) :
    Subsingleton (Cohomology (E.obj.obj ⊗
      (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules))
        (n + 1)) := by
  have := f.subsingleton_cohomology_succ_cokernel_unitToPushforwardObjUnit hX n
  -- Any base ring will do for `cohomologyBiproductLinearEquiv`; take the global sections of `X`.
  let : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
  have hsum : Subsingleton (Cohomology (⨁ fun _ : Fin r ↦
      (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules))
        (n + 1)) :=
    (cohomologyBiproductLinearEquiv Γ(X, ⊤) _ (n + 1)).injective.subsingleton
  exact (subsingleton_cohomology_congr (tensorCokernelIsoBiproduct E hX f).symm (n + 1)).mp hsum

variable [IsSchemeTheoreticallyDominant f]

include hX in
/-- *Vanishing of $`H^n` for $`n \ge 2` descends along a finite modification in dimension at most
one.* For a finite scheme-theoretically dominant modification $`f : Y \longrightarrow X` of a
Noetherian scheme of dimension at most one and a vector bundle {lean}`E` of constant rank on
{lean}`X`, $`H^n(X, E)` vanishes if and only if $`H^n(Y, f^* E)` vanishes, for every $`n \ge 2`. -/
theorem subsingleton_cohomology_iff_of_two_le_of_isModification (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Cohomology E.obj.obj n) ↔
      Subsingleton (Cohomology ((pullback f).obj E).obj.obj n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : Mono φ := f.mono_unitToPushforwardObjUnit
  -- Tensoring `0 ⟶ 𝒪_X ⟶ f_* 𝒪_Y ⟶ Q ⟶ 0` with `E` keeps it exact.
  have hS := shortExact_map_tensorLeft E.obj.obj (TauCeti.cokernelSequence_shortExact φ)
  have hQ₁ := subsingleton_cohomology_succ_tensor_cokernel E hX f m
  have hQ₂ := subsingleton_cohomology_succ_tensor_cokernel E hX f (m + 1)
  -- `Hᵐ⁺²(X, E) → Hᵐ⁺²(X, E ⊗ f_* 𝒪_Y)` is bijective, as `E ⊗ Q` has no cohomology in
  -- positive degrees.
  have hbij : Function.Bijective (cohomologyMap (E.obj.obj ◁ φ) (m + 2)) :=
    cohomologyMap_f_bijective hS (m + 1) (m + 2) rfl hQ₁ hQ₂
  -- `E ⊗ 𝒪_X ≅ E`, and `E ⊗ f_* 𝒪_Y ≅ f_* f^* E` has the cohomology of `f^* E`.
  let e₁ := ((cohomologyFunctor X (m + 2)).mapIso (ρ_ E.obj.obj)).addCommGroupIsoToAddEquiv
  let e₂ := ((cohomologyFunctor X (m + 2)).mapIso
      (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E.obj) ≪≫
    f.cohomologyPushforwardIsoOfIsAffineHom _ (m + 2)).addCommGroupIsoToAddEquiv
  rw [pullback_obj_obj]
  exact ((e₁.symm.toEquiv.trans (Equiv.ofBijective _ hbij)).trans e₂.toEquiv).subsingleton_congr

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [f.IsOver (Spec (.of k))]

include hX in
/-- *Euler characteristic of a vector bundle along a finite modification in dimension at most one.*
Let $`f : Y \longrightarrow X` be a finite scheme-theoretically dominant modification over a field
{lean}`k` of a Noetherian scheme {lean}`X` of dimension at most one, locally of finite type over
{lean}`k`, and let {lean}`E` be a vector bundle of constant rank {lean}`r` on {lean}`X` such that
$`H^0(Y, f^* E)` and $`H^1(Y, f^* E)` are finite-dimensional. Then
$`\chi(Y, f^* E) = \chi(X, E) + r \cdot \dim_k \Gamma(Q, \top)` for the Euler characteristics
truncated at degree $`2`, where
$`Q = \operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y)`. No vanishing of
$`H^2(X, E)` is assumed. For $`E = \mathcal{O}_X` this is
{name}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_trivial_eq_add_of_isModification`. -/
theorem eulerCharBelow_pullback_eq_add_of_isModification
    [FiniteDimensional k (Cohomology ((pullback f).obj E).obj.obj 0)]
    [FiniteDimensional k (Cohomology ((pullback f).obj E).obj.obj 1)] :
    eulerCharBelow k Y ((pullback f).obj E).obj.obj 2 =
      eulerCharBelow k X E.obj.obj 2 +
        r * (Module.finrank k
          Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules),
            ⊤) : ℤ) := by
  let Q : X.Modules := cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  let φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : Mono φ := f.mono_unitToPushforwardObjUnit
  let S := (ShortComplex.cokernelSequence (C := X.Modules) φ).map (tensorLeft E.obj.obj)
  have hS : S.ShortExact :=
    shortExact_map_tensorLeft E.obj.obj (TauCeti.cokernelSequence_shortExact φ)
  -- The middle term `E ⊗ f_* 𝒪_Y ≅ f_* f^* E` has the cohomology of `f^* E` on `Y`.
  let e₂ := FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E.obj
  let eY (i : ℕ) : Cohomology (E.obj.obj ⊗ (pushforward f).obj (𝟙_ Y.Modules)) i ≃ₗ[k]
      Cohomology ((pullback f).obj E).obj.obj i :=
    ((cohomologyBaseLinearEquivOfIso k e₂ i).trans
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k _ i)).trans
      (cohomologyBaseLinearEquivOfIso k (eqToIso (congrArg (·.obj) (pullback_obj_obj f E))) i).symm
  have hY : eulerCharBelow k Y ((pullback f).obj E).obj.obj 2 =
      eulerCharBelow k X (E.obj.obj ⊗ (pushforward f).obj (𝟙_ Y.Modules)) 2 := by
    rw [eulerCharBelow_two, eulerCharBelow_two, (eY 0).finrank_eq, (eY 1).finrank_eq]
  -- The last term `E ⊗ Q ≅ Q^{⊕r}`.
  let e₃ := tensorCokernelIsoBiproduct E hX f
  have hQ : eulerCharBelow k X (E.obj.obj ⊗ Q) 2 =
      r * (Module.finrank k Γ(Q, ⊤) : ℤ) := by
    rw [eulerCharBelow_congr k e₃, eulerCharBelow_biproduct_const, Fintype.card_fin,
      f.eulerCharBelow_cokernel_unitToPushforwardObjUnit k hX 1]
  -- `H¹(X, E)` is finite-dimensional, as it sits between `H⁰(X, E ⊗ Q)` and `H¹(X, f_* f^* E)`.
  have : FiniteDimensional k (Cohomology S.X₃ 0) := by
    have := f.moduleFinite_cohomology_cokernel_unitToPushforwardObjUnit k hX 0
    exact Module.Finite.equiv ((cohomologyBaseLinearEquivOfIso k e₃ 0).trans
      (cohomologyBiproductLinearEquiv k _ 0)).symm
  have : FiniteDimensional k (Cohomology S.X₂ 1) := Module.Finite.equiv (eY 1).symm
  have h₁ : FiniteDimensional k (Cohomology S.X₁ 1) :=
    finite_cohomology_X₁ k X hS 0 1 rfl
  -- The connecting map `H¹(X, E ⊗ Q) → H²(X, E)` cut off by the truncation vanishes.
  have hδ : cohomologyδBaseLinear k X hS 1 2 rfl = 0 := by
    have : Subsingleton (Cohomology S.X₃ 1) := subsingleton_cohomology_succ_tensor_cokernel E hX f 0
    exact LinearMap.ext fun x ↦ by
      rw [show x = 0 from Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  have hadd := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hS 1
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); exact h₁)
    (fun i hi ↦ by interval_cases i <;> exact Module.Finite.equiv (eY _).symm) hδ
  rw [hY, ← hQ, ← eulerCharBelow_congr k (ρ_ E.obj.obj)]
  exact hadd

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

end
