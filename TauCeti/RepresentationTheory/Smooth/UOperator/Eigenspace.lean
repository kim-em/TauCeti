/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.Topology.Algebra.Group.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Preservation of line-stabilizer parahoric eigenspaces by $`U_t`

For $`G = \operatorname{GL}_m(K)` over a valued field $`K` with valuation subring $`\mathcal{O}` and
finite linearly ordered index type $`m` with bottom element $`\bot`, let $`I_1` be the image in
$`\operatorname{GL}_m(K)` of the pro-unipotent (pro-$`p` for a nonarchimedean local field) Iwahori
subgroup $`\operatorname{iwahoriOne}(m, \mathcal{O})`, and let $`P` be the image of the
line-stabilizer parahoric subgroup
$`\operatorname{parahoricSubgroup}(i \mapsto \operatorname{decide}(i = \bot), \operatorname{maximalIdeal}(\mathcal{O}))`.
Applying {name}`Representation.apply_uOperator_of_forall_exists_conj_mem` with
$`t = \operatorname{diagonal}(\operatorname{mulSingle}(\bot, \varpi))` ($`v(\varpi) \le 1` for the
valuation {name}`Valued.v`) and $`c k = \chi (k \bot \bot)` shows that both $`U_t` and the double
coset operator $`[I_1 t I_1]` preserve the $`I_1`-fixed vectors on which $`P` acts through the
$`(\bot, \bot)`-entry.

## Main results

* {forward}`Representation.apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`:
  $`U_t`-invariance of $`I_1`-fixed line-stabilizer parahoric eigenspaces for $`t` the image under
  {name}`Matrix.GeneralLinearGroup.diagonal` of {name}`Pi.mulSingle` at $`\bot` with value
  $`\varpi`.
* {forward}`Representation.apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`:
  corresponding invariance for $`[I_1 t I_1]` (deriving compactness and invertible pro-order of
  $`I_1` from those of $`P`).

## References

* Adapted from the source's lemma on invariance of parahoric eigenspaces in
  [src/Lib/LocalGL/Iwahori/SphericalExponents.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/SphericalExponents.lean)
  of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  generalized from $`\operatorname{GL}_N` over a local field with $`\mathbb{C}`-coefficients and
  uniformizer $`v \varpi = \exp (-1)` to an arbitrary valued field $`K`, coefficient ring $`A`,
  finite linearly ordered index type $`m` with bottom element $`\bot`, and $`\varpi : K^x` with
  $`v(\varpi) \le 1` for the valuation {name}`Valued.v`.
-/

public section

open Matrix

namespace Representation

variable {A K Γ₀ V m : Type*} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module A V] [Fintype m] [LinearOrder m] [OrderBot m]

omit [CommRing A] [AddCommGroup V] [Module A V] in
private theorem exists_mem_iwahoriOne_conj_diagGL_mulSingle_bot_mem_parahoricSubgroup
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {g : GL m K}
    (hg : g ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ∃ u ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)),
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))⁻¹ * (u * g) *
        GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ) ∈
        (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
          (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
          (GeneralLinearGroup.map (algebraMap _ K)) ∧
      χ ((((GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))⁻¹ * (u * g) *
          GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ) : GL m K) : Matrix m m K) ⊥ ⊥) =
        χ (((u * g : GL m K) : Matrix m m K) ⊥ ⊥) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hle : (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K)) ≤
      (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K)) :=
    Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot
  have hϖ' : 𝒪.valuation (ϖ : K) ≤ 1 :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_one_iff_le_one).mp hϖ
  obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨u₀, hu₀, hrow₀⟩ := TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero hg₀
  refine ⟨GeneralLinearGroup.map (algebraMap 𝒪 K) u₀, Subgroup.mem_map_of_mem _ hu₀, ?_, ?_⟩
  · refine 𝒪.conj_diagGL_mulSingle_mem_map_parahoricSubgroup ⊥ hϖ'
      (Subgroup.mul_mem _ (hle (Subgroup.mem_map_of_mem _ hu₀)) hg) fun j hj ↦ ?_
    rw [← map_mul, GeneralLinearGroup.map_apply, hrow₀ j hj, map_zero]
  · simp [TauCeti.diagGL_inv_mul_mul_apply_self]

/-- *Invariance of line-stabilizer parahoric eigenspaces under
$`U_{\operatorname{diag}(\varpi, 1, \ldots, 1)}`.* For a smooth {lean}`A`-linear representation
{lean}`ρ` of $`\operatorname{GL}_m(K)` ({lean}`[IsSmooth ρ]`), let $`I_1` and $`P` be the images in
$`\operatorname{GL}_m(K)` of $`\operatorname{iwahoriOne}(m, \mathcal{O})` and the line-stabilizer
parahoric subgroup
$`\operatorname{parahoricSubgroup}(i \mapsto \operatorname{decide}(i = \bot), \operatorname{maximalIdeal}(\mathcal{O}))`,
both compact (a {name}`CompactSpace` instance on I₁, a {name}`CompactSpace` instance on P) with
invertible pro-order in {lean}`A` ({lean}`hI₁`, {lean}`hP`), and let
$`t = \operatorname{diagonal}(\operatorname{mulSingle}(\bot, \varpi))` with
{lean}`Valued.v (ϖ : K) ≤ 1`. If $`y \in V^{I_1}` satisfies {lean}`ρ k y = χ (k ⊥ ⊥) • y` for all
$`k \in P`, then $`U_t(y)`, i.e. {name}`Representation.uOperator` of {lean}`ρ` applied to I₁,
{lean}`hI₁`, t and y satisfies the same eigenvalue identity for all $`k \in P`.
-/
theorem apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI₁ : TauCeti.HasUnitProOrder A
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (hP : TauCeti.HasUnitProOrder A
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {y : V}
    (hyI₁ : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hyP : ∀ k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      ρ k y = χ ((k : Matrix m m K) ⊥ ⊥) • y)
    {k : GL m K}
    (hk : k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ρ k (ρ.uOperator _ hI₁ (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y) =
      χ ((k : Matrix m m K) ⊥ ⊥) •
        ρ.uOperator _ hI₁ (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y :=
  apply_uOperator_of_forall_exists_conj_mem ρ _ hI₁
    (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot) hP hyI₁ hyP
    (fun _ hg ↦ exists_mem_iwahoriOne_conj_diagGL_mulSingle_bot_mem_parahoricSubgroup hϖ χ hg) hk

/-- *Invariance of line-stabilizer parahoric eigenspaces under
$`[I_1 \operatorname{diag}(\varpi, 1, \ldots, 1) I_1]`.* Under the hypotheses of
{name}`apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`, compactness and invertible
pro-order of $`I_1` follow from a {name}`CompactSpace` instance on P and {lean}`hP` since $`I_1` is
open in $`\operatorname{GL}_m(K)` and contained in $`P`. -/
theorem apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder A
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {y : V}
    (hyI₁ : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hyP : ∀ k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      ρ k y = χ ((k : Matrix m m K) ⊥ ⊥) • y)
    {k : GL m K}
    (hk : k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ρ k (ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y) =
      χ ((k : Matrix m m K) ⊥ ⊥) •
        ρ.doubleCosetOperator
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ : Subgroup (GL m K) :=
    (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let P : Subgroup (GL m K) := (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
    (IsLocalRing.maximalIdeal 𝒪)).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hle : I₁ ≤ P := Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot
  have hopen : IsOpen ((I₁.subgroupOf P : Subgroup P) : Set P) :=
    Subgroup.subgroupOf_isOpen P _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := m))
  have : CompactSpace I₁ := Subgroup.compactSpace_of_le_of_isOpen_subgroupOf hle hopen
  have hI₁ : TauCeti.HasUnitProOrder A I₁ := hP.of_le_of_isOpen_subgroupOf hle hopen
  exact apply_doubleCosetOperator_of_forall_exists_conj_mem ρ I₁ hI₁ hle hP
    (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hyI₁ hyP
    (fun _ hg ↦ exists_mem_iwahoriOne_conj_diagGL_mulSingle_bot_mem_parahoricSubgroup hϖ χ hg) hk

end Representation
