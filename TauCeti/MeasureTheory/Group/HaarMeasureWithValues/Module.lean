/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The module of Haar measures with values in a ring

Let $`G` be a topological group and $`A` a semiring. The $`A`-valued Haar measures on $`G`
({name}`TauCeti.HaarMeasureWithValues` applied to $`A` and $`G`) add and rescale volume by volume,
so they form an $`A`-module $`\operatorname{Haar}(G, A)`
({name}`TauCeti.HaarMeasureWithValues.instModule`). When $`G` has a compact open subgroup $`U_0` of
pro-order invertible in $`A`, a Haar measure is determined by its
volume of $`U_0`, and every value is attained, by a multiple of the measure normalised on $`U_0`. So
$`\operatorname{Haar}(G, A)` is free of rank one, with basis the normalised measure.

Right translation $`(g \cdot \mu)(K) = \mu(K g)` carries left-invariant volumes to left-invariant
volumes, because left and right translations of compact open sets commute. For values in any
$`R`-module $`M`, it makes $`\operatorname{Haar}(G, M)` an $`R`-linear representation of $`G`
({forward}`TauCeti.HaarMeasureWithValues.rightTranslation`). As $`\operatorname{Haar}(G, A)` is free
of rank one, $`G` acts through a character $`\chi_G`, a monoid homomorphism from $`G` to the units
$`A^\times` ({forward}`TauCeti.HaarMeasureWithValues.rightTranslationCharacter`): $`\chi_G(g)` is
the normalised volume of $`U_0 g`, that is of the conjugate $`g^{-1} U_0 g`, and equals
$`[g^{-1} U_0 g : g^{-1} U_0 g \cap U_0]` times the inverse of $`[U_0 : g^{-1} U_0 g \cap U_0]`. So
$`\chi_G` is the inverse of the modular character of $`G`, and it is trivial on $`U_0`.

The module $`\operatorname{Haar}(G, A)` and its dual are the coefficients through which Haar
measures enter the exceptional operations on the classifying stack of a locally profinite group: the
exceptional pullback of the coefficient ring along the point of the classifying stack is
$`\operatorname{Haar}(G, A)` with this action of $`G`.

## Main definitions

* {forward}`TauCeti.HaarMeasureWithValues.volumeEquiv`: for a compact open subgroup $`U_0` of
  invertible pro-order, the isomorphism $`\operatorname{Haar}(G, A) \simeq A`,
  $`\mu \mapsto \mu(U_0)`.
* {forward}`TauCeti.HaarMeasureWithValues.basisNormalized`: the basis of
  $`\operatorname{Haar}(G, A)` consisting of the normalised measure.
* {forward}`TauCeti.HaarMeasureWithValues.rightTranslation`: the representation
  $`(g \cdot \mu)(K) = \mu(K g)` of $`G` on $`\operatorname{Haar}(G, M)` for any $`R`-module $`M`.
* {forward}`TauCeti.HaarMeasureWithValues.rightTranslationCharacter`: the character $`\chi_G` by
  which $`G` acts on $`\operatorname{Haar}(G, A)`.

## Main results

* {forward}`TauCeti.HaarMeasureWithValues.free_of_hasUnitProOrder`,
  {forward}`TauCeti.HaarMeasureWithValues.finrank_eq_one`: $`\operatorname{Haar}(G, A)` is free of
  rank one.
* {forward}`TauCeti.HaarMeasureWithValues.rightTranslation_apply_eq_smul`: right translation by $`g`
  multiplies every Haar measure by $`\chi_G(g)`.
* {forward}`TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq`: $`\chi_G` does not depend
  on $`U_0`.
* {forward}`TauCeti.HaarMeasureWithValues.coe_rightTranslationCharacter_apply_eq_relIndex`: the
  index formula for $`\chi_G(g)`.

## References

* D. Hansen, T. Kaletha, J. Weinstein, _On the Kottwitz conjecture for local shtuka spaces_,
  Forum Math. Pi 10 (2022), Examples 4.2.2 and 4.2.4, for the module of Haar measures with its
  right translation action as the exceptional pullback along the point of a classifying stack.
* C. J. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, §3.1, for Haar
  measures on locally profinite groups and their uniqueness.
-/

public section

open TopologicalSpace MulOpposite
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {R A G : Type*} [Group G] [TopologicalSpace G]

/-! ### Free of rank one -/

section Free

variable [IsTopologicalGroup G] [Semiring A] {U₀ : OpenSubgroup G}

variable (A) in
/-- For a compact open subgroup {lean}`U₀` of pro-order invertible in {lean}`A`, the isomorphism
$`\operatorname{Haar}(G, A) \simeq A` sending a Haar measure to its volume of {lean}`U₀`. Its
inverse sends $`a` to $`a` times the measure normalised on {lean}`U₀`. -/
noncomputable def volumeEquiv (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) :
    HaarMeasureWithValues A G ≃ₗ[A] A where
  toFun μ := μ (U₀.toCompactOpens hU₀)
  map_add' _ _ := by simp [CompactOpensAddContent.add_apply]
  map_smul' _ _ := by simp [CompactOpensAddContent.smul_apply]
  invFun a := a • normalized A U₀ hU₀ h
  left_inv μ := ext_of_apply_toCompactOpens_eq hU₀ h <| by simp [mul_one]
  right_inv a := by simp

variable (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

@[simp]
theorem volumeEquiv_apply (μ : HaarMeasureWithValues A G) :
    volumeEquiv A hU₀ h μ = μ (U₀.toCompactOpens hU₀) :=
  (rfl)

@[simp]
theorem volumeEquiv_symm_apply (a : A) :
    (volumeEquiv A hU₀ h).symm a = a • normalized A U₀ hU₀ h :=
  (rfl)

/-- Every {lean}`A`-valued Haar measure is its volume of {lean}`U₀` times the measure normalised on
{lean}`U₀`. -/
theorem eq_smul_normalized (μ : HaarMeasureWithValues A G) :
    μ = μ (U₀.toCompactOpens hU₀) • normalized A U₀ hU₀ h :=
  ((volumeEquiv A hU₀ h).symm_apply_apply μ).symm

variable (A) in
/-- The basis of the module of {lean}`A`-valued Haar measures consisting of the measure normalised
on a compact open subgroup {lean}`U₀` of invertible pro-order. -/
noncomputable def basisNormalized (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) :
    Module.Basis Unit A (HaarMeasureWithValues A G) :=
  (Module.Basis.singleton Unit A).map (volumeEquiv A hU₀ h).symm

@[simp]
theorem basisNormalized_apply (i : Unit) : basisNormalized A hU₀ h i = normalized A U₀ hU₀ h := by
  simp [basisNormalized]

/-- The coordinate of a Haar measure in the basis {name}`basisNormalized` is its volume of
{lean}`U₀`. -/
@[simp]
theorem basisNormalized_repr_apply (μ : HaarMeasureWithValues A G) (i : Unit) :
    (basisNormalized A hU₀ h).repr μ i = μ (U₀.toCompactOpens hU₀) := by
  simp [basisNormalized]

include hU₀ h in
/-- The module of {lean}`A`-valued Haar measures is free when {lean}`G` has a compact open subgroup
of pro-order invertible in {lean}`A`. -/
theorem free_of_hasUnitProOrder : Module.Free A (HaarMeasureWithValues A G) :=
  .of_basis (basisNormalized A hU₀ h)

include hU₀ h in
/-- The module of {lean}`A`-valued Haar measures has rank one when {lean}`G` has a compact open
subgroup of pro-order invertible in {lean}`A`. -/
theorem finrank_eq_one [StrongRankCondition A] :
    Module.finrank A (HaarMeasureWithValues A G) = 1 := by
  rw [Module.finrank_eq_card_basis (basisNormalized A hU₀ h), Fintype.card_unit]

end Free

/-! ### Right translation -/

section RightTranslation

variable [SeparatelyContinuousMul G]

/-- The right translate $`K \mapsto \mu(K g)` of a Haar measure {lean}`μ`, again left invariant
since left and right translations commute. -/
private def rightTranslate [AddCommMonoid A] (g : G) (μ : HaarMeasureWithValues A G) :
    HaarMeasureWithValues A G where
  toFun K := μ (op g • K)
  map_bot' := by rw [CompactOpens.smul_bot, μ.apply_bot]
  map_sup' K L hKL := by
    rw [CompactOpens.smul_sup, μ.apply_sup]
    simpa [CompactOpens.coe_smul, Set.disjoint_smul_set] using hKL
  map_smul' h K := by rw [smul_comm, apply_smul]

private theorem rightTranslate_apply [AddCommMonoid A] (g : G) (μ : HaarMeasureWithValues A G)
    (K : CompactOpens G) : rightTranslate g μ K = μ (op g • K) :=
  (rfl)

variable [Semiring R] [AddCommMonoid A] [Module R A]

variable (R A G) in
/-- *Right translation* of Haar measures, $`(g \cdot \mu)(K) = \mu(K g)`: a representation of
{lean}`G` on the {lean}`R`-module of {lean}`A`-valued Haar measures, for any {lean}`R`-module
{lean}`A`. -/
noncomputable def rightTranslation : Representation R G (HaarMeasureWithValues A G) where
  toFun g :=
    { toFun := rightTranslate g
      map_add' _ _ := ext fun _ ↦ by simp [rightTranslate_apply]
      map_smul' _ _ := ext fun _ ↦ by simp [rightTranslate_apply] }
  map_one' := LinearMap.ext fun μ ↦ ext fun K ↦ by simp [rightTranslate_apply]
  map_mul' g h := LinearMap.ext fun μ ↦ ext fun K ↦ by simp [rightTranslate_apply, mul_smul]

@[simp]
theorem rightTranslation_apply_apply (g : G) (μ : HaarMeasureWithValues A G) (K : CompactOpens G) :
    rightTranslation R A G g μ K = μ (op g • K) :=
  (rfl)

end RightTranslation

/-! ### The character of right translation -/

section Character

variable [IsTopologicalGroup G] [Semiring A] {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- Right translation by {lean}`g` multiplies every Haar measure by the normalised volume of
$`U_0 g`. -/
private theorem rightTranslation_eq_normalized_smul (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation A A G g μ = normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀) • μ :=
  ext_of_apply_toCompactOpens_eq hU₀ h <| by
    rw [rightTranslation_apply_apply, toCompactOpensAddContent_smul,
      CompactOpensAddContent.smul_apply, smul_eq_mul, μ.apply_eq_normalized_mul hU₀ h]

variable (A) in
/-- The *character of right translation* $`\chi_G`, a monoid homomorphism from $`G` to the units
$`A^\times`: right translation by $`g` multiplies every {lean}`A`-valued Haar measure by
$`\chi_G(g)` ({forward}`rightTranslation_apply_eq_smul`). It is computed as the volume of $`U_0 g`
for the measure normalised on a compact open subgroup {lean}`U₀` of invertible pro-order, and does
not depend on that choice ({forward}`rightTranslationCharacter_eq`). -/
noncomputable def rightTranslationCharacter : G →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun g := normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀)
      map_one' := by simp
      map_mul' g g' := by
        have key := congr($(rightTranslation_eq_normalized_smul hU₀ h (g * g')
          (normalized A U₀ hU₀ h)) (U₀.toCompactOpens hU₀))
        rw [map_mul, mul_apply_eq_comp, rightTranslation_eq_normalized_smul hU₀ h g,
          rightTranslation_eq_normalized_smul hU₀ h g'] at key
        simpa using key.symm }

@[simp]
theorem coe_rightTranslationCharacter_apply (g : G) :
    (rightTranslationCharacter A hU₀ h g : A) =
      normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀) :=
  (rfl)

/-- *Right translation acts through a character*: $`(g \cdot \mu)(K) = \mu(K g)` defines the Haar
measure $`\chi_G(g) \cdot \mu`. -/
theorem rightTranslation_apply_eq_smul (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation A A G g μ = (rightTranslationCharacter A hU₀ h g : A) • μ :=
  rightTranslation_eq_normalized_smul hU₀ h g μ

/-- The character of right translation does not depend on the compact open subgroup of invertible
pro-order used to compute it. -/
theorem rightTranslationCharacter_eq {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G))
    (h₁ : HasUnitProOrder A U₁) :
    rightTranslationCharacter A hU₀ h = rightTranslationCharacter A hU₁ h₁ := by
  ext g
  have key := congr($(rightTranslation_apply_eq_smul hU₀ h g (normalized A U₁ hU₁ h₁))
    (U₁.toCompactOpens hU₁))
  rw [rightTranslation_apply_eq_smul hU₁ h₁ g] at key
  simpa using key.symm

/-- Right translation by an element of {lean}`U₀` fixes every Haar measure. -/
theorem rightTranslationCharacter_apply_of_mem {g : G} (hg : g ∈ U₀) :
    rightTranslationCharacter A hU₀ h g = 1 := by
  have : op g • U₀.toCompactOpens hU₀ = U₀.toCompactOpens hU₀ :=
    CompactOpens.ext (by simpa using op_smul_coe_set hg)
  ext
  simp [this]

/-- *Index formula for the character of right translation.* For the conjugate $`U = g^{-1} U_0 g`,
$`\chi_G(g) = [U : U \cap U_0] \cdot [U_0 : U \cap U_0]^{-1}`, the inverse of the modular character
$`[g U_0 g^{-1} : g U_0 g^{-1} \cap U_0] \cdot [U_0 : g U_0 g^{-1} \cap U_0]^{-1}` at {lean}`g`. -/
theorem coe_rightTranslationCharacter_apply_eq_relIndex (g : G) :
    (rightTranslationCharacter A hU₀ h g : A) =
      ((U₀ : Subgroup G).relIndex (ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)) : A) *
        Ring.inverse
          ((ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)).relIndex (U₀ : Subgroup G) : A) := by
  -- The coset `U₀ g` is the left translate `g • V` of the conjugate `V = g⁻¹ U₀ g`.
  set V : Subgroup G := ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)
  have hVo : IsOpen (V : Set G) := by
    rw [Subgroup.coe_pointwise_smul]
    exact U₀.isOpen.smul _
  have hVc : IsCompact (V : Set G) := by
    rw [Subgroup.coe_pointwise_smul]
    exact hU₀.smul _
  let U : OpenSubgroup G := ⟨V, hVo⟩
  have hcoset : op g • U₀.toCompactOpens hU₀ = g • U.toCompactOpens hVc := by
    refine CompactOpens.ext (Set.ext fun x ↦ ?_)
    simp only [CompactOpens.coe_smul, OpenSubgroup.coe_toCompactOpens,
      Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]
    -- Membership in `U` is membership in the conjugate subgroup `V`.
    refine Iff.trans ?_ (Subgroup.mem_pointwise_smul_iff_inv_smul_mem
      (a := ConjAct.toConjAct g⁻¹) (S := (U₀ : Subgroup G)) (x := g⁻¹ • x)).symm
    simp [ConjAct.smul_def, mul_assoc]
  rw [coe_rightTranslationCharacter_apply, hcoset, apply_smul,
    normalized_apply_toCompactOpens]

end Character

end TauCeti.HaarMeasureWithValues
