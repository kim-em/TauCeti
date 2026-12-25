/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary
import Mathlib.GroupTheory.IndexNSmul
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Algebra.Group.AddSubgroup.ToIntSubmodule
import TauCeti.Algebra.Module.Lattice
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.ThetaLatticeIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier inversion for theta functions of a sublattice

Let $`E` be a CM field with CM type $`\Phi` and Weil data $`W = (j, \alpha, \upsilon)`, and let $`n`
be a finite set. In the theta dictionary file, $`\mathfrak{a}_0^n` =
{name}`TauCeti.WeilData.idealLattice` applied to $`W` and $`n` is the lattice of rational vectors
whose finite image $`\alpha^{-1} \gamma` is integral; $`\mathfrak{a}_0^n` is self-dual under the
character pairing $`\psi_0((\alpha^{-1} \gamma)^* (\alpha^{-1} y))`, and for $`\delta \ne 0` the two
scaled lattices $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n` and
$`\delta^{-1} \cdot \mathfrak{a}_0^n` are mutual annihilators
({name}`TauCeti.WeilData.mem_star_smul_idealLattice_iff`).

Let $`\delta \in E` be integral at every finite place with
$`\delta \cdot \operatorname{star}(\delta) = N \in \mathbb{N}` and set
$`r = \#(\operatorname{InfinitePlace}(E) \times n)`.

* *Sublattice inclusions and product of indices.* Multiplication by any finite-integral $`\delta`
  maps $`\mathfrak{a}_0^n` into itself, giving
  $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n \le \mathfrak{a}_0^n \le \delta^{-1} \cdot \mathfrak{a}_0^n`
  (for $`\delta \ne 0`). Multiplication by $`\delta` carries
  $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n \le \delta^{-1} \cdot \mathfrak{a}_0^n` to
  $`N \cdot \mathfrak{a}_0^n \le \mathfrak{a}_0^n`, whose index is $`N^{2 r}` because the real image
  of $`\mathfrak{a}_0^n` is a full lattice in $`\mathbb{C}^{\Phi \times n}`.
* *Character orthogonality and quotient orders.* For any finite systems of representatives $`y` of
  $`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
  $`\gamma` of
  $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`,
  character orthogonality of $`\psi_0` via {name}`AddChar.sum_eq_ite_of_bijective_quotient` equates
  their cardinalities. Identifying $`\mathfrak{a}_0^n` with the Cartesian power of
  $`\operatorname{toFractionalIdeal}(\alpha)` transports the fractional-ideal quotient orders from
  {module}`TauCeti.NumberTheory.NumberField.CMField.ThetaLatticeIndex` to
  $`[\delta^{-1} \mathfrak{a}_0^n : \mathfrak{a}_0^n] = N^r` (for $`N \ne 0`) and
  $`[\mathfrak{a}_0^n : \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n] = N^r` (unconditionally
  under Mathlib's relative-index convention, $`0` for infinite quotients).
* *Fourier inversion and theta expansion.* Averaging an entire function fixed by signed translations
  along $`\mathfrak{a}_0^n \cap K` over representatives of
  $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap K)` produces a theta function for $`\mathfrak{a}_0^n`.
  Swapping the double sum over representatives $`y` of
  $`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
  $`\gamma` of
  $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`
  yields the Fourier inversion identity
  $`\sum_i T_{-y_i}\left(\sum_j S_{-\gamma_j}(T_{y_i} F)\right) = \#Y \cdot F`. Since
  $`\dim \operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n)) = 1`, each inner average is a
  scalar multiple $`c_i \cdot G` of any nonzero
  $`G \in \operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n))`, expressing $`N^r \cdot F` as
  $`\sum_i c_i \cdot T_{-y_i} G`.

## Main results

* {forward}`TauCeti.WeilData.selfDualAddCharFinImage`: the additive character
  $`v \mapsto \psi_0((\alpha^{-1} x)^* (\alpha^{-1} v))` on $`E^n`.
* {forward}`TauCeti.WeilData.smul_idealLattice_le`,
  {forward}`TauCeti.WeilData.star_smul_idealLattice_le`,
  {forward}`TauCeti.WeilData.idealLattice_le_inv_smul_idealLattice`:
  $`\delta \cdot \mathfrak{a}_0^n \le \mathfrak{a}_0^n`,
  $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n \le \mathfrak{a}_0^n`, and (for
  $`\delta \ne 0`) $`\mathfrak{a}_0^n \le \delta^{-1} \cdot \mathfrak{a}_0^n`.
* {forward}`TauCeti.WeilData.relIndex_map_nsmul_idealLattice`:
  $`[\mathfrak{a}_0^n : N \cdot \mathfrak{a}_0^n] = N^{2 r}`.
* {forward}`TauCeti.WeilData.relIndex_star_smul_mul_relIndex_idealLattice_inv_smul`:
  $`[\mathfrak{a}_0^n : \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n] \cdot [\delta^{-1}(\mathfrak{a}_0^n) : \mathfrak{a}_0^n] = N^{2 r}`.
* {forward}`TauCeti.WeilData.sum_selfDualAddChar_inv_smul`,
  {forward}`TauCeti.WeilData.sum_selfDualAddChar_star_smul`: character orthogonality on the dual
  quotients.
* {forward}`TauCeti.WeilData.card_eq_card_of_bijective_quotient_idealLattice`: finite systems of
  representatives of
  $`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
  $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`
  have the same cardinality.
* {forward}`TauCeti.WeilData.relIndex_idealLattice_inv_smul`,
  {forward}`TauCeti.WeilData.relIndex_star_smul_idealLattice`,
  {forward}`TauCeti.WeilData.exists_fin_bijective_quotient_idealLattice`: for $`N \ne 0`, both
  quotients have order $`N^r` and admit bijective systems of representatives indexed by
  {forward_lean}`Fin (N ^ r)`, and
  $`[\mathfrak{a}_0^n : \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n] = N^r` holds
  unconditionally under the relative-index convention.
* {forward}`TauCeti.WeilData.sum_semichar_smul_twistedTranslate_mem_thetaSpace`: averaging a
  $`K`-invariant entire function over $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap K)` lies in
  $`\operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n))`.
* {forward}`TauCeti.WeilData.sum_twistedTranslate_neg_sum_semichar_smul_twistedTranslate`: Fourier
  inversion identity $`\sum_i T_{-y_i}\left(\sum_j S_{-\gamma_j}(T_{y_i} F)\right) = \#Y \cdot F`.
* {forward}`TauCeti.WeilData.exists_smul_eq_sum_semichar_smul_twistedTranslate`: for any nonzero
  $`G \in \operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n))`, any
  $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`-invariant entire function $`F` satisfies
  $`c_i \cdot G = \sum_j S_{-\gamma_j}(T_{y_i} F)` and $`\sum_i c_i \cdot T_{-y_i} G = N^r \cdot F`.

## Provenance

Adapted from the source's lemma on the inclusion of the star-scaled lattice, the source's lemma on
the inclusion into the inverse-scaled lattice, the source's lemma on the index of the N-scaled
lattice, the source's lemma on the product of relative indices, the source's phase-sum lemma over
the inverse-scaled quotient, the source's phase-sum lemma over the star-scaled quotient, the
source's lemma equating the two numbers of representatives, the source's lemma on the number of
representatives, the source's double-sum lemma for theta functions, the source's theta-expansion
lemma for spaces, and the source's Fourier inversion theorem in
[grh/src/Lib/Weil/Construction/FourierInversion.lean][FourierInversion] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). Systems of representatives are phrased directly as bijections onto quotient groups (via
{name}`QuotientAddGroup.mk`), character orthogonality reuses
{name}`AddChar.sum_eq_ite_of_bijective_quotient`, and the Fourier expansion holds for any nonzero
$`G \in \operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n))`.

## References

* D. Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983.
* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[FourierInversion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FourierInversion.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Complex Module
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate Pointwise nonZeroDivisors
open TauCeti.GlobalNumberFields

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n]

/-- For $`x \in E^n`, the additive character $`v \mapsto \psi_0((\alpha^{-1} x)^* (\alpha^{-1} v))`
on $`E^n`. -/
def selfDualAddCharFinImage (x : n → E) : AddChar (n → E) ℂ :=
  (Circle.coeHom.compAddChar W.selfDualAddChar).compAddMonoidHom <|
    (dotProductBilin (R := 𝔸ᶠ[E]) (S := 𝔸ᶠ[E]) (star (W.finImage x))).toAddMonoidHom.comp
      { toFun := W.finImage
        map_zero' := W.finImage_zero
        map_add' := W.finImage_add }

/-- The additive character {lean}`W.selfDualAddCharFinImage x` evaluates at {lean}`v` to
$`\psi_0((\alpha^{-1} x)^* (\alpha^{-1} v))`. -/
@[simp]
theorem selfDualAddCharFinImage_apply (x v : n → E) :
    W.selfDualAddCharFinImage x v =
      (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage v) : ℂ) := by
  rfl

/-! ### Sublattice inclusions and indices -/

section Index

variable [DecidableEq n]

/-- For $`\delta \in E` integral at every finite place,
$`\delta \cdot \mathfrak{a}_0^n \le \mathfrak{a}_0^n`. -/
theorem smul_idealLattice_le {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) :
    δ • W.idealLattice n ≤ W.idealLattice n := by
  obtain ⟨a, rfl⟩ := (algebraMap_mem_integralAdeles_iff δ).1 hδ
  have hle := SetLike.coe_subset_coe.2 ((W.idealLattice n).smul_le_self_of_tower a)
  rw [Submodule.coe_pointwise_smul] at hle
  rwa [← SetLike.coe_subset_coe, Submodule.coe_pointwise_smul, IsScalarTower.algebraMap_smul E]

/-- For $`\delta \in E` integral at every finite place,
$`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n \le \mathfrak{a}_0^n`. -/
theorem star_smul_idealLattice_le {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) :
    star δ • W.idealLattice n ≤ W.idealLattice n :=
  W.smul_idealLattice_le <| by
    rwa [algebraMap_star_comm, NumberField.IsCMField.star_mem_integralAdeles_iff]

/-- For a nonzero $`\delta \in E` integral at every finite place,
$`\mathfrak{a}_0^n \le \delta^{-1} \cdot \mathfrak{a}_0^n`. -/
theorem idealLattice_le_inv_smul_idealLattice {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hδ_ne : δ ≠ 0) :
    W.idealLattice n ≤ δ⁻¹ • W.idealLattice n := by
  rw [← SetLike.coe_subset_coe, Submodule.coe_pointwise_smul, ← Set.smul_set_subset_iff₀ hδ_ne]
  exact W.smul_idealLattice_le hδ

/-- The index of $`N \cdot \mathfrak{a}_0^n` in $`\mathfrak{a}_0^n` is
{lean}`N ^ (2 * Fintype.card (InfinitePlace E × n))`. -/
theorem relIndex_map_nsmul_idealLattice (N : ℕ) :
    ((W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom N)).relIndex
      (W.idealLattice n).toAddSubgroup = N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have hfree : Module.Free ℤ (W.idealLattice n).toAddSubgroup.toIntSubmodule := by
    rw [Submodule.toIntSubmodule_toAddSubgroup]
    exact Module.Free.of_equiv (W.realLatticeEquiv n).symm
  have hfin : Module.Finite ℤ (W.idealLattice n).toAddSubgroup.toIntSubmodule := by
    rw [Submodule.toIntSubmodule_toAddSubgroup]
    exact Module.Finite.equiv (W.realLatticeEquiv n).symm
  rw [AddSubgroup.relIndex_map_nsmul]
  congr 1
  rw [← (W.idealLattice n).toAddSubgroup.toIntSubmoduleEquiv.finrank_eq,
    Submodule.toIntSubmodule_toAddSubgroup]
  exact (W.realLatticeEquiv n).finrank_eq.trans <| by
    rw [ZLattice.rank ℝ (W.realLattice n), finrank_real_of_complex,
      Module.finrank_fintype_fun_eq_card]

/-! ### Character orthogonality on the dual quotients -/

/-- For $`\delta \ne 0` and $`x \in \mathfrak{a}_0^n`, the sum of
$`\psi_0((\alpha^{-1} x)^* (\alpha^{-1} y_i))` over any finite system of representatives {lean}`y`
of $`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` (which
equals $`\delta^{-1} \mathfrak{a}_0^n / \mathfrak{a}_0^n` when {lean}`δ` is finite-integral) is
{lean}`Fintype.card Y` if $`x \in \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, and $`0`
otherwise. -/
theorem sum_selfDualAddChar_inv_smul {δ : E} (hδ_ne : δ ≠ 0)
    {Y : Type*} [Fintype Y] {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {x : n → E} (hx : x ∈ W.idealLattice n) [Decidable (x ∈ star δ • W.idealLattice n)] :
    ∑ i : Y, (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage (y i : n → E)) : ℂ) =
      if x ∈ star δ • W.idealLattice n then (Fintype.card Y : ℂ) else 0 := by
  classical
  let H := (W.idealLattice n).toAddSubgroup.addSubgroupOf (δ⁻¹ • W.idealLattice n).toAddSubgroup
  let ψ₀ := (W.selfDualAddCharFinImage x).compAddMonoidHom
    (δ⁻¹ • W.idealLattice n).toAddSubgroup.subtype
  have hH : ∀ v ∈ H, ψ₀ v = 1 := fun v hv ↦ by
    rw [AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype, selfDualAddCharFinImage_apply,
      W.mem_idealLattice_iff_forall_selfDualAddChar.1 hx v hv, Circle.coe_one]
  have hiff : ψ₀ = 0 ↔ x ∈ star δ • W.idealLattice n := by
    rw [AddChar.eq_zero_iff, W.mem_star_smul_idealLattice_iff hδ_ne, Subtype.forall]
    simp only [ψ₀, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype,
      selfDualAddCharFinImage_apply, Circle.coe_eq_one, Submodule.mem_toAddSubgroup]
  simpa only [ψ₀, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype,
    selfDualAddCharFinImage_apply, hiff] using
    AddChar.sum_eq_ite_of_bijective_quotient ψ₀ H hH hy

/-- For $`x \in \delta^{-1} \cdot \mathfrak{a}_0^n`, the sum of
$`\psi_0((\alpha^{-1} \gamma_j)^* (\alpha^{-1} x))` over any finite system of representatives
{lean}`γ` of
$`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`
(which equals $`\mathfrak{a}_0^n / \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n` when
{lean}`δ` is finite-integral) is {lean}`Fintype.card Γ` if $`x \in \mathfrak{a}_0^n`, and $`0`
otherwise. -/
theorem sum_selfDualAddChar_star_smul {δ : E}
    {Γ : Type*} [Fintype Γ] {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ))
    {x : n → E} (hx : x ∈ δ⁻¹ • W.idealLattice n) [Decidable (x ∈ W.idealLattice n)] :
    ∑ j : Γ, (W.selfDualAddChar (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage x) : ℂ) =
      if x ∈ W.idealLattice n then (Fintype.card Γ : ℂ) else 0 := by
  rcases eq_or_ne δ 0 with rfl | hδ_ne
  · obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    simp [W.finImage_zero]
  · classical
    let H :=
      (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf (W.idealLattice n).toAddSubgroup
    let ψ₀ := (W.selfDualAddCharFinImage x).compAddMonoidHom
      (-(W.idealLattice n).toAddSubgroup.subtype)
    have hswap (u v : n → E) :
        W.selfDualAddChar (star (W.finImage v) ⬝ᵥ W.finImage u) =
          (W.selfDualAddChar (star (W.finImage u) ⬝ᵥ W.finImage v))⁻¹ := by
      rw [← AddChar.map_neg_eq_inv, ← W.selfDualAddChar_star, Matrix.star_dotProduct]
    have hψ₀ (v : (W.idealLattice n).toAddSubgroup) :
        ψ₀ v = (W.selfDualAddChar (star (W.finImage (v : n → E)) ⬝ᵥ W.finImage x) : ℂ) := by
      simp only [ψ₀, AddChar.compAddMonoidHom_apply, AddMonoidHom.neg_apply,
        AddSubgroup.coe_subtype, AddChar.map_neg_eq_inv, selfDualAddCharFinImage_apply,
        ← Circle.coe_inv, ← hswap]
    have hH : ∀ v ∈ H, ψ₀ v = 1 := fun v hv ↦ by
      rw [hψ₀, (W.mem_star_smul_idealLattice_iff hδ_ne).1 (AddSubgroup.mem_addSubgroupOf.1 hv) x hx,
        Circle.coe_one]
    have hiff : ψ₀ = 0 ↔ x ∈ W.idealLattice n := by
      rw [AddChar.eq_zero_iff, W.mem_idealLattice_iff_forall_selfDualAddChar, Subtype.forall]
      simp only [hψ₀, Circle.coe_eq_one, hswap x, inv_eq_one, Submodule.mem_toAddSubgroup]
    simpa only [← hψ₀, hiff] using AddChar.sum_eq_ite_of_bijective_quotient ψ₀ H hH hγ

private theorem subsingleton_idealLattice_of_surjective_zero
    {Γ : Type*} [Finite Γ] {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Surjective
      (QuotientAddGroup.mk
        (s := (star (0 : E) • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ)) :
    Subsingleton (W.idealLattice n).toAddSubgroup := by
  have hbot : (star (0 : E) • W.idealLattice n).toAddSubgroup.addSubgroupOf
      (W.idealLattice n).toAddSubgroup = ⊥ := by
    rw [star_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup,
      AddSubgroup.bot_addSubgroupOf]
  have : Finite ((W.idealLattice n).toAddSubgroup ⧸ (⊥ : AddSubgroup _)) := by
    rw [← hbot]
    exact Finite.of_surjective _ hγ
  have : Finite (W.idealLattice n).toAddSubgroup :=
    Finite.of_equiv _ QuotientAddGroup.quotientBot.toEquiv
  exact subsingleton_of_forall_eq 0 fun v ↦
    (isOfFinAddOrder_iff_eq_zero v).1 (isOfFinAddOrder_of_finite v)

private theorem coe_eq_zero_of_mem_inv_smul_zero
    (v : ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup) : (v : n → E) = 0 := by
  have hmem : (v : n → E) ∈ (0 : E)⁻¹ • W.idealLattice n := v.property
  simpa only [_root_.inv_zero, zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using hmem

private theorem card_eq_card_of_bijective_quotient_idealLattice_zero
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star (0 : E) • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ)) :
    Fintype.card Y = Fintype.card Γ := by
  have hY : Fintype.card Y = 1 := by
    rw [AddSubgroup.card_eq_relIndex_of_bijective_quotient hy, _root_.inv_zero, zero_smul,
      Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_right]
  have hΓ : Fintype.card Γ = Nat.card (W.idealLattice n).toAddSubgroup := by
    rw [AddSubgroup.card_eq_relIndex_of_bijective_quotient hγ, star_zero, zero_smul,
      Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  have := W.subsingleton_idealLattice_of_surjective_zero hγ.surjective
  rw [hY, hΓ, Nat.card_unique]

/-- Any finite systems of representatives of
$`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
$`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`
(which reduce to $`\delta^{-1} \mathfrak{a}_0^n / \mathfrak{a}_0^n` and
$`\mathfrak{a}_0^n / \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n` for nonzero finite-integral
{lean}`δ`) have the same cardinality. -/
theorem card_eq_card_of_bijective_quotient_idealLattice {δ : E}
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ)) :
    Fintype.card Y = Fintype.card Γ := by
  rcases eq_or_ne δ 0 with rfl | hδ_ne
  · exact W.card_eq_card_of_bijective_quotient_idealLattice_zero hy hγ
  · -- For `δ ≠ 0`, evaluate the double sum of `ψ₀((α⁻¹ γ_j)* (α⁻¹ y_i))` in both orders.
    classical
    obtain ⟨i₀, hi₀⟩ := hy.surjective (QuotientAddGroup.mk 0)
    obtain ⟨j₀, hj₀⟩ := hγ.surjective (QuotientAddGroup.mk 0)
    have hy_mem (i : Y) : (y i : n → E) ∈ W.idealLattice n ↔ i = i₀ :=
      AddSubgroup.mem_iff_eq_of_injective_quotient hy.injective hi₀ i
    have hγ_mem (j : Γ) : (γ j : n → E) ∈ star δ • W.idealLattice n ↔ j = j₀ :=
      AddSubgroup.mem_iff_eq_of_injective_quotient hγ.injective hj₀ j
    have h_left : ∑ j : Γ, ∑ i : Y,
        (W.selfDualAddChar (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage (y i : n → E)) : ℂ) =
        Fintype.card Y := by
      simp only [fun j ↦ W.sum_selfDualAddChar_inv_smul hδ_ne hy (γ j).property, hγ_mem,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h_right : ∑ i : Y, ∑ j : Γ,
        (W.selfDualAddChar (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage (y i : n → E)) : ℂ) =
        Fintype.card Γ := by
      simp only [fun i ↦ W.sum_selfDualAddChar_star_smul hγ (y i).property, hy_mem,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact_mod_cast h_left.symm.trans (Finset.sum_comm.trans h_right)

/-- For $`\delta \in E` integral at every finite place with
$`\delta \cdot \operatorname{star}(\delta) = N \ne 0`, the quotient
$`\delta^{-1} \mathfrak{a}_0^n / \mathfrak{a}_0^n` has order
{lean}`N ^ Fintype.card (InfinitePlace E × n)`. -/
theorem relIndex_idealLattice_inv_smul {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) :
    (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
  obtain ⟨a, rfl⟩ := (algebraMap_mem_integralAdeles_iff δ).1 hδ
  rw [← Submodule.natCard_quotient_submoduleOf, W.smul_idealLattice_eq_pi,
    W.idealLattice_eq_pi, Fintype.card_prod]
  exact natCard_quotient_pi_spanSingleton_inv_mul n (toFractionalIdeal W.α) hN_ne hN

/-- For $`\delta \in E` integral at every finite place with {lean}`δ * star δ = N`, the relative
index $`[\mathfrak{a}_0^n : \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n]` equals
{lean}`N ^ Fintype.card (InfinitePlace E × n)` (giving the finite quotient order when $`N \ne 0`,
and $`0` under the relative-index convention when $`N = 0` and {lean}`n` is nonempty). -/
theorem relIndex_star_smul_idealLattice {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N) :
    (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hδ0 : δ = 0 := by simpa using hN
    subst hδ0
    have hbot : (W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom 0) = ⊥ := by
      have h0 : (nsmulAddMonoidHom 0 : (n → E) →+ (n → E)) = 0 := by ext; simp
      rw [h0, AddSubgroup.map_zero_eq_bot]
    rw [star_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup, ← hbot,
      W.relIndex_map_nsmul_idealLattice 0, zero_pow_eq, zero_pow_eq]
    simp [mul_eq_zero]
  · obtain ⟨a, rfl⟩ := (algebraMap_mem_integralAdeles_iff δ).1 hδ
    rw [← Submodule.natCard_quotient_submoduleOf, W.smul_idealLattice_eq_pi,
      W.idealLattice_eq_pi, Fintype.card_prod]
    exact natCard_quotient_pi_spanSingleton_complexConj_mul n (toFractionalIdeal W.α) hN_ne hN

/-- For $`\delta \in E` integral at every finite place with {lean}`δ * star δ = N`, the product of
the indices $`[\mathfrak{a}_0^n : \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n]` and
$`[\delta^{-1} \cdot \mathfrak{a}_0^n : \mathfrak{a}_0^n]` is
{lean}`N ^ (2 * Fintype.card (InfinitePlace E × n))`. -/
theorem relIndex_star_smul_mul_relIndex_idealLattice_inv_smul {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N) :
    (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup *
      (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
        N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hδ0 : δ = 0 := by simpa using hN
    subst hδ0
    rw [W.relIndex_star_smul_idealLattice hδ hN, _root_.inv_zero, zero_smul,
      Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_right,
      mul_one, zero_pow_eq, zero_pow_eq]
    simp [mul_eq_zero]
  · rw [W.relIndex_star_smul_idealLattice hδ hN, W.relIndex_idealLattice_inv_smul hδ hN_ne hN,
      ← pow_two, ← pow_mul']

/-- For $`\delta \in E` integral at every finite place with {lean}`δ * star δ = N` and
{lean}`N ^ Fintype.card (InfinitePlace E × n) ≠ 0`, both quotients
$`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
$`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`
admit bijective systems of representatives indexed by
{lean}`Fin (N ^ Fintype.card (InfinitePlace E × n))`. -/
theorem exists_fin_bijective_quotient_idealLattice {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E)
    (hpow : N ^ Fintype.card (InfinitePlace E × n) ≠ 0) (hN : δ * star δ = N) :
    ∃ (y : Fin (N ^ Fintype.card (InfinitePlace E × n)) →
        (δ⁻¹ • W.idealLattice n).toAddSubgroup)
      (γ : Fin (N ^ Fintype.card (InfinitePlace E × n)) → (W.idealLattice n).toAddSubgroup),
      Function.Bijective
        (QuotientAddGroup.mk
          (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
            (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y) ∧
      Function.Bijective
        (QuotientAddGroup.mk
          (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
            (W.idealLattice n).toAddSubgroup) ∘ γ) := by
  have : NeZero (N ^ Fintype.card (InfinitePlace E × n)) := ⟨hpow⟩
  have hY : (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
    apply mul_left_cancel₀ hpow
    simpa only [W.relIndex_star_smul_idealLattice hδ hN, pow_mul', pow_two] using
      W.relIndex_star_smul_mul_relIndex_idealLattice_inv_smul hδ hN
  let eY := AddSubgroup.quotientEquivFin
    ((W.idealLattice n).toAddSubgroup.addSubgroupOf (δ⁻¹ • W.idealLattice n).toAddSubgroup) hY
  let eΓ := AddSubgroup.quotientEquivFin
    ((star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf (W.idealLattice n).toAddSubgroup)
    (W.relIndex_star_smul_idealLattice hδ hN)
  exact ⟨Quotient.out ∘ eY.symm, Quotient.out ∘ eΓ.symm,
    by simpa only [Function.comp_def, QuotientAddGroup.out_eq'] using eY.symm.bijective,
    by simpa only [Function.comp_def, QuotientAddGroup.out_eq'] using eΓ.symm.bijective⟩

end Index

/-! ### Fourier inversion and theta expansion -/

section FourierInversion

variable [DecidableEq n]

/-- Averaging an entire function fixed by the signed translations along $`\mathfrak{a}_0^n \cap K`
over a finite system of representatives of $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap K)` produces
an element of {lean}`(W.thetaDatum n).thetaSpace`. -/
theorem sum_semichar_smul_twistedTranslate_mem_thetaSpace
    {K : AddSubgroup (n → E)}
    {Γ : Type*} [Fintype Γ] {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk (s := K.addSubgroupOf (W.idealLattice n).toAddSubgroup) ∘ γ))
    {F : (InfinitePlace E × n → ℂ) → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_inv : ∀ z ∈ K, z ∈ W.idealLattice n →
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F) :
    ∑ j : Γ, (W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
      (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E))) F ∈
      (W.thetaDatum n).thetaSpace := by
  rw [W.mem_thetaSpace_thetaDatum_iff]
  refine ⟨Differentiable.sum fun j _ ↦
    (AppellHumbertData.differentiable_twistedTranslate _ hF_diff).const_smul _, fun a ha ↦ ?_⟩
  let e : Γ ≃ (W.idealLattice n).toAddSubgroup ⧸ K.addSubgroupOf (W.idealLattice n).toAddSubgroup :=
    Equiv.ofBijective _ hγ
  let σ : Γ ≃ Γ := e.trans ((Equiv.addLeft (-QuotientAddGroup.mk ⟨a, ha⟩)).trans e.symm)
  have h_step (j : Γ) :
      (W.semichar (W.finImage a) : ℂ) • (W.thetaDatum n).twistedTranslate (W.realImage a)
        ((W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
          (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E))) F) =
        (W.semichar (W.finImage (-(γ (σ j) : n → E))) : ℂ) •
          (W.thetaDatum n).twistedTranslate (W.realImage (-(γ (σ j) : n → E))) F := by
    rw [← W.semichar_smul_twistedTranslate_add ha (neg_mem (γ j).property)]
    have hdiff : (γ (σ j) : n → E) - ((γ j : n → E) - a) ∈ K := by
      have hq' : QuotientAddGroup.mk
          (s := K.addSubgroupOf (W.idealLattice n).toAddSubgroup) (γ (σ j)) =
          QuotientAddGroup.mk (-⟨a, ha⟩ + γ j) := by
        have hσ := e.apply_symm_apply
          (-QuotientAddGroup.mk (s := K.addSubgroupOf (W.idealLattice n).toAddSubgroup) ⟨a, ha⟩ +
            e j)
        simpa only [σ, e, Equiv.trans_apply, Equiv.coe_addLeft, Equiv.ofBijective_apply,
          Function.comp_apply, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg] using hσ
      have hneg := neg_mem (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hq'))
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hneg
      convert hneg using 1
      abel
    have hdiff_lat : (γ (σ j) : n → E) - ((γ j : n → E) - a) ∈ W.idealLattice n :=
      sub_mem (γ (σ j)).property (sub_mem (γ j).property ha)
    have heq : a + -(γ j : n → E) =
        -(γ (σ j) : n → E) + ((γ (σ j) : n → E) - ((γ j : n → E) - a)) := by abel
    rw [heq, W.semichar_smul_twistedTranslate_add (neg_mem (γ (σ j)).property) hdiff_lat,
      hF_inv _ hdiff hdiff_lat]
  rw [map_sum, Finset.smul_sum]
  exact (Finset.sum_congr rfl fun j _ ↦ h_step j).trans (Fintype.sum_equiv σ _ _ fun _ ↦ rfl)

/-- *Fourier inversion identity for sublattice theta functions.* For any $`\delta : E`, any function
{lean}`F` fixed by the signed translations along
$`\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, and any finite systems
of representatives {lean}`y` of
$`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and {lean}`γ`
of $`\mathfrak{a}_0^n / (\mathfrak{a}_0^n \cap \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n)`,
$`\sum_i T_{-y_i}\left(\sum_j S_{-\gamma_j}(T_{y_i} F)\right) = \#Y \cdot F`. -/
theorem sum_twistedTranslate_neg_sum_semichar_smul_twistedTranslate {δ : E}
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ))
    {F : (InfinitePlace E × n → ℂ) → ℂ}
    (hF_inv : ∀ z ∈ star δ • W.idealLattice n, z ∈ W.idealLattice n →
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F) :
    ∑ i : Y, (W.thetaDatum n).twistedTranslate (W.realImage (-(y i : n → E)))
        (∑ j : Γ, (W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
          (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E)))
            ((W.thetaDatum n).twistedTranslate (W.realImage (y i : n → E)) F)) =
      (Fintype.card Y : ℂ) • F := by
  rcases eq_or_ne δ 0 with rfl | hδ_ne
  · have := W.subsingleton_idealLattice_of_surjective_zero hγ.surjective
    have hΓ_card : Fintype.card Γ = 1 := by
      rw [← W.card_eq_card_of_bijective_quotient_idealLattice_zero hy hγ,
        AddSubgroup.card_eq_relIndex_of_bijective_quotient hy, _root_.inv_zero, zero_smul,
        Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_right]
    have hγ0 (j : Γ) : (γ j : n → E) = 0 := congrArg Subtype.val (Subsingleton.elim (γ j) 0)
    have hy0 (i : Y) : (y i : n → E) = 0 := W.coe_eq_zero_of_mem_inv_smul_zero (y i)
    funext x
    simp [hγ0, hy0, W.finImage_zero, AppellHumbertData.twistedTranslate_zero, hΓ_card]
  · classical
    have h_conj (x z : n → E) :
        (W.thetaDatum n).twistedTranslate (W.realImage (-z))
          ((W.semichar (W.finImage (-x)) : ℂ) •
            (W.thetaDatum n).twistedTranslate (W.realImage (-x))
              ((W.thetaDatum n).twistedTranslate (W.realImage z) F)) =
        (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage z) : ℂ) •
          ((W.semichar (W.finImage (-x)) : ℂ) •
            (W.thetaDatum n).twistedTranslate (W.realImage (-x)) F) := by
      have hphase : Circle.exp (2 * π *
          (W.thetaDatum n).riemannForm (W.realImage (-x)) (W.realImage (-z))) =
          W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage z) := by
        simp only [map_neg, LinearMap.neg_apply, neg_neg,
          W.circleExp_riemannForm_thetaDatum_realImage]
      rw [map_smul, AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_swap, hphase,
        map_neg W.realImage z, AppellHumbertData.twistedTranslate_neg_twistedTranslate, smul_comm]
    obtain ⟨j₀, hj₀⟩ := hγ.surjective (QuotientAddGroup.mk 0)
    have hγ_mem (j : Γ) : (γ j : n → E) ∈ star δ • W.idealLattice n ↔ j = j₀ :=
      AddSubgroup.mem_iff_eq_of_injective_quotient hγ.injective hj₀ j
    calc
      _ = ∑ j : Γ,
          (∑ i : Y, (W.selfDualAddChar
            (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage (y i : n → E)) : ℂ)) •
          ((W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
            (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E))) F) := by
        simpa only [map_sum, h_conj, Finset.sum_smul] using Finset.sum_comm
      _ = (Fintype.card Y : ℂ) • ((W.semichar (W.finImage (-(γ j₀ : n → E))) : ℂ) •
            (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j₀ : n → E))) F) := by
        simp only [fun j ↦ W.sum_selfDualAddChar_inv_smul hδ_ne hy (γ j).property, hγ_mem,
          ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (Fintype.card Y : ℂ) • F := by
        rw [hF_inv _ (neg_mem ((hγ_mem j₀).2 rfl)) (neg_mem (γ j₀).property)]

/-- *Fourier expansion of a theta function for
$`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`.* Let $`\delta \in E` be integral at every
finite place with {lean}`δ * star δ = N`, let {lean}`y` and {lean}`γ` be finite systems of
representatives of
$`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
$`\mathfrak{a}_0^n / \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, and let {lean}`G` be any
nonzero element of {lean}`(W.thetaDatum n).thetaSpace`. Then for every entire function {lean}`F`
fixed by the signed translations along $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, there
are scalars $`c : Y \to \mathbb{C}` such that $`c(i) \cdot G = \sum_j S_{-\gamma(j)}(T_{y(i)} F)`
for every $`i`, and
$`\sum_i c(i) \cdot T_{-y(i)} G = N^{\#(\operatorname{InfinitePlace}(E) \times n)} \cdot F`. -/
theorem exists_smul_eq_sum_semichar_smul_twistedTranslate {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ))
    {G : (InfinitePlace E × n → ℂ) → ℂ} (hG : G ∈ (W.thetaDatum n).thetaSpace) (hG_ne : G ≠ 0)
    {F : (InfinitePlace E × n → ℂ) → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • G = ∑ j : Γ, (W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E)))
          ((W.thetaDatum n).twistedTranslate (W.realImage (y i : n → E)) F)) ∧
      ∑ i : Y, c i • (W.thetaDatum n).twistedTranslate (W.realImage (-(y i : n → E))) G =
        ((N ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) • F := by
  have h_mem (i : Y) :
      ∑ j : Γ, (W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E)))
          ((W.thetaDatum n).twistedTranslate (W.realImage (y i : n → E)) F) ∈
        (W.thetaDatum n).thetaSpace := by
    refine W.sum_semichar_smul_twistedTranslate_mem_thetaSpace hγ
      (AppellHumbertData.differentiable_twistedTranslate _ hF_diff) fun z hz _ ↦ ?_
    have hphase : Circle.exp (2 * π *
        (W.thetaDatum n).riemannForm (W.realImage (y i : n → E)) (W.realImage z)) = 1 := by
      rcases eq_or_ne δ 0 with rfl | hδ_ne
      · simp [W.coe_eq_zero_of_mem_inv_smul_zero (y i)]
      · rw [(W.thetaDatum n).riemannForm_swap, mul_neg, Circle.exp_neg,
          W.circleExp_riemannForm_thetaDatum_realImage,
          (W.mem_star_smul_idealLattice_iff hδ_ne).1 hz (y i) (y i).property, inv_one]
    rw [AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_swap, hphase,
      Circle.coe_one, one_smul, ← map_smul, hF_inv z hz]
  have h_coeff (i : Y) : ∃ c : ℂ, c • G =
      ∑ j : Γ, (W.semichar (W.finImage (-(γ j : n → E))) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage (-(γ j : n → E)))
          ((W.thetaDatum n).twistedTranslate (W.realImage (y i : n → E)) F) := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one W.finrank_thetaSpace_thetaDatum
      (Subtype.coe_ne_coe.1 hG_ne : (⟨G, hG⟩ : (W.thetaDatum n).thetaSpace) ≠ 0) ⟨_, h_mem i⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose c hc using h_coeff
  refine ⟨c, hc, ?_⟩
  have hcard : Fintype.card Y = N ^ Fintype.card (InfinitePlace E × n) := by
    rw [W.card_eq_card_of_bijective_quotient_idealLattice hy hγ,
      AddSubgroup.card_eq_relIndex_of_bijective_quotient hγ,
      W.relIndex_star_smul_idealLattice hδ hN]
  have hsum := W.sum_twistedTranslate_neg_sum_semichar_smul_twistedTranslate hy hγ fun z hz _ ↦
    hF_inv z hz
  rw [hcard] at hsum
  simpa only [← hc, map_smul] using hsum

end FourierInversion

end TauCeti.WeilData
