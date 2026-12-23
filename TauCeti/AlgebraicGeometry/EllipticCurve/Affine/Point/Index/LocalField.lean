/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.MaximalPrime
-- Proof-only: the index of `n E(F_u)` and good-reduction isogeny index over `F_u`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
-- Proof-only: a local field is its own completion at its maximal ideal.
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.Algebra.Group.Subgroup.Ker
-- Proof-only: `#(𝒪[ℚ_p] ⧸ n 𝒪[ℚ_p]) = p ^ v_p(n)`.
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of $`n E(K)` over a nonarchimedean local field

Let $`K` be a nonarchimedean local field with valuation ring $`\mathcal{O}[K]`, and let $`E` be an
elliptic curve over $`K`. For a natural number $`n` nonzero in $`K`,

$`\#(E(K) / n E(K)) = \#E(K)[n] \cdot \#(\mathcal{O}[K] / n \mathcal{O}[K])`,

and for a morphism $`f : E_1 \to E_2` over $`K` whose degree $`n` is nonzero in $`K`, the local
cokernel/kernel ratios of $`f` and of its dual $`\hat{f}` multiply to the same factor:

$`\#(E_2(K) / f E_1(K)) \cdot \#(E_1(K) / \hat{f} E_2(K)) = \#E_1(K)[f] \cdot \#E_2(K)[\hat{f}] \cdot \#(\mathcal{O}[K] / n \mathcal{O}[K])`.

The last factor is the inverse of the normalized absolute value of $`n`
({name}`TauCeti.natCard_quotient_span_natCast`). Both identities are already known over the
completion $`F_u` of the fraction field of a Dedekind domain at a height-one prime with finite
residue field ({name}`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`). A
nonarchimedean local field is such a completion of itself, at the maximal ideal of $`\mathcal{O}[K]`
({name}`TauCeti.bijective_algebraMap_adicCompletion_maximalPrime`), and the points of $`E` move
along that identification ({name}`WeierstrassCurve.Affine.Point.mapAlongAddEquiv`). This puts the
local factors of Cassels' comparison of the Selmer groups of an isogeny and of its dual in the
setting of local Tate duality, which is stated over nonarchimedean local fields.

Over $`\mathbb{Q}_p` the last factor is $`p^v_p(n)`, so the ratio
$`\#(E(\mathbb{Q}_p) \mathbin{/} 2 E(\mathbb{Q}_p)) \,/\, \#E(\mathbb{Q}_p)[2]` is $`1` for odd $`p`
and $`2` for $`p = 2`. These are the local factors at the finite places in the computation of the
average size of the $`2`-Selmer group of elliptic curves over $`\mathbb{Q}`.

## Main results

* {forward}`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul_of_localField`: the index of
  $`n E(K)` is $`\#E(K)[n] \cdot \#(\mathcal{O}[K] / n \mathcal{O}[K])`.
* {forward}`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_of_localField`: when
  $`(n : \mathcal{k}[K]) \ne 0`, the index of $`n E(K)` is $`\#E(K)[n]`.
* {forward}`WeierstrassCurve.finiteIndex_range_nsmul_of_localField`: $`n E(K)` has finite index.
* {forward}`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul_pow_multiplicity`: over
  $`\mathbb{Q}_p`, the index of $`n E(\mathbb{Q}_p)` is $`\#E(\mathbb{Q}_p)[n] \cdot p^{v_p(n)}`.
* {forward}`WeierstrassCurve.index_range_nsmul_two_eq_natCard_torsionBy_mul_two`: the local
  two-descent index at $`2`,
  $`\#(E(\mathbb{Q}_2) / 2 E(\mathbb{Q}_2)) = \#E(\mathbb{Q}_2)[2] \cdot 2`.
* {forward (full := TauCeti.Isogeny.Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField)}`index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField`,
  in the namespace {name}`TauCeti.Isogeny.Hom`: the cokernel/kernel ratios of $`f` and $`\hat{f}`
  multiply to $`\#(\mathcal{O}[K] / \deg f \cdot \mathcal{O}[K])`.
* {forward (full := TauCeti.Isogeny.Hom.index_range_eq_card_ker_of_isElliptic_integralModel_of_localField)}`index_range_eq_card_ker_of_isElliptic_integralModel_of_localField`,
  in the namespace {name}`TauCeti.Isogeny.Hom`: when the displayed equations $`W_1` and $`W_2` are
  integral over $`\mathcal{O}[K]` with unit discriminant and $`(\deg f : \mathcal{k}[K]) \ne 0`,
  $`\#(E_2(K) / f E_1(K)) = \#E_1(K)[f]`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.6 and X.4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), Lemma 3.20.
-/

public section

open ValuativeRel

namespace WeierstrassCurve

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] {n : ℕ}

/-- *The local Kummer index over a nonarchimedean local field*: for an elliptic curve $`E` over
{lean}`K` and a natural number {lean}`n` nonzero in {lean}`K`,

$`\#(E(K) / n E(K)) = \#E(K)[n] \cdot \#(\mathcal{O}[K] / n \mathcal{O}[K])`.

The residue characteristic may divide {lean}`n`; when it does not, the last factor is $`1`. -/
theorem index_range_nsmul_eq_natCard_torsionBy_mul_of_localField (hn : (n : K) ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) *
        Nat.card (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) := by
  classical
  let u := TauCeti.maximalPrime K
  have : Finite ((valuation K).valuationSubring ⧸ u.asIdeal) := inferInstanceAs (Finite 𝓀[K])
  let i := algebraMap K (u.adicCompletion K)
  -- `K` is its own completion at `u`, so `E(K)` is the group of points of `E` over `K_u`
  let eqv := Affine.Point.mapAlongAddEquiv (W := W) i
    (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime K)
  have hn' : (n : (valuation K).valuationSubring) ≠ 0 := fun h ↦ hn (by
    simpa using congrArg (fun x : (valuation K).valuationSubring ↦ (x : K)) h)
  -- and `𝒪[K]` is the ring of integers of `K_u`
  let e := RingEquiv.ofBijective _
    (TauCeti.bijective_algebraMap_adicCompletionIntegers_maximalPrime K)
  rw [eqv.index_range_nsmulAddMonoidHom n,
    (W.map i).index_range_nsmul_eq_natCard_torsionBy_mul u hn',
    ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy,
    ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, eqv.card_ker_nsmulAddMonoidHom]
  refine congrArg _ (Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv).symm
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- *The prime-to-residue-characteristic local Kummer index over a nonarchimedean local field*: when
$`(n : \mathcal{k}[K]) \ne 0`, the residue-ring factor is $`1`, so $`\#(E(K) / n E(K)) = \#E(K)[n]`.
-/
theorem index_range_nsmul_eq_natCard_torsionBy_of_localField (hnres : (n : 𝓀[K]) ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) := by
  have hnO : IsUnit (n : 𝒪[K]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (n : 𝒪[K])).mp (by simpa using hnres)
  have hnK : (n : K) ≠ 0 := TauCeti.natCast_ne_zero_of_isUnit hnO
  have hcard : Nat.card (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) = 1 :=
    have : Subsingleton (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hnO)
    Nat.card_unique
  rw [W.index_range_nsmul_eq_natCard_torsionBy_mul_of_localField hnK, hcard, mul_one]

/-- *$`n E(K)` has finite index in $`E(K)`* for an elliptic curve $`E` over a nonarchimedean local
field {lean}`K` and a natural number {lean}`n` nonzero in {lean}`K`. -/
theorem finiteIndex_range_nsmul_of_localField (hn : (n : K) ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.FiniteIndex := by
  have : Finite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :=
    W.finite_torsionBy (by exact_mod_cast fun h ↦ hn (by simp [h]))
  refine ⟨?_⟩
  rw [W.index_range_nsmul_eq_natCard_torsionBy_mul_of_localField hn,
    TauCeti.natCard_quotient_span_natCast K n hn]
  exact mul_ne_zero Nat.card_pos.ne' (pow_ne_zero _ Nat.card_pos.ne')

section Padic

variable {p : ℕ} [Fact p.Prime] [DecidableEq ℚ_[p]] (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic]
  {n : ℕ}

/-- *The local Kummer index over $`\mathbb{Q}_p`*: for an elliptic curve $`E` over $`\mathbb{Q}_p`
and a natural number $`n \ne 0`,

$`\#(E(\mathbb{Q}_p) / n E(\mathbb{Q}_p)) = \#E(\mathbb{Q}_p)[n] \cdot p^{v_p(n)}`, with
$`v_p(n) = \operatorname{multiplicity}(p, n)`,

the last factor being the inverse of the {lean}`p`-adic absolute value of {lean}`n`. -/
theorem index_range_nsmul_eq_natCard_torsionBy_mul_pow_multiplicity (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) * p ^ multiplicity p n := by
  rw [W.index_range_nsmul_eq_natCard_torsionBy_mul_of_localField (Nat.cast_ne_zero.mpr hn),
    TauCeti.natCard_quotient_span_natCast_eq_pow_finrank_mul_padicValNat ℚ_[p] p n hn,
    Module.finrank_self, one_mul, Nat.padicValNat_def]

end Padic

/-- *The local two-descent index at $`2`*: for an elliptic curve $`E` over $`\mathbb{Q}_2`,
$`\#(E(\mathbb{Q}_2) / 2 E(\mathbb{Q}_2)) = \#E(\mathbb{Q}_2)[2] \cdot 2`. -/
theorem index_range_nsmul_two_eq_natCard_torsionBy_mul_two [DecidableEq ℚ_[2]]
    (W : WeierstrassCurve ℚ_[2]) [W.IsElliptic] :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2) * 2 := by
  rw [W.index_range_nsmul_eq_natCard_torsionBy_mul_pow_multiplicity two_ne_zero,
    Nat.Prime.multiplicity_self, pow_one, Nat.cast_ofNat]

end WeierstrassCurve

namespace TauCeti.Isogeny.Hom

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] (f : Hom W₁.toAffine W₂.toAffine)

/-- *The local cokernel/kernel ratios of a morphism and of its dual over a nonarchimedean local
field*: if the degree $`n` of {lean}`f` is nonzero in {lean}`K`, then

$`\#(E_2(K) / f E_1(K)) \cdot \#(E_1(K) / \hat{f} E_2(K)) = \#E_1(K)[f] \cdot \#E_2(K)[\hat{f}] \cdot \#(\mathcal{O}[K] / n \mathcal{O}[K])`,

all orders being finite. The residue characteristic may divide $`n`. -/
theorem index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField
    (hf : (f.degree : K) ≠ 0) :
    f.pointMapHom.range.index * f.dual.pointMapHom.range.index =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker *
        Nat.card (𝒪[K] ⧸ Ideal.span {(f.degree : 𝒪[K])}) := by
  have hidx := W₁.index_range_nsmul_eq_natCard_torsionBy_mul_of_localField hf
  have : Finite (AddSubgroup.torsionBy W₁.toAffine.Point (f.degree : ℤ)) :=
    W₁.finite_torsionBy (by exact_mod_cast fun h ↦ hf (by simp [h]))
  have hT : 0 < Nat.card (Submodule.torsionBy ℤ W₁.toAffine.Point f.degree) := Nat.card_pos
  -- `z(f̂) · z(f) = z([n])` for the cokernel/kernel ratios `z`
  have h := f.index_range_nsmul_mul_card_ker_mul_card_ker_dual
  rw [TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, hidx] at h
  refine Nat.eq_of_mul_eq_mul_left hT ?_
  linear_combination h.symm

open WeierstrassCurve in
/-- *The local cokernel/kernel ratio of a morphism is $`1` when both displayed equations are
integral with unit discriminant over a nonarchimedean local field*: if the displayed equations
{lean}`W₁` and {lean}`W₂` are integral over $`\mathcal{O}[K]` with unit discriminant and
{lean}`(f.degree : 𝓀[K]) ≠ 0`, then $`\#(E_2(K) / f E_1(K)) = \#E_1(K)[f]`. -/
theorem index_range_eq_card_ker_of_isElliptic_integralModel_of_localField
    [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
    [IsIntegral 𝒪[K] W₂] [(integralModel 𝒪[K] W₂).IsElliptic]
    (hdeg : (f.degree : 𝓀[K]) ≠ 0) :
    f.pointMapHom.range.index = Nat.card f.pointMapHom.ker := by
  classical
  let u := TauCeti.maximalPrime K
  have : Finite ((valuation K).valuationSubring ⧸ u.asIdeal) := inferInstanceAs (Finite 𝓀[K])
  let i := algebraMap K (u.adicCompletion K)
  have hcomp :
      (algebraMap (u.adicCompletionIntegers K) (u.adicCompletion K)).comp
          (algebraMap 𝒪[K] (u.adicCompletionIntegers K)) =
        i.comp (algebraMap 𝒪[K] K) :=
    RingHom.ext fun x ↦ (u.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers x).symm
  let C₁ := (integralModel 𝒪[K] W₁).map (algebraMap 𝒪[K] (u.adicCompletionIntegers K))
  let C₂ := (integralModel 𝒪[K] W₂).map (algebraMap 𝒪[K] (u.adicCompletionIntegers K))
  have hC₁ : C₁.baseChange (u.adicCompletion K) = W₁.map i := by
    simpa only [C₁, i, WeierstrassCurve.baseChange] using baseChange_map_integralModel hcomp W₁
  have hC₂ : C₂.baseChange (u.adicCompletion K) = W₂.map i := by
    simpa only [C₂, i, WeierstrassCurve.baseChange] using baseChange_map_integralModel hcomp W₂
  let f' : Hom (W₁.map i).toAffine (W₂.map i).toAffine := f.map i
  have hidx : f'.pointMapHom.range.index = Nat.card f'.pointMapHom.ker := by
    -- `IsElliptic` depends on the curve, so `rw` with `hC₁` / `hC₂` cannot rewrite the ambient
    -- instances directly; generalize over the curves `V₁`, `V₂` and substitute with `rfl`.
    have hgo : ∀ {V₁ V₂ : WeierstrassCurve (u.adicCompletion K)} [V₁.IsElliptic] [V₂.IsElliptic],
        C₁.baseChange (u.adicCompletion K) = V₁ →
        C₂.baseChange (u.adicCompletion K) = V₂ →
        ∀ (g : Hom V₁.toAffine V₂.toAffine), (g.degree : 𝒪[K]) ∉ u.asIdeal →
          g.pointMapHom.range.index = Nat.card g.pointMapHom.ker := by
      rintro V₁ V₂ _ _ rfl rfl g hg
      exact Hom.index_range_eq_card_ker_of_isElliptic g hg
    exact hgo hC₁ hC₂ f' (by rw [Hom.degree_map]; exact TauCeti.natCast_notMem_maximalPrime hdeg)
  obtain ⟨hrangeIdx, hcardKer⟩ := AddMonoidHom.index_range_eq_and_natCard_ker_eq_of_comp_addEquiv
    (f := f.pointMapHom) (f' := f'.pointMapHom)
    (Affine.Point.mapAlongAddEquiv (W := W₁) i
      (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime K))
    (Affine.Point.mapAlongAddEquiv (W := W₂) i
      (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime K))
    (AddMonoidHom.ext fun P ↦ by
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass,
        Affine.Point.mapAlongAddEquiv_apply, Hom.pointMapHom_apply, f'] using
        (Hom.pointMap_map f i P).symm)
  rw [hrangeIdx, hidx, hcardKer]

end TauCeti.Isogeny.Hom
