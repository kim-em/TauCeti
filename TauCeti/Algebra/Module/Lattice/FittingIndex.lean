/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.WithTop.Untop0
public import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.RingTheory.FittingIdeal.Degree
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Fargues's index of two lattices over a valuation ring

Let $`R` be a valuation ring with fraction field $`K`, with an additive valuation $`v` with values
in {forward_lean}`WithTop Γ` for an ordered additive group $`\Gamma`, for instance the ring of
integers $`O_C` of a complete algebraically closed nonarchimedean field with $`v(p) = 1` and
$`\Gamma = \mathbb{R}`. For full lattices $`A` and $`B` in a finite-dimensional $`K`-vector space
$`V`, Fargues defines their index $`\chi(A, B) \in \Gamma`, the difference of the degrees
({name}`AddValuation.fittingDegree`) of the finitely presented torsion modules $`A / (A \sqcap B)`
and $`B / (A \sqcap B)`. When $`B \le A` it is the degree of $`A / B`, and if $`\varphi` is an
injective endomorphism of $`A` with image $`B` it is the valuation of $`\det \varphi`, so
$`\chi(A, a A) = v(a) \cdot \dim V` for $`a \ne 0`. (In the formal statements these valuations are
read in $`\Gamma` through {name}`WithTop.untop₀`, which sends $`\top` to $`0`, so they also hold
when $`\det \varphi = 0` or $`a = 0`.) Like the degree, the index is not a length: over $`O_C` the
index of $`p^{1/2} A` in $`A` is $`(\dim V) / 2`, although $`A / p^{1/2} A` has no finite
composition series. This is why the length-based
{name (scope := "TauCeti.Algebra.Module.Lattice.LengthIndex")}`Submodule.lengthIndex`, which serves
over a discrete valuation ring, cannot be used over a non-Noetherian valuation ring such as $`O_C`.

A valuation ring need not be Noetherian, but over it a finitely generated torsion-free module is
free and the intersection of two lattices is again a lattice
({name}`Submodule.IsFullLattice.inf_of_valuationRing`), so all the quotients above are finitely
presented and torsion, of finite degree. The index may be computed with any full lattice
$`D \le A \sqcap B` in place of $`A \sqcap B`, and it is additive with no inclusion among the
lattices.

This is the index in which Fargues measures the growth of the degree of a finite flat group scheme
along a generic isomorphism: for a generic isomorphism $`f : G \to G'` over $`O_K` with coordinate
algebras $`A` and $`A'`, $`\deg G' - \deg G = (2 / |G|) \chi(A, f^* A')`, where $`f^* A'` is the
image of $`A'` under the pullback by $`f`, compared with $`A` inside $`A \otimes K`.

## Main definitions

* {forward}`AddValuation.fittingIndex` applied to $`v`, $`A` and $`B`: the index
  $`\chi(A, B) \in \Gamma`, written with Fargues's degree. {forward}`AddValuation.fittingIndex_def`
  computes it for finitely generated $`A` and $`B`, and
  {forward}`AddValuation.fittingIndex_of_not_fg` gives the value $`0` otherwise.

## Main statements

* {forward}`AddValuation.fittingDegree_quotient_comap_eq_add`:
  $`\deg (A / D) = \deg (A / C) + \deg (C / D)` for finitely generated $`D \le C \le A`, and
  {forward}`AddValuation.fittingDegree_quotient_comap_ne_top`: these degrees are finite when $`D` is
  a full lattice.
* {forward}`AddValuation.fittingIndex_eq_sub`: $`\chi(A, B) = \deg (A / D) - \deg (B / D)` for every
  full lattice $`D \le A \sqcap B`.
* {forward}`AddValuation.fittingIndex_add_fittingIndex`: $`\chi(A, B) + \chi(B, C) = \chi(A, C)`.
* {forward}`AddValuation.neg_fittingIndex`, {forward}`AddValuation.fittingIndex_self`:
  $`\chi(B, A) = -\chi(A, B)` and $`\chi(A, A) = 0`.
* {forward}`AddValuation.coe_fittingIndex_of_le`: $`\chi(A, B) = \deg (A / B)` for $`B \le A`.
* {forward}`AddValuation.fittingIndex_nonneg_of_le`,
  {forward}`AddValuation.fittingIndex_eq_zero_iff_of_le`,
  {forward}`AddValuation.fittingIndex_pos_of_lt`: for $`B \le A` the index is nonnegative, and it
  vanishes only when $`B = A`, if $`v` vanishes only at units.
* {forward}`AddValuation.fittingIndex_map_subtype_range`: if $`\varphi` is an endomorphism of a
  finite free $`A` with image $`B`, then $`\chi(A, B) = v(\det \varphi)`, with $`v(\det \varphi)`
  read in $`\Gamma` through {name}`WithTop.untop₀`; this holds over any commutative ring.
* {forward}`AddValuation.fittingIndex_smul_right_self`:
  $`\chi(A, a A) = (\operatorname{rank} A) \cdot v(a)` for a finite free $`A`, and
  {forward}`AddValuation.fittingIndex_smul_right_self_of_isFullLattice`:
  $`\chi(A, a A) = (\dim V) \cdot v(a)` for a full lattice $`A`, with $`v(a)` read in $`\Gamma`
  through {name}`WithTop.untop₀`.

## References

* L. Fargues, _La filtration de Harder–Narasimhan pour les schémas en groupes finis et plats_,
  J. reine angew. Math. 645 (2010), 1–39, §2 and §3, Définitions 4 and 5.
-/

public section

open Module LinearMap TauCeti

open scoped Pointwise

namespace AddValuation

section Definition

variable {R V Γ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup Γ]
  [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AddValuation R (WithTop Γ))

open Classical in
/-- *Fargues's index* $`\chi(A, B)` of two submodules: the degree
({name}`AddValuation.fittingDegree`) of $`A / (A \sqcap B)` minus that of $`B / (A \sqcap B)`, each
read in {lean}`Γ` through {name}`WithTop.untop₀`, and $`0` if {lean}`A` or {lean}`B` is not finitely
generated. For full lattices over a valuation ring both degrees are finite, and this is Fargues's
index of the lattices ({forward}`AddValuation.fittingIndex_eq_sub`). -/
noncomputable def fittingIndex (A B : Submodule R V) : Γ :=
  if h : A.FG ∧ B.FG then
    haveI : Module.Finite R A := .of_fg h.1
    haveI : Module.Finite R B := .of_fg h.2
    (v.fittingDegree (A ⧸ B.comap A.subtype)).untop₀ -
      (v.fittingDegree (B ⧸ A.comap B.subtype)).untop₀
  else 0

/-- For finitely generated {lean}`A` and {lean}`B`, $`\chi(A, B)` is the degree of
$`A / (A \sqcap B)` minus that of $`B / (A \sqcap B)`. -/
theorem fittingIndex_def (A B : Submodule R V) [Module.Finite R A] [Module.Finite R B] :
    v.fittingIndex A B = (v.fittingDegree (A ⧸ B.comap A.subtype)).untop₀ -
      (v.fittingDegree (B ⧸ A.comap B.subtype)).untop₀ := by
  have hA : A.FG := Module.Finite.iff_fg.1 ‹_›
  have hB : B.FG := Module.Finite.iff_fg.1 ‹_›
  simp only [fittingIndex, hA, hB, and_self, ↓reduceDIte]

/-- If {lean}`A` or {lean}`B` is not finitely generated, the index $`\chi(A, B)` is $`0` by
convention. -/
theorem fittingIndex_of_not_fg {A B : Submodule R V} (h : ¬(A.FG ∧ B.FG)) :
    v.fittingIndex A B = 0 :=
  dite_eq_right h

/-- Exchanging the two submodules negates the index: $`\chi(B, A) = -\chi(A, B)`. -/
theorem neg_fittingIndex (A B : Submodule R V) : -v.fittingIndex A B = v.fittingIndex B A := by
  by_cases hA : A.FG <;> by_cases hB : B.FG <;> simp [fittingIndex, hA, hB]

/-- A submodule has index zero in itself. -/
@[simp]
theorem fittingIndex_self (A : Submodule R V) : v.fittingIndex A A = 0 := by
  unfold fittingIndex
  split_ifs <;> simp

/-- For finitely generated $`B \le A`, $`\chi(A, B)` is the degree of $`A / B`, read in {lean}`Γ`.
-/
theorem fittingIndex_of_le (hv : ∀ x, 0 ≤ v x) {A B : Submodule R V} [Module.Finite R A]
    [Module.Finite R B] (h : B ≤ A) :
    v.fittingIndex A B = (v.fittingDegree (A ⧸ B.comap A.subtype)).untop₀ := by
  have : Subsingleton (B ⧸ A.comap B.subtype) := by
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
    exact h
  rw [fittingIndex_def, v.fittingDegree_eq_zero_of_subsingleton hv (M := B ⧸ A.comap B.subtype),
    WithTop.untop₀_zero, sub_zero]

/-- For finitely generated $`B \le A`, the index $`\chi(A, B)` is nonnegative. -/
theorem fittingIndex_nonneg_of_le (hv : ∀ x, 0 ≤ v x) {A B : Submodule R V} [Module.Finite R A]
    [Module.Finite R B] (h : B ≤ A) : 0 ≤ v.fittingIndex A B := by
  rw [v.fittingIndex_of_le hv h, WithTop.untop₀_nonneg]
  exact v.fittingDegree_nonneg hv

/-- *Fargues's index is a determinant.* If {lean}`φ` is an endomorphism of a finite free submodule
{lean}`A` with image $`B`, then $`\chi(A, B) = v(\det \varphi)`, with $`v(\det \varphi)` read in
{lean}`Γ` through {name}`WithTop.untop₀`. When $`\det \varphi \ne 0` this is the valuation of
$`\det \varphi`; otherwise both sides are $`0`. -/
theorem fittingIndex_map_subtype_range (hv : ∀ x, 0 ≤ v x) {A : Submodule R V} [Module.Free R A]
    [Module.Finite R A] (φ : Module.End R A) :
    v.fittingIndex A ((LinearMap.range φ).map A.subtype) = (v (LinearMap.det φ)).untop₀ := by
  have : Module.Finite R ↥((LinearMap.range φ).map A.subtype) :=
    .of_fg ((LinearMap.range_eq_map φ ▸ Module.Finite.fg_top.map φ).map A.subtype)
  rw [v.fittingIndex_of_le hv (Submodule.map_subtype_le _ _),
    v.fittingDegree_congr (Submodule.quotEquivOfEq _ (LinearMap.range φ)
      (Submodule.comap_map_eq_of_injective A.injective_subtype _)),
    v.fittingDegree_eq_of_fittingIdeal_eq_span hv φ.fittingIdeal_coker_zero_eq_span_det]

/-- *The index of a homothety.* For a finite free submodule {lean}`A` and $`a \in R`,
$`\chi(A, a A) = (\operatorname{rank} A) \cdot v(a)`, with $`v(a)` read in {lean}`Γ` through
{name}`WithTop.untop₀`, so that both sides are $`0` when $`a = 0`. -/
theorem fittingIndex_smul_right_self (hv : ∀ x, 0 ≤ v x) {A : Submodule R V} [Module.Free R A]
    [Module.Finite R A] (a : R) :
    v.fittingIndex A (a • A) = Module.finrank R A • (v a).untop₀ := by
  have h : a • A = (LinearMap.range (a • LinearMap.id : Module.End R A)).map A.subtype := by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, y.property, rfl⟩
  rw [h, v.fittingIndex_map_subtype_range hv, LinearMap.det_smul, LinearMap.det_id, mul_one,
    map_pow]
  induction v a with
  | top => cases Module.finrank R A <;> simp [succ_nsmul]
  | coe g => rw [← WithTop.coe_nsmul, WithTop.untop₀_coe, WithTop.untop₀_coe]

end Definition

section ValuationRing

variable {R K V Γ : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AddValuation R (WithTop Γ))
  {A B C D : Submodule R V}

variable (K) in
/-- The quotient of a finitely generated submodule {lean}`A` of {lean}`V` by its intersection with a
full lattice {lean}`D` has finite degree. -/
theorem fittingDegree_quotient_comap_ne_top (hsupp : ∀ x, v x = ⊤ → x = 0)
    [Module.Finite R A] [D.IsFullLattice K] :
    v.fittingDegree (A ⧸ D.comap A.subtype) ≠ ⊤ := by
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  have := Submodule.finitePresentation_quotient_comap_subtype_of_valuationRing
    (Module.Finite.iff_fg.1 ‹Module.Finite R A›) (Submodule.IsLattice.fg K D)
  refine (v.fittingDegree_ne_top_iff hsupp).2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨r, hr, hrx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K D
    Submodule.IsFullLattice.span_eq_top (x : V)
  refine ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, ?_⟩
  rw [Submonoid.mk_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hrx

/-- *The degree is additive along a chain of submodules.* For finitely generated submodules
$`D \le C \le A` of a torsion-free module, $`\deg (A / D) = \deg (A / C) + \deg (C / D)`. -/
theorem fittingDegree_quotient_comap_eq_add (hv : ∀ x, 0 ≤ v x)
    [Module.IsTorsionFree R V] [Module.Finite R A] [Module.Finite R C] (hD : D.FG) (hDC : D ≤ C)
    (hCA : C ≤ A) :
    v.fittingDegree (A ⧸ D.comap A.subtype) =
      v.fittingDegree (A ⧸ C.comap A.subtype) + v.fittingDegree (C ⧸ D.comap C.subtype) := by
  have hC : C.FG := Module.Finite.iff_fg.1 ‹_›
  have := Submodule.finitePresentation_quotient_comap_subtype_of_valuationRing hC hD
  have := Submodule.finitePresentation_quotient_comap_subtype_of_valuationRing
    (Module.Finite.iff_fg.1 ‹Module.Finite R A›) hC
  -- The cokernel sequence `0 → C ⧸ D → A ⧸ D → A ⧸ C → 0` of `D → C → A`.
  let f := Submodule.inclusion hDC
  let g := Submodule.inclusion hCA
  have hf : LinearMap.range f = D.comap C.subtype := Submodule.range_inclusion _ _ _
  have hg : LinearMap.range g = C.comap A.subtype := Submodule.range_inclusion _ _ _
  -- `g ∘ₗ f` is by definition the inclusion `D → A`.
  have hgf : LinearMap.range (g ∘ₗ f) = D.comap A.subtype :=
    Submodule.range_inclusion _ _ (hDC.trans hCA)
  have := Module.FinitePresentation.of_equiv (Submodule.quotEquivOfEq _ _ hf.symm)
  have := Module.FinitePresentation.of_equiv (Submodule.quotEquivOfEq _ _ hg.symm)
  rw [← v.fittingDegree_congr (Submodule.quotEquivOfEq _ _ hgf),
    ← v.fittingDegree_congr (Submodule.quotEquivOfEq _ _ hg),
    ← v.fittingDegree_congr (Submodule.quotEquivOfEq _ _ hf)]
  exact (v.fittingDegree_eq_add_of_exact hv
    (f.cokerToCokerComp_injective g (Submodule.inclusion_injective hCA))
    (Submodule.factor_surjective _) (f.exact_cokerToCokerComp_factor g)).trans (add_comm _ _)

/-- *Fargues's index may be computed with any common full sublattice.* For finitely generated
{lean}`A` and {lean}`B` and a full lattice $`D \le A \sqcap B`,
$`\chi(A, B) = \deg (A / D) - \deg (B / D)`. -/
theorem fittingIndex_eq_sub (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, v x = ⊤ → x = 0)
    [Module.Finite R A] [Module.Finite R B] [D.IsFullLattice K] (hDA : D ≤ A) (hDB : D ≤ B) :
    v.fittingIndex A B = (v.fittingDegree (A ⧸ D.comap A.subtype)).untop₀ -
      (v.fittingDegree (B ⧸ D.comap B.subtype)).untop₀ := by
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  have hD := Submodule.IsLattice.fg K D
  have hA : A.FG := Module.Finite.iff_fg.1 ‹_›
  have hB : B.FG := Module.Finite.iff_fg.1 ‹_›
  have : A.IsFullLattice K := Submodule.IsFullLattice.of_le_of_fg K hDA hA
  have : B.IsFullLattice K := Submodule.IsFullLattice.of_le_of_fg K hDB hB
  have : Module.Finite R ↥(A ⊓ B) := .of_fg (hA.inf_of_valuationRing hB)
  have hA := fittingDegree_quotient_comap_eq_add v hv hD (le_inf hDA hDB) inf_le_left
  have hB := fittingDegree_quotient_comap_eq_add v hv hD (le_inf hDA hDB) inf_le_right
  -- Intersecting with `A` (resp. `B`) does not change the submodule of `A` (resp. `B`).
  rw [v.fittingDegree_congr (Submodule.quotEquivOfEq ((A ⊓ B).comap A.subtype) (B.comap A.subtype)
    (by rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]))] at hA
  rw [v.fittingDegree_congr (Submodule.quotEquivOfEq ((A ⊓ B).comap B.subtype) (A.comap B.subtype)
    (by rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]))] at hB
  rw [hA, hB, WithTop.untop₀_add (fittingDegree_quotient_comap_ne_top K v hsupp)
      (fittingDegree_quotient_comap_ne_top K v hsupp),
    WithTop.untop₀_add (fittingDegree_quotient_comap_ne_top K v hsupp)
      (fittingDegree_quotient_comap_ne_top K v hsupp), fittingIndex_def]
  abel

/-- *Fargues's index is additive.* For full lattices {lean}`A`, {lean}`B` and {lean}`C`,
$`\chi(A, B) + \chi(B, C) = \chi(A, C)`. -/
theorem fittingIndex_add_fittingIndex (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, v x = ⊤ → x = 0)
    [A.IsFullLattice K] [B.IsFullLattice K] [C.IsFullLattice K] :
    v.fittingIndex A B + v.fittingIndex B C = v.fittingIndex A C := by
  have := Submodule.IsLattice.finite K A
  have := Submodule.IsLattice.finite K B
  have := Submodule.IsLattice.finite K C
  have hDA : A ⊓ B ⊓ C ≤ A := inf_le_left.trans inf_le_left
  have hDB : A ⊓ B ⊓ C ≤ B := inf_le_left.trans inf_le_right
  have hDC : A ⊓ B ⊓ C ≤ C := inf_le_right
  rw [fittingIndex_eq_sub (K := K) v hv hsupp hDA hDB,
    fittingIndex_eq_sub (K := K) v hv hsupp hDB hDC,
    fittingIndex_eq_sub (K := K) v hv hsupp hDA hDC]
  abel

/-- For a full lattice $`B \le A`, Fargues's index $`\chi(A, B)` is the degree of $`A / B`. -/
theorem coe_fittingIndex_of_le (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, v x = ⊤ → x = 0)
    [Module.Finite R A] [B.IsFullLattice K] (h : B ≤ A) :
    (v.fittingIndex A B : WithTop Γ) = v.fittingDegree (A ⧸ B.comap A.subtype) := by
  have := Submodule.IsLattice.finite K B
  rw [v.fittingIndex_of_le hv h,
    WithTop.coe_untop₀_of_ne_top (fittingDegree_quotient_comap_ne_top K v hsupp)]

/-- For a full lattice $`B \le A`, the index $`\chi(A, B)` vanishes only when $`B = A`, if {lean}`v`
vanishes only at units. -/
theorem fittingIndex_eq_zero_iff_of_le (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, v x = ⊤ → x = 0)
    (hunit : ∀ x, v x = 0 → IsUnit x) [Module.Finite R A] [B.IsFullLattice K] (h : B ≤ A) :
    v.fittingIndex A B = 0 ↔ B = A := by
  rw [← WithTop.coe_eq_zero, v.coe_fittingIndex_of_le (K := K) hv hsupp h,
    v.fittingDegree_eq_zero_iff hv hunit, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top]
  exact ⟨fun h' ↦ le_antisymm h h', fun h' ↦ h'.ge⟩

/-- For a full lattice $`B < A`, the index $`\chi(A, B)` is positive, if {lean}`v` vanishes only at
units. -/
theorem fittingIndex_pos_of_lt (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, v x = ⊤ → x = 0)
    (hunit : ∀ x, v x = 0 → IsUnit x) [Module.Finite R A] [B.IsFullLattice K] (h : B < A) :
    0 < v.fittingIndex A B := by
  have := Submodule.IsLattice.finite K B
  refine (v.fittingIndex_nonneg_of_le hv h.le).lt_of_ne fun h0 ↦ h.ne ?_
  exact (v.fittingIndex_eq_zero_iff_of_le (K := K) hv hsupp hunit h.le).1 h0.symm

/-- *The index of a homothety of a full lattice.* For a full lattice {lean}`A` and $`a \in R`,
$`\chi(A, a A) = (\dim V) \cdot v(a)`, with $`v(a)` read in {lean}`Γ` through
{name}`WithTop.untop₀`, so that both sides are $`0` when $`a = 0`; with $`v(p) = 1`,
$`\chi(A, p^k A) = k \cdot \dim V`. -/
theorem fittingIndex_smul_right_self_of_isFullLattice (hv : ∀ x, 0 ≤ v x) [A.IsFullLattice K]
    (a : R) : v.fittingIndex A (a • A) = Module.finrank K V • (v a).untop₀ := by
  have := Submodule.IsLattice.free_of_valuationRing K A
  have := Submodule.IsLattice.finite K A
  rw [v.fittingIndex_smul_right_self hv, Submodule.IsFullLattice.finrank_eq K A]

end ValuationRing

end AddValuation
