/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `IsLocalRing.residue` and `IsLocalRing.ker_residue`.
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
-- `TauCeti.GL2Borel.index_eq` computes the index of the Borel subgroup of `GL₂(𝔽_q)`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Iwahori subgroups of $`\operatorname{GL}_m` over a local ring

For a commutative local ring $`R` with maximal ideal $`\mathfrak{m}` and residue field $`k`, the
*Iwahori subgroup* $`\operatorname{Iw} \subseteq \operatorname{GL}_m(R)` consists of the invertible
matrices that are upper triangular modulo $`\mathfrak{m}`, and the *pro-$`p` Iwahori subgroup*
$`\operatorname{Iw}_1 \subseteq \operatorname{Iw}` of those that are upper unitriangular modulo
$`\mathfrak{m}`. When $`R` is the valuation ring of a nonarchimedean local field, these are the
Iwahori and pro-$`p` Iwahori subgroups of $`\operatorname{GL}_m(R)`, the local factors of the
Iwahori-type levels of automorphic forms and of locally symmetric spaces.

They are the upper-triangular and upper-unitriangular congruence subgroups modulo $`\mathfrak{m}`,
so they inherit the API of {name}`TauCeti.upperTriangularCongruenceSubgroup`. Since $`\mathfrak{m}`
is the Jacobson radical, reduction to $`\operatorname{GL}_m(k)` is surjective, and this file
computes in terms of the residue field:

* $`\operatorname{Iw}` and $`\operatorname{Iw}_1` are the preimages of the upper-triangular and
  upper-unitriangular subgroups of $`\operatorname{GL}_m(k)` under the residue map;
* $`[\operatorname{GL}_m(R) : \operatorname{Iw}]` is the index of the upper-triangular subgroup of
  $`\operatorname{GL}_m(k)`, the number of complete flags in $`k^m`; for $`m = 2` and $`\#k = q` it
  is $`q + 1`;
* the diagonal modulo $`\mathfrak{m}` identifies $`\operatorname{Iw} / \operatorname{Iw}_1` with
  $`m \to k^x`, so $`[\operatorname{Iw} : \operatorname{Iw}_1] = (q - 1)^{\#m}`.

## Main declarations

* {forward}`TauCeti.iwahori`, {forward}`TauCeti.iwahoriOne`: the subgroups $`\operatorname{Iw}` and
  $`\operatorname{Iw}_1` of $`\operatorname{GL}_m(R)`.
* {forward}`TauCeti.comap_generalLinearGroupMap_residue_upperTriangularGroup`: $`\operatorname{Iw}`
  is the preimage of the upper-triangular subgroup of $`\operatorname{GL}_m(k)`.
* {forward}`TauCeti.index_iwahori`: $`[\operatorname{GL}_m(R) : \operatorname{Iw}]` is the index of
  the upper-triangular subgroup of $`\operatorname{GL}_m(k)`.
* {forward}`TauCeti.index_iwahori_eq_qFactorial`: $`[\operatorname{GL}_m(R) : \operatorname{Iw}]` is
  the q-factorial of $`\#m`.
* {forward}`TauCeti.index_iwahori_fin_two`: $`[\operatorname{GL}_2(R) : \operatorname{Iw}] = q + 1`.
* {forward}`TauCeti.iwahoriQuotientEquiv`:
  $`\operatorname{Iw} / \operatorname{Iw}_1 \simeq_{*} (m \to k^\times)`.
* {forward}`TauCeti.relIndex_iwahoriOne_iwahori`:
  $`[\operatorname{Iw} : \operatorname{Iw}_1] = (q - 1)^{\#m}`.
* {forward}`TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot`: $`\operatorname{Iw}_1` lies in
  the line-stabilizer parahoric subgroup
  $`\operatorname{parahoricSubgroup}(i \mapsto \operatorname{decide}(i = \bot), \mathfrak{m})`.
* {forward}`TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero`: an element of the line-stabilizer
  parahoric subgroup ($`g i \bot \in \mathfrak{m}` for $`i \ne \bot`) can be left-multiplied by an
  element of $`\operatorname{Iw}_1` to clear its $`\bot`-row off the diagonal.

## Implementation notes

Mathlib defines {name}`IsLocalRing.ResidueField` $`R` as $`R / \operatorname{maximalIdeal}(R)`, with
{name}`IsLocalRing.residue` $`R` the quotient map ({name}`IsLocalRing.residue_def`). The results for
the general congruence subgroups modulo $`\operatorname{maximalIdeal}(R)` are stated over
$`R / \operatorname{maximalIdeal}(R)`; this file restates them over
{name (full := IsLocalRing.ResidueField)}`ResidueField` $`R` through this definitional
identification, where the residue field structure ({name}`Field`, {name}`Finite`) lives.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), §5.2.1.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965).
* {forward}`Antitone.iwahoriOne_le_parahoricSubgroup` is adapted from
  [New.proIwahori_le_blockParahoric][QuadraticRelation-139] in
  [grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean][QuadraticRelation] of lsernau/grh-lean
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC).
* {forward}`TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero` is adapted from
  the source's first-row clearing lemma in
  [grh/src/Lib/LocalGL/Iwahori/SphericalExponents.lean][SphericalExponents] of lsernau/grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized here
  to an arbitrary commutative local ring $`R` and finite linearly ordered index type $`m`.

[QuadraticRelation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean
[QuadraticRelation-139]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean#L139
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SphericalExponents]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/SphericalExponents.lean
-/

public section

namespace TauCeti

open Matrix IsLocalRing UpperTriangularCongruenceSubgroup

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type*) [CommRing R] [IsLocalRing R]

/-- The *Iwahori subgroup* of $`\operatorname{GL}_m(R)` for a local ring {lean}`R`: the invertible
matrices that are upper triangular modulo the maximal ideal. -/
abbrev iwahori : Subgroup (GL m R) :=
  upperTriangularCongruenceSubgroup m (maximalIdeal R)

/-- The *pro-$`p` Iwahori subgroup* of $`\operatorname{GL}_m(R)` for a local ring {lean}`R`: the
invertible matrices that are upper unitriangular modulo the maximal ideal. -/
abbrev iwahoriOne : Subgroup (GL m R) :=
  upperUnitriangularCongruenceSubgroup m (maximalIdeal R)

variable {m R}

/-- The pro-$`p` Iwahori subgroup lies in the Iwahori subgroup. -/
theorem iwahoriOne_le_iwahori : iwahoriOne m R ≤ iwahori m R :=
  upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup

/-- For any antitone labelling $`\tau : m \to \alpha`, the pro-$`p` Iwahori subgroup
{lean}`iwahoriOne m R` is contained in
$`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(R))`. -/
theorem _root_.Antitone.iwahoriOne_le_parahoricSubgroup {α : Type*} [LinearOrder α] {τ : m → α}
    (hτ : Antitone τ) :
    iwahoriOne m R ≤ parahoricSubgroup τ (maximalIdeal R) :=
  iwahoriOne_le_iwahori.trans
    (hτ.upperTriangularCongruenceSubgroup_le_parahoricSubgroup (maximalIdeal R))

/-- For a linearly ordered type with bottom element $`\bot`, the indicator
{lean}`fun i : m ↦ decide (i = ⊥)` is antitone, so {lean}`iwahoriOne m R` lies in the
line-stabilizer parahoric subgroup
$`\operatorname{parahoricSubgroup}(i \mapsto \operatorname{decide}(i = \bot), \operatorname{maximalIdeal}(R))`.
-/
theorem iwahoriOne_le_parahoricSubgroup_decide_eq_bot [OrderBot m] :
    iwahoriOne m R ≤ parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (maximalIdeal R) :=
  Antitone.iwahoriOne_le_parahoricSubgroup fun _ b hab ↦ by
    by_cases hb : b = ⊥
    · subst hb; simp [le_bot_iff.mp hab]
    · simp [hb]

/-- The Iwahori subgroup is the preimage of the upper-triangular subgroup of $`\operatorname{GL}_m`
of the residue field. -/
theorem comap_generalLinearGroupMap_residue_upperTriangularGroup :
    (upperTriangularGroup m (ResidueField R)).comap (GeneralLinearGroup.map (residue R)) =
      iwahori m R := by
  rw [comap_generalLinearGroupMap_upperTriangularGroup, ker_residue]

/-- The pro-$`p` Iwahori subgroup is the preimage of the upper-unitriangular subgroup of
$`\operatorname{GL}_m` of the residue field. -/
theorem comap_generalLinearGroupMap_residue_upperUnitriangularGroup :
    (upperUnitriangularGroup m (ResidueField R)).comap (GeneralLinearGroup.map (residue R)) =
      iwahoriOne m R := by
  rw [comap_generalLinearGroupMap_upperUnitriangularGroup, ker_residue]

/-- The index of the Iwahori subgroup in $`\operatorname{GL}_m(R)` is the index of the
upper-triangular subgroup in $`\operatorname{GL}_m` of the residue field. -/
theorem index_iwahori :
    (iwahori m R).index = (upperTriangularGroup m (ResidueField R)).index :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  index_upperTriangularCongruenceSubgroup (ringJacobson_eq_maximalIdeal R).ge

/-- The index of the pro-$`p` Iwahori subgroup in $`\operatorname{GL}_m(R)` is the index of the
upper-unitriangular subgroup in $`\operatorname{GL}_m` of the residue field. -/
theorem index_iwahoriOne :
    (iwahoriOne m R).index = (upperUnitriangularGroup m (ResidueField R)).index :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  index_upperUnitriangularCongruenceSubgroup (ringJacobson_eq_maximalIdeal R).ge

variable (m R) in
/-- The Iwahori index over a local ring with finite residue field of size $`q` is the
q-factorial of the matrix size. Taking the order dual of the index type gives the same
formula for lower-triangular reduction. -/
theorem index_iwahori_eq_qFactorial [Finite (ResidueField R)] :
    (iwahori m R).index = qFactorial (Nat.card (ResidueField R)) (Fintype.card m) := by
  rw [index_iwahori, index_upperTriangularGroup_eq_qFactorial]

/-- For a finite residue field with $`q` elements, the Iwahori subgroup of $`\operatorname{GL}_2(R)`
has index $`q + 1`, the number of points of the projective line over the residue field. -/
theorem index_iwahori_fin_two [Finite (ResidueField R)] :
    (iwahori (Fin 2) R).index = Nat.card (ResidueField R) + 1 := by
  have := Fintype.ofFinite (ResidueField R)
  rw [index_iwahori, GL2Borel.index_eq, Nat.card_eq_fintype_card]

variable (m R) in
/-- The diagonal modulo the maximal ideal identifies the quotient of the Iwahori subgroup by the
pro-$`p` Iwahori subgroup with $`m \to k^x`, for the residue field $`k`. -/
noncomputable def iwahoriQuotientEquiv :
    iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R) ≃* (m → (ResidueField R)ˣ) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  quotientEquiv (ringJacobson_eq_maximalIdeal R).ge

/-- The identification of the Iwahori quotient sends a class to the diagonal entries of a
representative, reduced to the residue field. -/
@[simp]
theorem iwahoriQuotientEquiv_mk_apply_val (g : iwahori m R) (i : m) :
    ((iwahoriQuotientEquiv m R
        (g : iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R)) i : (ResidueField R)ˣ) :
      ResidueField R) = residue R (((g : GL m R) : Matrix m m R) i i) := by
  -- `iwahoriQuotientEquiv` is `quotientEquiv` with its codomain restated over `ResidueField R`,
  -- which is `R ⧸ maximalIdeal R` by definition; `change` states the goal over the quotient.
  change ((quotientEquiv _ (g : iwahori m R ⧸ _) i : (R ⧸ maximalIdeal R)ˣ) : R ⧸ maximalIdeal R) =
    residue R _
  rw [quotientEquiv_mk, diag_apply_val, residue_def]

/-- The index of the pro-$`p` Iwahori subgroup in the Iwahori subgroup is $`(q - 1)^{\#m}`, where
$`q` is the cardinality of the residue field. -/
theorem relIndex_iwahoriOne_iwahori :
    (iwahoriOne m R).relIndex (iwahori m R) = (Nat.card (ResidueField R) - 1) ^ Fintype.card m := by
  rw [← Nat.card_units]
  -- `(ResidueField R)ˣ` is `(R ⧸ maximalIdeal R)ˣ`, as `ResidueField R` is `R ⧸ maximalIdeal R`
  -- by definition.
  exact relIndex_upperUnitriangularCongruenceSubgroup_upperTriangularCongruenceSubgroup
    (ringJacobson_eq_maximalIdeal R).ge

/-- *Clearing the $`\bot`-row in the line-stabilizer parahoric.* Over a commutative local ring
{lean}`R`, if {lean}`g : GL m R` lies in the parahoric subgroup
$`\operatorname{parahoricSubgroup}(i \mapsto \operatorname{decide}(i = \bot), \mathfrak{m})` (so
$`g i \bot \in \mathfrak{m}` for all $`i \ne \bot`), then there exists
$`u \in \operatorname{iwahoriOne}(m, R)` such that the $`\bot`-row of $`u \cdot g` vanishes off
$`(\bot, \bot)`. -/
theorem exists_mem_iwahoriOne_mul_row_bot_eq_zero [OrderBot m] {g : GL m R}
    (hg : g ∈ parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (maximalIdeal R)) :
    ∃ u ∈ iwahoriOne m R, ∀ j ≠ (⊥ : m), ((u * g : GL m R) : Matrix m m R) ⊥ j = 0 := by
  obtain ⟨r, hr_inv, hr⟩ := Matrix.GeneralLinearGroup.exists_isUnit_inv_apply_and_apply g ⊥
  rw [mem_parahoricSubgroup] at hg
  have hr_eq : r = ⊥ := by
    by_contra hne
    exact (mem_maximalIdeal _).mp (hg r ⊥ (by simp [hne])) hr
  subst hr_eq
  obtain ⟨u, hu, hrow⟩ := exists_mem_upperUnitriangularGroup_mul_row_bot_eq_zero hr_inv
  exact ⟨u, upperUnitriangularGroup_le_upperUnitriangularCongruenceSubgroup hu, hrow⟩

end TauCeti
