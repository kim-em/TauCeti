/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicativity of the $`U_t` operators at pro-$`p` Iwahori level

Let $`K` be a valued field with valuation subring $`A` and let
$`I_1 \subseteq \operatorname{GL}_m(K)` be the image of the pro-$`p` Iwahori subgroup
{name}`TauCeti.iwahoriOne` (for $`m` and $`A`). A diagonal matrix
{name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`t`
($`t : m \to K^x`) is _dominant_ if its diagonal entries have weakly increasing multiplicative
valuations along the index order:
$`i \le j \to \operatorname{val}_A(t(i)) \le \operatorname{val}_A(t(j))`. These form the submonoid
$`\operatorname{dominantDiagSubmonoid}(m) \subseteq \operatorname{GL}_m(K)`.

By {name}`ValuationSubring.exists_map_iwahoriOne_split`, $`I_1` splits uniformly along all pairs of
dominant diagonal matrices. For a smooth $`R`-linear representation $`\rho` of
$`\operatorname{GL}_m(K)` on an $`R`-module $`V` over any commutative ring $`R` in which the
pro-order of the compact subgroup $`I_1` is invertible, specializing
{name}`Representation.uOperatorHom` yields a monoid homomorphism from
{name}`Valuation.dominantDiagSubmonoid` (for the valuation of $`A` and for $`m`) to
{name}`Module.End` $`R` $`(V^{I_1})` sending $`t` to $`U_t`, and in particular
$`U_{\operatorname{diag}(t)}(U_{\operatorname{diag}(t')}(v)) = U_{\operatorname{diag}(t \cdot t')}(v)`
on $`V^{I_1}`.

## Main results

* {forward}`Representation.iwahoriUOperatorHom`: the monoid homomorphism from
  {name}`Valuation.dominantDiagSubmonoid` (for the valuation of $`A` and for $`m`) to
  $`\operatorname{End}_R(V^{I_1})` sending each dominant diagonal matrix to its pro-$`p` Iwahori
  $`U`-operator.
* {forward}`Representation.iwahoriUOperatorHom_apply`: identifies the value of
  {forward}`Representation.iwahoriUOperatorHom` for $`\rho` and hI at $`t` with the value of
  {name}`Representation.invariantsUOperator` for $`\rho` and hI at $`t`.
* {forward}`Representation.coe_iwahoriUOperatorHom_apply`: identifies the coerced value of
  {forward}`Representation.iwahoriUOperatorHom` for $`\rho` and hI at $`t` on an invariant vector
  with {name}`Representation.uOperator` for $`\rho` and hI at $`t`.
* {forward}`Representation.uOperator_comm_iwahori`: the pro-$`p` Iwahori $`U`-operators for dominant
  diagonal matrices commute on $`I_1`-invariant vectors.
* {forward}`Representation.uOperator_diagGL_uOperator_diagGL_apply`:
  $`U_{\operatorname{diag}(t)} \circ U_{\operatorname{diag}(t')} = U_{\operatorname{diag}(t \cdot t')}`
  on $`I_1`-invariants for dominant $`t`, $`t'`.
* {forward}`Representation.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator`: for
  dominant $`t`, the double coset operator $`[I_1 t I_1]` is $`\deg(t) \cdot U_t` on
  $`I_1`-invariants, where
  $`\deg(t) = \prod_{i < j} [\mathcal{O} : \{x \mid v(x) \le v(t(i) / t(j))\}]` is the number of
  cosets $`h I_1` in $`I_1 t I_1`.
* {forward}`Representation.doubleCosetOperator_diagGL_ite_apply`: for a uniformizer $`\varpi` and a
  downward-closed predicate $`P : m \to \operatorname{Prop}`,
  $`[I_1 t I_1] v = q^{\operatorname{card}\{i \mid P(i)\} \cdot \operatorname{card}\{i \mid \neg P(i)\}} \cdot U_t v`
  for $`t(i) = \text{if } P(i) \text{ then } \varpi \text{ else } 1`.
* {forward}`Representation.doubleCosetOperator_diagGL_mulSingle_bot_apply`: specializing $`P` to
  $`(\cdot = \bot)` gives
  $`[I_1 \operatorname{diag}(\varpi, 1, \ldots, 1) I_1] v = q^{\operatorname{card}(m) - 1} \cdot U_t v`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from
  [src/Lib/LocalGL/Iwahori/ParahoricStructure.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean)
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the
  source's lemma composing compact means of diagonal matrices; and, for the double coset operator,
  from
  [src/Lib/LocalGL/Iwahori/HeckeDegrees.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean):
  the source's lemma identifying the Hecke operator of an Iwahori double coset with the Iwahori
  degree times a scalar action and the source's lemma on the Hecke coset of the single-entry
  diagonal matrix.
-/

public section

open Matrix

namespace Representation

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]
  {m : Type*} [Fintype m] [LinearOrder m]

/-- For a smooth {lean}`R`-linear representation {lean}`ρ` of $`\operatorname{GL}_m(K)` such that
the pro-$`p` Iwahori subgroup $`I_1` is compact with pro-order invertible in {lean}`R`, this is the
monoid homomorphism from dominant diagonal matrices (those
{name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`t` with weakly
increasing multiplicative valuations
$`i \le j \to \operatorname{val}_A(t(i)) \le \operatorname{val}_A(t(j))`) to {lean}`R`-linear
endomorphisms of $`V^{I_1}`, sending $`t` to $`U_t`. -/
noncomputable def iwahoriUOperatorHom (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))) :
    (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →*
      Module.End R (invariants (ρ.comp
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :=
  ρ.uOperatorHom _ hI ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) (by
    intro _ hg₁ _ hg₂ c hc
    obtain ⟨t, ht, rfl⟩ :=
      ((Valued.v (R := K)).valuationSubring.valuation.mem_dominantDiagSubmonoid_iff).mp hg₁
    obtain ⟨t', ht', rfl⟩ :=
      ((Valued.v (R := K)).valuationSubring.valuation.mem_dominantDiagSubmonoid_iff).mp hg₂
    obtain ⟨a, b, hcab, ha, hb⟩ :=
      (Valued.v (R := K)).valuationSubring.exists_map_iwahoriOne_split hc
    exact ⟨a, b, hcab, ha t ht, hb t' ht'⟩)

/-- The endomorphism {lean}`ρ.iwahoriUOperatorHom hI t` on $`V^{I_1}` equals
{lean}`ρ.invariantsUOperator _ hI t`.
-/
@[simp]
theorem iwahoriUOperatorHom_apply (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) :
    ρ.iwahoriUOperatorHom hI t = ρ.invariantsUOperator _ hI t := by
  simp [iwahoriUOperatorHom]

/-- Coercing the value of {lean}`ρ.iwahoriUOperatorHom hI t` on an $`I_1`-invariant vector back to
{lean}`V` gives the ambient operator {lean}`ρ.uOperator _ hI t` applied to the same vector. -/
theorem coe_iwahoriUOperatorHom_apply (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    (v : invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriUOperatorHom hI t v : V) = ρ.uOperator _ hI t v := by
  simp only [iwahoriUOperatorHom_apply, coe_invariantsUOperator_apply]

/-- For a smooth {lean}`R`-linear representation {lean}`ρ` of $`\operatorname{GL}_m(K)` such that
the pro-$`p` Iwahori subgroup $`I_1` is compact with pro-order invertible in {lean}`R`, the pro-$`p`
Iwahori $`U`-operators for any two dominant diagonal matrices $`s, t \in T^+` commute on
$`I_1`-invariant vectors: $`U_s(U_t(v)) = U_t(U_s(v))`. -/
theorem uOperator_comm_iwahori (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (s t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.uOperator _ hI s (ρ.uOperator _ hI t v) = ρ.uOperator _ hI t (ρ.uOperator _ hI s v) := by
  have hcomm : Commute (ρ.iwahoriUOperatorHom hI s) (ρ.iwahoriUOperatorHom hI t) :=
    Commute.map ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid_mul_comm s t)
      (ρ.iwahoriUOperatorHom hI)
  simpa only [mul_apply_eq_comp, coe_iwahoriUOperatorHom_apply] using
    congrArg (fun f ↦ (f ⟨v, hv⟩ : V)) hcomm.eq

/-- For a smooth {lean}`R`-linear representation {lean}`ρ` of $`\operatorname{GL}_m(K)` such that
the pro-$`p` Iwahori subgroup $`I_1` is compact with pro-order invertible in {lean}`R`, and dominant
diagonal matrices {lean}`t`, {lean}`t'` (those with weakly increasing multiplicative valuations
along {lean}`m`), the pro-$`p` Iwahori $`U`-operators multiply on $`I_1`-invariants:
$`U_{\operatorname{diag}(t)}(U_{\operatorname{diag}(t')}(v)) = U_{\operatorname{diag}(t \cdot t')}(v)`.
-/
theorem uOperator_diagGL_uOperator_diagGL_apply (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t t' : m → Kˣ}
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    (ht' : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t' i : K))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) (ρ.uOperator _ hI
        (GeneralLinearGroup.diagonal t') v) =
      ρ.uOperator _ hI (GeneralLinearGroup.diagonal (t * t')) v := by
  rw [map_mul GeneralLinearGroup.diagonal]
  exact ρ.uOperator_uOperator_apply _ hI (fun c hc ↦ by
    obtain ⟨a, b, hcab, ha, hb⟩ :=
      (Valued.v (R := K)).valuationSubring.exists_map_iwahoriOne_split hc
    exact ⟨a, b, hcab, ha t ht, hb t' ht'⟩) hv

open scoped Pointwise in
/-- *The double coset operator of a dominant diagonal matrix.* For a smooth {lean}`R`-linear
representation {lean}`ρ` of $`\operatorname{GL}_m(K)` such that the pro-$`p` Iwahori subgroup $`I_1`
is compact with pro-order invertible in {lean}`R`, and a diagonal {lean}`t` with weakly increasing
valuations along {lean}`m`, the double coset operator
$`[I_1 t I_1] v = \sum_{h I_1 \subseteq I_1 t I_1} \rho(h) v` on an $`I_1`-invariant vector
{lean}`v` is $`\deg(t) \cdot U_t v`, where the degree
$`\deg(t) = \prod_{i < j} [\mathcal{O} : \{x \mid v(x) \le v(t(i) / t(j))\}]` is the number of
cosets $`h I_1` in $`I_1 t I_1`. -/
theorem doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ}
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) (GeneralLinearGroup.diagonal t) v =
      (∏ p : {p : m × m // p.1 < p.2},
        ((Valued.v (R := K)).valuationSubring.valuation.leAddSubgroup
          ((Valued.v (R := K)).valuationSubring.valuation
            ((t p.val.1 : K) / t p.val.2))).relIndex
          (Valued.v (R := K)).valuationSubring.toSubring.toAddSubgroup) •
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    TauCeti.relIndex_toConjAct_diagGL_smul_map_iwahoriOne _ ht]

section Uniformizer

variable (ρ : Representation R (GL m K) V) [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  (hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))))
  {ϖ : Kˣ} (hϖ_lt : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
  {v : V} (hv : v ∈ invariants (ρ.comp
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype))
include hϖ_lt hϖ_max hv

/-- On $`I_1`-invariants, the double-coset operator of
$`t(i) = \text{if } P(i) \text{ then } \varpi \text{ else } 1` ({lean}`P` downward-closed, {lean}`ϖ`
a uniformizer of $`\mathcal{O}`) equals
$`q^{\operatorname{card}\{i \mid P(i)\} \cdot \operatorname{card}\{i \mid \neg P(i)\}} \cdot U_t`.
-/
theorem doubleCosetOperator_diagGL_ite_apply (P : m → Prop) [DecidablePred P]
    (hP : ∀ ⦃a b : m⦄, a ≤ b → P b → P a) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal fun i : m ↦ if P i then ϖ else 1) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card {i : m // P i} * Fintype.card {i : m // ¬P i})) •
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal fun i : m ↦ if P i then ϖ else 1) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    ValuationSubring.relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne _ hϖ_lt hϖ_max P hP]

/-- On $`I_1`-invariants ({lean}`[OrderBot m]`), the double-coset operator of
{lean}`GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)` ({lean}`ϖ` a uniformizer of
$`\mathcal{O}`) equals
$`q^{\operatorname{card}(m) - 1} \cdot U_{\operatorname{diagonal}(\operatorname{mulSingle}(\bot, \varpi))}`.
-/
theorem doubleCosetOperator_diagGL_mulSingle_bot_apply [OrderBot m] :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card m - 1)) •
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    ValuationSubring.relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne _ hϖ_lt hϖ_max]

end Uniformizer

end Representation
