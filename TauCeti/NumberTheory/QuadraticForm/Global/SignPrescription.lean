/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FirstInequality
import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import TauCeti.NumberTheory.QuadraticForm.Global.Nonsquare
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert sign prescription

Let $`K` be a number field. *Hilbert sign prescription* (O'Meara 71:19a) says: if $`S` is a finite
set of finite places and $`T` a finite set of real places of $`K` with $`\#S + \#T` even, and
$`b \in K^x` is a nonsquare in $`K_v` for every $`v \in S` and negative at every $`w \in T`, then
some $`a \in K^x` has

$`(a_v, b_v)_v = -1` for $`v \in S \cup T`, $`(a_v, b_v)_v = 1` at every other finite and real
place.

Hilbert's product formula only says that the sign pattern of a given pair has even support; it does
not construct a pair with a prescribed pattern. The existence comes from the idele Hilbert character
$`\varphi_b(x) = \prod_v (x_v, b)_v` and the norm index theorem. For a number field $`L \supseteq K`
in which $`b` is a square, $`\varphi_b` vanishes on the principal ideles by the product formula, and
on the idele norms $`N_{L/K}(\mathbb{I}_L)` because every coordinate of an idele norm is a local
norm. If $`b` is a nonsquare somewhere then $`\ker \varphi_b` has index two, and if $`N_{L/K}(C_L)`
has index dividing two in $`C_K`, as the norm index theorem $`[C_K : N_{L/K}(C_L)] = [L : K]` gives
for $`L = K(\sqrt{b})`, then

$`\ker \varphi_b = K^x \cdot N_{L/K}(\mathbb{I}_L)`.

An idele that is a local non-norm exactly at the places of $`S \cup T` lies in $`\ker \varphi_b`,
because $`\#S + \#T` is even, so it is $`a \cdot N(y)` for some $`a \in K^x`; this $`a` has the
prescribed symbols.

This file proves the kernel description and sign prescription from Hilbert reciprocity
({name (full := TauCeti.hilbertSymbol_productFormula)}`hilbertSymbol_productFormula`) and the index
bound for one $`L`. The index bound is the Kummer case of the second fundamental inequality, the
bound $`[C_F : N_{L/F}(C_L)] \le p` for Galois extensions $`L/F` of prime degree $`p` with
$`\mu_p \subseteq F`: at $`p = 2`, together with the first inequality, it gives the norm index of
$`K(\sqrt{b})/K` in {lean}`Type`, and {name}`Shrink.ringEquiv` applied to $`K` transports sign
prescription to number fields in any universe. Finally, choosing $`b` by weak approximation gives
the version in which $`b` is not prescribed (O'Meara 71:19).

## Main results

* {forward}`TauCeti.NumberField.QuadraticForm.sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter`:
  $`K^x \cdot N_{L/K}(\mathbb{I}_L) = \ker \varphi_b`, from the index bound.
* {forward}`TauCeti.NumberField.QuadraticForm.exists_hilbertSymbol_eq_ite_of_index_dvd_two`: sign
  prescription from the index bound.
* {forward}`TauCeti.NumberField.QuadraticForm.exists_hilbertSymbol_eq_ite`: sign prescription over
  every number field.
* {forward}`TauCeti.NumberField.QuadraticForm.exists_pair_hilbertSymbol_eq_ite`: a pair $`a, b` with
  prescribed symbols at an even number of places.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, Springer (1963), 71:19 and 71:19a, with 65:21
  for the norm index.
* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, §5 and §6.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace

namespace TauCeti.NumberField.QuadraticForm

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- With no place prescribed, $`a = 1` has the prescribed symbols. -/
private theorem exists_hilbertSymbol_eq_ite_empty (b : Kˣ) :
    ∃ a : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) =
          if v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))) then -1 else 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) =
          if w ∈ (∅ : Finset {w : InfinitePlace K // w.IsReal}) then -1 else 1 :=
  ⟨1, fun v ↦ by simp, fun w ↦ by simp⟩

section Kernel

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] {b : Kˣ}

open scoped Classical in
/-- *The kernel of the idele Hilbert character.* Let $`b \in K^x` be a nonsquare at some finite
place or negative at some real place, and let {lean}`L` be a number field over {lean}`K` in which
{lean}`b` is a square. Suppose that the idele-class norm group $`N_{L/K}(C_L)` has index dividing
two in $`C_K`, as the norm index theorem gives for $`L = K(\sqrt{b})`. Then the kernel of
$`\varphi_b` is $`K^x \cdot N_{L/K}(\mathbb{I}_L)`, the subgroup of $`\mathbb{I}_K` generated by the
principal ideles and the idele norms. -/
theorem sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter (hb : IsSquare (algebraMap K L b))
    (hidx : (GlobalNumberFields.ideleClassNormMap K L).range.index ∣ 2)
    (hns : (∃ v : HeightOneSpectrum (𝓞 K), ¬IsSquare (v.unitAtFinitePlace b)) ∨
      ∃ w : {w : InfinitePlace K // w.IsReal}, embedding_of_isReal w.property (b : K) < 0) :
    IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (GlobalNumberFields.ideleNormMap K L).range =
      (ideleHilbertCharacter b).ker := by
  have hker := index_ker_ideleHilbertCharacter hns
  have : (ideleHilbertCharacter b).ker.FiniteIndex := ⟨by rw [hker]; exact two_ne_zero⟩
  refine Subgroup.eq_of_index_dvd_index
    (sup_le ?_ (range_ideleNormMap_le_ker_ideleHilbertCharacter hb)) ?_
  · rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker, ideleHilbertCharacter_unitEmbedding, hilbertSymbol_productFormula]
  · rwa [hker, ← GlobalNumberFields.index_range_ideleClassNormMap]

open scoped Classical in
/-- *Hilbert sign prescription from the norm index.* Let {lean}`L` be a number field over {lean}`K`
in which $`b \in K^x` is a square, such that $`N_{L/K}(C_L)` has index dividing two in $`C_K`. Let
{lean}`S` be a finite set of finite places at which {lean}`b` is a nonsquare and {lean}`T` a finite
set of real places at which {lean}`b` is negative, with $`\#S + \#T` even. Then some $`a \in K^x`
has Hilbert symbol $`(a, b)_v = -1` at the places of {lean}`S` and of {lean}`T`, and $`1` at every
other finite and real place. -/
theorem exists_hilbertSymbol_eq_ite_of_index_dvd_two (hb : IsSquare (algebraMap K L b))
    (hidx : (GlobalNumberFields.ideleClassNormMap K L).range.index ∣ 2)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset {w : InfinitePlace K // w.IsReal})
    (hS : ∀ v ∈ S, ¬IsSquare (v.unitAtFinitePlace b))
    (hT : ∀ w ∈ T, embedding_of_isReal w.property (b : K) < 0) (hST : Even (S.card + T.card)) :
    ∃ a : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = if v ∈ S then -1 else 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = if w ∈ T then -1 else 1 := by
  by_cases hns : (∃ v : HeightOneSpectrum (𝓞 K), ¬IsSquare (v.unitAtFinitePlace b)) ∨
      ∃ w : {w : InfinitePlace K // w.IsReal}, embedding_of_isReal w.property (b : K) < 0
  swap
  · -- If `b` is a square everywhere, no place can be prescribed.
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ hns (.inl ⟨v, hS v hv⟩)
    obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ hns (.inr ⟨w, hT w hw⟩)
    exact exists_hilbertSymbol_eq_ite_empty b
  -- An idele that is a local non-norm exactly on `S ∪ T` lies in `ker φ_b = Kˣ · N_{L/K}(𝕀_L)`.
  obtain ⟨x, hxS, hxT, hx⟩ := exists_idele_hilbertSymbol_eq_ite b S T hS hT
  have hmem : x ∈ IdeleGroup.principalSubgroup (𝓞 K) K ⊔
      (GlobalNumberFields.ideleNormMap K L).range := by
    rw [sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter hb hidx hns, MonoidHom.mem_ker,
      hx, hST.neg_one_pow]
  obtain ⟨a, haS, haT⟩ := exists_hilbertSymbol_eq_of_mem_sup_range_ideleNormMap hb hmem
  refine ⟨a, fun v ↦ (haS v).trans (hxS v), fun w ↦ ?_⟩
  rw [← hxT w, ← haT w.val, hilbertSymbol_completion_eq_unitAtRealPlace]

end Kernel

/-! ### Sign prescription over a number field -/

section Prescription

open scoped Classical in
/-- Hilbert sign prescription in {lean}`Type`, where the Kummer case of the second inequality
applies. -/
private theorem exists_hilbertSymbol_eq_ite_zero {K₀ : Type} [Field K₀] [NumberField K₀] (b : K₀ˣ)
    (S : Finset (HeightOneSpectrum (𝓞 K₀))) (T : Finset {w : InfinitePlace K₀ // w.IsReal})
    (hS : ∀ v ∈ S, ¬IsSquare (v.unitAtFinitePlace b))
    (hT : ∀ w ∈ T, embedding_of_isReal w.property (b : K₀) < 0) (hST : Even (S.card + T.card)) :
    ∃ a : K₀ˣ,
      (∀ v : HeightOneSpectrum (𝓞 K₀),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = if v ∈ S then -1 else 1) ∧
      ∀ w : {w : InfinitePlace K₀ // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = if w ∈ T then -1 else 1 := by
  by_cases hsq : IsSquare (b : K₀)
  · -- A square of `K₀` is a square at every place, so no place can be prescribed.
    have hsq' : IsSquare b := Units.isSquare_coe_iff.mp hsq
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦
      hS v hv (hsq'.map v.unitAtFinitePlace)
    obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
      (hT w hw).not_ge (hsq.map (embedding_of_isReal w.property)).nonneg
    exact exists_hilbertSymbol_eq_ite_empty b
  -- Otherwise `L = K₀(√b)` is a quadratic extension, whose norm index is `2`.
  have : Fact (¬IsSquare (b : K₀)) := ⟨hsq⟩
  let L := QuadraticAlgebra K₀ (b : K₀) 0
  have : NumberField L := NumberField.of_module_finite K₀ L
  -- The Kummer case of the second inequality and the first inequality give the norm index.
  have hidx : (GlobalNumberFields.ideleClassNormMap K₀ L).range.index = 2 :=
    ClassFieldTheory.index_range_ideleClassNormMap_eq_two K₀ L
  have hb : IsSquare (algebraMap K₀ L b) := ⟨QuadraticAlgebra.omega, by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]⟩
  exact exists_hilbertSymbol_eq_ite_of_index_dvd_two hb (hidx ▸ dvd_rfl) S T hS hT hST

open scoped Classical in
/-- *Hilbert sign prescription* (O'Meara 71:19a). Let {lean}`S` be a finite set of finite places at
which $`b \in K^x` is a nonsquare and {lean}`T` a finite set of real places at which {lean}`b` is
negative, with $`\#S + \#T` even. Then some $`a \in K^x` has Hilbert symbol $`(a, b)_v = -1` at the
places of {lean}`S` and of {lean}`T`, and $`1` at every other finite and real place. -/
theorem exists_hilbertSymbol_eq_ite (b : Kˣ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset {w : InfinitePlace K // w.IsReal})
    (hS : ∀ v ∈ S, ¬IsSquare (v.unitAtFinitePlace b))
    (hT : ∀ w ∈ T, embedding_of_isReal w.property (b : K) < 0) (hST : Even (S.card + T.card)) :
    ∃ a : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = if v ∈ S then -1 else 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = if w ∈ T then -1 else 1 := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have : NumberField (Shrink.{0} K) := .of_ringEquiv K (Shrink.{0} K) e.symm
  let ev := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  let ew := InfinitePlace.realEquivOfRingEquiv e
  let b₀ : (Shrink.{0} K)ˣ := Units.map (e.symm : K →* Shrink.{0} K) b
  have hb₀ : Units.map (e : Shrink.{0} K →* K) b₀ = b := Units.ext (e.apply_symm_apply b)
  let S₀ : Finset (HeightOneSpectrum (𝓞 (Shrink.{0} K))) := S.map ev.symm.toEmbedding
  let T₀ : Finset {w : InfinitePlace (Shrink.{0} K) // w.IsReal} := T.map ew.symm.toEmbedding
  have hS₀ (v₀ : HeightOneSpectrum (𝓞 (Shrink.{0} K))) (hv₀ : v₀ ∈ S₀) :
      ¬IsSquare (v₀.unitAtFinitePlace b₀) := by
    rw [← isSquare_unitAtFinitePlace_equivOfRingEquiv e v₀ b₀, hb₀]
    exact hS (ev v₀) (by simpa [S₀, ev] using hv₀)
  have hT₀ (w₀ : {w : InfinitePlace (Shrink.{0} K) // w.IsReal}) (hw₀ : w₀ ∈ T₀) :
      embedding_of_isReal w₀.property (b₀ : Shrink.{0} K) < 0 := by
    simpa [ew, b₀] using hT (ew w₀) (by simpa [T₀, ew] using hw₀)
  obtain ⟨a₀, haS₀, haT₀⟩ :=
    exists_hilbertSymbol_eq_ite_zero b₀ S₀ T₀ hS₀ hT₀ (by simpa [S₀, T₀] using hST)
  refine ⟨Units.map (e : Shrink.{0} K →* K) a₀, fun v ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨v₀, rfl⟩ := ev.surjective v
    rw [← hb₀, hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv e v₀ a₀ b₀, haS₀ v₀]
    simp [S₀, ev]
  · obtain ⟨w₀, rfl⟩ := ew.surjective w
    rw [← hb₀, unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ a₀,
      unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ b₀, haT₀ w₀]
    simp [T₀, ew]

open scoped Classical in
/-- *Hilbert sign prescription with a free second argument* (O'Meara 71:19). For a finite set
{lean}`S` of finite places and a finite set {lean}`T` of real places with $`\#S + \#T` even, some
$`a, b \in K^x` have Hilbert symbol $`(a, b)_v = -1` at the places of {lean}`S` and of {lean}`T`,
and $`1` at every other finite and real place. -/
theorem exists_pair_hilbertSymbol_eq_ite
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset {w : InfinitePlace K // w.IsReal})
    (hST : Even (S.card + T.card)) :
    ∃ a b : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = if v ∈ S then -1 else 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = if w ∈ T then -1 else 1 := by
  -- Weak approximation gives a `b` that is a nonsquare on `S` and negative on `T`.
  obtain ⟨b, hS, hT, -⟩ := exists_fieldUnit_not_isSquare_at_places S T
  obtain ⟨a, ha⟩ := exists_hilbertSymbol_eq_ite b S T
    (fun v hv ↦ (hS v hv).2) (fun w hw ↦ (hT w hw).1) hST
  exact ⟨a, b, ha⟩

end Prescription

end TauCeti.NumberField.QuadraticForm
