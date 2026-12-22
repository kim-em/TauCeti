/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
-- Private: functoriality of Clifford involutions and even subalgebras, grade-involution parity
-- criteria, and `Fin.snoc` linear equivalences are used only inside proofs and internal
-- constructions.
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jones quotient at $`\delta = \sqrt{2}` as an even Clifford algebra

Building on the surjective star-compatible comparison homomorphism $`F_m`, that is
{forward_lean (ns := TauCeti.TemperleyLieb)}`(evenCliffordHom m : TemperleyLieb ℂ (√2 : ℂ) m →ₐ[ℂ] EvenClifford m)`
from {module}`TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic`, this file equips the even complex
Clifford tower $`\operatorname{Cl}_m^0` with coordinate inclusions, identifies the Markov trace at
$`\delta = \sqrt{2}` with $`(\sqrt{2})^m` times $`s_m`, that is
{forward_lean (ns := TauCeti.TemperleyLieb)}`CliffordAlgebra.scalarTrace (cliffordForm m)`,
establishes positivity of the Markov Hermitian form at $`\delta = \sqrt{2}`, and identifies the
$`m`-strand Temperley–Lieb trace-radical quotient (the Jones quotient at index $`\delta^2 = 2`) with
{forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`EvenClifford m`.

* *Coordinate inclusions and Markov trace identity*: extending
  $`\mathbb{C}^m \to \mathbb{C}^{m + 1}` by zero induces injective algebra maps
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`cliffordIncl m` and
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`evenCliffordIncl m` that intertwine
  {name (full := TauCeti.TemperleyLieb.strandIncl)}`strandIncl` and
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`cliffordAdjoint`, preserve
  {name}`CliffordAlgebra.scalarTrace`, and send
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`cliffordIncl (n + 1) a * cliffordProjection (n + 2) (Fin.last n)`
  to $`2^{-1} \cdot \operatorname{cliffordIncl}(n + 1, a)` plus a term ending in the orthogonal
  generator $`c_{n + 1}`, whose scalar part vanishes by
  {name}`CliffordAlgebra.scalarTrace_map_mul_ι_eq_zero`. Hence
  $`\operatorname{evenCliffordTrace}(m, x) = (\sqrt{2})^m \cdot s_m(F_m(x))` satisfies
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`IsMarkovTrace`, and Markov uniqueness
  identifies every Markov trace at $`\sqrt{2}` with it.
* *Positivity and the trace radical*: Parseval positivity and faithfulness of
  $`s_m(a^\dagger \cdot a)` show that at $`\delta = \sqrt{2}` the Markov Hermitian form
  $`\operatorname{tr}(m, \operatorname{star}(x) \cdot x)` is positive semidefinite (the $`m = 4`
  discrete-series point $`2 \cos (\pi / 4)` of Jones's positivity theorem), and nondegeneracy of the
  scalar-trace pairing on {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`EvenClifford m`
  identifies both the Hermitian null space and {name}`LinearMap.traceRadical` of
  $`\operatorname{tr}(m)` with $`\ker(\operatorname{evenCliffordHom}(m))`.
* *Jones quotient equivalence and three-strand Jones–Wenzl vanishing*: passing to the quotient
  yields
  {forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientEvenCliffordEquiv)}`IsMarkovTrace.quotientEvenCliffordEquiv`
  of complex dimension $`2^{m - 1}` intertwining
  {name (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientStrandIncl)}`quotientStrandIncl` and
  {name (full := LinearMap.quotientTrace)}`quotientTrace`. In particular, at three strands
  ($`\dim \operatorname{TL}_3 = 5`, $`\dim \operatorname{Cl}_3^0 = 4`),
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`evenCliffordHom 3` annihilates the
  negligible Jones–Wenzl projection
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`jonesWenzl (√2 : ℂ) 3`.

## Main definitions

* {forward}`TauCeti.TemperleyLieb.cliffordExtendIsometry`,
  {forward}`TauCeti.TemperleyLieb.cliffordIncl`, and
  {forward}`TauCeti.TemperleyLieb.evenCliffordIncl`: the coordinate inclusions extending
  {forward_lean}`Fin m → ℂ` by zero.
* {forward}`TauCeti.TemperleyLieb.evenCliffordTrace`: the unnormalized Markov trace at $`\sqrt{2}`
  induced by {name}`CliffordAlgebra.scalarTrace`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientEvenCliffordEquiv`: the algebra isomorphism
  between the $`m`-strand Temperley–Lieb trace quotient at $`\sqrt{2}` and
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`EvenClifford m`.

## Main results

* {forward}`TauCeti.TemperleyLieb.cliffordIncl_injective`,
  {forward}`TauCeti.TemperleyLieb.evenCliffordIncl_injective`, and
  {forward}`TauCeti.TemperleyLieb.evenCliffordHom_strandIncl`: injectivity and tower compatibility
  of the coordinate inclusions.
* {forward}`TauCeti.TemperleyLieb.isMarkovTrace_evenCliffordTrace`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.apply_eq_mul_scalarTrace_evenCliffordHom`, and
  {forward}`TauCeti.TemperleyLieb.markovTrace_eq_mul_scalarTrace_evenCliffordHom`: the Markov-trace
  formula $`\operatorname{tr}(m, x) = (\sqrt{2})^m \cdot`
  {forward_lean (ns := TauCeti.TemperleyLieb)}`CliffordAlgebra.scalarTrace (cliffordForm m) (evenCliffordHom m x)`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_star_mul_self_nonneg_sqrt_two` and
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.traceRadical_eq_ker_evenCliffordHom`: positivity of
  the Markov Hermitian form at $`\delta = \sqrt{2}` and identification of the trace radical with
  $`\ker(\operatorname{evenCliffordHom}(m))`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientEvenCliffordEquiv_quotientStrandIncl`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientTrace_eq_mul_scalarTrace_quotientEvenCliffordEquiv`,
  and {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.finrank_quotient_traceRadical_sqrt_two`: tower,
  trace, and dimension ($`2^{m - 1}`) properties of the Jones quotient equivalence.
* {forward}`TauCeti.TemperleyLieb.exists_evenCliffordModel` and
  {forward}`TauCeti.TemperleyLieb.evenCliffordHom_jonesWenzl_three`: packaged existence theorem for
  the even Clifford model at $`\delta = \sqrt{2}` and vanishing of the three-strand Jones–Wenzl
  projection.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25.
* V. F. R. Jones, _A polynomial invariant for knots via von Neumann algebras_, Bull. Amer. Math.
  Soc. 12 (1985), 103–111.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, _Coxeter graphs and towers of algebras_,
  MSRI Publications 14, Springer, 1989.
* K. Iohara, G. I. Lehrer and R. B. Zhang, _The Jones quotients of the Temperley–Lieb algebras_,
  arXiv:1702.08128, §5.3, Theorem 5.4 and §5.4, Proposition 5.5.
* K. Iohara, G. I. Lehrer and R. B. Zhang, *Temperley–Lieb at roots of unity, a fusion category and
  the Jones quotient*, Math. Res. Lett. 26 (2019), no. 1, 121–158.
* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4.
-/

public section

open scoped ComplexOrder

namespace TauCeti.TemperleyLieb

/-! ### Coordinate inclusions and the Markov trace identity -/

/-- Extending a coordinate vector $`v` of type {lean}`Fin m → ℂ` by $`0` in the last coordinate
gives a quadratic isometry {lean}`cliffordForm m →qᵢ cliffordForm (m + 1)`. -/
noncomputable def cliffordExtendIsometry (m : ℕ) :
    cliffordForm m →qᵢ cliffordForm (m + 1) where
  toLinearMap :=
    (LinearEquiv.piFinSnoc ℂ fun _ : Fin (m + 1) ↦ ℂ).symm.toLinearMap.comp
      (LinearMap.inl ℂ (Fin m → ℂ) ℂ)
  map_app' v := by
    simp [cliffordForm_apply, Fin.sum_univ_castSucc]

/-- Evaluation of {name}`cliffordExtendIsometry` as
{lean}`(Fin.snoc · 0 : (Fin m → ℂ) → Fin (m + 1) → ℂ)`. -/
@[simp]
theorem cliffordExtendIsometry_apply (m : ℕ) (v : Fin m → ℂ) :
    cliffordExtendIsometry m v = Fin.snoc v 0 := by
  rw [← QuadraticMap.Isometry.coe_toLinearMap]
  simp [cliffordExtendIsometry]

/-- The algebra inclusion
{lean}`CliffordAlgebra (cliffordForm m) →ₐ[ℂ] CliffordAlgebra (cliffordForm (m + 1))` induced by
extending {lean}`Fin m → ℂ` by zero. -/
noncomputable def cliffordIncl (m : ℕ) :
    CliffordAlgebra (cliffordForm m) →ₐ[ℂ] CliffordAlgebra (cliffordForm (m + 1)) :=
  CliffordAlgebra.map (cliffordExtendIsometry m)

/-- Unfolding {name}`cliffordIncl` as {lean}`CliffordAlgebra.map (cliffordExtendIsometry m)`. -/
theorem cliffordIncl_def (m : ℕ) :
    cliffordIncl m = CliffordAlgebra.map (cliffordExtendIsometry m) :=
  (rfl)

/-- {name}`cliffordIncl` acts on vectors by extending {lean}`Fin m → ℂ` by $`0` in the last
coordinate. -/
@[simp]
theorem cliffordIncl_ι (m : ℕ) (v : Fin m → ℂ) :
    cliffordIncl m (CliffordAlgebra.ι (cliffordForm m) v) =
      CliffordAlgebra.ι (cliffordForm (m + 1)) (Fin.snoc v 0) := by
  simp [cliffordIncl_def]

/-- {name}`cliffordIncl` commutes with the Clifford grade involution. -/
@[simp]
theorem cliffordIncl_involute (m : ℕ) (a : CliffordAlgebra (cliffordForm m)) :
    cliffordIncl m (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (cliffordIncl m a) :=
  CliffordAlgebra.map_involute (cliffordExtendIsometry m) a

/-- {name}`cliffordIncl` commutes with Clifford reversal. -/
@[simp]
theorem cliffordIncl_reverse (m : ℕ) (a : CliffordAlgebra (cliffordForm m)) :
    cliffordIncl m (CliffordAlgebra.reverse a) =
      CliffordAlgebra.reverse (cliffordIncl m a) :=
  CliffordAlgebra.map_reverse (cliffordExtendIsometry m) a

/-- {name}`cliffordIncl` commutes with complex-linear Clifford conjugation {name}`star`. -/
@[simp]
theorem cliffordIncl_star (m : ℕ) (a : CliffordAlgebra (cliffordForm m)) :
    cliffordIncl m (star a) = star (cliffordIncl m a) :=
  CliffordAlgebra.map_star (cliffordExtendIsometry m) a

/-- The coordinate inclusion maps {lean}`EvenClifford m` into {lean}`EvenClifford (m + 1)`. -/
theorem cliffordIncl_mem_even (m : ℕ) {a : CliffordAlgebra (cliffordForm m)}
    (ha : a ∈ EvenClifford m) :
    cliffordIncl m a ∈ EvenClifford (m + 1) :=
  CliffordAlgebra.map_mem_even (cliffordExtendIsometry m) ha

/-- The restricted coordinate inclusion {lean}`EvenClifford m →ₐ[ℂ] EvenClifford (m + 1)`. -/
noncomputable def evenCliffordIncl (m : ℕ) :
    EvenClifford m →ₐ[ℂ] EvenClifford (m + 1) :=
  ((cliffordIncl m).comp (EvenClifford m).val).codRestrict (EvenClifford (m + 1)) fun x ↦
    cliffordIncl_mem_even m x.property

/-- Coercing {name}`evenCliffordIncl` to the ambient Clifford algebra recovers {name}`cliffordIncl`.
-/
@[simp]
theorem coe_evenCliffordIncl (m : ℕ) (x : EvenClifford m) :
    (evenCliffordIncl m x : CliffordAlgebra (cliffordForm (m + 1))) = cliffordIncl m x := by
  rfl

/-- {name}`cliffordIncl` maps the {lean}`j`-th Majorana generator to
{lean}`majorana (m + 1) j.castSucc`. -/
@[simp]
theorem cliffordIncl_majorana (m : ℕ) (j : Fin m) :
    cliffordIncl m (majorana m j) = majorana (m + 1) j.castSucc := by
  have hsnoc :
      Fin.snoc (Pi.single j (1 : ℂ)) 0 = (Pi.single j.castSucc 1 : Fin (m + 1) → ℂ) := by
    ext k
    refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · simp [(Fin.castSucc_lt_last j).ne']
    · simp [Pi.single_apply]
  simp [majorana_def, hsnoc]

/-- {name}`cliffordIncl` maps the {lean}`j`-th Clifford projection to the {lean}`j`-th projection on
$`m + 1` coordinates. -/
@[simp]
theorem cliffordIncl_cliffordProjection (m : ℕ) (j : Fin (m - 1)) :
    cliffordIncl m (cliffordProjection m j) =
      cliffordProjection (m + 1) ⟨j.val, by omega⟩ := by
  have h0 : (⟨j.val, by omega⟩ : Fin m).castSucc = ⟨j.val, by omega⟩ := Fin.ext (by simp)
  have h1 : (⟨j.val + 1, by omega⟩ : Fin m).castSucc = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp)
  simp [cliffordProjection_def, h0, h1]

/-- {name}`cliffordIncl` intertwines {name}`cliffordAdjoint` across adjacent dimensions. -/
@[simp]
theorem cliffordIncl_cliffordAdjoint (m : ℕ) (a : CliffordAlgebra (cliffordForm m)) :
    cliffordIncl m (cliffordAdjoint m a) = cliffordAdjoint (m + 1) (cliffordIncl m a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap z =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    rw [ι_cliffordForm_eq_sum_majorana]
    simp
  | mul a b ha hb =>
    simp [ha, hb]
  | add a b ha hb =>
    simp [ha, hb]

/-- {name}`evenCliffordIncl` intertwines {name}`evenCliffordAdjoint` across adjacent dimensions. -/
@[simp]
theorem evenCliffordIncl_evenCliffordAdjoint (m : ℕ) (x : EvenClifford m) :
    evenCliffordIncl m (evenCliffordAdjoint m x) =
      evenCliffordAdjoint (m + 1) (evenCliffordIncl m x) :=
  Subtype.ext (by simp)

/-- Coordinate inclusion preserves the Clifford scalar trace. -/
@[simp]
theorem scalarTrace_cliffordIncl (m : ℕ) (a : CliffordAlgebra (cliffordForm m)) :
    CliffordAlgebra.scalarTrace (cliffordForm (m + 1)) (cliffordIncl m a) =
      CliffordAlgebra.scalarTrace (cliffordForm m) a :=
  CliffordAlgebra.scalarTrace_map (cliffordExtendIsometry m) a

/-- The coordinate inclusion {lean}`cliffordIncl m` is injective. -/
theorem cliffordIncl_injective (m : ℕ) : Function.Injective (cliffordIncl m) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply (scalarTrace_cliffordAdjoint_mul_self_eq_zero_iff m).mp
  rw [← scalarTrace_cliffordIncl m, map_mul, cliffordIncl_cliffordAdjoint, ha, mul_zero, map_zero]

/-- {lean}`cliffordIncl m a` lies in {lean}`EvenClifford (m + 1)` if and only if {lean}`a` lies in
{lean}`EvenClifford m`. -/
@[simp]
theorem cliffordIncl_mem_even_iff (m : ℕ) {a : CliffordAlgebra (cliffordForm m)} :
    cliffordIncl m a ∈ EvenClifford (m + 1) ↔ a ∈ EvenClifford m := by
  refine ⟨fun h ↦ ?_, cliffordIncl_mem_even m⟩
  have hinv : CliffordAlgebra.involute (cliffordIncl m a) = cliffordIncl m a :=
    CliffordAlgebra.involute_eq_self_iff.mpr
      (by simpa [← CliffordAlgebra.even_toSubmodule] using h)
  rw [← cliffordIncl_involute] at hinv
  simpa [← CliffordAlgebra.even_toSubmodule] using
    CliffordAlgebra.involute_eq_self_iff.mp (cliffordIncl_injective m hinv)

/-- The even coordinate inclusion {lean}`evenCliffordIncl m` is injective. -/
theorem evenCliffordIncl_injective (m : ℕ) : Function.Injective (evenCliffordIncl m) := by
  intro x y hxy
  apply Subtype.ext
  exact cliffordIncl_injective m (congrArg Subtype.val hxy)

/-- {name}`evenCliffordHom` intertwines Temperley–Lieb {name}`strandIncl` with
{name}`evenCliffordIncl`. -/
@[simp]
theorem evenCliffordHom_strandIncl (n : ℕ)
    (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) (n + 1)) :
    evenCliffordHom (n + 2) (strandIncl x) =
      evenCliffordIncl (n + 1) (evenCliffordHom (n + 1) x) := by
  have hhom : (evenCliffordHom (n + 2)).comp strandIncl =
      (evenCliffordIncl (n + 1)).comp (evenCliffordHom (n + 1)) := by
    apply TemperleyLieb.hom_ext
    intro i
    apply Subtype.ext
    have hi : (⟨i.val, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    simp only [AlgHom.comp_apply, strandIncl_e, coe_evenCliffordHom_e, coe_evenCliffordIncl,
      map_smul, cliffordIncl_cliffordProjection, hi]
  exact AlgHom.congr_fun hhom x

/-- {name}`evenCliffordHom` intertwines Temperley–Lieb {name}`strandInclAll` with
{name}`evenCliffordIncl` at every level $`n \ge 0`. -/
@[simp]
theorem evenCliffordHom_strandInclAll (n : ℕ) (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) n) :
    evenCliffordHom (n + 1) (strandInclAll n x) = evenCliffordIncl n (evenCliffordHom n x) := by
  cases n with
  | zero => rw [eq_algebraMap_aug_of_le_one (Nat.zero_le 1) x]; simp
  | succ n => rw [strandInclAll_succ]; exact evenCliffordHom_strandIncl n x

/-- Multiplying an included Clifford element on the right by the last Clifford projection scales its
scalar trace by $`2^{-1}`: the term containing $`c_{n + 1}` vanishes by orthogonality. -/
theorem scalarTrace_cliffordIncl_mul_cliffordProjection_last (n : ℕ)
    (a : CliffordAlgebra (cliffordForm (n + 1))) :
    CliffordAlgebra.scalarTrace (cliffordForm (n + 2))
        (cliffordIncl (n + 1) a * cliffordProjection (n + 2) (Fin.last n)) =
      (2 : ℂ)⁻¹ * CliffordAlgebra.scalarTrace (cliffordForm (n + 1)) a := by
  have hortho : ∀ v : Fin (n + 1) → ℂ,
      (cliffordForm (n + 2)).IsOrtho (Pi.single (Fin.last (n + 1)) 1)
        (cliffordExtendIsometry (n + 1) v) := by
    intro v
    rw [← QuadraticMap.associated_isOrtho, associated_cliffordForm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · simp
    · simp [(Fin.castSucc_lt_last k).ne]
  have hcast : (⟨(Fin.last n).val, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc :=
    Fin.ext (by simp)
  have hlast : (⟨(Fin.last n).val + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
    Fin.ext (by simp)
  have hterm : CliffordAlgebra.scalarTrace (cliffordForm (n + 2))
      (cliffordIncl (n + 1) a *
        (majorana (n + 2) (Fin.last n).castSucc * majorana (n + 2) (Fin.last (n + 1)))) = 0 := by
    rw [← cliffordIncl_majorana (n + 1) (Fin.last n), ← mul_assoc, ← map_mul, majorana_def,
      majorana_def, cliffordIncl_def]
    exact CliffordAlgebra.scalarTrace_map_mul_ι_eq_zero (cliffordExtendIsometry (n + 1)) hortho _
  rw [cliffordProjection_def, hcast, hlast]
  simp [mul_add, hterm]

/-- The unnormalized Markov trace on {lean}`TemperleyLieb ℂ (√2 : ℂ) m` obtained by pulling back
$`(\sqrt{2})^m` times {lean}`CliffordAlgebra.scalarTrace (cliffordForm m)` along
{lean}`evenCliffordHom m`. -/
noncomputable def evenCliffordTrace (m : ℕ) :
    TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m →ₗ[ℂ] ℂ :=
  ((Real.sqrt 2 : ℂ) ^ m) •
    (CliffordAlgebra.scalarTrace (cliffordForm m) ∘ₗ
      (EvenClifford m).val.toLinearMap ∘ₗ (evenCliffordHom m).toLinearMap)

/-- Evaluation formula for {name}`evenCliffordTrace`. -/
theorem evenCliffordTrace_apply (m : ℕ) (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m) :
    evenCliffordTrace m x =
      (Real.sqrt 2 : ℂ) ^ m *
        CliffordAlgebra.scalarTrace (cliffordForm m) (evenCliffordHom m x) := by
  simp [evenCliffordTrace]

/-- *The Clifford scalar trace defines a Markov trace at $`\delta = \sqrt{2}`.* -/
theorem isMarkovTrace_evenCliffordTrace :
    IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) evenCliffordTrace where
  map_one m := by simp [evenCliffordTrace_apply]
  map_mul_comm m x y := by
    simp only [evenCliffordTrace_apply, map_mul, Subalgebra.coe_mul,
      CliffordAlgebra.scalarTrace_mul_comm]
  map_strandIncl n x := by
    simp only [evenCliffordTrace_apply, evenCliffordHom_strandIncl, coe_evenCliffordIncl,
      scalarTrace_cliffordIncl, pow_succ']
    ring
  map_strandIncl_mul_e_last n x := by
    simp only [evenCliffordTrace_apply, map_mul, Subalgebra.coe_mul, evenCliffordHom_strandIncl,
      coe_evenCliffordIncl, coe_evenCliffordHom_e, mul_smul_comm, map_smul,
      scalarTrace_cliffordIncl_mul_cliffordProjection_last, smul_eq_mul]
    rw [pow_succ]
    calc
      (Real.sqrt 2 : ℂ) ^ (n + 1) * (Real.sqrt 2 : ℂ) *
          ((Real.sqrt 2 : ℂ) *
            ((2 : ℂ)⁻¹ *
              CliffordAlgebra.scalarTrace (cliffordForm (n + 1)) (evenCliffordHom (n + 1) x)))
          = (Real.sqrt 2 : ℂ) ^ (n + 1) *
              (((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (2 : ℂ)⁻¹) *
                CliffordAlgebra.scalarTrace (cliffordForm (n + 1)) (evenCliffordHom (n + 1) x) := by
            ring
      _ = (Real.sqrt 2 : ℂ) ^ (n + 1) *
            CliffordAlgebra.scalarTrace (cliffordForm (n + 1)) (evenCliffordHom (n + 1) x) := by
            rw [Complex.mul_self_ofReal_sqrt zero_le_two]
            norm_num

namespace IsMarkovTrace

variable {tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt 2 : ℂ) n →ₗ[ℂ] ℂ}

/-- Every Markov trace on {lean}`TemperleyLieb ℂ (√2 : ℂ)` coincides with {name}`evenCliffordTrace`.
-/
theorem eq_evenCliffordTrace (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) :
    tr = evenCliffordTrace :=
  htr.unique isMarkovTrace_evenCliffordTrace

/-- *The Markov trace at $`\delta = \sqrt{2}` as the Clifford scalar trace*: for every Markov trace
{lean}`tr`,
{lean}`tr m x = (√2 : ℂ) ^ m * CliffordAlgebra.scalarTrace (cliffordForm m) (evenCliffordHom m x)`.
-/
theorem apply_eq_mul_scalarTrace_evenCliffordHom
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ)
    (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m) :
    tr m x =
      (Real.sqrt 2 : ℂ) ^ m *
        CliffordAlgebra.scalarTrace (cliffordForm m) (evenCliffordHom m x) := by
  rw [htr.eq_evenCliffordTrace, evenCliffordTrace_apply]

/-- *Positivity of the Markov trace at $`\delta = \sqrt{2}`* (the $`m = 4` discrete-series point
$`2 \cos (\pi / 4)` of Jones's positivity theorem): {lean}`0 ≤ tr m (star x * x)` on every number of
strands. -/
theorem map_star_mul_self_nonneg_sqrt_two
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) {m : ℕ}
    (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m) :
    0 ≤ tr m (star x * x) := by
  have hz := scalarTrace_cliffordAdjoint_mul_self_nonneg m (evenCliffordHom m x)
  have hz0 : ((0 : ℝ) : ℂ) ≤
      CliffordAlgebra.scalarTrace (cliffordForm m)
        (cliffordAdjoint m (evenCliffordHom m x) * evenCliffordHom m x) := by
    simpa using hz
  rw [htr.apply_eq_mul_scalarTrace_evenCliffordHom, map_mul, Subalgebra.coe_mul,
    coe_evenCliffordHom_star, Complex.eq_re_of_ofReal_le hz0,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.zero_le_real]
  exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp hz).1

/-- At $`\delta = \sqrt{2}`, {lean}`tr m (star x * x) = 0` if and only if
{lean}`evenCliffordHom m x = 0`. -/
theorem map_star_mul_self_eq_zero_iff_evenCliffordHom_eq_zero
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) {m : ℕ}
    {x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m} :
    tr m (star x * x) = 0 ↔ evenCliffordHom m x = 0 := by
  simp [htr.apply_eq_mul_scalarTrace_evenCliffordHom]

/-! ### Kernel = trace radical and the Jones quotient equivalence -/

/-- *The trace radical at $`\delta = \sqrt{2}` is the kernel of {name}`evenCliffordHom`.* -/
theorem traceRadical_eq_ker_evenCliffordHom
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ) :
    htr.traceRadical m =
      RingHom.ker (evenCliffordHom m : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m →+* EvenClifford m) := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  ext x
  rw [mem_traceRadical_iff, RingHom.mem_ker]
  simp only [htr.apply_eq_mul_scalarTrace_evenCliffordHom, map_mul, Subalgebra.coe_mul,
    mul_eq_zero, pow_ne_zero m hne, false_or]
  exact (evenCliffordHom_surjective m).forall.symm.trans
    (CliffordAlgebra.forall_even_scalarTrace_mul_eq_zero_iff (nondegenerate_cliffordForm m))

/-- At $`\delta = \sqrt{2}`, the null vectors of {lean}`fun x ↦ tr m (star x * x)` are precisely the
trace radical. -/
theorem map_star_mul_self_eq_zero_iff_mem_traceRadical_sqrt_two
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) {m : ℕ}
    {x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m} :
    tr m (star x * x) = 0 ↔ x ∈ htr.traceRadical m := by
  rw [htr.map_star_mul_self_eq_zero_iff_evenCliffordHom_eq_zero,
    htr.traceRadical_eq_ker_evenCliffordHom, RingHom.mem_ker, RingHom.coe_coe]

/-- *The Jones quotient at $`\delta = \sqrt{2}` is isomorphic to the even Clifford algebra*
{lean}`EvenClifford m`. -/
noncomputable def quotientEvenCliffordEquiv
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ) :
    htr.Quotient m ≃ₐ[ℂ] EvenClifford m :=
  (Ideal.quotientEquivAlgOfEq ℂ (htr.traceRadical_eq_ker_evenCliffordHom m)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evenCliffordHom_surjective m))

/-- {name}`quotientEvenCliffordEquiv` evaluates on a quotient representative via
{name}`evenCliffordHom`. -/
@[simp]
theorem quotientEvenCliffordEquiv_mk
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ)
    (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m) :
    htr.quotientEvenCliffordEquiv m (Ideal.Quotient.mk (htr.traceRadical m) x) =
      evenCliffordHom m x := by
  simp [quotientEvenCliffordEquiv, Ideal.quotientEquivAlgOfEq_mk]

/-- {name}`quotientEvenCliffordEquiv` intertwines the Temperley–Lieb quotient strand map
{name}`quotientStrandIncl` with the even Clifford coordinate inclusion {name}`evenCliffordIncl`. -/
@[simp]
theorem quotientEvenCliffordEquiv_quotientStrandIncl
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (n : ℕ) (q : htr.Quotient n) :
    htr.quotientEvenCliffordEquiv (n + 1) (htr.quotientStrandIncl n q) =
      evenCliffordIncl n (htr.quotientEvenCliffordEquiv n q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp

/-- {lean}`(htr.quotientEvenCliffordEquiv m).symm` maps {lean}`evenCliffordHom m x` back to the
quotient class of {lean}`x`. -/
@[simp]
theorem quotientEvenCliffordEquiv_symm_evenCliffordHom
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ)
    (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m) :
    (htr.quotientEvenCliffordEquiv m).symm (evenCliffordHom m x) =
      Ideal.Quotient.mk (htr.traceRadical m) x :=
  (htr.quotientEvenCliffordEquiv m).injective (by simp)

/-- {lean}`(htr.quotientEvenCliffordEquiv _).symm` intertwines {name}`evenCliffordIncl` with
{name}`quotientStrandIncl`. -/
@[simp]
theorem quotientEvenCliffordEquiv_symm_evenCliffordIncl
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (n : ℕ) (y : EvenClifford n) :
    (htr.quotientEvenCliffordEquiv (n + 1)).symm (evenCliffordIncl n y) =
      htr.quotientStrandIncl n ((htr.quotientEvenCliffordEquiv n).symm y) :=
  (htr.quotientEvenCliffordEquiv (n + 1)).injective (by
    rw [AlgEquiv.apply_symm_apply, htr.quotientEvenCliffordEquiv_quotientStrandIncl,
      AlgEquiv.apply_symm_apply])

/-- The induced trace on the {lean}`m`-strand Temperley–Lieb quotient at $`\delta = \sqrt{2}` is
$`(\sqrt{2} : \mathbb{C})^m` times {name}`CliffordAlgebra.scalarTrace` under
{name}`quotientEvenCliffordEquiv`. -/
theorem quotientTrace_eq_mul_scalarTrace_quotientEvenCliffordEquiv
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ) (q : htr.Quotient m) :
    (tr m).quotientTrace (htr.map_mul_comm m) q =
      (Real.sqrt 2 : ℂ) ^ m *
        CliffordAlgebra.scalarTrace (cliffordForm m) (htr.quotientEvenCliffordEquiv m q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [htr.apply_eq_mul_scalarTrace_evenCliffordHom]

/-- Transporting {name (full := LinearMap.quotientTrace)}`quotientTrace` across
{lean}`(htr.quotientEvenCliffordEquiv m).symm` gives $`(\sqrt{2} : \mathbb{C})^m` times
{name}`CliffordAlgebra.scalarTrace`. -/
@[simp]
theorem quotientTrace_quotientEvenCliffordEquiv_symm
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ) (x : EvenClifford m) :
    (tr m).quotientTrace (htr.map_mul_comm m) ((htr.quotientEvenCliffordEquiv m).symm x) =
      (Real.sqrt 2 : ℂ) ^ m * CliffordAlgebra.scalarTrace (cliffordForm m) x := by
  simp [htr.quotientTrace_eq_mul_scalarTrace_quotientEvenCliffordEquiv]

/-- The {lean}`m`-strand Temperley–Lieb trace quotient at $`\delta = \sqrt{2}` has complex dimension
$`2^{m - 1}`. -/
@[simp]
theorem finrank_quotient_traceRadical_sqrt_two
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ) :
    Module.finrank ℂ (htr.Quotient m) = 2 ^ (m - 1) := by
  rw [(htr.quotientEvenCliffordEquiv m).toLinearEquiv.finrank_eq, finrank_evenClifford]

end IsMarkovTrace

/-- Specialization of {name}`IsMarkovTrace.apply_eq_mul_scalarTrace_evenCliffordHom` to the
spin-model {name}`markovTrace` at any unit $`q : \mathbb{C}^x` satisfying
$`(\sqrt{2} : \mathbb{C}) = -(q + q^{-1})`. -/
theorem markovTrace_eq_mul_scalarTrace_evenCliffordHom (q : ℂˣ)
    (hq : (Real.sqrt 2 : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ))) {m : ℕ}
    (x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m) :
    markovTrace q hq x =
      (Real.sqrt 2 : ℂ) ^ m *
        CliffordAlgebra.scalarTrace (cliffordForm m) (evenCliffordHom m x) :=
  (isMarkovTrace_markovTrace q hq).apply_eq_mul_scalarTrace_evenCliffordHom m x

/-! ### Packaged even Clifford model and vanishing of the three-strand Jones–Wenzl projection -/

/-- *The even Clifford model of {lean}`TemperleyLieb ℂ (√2 : ℂ) m`.* For every Markov trace
{lean}`tr` at loop value $`\sqrt{2}` and every $`m : \mathbb{N}`, there is a surjective
$`\mathbb{C}`-algebra homomorphism $`F` in {lean}`TemperleyLieb ℂ (√2 : ℂ) m →ₐ[ℂ] EvenClifford m`
sending each generator {name}`e` $`j` to {forward_lean}`(√2 : ℂ) • cliffordProjection m j`,
intertwining {name}`star` with {lean}`cliffordAdjoint m`, expressing {lean}`tr m` as
$`(\sqrt{2} : \mathbb{C})^m` times {lean}`CliffordAlgebra.scalarTrace (cliffordForm m)`, and having
kernel equal to the trace radical {lean}`htr.traceRadical m`. -/
theorem exists_evenCliffordModel
    {tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt 2 : ℂ) n →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace ℂ (Real.sqrt 2 : ℂ) tr) (m : ℕ) :
    ∃ F : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m →ₐ[ℂ] EvenClifford m,
      Function.Surjective F ∧
      (∀ j : Fin (m - 1),
        (F (e (Real.sqrt 2 : ℂ) j) : CliffordAlgebra (cliffordForm m)) =
          (Real.sqrt 2 : ℂ) • cliffordProjection m j) ∧
      (∀ x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m,
        (F (star x) : CliffordAlgebra (cliffordForm m)) =
          cliffordAdjoint m (F x)) ∧
      (∀ x : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m,
        tr m x =
          (Real.sqrt 2 : ℂ) ^ m *
            CliffordAlgebra.scalarTrace (cliffordForm m) (F x)) ∧
      RingHom.ker (F : TemperleyLieb ℂ (Real.sqrt 2 : ℂ) m →+* EvenClifford m) =
        htr.traceRadical m :=
  ⟨evenCliffordHom m,
    evenCliffordHom_surjective m,
    coe_evenCliffordHom_e m,
    coe_evenCliffordHom_star,
    htr.apply_eq_mul_scalarTrace_evenCliffordHom m,
    (htr.traceRadical_eq_ker_evenCliffordHom m).symm⟩

/-- At $`\delta = \sqrt{2}`, {lean}`evenCliffordHom 3` maps the three-strand Jones–Wenzl projection
{lean}`jonesWenzl (√2 : ℂ) 3` to $`0`. -/
@[simp]
theorem evenCliffordHom_jonesWenzl_three :
    evenCliffordHom 3 (jonesWenzl (Real.sqrt 2 : ℂ) 3) = 0 := by
  have hq3 : qInt ℂ (Real.sqrt 2 : ℂ) 3 = 1 := by
    rw [qInt_add_two (Real.sqrt 2 : ℂ) 1, qInt_two, qInt_one,
      Complex.mul_self_ofReal_sqrt zero_le_two]
    norm_num
  have hq4 : qInt ℂ (Real.sqrt 2 : ℂ) 4 = 0 := by
    rw [qInt_add_two (Real.sqrt 2 : ℂ) 2, hq3, qInt_two]
    ring
  have hunits : ∀ k ∈ Finset.Icc 1 3, IsUnit (qInt ℂ (Real.sqrt 2 : ℂ) k) := by
    intro k hk
    obtain ⟨hk1, hk3⟩ := Finset.mem_Icc.mp hk
    interval_cases k
    · simp
    · simp [qInt_two]
    · simp [hq3]
  rw [← RingHom.coe_coe (evenCliffordHom 3), ← RingHom.mem_ker,
    ← isMarkovTrace_evenCliffordTrace.traceRadical_eq_ker_evenCliffordHom 3,
    isMarkovTrace_evenCliffordTrace.jonesWenzl_mem_traceRadical_iff hunits]
  exact hq4

end TauCeti.TemperleyLieb
