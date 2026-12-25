/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Descent.Sum
import TauCeti.Data.Nat.ExactDivisor
import scripts.DocRoles

set_option doc.verso true

/-!
# The descent slash sum does not see the level away from $`p`

The descent family $`\operatorname{descendMatrix}(p, N)` at a prime $`p \mid N` consists of the $`p`
upper-triangular matrices $`\begin{pmatrix} 1 & v \\ 0 & p \end{pmatrix}`, which do not depend on
$`N` at all, together with — exactly when $`p^2 \nmid N` — one extra representative
$`\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \cdot \gamma_N`, where
$`\gamma_N \in \operatorname{SL}(2, \mathbb{Z})` is chosen congruent to $`S` modulo $`p` and to $`1`
modulo $`N / p`. Replacing $`N` by $`l N` with $`l` coprime to $`p` leaves the count unchanged and
replaces $`\gamma_N` by some $`\gamma_{lN}`, which satisfies the same two congruences; so
$`\gamma_{lN} \gamma_N^{-1}` is congruent to $`1` modulo $`p` and modulo $`N / p`, hence modulo
$`N`, and conjugating it through $`\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}` produces an element
of $`\Gamma_1(N)`
({forward (full := TauCeti.exists_mem_Gamma1_descendMatrix_mul_left_eq)}`exists_mem_Gamma1_descendMatrix_mul_left_eq`).
A function invariant under $`\Gamma_1(N)` therefore has the same descent slash sum at the two levels
({forward (full := TauCeti.descendSlash_mul_left_of_coprime)}`descendSlash_mul_left_of_coprime`):
Miyake's Lemma 4.6.6, in the form the level-lowering induction consumes.

## Main results

* {forward}`TauCeti.descendMatrixCount_mul_left_of_coprime`: the size of the descent family at
  $`l N` equals its size at $`N` when $`l` is coprime to $`p`.
* {forward}`TauCeti.exists_mem_Gamma1_descendMatrix_mul_left_eq`: the extra representatives at
  levels $`l N` and $`N` differ on the left by an element of $`\Gamma_1(N)`.
* {forward}`TauCeti.descendSlash_mul_left_of_coprime`: *the descent slash sum is the same at levels
  $`l N` and $`N`* for every function invariant under $`\Gamma_1(N)`.

## Provenance

the source's representative-invariance lemma for descent coset slash sums and its commutation lemma
for descent coset slash sums of the AINTLIB LeanModularForms project
([StrongMultiplicityOne/LevelCommute.lean][LevelCommute], Chris Birkbeck, commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), which assume a
nebentypus; here the invariance is derived from $`\Gamma_1(N)` alone, since the two extra
representatives differ by an element of $`\Gamma(N)` conjugated into $`\Gamma_1(N)`.

## References

* {cite "miyake1989"}[T. Miyake, _Modular forms_], Lemma 4.6.6.

[LevelCommute]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/LevelCommute.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {p l N : ℕ}

/-- The descent family has the same size at $`l N` as at {lean}`N` when {lean}`l` is coprime to
{lean}`p`. -/
theorem descendMatrixCount_mul_left_of_coprime (hpl : Nat.Coprime p l) (N : ℕ) :
    descendMatrixCount p (l * N) = descendMatrixCount p N := by
  by_cases h : p ^ 2 ∣ N
  · rw [descendMatrixCount_of_sq_dvd h, descendMatrixCount_of_sq_dvd (Dvd.dvd.mul_left h l)]
  · rw [descendMatrixCount_of_not_sq_dvd h, descendMatrixCount_of_not_sq_dvd
      (mt (Nat.Coprime.pow_left 2 hpl).dvd_mul_left.mp h)]

/-- The extra matrices at levels $`l N` and {lean}`N` differ by an element of $`\Gamma(N)`. -/
private theorem descendExtraGamma_mul_inv_mem_Gamma (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : ¬ p ^ 2 ∣ N) (hpl : Nat.Coprime p l) :
    descendExtraGamma p (l * N) * (descendExtraGamma p N)⁻¹ ∈ Gamma N := by
  have hpN' : p ∣ l * N := Dvd.dvd.mul_left hpN l
  have hpsq' : ¬ p ^ 2 ∣ l * N := mt (Nat.Coprime.pow_left 2 hpl).dvd_mul_left.mp hpsq
  have hcop : Nat.Coprime p (N / p) := (Nat.IsExactDivisor.of_not_sq_dvd hp hpN hpsq).coprime
  have hδp : descendExtraGamma p (l * N) * (descendExtraGamma p N)⁻¹ ∈ Gamma p := by
    rw [Gamma_mem', map_mul, map_inv, descendExtraGamma_map_intCast_zmod_eq_S hp hpN' hpsq',
      descendExtraGamma_map_intCast_zmod_eq_S hp hpN hpsq, mul_inv_cancel]
  have hδq : descendExtraGamma p (l * N) * (descendExtraGamma p N)⁻¹ ∈ Gamma (N / p) := by
    have h1 : descendExtraGamma p (l * N) ∈ Gamma (N / p) :=
      Gamma_le_Gamma_of_dvd (by rw [Nat.mul_div_assoc l hpN]; exact dvd_mul_left _ _)
        (Gamma_mem'.mpr (descendExtraGamma_map_intCast_zmod_div_eq_one hp hpN' hpsq'))
    have h2 : descendExtraGamma p N ∈ Gamma (N / p) :=
      Gamma_mem'.mpr (descendExtraGamma_map_intCast_zmod_div_eq_one hp hpN hpsq)
    exact (Gamma (N / p)).mul_mem h1 ((Gamma (N / p)).inv_mem h2)
  have : descendExtraGamma p (l * N) * (descendExtraGamma p N)⁻¹ ∈ Gamma (p * (N / p)) := by
    rw [Gamma_mul_eq_inf_of_coprime hcop]
    exact Subgroup.mem_inf.mpr ⟨hδp, hδq⟩
  rwa [Nat.mul_div_cancel' hpN] at this

/-- *The extra representatives at levels $`l N` and {lean}`N` differ on the left by $`\Gamma_1(N)`.*
-/
theorem exists_mem_Gamma1_descendMatrix_mul_left_eq (hp : p.Prime)
    (hpl : Nat.Coprime p l) {v : Fin (descendMatrixCount p N)} (hv : p ≤ v.val)
    {w : Fin (descendMatrixCount p (l * N))} (hw : p ≤ w.val) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ∃ ε ∈ Gamma1 N, descendMatrix p (l * N) w = mapGL ℝ ε * descendMatrix p N v := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- away from `p ∣ N` both extra matrices are the identity
  by_cases hpN : p ∣ N
  swap
  · refine ⟨1, (Gamma1 N).one_mem, ?_⟩
    rw [descendMatrix_of_le hw, descendMatrix_of_le hv,
      descendExtraGamma_eq_one_of_not fun h ↦ hpN (hpl.dvd_of_dvd_mul_left h.2.1),
      descendExtraGamma_eq_one_of_not fun h ↦ hpN h.2.1]
    simp
  have hpsq : ¬ p ^ 2 ∣ N := fun h ↦ by
    have h2 := descendMatrixCount_of_sq_dvd h
    omega
  obtain ⟨ε, hε, hεmul⟩ := exists_mem_Gamma1_upperTriRep_mul_of_mem_Gamma (p := p) hpN
    (descendExtraGamma_mul_inv_mem_Gamma hp hpN hpsq hpl)
  refine ⟨ε, hε, ?_⟩
  have hQ : upperTriRep p ⟨0, NeZero.pos p⟩ * mapGL ℚ (descendExtraGamma p (l * N)) =
      mapGL ℚ ε * (upperTriRep p ⟨0, NeZero.pos p⟩ * mapGL ℚ (descendExtraGamma p N)) := by
    rw [← mul_assoc, ← hεmul, mul_assoc, ← map_mul, inv_mul_cancel_right]
  simpa only [descendMatrix_of_le hw, descendMatrix_of_le hv, map_mul, map_mapGL]
    using congrArg (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) hQ

/-- *Miyake, Lemma 4.6.6 — the descent slash sum does not see the level away from {lean}`p`.* For
{lean}`l` coprime to {lean}`p` and {lean}`f` invariant under $`\Gamma_1(N)`, the descent slash sums
of {lean}`f` at levels $`l N` and {lean}`N` coincide. -/
theorem descendSlash_mul_left_of_coprime (k : ℤ) (hp : p.Prime)
    (hpl : Nat.Coprime p l) {f : ℍ → ℂ}
    (hf : ∀ ε ∈ Gamma1 N, f ∣[k] (mapGL ℝ ε : GL (Fin 2) ℝ) = f) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p (l * N) f = descendSlash k p N f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [descendSlash_def, descendSlash_def]
  refine Fintype.sum_equiv (finCongr (descendMatrixCount_mul_left_of_coprime hpl N)) _ _
    fun w ↦ ?_
  by_cases hw : w.val < p
  · have hw' : (finCongr (descendMatrixCount_mul_left_of_coprime hpl N) w).val < p := by
      simpa using hw
    have hidx : (⟨(finCongr (descendMatrixCount_mul_left_of_coprime hpl N) w).val, hw'⟩ : Fin p)
        = ⟨w.val, hw⟩ := Fin.ext (by simp)
    rw [descendMatrix_of_lt hw, descendMatrix_of_lt hw', hidx]
  · obtain ⟨ε, hε, hεeq⟩ := exists_mem_Gamma1_descendMatrix_mul_left_eq hp hpl
      (v := finCongr (descendMatrixCount_mul_left_of_coprime hpl N) w) (by simpa using hw)
      (Nat.not_lt.mp hw)
    rw [hεeq, SlashAction.slash_mul, hf ε hε]

end TauCeti
