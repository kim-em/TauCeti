/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Operations
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.End.JordanChain.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# The special Weil–Deligne parameters $`\operatorname{Sp}(n)`

Let $`W` be a topological group with a continuous arithmetic degree $`\deg`, a monoid homomorphism
from $`W` to {lean}`Multiplicative ℤ`, and $`q` a natural number which is nonzero in the field $`E`.
Write $`\omega(w) = q^{\deg w} \in E^\times`. The *special parameter* $`\operatorname{Sp}(n)` is the
raw Weil–Deligne parameter on $`E^n = \operatorname{Fin}(n) \to E` with standard basis
$`e_0, \ldots, e_{n-1}` given by

* $`r(w) e_i = \omega(w)^i \cdot e_i`, and
* $`N e_i = e_{i+1}` for $`i + 1 < n`, $`N e_{n-1} = 0`, so $`N` is the shift
  {name}`TauCeti.finShift` applied to $`E` and $`n`.

The conjugation relation $`r(w) N r(w)^{-1} = \omega(w) \cdot N` holds because $`N` raises the
weight by one power of $`\omega`. The Weil action is diagonal, so $`\operatorname{Sp}(n)` is
Frobenius semisimple, and for $`n \ge 2` its monodromy is nonzero. The dual of
$`\operatorname{Sp}(2)` is its twist by $`\omega^{-1}`.

## Main definitions

* {forward}`TauCeti.WeilDeligneParameter.omega`: the character $`\omega(w) = q^{\deg w}` of $`W`.
* {forward}`TauCeti.WeilDeligneParameter.specialWeight`: the eigenvalues $`(\omega(w)^i)_i` of
  $`r(w)`.
* {forward}`TauCeti.WeilDeligneParameter.special`: the parameter $`\operatorname{Sp}(n)`.

## Main results

* {forward}`TauCeti.WeilDeligneParameter.special_r_single`,
  {forward}`TauCeti.WeilDeligneParameter.special_N_single`,
  {forward}`TauCeti.WeilDeligneParameter.special_N_single_of_add_one_eq`: the action of $`r(w)` and
  $`N` on the standard basis.
* {forward}`TauCeti.WeilDeligneParameter.isFrobeniusSemisimple_special`: $`\operatorname{Sp}(n)` is
  Frobenius semisimple.
* {forward}`TauCeti.WeilDeligneParameter.special_N_ne_zero`: for $`n \ge 2` the monodromy of
  $`\operatorname{Sp}(n)` is nonzero.
* {forward}`TauCeti.WeilDeligneParameter.dualSpecialTwoIso`:
  $`\operatorname{Sp}(2)^\vee \cong \operatorname{Sp}(2) \otimes \omega^{-1}`.

## References

* P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568, and the proof of §8.4.3,
  p. 569.
-/

public section

noncomputable section

namespace TauCeti

namespace WeilDeligneParameter

variable {E W : Type*} [Field E] [Group W] [TopologicalSpace W] {deg : W →* Multiplicative ℤ}
  {q : ℕ}

/-! ### The character $`\omega` -/

variable (deg) in
/-- The character $`\omega(w) = q^{\deg w}` of {lean}`W`, for {lean}`q` nonzero in {lean}`E`. -/
def omega (hq : (q : E) ≠ 0) : W →* Eˣ :=
  (zpowersHom Eˣ (Units.mk0 (q : E) hq)).comp deg

omit [TopologicalSpace W] in
@[simp]
theorem coe_omega_apply (hq : (q : E) ≠ 0) (w : W) :
    (omega deg hq w : E) = (q : E) ^ (deg w).toAdd := by
  simp [omega, Units.val_zpow_eq_zpow_val]

omit [TopologicalSpace W] in
theorem coe_omega_inv_apply (hq : (q : E) ≠ 0) (w : W) :
    ((omega deg hq)⁻¹ w : E) = (q : E) ^ (-(deg w).toAdd) := by
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, coe_omega_apply, zpow_neg]

/-- For a continuous degree map, the character $`\omega` has open kernel. -/
theorem isOpen_ker_omega (hdeg : Continuous deg) (hq : (q : E) ≠ 0) :
    IsOpen ((omega deg hq).ker : Set W) :=
  isOpen_ker_comp_deg hdeg _

/-- For a continuous degree map, the character $`\omega^{-1}` has open kernel. -/
theorem isOpen_ker_omega_inv (hdeg : Continuous deg) (hq : (q : E) ≠ 0) :
    IsOpen ((omega deg hq)⁻¹.ker : Set W) := by
  rw [omega, ← MonoidHom.inv_comp]
  exact isOpen_ker_comp_deg hdeg _

/-! ### The weights -/

variable (deg) in
/-- The weights of $`\operatorname{Sp}(n)`: the vector $`(\omega(w)^i)_i` of eigenvalues of $`r(w)`,
where $`\omega(w) = q^{\deg w}`. -/
def specialWeight (n : ℕ) (hq : (q : E) ≠ 0) : W →* (Fin n → E) :=
  (MonoidHom.pi fun i : Fin n ↦ (Units.coeHom E).comp (powMonoidHom (i : ℕ))).comp (omega deg hq)

omit [TopologicalSpace W] in
/-- The weights of $`\operatorname{Sp}(n)` are the powers of $`\omega`:
$`\operatorname{specialWeight}(w)(i) = \omega(w)^i`. -/
theorem specialWeight_apply_eq_omega_pow (n : ℕ) (hq : (q : E) ≠ 0) (w : W) (i : Fin n) :
    specialWeight deg n hq w i = (omega deg hq w : E) ^ (i : ℕ) := by
  simp [specialWeight]

omit [TopologicalSpace W] in
@[simp]
theorem specialWeight_apply (n : ℕ) (hq : (q : E) ≠ 0) (w : W) (i : Fin n) :
    specialWeight deg n hq w i = (q : E) ^ ((deg w).toAdd * i) := by
  rw [specialWeight_apply_eq_omega_pow, coe_omega_apply, zpow_mul, zpow_natCast]

omit [TopologicalSpace W] in
/-- Multiplication by the weights acts coordinatewise; this is the Weil action of
$`\operatorname{Sp}(n)`. -/
private theorem lmul_comp_specialWeight_apply (n : ℕ) (hq : (q : E) ≠ 0) (w : W) (v : Fin n → E)
    (i : Fin n) :
    (Algebra.lmul E (Fin n → E)).toMonoidHom.comp (specialWeight deg n hq) w v i =
      specialWeight deg n hq w i * v i := by
  simp

/-! ### The special parameter -/

variable (q) in
/-- *The special parameter* $`\operatorname{Sp}(n)` on {lean}`Fin n → E`:
$`r(w) e_i = \omega(w)^i \cdot e_i` with $`\omega(w) = q^{\deg w}`, and $`N e_i = e_{i+1}`,
$`N e_{n-1} = 0` (Deligne 1973, §8.4.1, p. 568). -/
def special (n : ℕ) (hdeg : Continuous deg) (hq : (q : E) ≠ 0) :
    WeilDeligneParameter E W (Fin n → E) deg q where
  r := (Algebra.lmul E (Fin n → E)).toMonoidHom.comp (specialWeight deg n hq)
  isOpen_ker := by
    simp only [specialWeight, omega, ← MonoidHom.comp_assoc]
    exact isOpen_ker_comp_deg hdeg _
  N := finShift E n
  isNilpotent_N := isNilpotent_finShift n
  conj_N w := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      lmul_comp_specialWeight_apply, finShift_apply, specialWeight_apply, map_inv, toAdd_inv]
    split_ifs with h
    · simp
    · rw [← mul_assoc, ← zpow_add₀ hq]
      congr 2
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
      ring

variable (hdeg : Continuous deg) (hq : (q : E) ≠ 0)

/-- The Weil action of $`\operatorname{Sp}(n)` is multiplication by the weights. -/
theorem special_r (n : ℕ) (w : W) :
    (special q n hdeg hq).r w = Algebra.lmul E (Fin n → E) (specialWeight deg n hq w) :=
  (rfl)

@[simp]
theorem special_r_apply (n : ℕ) (w : W) (v : Fin n → E) (i : Fin n) :
    (special q n hdeg hq).r w v i = (q : E) ^ ((deg w).toAdd * i) * v i := by
  simp [special]

@[simp]
theorem special_N (n : ℕ) : (special q n hdeg hq).N = finShift E n :=
  (rfl)

/-- In $`\operatorname{Sp}(n)`, $`r(w) e_i = \omega(w)^i \cdot e_i`. -/
theorem special_r_single (n : ℕ) (w : W) (i : Fin n) :
    (special q n hdeg hq).r w (Pi.single i 1) = (q : E) ^ ((deg w).toAdd * i) • Pi.single i 1 := by
  funext j
  rw [special_r_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; rfl
  · simp [Pi.single_eq_of_ne h]

/-- In $`\operatorname{Sp}(n)`, $`N e_i = e_{i+1}` for $`i + 1 < n`. -/
theorem special_N_single (n : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    (special q n hdeg hq).N (Pi.single i 1) = Pi.single ⟨i + 1, hi⟩ 1 :=
  finShift_single i hi

/-- In $`\operatorname{Sp}(n)`, $`N e_{n-1} = 0`. -/
theorem special_N_single_of_add_one_eq (n : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    (special q n hdeg hq).N (Pi.single i 1) = 0 :=
  finShift_single_of_add_one_eq i hi

/-- $`\operatorname{Sp}(n)` is Frobenius semisimple: every $`r(w)` is diagonal. -/
theorem isFrobeniusSemisimple_special (n : ℕ) : (special q n hdeg hq).IsFrobeniusSemisimple :=
  (isFrobeniusSemisimple_def _).mpr fun w _ ↦ by
    rw [special_r]
    exact isSemisimple_lmul _

/-- For $`n \ge 2` the monodromy of $`\operatorname{Sp}(n)` is nonzero. -/
theorem special_N_ne_zero {n : ℕ} (hn : 2 ≤ n) : (special q n hdeg hq).N ≠ 0 := by
  intro h
  have := congr_fun (special_N_single hdeg hq n ⟨0, by omega⟩ (by simp; omega))
    ⟨1, by omega⟩
  rw [h] at this
  simp at this

/-! ### The dual of $`\operatorname{Sp}(2)` -/

/-- The linear isomorphism $`\operatorname{Sp}(2)^\vee \to \operatorname{Sp}(2) \otimes \omega^{-1}`
on underlying spaces: $`f \mapsto (-f e_1, f e_0)`. -/
private def dualSpecialTwoMap : Module.Dual E (Fin 2 → E) →ₗ[E] (Fin 2 → E) :=
  LinearMap.pi ![-Module.Dual.eval E _ (Pi.single 1 1), Module.Dual.eval E _ (Pi.single 0 1)]

private theorem dualSpecialTwoMap_apply (f : Module.Dual E (Fin 2 → E)) :
    dualSpecialTwoMap f = ![-f (Pi.single 1 1), f (Pi.single 0 1)] := by
  funext i
  fin_cases i <;> simp [dualSpecialTwoMap]

/-- {name}`dualSpecialTwoMap` intertwines the dual monodromy $`-N^t` with the shift. -/
private theorem dualSpecialTwoMap_neg_dualMap_finShift (f : Module.Dual E (Fin 2 → E)) :
    dualSpecialTwoMap (-(finShift E 2).dualMap f) = finShift E 2 (dualSpecialTwoMap f) := by
  funext i
  fin_cases i
  · simp [dualSpecialTwoMap_apply, finShift_single_of_add_one_eq (1 : Fin 2) rfl]
  · simp [dualSpecialTwoMap_apply, finShift_single (0 : Fin 2) (by simp)]

private theorem surjective_dualSpecialTwoMap :
    Function.Surjective (dualSpecialTwoMap (E := E)) := fun v ↦
  ⟨v 1 • LinearMap.proj 0 - v 0 • LinearMap.proj 1, funext fun i ↦ by
    fin_cases i <;> simp [dualSpecialTwoMap_apply]⟩

private theorem bijective_dualSpecialTwoMap : Function.Bijective (dualSpecialTwoMap (E := E)) :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq)).mpr surjective_dualSpecialTwoMap, surjective_dualSpecialTwoMap⟩

variable [SeparatelyContinuousMul W]

/-- {name}`dualSpecialTwoMap` intertwines $`r^\vee = r(w^{-1})^t` with the twist of {name}`r` by
$`\omega^{-1}`. -/
private theorem dualSpecialTwoMap_dual_r_apply (w : W) (f : Module.Dual E (Fin 2 → E)) :
    dualSpecialTwoMap ((special q 2 hdeg hq).dual.r w f) =
      ((special q 2 hdeg hq).twist _ (isOpen_ker_omega_inv hdeg hq)).r w
        (dualSpecialTwoMap f) := by
  rw [dual_r, twist_r, Representation.charTwist_apply_apply]
  funext i
  fin_cases i <;>
    simp [dualSpecialTwoMap_apply, Module.Dual.transpose_apply, special_r_single, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ hq)]

/-- *The dual of $`\operatorname{Sp}(2)`* is its twist by $`\omega^{-1}`:
$`\operatorname{Sp}(2)^\vee \cong \operatorname{Sp}(2) \otimes \omega^{-1}`, through
$`e_0^* \mapsto e_1` and $`e_1^* \mapsto -e_0` (Deligne 1973, proof of §8.4.3, p. 569). -/
def dualSpecialTwoIso :
    Iso (special q 2 hdeg hq).dual ((special q 2 hdeg hq).twist _ (isOpen_ker_omega_inv hdeg hq)) :=
  Iso.ofBijective
    { toLinearMap := dualSpecialTwoMap
      isIntertwining' w := LinearMap.ext fun f ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        exact dualSpecialTwoMap_dual_r_apply hdeg hq w f
      comp_N := LinearMap.ext fun f ↦ by
        simpa using dualSpecialTwoMap_neg_dualMap_finShift f }
    bijective_dualSpecialTwoMap

/-- The isomorphism $`\operatorname{Sp}(2)^\vee \cong \operatorname{Sp}(2) \otimes \omega^{-1}`
sends {lean}`f` to $`(-f e_1, f e_0)`. -/
@[simp]
theorem dualSpecialTwoIso_apply (f : Module.Dual E (Fin 2 → E)) :
    dualSpecialTwoIso hdeg hq f = ![-f (Pi.single 1 1), f (Pi.single 0 1)] := by
  rw [dualSpecialTwoIso, Iso.coe_ofBijective]
  exact dualSpecialTwoMap_apply f

/-- The isomorphism $`\operatorname{Sp}(2)^\vee \cong \operatorname{Sp}(2) \otimes \omega^{-1}`
sends $`e_0^*` to $`e_1`. -/
theorem dualSpecialTwoIso_proj_zero :
    dualSpecialTwoIso hdeg hq (LinearMap.proj 0) = (Pi.single 1 1 : Fin 2 → E) := by
  funext i
  fin_cases i <;> simp

/-- The isomorphism $`\operatorname{Sp}(2)^\vee \cong \operatorname{Sp}(2) \otimes \omega^{-1}`
sends $`e_1^*` to $`-e_0`. -/
theorem dualSpecialTwoIso_proj_one :
    dualSpecialTwoIso hdeg hq (LinearMap.proj 1) = -(Pi.single 0 1 : Fin 2 → E) := by
  funext i
  fin_cases i <;> simp

end WeilDeligneParameter

end TauCeti
