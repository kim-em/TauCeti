/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Inductions
public import TauCeti.Algebra.Polynomial.Expand
public import TauCeti.LinearAlgebra.Projection.LeftInverse
import Mathlib.Algebra.Polynomial.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Left inverses for which $`id - \varphi` does not reach the kernel

On the polynomial ring $`R[X]`, multiplication by $`X` has the left inverse {name}`Polynomial.divX`,
which drops the constant coefficient and lowers the other degrees by one. The kernel of
{name (full := Polynomial.divX)}`divX` consists of the constants, while the only polynomial fixed by
{name (full := Polynomial.divX)}`divX` is $`0`: its coefficients would all be equal, and all but
finitely many of them vanish. So when $`R` is nontrivial, the map $`id - \varphi` from the
$`\psi`-fixed vectors to $`\ker \psi`, for $`\varphi = X \cdot \cdot` and $`\psi` =
{name (full := Polynomial.divX)}`divX`, is not surjective. This is the shift example showing that
surjectivity of that map, {name}`LinearMap.fixedSubmoduleToKer`, is not a formal consequence of
$`\psi \circ \varphi = \operatorname{id}` ({name}`LinearMap.map_ker_fixedSubmoduleToKer` computes
only its kernel).

The map can fail to be surjective even when many vectors are $`\psi`-fixed: on $`R[X]` take
$`\varphi = \operatorname{expand}(3)` and its left inverse $`\psi = \operatorname{contract}(3)`. The
variable $`X` lies in the kernel of $`\psi`, but if $`x - \varphi x = X` with $`\psi x = x`, then
$`x` has coefficient $`1` at every power of $`3`, which no polynomial has
({forward}`TauCeti.ExpandContractLeftInverse.exists_not_surjective_fixedSubmoduleToKer`).

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), §4.2.
-/

public section

open Polynomial

namespace TauCeti.DivXLeftInverse

variable (R : Type*) [CommRing R]

/-- {name}`Polynomial.divX` as an {lean}`R`-linear endomorphism of $`R[X]`. -/
noncomputable def divXLinear : Module.End R R[X] where
  __ := divX_hom
  map_smul' a p := by simp [smul_eq_C_mul]

@[simp]
theorem divXLinear_apply (p : R[X]) : divXLinear R p = divX p :=
  divX_hom_toFun

/-- {name}`divX` is a left inverse of multiplication by {name}`X`. -/
theorem divXLinear_comp_mulLeft_X : divXLinear R ∘ₗ LinearMap.mulLeft R (X : R[X]) = .id :=
  LinearMap.ext fun p ↦ by
    ext n
    simp [coeff_divX, coeff_X_mul]

/-- The only polynomial fixed by {name}`divX` is $`0`. -/
theorem fixedSubmodule_divXLinear : (divXLinear R).fixedSubmodule = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
  have hp : ∀ n, p.coeff (n + 1) = p.coeff n := fun n ↦ by
    simpa [coeff_divX] using
      congr_arg (fun q : R[X] ↦ q.coeff n) ((LinearMap.mem_fixedSubmodule_iff).1 hp)
  have hc : ∀ n, p.coeff n = p.coeff 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [hp, ih]
  ext n
  rw [coeff_zero, hc, ← hc (p.natDegree + 1), coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

/-- For $`\varphi = X \cdot \cdot` and $`\psi` = {name (full := Polynomial.divX)}`divX`, the map
$`id - \varphi` from the $`\psi`-fixed vectors to $`\ker \psi` is not surjective. -/
theorem not_surjective_fixedSubmoduleToKer [Nontrivial R] :
    ¬ Function.Surjective (LinearMap.fixedSubmoduleToKer (divXLinear_comp_mulLeft_X R)) := by
  intro h
  obtain ⟨⟨p, hp⟩, hpc⟩ := h ⟨C 1, by simp⟩
  rw [fixedSubmodule_divXLinear, Submodule.mem_bot] at hp
  subst hp
  have := congr(Subtype.val $hpc)
  simp only [LinearMap.coe_fixedSubmoduleToKer_apply, map_zero, sub_zero] at this
  exact one_ne_zero (C_injective (this.symm.trans C_0.symm))

end TauCeti.DivXLeftInverse

namespace TauCeti.ExpandContractLeftInverse

/-- The map $`1 - \varphi` from the $`\psi`-fixed vectors to the kernel of $`\psi` need not be
surjective, even though $`\psi \circ \varphi = \operatorname{id}`. For instance, on $`R[X]` take
$`\varphi = \operatorname{expand}(3)` and its left inverse $`\psi = \operatorname{contract}(3)`: the
variable {name}`X` lies in the kernel of $`\psi` but is not $`x - \varphi x` for any $`\psi`-fixed
$`x`. -/
theorem exists_not_surjective_fixedSubmoduleToKer (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (φ ψ : Module.End R R[X]) (h : ψ ∘ₗ φ = LinearMap.id),
      ¬ Function.Surjective (LinearMap.fixedSubmoduleToKer h) := by
  have h3 : (3 : ℕ) ≠ 0 := by norm_num
  refine ⟨(expand R 3).toLinearMap, contractLinearMap h3, contractLinearMap_comp_expand h3,
    fun hs ↦ ?_⟩
  have hX : X ∈ LinearMap.ker (contractLinearMap (R := R) h3) := by
    rw [LinearMap.mem_ker]
    ext n
    simp only [contractLinearMap_apply, coeff_contract h3, coeff_X, coeff_zero, ite_eq_right_iff]
    omega
  obtain ⟨⟨x, hx⟩, hxX⟩ := hs ⟨X, hX⟩
  rw [LinearMap.mem_fixedSubmodule_iff] at hx
  have hx1 : x.coeff 1 = 1 := by
    have hsub : x - expand R 3 x = X :=
      (LinearMap.coe_fixedSubmoduleToKer_apply _ _).symm.trans (congrArg Subtype.val hxX)
    have := congrArg (fun p : R[X] ↦ p.coeff 1) hsub
    simpa [coeff_expand (by norm_num : 0 < 3)] using this
  -- A `ψ`-fixed polynomial has `x.coeff n = x.coeff (n * 3)`, so `x.coeff 1 = x.coeff (3 ^ k)`.
  have hpow (k : ℕ) : x.coeff (3 ^ k) = 1 := by
    induction k with
    | zero => simpa using hx1
    | succ k ih => rw [pow_succ, ← coeff_contract h3, ← contractLinearMap_apply h3, hx, ih]
  have hlt : x.natDegree < 3 ^ x.natDegree := Nat.lt_pow_self (by norm_num)
  exact one_ne_zero ((hpow _).symm.trans (coeff_eq_zero_of_natDegree_lt hlt))

end TauCeti.ExpandContractLeftInverse
