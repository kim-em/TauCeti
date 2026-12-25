/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Basic
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets
import scripts.DocRoles

set_option doc.verso true

/-!
# Vectors fixed by $`\Gamma` under a right action of $`\Sigma_0(N)`

Let the monoid $`\Sigma_0(N)` ({forward_lean}`HeckeRing.GL2.Sigma0 N`) act on the right on an
$`R`-module $`M`, recorded as a representation $`A` of $`\Sigma_0(N)^{mop}`, and write
$`m \mid \delta` for $`A(\operatorname{op}(\delta))(m)`. Let $`m` be fixed by a subgroup
$`\Gamma \le \Gamma_0(N)`, viewed in $`\Sigma_0(N)`. Then $`m \mid \delta` depends only on the right
coset $`\Gamma \delta` in $`\operatorname{GL}(2, \mathbb{Q})`, so for a double coset
$`\Gamma g \Gamma = \bigsqcup_i \Gamma \delta_i` with $`\delta_i \in \Sigma_0(N)` the sum
$`\sum_i m \mid \delta_i` does not depend on the representatives, and it is again fixed by
$`\Gamma`: right multiplication by $`\gamma \in \Gamma` permutes the right cosets. At level
$`\Gamma_0(N)` and a prime $`p`, the right cosets of
$`\Gamma_0(N) \operatorname{diag}(1, p) \Gamma_0(N)` are named by {forward_lean}`!![1, b; 0, p]`,
$`b < p`, together with {forward_lean}`!![p, 0; 0, 1]` when $`p \nmid N`, so the sums of the Hecke
operators $`T_p` and $`U_q` preserve the vectors fixed by $`\Gamma_0(N)`. Likewise
$`\iota \gamma = \gamma' \iota` with $`\gamma' = \operatorname{conjJ}(\gamma)`, so the action of
$`\iota` preserves the vectors fixed by a subgroup stable under
{name}`Matrix.SpecialLinearGroup.conjJ`.

These are the coset arguments behind the Hecke operators on modular symbols; the slash on additive
maps on the degree-zero divisors and the slash on functions on the cusps are both instances.

## Main results

* {forward}`HeckeRing.GL2.Sigma0.apply_eq_of_rightCoset_eq`: on a vector fixed by $`\Gamma`, the
  action of $`\delta` depends only on the right coset $`\Gamma \delta`.
* {forward}`HeckeRing.GL2.Sigma0.sum_apply_eq_of_iUnion_eq`: a sum over right-coset representatives
  does not depend on the representatives.
* {forward}`HeckeRing.GL2.Sigma0.apply_sum_apply_eq`: the sum over the right cosets of a double
  coset $`\Gamma g \Gamma` of a vector fixed by $`\Gamma` is again fixed by $`\Gamma`.
* {forward}`HeckeRing.GL2.Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri`,
  {forward}`HeckeRing.GL2.Sigma0.op_toGL_upperTri_smul_injective`: for a prime $`q \mid N`, the
  matrices {forward_lean}`!![1, b; 0, q]` in $`\Sigma_0(N)` name the right cosets of
  $`\Gamma_0(N) \operatorname{diag}(1, q) \Gamma_0(N)`, without repetition.
* {forward}`HeckeRing.GL2.Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri`,
  {forward}`HeckeRing.GL2.Sigma0.op_toGL_elim_scale_upperTri_smul_injective`: for a prime
  $`p \nmid N`, so do {forward_lean}`!![p, 0; 0, 1]` and the {forward_lean}`!![1, b; 0, p]` for
  $`\Gamma_0(N) \operatorname{diag}(1, p) \Gamma_0(N)`.
* {forward}`HeckeRing.GL2.Sigma0.apply_iota_apply_eq`: for $`\Gamma` stable under
  {name}`Matrix.SpecialLinearGroup.conjJ`, the action of $`\iota` preserves the vectors fixed by
  $`\Gamma`.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn MulOpposite DoubleCoset
open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2.Sigma0

variable {R : Type*} [CommSemiring R] {N : ℕ}
variable {M : Type*} [AddCommMonoid M] [Module R M] {A : Representation R (Sigma0 N)ᵐᵒᵖ M}
  {Γ : Subgroup SL(2, ℤ)} {m : M}

/-- *On a vector fixed by {lean}`Γ`, the action of {lean}`δ` depends only on the right coset
$`\Gamma \delta`*: if $`m \mid \gamma = m` for every $`\gamma \in \Gamma \le \Gamma_0(N)` and
$`\Gamma \delta = \Gamma \delta'` in $`\operatorname{GL}(2, \mathbb{Q})`, then
$`m \mid \delta = m \mid \delta'`. -/
theorem apply_eq_of_rightCoset_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {δ δ' : Sigma0 N}
    (h : op (Sigma0.toGL N δ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op (Sigma0.toGL N δ') • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    A (op δ) m = A (op δ') m := by
  obtain ⟨γ, hγ, hγδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  -- `δ' = γ δ` in `Σ₀(N)`, by injectivity of `Σ₀(N) → GL(2, ℚ)`.
  have hδ' : δ' = gamma0ToSigma0 N ⟨γ, hΓ hγ⟩ * δ := Sigma0.toGL_injective <| by
    rw [map_mul, Sigma0.toGL_gamma0ToSigma0, hγδ, inv_mul_cancel_right]
  rw [hδ', op_mul, map_mul, mul_apply_eq_comp, hm _ hγ]

/-- *The sum over right-coset representatives does not depend on the representatives*: two families
in $`\Sigma_0(N)` whose right cosets are pairwise distinct and have the same union give the same sum
$`\sum_i m \mid \delta_i` on every vector {lean}`m` fixed by {lean}`Γ`. -/
theorem sum_apply_eq_of_iUnion_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {δ : ι → Sigma0 N} {δ' : ι' → Sigma0 N}
    (h : ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      ⋃ j, op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ' : Function.Injective fun j ↦
      op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    ∑ i, A (op (δ i)) m = ∑ j, A (op (δ' j)) m := by
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq h hδ hδ'
  exact Fintype.sum_equiv e _ _ fun i ↦ apply_eq_of_rightCoset_eq hΓ hm (he i).symm

/-- *The sum over the right cosets of a double coset is fixed by {lean}`Γ`.* If {lean}`δ` is a
finite family in $`\Sigma_0(N)` whose right cosets $`\Gamma \delta_i` are pairwise distinct and
cover the double coset $`\Gamma g \Gamma` in $`\operatorname{GL}(2, \mathbb{Q})`, and {lean}`m` is
fixed by {lean}`Γ`, then so is $`\sum_i m \mid \delta_i`: right multiplication by
$`\gamma \in \Gamma` permutes the right cosets. -/
theorem apply_sum_apply_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    A (op (gamma0ToSigma0 N γ)) (∑ i, A (op (δ i)) m) = ∑ i, A (op (δ i)) m := by
  set c := gamma0ToSigma0 N γ
  have hc : Sigma0.toGL N c ∈ Γ.map (mapGL ℚ) := by
    rw [Sigma0.toGL_gamma0ToSigma0]
    exact Subgroup.mem_map_of_mem _ hγ
  -- The cosets of the shifted family `δᵢ c` are those of `δᵢ`, translated by `c`.
  have hshift (i : ι) :
      op (Sigma0.toGL N (δ i * c)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        op (Sigma0.toGL N c) • op (Sigma0.toGL N (δ i)) •
          (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    rw [map_mul, op_mul, mul_smul]
  calc A (op c) (∑ i, A (op (δ i)) m) = ∑ i, A (op (δ i * c)) m := by
        simp [map_sum, op_mul]
    _ = ∑ i, A (op (δ i)) m := by
      refine sum_apply_eq_of_iUnion_eq hΓ hm ?_ ?_ hinj
      · -- Right multiplication by `c ∈ Γ` preserves the double coset `Γ g Γ`.
        simp_rw [hshift, ← Set.smul_set_iUnion, ← hcover, op_smul_doubleCoset_of_mem hc]
      · simp_rw [hshift]
        exact (MulAction.injective (op (Sigma0.toGL N c))).comp hinj

/-! ### The right cosets of $`\Gamma_0(N) \operatorname{diag}(1, p) \Gamma_0(N)` -/

/-- *The $`U_q` representatives cover $`\Gamma_0(N) \operatorname{diag}(1, q) \Gamma_0(N)`*, for a
prime $`q \mid N`: the double coset is the union of the right cosets
$`\Gamma_0(N) \begin{pmatrix} 1 & b \\ 0 & q \end{pmatrix}`, $`b < q`. -/
theorem doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) :
    doubleCoset (natDiagGL 2 ![1, q]) ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ b, op (Sigma0.toGL N (Sigma0.upperTri N q b)) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_dvd hq hqN]
  simp only [Sigma0.toGL_upperTri]

/-- *The right cosets $`\Gamma \begin{pmatrix} 1 & b \\ 0 & q \end{pmatrix}`, $`b < q`, are pairwise
distinct*, for any subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`. -/
theorem op_toGL_upperTri_smul_injective (q : ℕ) :
    Function.Injective fun b : Fin q ↦
      op (Sigma0.toGL N (Sigma0.upperTri N q b)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  simpa only [Sigma0.toGL_upperTri] using op_upperTriRep_smul_injective (p := q) (G := Γ)

/-- Modulo $`\Gamma_0(N)`, the coset of the $`T_p` representative $`i` is the coset of
{forward_lean}`primeRep σ p i`, where $`\sigma \in \Gamma_0(N)` has bottom row $`(N, p)`. -/
private theorem op_toGL_elim_smul_eq_primeRep {p : ℕ} (hp : p.Prime) (hcop : p.Coprime N) :
    (fun i : Option (Fin p) ↦
      op (Sigma0.toGL N (i.elim (Sigma0.scale N p hp.pos hcop) (Sigma0.upperTri N p))) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep (gamma0Twist N p hcop) p i) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  funext i
  cases i with
  | none =>
    refine (rightCoset_eq_iff _).mpr ?_
    rw [Option.elim_none, primeRep_none, Sigma0.toGL_scale, mul_inv_cancel_right]
    exact Subgroup.mem_map_of_mem _ (gamma0Twist_mem_Gamma0 hcop)
  | some b =>
    rw [Option.elim_some, primeRep_some]
    exact congrArg (op · • _) (Sigma0.toGL_upperTri p b)

/-- *The $`T_p` representatives cover $`\Gamma_0(N) \operatorname{diag}(1, p) \Gamma_0(N)`*, for a
prime $`p \nmid N`: the double coset is the union of the right cosets of {lean}`!![p, 0; 0, 1]`
(index {name}`none`) and of {forward_lean}`!![1, b; 0, p]`, $`b < p` (index {forward_lean}`some b`).
-/
theorem doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri {p : ℕ} (hp : p.Prime)
    (hcop : p.Coprime N) :
    doubleCoset (natDiagGL 2 ![1, p]) ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin p),
        op (Sigma0.toGL N (i.elim (Sigma0.scale N p hp.pos hcop) (Sigma0.upperTri N p))) •
          ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp
    (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)]
  exact congrArg Set.iUnion (op_toGL_elim_smul_eq_primeRep hp hcop).symm

/-- *The $`p + 1` right cosets of the $`T_p` representatives modulo $`\Gamma_0(N)` are pairwise
distinct*, for a prime $`p \nmid N`. -/
theorem op_toGL_elim_scale_upperTri_smul_injective {p : ℕ} (hp : p.Prime) (hcop : p.Coprime N) :
    Function.Injective fun i : Option (Fin p) ↦
      op (Sigma0.toGL N (i.elim (Sigma0.scale N p hp.pos hcop) (Sigma0.upperTri N p))) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [op_toGL_elim_smul_eq_primeRep hp hcop]
  exact op_primeRep_smul_injective hp.one_lt

/-! ### The involution $`\iota` -/

/-- *The action of $`\iota` preserves the vectors fixed by {lean}`Γ`*, for a right action {lean}`A`
of $`\Sigma_0(N)` and a subgroup $`\Gamma \le \Gamma_0(N)` stable under conjugation by $`\iota`
({name}`Matrix.SpecialLinearGroup.conjJ`): $`\iota \gamma = \gamma' \iota` with
$`\gamma' = \operatorname{conjJ}(\gamma) \in \Gamma`, and $`\gamma'` fixes {lean}`m`. -/
theorem apply_iota_apply_eq (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    A (op (gamma0ToSigma0 N γ)) (A (op (iota N)) m) = A (op (iota N)) m := by
  rw [← mul_apply_eq_comp, ← map_mul, ← op_mul, iota_mul_gamma0ToSigma0, op_mul, map_mul,
    mul_apply_eq_comp, hm _ (hΓι _ hγ)]

end HeckeRing.GL2.Sigma0
