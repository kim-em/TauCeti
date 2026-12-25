/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.UpperTriFactorization
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of the upper-triangular Hecke sum at level-supported indices

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum` defines
$`\operatorname{heckeSlashUpperTri}(k, p, f) = \sum_{b < p} f \mid_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`,
and {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Periodic` shows it
preserves invariance under the single matrix $`T`. That is far short of an operator: to act on
$`M_k(\Gamma_1(N))` the sum has to preserve invariance under the whole group. This file proves the
basic case when $`p` divides the level, then obtains every index supported on the level by composing
those basic sums.

## The permutation

Write $`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)`, so $`N \mid c` and
hence $`p \mid c`. Then

$`\begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix} \cdot \gamma = \begin{pmatrix} a + jc & b + jd \\ pc & pd \end{pmatrix}`,

and one asks for a factorisation $`\gamma' \cdot \begin{pmatrix} 1 & j' \\ 0 & p \end{pmatrix}` with
$`\gamma' \in \Gamma_0(N)`. Matching entries forces
$`\gamma' = \begin{pmatrix} a + jc & b' \\ pc & d - cj' \end{pmatrix}` and
$`p b' = b + jd - (a + jc) j'`, so $`j'` must solve

$`(a + jc)(j') \equiv b + jd(\operatorname{mod}(p))`.

That has a unique solution in $`[0, p)` exactly when $`a + jc` is invertible modulo $`p`, and
$`\operatorname{upperTriShift}(p, \gamma, j)` is it. On $`\Gamma_0(p)` invertibility is automatic
and uniform in $`j`: $`p \mid c` collapses $`a + jc` to $`a`, and the determinant identity
$`ad - bc = 1` reduces to $`ad \equiv 1 (\operatorname{mod}(p))`, exhibiting $`d` as the inverse of
$`a`, so the solution takes the closed form

$`j' = d b + j d^2 \bmod p`.

It is a bijection of {forward_lean}`Fin p` there, because $`d^2` is again invertible modulo $`p`.
Slashing therefore permutes the summands, and the sum is unchanged up to the scalar by which
$`\gamma'` acts on $`f`.

The map is defined by the general formula rather than the closed one because the closed form is
false off $`\Gamma_0(p)`: when $`p \nmid c` the entry $`a + jc` varies with $`j` and can vanish, and
then the congruence has no solution at all. The definition and the general factorisation
{name}`HeckeRing.GL2.exists_mem_Gamma0_upperTriRep_mul_of_isUnit`, both imported from
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.UpperTriFactorization`, are stated at exactly the
offsets where it does — those with $`a + jc` invertible.

Two facts make that scalar behave. The new lower-right entry is
$`d - c(j') \equiv d(\operatorname{mod}(N))`, so $`\gamma'` has the _same_
{name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map` value as $`\gamma`; and if
$`\gamma \in \Gamma_1(N)` then $`\gamma' \in \Gamma_1(N)`. So the hypothesis on $`f` is only ever
used at matrices congruent to $`\gamma` in the relevant sense, which is what lets the nebentypus
version below carry a fixed character.

⚠ $`p \mid N` is essential to the direct permutation argument, not a convenience. The general
level-supported theorem below instead composes sums at prime divisors of $`N`. When $`p` is prime
and $`p \nmid N`, the classical double coset has one further left coset, represented by
{forward_lean}`!![p, 0; 0, 1]` up to a $`\Gamma_0(N)` twist, and the sum over the upper-triangular
representatives alone is _not_ invariant.

## Where the factorisation lives

The offset map {name}`HeckeRing.GL2.upperTriShift` and the coset factorisation it feeds —
{name (full := HeckeRing.GL2.exists_mem_Gamma0_upperTriRep_mul)}`exists_mem_Gamma0_upperTriRep_mul`
and its two variants — are statements about matrices and congruence subgroups, with no slash action
in them, and live in {module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.UpperTriFactorization`. This
file imports them and supplies the analytic half.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0`: the equivariance, stated
  with an arbitrary scalar so that both corollaries below are instances of it.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_mem_Gamma1`: the sum of a
  $`\Gamma_1(N)`-invariant function is $`\Gamma_1(N)`-invariant.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_nebentypus`: the sum of a function with
  nebentypus $`\chi` has nebentypus $`\chi`.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_nebentypus_of_primeFactors_subset`: the
  same conclusion for every index whose prime factors divide $`N`.

## References

The generality of the offset map follows the descent formalisation in the AINTLIB LeanModularForms
project ([LeanModularForms/StrongMultiplicityOne/DescentCosets.lean][DescentCosets], Chris Birkbeck,
commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), whose the source's
existence lemma for unit-offset factorisations and the source's lemma on the upper-triangular action
on descent cosets solve the same congruence at each call site. No code is adapted from it.

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.

[DescentCosets]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/DescentCosets.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane HeckeRing.GLn CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ}

/-- *The upper-triangular sum is $`\Gamma_0(N)`-equivariant at $`p \mid N`.* The hypothesis is
imposed only at matrices of $`\Gamma_0(N)` with the same lower-right entry modulo {lean}`N` as
{lean}`γ`, which is all the factorisation ever produces; the scalar {lean}`u` is left free so that
the two corollaries below — $`\Gamma_1(N)`-invariance and nebentypus transport — are both instances.
-/
theorem heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0 (k : ℤ) (hpN : p ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {f : ℍ → ℂ} {u : ℂ}
    (hf : ∀ δ ∈ Gamma0 N, ((δ 1 1 : ℤ) : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) →
      f ∣[k] (mapGL ℚ δ : GL (Fin 2) ℚ) = u • f) :
    heckeSlashUpperTri k p f ∣[k] (mapGL ℚ γ : GL (Fin 2) ℚ)
      = u • heckeSlashUpperTri k p f := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [heckeSlashUpperTri_def]
  have : NeZero p := ⟨hp⟩
  rw [heckeSlashUpperTri_def, SlashAction.sum_slash, Finset.smul_sum]
  have key : ∀ j : Fin p,
      (f ∣[k] (upperTriRep p j : GL (Fin 2) ℚ)) ∣[k] (mapGL ℚ γ : GL (Fin 2) ℚ)
        = u • (f ∣[k] (upperTriRep p (upperTriShift p γ j) : GL (Fin 2) ℚ)) := fun j ↦ by
    obtain ⟨γ', hγ', hdd, hmul⟩ := exists_mem_Gamma0_upperTriRep_mul_of_mem_Gamma0 hpN hγ j
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, hf γ' hγ' hdd,
      ModularForm.rat_smul_slash_of_det_pos k (det_upperTriRep_pos p _) f u]
  rw [Finset.sum_congr rfl fun j _ ↦ key j]
  exact Fintype.sum_bijective (upperTriShift p γ)
    (upperTriShift_bijective (Gamma0_le_Gamma0_of_dvd hpN hγ))
    (fun j ↦ u • (f ∣[k] (upperTriRep p (upperTriShift p γ j) : GL (Fin 2) ℚ)))
    (fun j ↦ u • (f ∣[k] (upperTriRep p j : GL (Fin 2) ℚ))) fun _ ↦ rfl

/-- *The upper-triangular sum preserves $`\Gamma_1(N)`-invariance at $`p \mid N`* — the invariance
that turns it into an operator on $`M_k(\Gamma_1(N))`. -/
theorem heckeSlashUpperTri_slash_mapGL_of_mem_Gamma1 (k : ℤ) (hpN : p ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) {f : ℍ → ℂ}
    (hf : ∀ δ ∈ Gamma1 N, f ∣[k] (mapGL ℚ δ : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p f ∣[k] (mapGL ℚ γ : GL (Fin 2) ℚ) = heckeSlashUpperTri k p f := by
  have h11 : ((γ 1 1 : ℤ) : ZMod N) = 1 := (mem_Gamma1_iff.mp hγ).2
  have h := heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0 (u := 1) k hpN
    (Gamma1_le_Gamma0 N hγ) (f := f) fun δ hδ hd ↦ by
      rw [hf δ (mem_Gamma1_iff.mpr ⟨hδ, hd.trans h11⟩), one_smul]
  rwa [one_smul] at h

/-- *The upper-triangular sum preserves the nebentypus at $`p \mid N`*: if {lean}`f` transforms
under $`\Gamma_0(N)` by the character {lean}`χ`, so does {lean}`heckeSlashUpperTri k p f`. This is
the function-level statement behind the fact that the operator preserves $`M_k(N, \chi)`. -/
theorem heckeSlashUpperTri_slash_mapGL_of_nebentypus (k : ℤ) (hpN : p ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) (γ : ↥(Gamma0 N)) {f : ℍ → ℂ}
    (hf : ∀ δ : ↥(Gamma0 N), f ∣[k] (mapGL ℚ (δ : SL(2, ℤ)) : GL (Fin 2) ℚ)
      = (↑(χ ((Gamma0Map N).toHomUnits δ)) : ℂ) • f) :
    heckeSlashUpperTri k p f ∣[k] (mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ)
      = (↑(χ ((Gamma0Map N).toHomUnits γ)) : ℂ) • heckeSlashUpperTri k p f := by
  apply heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0 k hpN γ.property
  intro δ hδ hd
  have hmap : (Gamma0Map N).toHomUnits ⟨δ, hδ⟩ = (Gamma0Map N).toHomUnits γ := Units.ext hd
  rw [hf ⟨δ, hδ⟩, hmap]

/-- *The upper-triangular sum preserves the nebentypus at every index supported on the level.* If
{lean}`f` transforms under $`\Gamma_0(N)` by the character {lean}`χ`, so does
{lean}`heckeSlashUpperTri k n f`.

The divisor case above does not apply directly at $`n = q^2`, since $`\Gamma_0(N)` need not lie in
$`\Gamma_0(q^2)`. Instead the index is peeled apart one prime at a time, and the composition law for
upper-triangular sums reduces to the divisor case. -/
theorem heckeSlashUpperTri_slash_mapGL_of_nebentypus_of_primeFactors_subset (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ)
    (hn : n.primeFactors ⊆ N.primeFactors) (γ : ↥(Gamma0 N)) {f : ℍ → ℂ}
    (hf : ∀ δ : ↥(Gamma0 N), f ∣[k] (mapGL ℚ (δ : SL(2, ℤ)) : GL (Fin 2) ℚ)
      = (↑(χ ((Gamma0Map N).toHomUnits δ)) : ℂ) • f) :
    heckeSlashUpperTri k n f ∣[k] (mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ)
      = (↑(χ ((Gamma0Map N).toHomUnits γ)) : ℂ) • heckeSlashUpperTri k n f := by
  induction n using Nat.strong_induction_on generalizing γ with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [heckeSlashUpperTri_def]
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [heckeSlashUpperTri_one]
      exact hf γ
    · have hq : n.minFac.Prime := Nat.minFac_prime hn1
      have hqn : n.minFac ∣ n := Nat.minFac_dvd n
      have hqN : n.minFac ∣ N :=
        (Nat.mem_primeFactors.mp (hn (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩))).2.1
      have hmlt : n / n.minFac < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hq.one_lt
      have hmn : (n / n.minFac).primeFactors ⊆ N.primeFactors :=
        (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqn) hn0).trans hn
      have key : heckeSlashUpperTri k n f
          = heckeSlashUpperTri k n.minFac (heckeSlashUpperTri k (n / n.minFac) f) := by
        rw [heckeSlashUpperTri_heckeSlashUpperTri k n.minFac (n / n.minFac) f,
          Nat.div_mul_cancel hqn]
      rw [key]
      exact heckeSlashUpperTri_slash_mapGL_of_nebentypus k hqN χ γ
        fun δ ↦ ih _ hmlt hmn δ

end HeckeRing.GL2

end
