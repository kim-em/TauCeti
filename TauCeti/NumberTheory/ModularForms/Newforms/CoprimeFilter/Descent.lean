/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.CoprimeFilter.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Descent.CharacterSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The coprime filter descends one prime

Let $`f \in S_k(\Gamma_1(N), \chi)` vanish at every index coprime to $`p \cdot L`, for a prime
$`p \mid N` with $`\chi` the pull-back of a character $`\chi_0` modulo $`N / p`, and a squarefree
$`L` coprime to $`p` whose primes divide $`N`. The coprime filter of $`f`
({module}`TauCeti.NumberTheory.ModularForms.Newforms.CoprimeFilter.Basic`) is a form of level
$`L \cdot N` supported on the multiples of $`p`, so peeling $`p` off it
({module}`TauCeti.NumberTheory.ModularForms.Newforms.Descent.CharacterSpace`) gives a form
$`g \in S_k(\Gamma_1(L \cdot N / p), \chi_0 \circ \pi)` with $`a_m(g) = a_{pm}(f)` at the indices
$`m` coprime to $`L`, and $`0` elsewhere: the coefficients of $`f` along the multiples of $`p` are
those of a form of lower level, with the lowered nebentypus. This is Miyake's "$`V_p`-descent
identity" in the proof of Lemma 4.6.7, and the strong multiplicity one argument descends along it
one prime at a time.

## Main results

* {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_coeff_mul`: the
  descended form $`g \in S_k(\Gamma_1(L \cdot N / p), \chi_0 \circ \pi)` with $`a_m(g) = a_{pm}(f)`
  for $`m` coprime to $`L` and $`a_m(g) = 0` otherwise.

## Provenance

Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB` @ [eb9621e7][AINTLIB-eb9621e]),
[LeanModularForms/StrongMultiplicityOne/SquarefreeDecomp.lean][SquarefreeDecomp],
theorem [miyake\_V\_p\_descend\_identity\_with\_char][SquarefreeDecomp-941] and its degenerate
case [miyake\_V\_p\_descend\_with\_char\_of\_vanishing][SquarefreeDecomp-906]. The source
states the level as $`l' \cdot (N / p)` and
transports the descended form across $`(l' \cdot N) / p = l' \cdot (N / p)`; here the level is
$`L \cdot N / p` as the dichotomy produces it, so nothing is transported, and the source's first
conclusion ($`a_n(f) = a_{n/p}(g)` for $`p \mid n` coprime to $`l'`) is the second one read at
$`n = p \cdot m`, so it is not restated. The dichotomy step is the peeling theorem of
{module}`TauCeti.NumberTheory.ModularForms.Newforms.Descent.CharacterSpace`.

## References

* {cite "miyake1989"}[T. Miyake, _Modular forms_], Lemma 4.6.7.

[AINTLIB-eb9621e]: https://github.com/CBirkbeck/AINTLIB/tree/eb9621e7bcb0ce220ad53983ec45d987cb5b9002
[SquarefreeDecomp]: https://github.com/CBirkbeck/AINTLIB/blob/eb9621e7bcb0ce220ad53983ec45d987cb5b9002/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/SquarefreeDecomp.lean
[SquarefreeDecomp-941]: https://github.com/CBirkbeck/AINTLIB/blob/eb9621e7bcb0ce220ad53983ec45d987cb5b9002/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/SquarefreeDecomp.lean#L941
[SquarefreeDecomp-906]: https://github.com/CBirkbeck/AINTLIB/blob/eb9621e7bcb0ce220ad53983ec45d987cb5b9002/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/SquarefreeDecomp.lean#L906
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- *The coprime filter descends one prime.* For $`f \in S_k(\Gamma_1(N), \chi)` vanishing at every
index coprime to $`p \cdot L`, with $`p \mid N` prime, {lean}`χ` the pull-back of {lean}`χ₀` modulo
$`N / p`, and {lean}`L` squarefree, coprime to {lean}`p`, with primes dividing {lean}`N`, there is
$`g \in S_k(\Gamma_1(L \cdot N / p), \chi_0 \circ \pi)` whose coefficients are those of {lean}`f`
along the multiples of {lean}`p`: $`a_m(g) = a_{pm}(f)` for $`m` coprime to {lean}`L`, and
$`a_m(g) = 0` otherwise. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_coeff_mul
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {p L : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    {χ₀ : (ZMod (N / p))ˣ →* ℂˣ} (hcomp : χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN)))
    (hL : Squarefree L) (hLN : L.primeFactors ⊆ N.primeFactors) (hpL : Nat.Coprime p L)
    (hvan : ∀ n, Nat.Coprime n (p * L) → (qExpansion 1 f).coeff n = 0) :
    ∃ g : CuspForm ((Gamma1 (L * N / p)).map (mapGL ℝ)) k,
      g ∈ cuspFormCharSpace k
        (χ₀.comp (ZMod.unitsMap (Nat.mul_div_assoc L hpN ▸ dvd_mul_left (N / p) L))) ∧
        ∀ m, (qExpansion 1 g).coeff m =
          if Nat.Coprime m L then (qExpansion 1 f).coeff (p * m) else 0 := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero hL.ne_zero (NeZero.ne N)⟩
  have hpLN : p ∣ L * N := dvd_mul_of_dvd_right hpN L
  obtain ⟨G, hGχ, hGsupp, hGcoeff⟩ :=
    exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd_mul χ hf hp hLN hvan
  -- the nebentypus of the filter, factored through `L * N / p`
  have hGχ' : G ∈ cuspFormCharSpace k
      ((χ₀.comp (ZMod.unitsMap (Nat.mul_div_assoc L hpN ▸ dvd_mul_left (N / p) L))).comp
        (ZMod.unitsMap (Nat.div_dvd_of_dvd hpLN))) := by
    rw [hcomp, MonoidHom.comp_assoc, ZMod.unitsMap_comp] at hGχ
    rwa [MonoidHom.comp_assoc, ZMod.unitsMap_comp]
  obtain ⟨g, hgχ, hgcoeff⟩ :=
    exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_dvd_of_qExpansionSupportedOnDvd hpLN _
      hGχ' hGsupp
  refine ⟨g, hgχ, fun m ↦ ?_⟩
  have h := hgcoeff (p * m)
  rw [hGcoeff] at h
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hp.pos,
    Nat.coprime_mul_iff_left, and_iff_right hpL] at h
  exact h.symm

end TauCeti
