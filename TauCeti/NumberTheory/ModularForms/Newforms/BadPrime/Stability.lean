/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import scripts.DocRoles

set_option doc.verso true

/-!
# Stability of the new subspace under the bad-prime operators

For a prime $`p` dividing the level $`N`, the operator $`U_p = T_p` maps the new subspace
$`S_k(\Gamma_1(N))^{new}` into itself. With the good primes, the new subspace is stable under $`T_p`
at every prime. Together with its stability under the diamond operators, and that of the old
subspace under every $`T_p` and every diamond operator, this is Diamond–Shurman's Proposition 5.6.2:
both subspaces are stable under the whole Hecke algebra.

At a good prime the stability of the new subspace comes from that of the old subspace, since the
Petersson adjoint of $`T_p` is $`\langle p\rangle^{-1} T_p`. At $`p \mid N` that argument is not
available: the adjoint of $`U_p` is not a multiple of $`U_p`, and the stability of the old subspace
only gives the stability of the new subspace under the adjoint. Instead, the newforms span the new
subspace ({name}`HeckeRing.GL2.Newform.span_range_toCuspForm_eq_cuspFormsNew`), and each of them is
a $`U_p`-eigenvector ({name}`HeckeRing.GL2.Newform.heckeUCuspNat_eq_qExpansion_coeff_smul`, proved
without any bad-prime stability), so $`U_p` carries a spanning family of the new subspace into it.

On a character space $`S_k(N, \chi)`, where the Hecke ring of $`\Gamma_0(N)` acts, the new part is
then stable under every prime generator, hence under every $`T_n`
({name}`HeckeRing.GL2.heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_of_forall_prime_dvd`).

## Main results

* {forward}`TauCeti.heckeTCuspNat_mem_cuspFormsNew`: $`T_p` maps the new subspace into itself, for
  every prime $`p`, with {forward}`TauCeti.cuspFormsNew_map_heckeTCuspNat_le` its
  {name}`Submodule.map` form.
* {forward}`TauCeti.heckeUCuspNat_mem_cuspFormsNew`: its specialization to $`U_p`, for a prime
  $`p \mid N`, with {forward}`TauCeti.cuspFormsNew_map_heckeUCuspNat_le` its {name}`Submodule.map`
  form.
* {forward}`TauCeti.coe_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspFormsNew`: the new
  part of $`S_k(N, \chi)` is stable under every $`T_n`, with
  {forward}`TauCeti.cuspFormsNew_comap_map_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_le` its
  {name}`Submodule.map` form.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.6.2.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], Theorem 4.6.13.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups

namespace TauCeti

variable {k : ℤ} {N p : ℕ} [NeZero N]

/-- *The new subspace is stable under every $`T_p`*: for every prime {lean}`p`, whether or not it
divides the level, $`T_p` maps $`S_k(\Gamma_1(N))^{new}` into itself. This is the new-space half of
Diamond–Shurman's Proposition 5.6.2 for the operators $`T_p`. At a good prime it is
{name}`heckeTCuspNat_mem_cuspFormsNew_of_coprime`; at $`p \mid N` the newforms span the new subspace
and $`T_p = U_p` scales each of them. -/
theorem heckeTCuspNat_mem_cuspFormsNew (hp : p.Prime)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormsNew N k) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    HeckeRing.GL2.heckeTCuspNat k p f ∈ cuspFormsNew N k := by
  by_cases hpN : Nat.Coprime p N
  · exact heckeTCuspNat_mem_cuspFormsNew_of_coprime hp hpN hf
  have hpN : p ∣ N := (Nat.Prime.dvd_iff_not_coprime hp).2 hpN
  -- the newforms span the new subspace, and `T_p = U_p` scales each of them
  refine (Submodule.span_le
    (p := (cuspFormsNew N k).comap (HeckeRing.GL2.heckeUCuspNat k p hp hpN))).mpr ?_
    (HeckeRing.GL2.Newform.span_range_toCuspForm_eq_cuspFormsNew.ge hf)
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, g.heckeUCuspNat_eq_qExpansion_coeff_smul hp hpN]
  exact Submodule.smul_mem _ _ g.isNew

/-- The new subspace is stable under every $`T_p`, in the {name}`Submodule.map` form. -/
theorem cuspFormsNew_map_heckeTCuspNat_le (hp : p.Prime) (k : ℤ) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (cuspFormsNew N k).map (HeckeRing.GL2.heckeTCuspNat k p) ≤ cuspFormsNew N k := by
  rw [Submodule.map_le_iff_le_comap]
  exact fun _ hf ↦ heckeTCuspNat_mem_cuspFormsNew hp hf

/-- *The new subspace is stable under the bad-prime operator $`U_p`*: for a prime {lean}`p` dividing
the level, $`U_p = T_p` maps $`S_k(\Gamma_1(N))^{new}` into itself. This is the specialization of
{name}`heckeTCuspNat_mem_cuspFormsNew` to the primes dividing the level. -/
theorem heckeUCuspNat_mem_cuspFormsNew (hp : p.Prime) (hpN : p ∣ N)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormsNew N k) :
    HeckeRing.GL2.heckeUCuspNat k p hp hpN f ∈ cuspFormsNew N k :=
  heckeTCuspNat_mem_cuspFormsNew hp hf

/-- The new subspace is stable under $`U_p` for $`p \mid N`, in the {name}`Submodule.map` form. -/
theorem cuspFormsNew_map_heckeUCuspNat_le (hp : p.Prime) (hpN : p ∣ N) (k : ℤ) :
    (cuspFormsNew N k).map (HeckeRing.GL2.heckeUCuspNat k p hp hpN) ≤ cuspFormsNew N k :=
  cuspFormsNew_map_heckeTCuspNat_le hp k

/-- *The new part of $`S_k(N, \chi)` is stable under every Hecke operator $`T_n`*, the composite
element $`\operatorname{heckeTCompositeGamma0}(N, n)` of the $`\Gamma_0(N)` Hecke ring acting on
$`S_k(N, \chi)`, whether or not {lean}`n` shares a factor with the level. This is the new-space half
of Diamond–Shurman's Proposition 5.6.2 for the operators $`T_n`; the old-space half is
{name}`coe_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspFormsOld`. -/
theorem coe_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspFormsNew
    {χ : (ZMod N)ˣ →* ℂˣ} (n : ℕ) {F : cuspFormCharSpace k χ}
    (hF : (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ cuspFormsNew N k) :
    (HeckeRing.GL2.heckeRingHomCuspCharSpace k χ (HeckeRing.GL2.heckeTCompositeGamma0 N n) F :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ cuspFormsNew N k := by
  refine HeckeRing.GL2.heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_of_forall_prime_dvd
    (V := (cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype) (fun p hp _ G hG ↦ ?_) hF
  -- at a prime the generator acts as `T_p`
  rw [Submodule.mem_comap, Submodule.subtype_apply,
    HeckeRing.GL2.coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hp]
  exact heckeTCuspNat_mem_cuspFormsNew hp hG

/-- *The new part of $`S_k(N, \chi)` is stable under every $`T_n`*, in {name}`Submodule.map` form.
-/
theorem cuspFormsNew_comap_map_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_le
    (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) (k : ℤ) :
    ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype).map
        (HeckeRing.GL2.heckeRingHomCuspCharSpace k χ (HeckeRing.GL2.heckeTCompositeGamma0 N n)) ≤
      (cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype := by
  rw [Submodule.map_le_iff_le_comap]
  exact fun _ hF ↦ coe_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspFormsNew n hF

end TauCeti
