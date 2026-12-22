/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Multiplicity
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded multiplicities of a module restricted along a triple

Let $`(h, e, f)` be a zero-inclusive $`sl_2` triple in a Lie algebra $`L`
({name}`TauCeti.IsSl2TripleOrZero`) and $`M` a finite-dimensional $`L`-module over an algebraically
closed field of characteristic zero. Pulling $`M` back along the homomorphism
{name}`TauCeti.IsSl2TripleOrZero.toLieHom` of the triple makes it an $`sl_2`-module $`M|_t`. Write
$`d_j` for the dimension of the eigenspace of $`h` on $`M` at $`j`, the jump of the weight
filtration
{name (scope := "TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration")}`TauCeti.weightFiltration`
of $`h` on $`M` at $`j`, and $`m_n` for the multiplicity of the standard module $`V(n)` $`=`
{name}`TauCeti.Sl2Std` over $`K` with highest weight $`n` in $`M|_t`. This file proves

* $`m_n + d_{n+2} = d_n`, so that $`m_n = d_n - d_{n+2} \ge 0`, and conversely
  $`d_i = \sum_k m_{|i| + 2k}`;
* $`m_n` is the dimension of the space of primitive vectors of weight $`n`, the vectors of $`M_n`
  killed by $`e`;
* for the zero triple, $`M|_t` is $`\dim M` copies of the trivial module $`V(0)`: $`m_0 = \dim M`
  and $`m_n = 0` for $`n \ne 0`.

The two formulas of the first item are the $`sl_2` formulas of
{module}`TauCeti.Algebra.Lie.Sl2.Multiplicity`, read through the action of the Cartan element
$`E_{00} - E_{11}` on $`M|_t` by $`h`
({name}`TauCeti.IsSl2TripleOrZero.toEnd_compLieHom_singleSubSingle`). They make explicit which
$`sl_2`-module the dimensions of the weight filtration determine
({name (scope := "TauCeti.Algebra.Lie.Sl2.TripleOrZero.Intertwiner")}`TauCeti.IsSl2TripleOrZero.finrank_weightFiltration_eq_iff_exists_intertwiner`).
The second item compares $`m_n + d_{n+2} = d_n` with $`\dim(\ker e \cap M_n) + d_{n+2} = d_n`, which
holds because $`e` maps $`M_n` onto $`M_{n+2}`.

## Main results

* {forward}`TauCeti.IsSl2TripleOrZero.isotypicMultiplicity_add_finrank_eigenspace`:
  $`m_n + d_{n+2} = d_n`.
* {forward}`TauCeti.IsSl2TripleOrZero.finrank_eigenspace_eq_finsum_isotypicMultiplicity`:
  $`d_i = \sum_k m_{|i| + 2k}`.
* {forward}`TauCeti.IsSl2TripleOrZero.isotypicMultiplicity_eq_finrank_ker_toEnd_e_inf_eigenspace`:
  $`m_n = \dim(\ker e \cap M_n)`.
* {forward}`TauCeti.IsSl2TripleOrZero.isotypicMultiplicity_of_h_eq_zero`: the restriction along the
  zero triple is $`\dim M` copies of $`V(0)`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2 and the proof of Lemma 10.9.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

namespace IsSl2TripleOrZero

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {L M : Type*} [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-- *The multiplicity of $`V(n)` in the restriction along a triple is $`d_n - d_{n+2}`.* For a
zero-inclusive triple $`(h, e, f)` and a finite-dimensional {lean}`L`-module {lean}`M`, the
multiplicity of $`V(n)` in {lean}`M` restricted to $`sl_2` along the triple, plus the dimension of
the eigenspace of {lean}`h` at $`n + 2`, is the dimension of the eigenspace of {lean}`h` at
{lean}`n`. -/
theorem isotypicMultiplicity_add_finrank_eigenspace (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    letI := LieRingModule.compLieHom M (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) M (t.toLieHom K)
    isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K n) +
        finrank K ((toEnd K L M h).eigenspace ((n : K) + 2)) =
      finrank K ((toEnd K L M h).eigenspace (n : K)) := by
  let := LieRingModule.compLieHom M (t.toLieHom K)
  have := LieModule.compLieHom (R := K) M (t.toLieHom K)
  rw [← t.toEnd_compLieHom_singleSubSingle K M]
  exact Sl2Std.isotypicMultiplicity_add_finrank_eigenspace n

/-- *The eigenspace dimensions from the multiplicities in the restriction along a triple.* For a
zero-inclusive triple $`(h, e, f)` and a finite-dimensional {lean}`L`-module {lean}`M`, the
dimension of the eigenspace of {lean}`h` at an integer {lean}`i` is the sum of the multiplicities of
the standard modules $`V(|i| + 2k)`, $`k : \mathbb{N}`, in {lean}`M` restricted to $`sl_2` along the
triple. -/
theorem finrank_eigenspace_eq_finsum_isotypicMultiplicity (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    letI := LieRingModule.compLieHom M (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) M (t.toLieHom K)
    finrank K ((toEnd K L M h).eigenspace (i : K)) =
      ∑ᶠ k : ℕ, isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M
        (Sl2Std K (i.natAbs + 2 * k)) := by
  let := LieRingModule.compLieHom M (t.toLieHom K)
  have := LieModule.compLieHom (R := K) M (t.toLieHom K)
  rw [← t.toEnd_compLieHom_singleSubSingle K M]
  exact Sl2Std.finrank_eigenspace_eq_finsum_isotypicMultiplicity i

/-- *The multiplicity of $`V(n)` counts the primitive vectors of weight {lean}`n`.* For a
zero-inclusive triple $`(h, e, f)` and a finite-dimensional {lean}`L`-module {lean}`M`, the
multiplicity of $`V(n)` in {lean}`M` restricted to $`sl_2` along the triple is the dimension of the
space of vectors of weight {lean}`n` killed by {lean}`e`. -/
theorem isotypicMultiplicity_eq_finrank_ker_toEnd_e_inf_eigenspace (t : IsSl2TripleOrZero h e f)
    (n : ℕ) :
    letI := LieRingModule.compLieHom M (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) M (t.toLieHom K)
    isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K n) =
      finrank K
        (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) := by
  have h₁ := t.isotypicMultiplicity_add_finrank_eigenspace (K := K) (M := M) n
  have h₂ := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast
    (K := K) (M := M) n
  omega

/-- *The restriction along the zero triple is $`\dim M` copies of $`V(0)`.* For a zero-inclusive
triple with $`h = 0` (so that $`e = f = 0` as well) and a finite-dimensional {lean}`L`-module
{lean}`M`, the trivial module $`V(0)` occurs in the restriction of {lean}`M` to $`sl_2` with
multiplicity $`\dim M`, and no other $`V(n)` occurs. -/
theorem isotypicMultiplicity_of_h_eq_zero (t : IsSl2TripleOrZero h e f) (hh : h = 0) (n : ℕ) :
    letI := LieRingModule.compLieHom M (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) M (t.toLieHom K)
    isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K n) =
      if n = 0 then finrank K M else 0 := by
  let := LieRingModule.compLieHom M (t.toLieHom K)
  have := LieModule.compLieHom (R := K) M (t.toLieHom K)
  -- With `h = 0`, the eigenspace of `h` at `0` is `M` and every other eigenspace is `0`.
  have hbot (μ : K) (hμ : μ ≠ 0) : (toEnd K L M h).eigenspace μ = ⊥ := by
    rw [hh, map_zero, Module.End.zero_eigenspace_eq_bot hμ]
  have key := t.isotypicMultiplicity_add_finrank_eigenspace (K := K) (M := M) n
  rw [hbot _ (by norm_cast), finrank_bot, add_zero] at key
  rw [key]
  split_ifs with hn
  · subst hn
    rw [Nat.cast_zero, Module.End.eigenspace_zero, hh, map_zero, LinearMap.ker_zero, finrank_top]
  · rw [hbot _ (Nat.cast_ne_zero.mpr hn), finrank_bot]

end IsSl2TripleOrZero

end TauCeti
