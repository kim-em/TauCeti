/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted slash sum depends only on the double coset

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence` proves that
$`\operatorname{heckeSlashSum}(k, D, f)` is $`\sum_i f \mid_k a_i` for _any_ family $`(a_i)` of
representatives of the right cosets of $`\Gamma_1 \delta \Gamma_2`, provided $`f` is
$`\Gamma_1`-invariant. This file is the nebentypus-twisted counterpart.

## Why this is a theorem and not bookkeeping

In the untwisted setting a change of representatives moves each summand $`f \mid[k] a_i` by an
element of $`\Gamma_1`, and invariance absorbs it. Here $`f` is only a $`\chi`-eigenfunction, so the
slash genuinely changes — and what repairs it is the _weight_: the summand carries
{forward_lean (ns := HeckeRing.GL2)}`delta0NebentypusChar χ` of its own representative, and that
character factor is exactly the inverse of the eigenvalue the slash picks up. So the weighted
summand, unlike the bare slash, is a function of the right coset alone.

That cancellation is
{name (full := HeckeRing.GL2.delta0NebentypusChar_smul_slash_mapGL_mul)}`delta0NebentypusChar_smul_slash_mapGL_mul`
of {module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance`, which states it for
a representative presented as $`\gamma \cdot x`. The only work here is to feed it a right-coset
equality instead, and then to run the untwisted file's comparison of two enumerations unchanged.

## Main results

* {forward}`HeckeRing.GL2.smul_slash_eq_of_rightCoset_eq`: the weighted slash of a
  $`\chi`-eigenfunction depends only on the right coset $`\Gamma_0(N) x`.
* {forward}`HeckeRing.GL2.twistedHeckeSlashSum_eq_sum_of_rightCosets`:
  $`\operatorname{twistedHeckeSlashSum}(k, \chi, D, f)` is the weighted sum over any family of
  representatives of the right cosets.
* {forward}`HeckeRing.GL2.sum_nebentypus_smul_slash_eq_nsmul_twistedHeckeSlashSum`: if a family
  names every right coset exactly $`m` times, its weighted sum is $`m` times the twisted slash sum.

## Provenance

The uniformly repeating-family theorem corresponds to the role of
the twisted filtered-sum collapse lemma in AINTLIB's
[LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean][TwistedHeckeRing] (Chris Birkbeck,
Apache-2.0, {url}`https://github.com/CBirkbeck/AINTLIB` at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]).

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.

[TwistedHeckeRing]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable {N : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) [NeZero N]

omit [NeZero N] in
/-- *The weighted slash depends only on the right coset.* For a {lean}`χ`-eigenfunction {lean}`f`
and representatives {lean}`x`, {lean}`y` of $`\Delta_0(N)` lying in the same right coset of
$`\Gamma_0(N)`, the weighted slashes agree.

This is the twisted counterpart of {name}`SlashAction.slash_eq_of_rightCoset_eq`, and it is where
the whole content of the independence below sits: there invariance makes the bare slash
coset-dependent, here it is the character weight that does it. The cancellation itself is
{name}`delta0NebentypusChar_smul_slash_mapGL_mul`; all this adds is the passage from a right-coset
equality to the factorisation $`y = \gamma \cdot x` that lemma consumes. -/
theorem smul_slash_eq_of_rightCoset_eq (f : ℍ → ℂ) (hf : f ∈ functionCharSpace k χ)
    {x y : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) (hy : y ∈ Delta0 N)
    (h : MulOpposite.op x • (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) :
        Set (GL (Fin 2) ℚ)) =
      MulOpposite.op y • (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) :
        Set (GL (Fin 2) ℚ))) :
    (delta0NebentypusChar N χ ⟨y, hy⟩ : ℂ) • (f ∣[k] y) =
      (delta0NebentypusChar N χ ⟨x, hx⟩ : ℂ) • (f ∣[k] x) := by
  obtain ⟨γ, hγ, hmap⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  exact delta0NebentypusChar_smul_slash_mapGL_mul k χ f hf ⟨γ, hγ⟩ hx hy
    (by rw [hmap, inv_mul_cancel_right])

variable (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))

-- The enumeration `∑` needs, as in `Nebentypus/Basic.lean` and `Nebentypus/Composition.lean`.
attribute [local instance] Fintype.ofFinite

/-- *A covering family already lies in $`\Delta_0(N)`.* Each $`a_i` lies in its own right coset,
hence in the double coset of {lean}`D.out`, which the Hecke triple places back inside
$`\Delta_0(N)`.

So membership is not an extra hypothesis on the statements below: it is implied by the covering, and
is stated through this lemma only so that the twisting character can be applied to $`a_i` without
rebuilding the proof term inside every statement. -/
theorem mem_Delta0_of_cover {ι : Type*} {a : ι → GL (Fin 2) ℚ}
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ i, MulOpposite.op (a i) • (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) :
        Set (GL (Fin 2) ℚ))) (i : ι) : a i ∈ Delta0 N :=
  IsHeckeTriple.mem_of_mem_doubleCoset D.out.property
    (hcover ▸ Set.mem_iUnion_of_mem i (mem_own_rightCoset _ _))

/-- *The twisted slash sum of a {lean}`χ`-eigenfunction is the weighted sum over any decomposition
of the double coset into right cosets.* If the right cosets $`\Gamma_0(N) a_i` are pairwise distinct
and cover $`\Gamma_0(N)` {lean}`D.out` $`\Gamma_0(N)`, and every $`a_i` lies in $`\Delta_0(N)`, then
{lean}`twistedHeckeSlashSum k χ D f` is $`\sum_i \chi'(a_i) \cdot (f \mid_k a_i)`.

So the twisted operator, like the untwisted one, is attached to the double coset rather than to
the representatives {name}`twistedHeckeSlashSum` happens to choose.

Unlike an earlier form of this statement, membership of the $`a_i` in $`\Delta_0(N)` is *not* a
hypothesis: {lean}`hcover` already forces it, by {name}`mem_Delta0_of_cover` above. The character is
applied to $`a_i` through that derived term, so a caller supplies only the cover and the
injectivity, exactly as in the untwisted {name}`heckeSlashSum_eq_sum_of_rightCosets`. -/
theorem twistedHeckeSlashSum_eq_sum_of_rightCosets {ι : Type*} [Fintype ι]
    (a : ι → GL (Fin 2) ℚ)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ i, MulOpposite.op (a i) • (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) :
        Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) •
      (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ)))
    (f : ℍ → ℂ) (hf : f ∈ functionCharSpace k χ) :
    twistedHeckeSlashSum k χ D f =
      ∑ i, (delta0NebentypusChar N χ ⟨a i, mem_Delta0_of_cover D hcover i⟩ : ℂ) •
        (f ∣[k] a i) := by
  classical
  -- The coset bookkeeping is not twisted: matching this family against the one
  -- `twistedHeckeSlashSum` sums over involves no weight and no character, so it is
  -- `DoubleCoset.exists_bijective_rightCosetRep_smul_eq` of `HeckeRing/Basic.lean`, shared with
  -- the unweighted `heckeSlashSum_eq_sum_of_rightCosets`. Only the per-summand step below is
  -- twisted.
  obtain ⟨φ, hbij, hφ⟩ := exists_bijective_rightCosetRep_smul_eq D a hcover hinj
  rw [twistedHeckeSlashSum_def]
  refine (Fintype.sum_bijective φ hbij _ _ fun i ↦ ?_).symm
  rw [nebentypusWeight_def]
  exact (smul_slash_eq_of_rightCoset_eq k χ f hf (mem_Delta0_of_cover D hcover i)
    (rightCosetRep_mem_Delta0 D (φ i)) (hφ i)).symm

/-- *A uniformly repeating family gives a multiple of the twisted slash sum.* Let $`(a_i)` be a
family of elements in the double coset of {lean}`D`. If every right coset $`\Gamma_0(N) x` inside
{lean}`D` is named by exactly {lean}`m` members of the family, then

$`\sum_i \chi'(a_i) \cdot (f \mid_k a_i)` equals {lean}`m • twistedHeckeSlashSum k χ D f`

for every {lean}`χ`-eigenfunction {lean}`f`, where $`\chi'` is {lean}`delta0NebentypusChar N χ`.

This is the twisted counterpart of {name}`sum_slash_eq_nsmul_heckeSlashSum`. Covering is not a
hypothesis: if some right coset is missed, the common multiplicity is zero, and the conclusion still
holds. The membership hypothesis puts each $`a_i` in $`\Delta_0(N)` automatically, since the whole
double coset lies there. -/
theorem sum_nebentypus_smul_slash_eq_nsmul_twistedHeckeSlashSum
    {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ) (m : ℕ)
    (hmem : ∀ i, a i ∈ doubleCoset (D.out : GL (Fin 2) ℚ)
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
    (hcard : ∀ x ∈ doubleCoset (D.out : GL (Fin 2) ℚ)
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)),
      Nat.card {i // MulOpposite.op (a i) •
          (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ)) =
        MulOpposite.op x •
          (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ))} = m)
    (f : ℍ → ℂ) (hf : f ∈ functionCharSpace k χ) :
    ∑ i, (delta0NebentypusChar N χ
        ⟨a i, IsHeckeTriple.mem_of_mem_doubleCoset D.out.property (hmem i)⟩ : ℂ) • (f ∣[k] a i) =
      m • twistedHeckeSlashSum k χ D f := by
  classical
  let _ := fintypeDecompQuotientGamma0 D
  choose g hg using fun i ↦ exists_rightCosetRep_smul_eq D (hmem i)
  rw [twistedHeckeSlashSum_def, Finset.smul_sum,
    ← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (g i))
      fun i ↦ (delta0NebentypusChar N χ
        ⟨a i, IsHeckeTriple.mem_of_mem_doubleCoset D.out.property (hmem i)⟩ : ℂ) • (f ∣[k] a i)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const]
  · rw [card_filter_eq_of_rightCosetRep_smul_eq D hcard hg v]
  · rw [nebentypusWeight_def]
    exact (smul_slash_eq_of_rightCoset_eq k χ f hf
      (IsHeckeTriple.mem_of_mem_doubleCoset D.out.property (hmem i))
      (rightCosetRep_mem_Delta0 D v) ((Finset.mem_filter.mp hi).2 ▸ hg i)).symm

end HeckeRing.GL2

end
