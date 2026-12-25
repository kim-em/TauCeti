/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.LevelRaise
public import TauCeti.NumberTheory.ModularForms.Newforms.Descent.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The descent of a level-raise

For a prime $`p \mid N` and $`g` slash-invariant of level $`\Gamma_1(N / p)`, every member of the
descent family $`\operatorname{descendMatrix}(p, N)` slashes the level-raise
$`V_p g = p^{1-k} \cdot (g \mid_k \operatorname{scaleGL}(p))` (a form of level $`\Gamma_1(N)`) back
to $`p^{-1} \cdot g`: the upper-triangular members {forward_lean}`!![1, b; 0, p]` because
$`(V_p g) ((\tau + b) / p) = g (\tau + b) = g \tau`
({name (full := TauCeti.smul_slash_scaleGL_slash_upperTriRep)}`smul_slash_scaleGL_slash_upperTriRep`),
and the extra member because its $`\Gamma_0(N / p)` factor lies in $`\Gamma(N / p)`. So the descent
slash sum of $`V_p g` is the scalar multiple $`(|\mathrm{family}| / p) \cdot g`, with
$`|\mathrm{family}| = p` when $`p^2 \mid N` and $`p + 1` otherwise. This is the computation behind
the coefficient formula of the descent in Miyake's proof of Lemma 4.6.14.

## Main results

* {forward}`TauCeti.smul_slash_scaleGL_slash_descendMatrix`: every member of the family slashes
  $`V_p g = p^{1-k} \cdot (g \mid_k \operatorname{scaleGL}(p))` to $`p^{-1} \cdot g`, for $`g`
  slash-invariant of level $`\Gamma_1(N / p)`.
* {forward}`TauCeti.descendSlash_smul_slash_scaleGL`: hence
  $`\operatorname{descendSlash}(k, p, N, p^{1-k} \cdot (g \mid_k \operatorname{scaleGL}(p))) = (|\mathrm{family}| / p) \cdot g`.

## Provenance

Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB` @
[eb9621e7bcb0ce220ad53983ec45d987cb5b9002][AINTLIB-eb9621e]),
[projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/HeckeDescent.lean][HeckeDescent]
(the source's lemma slashing a level-raise by a descent coset) and
[StrongMultiplicityOne/DescentCharSpace.lean][DescentCharSpace]
([slash_sum_V_p_pointwise_eq_smul_g_low][DescentCharSpace-543]).
The source's level-raise operator is this repository's
{name (full := TauCeti.ModularForm.levelRaise)}`ModularForm.levelRaise`, and its list of descent
cosets the family {forward_lean (ns := TauCeti)}`descendMatrix`; the statements are re-proved on
those.

## References

* {cite "miyake1989"}[T. Miyake, _Modular forms_], Lemma 4.6.14.

[AINTLIB-eb9621e]: https://github.com/CBirkbeck/AINTLIB/tree/eb9621e7bcb0ce220ad53983ec45d987cb5b9002
[HeckeDescent]: https://github.com/CBirkbeck/AINTLIB/blob/eb9621e7bcb0ce220ad53983ec45d987cb5b9002/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/HeckeDescent.lean
[DescentCharSpace]: https://github.com/CBirkbeck/AINTLIB/blob/eb9621e7bcb0ce220ad53983ec45d987cb5b9002/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/DescentCharSpace.lean
[DescentCharSpace-543]: https://github.com/CBirkbeck/AINTLIB/blob/eb9621e7bcb0ce220ad53983ec45d987cb5b9002/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/DescentCharSpace.lean#L543
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {p N : ℕ} (k : ℤ)

/-- *Every member of the descent family slashes a level-raise back to the form.* For $`p \mid N`
prime and {lean}`g` slash-invariant of level $`\Gamma_1(N / p)`, with
$`V_p g = p^{1-k} \cdot (g \mid_k \operatorname{scaleGL}(p))`,
$`(V_p g) \mid_k \operatorname{descendMatrix}(p, N, v) = p^{-1} \cdot g` for every {lean}`v`. -/
theorem smul_slash_scaleGL_slash_descendMatrix (hp : p.Prime) (hpN : p ∣ N) {F : Type*}
    [FunLike F ℍ ℂ] [SlashInvariantFormClass F ((Gamma1 (N / p)).map (mapGL ℝ)) k] (g : F)
    (v : Fin (descendMatrixCount p N)) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ((p : ℂ) ^ (1 - k) • (⇑g ∣[k] scaleGL p)) ∣[k] descendMatrix p N v = (p : ℂ)⁻¹ • ⇑g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases lt_or_ge v.val p with hv | hv
  · rw [descendMatrix_of_lt hv, ← ModularForm.rat_slash,
      smul_slash_scaleGL_slash_upperTriRep k (one_mem_strictPeriods_Gamma1_map _)]
  · have hpsq : ¬ p ^ 2 ∣ N := fun h ↦ by
      have h1 := descendMatrixCount_of_sq_dvd h
      omega
    have hmem : descendExtraGamma p N ∈ Gamma1 (N / p) :=
      Gamma_le_Gamma1 (N / p)
        (Gamma_mem'.mpr (descendExtraGamma_map_intCast_zmod_div_eq_one hp hpN hpsq))
    rw [descendMatrix_of_le hv, SlashAction.slash_mul, ← ModularForm.rat_slash,
      smul_slash_scaleGL_slash_upperTriRep k (one_mem_strictPeriods_Gamma1_map _),
      _root_.ModularForm.smul_slash, σ_mapGL_real_eq_refl, ContinuousAlgEquiv.refl_apply,
      SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hmem)]

/-- *The descent of a level-raise is a multiple of the form.* For $`p \mid N` prime and {lean}`g`
slash-invariant of level $`\Gamma_1(N / p)`, with
$`V_p g = p^{1-k} \cdot (g \mid_k \operatorname{scaleGL}(p))`,
$`\operatorname{descendSlash}(k, p, N, V_p g) = (|\mathrm{family}| / p) \cdot g`. This is the
coefficient formula of the descent on a level-raise, the input to Miyake's Lemma 4.6.14. -/
theorem descendSlash_smul_slash_scaleGL (hp : p.Prime) (hpN : p ∣ N) {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F ((Gamma1 (N / p)).map (mapGL ℝ)) k] (g : F) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p N ((p : ℂ) ^ (1 - k) • (⇑g ∣[k] scaleGL p)) =
      ((descendMatrixCount p N : ℂ) / p) • ⇑g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [descendSlash_def, Finset.sum_congr rfl fun v _ ↦ smul_slash_scaleGL_slash_descendMatrix k hp
    hpN g v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, div_eq_mul_inv]

end TauCeti
