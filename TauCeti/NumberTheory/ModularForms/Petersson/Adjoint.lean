/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
public import TauCeti.NumberTheory.ModularForms.SlashAdjugate
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson product under a slash and as an integral over translated domains

Slashing by $`\alpha \in \operatorname{GL}(2, \mathbb{R})` of positive determinant moves the
Petersson integrand along the Möbius action, and the invariant measure of $`\mathbb{H}` does not see
that motion. Writing $`D = \det \alpha > 0`, Mathlib's {name}`UpperHalfPlane.petersson_slash` reads

```
petersson k (f ∣[k] α) (h ∣[k] α) τ = D ^ (k - 2) * petersson k f h (α • τ),
```

so integrating over a domain $`S` and changing variables gives

```
⟪f ∣[k] α, h ∣[k] α⟫_S = D ^ (k - 2) * ⟪f, h⟫_{α • S}.
```

Feeding $`h \mid[k] \alpha^{-1}` into that identity moves a slash across the pairing, one argument
at a time — the *adjoint formula for a single slash*:

```
⟪f ∣[k] α, h⟫_S = D ^ (k - 2) * ⟪f, h ∣[k] α⁻¹⟫_{α • S}.
```

This is the change-of-variables step behind the adjoint theory of the Hecke operators
(Diamond–Shurman §5.5, Miyake §4.5), in the shape the change of variables produces. The classical
form uses the main involution $`\alpha^{\iota} = (\det \alpha) \cdot \alpha^{-1}` in place of
$`\alpha^{-1}`; the two differ by the scalar matrix $`D \cdot I`, which slashes as multiplication by
$`D^{k - 2}`, so the two statements carry the same content and the determinant factor above is
exactly the scalar the involution absorbs. Either way it is the analytic input to the Petersson
adjoint $`T_n^* = \langle n\rangle^{-1}T_n` of the Hecke operators at indices prime to the level.

When the slashed right arguments all coincide — $`h \mid[k] \alpha_i^{\iota} = h'` for every $`i` —
those translated pairings reassemble into _one_ pairing over the union
$`\bigcup_i \alpha_i \cdot S`. The translates are only almost-everywhere disjoint, which is why the
reassembly runs through {name}`TauCeti.MeasureTheory.integral_biUnion_finset₀` rather than Mathlib's
{name}`MeasureTheory.integral_biUnion_finset`. Whether that union is itself a fundamental domain is
a separate question about the family, not settled here; once it is,
{forward_lean (ns := UpperHalfPlane)}`peterssonInner` moves to any other fundamental domain by
{name}`UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain`.

The same change of variables identifies the coset sum defining the Petersson product on
$`S_k(\Gamma)` with a _single_ integral. Each summand
$`\langle f \mid[k] q^{-1}, g \mid[k] q^{-1} \rangle_{\mathcal{D}}` is the integral of the unslashed
Petersson integrand over the translate $`q^{-1} \cdot \mathcal{D}`; passing to the open domain
$`\mathcal{D}^o`, which differs from $`\mathcal{D}` by a null set, those translates — one for each
coset of $`\Gamma \cdot \{\pm I\}` — become pairwise _disjoint_. So $`\langle f, g \rangle` is the
integral of {forward_lean (ns := UpperHalfPlane)}`petersson k f g` over
$`\bigcup_q q^{-1} \cdot \mathcal{D}^o`. This file does not formalize that this union is itself a
fundamental domain for $`\Gamma`.

## Main results

* {forward}`UpperHalfPlane.peterssonInner_slash_slash_of_det_pos`: a simultaneous slash by a
  positive-determinant $`\alpha` rescales the pairing by $`(\det \alpha)^{k - 2}` and translates the
  domain.
* {forward}`UpperHalfPlane.peterssonInner_slash_left_of_det_pos` and
  {forward}`UpperHalfPlane.peterssonInner_slash_right_of_det_pos`: the adjoint formula, moving a
  slash from one argument of the pairing to the other.
* {forward}`UpperHalfPlane.peterssonInner_slash_left_adjugate` and
  {forward}`UpperHalfPlane.peterssonInner_slash_right_adjugate`: the same adjoint formulas written
  with the main involution $`\alpha^{\iota}` in place of $`\alpha^{-1}`, where no determinant factor
  remains.
* {forward}`UpperHalfPlane.peterssonInner_sum_slash_left_adjugate` and
  {forward}`UpperHalfPlane.peterssonInner_sum_slash_right_adjugate`: the same, for a _finite family_
  of slashes at once — the shape a Hecke operator presents, being a slash sum over coset
  representatives.
* {forward}`UpperHalfPlane.peterssonInner_sum_slash_left_adjugate_biUnion` and
  {forward}`UpperHalfPlane.peterssonInner_sum_slash_right_adjugate_biUnion`: when the slashed
  arguments all coincide, that finite sum is a _single_ pairing over the union of the translated
  domains.
* {forward}`UpperHalfPlane.peterssonInner_slash_slash_SL`: the determinant-one case, where the
  scalar disappears and only the domain moves.
* {forward}`CuspForm.peterssonInnerCosets_eq_sum_smul_fd`: the coset pairing is a sum of integrals
  over translates of $`\mathcal{D}`.
* {forward}`CuspForm.peterssonInnerCosets_eq_peterssonInner`: that sum is the single integral of
  {forward_lean (ns := UpperHalfPlane)}`petersson k f g` over the union of the corresponding
  translates of $`\mathcal{D}^o` — a union which
  {name}`ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter` shows is a fundamental
  domain for the image of $`\Gamma` in $`\operatorname{PSL}(2, \mathbb{Z})`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Sections 5.4 and 5.5.
* Miyake, _Modular forms_, Section 4.5.
* The AINTLIB LeanModularForms project,
  {url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`, commit
  [6d87d596a5372d5b122c47b7082d4c3afa9b7c3b][AINTLIB-6d87d59], Apache-2.0 —
  [AdjointTheory.lean][AdjointTheory] for the single-slash involution form,
  [AdjointTheory/SummandAdjoint.lean][SummandAdjoint] for the finite-family form
  (the source's finite-family adjoint lemma) and for the reassembly over the union
  (the source's constant-right-hand-side variant of that lemma).

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[AdjointTheory]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean
[SummandAdjoint]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean
-/

public section

noncomputable section

open MeasureTheory UpperHalfPlane ModularGroup

open scoped Function MatrixGroups ModularForm Pointwise

namespace UpperHalfPlane

variable {k : ℤ} {g : GL (Fin 2) ℝ}

/-! ### Slashing by an element of positive determinant -/

/-- *A simultaneous slash rescales the Petersson pairing and translates its domain*:
$`\langle f \mid[k] \alpha, h \mid[k] \alpha \rangle_S = (\det \alpha)^{k - 2} \cdot \langle f, h \rangle_{\alpha \cdot S}`.

No integrability hypothesis is needed: both sides are the same set integral after the change of
variables, and {name}`MeasureTheory.integral` is defined (as $`0`) even where it fails to converge.
-/
theorem peterssonInner_slash_slash_of_det_pos (k : ℤ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] g) (h ∣[k] g) =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) * peterssonInner k (g • S) f h := by
  rw [peterssonInner_def, peterssonInner_def, ← Set.image_smul,
    (measurePreserving_smul g volume).setIntegral_image_emb
      (measurableEmbedding_const_smul g)]
  simp_rw [petersson_slash]
  simp only [σ_eq_refl_of_det_pos hg, ContinuousAlgEquiv.refl_apply,
    Matrix.GeneralLinearGroup.val_det_apply, abs_of_pos hg]
  exact MeasureTheory.integral_const_mul _ _

/-- *The adjoint of a slash, on the left argument*:
$`\langle f \mid[k] \alpha, h \rangle_S = (\det \alpha)^{k - 2} \cdot \langle f, h \mid[k] \alpha^{-1} \rangle_{\alpha \cdot S}`
for $`\alpha` of positive determinant.

The classical statement uses the main involution $`\alpha^{\iota} = (\det \alpha) \cdot \alpha^{-1}`
in place of $`\alpha^{-1}`; slashing by the scalar matrix $`(\det \alpha) \cdot I` is multiplication
by $`(\det \alpha)^{k - 2}`, which is precisely the factor carried here. -/
theorem peterssonInner_slash_left_of_det_pos (k : ℤ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] g) h =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) *
        peterssonInner k (g • S) f (h ∣[k] g⁻¹) := by
  have hslash := peterssonInner_slash_slash_of_det_pos k hg S f (h ∣[k] g⁻¹)
  rwa [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one] at hslash

/-- *The adjoint of a slash, in involution form*:
$`\langle f \mid[k] \alpha, h \rangle_S = \langle f, h \mid[k] \alpha^{\iota} \rangle_{\alpha \cdot S}`,
with no determinant factor.

This is the shape the classical adjoint theory uses (Diamond–Shurman §5.5, Miyake §4.5), and the
shape the Hecke adjoint $`T_n^* = \langle n\rangle^{-1}T_n` is assembled in: the main involution
$`\alpha^{\iota}` preserves the integral matrices, so it acts on the Hecke cosets, where
$`\alpha^{-1}` does not. The determinant factor of {name}`peterssonInner_slash_left_of_det_pos` has
not gone away — {name}`ModularForm.slash_adjugate` says it is exactly what the involution
contributes over the inverse.

Ported from AINTLIB (github.com/CBirkbeck/AINTLIB @ [6d87d596a537][AINTLIB-6d87d59], Apache-2.0),
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean][AdjointTheory]:
the source's slash-adjoint theorem (:412), stated over its own involution map (:322) — which is
{name}`Matrix.GeneralLinearGroup.adjugate` specialised to {lean}`GL (Fin 2) ℝ`.

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[AdjointTheory]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean
-/
theorem peterssonInner_slash_left_adjugate (k : ℤ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] g) h = peterssonInner k (g • S) f (h ∣[k] g.adjugate) := by
  rw [ModularForm.slash_adjugate, peterssonInner_smul_right,
    peterssonInner_slash_left_of_det_pos k hg]

/-- *The adjoint of a slash, on the right argument*:
$`\langle f, h \mid[k] \alpha \rangle_S = (\det \alpha)^{k - 2} \cdot \langle f \mid[k] \alpha^{-1}, h \rangle_{\alpha \cdot S}`.
The mirror of {name}`peterssonInner_slash_left_of_det_pos`, with the same proof. -/
theorem peterssonInner_slash_right_of_det_pos (k : ℤ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S f (h ∣[k] g) =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) *
        peterssonInner k (g • S) (f ∣[k] g⁻¹) h := by
  have hslash := peterssonInner_slash_slash_of_det_pos k hg S (f ∣[k] g⁻¹) h
  rwa [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one] at hslash

/-- *The adjoint of a slash on the right, in involution form*:
$`\langle f, h \mid[k] \alpha \rangle_S = \langle f \mid[k] \alpha^{\iota}, h \rangle_{\alpha \cdot S}`.
The mirror of {name}`peterssonInner_slash_left_adjugate`, and like it free of the determinant
factor. -/
theorem peterssonInner_slash_right_adjugate (k : ℤ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S f (h ∣[k] g) =
      peterssonInner k (g • S) (f ∣[k] g.adjugate) h := by
  rw [ModularForm.slash_adjugate, peterssonInner_smul_left, map_zpow₀, Complex.conj_ofReal,
    peterssonInner_slash_right_of_det_pos k hg]

/-! ### A finite family of slashes -/

/-- *The summand-level adjoint, on the left argument*: for a finite family $`\alpha_i` of
positive-determinant matrices,

```
⟪∑ᵢ f ∣[k] αᵢ, h⟫_S = ∑ᵢ ⟪f, h ∣[k] αᵢ^ι⟫_{αᵢ • S}.
```

This is the shape in which the adjoint meets a Hecke operator, which is not a single slash but a
_sum_ of them:
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic")}`HeckeRing.GL2.heckeSlashSum`,
which underlies the Hecke operator
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators")}`HeckeRing.GL2.heckeTCuspNat`,
is $`\sum_v f \mid[k] a_v` over representatives of the right cosets in a double coset. The domains
$`\alpha_i \cdot S` are left where the change of variables puts them — reassembling them into one
domain is a separate step, and the reason the integrability hypothesis is stated per summand rather
than for the sum.

{lean}`hint` has to be supplied where the family is fixed. The integrability lemmas already here —
{name}`UpperHalfPlane.integrableOn_petersson_slash_left` and its relatives — do *not* cover it: they
are stated over $`\mathcal{D}`, for a slash by $`\operatorname{SL}(2, \mathbb{Z})`, and with _both_
arguments slashed, where {lean}`hint` allows an arbitrary {name}`S`, a positive-determinant
$`\operatorname{GL}(2, \mathbb{R})` matrix, and only the left argument slashed.

Adapted from AINTLIB (github.com/CBirkbeck/AINTLIB @
[6d87d596a5372d5b122c47b7082d4c3afa9b7c3b][AINTLIB-6d87d59], Apache-2.0),
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean](https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean):
[peterssonInner\_T\_p\_family\_sum\_slashes\_eq\_aggregate\_of\_integrable][AINTLIB-620].
*The split is deliberate.* That statement bundles this identity with null-measurability of each
translate, pairwise a.e.-disjointness across the family, and integrability over the union — none of
which the identity needs. Here the domains are left where the change of variables puts them and
reassembling them is a separate step, so the only side condition is integrability of each summand.
The same citation covers {forward}`peterssonInner_sum_slash_right_adjugate` below.

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[AINTLIB-620]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean#L620
-/
theorem peterssonInner_sum_slash_left_adjugate (k : ℤ) {ι : Type*} (s : Finset ι)
    (α : ι → GL (Fin 2) ℝ)
    (hα : ∀ i ∈ s, 0 < ((α i : Matrix (Fin 2) (Fin 2) ℝ)).det) (S : Set ℍ) (f h : ℍ → ℂ)
    (hint : ∀ i ∈ s,
      IntegrableOn (fun τ ↦ petersson k (f ∣[k] α i) h τ) S (volume : Measure ℍ)) :
    peterssonInner k S (∑ i ∈ s, f ∣[k] α i) h =
      ∑ i ∈ s, peterssonInner k (α i • S) f (h ∣[k] (α i).adjugate) := by
  rw [peterssonInner_sum_left k S s (fun i ↦ f ∣[k] α i) h hint]
  exact Finset.sum_congr rfl fun i hi ↦
    peterssonInner_slash_left_adjugate k (hα i hi) S f h

/-- *The summand-level adjoint, on the right argument*: the mirror of
{name}`peterssonInner_sum_slash_left_adjugate`,

```
⟪f, ∑ᵢ h ∣[k] αᵢ⟫_S = ∑ᵢ ⟪f ∣[k] αᵢ^ι, h⟫_{αᵢ • S}.
```
-/
theorem peterssonInner_sum_slash_right_adjugate (k : ℤ) {ι : Type*} (s : Finset ι)
    (α : ι → GL (Fin 2) ℝ)
    (hα : ∀ i ∈ s, 0 < ((α i : Matrix (Fin 2) (Fin 2) ℝ)).det) (S : Set ℍ) (f h : ℍ → ℂ)
    (hint : ∀ i ∈ s,
      IntegrableOn (fun τ ↦ petersson k f (h ∣[k] α i) τ) S (volume : Measure ℍ)) :
    peterssonInner k S f (∑ i ∈ s, h ∣[k] α i) =
      ∑ i ∈ s, peterssonInner k (α i • S) (f ∣[k] (α i).adjugate) h := by
  rw [peterssonInner_sum_right k S s f (fun i ↦ h ∣[k] α i) hint]
  exact Finset.sum_congr rfl fun i hi ↦
    peterssonInner_slash_right_adjugate k (hα i hi) S f h

/-! ### Reassembling the translated domains -/

/-- *The aggregate adjoint identity, on the left argument.* When all the translated right
arguments coincide — $`h \mid[k] \alpha_i^{\iota} = h'` for every $`i` — the sum produced by
{name}`peterssonInner_sum_slash_left_adjugate` is a _single_ pairing, over the union of the
translated domains:

```
⟪∑ᵢ f ∣[k] αᵢ, h⟫_S = ⟪f, h'⟫_{⋃ᵢ αᵢ • S}.
```

The constancy hypothesis {lean}`hadj` is what makes the reassembly possible at all: with a different
integrand on each piece there is nothing to reassemble. It is not a restriction in the Hecke
setting. There the $`\alpha_i` are right-coset representatives of a double coset, and their
involutions $`\alpha_i^{\iota}` differ from one another by _left_ multiplication by elements of the
group {lean}`h` is modular for, which slashing kills. For $`T_p` on $`\Gamma_1(N)` the
representatives are {forward_lean}`![![1, b], ![0, p]]`, whose involution is
{forward_lean}`![![1, -b], ![0, 1]] * ![![p, 0], ![0, 1]]` with the first factor in $`\Gamma_1(N)`,
so every $`h \mid[k] \alpha_i^{\iota}` is $`h \mid[k] \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`.

The union is not asserted to be a fundamental domain — that is a separate statement about the
family, and once it is available {name}`peterssonInner_eq_of_isFundamentalDomain` moves the pairing
to any other fundamental domain. -/
theorem peterssonInner_sum_slash_left_adjugate_biUnion (k : ℤ) {ι : Type*} (s : Finset ι)
    (α : ι → GL (Fin 2) ℝ)
    (hα : ∀ i ∈ s, 0 < ((α i : Matrix (Fin 2) (Fin 2) ℝ)).det) (S : Set ℍ) (f h h' : ℍ → ℂ)
    (hadj : ∀ i ∈ s, h ∣[k] (α i).adjugate = h')
    (hint : ∀ i ∈ s,
      IntegrableOn (fun τ ↦ petersson k (f ∣[k] α i) h τ) S (volume : Measure ℍ))
    (hd : Set.Pairwise (↑s) (AEDisjoint (volume : Measure ℍ) on fun i ↦ α i • S))
    (hm : ∀ i ∈ s, NullMeasurableSet (α i • S) (volume : Measure ℍ)) :
    peterssonInner k S (∑ i ∈ s, f ∣[k] α i) h =
      peterssonInner k (⋃ i ∈ s, α i • S) f h' := by
  -- integrability on each translate `αᵢ • S` follows from `hint` by the change of variables
  have hfi : IntegrableOn (fun τ ↦ petersson k f h' τ) (⋃ i ∈ s, α i • S)
      (volume : Measure ℍ) := by
    refine integrableOn_finset_iUnion.mpr fun i hi ↦ ?_
    have hh : h = (h ∣[k] (α i)⁻¹) ∣[k] α i := by
      rw [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
    have hpt : ∀ τ, petersson k (f ∣[k] α i) h τ =
        (((α i : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 2) *
          petersson k f (h ∣[k] (α i)⁻¹) (α i • τ) := fun τ ↦ by
      conv_lhs => rw [hh]
      rw [petersson_slash, σ_eq_refl_of_det_pos (hα i hi)]
      simp [abs_of_pos (hα i hi)]
    have hd : (((α i : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 2) ≠ 0 :=
      zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hα i hi).ne')
    have hS : IntegrableOn (fun τ ↦ petersson k f (h ∣[k] (α i)⁻¹) τ) (α i • S)
        (volume : Measure ℍ) := by
      rw [← Set.image_smul, (measurePreserving_smul (α i) volume).integrableOn_image
        (measurableEmbedding_const_smul (α i))]
      have hfun : ((fun τ ↦ petersson k f (h ∣[k] (α i)⁻¹) τ) ∘ (α i • ·)) = fun τ ↦
          ((((α i : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 2))⁻¹ *
            petersson k (f ∣[k] α i) h τ := funext fun τ ↦ by
        simp only [Function.comp_apply, hpt, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      rw [hfun]
      exact (hint i hi).const_mul _
    have hh' : h' = (((α i : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 2) •
        (h ∣[k] (α i)⁻¹) := by
      rw [← hadj i hi, ModularForm.slash_adjugate]
    have hfun' : (fun τ ↦ petersson k f h' τ) = fun τ ↦
        (((α i : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 2) *
          petersson k f (h ∣[k] (α i)⁻¹) τ := funext fun τ ↦ by
      rw [hh']
      simp only [petersson, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun']
    exact hS.const_mul _
  rw [peterssonInner_sum_slash_left_adjugate k s α hα S f h hint, peterssonInner_def,
    TauCeti.MeasureTheory.integral_biUnion_finset₀ s hd hm hfi]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [peterssonInner_def, hadj i hi]

/-- *The aggregate adjoint identity, on the right argument*: the mirror of
{name}`peterssonInner_sum_slash_left_adjugate_biUnion`,

```
⟪f, ∑ᵢ h ∣[k] αᵢ⟫_S = ⟪f', h⟫_{⋃ᵢ αᵢ • S}    whenever f ∣[k] αᵢ^ι = f' for every i.
```
-/
theorem peterssonInner_sum_slash_right_adjugate_biUnion (k : ℤ) {ι : Type*} (s : Finset ι)
    (α : ι → GL (Fin 2) ℝ)
    (hα : ∀ i ∈ s, 0 < ((α i : Matrix (Fin 2) (Fin 2) ℝ)).det) (S : Set ℍ) (f f' h : ℍ → ℂ)
    (hadj : ∀ i ∈ s, f ∣[k] (α i).adjugate = f')
    (hint : ∀ i ∈ s,
      IntegrableOn (fun τ ↦ petersson k f (h ∣[k] α i) τ) S (volume : Measure ℍ))
    (hd : Set.Pairwise (↑s) (AEDisjoint (volume : Measure ℍ) on fun i ↦ α i • S))
    (hm : ∀ i ∈ s, NullMeasurableSet (α i • S) (volume : Measure ℍ)) :
    peterssonInner k S f (∑ i ∈ s, h ∣[k] α i) =
      peterssonInner k (⋃ i ∈ s, α i • S) f' h := by
  have hint' : ∀ i ∈ s,
      IntegrableOn (fun τ ↦ petersson k (h ∣[k] α i) f τ) S (volume : Measure ℍ) := fun i hi ↦ by
    have h : IntegrableOn (fun τ ↦ (starRingEnd ℂ) (petersson k f (h ∣[k] α i) τ)) S
        (volume : Measure ℍ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint i hi)
    simpa only [← petersson_symm] using h
  rw [← peterssonInner_conj_symm k S f, ← peterssonInner_conj_symm k _ f' h,
    peterssonInner_sum_slash_left_adjugate_biUnion k s α hα S h f f' hadj hint' hd hm]

/-! ### Slashing by an element of $`\operatorname{SL}(2, \mathbb{Z})` -/

/-- *A simultaneous slash by $`\operatorname{SL}(2, \mathbb{Z})` only translates the domain of the
Petersson pairing*: the determinant is $`1`, so the scalar of
{name}`peterssonInner_slash_slash_of_det_pos` disappears. -/
theorem peterssonInner_slash_slash_SL (k : ℤ) (γ : SL(2, ℤ)) (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] γ) (h ∣[k] γ) = peterssonInner k (γ • S) f h := by
  have hdet_eq : (((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact congrArg Units.val (Matrix.SpecialLinearGroup.det_mapGL γ)
  have hdet : 0 < (((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) :=
    det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  simpa only [ModularForm.SL_slash, hdet_eq, Complex.ofReal_one, one_zpow, one_mul,
    sl_smul_set] using peterssonInner_slash_slash_of_det_pos
      (g := (γ : GL (Fin 2) ℝ)) k hdet S f h

end UpperHalfPlane

/-! ### The Petersson product as an integral over a union of translated domains -/

namespace CuspForm

open Matrix.SpecialLinearGroup

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-- *The Petersson product of $`S_k(\Gamma)` is a sum of integrals over translates of
$`\mathcal{D}`.* Each coset summand of {name}`CuspForm.peterssonInnerCosets` slashes both arguments
by the same element of $`\operatorname{SL}(2, \mathbb{Z})`, so
{name}`UpperHalfPlane.peterssonInner_slash_slash_SL` strips the slashes at the cost of moving the
domain. -/
theorem peterssonInnerCosets_eq_sum_smul_fd (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosets f g =
      ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        UpperHalfPlane.peterssonInner k ((q.out)⁻¹ • fd) ⇑f ⇑g := by
  rw [peterssonInnerCosets_def]
  exact Finset.sum_congr rfl fun q _ ↦ UpperHalfPlane.peterssonInner_slash_slash_SL _ _ _ _ _

/-- *The Petersson product of $`S_k(\Gamma)` is a single integral over a union of translates.* The
sets $`q^{-1} \cdot \mathcal{D}^o`, one for each coset of $`\Gamma \cdot \{\pm I\}` in
$`\operatorname{SL}(2, \mathbb{Z})`, are open and pairwise disjoint, and carry an integrable
Petersson integrand, so the sum of integrals over them is the integral over their union.

That union *is* a fundamental domain for the image of {lean}`Γ` in
$`\operatorname{PSL}(2, \mathbb{Z})`:
{name}`ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter`. -/
theorem peterssonInnerCosets_eq_peterssonInner (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosets f g =
      UpperHalfPlane.peterssonInner k
        (⋃ q : SL(2, ℤ) ⧸ Γ.withCenter, ((q.out)⁻¹ • fdo)) ⇑f ⇑g := by
  rw [UpperHalfPlane.peterssonInner_def, integral_iUnion_fintype
      (fun q ↦ (isOpen_smul_fdo _).measurableSet)
      (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter Γ)
      (fun q ↦ (UpperHalfPlane.integrableOn_petersson_sl_smul_fd_left
        k (Γ.map (mapGL ℝ)) f g _).mono_set (Set.smul_set_mono fdo_subset_fd)),
    peterssonInnerCosets_eq_sum_smul_fd]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hae : ((((q.out)⁻¹ : SL(2, ℤ)) • fd : Set ℍ)) =ᵐ[volume]
      (((q.out)⁻¹ : SL(2, ℤ)) • fdo) := by
    rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
    exact (MeasureTheory.smul_set_ae_eq _).mpr fd_ae_eq_fdo
  rw [UpperHalfPlane.peterssonInner_congr_set hae, UpperHalfPlane.peterssonInner_def]

end CuspForm
