/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.NumberTheory.ModularForms.Petersson.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson adjoint of the trace and of the double coset operators

For a subgroup $`\Gamma' \le \Gamma` of finite index in $`\operatorname{SL}_2(\mathbb{Z})`,
Mathlib's {name}`CuspForm.trace` sends a cusp form $`h` for $`\Gamma'` to the cusp form
$`\sum_i h \mid[k] \gamma_i` for $`\Gamma`, the sum running over representatives $`\gamma_i` of the
right cosets $`\Gamma' \backslash \Gamma`. For the un-normalised Petersson products
{name}`CuspForm.peterssonInnerCosets` of the two levels, the trace is *adjoint to restriction*:

```
⟪tr h, g⟫_Γ = ⟪h, g⟫_Γ'        (g a cusp form for Γ).
```

Unfolded, $`\langle h, g \rangle_{\Gamma'}` is an integral over a fundamental domain for $`\Gamma'`,
which the translates $`\gamma_i \cdot D` of a fundamental domain $`D` for $`\Gamma` tile; moving
each piece back to $`D` turns $`h` into $`h \mid[k] \gamma_i` and leaves $`g` unchanged. Here the
argument is run on the defining coset sums, where it becomes a reindexing: the cosets of
$`\Gamma' \cdot \{\pm I\}` in $`\operatorname{SL}_2(\mathbb{Z})` are in bijection with pairs of a
coset of $`\Gamma \cdot \{\pm I\}` and a coset of $`\Gamma'` in $`\Gamma`. That bijection needs the
hypothesis $`-I \in \Gamma \to -I \in \Gamma'`, and the identity needs it too: if $`-I` lies in
$`\Gamma` but not in $`\Gamma'`, then the trace counts every translate twice, and in even weight the
left side is twice the right.

Combined with the conjugation law
{name}`TauCeti.CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq`, this gives the adjoint of the
*double coset operator*. For $`\alpha \in \operatorname{GL}_2(\mathbb{R})` of positive determinant,
$`f \mapsto tr (f \mid[k] \alpha)` — the trace, from $`\alpha^{-1} \Gamma_1 \alpha \cap \Gamma_2` to
$`\Gamma_2`, of the translate of $`f` by $`\alpha` — is the operator
$`f \mapsto f[\Gamma_1 \alpha \Gamma_2]_k` of Diamond–Shurman §5.1, from $`S_k(\Gamma_1)` to
$`S_k(\Gamma_2)`, and its Petersson adjoint is the double coset operator of the main involution
$`\alpha^{\iota} = (\det \alpha) \cdot \alpha^{-1}`:

```
⟪f[Γ₁ α Γ₂]_k, g⟫_Γ₂ = ⟪f, g[Γ₂ α^ι Γ₁]_k⟫_Γ₁.
```

The Hecke operators $`T_n` are double coset operators of this kind, so this is the analytic core
of the adjoint formula $`T_n^* = \langle n\rangle^{-1} T_n` at indices prime to the level.

Combined with {name}`CuspForm.restrict_trace`, the adjunction compares forms for two groups $`A` and
$`B` neither of which contains the other, on their intersection $`L = A \sqcap B`, provided both lie
in a group $`D` every element of which is a product of an element of $`A` and one of $`B`. The trace
from $`L` to $`B` of a form for $`A` is then the restriction of its trace from $`A` to $`D`, so a
form for $`B` orthogonal to every form for $`D` is, on $`L`, orthogonal to every form for $`A`. No
hypothesis on $`-I` is needed there: if $`-I \in B` but $`-I \notin L`, then $`-I \notin A`, and the
pairing is moved to $`A` instead. For $`A = \Gamma_1(N)` and $`B = \Gamma_1(M)` this is the
comparison of forms of levels $`N` and $`M` at level $`\operatorname{lcm}(N, M)`, through level
$`\gcd(N, M)`.

The Petersson products here are not normalised by the volume of the fundamental domain. When
$`\Gamma_1 = \Gamma_2` that makes no difference to the identity, and it is Diamond–Shurman's
Proposition 5.5.2(b). When $`\Gamma_1 \ne \Gamma_2` it is the un-normalised products that match with
no volume factor.

## Main results

* {forward}`CuspForm.peterssonInnerCosets_sum_slash_left`: the adjunction for the trace written with
  an arbitrary family of coset representatives.
* {forward}`CuspForm.peterssonInnerCosets_trace_left`: the same for Mathlib's
  {name}`CuspForm.trace`.
* {forward}`CuspForm.peterssonInnerCosets_trace_translate`: the Petersson adjoint of the double
  coset operator $`f \mapsto tr (f \mid[k] \alpha)` is $`g \mapsto tr (g \mid[k] \alpha^{\iota})`.
* {forward}`CuspForm.peterssonInnerCosets_restrict_restrict_eq_zero`: for $`L = A \sqcap B` inside a
  group $`D` that factors as $`A \cdot B`, a form for $`B` orthogonal to the forms for $`D` is, on
  $`L`, orthogonal to the forms for $`A`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Sections 5.1 and 5.5.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup

open scoped MatrixGroups ModularForm ComplexConjugate Pointwise

namespace CuspForm

variable {k : ℤ}

/-! ### The trace is adjoint to restriction -/

/-- *The trace is adjoint to restriction, for a chosen family of coset representatives.* Let
$`\Gamma' \le \Gamma` be of finite index in $`\operatorname{SL}_2(\mathbb{Z})` with
$`-I \in \Gamma \to -I \in \Gamma'`, and let {lean}`γ` enumerate $`\Gamma / \Gamma'`, so that the
$`(\gamma i)^{-1}` represent the right cosets $`\Gamma' \backslash \Gamma`. If {lean}`F` is the
trace $`\sum_i h \mid[k] (\gamma(i))^{-1}` of a cusp form {lean}`h` for {lean}`Γ'`, then for every
cusp form {lean}`g` for {lean}`Γ`

```
⟪F, g⟫_Γ = ⟪h, g⟫_Γ'.
```

The trace is taken as data {lean}`F` with its defining equation, so that a caller holding its own
coset representatives — the Hecke operators come with theirs — need not pass through the quotient.
For Mathlib's {name}`CuspForm.trace` see {forward}`peterssonInnerCosets_trace_left`. -/
theorem peterssonInnerCosets_sum_slash_left {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    [Γ'.FiniteIndex] (hle : Γ' ≤ Γ) (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    {ι : Type*} [Fintype ι] (γ : ι → Γ)
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i) : Γ ⧸ Γ'.subgroupOf Γ))
    (h : CuspForm (Γ'.map (mapGL ℝ)) k) (g F : CuspForm (Γ.map (mapGL ℝ)) k)
    (hF : ⇑F = ∑ i, ⇑h ∣[k] ((γ i : SL(2, ℤ)))⁻¹) :
    peterssonInnerCosets F g =
      peterssonInnerCosets h (CuspForm.restrict (Subgroup.map_mono hle) g) := by
  -- the cosets of `Γ'·{±I}` are the pairs of a coset `p` of `Γ·{±I}` and an index `i`, via
  -- `(p, i) ↦ p.out * γ i`: Mathlib's coset tower `G/H ≃ G/K × K/H`, with the second factor
  -- `Γ·{±I} / Γ'·{±I}` enumerated by the `γ i`
  set Φ : (SL(2, ℤ) ⧸ Γ.withCenter) × ι → SL(2, ℤ) ⧸ Γ'.withCenter :=
    fun x ↦ QuotientGroup.mk (x.1.out * (γ x.2 : SL(2, ℤ))) with hΦ_def
  have hwc : Γ'.withCenter ≤ Γ.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle.trans Γ.le_withCenter, Γ.center_le_withCenter⟩
  set j : ι → Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter :=
    fun i ↦ QuotientGroup.mk ⟨γ i, Γ.le_withCenter (γ i).property⟩
  have hj : Function.Bijective j := by
    refine ⟨fun i i' hii' ↦ hγ.1 (QuotientGroup.eq.mpr ?_), fun q ↦ ?_⟩
    · have hx : (γ i : SL(2, ℤ))⁻¹ * γ i' ∈ Γ ⊓ Γ'.withCenter :=
        ⟨Γ.mul_mem (Γ.inv_mem (γ i).property) (γ i').property,
          Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq (s := Γ'.withCenter.subgroupOf _)).mp hii')⟩
      rwa [Subgroup.inf_withCenter_eq_of_le hle hneg] at hx
    · obtain ⟨x, hx, hsign⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.property
      obtain ⟨i, hi⟩ := hγ.2 (QuotientGroup.mk ⟨x, hx⟩)
      have hix : (γ i : SL(2, ℤ))⁻¹ * x ∈ Γ' := by
        have := (QuotientGroup.eq (s := Γ'.subgroupOf Γ)).mp hi
        rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at this
      refine ⟨i, ?_⟩
      rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.mpr (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨_, hix, ?_⟩)
      rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rcases hsign with hsign | hsign <;> rw [hsign]
      · exact Or.inl rfl
      · exact Or.inr (mul_neg _ _)
  have hΦ : Function.Bijective Φ :=
    (Subgroup.quotientEquivProdOfLE' hwc Quotient.out Quotient.out_eq').symm.bijective.comp
      (Function.bijective_id.prodMap hj)
  rw [peterssonInnerCosets_def, peterssonInnerCosets_def,
    ← (Equiv.ofBijective Φ hΦ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  -- the summand at `(p, i)` pairs `h ∣ (γ i)⁻¹` against `g`, both moved by `p.out⁻¹`, since
  -- `g ∣ (γ i)⁻¹ = g`
  have hsummand : ∀ i, (⇑g ∣[k] (p.out)⁻¹) = (⇑g ∣[k] ((γ i : SL(2, ℤ))⁻¹ * (p.out)⁻¹)) :=
    fun i ↦ by
      rw [SlashAction.slash_mul, SlashInvariantFormClass.SL_slash_eq g _ (Γ.inv_mem (γ i).property)]
  rw [hF, SlashAction.sum_slash, UpperHalfPlane.peterssonInner_sum_left k fd Finset.univ _ _
    fun i _ ↦ by
      rw [hsummand i, ← SlashAction.slash_mul]
      simpa only [CuspForm.coe_restrict] using
        integrableOn_petersson_slash_left k _ h (CuspForm.restrict (Subgroup.map_mono hle) g) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.ofBijective_apply, hΦ_def, peterssonInner_slash_inv_out, mul_inv_rev, hsummand i,
    CuspForm.coe_restrict, SlashAction.slash_mul, SlashAction.slash_mul]

/-- *The trace is adjoint to restriction.* Let $`\mathcal{G} \le \operatorname{GL}_2(\mathbb{R})`
meet the image of a finite-index $`\Gamma \le \operatorname{SL}_2(\mathbb{Z})` in the image of
$`\Gamma' \le \Gamma`, with $`-I \in \Gamma \to -I \in \Gamma'`. For a cusp form {lean}`h` for
{lean}`𝒢` and a cusp form {lean}`g` for {lean}`Γ`, the Petersson product of Mathlib's trace
{name}`CuspForm.trace` of {lean}`h` down to {lean}`Γ` against {lean}`g` is the product at level
{lean}`Γ'` of {lean}`h` and {lean}`g`, both read as forms for {lean}`Γ'`:

```
⟪tr h, g⟫_Γ = ⟪h, g⟫_Γ'.
```

The group {lean}`𝒢` is general because that is how the trace arises: for the double coset operators
{lean}`h` is a translate $`f \mid[k] \alpha`, modular for the conjugate
$`\alpha^{-1} \Gamma_1 \alpha`, which is not contained in {lean}`Γ`. The hypothesis on $`-I` is
needed: when $`-I \in \Gamma` but $`-I \notin \Gamma'`, the trace counts each coset of
$`\Gamma' \cdot \{\pm I\}` twice. -/
theorem peterssonInnerCosets_trace_left {𝒢 : Subgroup (GL (Fin 2) ℝ)} {Γ Γ' : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ'.FiniteIndex] [𝒢.IsFiniteRelIndex (Γ.map (mapGL ℝ))]
    (hΓ' : Γ'.map (mapGL ℝ) = 𝒢 ⊓ Γ.map (mapGL ℝ))
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    (h : CuspForm 𝒢 k) (g : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosets (CuspForm.trace (Γ.map (mapGL ℝ)) h) g =
      peterssonInnerCosets (CuspForm.restrict (hΓ'.trans_le inf_le_left) h)
        (CuspForm.restrict (hΓ'.trans_le inf_le_right) g) := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  have hle : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective hinj).mp (hΓ'.trans_le inf_le_right)
  set e := Subgroup.equivMapOfInjective Γ (mapGL ℝ) hinj
  -- membership in `Γ'` is membership of the image in `𝒢`
  have key : ∀ y : Γ.map (mapGL ℝ), ((e.symm y : Γ) : SL(2, ℤ)) ∈ Γ' ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
    intro y
    have hy : mapGL ℝ ((e.symm y : Γ) : SL(2, ℤ)) = y := by
      rw [← Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
    rw [← Subgroup.mem_map_iff_mem hinj, hΓ', Subgroup.mem_inf, hy]
    exact and_iff_left y.property
  -- the instance `CuspForm.trace` sums with
  let : Fintype (Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) := Fintype.ofFinite _
  -- the coset spaces of the trace and of `Γ / Γ'` correspond along `e`
  let E : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ≃ Γ ⧸ Γ'.subgroupOf Γ :=
    Quotient.congr e.symm.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv,
        ← map_mul, key]
  have hE : (fun q ↦ (QuotientGroup.mk (e.symm q.out) : Γ ⧸ Γ'.subgroupOf Γ)) = E := by
    funext q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  refine peterssonInnerCosets_sum_slash_left hle hneg
    (fun q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ↦ e.symm q.out)
    (hE ▸ E.bijective) _ g _ ?_
  rw [CuspForm.coe_trace]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- the `SL(2, ℤ)` slash action goes through the coercion to `GL (Fin 2) ℝ`, which is `mapGL ℝ`
  have hq : (((e.symm q.out : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = (q.out : GL (Fin 2) ℝ) :=
    (Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply _))
  conv_lhs => rw [← Quotient.out_eq q]
  rw [SlashInvariantForm.quotientFunc_mk, CuspForm.coe_restrict, ModularForm.SL_slash,
    map_inv, map_inv, hq]

/-! ### The adjoint of a double coset operator -/

/-- If $`-I` lies in {lean}`Γ` and {lean}`Γ'`, it lies in $`\Gamma \cap (a \Gamma' a^{-1})` (pulled
back to $`\operatorname{SL}(2, \mathbb{Z})`): $`-I` is central, hence fixed by conjugation. -/
private lemma neg_one_mem_inf_comap_conjAct {Γ Γ' : Subgroup SL(2, ℤ)} (a : GL (Fin 2) ℝ)
    (h : (-1 : SL(2, ℤ)) ∈ Γ) (h' : (-1 : SL(2, ℤ)) ∈ Γ') :
    (-1 : SL(2, ℤ)) ∈ Γ ⊓ (ConjAct.toConjAct a • Γ'.map (mapGL ℝ)).comap (mapGL ℝ) := by
  refine Subgroup.mem_inf.mpr ⟨h, ?_⟩
  rw [Subgroup.mem_comap, mapGL_neg_one,
    Subgroup.mem_conjAct_smul_iff_of_commute (Commute.neg_one_right a)]
  exact ⟨-1, h', mapGL_neg_one⟩

/-- {lean}`α` conjugates the intermediate level $`\Gamma_1 \cap \alpha \Gamma_2 \alpha^{-1}` onto
$`\alpha^{-1} \Gamma_1 \alpha \cap \Gamma_2`, because $`\alpha^{-1} (\alpha^{\iota})^{-1}` is a
scalar. -/
private lemma conjAct_smul_map_inf_comap_eq {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (α : GL (Fin 2) ℝ) :
    ConjAct.toConjAct α⁻¹ •
        (Γ₁ ⊓ (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).comap (mapGL ℝ)).map
          (mapGL ℝ) =
      (Γ₂ ⊓ (ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)).comap (mapGL ℝ)).map (mapGL ℝ) := by
  have hmul : α⁻¹ * α.adjugate⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α)⁻¹ := by
    rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, mul_inv_rev, inv_inv,
      inv_mul_cancel_left, map_inv]
  have hc : Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α)⁻¹ ∈
      Subgroup.center (GL (Fin 2) ℝ) :=
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ⟨_, rfl⟩
  rw [Subgroup.map_inf_comap, Subgroup.map_inf_comap, Subgroup.smul_inf, ← mul_smul, ← map_mul,
    hmul, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.center_le_normalizer _ hc),
    inf_comm (Γ₂.map (mapGL ℝ)), inf_comm]

/-- *The Petersson adjoint of a double coset operator.* Let {lean}`Γ₁`, {lean}`Γ₂` be of finite
index in $`\operatorname{SL}_2(\mathbb{Z})`, with
$`-I \in \Gamma_1 \leftrightarrow -I \in \Gamma_2`, and let
$`\alpha \in \operatorname{GL}_2(\mathbb{R})` have positive determinant, with
$`\alpha^{-1} \Gamma_1 \alpha \cap \Gamma_2` of finite index in {lean}`Γ₂` and
$`\alpha \Gamma_2 \alpha^{-1} \cap \Gamma_1` of finite index in {lean}`Γ₁`. The operator
$`f \mapsto tr (f \mid[k] \alpha)` from $`S_k(\Gamma_1)` to $`S_k(\Gamma_2)` — Mathlib's
{name}`CuspForm.trace` of the translate {lean}`CuspForm.translate f α`, which is the double coset
operator $`f[\Gamma_1 \alpha \Gamma_2]_k` — has Petersson adjoint
$`g \mapsto tr (g \mid[k] \alpha^{\iota})`, the double coset operator of the main involution
$`\alpha^{\iota} =` {lean}`α.adjugate` ({name}`Matrix.GeneralLinearGroup.adjugate`):

```
⟪f[Γ₁ α Γ₂]_k, g⟫_Γ₂ = ⟪f, g[Γ₂ α^ι Γ₁]_k⟫_Γ₁.
```

Both sides are computed at the intermediate level: the trace on either side is adjoint to
restriction ({name}`peterssonInnerCosets_trace_left`), and {lean}`α` conjugates
$`\alpha^{-1} \Gamma_1 \alpha \cap \Gamma_2` onto $`\Gamma_1 \cap \alpha \Gamma_2 \alpha^{-1}`,
carrying one intermediate product to the other
({name}`TauCeti.CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq`). The main involution rather
than $`\alpha^{-1}` appears because $`\alpha^{\iota} \alpha = (\det \alpha) \cdot 1`, whose slash is
multiplication by $`(\det \alpha)^{k - 2}`: exactly the factor the conjugation produces.

The two finite-index hypotheses are instance arguments because {name}`CuspForm.trace` requires them.
For {lean}`α` with rational entries both hold, since {lean}`Γ₁` and {lean}`Γ₂` are commensurable
with all their rational conjugates; that is not proved here. -/
theorem peterssonInnerCosets_trace_translate {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex]
    [Γ₂.FiniteIndex] {α : GL (Fin 2) ℝ} (hα : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det)
    [(ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)).IsFiniteRelIndex (Γ₂.map (mapGL ℝ))]
    [(ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).IsFiniteRelIndex
      (Γ₁.map (mapGL ℝ))]
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ₁ ↔ (-1 : SL(2, ℤ)) ∈ Γ₂)
    (f : CuspForm (Γ₁.map (mapGL ℝ)) k) (g : CuspForm (Γ₂.map (mapGL ℝ)) k) :
    peterssonInnerCosets (CuspForm.trace (Γ₂.map (mapGL ℝ)) (CuspForm.translate f α)) g =
      peterssonInnerCosets f
        (CuspForm.trace (Γ₁.map (mapGL ℝ)) (CuspForm.translate g α.adjugate)) := by
  set 𝒢₁ := ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)
  set 𝒢₂ := ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)
  -- the two intermediate levels `α⁻¹ Γ₁ α ∩ Γ₂` and `Γ₁ ∩ α Γ₂ α⁻¹`, inside `SL(2, ℤ)`
  have h₃ : (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₁ ⊓ Γ₂.map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have h₃' : (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₂ ⊓ Γ₁.map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have := Subgroup.finiteIndex_inf_comap Γ₂ 𝒢₁ (mapGL ℝ)
  have := Subgroup.finiteIndex_inf_comap Γ₁ 𝒢₂ (mapGL ℝ)
  have hneg₁ : (-1 : SL(2, ℤ)) ∈ Γ₂ → (-1 : SL(2, ℤ)) ∈ Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ) := fun h ↦
    neg_one_mem_inf_comap_conjAct _ h (hneg.mpr h)
  have hneg₂ : (-1 : SL(2, ℤ)) ∈ Γ₁ → (-1 : SL(2, ℤ)) ∈ Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ) := fun h ↦
    neg_one_mem_inf_comap_conjAct _ h (hneg.mp h)
  -- `α` conjugates `α⁻¹ Γ₁ α ∩ Γ₂` onto `Γ₁ ∩ α Γ₂ α⁻¹`, because `α⁻¹ (α^ι)⁻¹` is a scalar
  have hconj : ConjAct.toConjAct α⁻¹ • (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) =
      (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) := conjAct_smul_map_inf_comap_eq α
  have hscal : α.adjugate * α =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α) := by
    rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, inv_mul_cancel_right]
  -- the conjugation step, with the scalar `(det α) ^ (k - 2)` from `α^ι α = (det α) · 1`
  set d : ℂ := ((α : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2)
  have hd : d ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα.ne')
  have hC := TauCeti.CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq hα hconj
    (f := CuspForm.restrict (h₃'.trans_le inf_le_right) f)
    (g := CuspForm.restrict (h₃'.trans_le inf_le_left)
      (CuspForm.translate g α.adjugate))
    (F := CuspForm.restrict (h₃.trans_le inf_le_left) (CuspForm.translate f α))
    (G := d • CuspForm.restrict (h₃.trans_le inf_le_right) g)
    (by rw [CuspForm.coe_restrict, CuspForm.coe_translate, CuspForm.coe_restrict])
    (by rw [CuspForm.coe_restrict, CuspForm.coe_translate, ← SlashAction.slash_mul, hscal,
      ModularForm.slash_scalar, FunLike.coe_smul, CuspForm.coe_restrict,
      Matrix.GeneralLinearGroup.val_det_apply])
  rw [peterssonInnerCosets_smul_right] at hC
  rw [peterssonInnerCosets_trace_left h₃ hneg₁, mul_left_cancel₀ hd hC,
    ← peterssonInnerCosets_conj_symm, ← peterssonInnerCosets_trace_left h₃' hneg₂,
    peterssonInnerCosets_conj_symm]

/-! ### Orthogonality across two levels -/

/-- The case $`A \le D` of {forward}`peterssonInnerCosets_restrict_restrict_eq_zero`. -/
private theorem peterssonInnerCosets_restrict_restrict_eq_zero_of_le {A B D L : Subgroup SL(2, ℤ)}
    [A.FiniteIndex] [B.FiniteIndex] [D.FiniteIndex] [L.FiniteIndex] (hAD : A ≤ D) (hBD : B ≤ D)
    (hL : L = A ⊓ B) (hmul : ∀ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, a * b = d)
    {F : CuspForm (B.map (mapGL ℝ)) k}
    (hF : ∀ ψ : CuspForm (D.map (mapGL ℝ)) k,
      peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono hBD) ψ) F = 0)
    (φ : CuspForm (A.map (mapGL ℝ)) k) :
    peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono (hL.trans_le inf_le_left)) φ)
      (CuspForm.restrict (Subgroup.map_mono (hL.trans_le inf_le_right)) F) = 0 := by
  have hLAB : L.map (mapGL ℝ) = A.map (mapGL ℝ) ⊓ B.map (mapGL ℝ) := by
    rw [hL, Subgroup.map_inf_eq _ _ _ mapGL_injective]
  -- factorizations in `SL(2, ℤ)` give factorizations of the images in `GL(2, ℝ)`
  have hmap : ∀ {X Y : Subgroup SL(2, ℤ)}, (∀ d ∈ D, ∃ x ∈ X, ∃ y ∈ Y, x * y = d) →
      ∀ h ∈ D.map (mapGL ℝ), ∃ x ∈ X.map (mapGL ℝ), ∃ y ∈ Y.map (mapGL ℝ), x * y = h := by
    rintro X Y hXY _ ⟨d, hd, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hXY d hd
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (map_mul _ x y).symm⟩
  by_cases hneg : (-1 : SL(2, ℤ)) ∈ B → (-1 : SL(2, ℤ)) ∈ L
  · -- pair at level `B`: the trace of `φ` from `L` to `B` is the restriction of its trace to `D`
    have hmul' : ∀ d ∈ D, ∃ b ∈ B, ∃ a ∈ A, b * a = d := fun d hd ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := hmul d⁻¹ (inv_mem hd)
      exact ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, by rw [← mul_inv_rev, hab, inv_inv]⟩
    rw [← peterssonInnerCosets_trace_left hLAB hneg φ F,
      ← CuspForm.restrict_trace (Subgroup.map_mono hBD) (hmap hmul')]
    exact hF _
  · -- otherwise `-I ∈ B` but `-I ∉ A`: pair at level `A`, where the trace of `F` from `L` is
    -- the restriction of its trace to `D`, and that trace vanishes because it is orthogonal to
    -- itself
    obtain ⟨hB1, hL1⟩ := not_imp.mp hneg
    have hA1 : (-1 : SL(2, ℤ)) ∉ A := fun hA1 ↦ hL1 (hL ▸ ⟨hA1, hB1⟩)
    have hB : B.map (mapGL ℝ) = B.map (mapGL ℝ) ⊓ D.map (mapGL ℝ) :=
      (inf_eq_left.mpr (Subgroup.map_mono hBD)).symm
    have htr : CuspForm.trace (D.map (mapGL ℝ)) F = 0 := by
      refine peterssonInnerCosets_definite _ ?_
      rw [peterssonInnerCosets_trace_left hB (fun _ ↦ hB1), ← peterssonInnerCosets_conj_symm]
      exact (congrArg conj (hF _)).trans (map_zero _)
    rw [← peterssonInnerCosets_conj_symm,
      ← peterssonInnerCosets_trace_left (hLAB.trans (inf_comm _ _)) (fun h ↦ absurd h hA1) F φ,
      ← CuspForm.restrict_trace (Subgroup.map_mono hAD) (hmap hmul), htr,
      (CuspForm.restrict_eq_zero_iff _).mpr rfl, peterssonInnerCosets_zero_left, map_zero]

/-- *Orthogonality to the lower level survives restriction to the intersection.* Let
$`L = A \sqcap B`, with $`B \le D` and every element of {lean}`D` a product of one of {lean}`A` and
one of {lean}`B`. If a cusp form {lean}`F` for {lean}`B` is Petersson-orthogonal to (the restriction
of) every cusp form for {lean}`D`, then on {lean}`L` its restriction is orthogonal to the
restriction of every cusp form for {lean}`A`.

For $`A = \Gamma_1(N)`, $`B = \Gamma_1(M)`, $`D = \Gamma_1(\gcd N M)` and
$`L = \Gamma_1(\operatorname{lcm}(N, M))` this compares forms of two levels neither of which divides
the other: a form of level $`M` orthogonal to the forms of level $`\gcd(N, M)` stays orthogonal, at
level $`\operatorname{lcm}(N, M)`, to all forms of level $`N`.
-/
theorem peterssonInnerCosets_restrict_restrict_eq_zero {A B D L : Subgroup SL(2, ℤ)}
    [A.FiniteIndex] [B.FiniteIndex] [D.FiniteIndex] [L.FiniteIndex] (hBD : B ≤ D)
    (hL : L = A ⊓ B) (hmul : ∀ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, a * b = d)
    {F : CuspForm (B.map (mapGL ℝ)) k}
    (hF : ∀ ψ : CuspForm (D.map (mapGL ℝ)) k,
      peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono hBD) ψ) F = 0)
    (φ : CuspForm (A.map (mapGL ℝ)) k) :
    peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono (hL.trans_le inf_le_left)) φ)
      (CuspForm.restrict (Subgroup.map_mono (hL.trans_le inf_le_right)) F) = 0 := by
  -- replace `A` by `A ⊓ D`, which lies in `D`
  have hL' : L = (A ⊓ D) ⊓ B := by rw [hL, inf_assoc, inf_eq_right.mpr hBD]
  have hmul' : ∀ d ∈ D, ∃ a ∈ A ⊓ D, ∃ b ∈ B, a * b = d := fun d hd ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hmul d hd
    exact ⟨a, ⟨ha, by simpa using mul_mem_cancel_right (hBD hb) |>.mp hd⟩, b, hb, rfl⟩
  have key := peterssonInnerCosets_restrict_restrict_eq_zero_of_le inf_le_right hBD hL' hmul' hF
    (CuspForm.restrict (Subgroup.map_mono inf_le_left) φ)
  convert key using 2
  ext
  simp

end CuspForm
