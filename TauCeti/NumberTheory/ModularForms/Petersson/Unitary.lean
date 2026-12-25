/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.Petersson.Orthogonal
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson product is unitary under a normalising slash

The Petersson product {name}`CuspForm.peterssonInnerCosets` on $`S_k(\Gamma)` is a sum over the
cosets of $`\Gamma \cdot \{\pm I\}` in $`\operatorname{SL}_2(\mathbb{Z})` of level-one-domain
pairings of slashed forms. Slashing both arguments by an
$`\alpha \in \operatorname{SL}_2(\mathbb{Z})` that _normalises_ $`\Gamma \cdot \{\pm I\}` permutes
those cosets — right multiplication by $`\alpha^{-1}` is a well-defined permutation of
$`\operatorname{SL}_2(\mathbb{Z}) / \Gamma \cdot \{\pm I\}` exactly because $`\alpha` normalises the
group — so it leaves the whole sum unchanged: such a slash is *unitary* for the Petersson product.

The main case is $`\Gamma = \Gamma_1(N)` and $`\alpha \in \Gamma_0(N)`, that is, the *diamond
operators* $`\langle d\rangle` of {module}`TauCeti.NumberTheory.ModularForms.DiamondOperators`:
$`\langle\!\langle \langle d\rangle f, \langle d\rangle g \rangle\!\rangle = \langle\!\langle f, g \rangle\!\rangle`.

The normaliser in $`\operatorname{SL}_2(\mathbb{Z})` is not the whole story: the Fricke matrix
{forward_lean}`!![0, -1; N, 0]` and the Atkin–Lehner matrices normalise $`\Gamma_1(N)` or
$`\Gamma_0(N)` from inside $`\operatorname{GL}_2(\mathbb{R})`, with determinant $`D > 0`, in general
different from $`1`. For such an $`\alpha` the coset-sum argument is unavailable — $`\alpha` does
not act on $`\operatorname{SL}_2(\mathbb{Z}) / \Gamma \cdot \{\pm I\}` — and the pairing is instead
read as one integral over a fundamental domain, which $`\alpha` carries to another fundamental
domain; what survives of the slash is the factor $`D^{k - 2}` of
{name}`UpperHalfPlane.peterssonInner_slash_slash_of_det_pos`. The same argument needs no normalising
hypothesis: an $`\alpha` conjugating $`\Gamma` onto $`\Gamma'` carries a fundamental domain for
$`\Gamma` to one for $`\Gamma'`, and so compares the Petersson products at the two levels.

Two consequences of the diamond case carry the newform theory forward. First, the
Petersson-orthogonal complement of a diamond-stable subspace is again diamond-stable — the diamonds
form a _group_ of unitaries, so a stable subspace is mapped _onto_ itself, which is what an
orthogonal complement needs. Second, cusp forms with distinct nebentypus characters are
Petersson-orthogonal, since the diamond eigenvalues $`\chi(d)` are roots of unity: unitarity turns
$`\langle\!\langle f, g \rangle\!\rangle` into
$`\operatorname{conj}(\chi(d)) \cdot \psi(d) \cdot \langle\!\langle f, g \rangle\!\rangle`, and the
scalar differs from $`1` at some $`d`.

## Main results

* {forward}`TauCeti.CuspForm.peterssonInnerCosets_slash`: the Petersson product is unchanged by
  slashing both arguments with an element of the normaliser of $`\Gamma \cdot \{\pm I\}`.
* {forward}`TauCeti.CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq`: slashing both arguments
  by a positive-determinant $`\alpha \in \operatorname{GL}_2(\mathbb{R})` conjugating $`\Gamma` onto
  $`\Gamma'` multiplies the Petersson product by $`(\det \alpha)^{k - 2}`; for $`\Gamma' = \Gamma`
  this is the case of a normaliser.
* {forward}`TauCeti.CuspForm.peterssonInnerCosets_diamondOpCusp`: the diamond operators are
  Petersson-unitary.
* {forward}`TauCeti.CuspForm.diamondOpCusp_mem_peterssonOrthogonal`: the Petersson-orthogonal
  complement of a diamond-stable subspace is diamond-stable.
* {forward}`TauCeti.CuspForm.peterssonInnerCosets_eq_zero_of_mem_cuspFormCharSpace_of_ne` and its
  submodule form {forward}`TauCeti.CuspForm.cuspFormCharSpace_le_peterssonOrthogonal_of_ne`: cusp
  forms with distinct nebentypus characters are Petersson-orthogonal, so the nebentypus
  decomposition of $`S_k(\Gamma_1(N))` is an orthogonal one.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Section 5.5.
* Miyake, _Modular forms_, Section 4.5.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane ModularGroup CongruenceSubgroup

open scoped MatrixGroups ModularForm ComplexConjugate Pointwise

namespace TauCeti

open _root_.CuspForm

namespace CuspForm

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-! ### Slashing by a normalising element -/

/-- Right multiplication by an element normalising $`\Gamma \cdot \{\pm I\}`, as a permutation of
the coset space $`\operatorname{SL}_2(\mathbb{Z}) / \Gamma \cdot \{\pm I\}`. Right multiplication is
well defined on left cosets precisely because
$`\alpha (\Gamma \cdot \{\pm I\}) \alpha^{-1} = \Gamma \cdot \{\pm I\}`; this permutation is the
reindexing behind {forward}`peterssonInnerCosets_slash`. -/
private def cosetRightMul {α : SL(2, ℤ)}
    (hα : α ∈ Subgroup.normalizer (Γ.withCenter : Set SL(2, ℤ))) :
    SL(2, ℤ) ⧸ Γ.withCenter ≃ SL(2, ℤ) ⧸ Γ.withCenter where
  toFun := Quotient.map' (· * α⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have h := (Subgroup.mem_normalizer_iff.mp hα (a⁻¹ * b)).mp hab
    have hconj : (a * α⁻¹)⁻¹ * (b * α⁻¹) = α * (a⁻¹ * b) * α⁻¹ := by group
    simpa only [hconj] using h
  invFun := Quotient.map' (· * α) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have h := (Subgroup.mem_normalizer_iff''.mp hα (a⁻¹ * b)).mp hab
    have hconj : (a * α)⁻¹ * (b * α) = α⁻¹ * (a⁻¹ * b) * α := by group
    simpa only [hconj] using h
  left_inv q := by
    induction q using QuotientGroup.induction_on
    simp only [Quotient.map'_mk'', inv_mul_cancel_right]
  right_inv q := by
    induction q using QuotientGroup.induction_on
    simp only [Quotient.map'_mk'', mul_inv_cancel_right]

omit [Γ.FiniteIndex] in
private lemma cosetRightMul_apply {α : SL(2, ℤ)}
    (hα : α ∈ Subgroup.normalizer (Γ.withCenter : Set SL(2, ℤ)))
    (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    cosetRightMul hα q = (QuotientGroup.mk (q.out * α⁻¹) : SL(2, ℤ) ⧸ Γ.withCenter) := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- *The Petersson product is unitary under a normalising slash.* If
$`\alpha \in \operatorname{SL}_2(\mathbb{Z})` normalises $`\Gamma \cdot \{\pm I\}` and the slashes
$`f \mid[k] \alpha`, $`g \mid[k] \alpha` are again cusp forms {lean}`F`, {lean}`G` for {lean}`Γ`,
then $`\langle\!\langle F, G \rangle\!\rangle = \langle\!\langle f, g \rangle\!\rangle`: right
multiplication by $`\alpha^{-1}` permutes the cosets of $`\Gamma \cdot \{\pm I\}` indexing the
defining sum, and the summands match up term by term.

It is $`\Gamma \cdot \{\pm I\}`, not {lean}`Γ`, that the hypothesis constrains, that being the group
whose cosets the sum runs over; an {lean}`α` normalising {lean}`Γ` normalises
$`\Gamma \cdot \{\pm I\}` too, by {name}`Subgroup.normalizer_le_normalizer_sup_normal`.

The forms {lean}`F` and {lean}`G` are taken as data with their defining equations, rather than built
here, because the operators that arise this way — the diamond operators, the Atkin–Lehner
involutions — each package the slashed function as a cusp form in their own way. -/
theorem peterssonInnerCosets_slash {α : SL(2, ℤ)}
    (hα : α ∈ Subgroup.normalizer (Γ.withCenter : Set SL(2, ℤ)))
    {f g F G : CuspForm (Γ.map (mapGL ℝ)) k} (hF : ⇑F = ⇑f ∣[k] α) (hG : ⇑G = ⇑g ∣[k] α) :
    peterssonInnerCosets F G = peterssonInnerCosets f g := by
  have hsummand : ∀ q : SL(2, ℤ) ⧸ Γ.withCenter,
      UpperHalfPlane.peterssonInner k fd (⇑F ∣[k] (q.out)⁻¹) (⇑G ∣[k] (q.out)⁻¹) =
        UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] ((cosetRightMul hα q).out)⁻¹)
          (⇑g ∣[k] ((cosetRightMul hα q).out)⁻¹) := fun q ↦ by
    have hinv : (q.out * α⁻¹)⁻¹ = α * (q.out)⁻¹ := by group
    rw [cosetRightMul_apply hα q, peterssonInner_slash_inv_out f g (q.out * α⁻¹), hF, hG,
      ← SlashAction.slash_mul, ← SlashAction.slash_mul, hinv]
  rw [peterssonInnerCosets_def, peterssonInnerCosets_def, Finset.sum_congr rfl fun q _ ↦ hsummand q]
  exact Fintype.sum_equiv (cosetRightMul hα) _ _ fun _ ↦ rfl

/-- *Slashing by a conjugating element of $`\operatorname{GL}_2(\mathbb{R})` rescales the Petersson
product.* If $`\alpha \in \operatorname{GL}_2(\mathbb{R})` has positive determinant and conjugates
the image of {lean}`Γ` in $`\operatorname{GL}_2(\mathbb{R})` onto that of {lean}`Γ'` —
$`\alpha^{-1} \Gamma' \alpha = \Gamma` — and {lean}`F`, {lean}`G` are the cusp forms for {lean}`Γ`
obtained by slashing cusp forms {lean}`f`, {lean}`g` for {lean}`Γ'` by {lean}`α`, then

```
⟪F, G⟫_Γ = (det α) ^ (k - 2) · ⟪f, g⟫_Γ'.
```

The pairing is one integral over the fundamental domain $`\bigcup_q q^{-1} \cdot \mathcal{D}^\circ`
({name}`CuspForm.peterssonInnerCosets_eq_peterssonInner`); the slash moves it to the translate by
{lean}`α` at the cost of $`(\det \alpha)^{k - 2}`
({name}`UpperHalfPlane.peterssonInner_slash_slash_of_det_pos`), and that translate is a fundamental
domain for {lean}`Γ'` ({name}`ModularGroup.isFundamentalDomain_smul_of_inv_conjAct_eq`), over which
the pairing is the same as over any other
({name}`UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain`).

With $`\Gamma' = \Gamma` this is the case of a normaliser, such as the Fricke and Atkin–Lehner
matrices; with $`\Gamma' \ne \Gamma` it is the conjugation step of the adjoint theory of the double
coset operators
({name (scope := "TauCeti.NumberTheory.ModularForms.Petersson.Trace")}`TauCeti.CuspForm.peterssonInnerCosets_trace_translate`).
As in {name}`peterssonInnerCosets_slash`, the forms {lean}`F` and {lean}`G` are taken as data with
their defining equations, since the operators that arise this way each package the slashed function
as a cusp form in their own way. -/
theorem peterssonInnerCosets_slash_of_inv_conjAct_eq {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    {α : GL (Fin 2) ℝ} (hdet : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det)
    (hα : ConjAct.toConjAct α⁻¹ • Γ'.map (mapGL ℝ) = Γ.map (mapGL ℝ))
    {f g : CuspForm (Γ'.map (mapGL ℝ)) k} {F G : CuspForm (Γ.map (mapGL ℝ)) k}
    (hF : ⇑F = ⇑f ∣[k] α) (hG : ⇑G = ⇑g ∣[k] α) :
    peterssonInnerCosets F G =
      ((α : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) * peterssonInnerCosets f g := by
  rw [peterssonInnerCosets_eq_peterssonInner, peterssonInnerCosets_eq_peterssonInner, hF, hG,
    UpperHalfPlane.peterssonInner_slash_slash_of_det_pos k hdet,
    UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain k f g
      (isFundamentalDomain_smul_of_inv_conjAct_eq hα
        (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ))
      (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ')]

/-! ### The diamond operators are unitary -/

variable {N : ℕ} [NeZero N]

/-- *The diamond operators are Petersson-unitary*:
$`\langle\!\langle \langle d\rangle f, \langle d\rangle g \rangle\!\rangle = \langle\!\langle f, g \rangle\!\rangle`.
The operator $`\langle d\rangle` is slashing by a representative of {lean}`d` in $`\Gamma_0(N)`, and
$`\Gamma_0(N)` normalises $`\Gamma_1(N)`, hence also $`\Gamma_1(N) \cdot \{\pm I\}`. -/
@[simp]
theorem peterssonInnerCosets_diamondOpCusp (k : ℤ) (d : (ZMod N)ˣ)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (diamondOpCusp k d f) (diamondOpCusp k d g) =
      peterssonInnerCosets f g := by
  obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  have hnorm : (γ : SL(2, ℤ)) ∈ Subgroup.normalizer ((Gamma1 N).withCenter : Set SL(2, ℤ)) := by
    rw [Subgroup.withCenter_def]
    exact Subgroup.normalizer_le_normalizer_sup_normal (Gamma0_le_normalizer_Gamma1 N γ.property)
  exact peterssonInnerCosets_slash hnorm
    (coe_diamondOpCusp k d γ hγ f) (coe_diamondOpCusp k d γ hγ g)

/-- *The Petersson-orthogonal complement of a diamond-stable subspace is diamond-stable.* Unitarity
alone would not suffice: what is used is that the diamonds form a _group_, so a stable subspace
{lean}`V` is carried _onto_ itself by $`\langle d\rangle`, and every $`g \in V` is
$`\langle d\rangle` of the element $`\langle d^{-1}\rangle g` of {lean}`V`. -/
theorem diamondOpCusp_mem_peterssonOrthogonal {k : ℤ}
    {V : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hV : ∀ u : (ZMod N)ˣ, ∀ f ∈ V, diamondOpCusp k u f ∈ V) (d : (ZMod N)ˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ peterssonOrthogonal V) :
    diamondOpCusp k d f ∈ peterssonOrthogonal V := by
  refine mem_peterssonOrthogonal_iff.mpr fun g hg ↦ ?_
  have hgd : diamondOpCusp k d (diamondOpCusp k d⁻¹ g) = g := by
    rw [← LinearMap.comp_apply, ← diamondOpCusp_mul, mul_inv_cancel, diamondOpCusp_one,
      LinearMap.id_apply]
  rw [← hgd, peterssonInnerCosets_diamondOpCusp k d (diamondOpCusp k d⁻¹ g) f]
  exact mem_peterssonOrthogonal_iff.mp hf _ (hV d⁻¹ g hg)

/-! ### Distinct nebentypus characters are orthogonal -/

/-- *Cusp forms with distinct nebentypus characters are Petersson-orthogonal.* The diamond operators
are unitary and act on the two forms by the scalars $`\chi(d)` and $`\psi(d)`, so the pairing is
multiplied by $`\operatorname{conj}(\chi(d)) \cdot \psi(d)`; at a $`d` where the characters differ
this scalar is not $`1`, the values being unimodular. Hence the nebentypus decomposition of
$`S_k(\Gamma_1(N))` is an orthogonal decomposition. -/
theorem peterssonInnerCosets_eq_zero_of_mem_cuspFormCharSpace_of_ne {k : ℤ}
    {χ ψ : (ZMod N)ˣ →* ℂˣ} (hne : χ ≠ ψ)
    {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (hg : g ∈ cuspFormCharSpace k ψ) : peterssonInnerCosets f g = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, χ d ≠ ψ d := by
    by_contra hcon
    exact hne (MonoidHom.ext fun d ↦ not_not.mp fun h ↦ hcon ⟨d, h⟩)
  -- the value `χ d` is unimodular — it has finite order, `(ZMod N)ˣ` being finite — so
  -- `conj (χ d) * ψ d = 1` would force `χ d = ψ d`
  have hnorm : ‖(χ d : ℂ)‖ = 1 :=
    (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite d)).norm_eq_one
  have hunit : conj (χ d : ℂ) * (χ d : ℂ) = 1 := by
    rw [RCLike.conj_mul, hnorm]
    norm_num
  have hscal : conj (χ d : ℂ) * (ψ d : ℂ) ≠ 1 := fun h ↦ hd <| Units.ext <| by
    have h2 : (χ d : ℂ) * (conj (χ d : ℂ) * (ψ d : ℂ)) = (χ d : ℂ) * 1 := by rw [h]
    rwa [← mul_assoc, mul_comm (χ d : ℂ) (conj (χ d : ℂ)), hunit, one_mul, mul_one, eq_comm] at h2
  have key : peterssonInnerCosets f g =
      conj (χ d : ℂ) * (ψ d : ℂ) * peterssonInnerCosets f g := by
    conv_lhs => rw [← peterssonInnerCosets_diamondOpCusp k d f g]
    rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf,
      diamondOpCusp_apply_of_mem_cuspFormCharSpace k ψ d hg,
      peterssonInnerCosets_smul_left, peterssonInnerCosets_smul_right, ← mul_assoc]
  have hfactor : (1 - conj (χ d : ℂ) * (ψ d : ℂ)) * peterssonInnerCosets f g = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.mp hfactor with h | h
  · exact absurd (sub_eq_zero.mp h).symm hscal
  · exact h

/-- *The nebentypus decomposition of $`S_k(\Gamma_1(N))` is orthogonal*: distinct nebentypus spaces
are Petersson-orthogonal, the submodule form of
{name}`peterssonInnerCosets_eq_zero_of_mem_cuspFormCharSpace_of_ne`. -/
theorem cuspFormCharSpace_le_peterssonOrthogonal_of_ne {k : ℤ} {χ ψ : (ZMod N)ˣ →* ℂˣ}
    (hne : χ ≠ ψ) :
    cuspFormCharSpace k ψ ≤ peterssonOrthogonal (cuspFormCharSpace (N := N) k χ) := fun _ hg ↦
  mem_peterssonOrthogonal_iff.mpr fun _ hf ↦
    peterssonInnerCosets_eq_zero_of_mem_cuspFormCharSpace_of_ne hne hf hg

end CuspForm

end TauCeti
