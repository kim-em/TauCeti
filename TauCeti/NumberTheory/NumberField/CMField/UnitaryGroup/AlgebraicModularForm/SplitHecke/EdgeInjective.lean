/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The edges of a split Hecke operator are determined at their origin

Let $`V` be a hermitian space with an adelic frame, $`\Gamma_{V,f}` its finite rational points, $`w`
a split place, $`J` a level containing $`K_w` and integral at $`w`, and $`c` a family of
representatives of the classes $`\Gamma_{V,f} \backslash G_f / J` integral at $`w`. The edge
$`(x, b)` has the point $`c(x) \cdot \iota_w(t(b))`; for the parahoric coset systems
$`t(b) = c(x)_w^{-1} \beta_b \eta_j` that point is $`c(x)` with its component at $`w` replaced by
$`\beta_b \eta_j`
({name}`TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric`). Its
*origin* is the class of the point and its *rational part* $`\gamma_{x,b}` a chosen rational point
taking $`c(\operatorname{origin}(x, b))` to the point; the *change of basis at the origin* is the
matrix $`g_{x,b} \in \operatorname{GL}_n(\mathcal{O}_w)` with
$`\gamma_{x,b}^{-1} = g_{x,b} \eta_j^{-1} \beta_b^{-1}` at $`w`
({name}`TauCeti.FramedHermitianSpace.splitEdgeOriginChange`).

If the rational points act freely on $`G_f / J` (only the coset $`c(x) J` of the first edge is
needed), an edge is determined by its origin together with the parahoric coset of the inverse
transpose of its change of basis at the origin
({forward}`TauCeti.FramedHermitianSpace.eq_and_mk_eq_mk_of_splitEdgeOrigin_eq`). Indeed let $`\eta`
be the quotient of the two rational parts and $`\eta_f` its image in $`G_f`. At $`w` it is
$`\beta_b (\eta_j g_{x,b}^{-1} g_{x',b'} \eta_j^{-1}) \beta_{b'}^{-1}`, so the parahoric hypothesis
makes it integral there, while away from $`w` and $`\operatorname{conj}(w)` the element
$`c(x)^{-1} \eta_f c(x')` agrees with an element $`\kappa \in J` formed from the two level parts. So
the corrected element $`c(x)^{-1} \eta_f c(x') \kappa^{-1}` lies in $`K_w \subseteq J`, and hence
$`c(x)^{-1} \eta_f c(x') \in J`. This forces the two classes to agree and then $`\eta = 1`; the
cosets of $`\beta_b` and $`\beta_{b'}` then agree as well.

This is the injectivity that the field
{name (scope := "TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke")}`TauCeti.FrobeniusCycle.EdgeCoordinates.origin_prodMk_inverseTranspose_injective`
of
{name (scope := "TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke")}`TauCeti.FrobeniusCycle.EdgeCoordinates`
asks for, here for the edges of a split Hecke operator. The conclusion is stated for the integral
matrices $`\beta_b`, $`\beta_{b'}` of the two points: for the coset system of
{name (full := TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric)}`splitHeckeOperator_apply_rep_eq_finsum_parahoric`,
where $`\beta_b` represents the coset $`b`, it says that $`b = b'`. The coset system itself depends
on the class, through $`c(x)_w^{-1}`, so the two edges are allowed to use different systems.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.eq_and_mk_eq_mk_of_splitEdgeOrigin_eq`: an edge is
  determined by its origin and the parahoric coset of the inverse transpose of its change of basis
  there.

## Attribution

The statement follows the source's lemma that an edge is determined by its origin and the parahoric
coset of its change of basis in [grh/src/New/UpperBound/Divisibility/HeckeEdges.lean][HeckeEdges]
of grh-lean (revision 72fead1, Copyright 2026 Anthropic, PBC, released under the Apache 2.0
license), and the proof follows that argument in the API of this repository. There the change of
basis at the origin is a field of a bundled structure of edge data and the level is contained in
$`K_0`; here it is {name}`TauCeti.FramedHermitianSpace.splitEdgeOriginChange`, obtained from the
rational part, and only integrality at $`w` is assumed.

[HeckeEdges]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean
-/

public section

open IsDedekindDomain HeckeRing.GLn IsLocalRing Matrix NumberField
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

/-- *Two points with a common factor.* Let the level {lean}`J` contain $`K_w` and be integral at
{lean}`w`. Let $`a \cdot \iota_w(T) = \gamma \cdot y \cdot k` and
$`a' \cdot \iota_w(T') = \gamma' \cdot y \cdot k'` with $`k, k' \in J` and {lean}`a`, {lean}`a'`
integral at {lean}`w`. If $`\gamma \gamma'^{-1}` is integral at {lean}`w`, then
$`a^{-1} \cdot (\gamma \gamma'^{-1}) \cdot a' \in J`. -/
private theorem inv_mul_mul_mem_of_mul_ofSplitPlace_eq
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hJw : J ≤ integralOn E ι {w}) (hJ : sphericalSubgroup E ι w hw ≤ J)
    {γ γ' y a a' k k' : finiteAdelicUnitaryGroup E ι}
    {T T' : GL ι (w.adicCompletion E)} (hk : k ∈ J) (hk' : k' ∈ J)
    (h : a * ofSplitPlace E ι w hw T = γ * y * k)
    (h' : a' * ofSplitPlace E ι w hw T' = γ' * y * k')
    (ha : a ∈ integralOn E ι {w}) (ha' : a' ∈ integralOn E ι {w})
    (hint : proj E ι w γ * (proj E ι w γ')⁻¹ ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) :
    a⁻¹ * (γ * γ'⁻¹) * a' ∈ J := by
  -- With `κ = k⁻¹ k' ∈ J`, the element `a⁻¹ (γ γ'⁻¹) a' κ⁻¹` is `ι_w(T) κ ι_w(T')⁻¹ κ⁻¹`, so it is
  -- supported on `{w, conj w}`; it is integral at `w`, hence lies in `K_w ⊆ J`.
  have hκ : k⁻¹ * k' ∈ J := mul_mem (inv_mem hk) hk'
  have key : a⁻¹ * (γ * γ'⁻¹) * a' * (k⁻¹ * k')⁻¹ = ofSplitPlace E ι w hw T *
      ((k⁻¹ * k') * ((ofSplitPlace E ι w hw T')⁻¹ * (k⁻¹ * k')⁻¹)) := by
    have hγ : γ = a * ofSplitPlace E ι w hw T * k⁻¹ * y⁻¹ := by rw [h]; group
    have hγ' : γ' = a' * ofSplitPlace E ι w hw T' * k'⁻¹ * y⁻¹ := by rw [h']; group
    rw [hγ, hγ']
    group
  suffices hZ : a⁻¹ * (γ * γ'⁻¹) * a' * (k⁻¹ * k')⁻¹ ∈ J from
    inv_mul_cancel_right (a⁻¹ * (γ * γ'⁻¹) * a') (k⁻¹ * k') ▸ mul_mem hZ hκ
  refine hJ (mem_sphericalSubgroup_of_mem_supportedOn hw ?_ ?_)
  · refine mem_supportedOn_iff.mpr fun v hv ↦ ?_
    obtain ⟨hvw, hvw'⟩ : v ≠ w ∧ v ≠ w.conjPlace := by simpa [not_or] using hv
    rw [key]
    simp [proj_ofSplitPlace_of_ne hw hvw hvw']
  · have hsplit : proj E ι w (a⁻¹ * (γ * γ'⁻¹) * a' * (k⁻¹ * k')⁻¹) =
        (proj E ι w a)⁻¹ * (proj E ι w γ * (proj E ι w γ')⁻¹) *
          proj E ι w a' * (proj E ι w (k⁻¹ * k'))⁻¹ := by
      simp only [map_mul, map_inv]
    rw [hsplit]
    exact mul_mem (mul_mem (mul_mem (inv_mem (mem_integralOn_iff.mp ha w rfl)) hint)
      (mem_integralOn_iff.mp ha' w rfl)) (inv_mem (mem_integralOn_iff.mp (hJw hκ) w rfl))

section EdgeInjective

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- *An edge is determined by its origin and its change of basis there.* Let the level {lean}`J`
contain $`K_w` and be integral at {lean}`w`, and let
$`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})` for a uniformizer {lean}`π` at {lean}`w`.
Consider two edges, of classes {lean}`x` and {lean}`x'`, whose points have components $`u \eta_j`
and $`u' \eta_j` at {lean}`w` with {lean}`u`, {lean}`u'` integral, and which have the same origin.
Let the representatives of {lean}`x`, {lean}`x'` and the origin be integral at {lean}`w`, and let
$`\Gamma_{V,f} \cap c(x) J c(x)^{-1}` be trivial. If the inverse transposes of the changes of basis
at the origin ({name}`splitEdgeOriginChange`) of the two edges lie in the same coset of the
two-block parahoric subgroup, then $`x = x'`, and {lean}`u` and {lean}`u'` lie in the same parahoric
coset. -/
theorem eq_and_mk_eq_mk_of_splitEdgeOrigin_eq
    (hJw : J ≤ integralOn E (Fin n) {w}) (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) ϖ = π) {j : ℕ}
    {x x' : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))} {β β' : Type*}
    {t : β → GL (Fin n) (w.adicCompletion E)} {t' : β' → GL (Fin n) (w.adicCompletion E)}
    {b : β} {b' : β'}
    (hcw : c x ∈ integralOn E (Fin n) {w}) (hcw' : c x' ∈ integralOn E (Fin n) {w})
    (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E (Fin n) {w})
    (hfree : mackeySubgroup (c x) J V.finiteRationalPoints = ⊥)
    {u u' : GL (Fin n) (w.adicCompletionIntegers E)}
    (ht : proj E (Fin n) w (c x) * t b =
      GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) u *
        minusculeDiag π n j)
    (ht' : proj E (Fin n) w (c x') * t' b' =
      GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) u' *
        minusculeDiag π n j)
    (horigin : V.splitEdgeOrigin J c hw x t b = V.splitEdgeOrigin J c hw x' t' b')
    (hchange : (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
        (V.splitEdgeOriginChange J c hc hw x t b hco hJw)) :
        GL (Fin n) (w.adicCompletionIntegers E) ⧸
          parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E))) =
      QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
        (V.splitEdgeOriginChange J c hc hw x' t' b' (horigin ▸ hco) hJw))) :
    x = x' ∧ (QuotientGroup.mk u : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E))) =
        QuotientGroup.mk u' := by
  set g := V.splitEdgeOriginChange J c hc hw x t b hco hJw with hg
  set g' := V.splitEdgeOriginChange J c hc hw x' t' b' (horigin ▸ hco) hJw with hg'
  -- At `w` the quotient of the rational parts is `u · (η_j g⁻¹ g' η_j⁻¹) · u'⁻¹`.
  have hquot : proj E (Fin n) w
        (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b)) *
      (proj E (Fin n) w
        (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x' t' b')))⁻¹ =
      GeneralLinearGroup.map (algebraMap _ _) u * (minusculeDiag π n j *
        GeneralLinearGroup.map (algebraMap _ _) (g⁻¹ * g') * (minusculeDiag π n j)⁻¹) *
        (GeneralLinearGroup.map (algebraMap _ _) u')⁻¹ := by
    rw [_root_.map_mul, map_inv, hg, hg', map_splitEdgeOriginChange, map_splitEdgeOriginChange,
      ht, ht']
    group
  have hmid : minusculeDiag π n j *
      GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        (g⁻¹ * g') * (minusculeDiag π n j)⁻¹ ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    (minusculeDiag_mul_map_mul_minusculeDiag_inv_mem_integralGL_iff hϖ hπ j (g⁻¹ * g')).mpr
      (by simpa using QuotientGroup.eq.mp hchange)
  -- The quotient of the rational parts conjugates one representative into the other.
  have hpoint : c x * ofSplitPlace E (Fin n) w hw (t b) =
      V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b) *
        c (V.splitEdgeOrigin J c hw x' t' b') * V.splitEdgeLevelPart J c hc hw x t b := by
    rw [← horigin]
    exact V.rep_mul_ofSplitPlace_eq J c hc hw x t b
  have hY := inv_mul_mul_mem_of_mul_ofSplitPlace_eq hw hJw hJ
    (V.splitEdgeLevelPart J c hc hw x t b).property
    (V.splitEdgeLevelPart J c hc hw x' t' b').property hpoint
    (V.rep_mul_ofSplitPlace_eq J c hc hw x' t' b') hcw hcw'
    (hquot ▸ mul_mem (mul_mem (MonoidHom.mem_range.mpr ⟨u, rfl⟩) hmid)
      (inv_mem (MonoidHom.mem_range.mpr ⟨u', rfl⟩)))
  have hmem : V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b) *
      (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x' t' b'))⁻¹ ∈
      V.finiteRationalPoints := by
    rw [V.finiteRationalPoints_def]
    exact mul_mem (MonoidHom.mem_range.mpr ⟨_, rfl⟩) (inv_mem (MonoidHom.mem_range.mpr ⟨_, rfl⟩))
  have hxx' : x = x' := by
    have h := DoubleCoset.exists_inv_mul_mul_mem_iff.mp ⟨_, hmem, hY⟩
    rwa [hc, hc, eq_comm] at h
  subst hxx'
  -- Freeness makes the quotient of the rational parts trivial.
  have hone : V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b) *
      (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t' b'))⁻¹ = 1 :=
    Subgroup.mem_bot.mp (hfree ▸ mem_mackeySubgroup_iff.mpr ⟨hmem, hY⟩)
  refine ⟨rfl, mk_eq_mk_of_map_mul_conj_mul_inv_eq_one hϖ hπ j (v := g⁻¹ * g') ?_⟩
  rw [← hquot, ← map_inv, ← _root_.map_mul, hone, map_one]

end EdgeInjective

end TauCeti.FramedHermitianSpace
