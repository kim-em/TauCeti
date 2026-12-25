/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar.PiIntegralAdeles
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Data.Set.Image
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Restriction
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite multiplier of Weil data

Let $`E` be a CM field with Weil data $`(j, \alpha, \upsilon)` and let
$`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}` be the Hecke character of the Weil data
({name}`TauCeti.WeilData.adelicChar`). On a finite idele $`x`, read as the idele with finite part
$`x` and infinite part $`1`, it is $`\chi_{\mathbb{A}}(x) = \upsilon(x) [x]^{1/2}`, where
$`[x] = |x|^{-1}` is the generalised index; it is trivial on the integral units $`\hat{O}^\times`.

The *finite multiplier* of $`g \in \operatorname{GL}_n(\mathbb{A}_f)` is
$`\Delta_f(g) = \chi_{\mathbb{A}}(\det u)` for a saturating matrix $`u` of $`g`, that is, for a
basis $`u` of $`\hat{O}^n \cap g^{-1}\hat{O}^n`: the image under $`\chi_{\mathbb{A}}` of the
multiplier {name (full := NumberField.FiniteAdeleRing.glMultiplier)}`glMultiplier` of $`g`,
a class in $`\mathbb{A}_f^\times / \hat{O}^\times`. It satisfies
$`\Delta_f(g^{-1}) = \chi_{\mathbb{A}}(\det g) \Delta_f(g)` and
$`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]`; conjugating the entries of $`g`,
or replacing $`g` by its conjugate transpose $`g^*`, conjugates $`\Delta_f(g)`. For $`k`,
$`k' \in \operatorname{GL}_n(\hat{O})` and $`d` diagonal,
$`\Delta_f(k d k') = \prod_i \chi_{\mathbb{A}}(\delta_i)` with
$`\delta_i \hat{O} = \hat{O} \cap d_i^{-1} \hat{O}`, and $`\Delta_f` is invariant under reindexing,
multiplicative on block-diagonal matrices and on products of matrices that are $`1` along
complementary idempotents of $`\mathbb{A}_f`.

On the finite unitary group $`G_f` ({name}`TauCeti.finiteAdelicUnitaryGroup`), where
$`g^{-1} = g^*`:

* $`\Delta_f(g^{-1}) = \operatorname{conj}(\Delta_f(g))`;
* $`\Delta_f(g) = 1` for $`g` in the integral subgroup $`K_0`;
* $`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]`;
* $`\upsilon(\det g) \Delta_f(g) = \operatorname{conj}(\Delta_f(g))`;
* if $`S` is disjoint from its conjugate $`\operatorname{conj}(S)` and $`g` is $`1` outside
  $`S \cup \operatorname{conj}(S)`, then
  $`\Delta_f(g) = |\Delta_f(a)|^2 \operatorname{conj}(\chi_{\mathbb{A}}(\det a))`, where
  $`a \in \operatorname{GL}_n(\mathbb{A}_f)` is $`g` at the places of $`S` and $`1` elsewhere.

In the construction of the Weil representation of $`G_f` on the space of data, the lattice vacuum
$`v_f`, the indicator of $`\hat{O}^n`, is moved by $`g \in G_f` to a multiple of the indicator of
$`g \hat{O}^n`, and $`\Delta_f(g)` is the scalar that normalises this multiple. The scalars of the
resulting operators $`\omega(g)\omega(h) = c(g, h) \omega(gh)` differ from
$`\Delta_f(g)\Delta_f(h)/\Delta_f(gh)` by the finite cocycle, which is a Gauss sum over
$`\hat{O}^n / (\hat{O}^n \cap g^{-1}\hat{O}^n)`; the formula
$`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]` is what makes the operators
unitary and the cocycle of modulus one, and the laws above compute it on $`K_0` and on elements
supported at a set of places.

## Main definitions

* {forward}`TauCeti.WeilData.finMultiplier`: the finite multiplier $`\Delta_f(g)` of
  $`g \in \operatorname{GL}_n(\mathbb{A}_f)`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.IsSaturating.finMultiplier_eq`:
  $`\Delta_f(g) = \chi_{\mathbb{A}}(\det u)` for every saturating matrix $`u` of $`g`.
* {forward}`TauCeti.WeilData.finMultiplier_ne_zero`: $`\Delta_f(g) \ne 0`.
* {forward}`TauCeti.WeilData.isLocallyConstant_finMultiplier`: $`\Delta_f` is locally constant.
* {forward}`TauCeti.WeilData.finMultiplier_integralGL_mul_mul_integralGL`,
  {forward}`TauCeti.WeilData.finMultiplier_mul_mul_of_mem`: $`\Delta_f(k g k') = \Delta_f(g)` for
  $`k`, $`k'` in $`\operatorname{GL}_n(\hat{O})`, and in particular in $`K_0`.
* {forward}`TauCeti.WeilData.finMultiplier_inv`, {forward}`TauCeti.WeilData.norm_finMultiplier_sq`,
  {forward}`TauCeti.WeilData.finMultiplier_transpose`,
  {forward}`TauCeti.WeilData.finMultiplier_map_star`,
  {forward}`TauCeti.WeilData.finMultiplier_star`,
  {forward}`TauCeti.WeilData.finMultiplier_integralGL_mul_diagGL_mul_integralGL`,
  {forward}`TauCeti.WeilData.finMultiplier_reindexGL`,
  {forward}`TauCeti.WeilData.finMultiplier_fromBlocksGL`,
  {forward}`TauCeti.WeilData.finMultiplier_cutGL_mul_cutGL_one_sub`: the laws on
  $`\operatorname{GL}_n(\mathbb{A}_f)`.
* {forward}`TauCeti.WeilData.measureReal_setOf_mem_piIntegralAdeles_and_smul_mem`:
  $`\hat{O}^n \cap g^{-1}\hat{O}^n` has volume $`|\Delta_f(g)|^{-2}` for the Haar measure giving
  $`\hat{O}^n` mass one.
* {forward}`TauCeti.WeilData.finMultiplier_inv_of_mem`,
  {forward}`TauCeti.WeilData.finMultiplier_coe_inv`,
  {forward}`TauCeti.WeilData.finMultiplier_eq_one_of_mem`,
  {forward}`TauCeti.WeilData.norm_finMultiplier_sq_eq_relIndexLattice`,
  {forward}`TauCeti.WeilData.finitePart_upsilon_det_mul_finMultiplier`,
  {forward}`TauCeti.WeilData.finMultiplier_mul_of_mem_supportedOn_compl`,
  {forward}`TauCeti.WeilData.finMultiplier_eq_of_mem_supportedOn`: the laws on $`G_f`.
* {forward}`TauCeti.WeilData.finMultiplier_div_nonneg_of_mem_supportedOn`: for $`S` disjoint from
  $`\operatorname{conj}(S)` and $`a`, $`s` supported on $`S \cup \operatorname{conj}(S)`,
  $`\Delta_f(a) / \Delta_f(a s) / \Delta_f(s^{-1})` is a nonnegative real.
* {forward}`TauCeti.WeilData.finitePart_adelicChar_unitsOfAdicCompletion_eq_neg`: at a place
  $`w = \operatorname{conj}(w)` whose residue field has $`r^2` elements, $`\chi_{\mathbb{A}}` is
  $`-r` at a uniformizer of $`E_w`.
* {forward}`TauCeti.WeilData.exists_finitePart_adelicChar_eq_neg_pow`,
  {forward}`TauCeti.WeilData.exists_finMultiplier_eq_neg_pow`: at such a place, $`\chi_{\mathbb{A}}`
  of a finite idele that is integral at $`w` and $`1` elsewhere, and $`\Delta_f(g)` for $`g \in G_f`
  supported on $`\{w\}`, are powers of $`-r`.

## Attribution

Ported from New.finMultiplier, New.finMultiplier\_inv, New.finMultiplier\_eq\_one\_of\_mem,
New.norm\_finMultiplier\_sq, New.upsilon\_mul\_finMultiplier,
New.finMultiplier\_eq\_of\_supportedOn, New.glMultiplier\_inv, New.glMultiplier\_star,
New.glMultiplier\_map\_star, New.glMultiplier\_transposeGL and New.glMultiplier\_star\_inv\_mul (the
last two steps of the support formula) in
[src/Lib/Weil/Construction/FiniteMultiplier.lean][FiniteMultiplier] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the multiplier is a complex number computed through
elementary divisors place by place; here it is the image under $`\chi_{\mathbb{A}}` of the
multiplier {name (full := NumberField.FiniteAdeleRing.glMultiplier)}`glMultiplier` of $`g`,
a class in $`\mathbb{A}_f^\times / \hat{O}^\times`, the invariance under transposition comes from
comparing the bases of
$`\hat{O}^n \cap g^T \hat{O}^n` and $`\hat{O}^n + g^T \hat{O}^n`, and the support formula from
cutting along the indicators of $`S` and $`\operatorname{conj}(S)`.

{forward (full := TauCeti.WeilData.finMultiplier_div_nonneg_of_mem_supportedOn)}`finMultiplier_div_nonneg_of_mem_supportedOn`
and
{forward (full := TauCeti.WeilData.exists_finMultiplier_eq_neg_pow)}`exists_finMultiplier_eq_neg_pow`
are ported from New.stdLattice.finMultiplier\_div\_nonneg\_of\_isSplit and
New.stdLattice.exists\_finMultiplier\_eq\_neg\_pow in
[src/Lib/Weil/Construction/FiniteCocycle.lean][FiniteCocycle] of the same repository and commit. The
first, stated there for one split place, follows from the support formula for any $`S` disjoint from
$`\operatorname{conj}(S)`. For the second, the source evaluates its multiplier at a uniformizer
place by place; here the cut along $`w` of a saturating matrix of $`g` is saturating for $`g`, so
$`\Delta_f(g) = \chi_{\mathbb{A}}(\delta)` for a finite idele $`\delta` concentrated at $`w`, and
$`\chi_{\mathbb{A}}` is $`-r` at a uniformizer of $`E_w` by
{name (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finiteComponent_apply_eq_neg_one)}`HeckeCharacter.IsSplitting.finiteComponent_apply_eq_neg_one`.

{forward (full := TauCeti.WeilData.finMultiplier_mul_of_mem_supportedOn_compl)}`finMultiplier_mul_of_mem_supportedOn_compl`
is the step h\_mul of New.stdLattice.mem\_cocycleRadical in
[src/Lib/Weil/Construction/FiniteCocycle.lean][FiniteCocycle] of the same repository and commit,
proved there through New.glMultiplier\_mul\_of\_map\_evalAt\_eq\_one; here it follows from
{forward (full := TauCeti.WeilData.finMultiplier_cutGL_mul_cutGL_one_sub)}`finMultiplier_cutGL_mul_cutGL_one_sub`.

[FiniteMultiplier]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteMultiplier.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[FiniteCocycle]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteCocycle.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.FiniteAdeleRing
open NumberField.IsCMField Matrix Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing ComplexConjugate AdeleGaloisAction

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### The finite multiplier on $`\operatorname{GL}_n(\mathbb{A}_f)` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The *finite multiplier* $`\Delta_f(g) = \chi_{\mathbb{A}}(\det u)` of
$`g \in \operatorname{GL}_n(\mathbb{A}_f)`, for a saturating matrix $`u` of {lean}`g`, that is, a
basis of $`\hat{O}^n \cap g^{-1}\hat{O}^n`: the image of the multiplier
{name (full := NumberField.FiniteAdeleRing.glMultiplier)}`glMultiplier` of $`g`, a class in
$`\mathbb{A}_f^\times / \hat{O}^\times`, under
$`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}`. -/
def finMultiplier (g : GL n 𝔸ᶠ[E]) : ℂ :=
  QuotientGroup.lift _ W.adelicChar.finitePart.toMonoidHom
    W.integralUnits_le_ker_finitePart_adelicChar (glMultiplier g)

variable {W} in
/-- $`\Delta_f(g) = \chi_{\mathbb{A}}(\det u)` for every saturating matrix {lean}`u` of {lean}`g`.
-/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.finMultiplier_eq {g u : GL n 𝔸ᶠ[E]}
    (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    W.finMultiplier g = W.adelicChar.finitePart (det u) := by
  rw [finMultiplier, h.lift_glMultiplier, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

/-- The finite multiplier does not vanish: it is the value of a unit of $`\mathbb{C}`. -/
theorem finMultiplier_ne_zero (g : GL n 𝔸ᶠ[E]) : W.finMultiplier g ≠ 0 :=
  Units.ne_zero _

/-- $`\Delta_f(1) = 1`. -/
@[simp]
theorem finMultiplier_one : W.finMultiplier (1 : GL n 𝔸ᶠ[E]) = 1 := by
  rw [finMultiplier, glMultiplier_eq_one_of_mem (by rw [Units.val_one]; exact one_mem _), map_one,
    Units.val_one]

/-- *Bi-invariance.* $`\Delta_f(k g k') = \Delta_f(g)` for {lean}`k`,
$`k' \in \operatorname{GL}_n(\hat{O})`. -/
theorem finMultiplier_integralGL_mul_mul_integralGL (k k' : GL n (integralAdeles (𝓞 E) E))
    (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (integralGL E n k * g * integralGL E n k') = W.finMultiplier g := by
  simp only [finMultiplier, integralGL_def, glMultiplier_map_mul_mul_map]

/-- *Local constancy.* $`\Delta_f` is locally constant on $`\operatorname{GL}_n(\mathbb{A}_f)`: by
bi-invariance it is constant on each coset $`g \operatorname{GL}_n(\hat{O})`, which is open. -/
theorem isLocallyConstant_finMultiplier : IsLocallyConstant (W.finMultiplier (n := n)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_
  have hU : IsOpen ((integralGL E n (R := 𝓞 E)).range : Set (GL n 𝔸ᶠ[E])) := by
    rw [MonoidHom.coe_range]
    exact (isOpenEmbedding_integralGL E n).isOpen_range
  filter_upwards [(hU.leftCoset g).mem_nhds (mem_own_leftCoset _ g)] with h hh
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hh
  simpa using W.finMultiplier_integralGL_mul_mul_integralGL 1 k g

/-- *The finite multiplier of the inverse.*
$`\Delta_f(g^{-1}) = \chi_{\mathbb{A}}(\det g) \Delta_f(g)`. -/
theorem finMultiplier_inv (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier g⁻¹ = W.adelicChar.finitePart (det g) * W.finMultiplier g := by
  simp only [finMultiplier, glMultiplier_inv, map_mul, Units.val_mul, QuotientGroup.lift_mk,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- *The modulus of the finite multiplier.*
$`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]`. -/
theorem norm_finMultiplier_sq (g : GL n 𝔸ᶠ[E]) :
    ‖W.finMultiplier g‖ ^ 2 = ((piIntegralAdeles (𝓞 E) E n).comap
      (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [hu.finMultiplier_eq, norm_finitePart_adelicChar_sq, hu.genIndex_det_eq_relIndex_comap,
    Rat.cast_natCast]

/-- *The volume of $`\hat{O}^n \cap g^{-1}\hat{O}^n`.* For the Haar measure $`\lambda` on
$`\mathbb{A}_f^n` giving $`\hat{O}^n` mass one, the integral vectors $`x` with $`g x` integral have
volume $`|\Delta_f(g)|^{-2}`. -/
theorem measureReal_setOf_mem_piIntegralAdeles_and_smul_mem (g : GL n 𝔸ᶠ[E]) :
    (finiteVectorMeasure (𝓞 E) E n).real
        {x | x ∈ piIntegralAdeles (𝓞 E) E n ∧ g • x ∈ piIntegralAdeles (𝓞 E) E n} =
      (‖W.finMultiplier g‖ ^ 2)⁻¹ := by
  set O := piIntegralAdeles (𝓞 E) E n
  set H := O.comap (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom
  -- The set is `H ∩ Ôⁿ` for the open subgroup `H = g⁻¹Ôⁿ`, and `Ôⁿ` is compact of mass one.
  have hset : {x | x ∈ O ∧ g • x ∈ O} = ((H ⊓ O : AddSubgroup (n → 𝔸ᶠ[E])) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubgroup.mem_inf, H, O,
      mem_comap_piIntegralAdeles, mem_piIntegralAdeles, Units.smul_def, Matrix.smul_eq_mulVec]
    exact and_comm
  have hH : IsOpen (H : Set (n → 𝔸ᶠ[E])) := by
    rw [AddSubgroup.coe_comap]
    exact (isOpen_piIntegralAdeles (𝓞 E) E n).preimage
      (continuous_const.matrix_mulVec continuous_id)
  have hO : IsCompact (O : Set (n → 𝔸ᶠ[E])) :=
    (coe_piIntegralAdeles (𝓞 E) E n).symm ▸ isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  rw [hset, MeasureTheory.measureReal_def, AddSubgroup.measure_inf_eq_inv_relIndex hO hH _
    (finiteVectorMeasure_piIntegralAdeles _ E n), ENNReal.toReal_inv, ENNReal.toReal_natCast,
    W.norm_finMultiplier_sq]

/-- *The finite multiplier of the transpose.* $`\Delta_f(g^T) = \Delta_f(g)`. -/
@[simp]
theorem finMultiplier_transpose (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (transposeMulEquiv n g).unop = W.finMultiplier g := by
  simp only [finMultiplier, glMultiplier_transpose]

/-- Conjugating the entries of {lean}`g` conjugates the finite multiplier. -/
@[simp]
theorem finMultiplier_map_star (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (map (starRingEnd 𝔸ᶠ[E]) g) = conj (W.finMultiplier g) := by
  rw [finMultiplier, finMultiplier, glMultiplier_map fun x hx ↦ star_mem_integralAdeles_iff.2 hx]
  induction glMultiplier g using QuotientGroup.induction_on with
  | H x =>
    rw [QuotientGroup.map_mk, QuotientGroup.lift_mk, QuotientGroup.lift_mk]
    exact W.finitePart_adelicChar_star x

/-- *The finite multiplier of the conjugate transpose.*
$`\Delta_f(g^*) = \operatorname{conj}(\Delta_f(g))`. -/
@[simp]
theorem finMultiplier_star (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (star g) = conj (W.finMultiplier g) := by
  -- `g*` is the transpose of the entrywise conjugate of `g`.
  have h_conj : (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]) = starRingEnd 𝔸ᶠ[E] :=
    RingHom.ext fun a ↦ (finiteAdeleConj_apply a).trans (starRingEnd_apply a).symm
  have h : star g = (transposeMulEquiv n (map (starRingEnd 𝔸ᶠ[E]) g)).unop := Units.ext <| by
    rw [Units.coe_star, star_eq_transpose_map_finiteAdeleConj, coe_unop_transposeMulEquiv,
      val_map_apply, h_conj]
  rw [h, finMultiplier_transpose, finMultiplier_map_star]

/-- *The finite multiplier through elementary divisors.* For {lean}`k`,
$`k' \in \operatorname{GL}_n(\hat{O})` and a diagonal matrix {lean}`d`,
$`\Delta_f(k d k') = \prod_i \chi_{\mathbb{A}}(\delta_i)` whenever
$`\delta_i \hat{O} = \hat{O} \cap d_i^{-1} \hat{O}` for every $`i`.
-/
theorem finMultiplier_integralGL_mul_diagGL_mul_integralGL
    (k k' : GL n (integralAdeles (𝓞 E) E))
    {d δ : n → 𝔸ᶠ[E]ˣ}
    (hδ : ∀ i, Submodule.span (integralAdeles (𝓞 E) E) {(δ i : 𝔸ᶠ[E])} =
      Submodule.span (integralAdeles (𝓞 E) E) {1} ⊓
        Submodule.span (integralAdeles (𝓞 E) E) {(((d i)⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E])}) :
    W.finMultiplier (integralGL E n k * GeneralLinearGroup.diagonal d * integralGL E n k') =
        ∏ i, (W.adelicChar.finitePart (δ i) : ℂ) := by
  simp only [finMultiplier, integralGL_def, glMultiplier_map_mul_diagGL_mul_map k k' hδ, map_prod,
    Units.coe_prod, QuotientGroup.lift_mk, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

/-- *Multiplicativity on block-diagonal matrices.* -/
theorem finMultiplier_fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] (g₁ : GL n 𝔸ᶠ[E])
    (g₂ : GL m 𝔸ᶠ[E]) :
    W.finMultiplier (TauCeti.fromBlocksGL (g₁, g₂)) = W.finMultiplier g₁ * W.finMultiplier g₂ := by
  simp only [finMultiplier, glMultiplier_fromBlocksGL, map_mul, Units.val_mul]

/-- *Invariance under reindexing.* -/
@[simp]
theorem finMultiplier_reindexGL {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (g : GL n 𝔸ᶠ[E]) : W.finMultiplier (e.reindexGL 𝔸ᶠ[E] g) = W.finMultiplier g := by
  simp only [finMultiplier, glMultiplier_reindexGL]

/-! ### The finite multiplier on the finite unitary group -/

/-- $`\Delta_f(g^{-1}) = \operatorname{conj}(\Delta_f(g))` for $`g \in G_f`. -/
theorem finMultiplier_inv_of_mem {g : GL n 𝔸ᶠ[E]} (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    W.finMultiplier g⁻¹ = conj (W.finMultiplier g) := by
  rw [inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem hg), finMultiplier_star]

/-- $`\Delta_f(g^{-1}) = \operatorname{conj}(\Delta_f(g))` for $`g \in G_f`, stated for the inverse
of the matrix of {lean}`g`, the {tactic}`simp` normal form of the inverse in $`G_f`. -/
@[simp]
theorem finMultiplier_coe_inv (g : finiteAdelicUnitaryGroup E n) :
    W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹ = conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])) :=
  W.finMultiplier_inv_of_mem g.property

/-- $`\Delta_f(g) = 1` for {lean}`g` in the integral subgroup
$`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})`. -/
theorem finMultiplier_eq_one_of_mem {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) : W.finMultiplier (g : GL n 𝔸ᶠ[E]) = 1 := by
  rw [finMultiplier, glMultiplier_eq_one_of_mem
    (Subalgebra.mem_matrix.2 (mem_integralAdelicUnitaryGroup_iff.1 hg)), map_one, Units.val_one]

/-- *Bi-invariance under $`K_0`.* $`\Delta_f(k g k') = \Delta_f(g)` for {lean}`k`, {lean}`k'` in the
integral subgroup $`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})`. -/
theorem finMultiplier_mul_mul_of_mem {k k' : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) (hk' : k' ∈ integralAdelicUnitaryGroup E n)
    (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier ((k : GL n 𝔸ᶠ[E]) * g * (k' : GL n 𝔸ᶠ[E])) = W.finMultiplier g := by
  obtain ⟨k₀, hk₀⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk
  obtain ⟨k₀', hk₀'⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk'
  rw [← hk₀, ← hk₀', finMultiplier_integralGL_mul_mul_integralGL]

/-- $`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]` for $`g \in G_f`. -/
theorem norm_finMultiplier_sq_eq_relIndexLattice (g : finiteAdelicUnitaryGroup E n) :
    ‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 = finiteAdelicUnitaryGroup.relIndexLattice g := by
  rw [norm_finMultiplier_sq, finiteAdelicUnitaryGroup.relIndexLattice_def]

/-- $`\upsilon(\det g) \Delta_f(g) = \operatorname{conj}(\Delta_f(g))` for $`g \in G_f`, where
{lean}`det g` is read as the idele with infinite part $`1`. -/
theorem finitePart_upsilon_det_mul_finMultiplier {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    (W.υ.finitePart (det g) : ℂ) * W.finMultiplier g = conj (W.finMultiplier g) := by
  -- `|det g| = 1`, as `det g` has relative norm one over the maximal real subfield.
  have h_norm : ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E (det g)) = 1 := by
    rw [← ideleNorm_ideleNormMap (K := maximalRealSubfield E),
      ← finiteAdelicUnitaryGroup.coe_detNormOne (g := ⟨g, hg⟩)]
    exact (congrArg ideleNorm (finiteAdelicUnitaryGroup.detNormOne E n ⟨g, hg⟩).property).trans
      (map_one _)
  -- Hence `[det g] = |det g|⁻¹ = 1`.
  have h_index : (genIndex E (det g : 𝔸ᶠ[E]) : ℝ) = 1 := by
    rw [genIndex_units_eq_inv_norm, ← coe_ideleNorm_ofFiniteIdele, h_norm, Units.val_one,
      NNReal.coe_one, inv_one]
  rw [← finMultiplier_inv_of_mem W hg, finMultiplier_inv, finitePart_adelicChar_apply, h_index,
    Real.one_rpow, Complex.ofReal_one, mul_one]

/-- *Multiplicativity along complementary idempotents.* For an idempotent {lean}`e` of
$`\mathbb{A}_f`, the finite multiplier of $`a b`, where $`a` is {lean}`g₁` along {lean}`e` and $`1`
along $`1 - e` and $`b` is $`1` along {lean}`e` and {lean}`g₂` along $`1 - e`, is
$`\Delta_f(a) \Delta_f(b)`. -/
theorem finMultiplier_cutGL_mul_cutGL_one_sub {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e)
    (g₁ g₂ : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (he.cutGL g₁ * he.one_sub.cutGL g₂) =
      W.finMultiplier (he.cutGL g₁) * W.finMultiplier (he.one_sub.cutGL g₂) := by
  simp only [finMultiplier, glMultiplier_cutGL_mul_cutGL_one_sub, map_mul, Units.val_mul]

/-- *Multiplicativity along complementary supports.* Let {lean}`S` be a set of finite places. For
$`x \in G_f` supported on {lean}`S` and $`y \in G_f` supported on the complement of {lean}`S`,
$`\Delta_f(x y) = \Delta_f(x) \Delta_f(y)`. -/
theorem finMultiplier_mul_of_mem_supportedOn_compl {S : Set (HeightOneSpectrum (𝓞 E))}
    {x y : finiteAdelicUnitaryGroup E n}
    (hx : x ∈ finiteAdelicUnitaryGroup.supportedOn E n S)
    (hy : y ∈ finiteAdelicUnitaryGroup.supportedOn E n Sᶜ) :
    W.finMultiplier ((x : GL n 𝔸ᶠ[E]) * (y : GL n 𝔸ᶠ[E])) =
      W.finMultiplier (x : GL n 𝔸ᶠ[E]) * W.finMultiplier (y : GL n 𝔸ᶠ[E]) := by
  have h := W.finMultiplier_cutGL_mul_cutGL_one_sub (isIdempotentElem_indicatorOne S)
    (x : GL n 𝔸ᶠ[E]) (y : GL n 𝔸ᶠ[E])
  -- `x` and `y` are their own cuts along `e_S` and `1 - e_S = e_{Sᶜ}`
  simpa only [one_sub_indicatorOne,
    finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn hx,
    finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn hy] using h

/-- *The finite multiplier of an element supported on $`S \cup \operatorname{conj}(S)`.* Let
{lean}`S` be a set of finite places disjoint from its conjugate $`\operatorname{conj}(S)`, and let
$`g \in G_f` be $`1` outside $`S \cup \operatorname{conj}(S)`. Then
$`\Delta_f(g) = |\Delta_f(a)|^2 \operatorname{conj}(\chi_{\mathbb{A}}(\det a))`, where
$`a \in \operatorname{GL}_n(\mathbb{A}_f)` is {lean}`g` at the places of {lean}`S` and $`1`
elsewhere. -/
theorem finMultiplier_eq_of_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (HeightOneSpectrum.conjPlace ⁻¹' S)) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)) :
    W.finMultiplier (g : GL n 𝔸ᶠ[E]) =
      ‖W.finMultiplier ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))‖ ^ 2 *
        conj (W.adelicChar.finitePart
          (det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) := by
  have he := isIdempotentElem_indicatorOne (K := E) S
  set e := indicatorOne (K := E) S
  have h_cut {f f' : 𝔸ᶠ[E]} (hf : IsIdempotentElem f) (hf' : IsIdempotentElem f') (h : f = f') :
      hf.cutGL (g : GL n 𝔸ᶠ[E]) = hf'.cutGL g := by
    subst h
    rfl -- the two proofs of idempotence are equal
  -- `g` is its own cut along `S ∪ conj S`, whose indicator is `e + conj e`.
  have hg' := finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn hg
  have h_ee : e * star e = 0 := by
    rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint hS]
  -- The cut `b` of `g` along `1 - e` is `(a⁻¹)*`: both are the cut of `g` along `conj e`.
  have h_star : star ((g : GL n 𝔸ᶠ[E])⁻¹) = g := by
    rw [inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem g.property), star_star]
  have hb : he.one_sub.cutGL (g : GL n 𝔸ᶠ[E]) = star (he.cutGL (g : GL n 𝔸ᶠ[E]))⁻¹ := by
    rw [← map_inv, IsIdempotentElem.star_cutGL, h_star, ← hg', IsIdempotentElem.cutGL_cutGL,
      IsIdempotentElem.cutGL_cutGL]
    refine h_cut _ _ ?_
    rw [indicatorOne_union_of_disjoint hS, ← star_indicatorOne]
    linear_combination -he.eq - he.star.eq - 2 * h_ee
  conv_lhs => rw [← he.cutGL_mul_cutGL_one_sub (g : GL n 𝔸ᶠ[E])]
  rw [finMultiplier_cutGL_mul_cutGL_one_sub, hb, finMultiplier_star, finMultiplier_inv, map_mul,
    ← Complex.mul_conj']
  ring

open scoped ComplexOrder in
/-- *The multipliers on places moved by conjugation.* Let {lean}`S` be a set of finite places
disjoint from its conjugate $`\operatorname{conj}(S)`, and let {lean}`a`, $`s \in G_f` be supported
on $`S \cup \operatorname{conj}(S)`. Then $`\Delta_f(a) / \Delta_f(a s) / \Delta_f(s^{-1})` is a
nonnegative real number. -/
theorem finMultiplier_div_nonneg_of_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (HeightOneSpectrum.conjPlace ⁻¹' S)) {a s : finiteAdelicUnitaryGroup E n}
    (ha : a ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hs : s ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)) :
    0 ≤ W.finMultiplier (a : GL n 𝔸ᶠ[E]) / W.finMultiplier ((a : GL n 𝔸ᶠ[E]) * (s : GL n 𝔸ᶠ[E])) /
      W.finMultiplier (s : GL n 𝔸ᶠ[E])⁻¹ := by
  have he := isIdempotentElem_indicatorOne (K := E) S
  -- the phase `x ↦ conj χ_𝔸(det x)` of the cut along `S` is multiplicative
  set χ : GL n 𝔸ᶠ[E] →* ℂˣ := W.adelicChar.finitePart.toMonoidHom.comp (det.comp he.cutGL)
  have h_eq {x : finiteAdelicUnitaryGroup E n}
      (hx : x ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)) :
      W.finMultiplier (x : GL n 𝔸ᶠ[E]) =
        (‖W.finMultiplier (he.cutGL (x : GL n 𝔸ᶠ[E]))‖ ^ 2 : ℝ) * conj (χ x : ℂ) := by
    rw [W.finMultiplier_eq_of_mem_supportedOn hS hx]
    simp [χ]
  have hmul := h_eq (mul_mem ha hs)
  have hinv := h_eq (inv_mem hs)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, map_mul, map_inv₀] at hmul hinv
  rw [h_eq ha, hmul, hinv]
  -- the phases cancel, leaving a quotient of squared norms
  have key {p₁ p₂ p₃ : ℝ} {z y : ℂ} (h₁ : 0 ≤ p₁) (h₂ : 0 < p₂) (h₃ : 0 < p₃) (hz : z ≠ 0)
      (hy : y ≠ 0) : 0 ≤ (p₁ : ℂ) * z / (p₂ * (z * y)) / (p₃ * y⁻¹) := by
    rw [show (p₁ : ℂ) * z / (p₂ * (z * y)) / (p₃ * y⁻¹) = ((p₁ / (p₂ * p₃) : ℝ) : ℂ) by
      push_cast
      field_simp [h₂.ne', h₃.ne']]
    exact Complex.zero_le_real.2 (div_nonneg h₁ (by positivity))
  exact key (by positivity) (pow_pos (norm_pos_iff.2 (W.finMultiplier_ne_zero _)) 2)
    (pow_pos (norm_pos_iff.2 (W.finMultiplier_ne_zero _)) 2) (by simp) (by simp)

end TauCeti.WeilData

/-! ### The finite multiplier at a place fixed by conjugation -/

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *$`\chi_{\mathbb{A}}` at a uniformizer of a place fixed by conjugation.* Let {lean}`w` be a
finite place fixed by conjugation whose residue field has $`r^2` elements. For a uniformizer
{lean}`ϖ` of $`E_w`, $`\chi_{\mathbb{A}}(\varpi_w) = \upsilon_w(\varpi) [\varpi_w]^{1/2} = -r`,
where $`\varpi_w` is the finite idele that is {lean}`ϖ` at {lean}`w` and $`1` elsewhere. -/
theorem finitePart_adelicChar_unitsOfAdicCompletion_eq_neg {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) {r : ℕ} (hr : Nat.card (𝓞 E ⧸ w.asIdeal) = r ^ 2)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) :
    (W.adelicChar.finitePart (unitsOfAdicCompletion E w ϖ) : ℂ) = -(r : ℂ) := by
  have hυ : (W.υ.finitePart (unitsOfAdicCompletion E w ϖ) : ℂ) = -1 := by
    rw [HeckeCharacter.finitePart_unitsOfAdicCompletion,
      W.isSplitting.finiteComponent_apply_eq_neg_one hw hϖ, Units.val_neg, Units.val_one]
  -- `[ϖ_w] = |ϖ_w|⁻¹` is the norm of `w`, which is `r ^ 2`
  have hidx : (genIndex E (unitsOfAdicCompletion E w ϖ : 𝔸ᶠ[E]) : ℝ) = (r : ℝ) ^ 2 := by
    rw [genIndex_units_eq_inv_norm, ← coe_ideleNorm_ofFiniteIdele,
      ← ofAdicCompletion_eq_ofFiniteIdele, coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one
        w hϖ]
    simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, hr]
  rw [finitePart_adelicChar_apply, hυ, hidx, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg r)]
  norm_num

/-- *$`\chi_{\mathbb{A}}` at a place fixed by conjugation.* Let {lean}`w` be a finite place fixed by
conjugation whose residue field has $`r^2` elements. If a finite idele {lean}`δ` is integral at
{lean}`w` and $`1` at every other place, then $`\chi_{\mathbb{A}}(\delta)` is a power of $`-r`. -/
theorem exists_finitePart_adelicChar_eq_neg_pow {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) {r : ℕ} (hr : Nat.card (𝓞 E ⧸ w.asIdeal) = r ^ 2) {δ : 𝔸ᶠ[E]ˣ}
    (hδw : Valued.v ((δ : 𝔸ᶠ[E]) w) ≤ 1) (hδ : ∀ v ≠ w, (δ : 𝔸ᶠ[E]) v = 1) :
    ∃ k : ℕ, (W.adelicChar.finitePart δ : ℂ) = (-(r : ℂ)) ^ k := by
  -- a uniformizer `ϖ` at `w`, and the finite idele `ϖ_w` concentrated at `w`
  obtain ⟨ϖ, hϖ⟩ := w.exists_unit_valued_eq_exp E (-1)
  -- `δ = ϖ_w ^ k · ν` with `ν ∈ Ô^×`, and `χ_𝔸` is trivial on `Ô^×`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Valued.v ((δ : 𝔸ᶠ[E]) w) = WithZero.exp (-(k : ℤ)) := by
    have h0 : Valued.v ((δ : 𝔸ᶠ[E]) w) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (coe_units_apply_ne_zero δ w)
    refine ⟨(-WithZero.log (Valued.v ((δ : 𝔸ᶠ[E]) w))).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (neg_nonneg.2 ((WithZero.log_le_iff_le_exp h0).2 hδw)), neg_neg,
      WithZero.exp_log h0]
  have hν : δ * (unitsOfAdicCompletion E w (ϖ ^ k))⁻¹ ∈ FiniteAdeleRing.integralUnits (𝓞 E) E := by
    refine FiniteAdeleRing.mem_integralUnits_iff.2 fun v ↦ ?_
    rw [← map_inv, Units.val_mul, FiniteAdeleRing.mul_apply, coe_unitsOfAdicCompletion_apply]
    obtain rfl | hv := eq_or_ne v w
    · simp [ofAdicCompletion_apply_self, hk, hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    · simp [ofAdicCompletion_apply_of_ne E hv, hδ v hv]
  refine ⟨k, ?_⟩
  have := W.integralUnits_le_ker_finitePart_adelicChar hν
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, map_mul, map_inv, map_pow, map_pow,
    mul_inv_eq_one] at this
  rw [← W.finitePart_adelicChar_unitsOfAdicCompletion_eq_neg hw hr hϖ, ← Units.val_pow_eq_pow_val]
  exact congrArg Units.val this

/-- *The finite multiplier at a place fixed by conjugation.* Let {lean}`w` be a finite place fixed
by conjugation whose residue field has $`r^2` elements. For $`g \in G_f` supported on $`\{w\}`, the
finite multiplier $`\Delta_f(g)` is a power of $`-r`. -/
theorem exists_finMultiplier_eq_neg_pow {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w)
    {r : ℕ} (hr : Nat.card (𝓞 E ⧸ w.asIdeal) = r ^ 2) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n {w}) :
    ∃ k : ℕ, W.finMultiplier (g : GL n 𝔸ᶠ[E]) = (-(r : ℂ)) ^ k := by
  have he := isIdempotentElem_indicatorOne (K := E) {w}
  -- `g` is its own cut along `w`, so the cut along `w` of a saturating matrix of `g` is one too
  have hg' : he.cutGL (g : GL n 𝔸ᶠ[E]) = g :=
    finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn hg
  obtain ⟨u, hu⟩ := exists_isSaturating (g : GL n 𝔸ᶠ[E])
  have h_one : IsSaturating (integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]) 1 :=
    isSaturating_one_of_mem (by rw [Units.val_one]; exact one_mem _)
  have hcu := hu.cutGL_mul_cutGL_one_sub he (mem_integralAdeles_of_isIdempotentElem he) h_one
  simp only [map_one, mul_one, hg'] at hcu
  rw [hcu.finMultiplier_eq]
  -- the component at `v` of `det` of the cut is the determinant of the component of the cut
  have h_comp (v : HeightOneSpectrum (𝓞 E)) : ((det (he.cutGL u) : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) v =
      ((proj E v : 𝔸ᶠ[E] →+* v.adicCompletion E).mapMatrix (he.cutGL u).val).det := by
    rw [← RingHom.map_det, val_det_apply]
    simp
  refine W.exists_finitePart_adelicChar_eq_neg_pow hw hr ?_ fun v hv ↦ ?_
  · -- at `w` the cut is `u`, whose entries are integral
    have h_map : (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E).mapMatrix (he.cutGL u).val =
        (w.adicCompletionIntegers E).subtype.mapMatrix
          (Matrix.of fun i j ↦ ⟨(u : Matrix n n 𝔸ᶠ[E]) i j w,
            mem_integralAdeles.1 (Subalgebra.mem_matrix.1 hu.val_mem i j) w⟩) := by
      ext i j
      simp [indicatorOne_apply_of_mem]
    rw [h_comp, h_map, ← RingHom.map_det]
    exact (mem_adicCompletionIntegers (𝓞 E) E w).1 (Subtype.prop _)
  · -- away from `w` the cut is `1`
    have h_map : (proj E v : 𝔸ᶠ[E] →+* v.adicCompletion E).mapMatrix (he.cutGL u).val = 1 := by
      ext i j
      by_cases hij : i = j <;>
        simp [hij, indicatorOne_apply_of_notMem (Set.mem_singleton_iff.not.2 hv),
          indicatorOne_apply_of_mem (Set.mem_compl_singleton_iff.2 hv), Matrix.one_apply]
    rw [h_comp, h_map, det_one]

end TauCeti.WeilData
