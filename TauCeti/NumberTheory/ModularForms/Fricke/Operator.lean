/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke slash operator on modular and cusp forms

The Fricke matrix {forward_lean}`W = !![0, -1; N, 0]` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Matrix` normalizes $`\Gamma_1(N)`, by
{name (full := TauCeti.frickeConjSL_mem_Gamma1)}`frickeConjSL_mem_Gamma1` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Conjugation`. Read in {lean}`GL (Fin 2) ℝ` that is
the subgroup identity
{forward (full := TauCeti.Gamma1_map_inv_conjAct_frickeGL_eq)}`Gamma1_map_inv_conjAct_frickeGL_eq`,
and this file packages $`f \mapsto f \mid[k] W` as a $`\mathbb{C}`-linear endomorphism
{forward (full := TauCeti.frickeOperator)}`frickeOperator` of $`M_k(\Gamma_1(N))` and
{forward (full := TauCeti.frickeOperatorCusp)}`frickeOperatorCusp` of $`S_k(\Gamma_1(N))`.

## What this operator is, and what it is not

{forward (full := TauCeti.frickeOperator)}`frickeOperator` is the *raw slash by $`W`*: it carries no
normalizing scalar, and it is therefore *not an involution*. With mathlib's weight-$`k` slash and
$`W^2 = (-N) \cdot 1` ({name (full := TauCeti.frickeGL_sq)}`frickeGL_sq`) it squares to
multiplication by the scalar $`N^{2 \cdot (k - 1)} \cdot (-N)^{-k}`, that is
$`(-1)^k \cdot N^{k - 2}`. That scalar is $`\operatorname{frickeScalar}(N, k)` and the identity is
{name (scope := "TauCeti.NumberTheory.ModularForms.Fricke.Involution")}`TauCeti.frickeGL_sq_slash`,
both in {module -checked}`TauCeti.NumberTheory.ModularForms.Fricke.Involution`; they are not
restated here.

The *normalized* Fricke operator is $`\mathcal{W}_N = (\sqrt{N})^{2 - k} \cdot (\cdot \mid[k] W)`,
which brings that scalar down to $`(-1)^k` and so is an involution in even weight — the weights the
sign theory lives in. Statements about signs, eigenvalues and functional equations are about
$`\mathcal{W}_N`, not about the map defined here. The name
{forward (full := TauCeti.frickeOperator)}`frickeOperator` is AINTLIB's own name for the
un-normalized map that this file ports; a consumer wanting $`\mathcal{W}_N` must supply the
normalization.

## Construction

Both operators are mathlib's {name}`ModularForm.translate`/{name}`CuspForm.translate` — which slash
by an arbitrary $`g` in {lean}`GL (Fin 2) ℝ` and carry holomorphy and the cusp conditions with them
— transported back to level $`\Gamma_1(N)` along
{forward (full := TauCeti.Gamma1_map_inv_conjAct_frickeGL_eq)}`Gamma1_map_inv_conjAct_frickeGL_eq`
with {name}`ModularForm.mcast`. This is the construction
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.diamondOpAux` of
{module}`TauCeti.NumberTheory.ModularForms.DiamondOperators` already uses for conjugation by
$`\Gamma_0(N)`. Nothing about the cusps is proved here.

## $`\mathbb{C}`-linearity

Scalars commute past a slash only on the positive-determinant branch — mathlib's
{name}`ModularForm.smul_slash` otherwise carries the twist $`\sigma A c`, which is complex
conjugation. $`\det W = N > 0`, so {name}`ModularForm.smul_slash_of_det_pos` of
{module}`TauCeti.NumberTheory.ModularForms.Basic` applies and gives {name}`LinearMap.map_smul'` for
both operators.

## The diamond shift

$`W` conjugates a representative $`\sigma \in \Gamma_0(N)` of
$`d \in (\operatorname{ZMod}(N))^\times` into {forward_lean (ns := TauCeti)}`frickeConjGamma0 σ`,
whose diamond label is $`d^{-1}`
({name (full := TauCeti.toHomUnits_gamma0Map_frickeConjGamma0_eq_inv)}`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`).
So $`W` does not commute with the diamond operators; it shifts them,
$`W \circ \langle d\rangle = \langle d^{-1}\rangle \circ W`. Read on a nebentypus space this says
$`W` carries $`M_k(\Gamma_1(N), \chi)` into $`M_k(\Gamma_1(N), \chi^{-1})`, which is what the
character-space transport of the later Fricke rungs is built from.

## Main definitions

* {forward}`TauCeti.frickeOperator`: the un-normalized Fricke slash operator on $`M_k(\Gamma_1(N))`.
* {forward}`TauCeti.frickeOperatorCusp`: the un-normalized Fricke slash operator on
  $`S_k(\Gamma_1(N))`.

## Main results

* {forward}`TauCeti.Gamma1_map_inv_conjAct_frickeGL_eq`: $`W` normalizes the image of $`\Gamma_1(N)`
  in {lean}`GL (Fin 2) ℝ`. This is the group-level content of the construction, and what the later
  rungs (the character-space transport, the $`W_Q` family) consume.
* {forward}`TauCeti.coe_frickeOperator`, {forward}`TauCeti.coe_frickeOperatorCusp`: on underlying
  functions both operators are $`f \mid_k W`.
* {forward}`TauCeti.frickeOperator_coe_cuspForm`: the two operators agree under the coercion
  $`S_k(\Gamma_1(N)) \to M_k(\Gamma_1(N))`.
* {forward}`TauCeti.frickeOperator_diamondOp`, {forward}`TauCeti.frickeOperatorCusp_diamondOpCusp`:
  the *diamond shift* $`W \circ \langle d\rangle = \langle d^{-1}\rangle \circ W`, on modular and on
  cusp forms.
* {forward}`TauCeti.frickeGL_smul_eq_S_smul`: on $`\mathbb{H}`, $`W` acts as
  $`\tau \mapsto -1 / (N \tau)`, the inversion $`S` after the dilation by $`N`.
* {forward}`TauCeti.frickeGL_smul_frickeGL_smul`: on $`\mathbb{H}`, $`W` acts as an involution, as
  $`W^2` is scalar.
* {forward}`TauCeti.coe_frickeGL_smul`: the action of $`W` on $`\mathbb{H}` in coordinates,
  $`\tau \mapsto -1 / (N \tau)`.
* {forward}`TauCeti.frickeGL_smul_smul`: on $`\mathbb{H}`, $`W` carries the action of
  $`\sigma \in \Gamma_0(N)` to that of $`W \sigma W^{-1}`.
* {forward}`TauCeti.frickeOperator_one_apply`: at level one $`W_1` is the inversion $`S`
  ({name}`TauCeti.frickeGL_one`), so the Fricke operator of level one fixes every form.

## Provenance

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Fricke.lean](https://github.com/CBirkbeck/AINTLIB),
commit [340875adfb2][AINTLIB-340875a], Apache-2.0, Chris Birkbeck).

AINTLIB slashes by $`\operatorname{frickeGL}(N)` as an element of {lean}`GL (Fin 2) ℚ` and lets the
coercion to {lean}`GL (Fin 2) ℝ` do the work, so its slash-invariance lemma consumes the
hand-transported identity relating $`W` over $`\mathbb{Q}` and over $`\mathbb{R}`; here $`W` is read
over $`\mathbb{R}` directly, as an instance of the field-parameterized
{name (full := TauCeti.frickeGL_mul_mapGL)}`frickeGL_mul_mapGL`, so no transport lemma appears. For
the same reason AINTLIB's positivity lemma for $`\det W` is
{name (full := TauCeti.val_det_frickeGL_pos)}`val_det_frickeGL_pos` read at $`\mathbb{R}`.

Neither the slash-invariance nor the cusp conditions are ported. AINTLIB builds both operators field
by field, deriving invariance from its own slash-invariance lemma and rebuilding the image cusp by
hand out of {name}`isCusp_SL2Z_iff` before descending along the finite index of $`\Gamma_1(N)` in
$`\operatorname{SL}_2(\mathbb{Z})`. Here the normalizer identity
{forward (full := TauCeti.Gamma1_map_inv_conjAct_frickeGL_eq)}`Gamma1_map_inv_conjAct_frickeGL_eq`
reduces both operators to {name}`ModularForm.translate`/{name}`CuspForm.translate`, which mathlib
proves for an arbitrary real matrix, so neither argument is needed.

AINTLIB proves $`\mathbb{C}`-linearity with its own scalar-slash lemma for positive determinant; the
corresponding TauCeti lemma {name}`ModularForm.smul_slash_of_det_pos` was already on hand, and is
more general (any scalar $`\alpha` acting on $`\mathbb{C}` by an {name}`IsScalarTower`, rather than
$`\mathbb{C}` itself).

The source states the diamond shift through AINTLIB's unit-valued map, the unit-valued refinement of
mathlib's {name}`CongruenceSubgroup.Gamma0Map`, which TauCeti does not define. It is ported here
over the composite {name}`MonoidHom.toHomUnits` of {name}`CongruenceSubgroup.Gamma0Map` at level
$`N` that this repository already uses for the diamond label — the same substitution by which the
source's lemma on the diamond label of the Fricke conjugate became
{name (full := TauCeti.toHomUnits_gamma0Map_frickeConjGamma0_eq_inv)}`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`
in {module}`TauCeti.NumberTheory.ModularForms.Fricke.Conjugation`, and the reason no unit-valued map
definition is needed to state it. AINTLIB evaluates $`\langle d\rangle` on a representative through
its private
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.diamondOp_eq_diamondOpAux`;
the public {name (full := TauCeti.coe_diamondOp)}`coe_diamondOp` does that here, so no auxiliary is
introduced. The cusp-form twin
{forward (full := TauCeti.frickeOperatorCusp_diamondOpCusp)}`frickeOperatorCusp_diamondOpCusp` and
the action lemmas {forward (full := TauCeti.frickeGL_smul_eq_S_smul)}`frickeGL_smul_eq_S_smul`,
{forward (full := TauCeti.coe_frickeGL_smul)}`coe_frickeGL_smul` and
{forward (full := TauCeti.frickeGL_smul_smul)}`frickeGL_smul_smul` have no counterpart in the
source.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.

[AINTLIB-340875a]: https://github.com/CBirkbeck/AINTLIB/tree/340875adfb298c189bc2c86e514981c264d7bbbd
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- *The Fricke matrix acts on $`\mathbb{H}` as $`\tau \mapsto -1 / (N \tau)`*: the inversion $`S`
after the dilation $`\tau \mapsto N \tau` by the positive real {lean}`N`. -/
public theorem frickeGL_smul_eq_S_smul (τ : ℍ) :
    frickeGL ℝ N • τ =
      ModularGroup.S • ((⟨N, Nat.cast_pos.mpr (NeZero.pos N)⟩ : {r : ℝ // 0 < r}) • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos val_det_frickeGL_pos, modular_S_smul]
  simp [num, denom, coe_pos_real_smul, inv_neg, neg_div]

/-- *The Fricke matrix acts on $`\mathbb{H}` as an involution*: $`W^2 = (-N) \cdot 1` is scalar
({name}`frickeGL_sq`), and scalar matrices act trivially. Unlike the slash by $`W`, which squares to
the nonzero scalar $`\operatorname{frickeScalar}(N, k)`, the Möbius action of $`W` squares to the
identity. -/
@[simp]
public theorem frickeGL_smul_frickeGL_smul (τ : ℍ) : frickeGL ℝ N • frickeGL ℝ N • τ = τ := by
  rw [← mul_smul, ← sq, frickeGL_sq, glScalar_smul]

/-- *The Fricke involution of $`\mathbb{H}` in coordinates*: the Fricke matrix
{forward_lean}`!![0, -1; N, 0]` acts as $`\tau \mapsto -1 / (N \tau)`. -/
public theorem coe_frickeGL_smul (τ : ℍ) : ((frickeGL ℝ N • τ : ℍ) : ℂ) = -1 / (N * τ) := by
  rw [coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [num, denom, coe_frickeGL]

/-- The Fricke matrix carries the action of $`\sigma \in \Gamma_0(N)` on $`\mathbb{H}` to that of
$`W \sigma W^{-1}`. -/
public theorem frickeGL_smul_smul (σ : Gamma0 N) (τ : ℍ) :
    frickeGL ℝ N • ((σ : SL(2, ℤ)) • τ) = frickeConjSL σ • frickeGL ℝ N • τ := by
  rw [ModularGroup.sl_moeb, ModularGroup.sl_moeb, smul_smul, smul_smul]
  exact congrArg (· • τ) (frickeGL_mul_mapGL ℝ σ)

/-- *$`W` normalizes $`\Gamma_1(N)` in {lean}`GL (Fin 2) ℝ`*: conjugating the image of
$`\Gamma_1(N)` by the Fricke matrix returns that same subgroup. This is
{name}`frickeConjSL_mem_Gamma1` — that $`W \sigma W^{-1}` stays in $`\Gamma_1(N)` — turned into a
statement about the subgroup itself, which is the form the operators below and the later Fricke
rungs consume.

Both inclusions come from the normalization identities of
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.Fricke.Conjugation`:
{name}`frickeGL_mul_mapGL` moves $`W` rightwards past {name}`σ` and gives $`\supseteq`, and
{name}`mapGL_mul_frickeGL` moves it leftwards and gives $`\subseteq`. The shape matches
{name}`Gamma1_map_inv_conjAct_eq`, the same statement for conjugation by $`\Gamma_0(N)`. -/
public theorem Gamma1_map_inv_conjAct_frickeGL_eq :
    ConjAct.toConjAct (frickeGL ℝ N)⁻¹ • (Gamma1 N).map (mapGL ℝ) = (Gamma1 N).map (mapGL ℝ) := by
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, hτy⟩
    refine ⟨frickeConjSL ⟨τ, Gamma1_le_Gamma0 N hτ⟩, frickeConjSL_mem_Gamma1 τ hτ, ?_⟩
    have h : mapGL ℝ τ * frickeGL ℝ N
        = frickeGL ℝ N * mapGL ℝ (frickeConjSL ⟨τ, Gamma1_le_Gamma0 N hτ⟩) :=
      mapGL_mul_frickeGL ℝ ⟨τ, Gamma1_le_Gamma0 N hτ⟩
    rw [hτy] at h
    refine (mul_left_cancel (a := frickeGL ℝ N) ?_).symm
    rw [← h]
    group
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨frickeConjSL ⟨σ, Gamma1_le_Gamma0 N hσ⟩, frickeConjSL_mem_Gamma1 σ hσ, ?_⟩
    have h : frickeGL ℝ N * mapGL ℝ σ
        = mapGL ℝ (frickeConjSL ⟨σ, Gamma1_le_Gamma0 N hσ⟩) * frickeGL ℝ N :=
      frickeGL_mul_mapGL ℝ ⟨σ, Gamma1_le_Gamma0 N hσ⟩
    rw [h]
    group

/-- *The Fricke slash operator* on $`M_k(\Gamma_1(N))`: $`f \mapsto f \mid[k] W` for
{forward_lean}`W = !![0, -1; N, 0]`, as a $`\mathbb{C}`-linear endomorphism.

This is mathlib's {name}`ModularForm.translate` by $`W`, whose level $`W^{-1} \Gamma_1(N) W` is
$`\Gamma_1(N)` again by {name}`Gamma1_map_inv_conjAct_frickeGL_eq`; {name}`ModularForm.mcast`
transports it back. It carries *no* normalizing scalar and is not an involution — see the module
docstring. -/
public noncomputable def frickeOperator (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    ModularForm.mcast rfl (ModularForm.translate f (frickeGL ℝ N))
      Gamma1_map_inv_conjAct_frickeGL_eq.symm
  map_add' f g := by
    ext z
    exact congr_fun (SlashAction.add_slash k (frickeGL ℝ N) ⇑f ⇑g) z
  map_smul' c f := by
    ext z
    exact congr_fun (ModularForm.smul_slash_of_det_pos k val_det_frickeGL_pos ⇑f c) z

/-- On underlying functions the Fricke slash operator is $`f \mid_k W`. -/
@[simp]
public theorem coe_frickeOperator (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(frickeOperator (N := N) k f) : ℍ → ℂ) = ⇑f ∣[k] frickeGL ℝ N := (rfl)

/-- *The Fricke slash operator on cusp forms* $`S_k(\Gamma_1(N))`: the cusp-form counterpart of
{name}`frickeOperator`, built the same way from {name}`CuspForm.translate`, so vanishing at the
cusps comes from mathlib exactly as boundedness does. -/
public noncomputable def frickeOperatorCusp (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    CuspForm.mcast rfl (CuspForm.translate f (frickeGL ℝ N))
      Gamma1_map_inv_conjAct_frickeGL_eq.symm
  map_add' f g := by
    ext z
    exact congr_fun (SlashAction.add_slash k (frickeGL ℝ N) ⇑f ⇑g) z
  map_smul' c f := by
    ext z
    exact congr_fun (ModularForm.smul_slash_of_det_pos k val_det_frickeGL_pos ⇑f c) z

/-- On underlying functions the Fricke slash operator on cusp forms is $`f \mid_k W`. -/
@[simp]
public theorem coe_frickeOperatorCusp (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(frickeOperatorCusp (N := N) k f) : ℍ → ℂ) = ⇑f ∣[k] frickeGL ℝ N := (rfl)

/-- *The two Fricke slash operators agree under the coercion*
$`S_k(\Gamma_1(N)) \to M_k(\Gamma_1(N))`: both slash by $`W`, which does not see whether a form
vanishes at the cusps. This is the counterpart of {name}`diamondOp_coe_cuspForm` for the diamond
operators. -/
@[simp]
public theorem frickeOperator_coe_cuspForm (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    frickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (frickeOperatorCusp k f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  DFunLike.coe_injective <| by
    rw [coe_frickeOperator, ModularFormClass.coe_modularForm, ModularFormClass.coe_modularForm,
      coe_frickeOperatorCusp]

/-- *The diamond shift* $`W \circ \langle d\rangle = \langle d^{-1}\rangle \circ W` on
$`M_k(\Gamma_1(N))`: the Fricke operator does not commute with the diamond operators, it inverts
their label. Read on a nebentypus space this says $`W` carries $`M_k(\Gamma_1(N), \chi)` into
$`M_k(\Gamma_1(N), \chi^{-1})`. -/
@[simp]
public theorem frickeOperator_diamondOp (k : ℤ) (d : (ZMod N)ˣ) :
    (frickeOperator (N := N) k).comp (diamondOp k d) =
      (diamondOp k d⁻¹).comp (frickeOperator (N := N) k) := by
  -- `W` moves a representative `g` of `d` across it as `frickeConjSL g`
  -- (`mapGL_mul_frickeGL`), and that matrix carries the label `d⁻¹`
  -- (`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`). `coe_diamondOp` evaluates a diamond
  -- operator at any representative with the right label, so both sides become one slash by a
  -- product.
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_frickeOperator,
    coe_diamondOp k d g hg, coe_diamondOp k d⁻¹ (frickeConjGamma0 g) (by simp [hg]),
    coe_frickeOperator, ← SlashAction.slash_mul, ← SlashAction.slash_mul, coe_frickeConjGamma0,
    mapGL_mul_frickeGL]

/-- *The diamond shift on cusp forms*: the $`S_k(\Gamma_1(N))` counterpart of
{name}`frickeOperator_diamondOp`. -/
@[simp]
public theorem frickeOperatorCusp_diamondOpCusp (k : ℤ) (d : (ZMod N)ˣ) :
    (frickeOperatorCusp (N := N) k).comp (diamondOpCusp k d) =
      (diamondOpCusp k d⁻¹).comp (frickeOperatorCusp (N := N) k) := by
  -- Both operators commute with the coercion `S_k(Γ₁(N)) → M_k(Γ₁(N))`, so this is the modular
  -- identity read on the image; no second representative-and-slash argument is needed.
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective (funext fun z ↦ ?_)
  have h := LinearMap.congr_fun (frickeOperator_diamondOp (N := N) k d)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diamondOp_coe_cuspForm,
    frickeOperator_coe_cuspForm, frickeOperator_coe_cuspForm, diamondOp_coe_cuspForm] at h
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun h z

/-- *The Fricke operator of level one is the identity*: $`W_1 = S` lies in
$`\Gamma_1(1) = \operatorname{SL}(2, \mathbb{Z})`, so it fixes every level-one form. -/
@[simp]
public theorem frickeOperator_one_apply {k : ℤ} (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator (N := 1) k f = f := by
  exact DFunLike.coe_injective <| by
    rw [coe_frickeOperator, SlashInvariantForm.slash_action_eqn f _ frickeGL_one_mem]

end TauCeti
