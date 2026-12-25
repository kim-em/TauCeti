/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke operator is an involution up to a scalar

The Fricke matrix squares to the scalar matrix $`(-N) \cdot 1`
({name (full := TauCeti.frickeGL_sq)}`frickeGL_sq` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Matrix`), and a scalar matrix acts trivially on
$`\mathbb{H}`. Slashing by $`W^2` is therefore multiplication by a constant, and the Fricke operator
$`W_N` of {module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator` satisfies
$`W_N \circ W_N = c \cdot id` for that constant

$`c = N^{2 \cdot (k - 1)} \cdot (-N)^{-k}`.

The constant is nonzero, so $`W_N` is invertible with $`W_N^{-1} = c^{-1} \cdot W_N`.

## Main definitions

* {forward}`TauCeti.frickeScalar`: the constant $`c` above.
* {forward}`TauCeti.frickeOperatorEquiv`, {forward}`TauCeti.frickeOperatorCuspEquiv`: $`W_N` bundled
  as a linear automorphism of $`M_k(\Gamma_1(N))` and of $`S_k(\Gamma_1(N))`, with inverse
  $`c^{-1} \cdot W_N`.

## Main results

* {forward}`TauCeti.frickeGL_sq_slash`: slashing by $`W^2` is multiplication by
  {forward_lean (ns := TauCeti)}`frickeScalar N k`.
* {forward}`TauCeti.frickeOperator_frickeOperator`:
  $`W_N \circ W_N = \operatorname{frickeScalar}(N, k) \cdot id` on $`M_k(\Gamma_1(N))`.
* {forward}`TauCeti.frickeOperatorCusp_frickeOperatorCusp`: the same on $`S_k(\Gamma_1(N))`.
* {forward}`TauCeti.frickeOperator_frickeOperator_apply`,
  {forward}`TauCeti.frickeOperatorCusp_frickeOperatorCusp_apply`: the pointwise forms of those two,
  which are the {tactic}`simp`-normal ones.
* {forward}`TauCeti.frickeScalar_def`: the defining equation of the constant, for clients that
  cannot unfold it.
* {forward}`TauCeti.frickeScalar_eq`: its evaluated form $`(-1)^k \cdot N^{k - 2}`.
* {forward}`TauCeti.frickeScalar_ne_zero`: the constant is nonzero, which is what makes $`W_N`
  invertible.
* The two-sided inverse laws $`W_N \circ (c^{-1} \cdot W_N) = id = (c^{-1} \cdot W_N) \circ W_N`, on
  modular and on cusp forms, are private: they exist only as the {name}`LinearEquiv.ofLinearMap`
  arguments of the two equivalences above, which together with
  {forward (full := TauCeti.frickeOperator_frickeOperator)}`frickeOperator_frickeOperator` are the
  public surface.
* {forward}`TauCeti.slash_mul_frickeGL`: slashing by $`A \cdot W` is
  $`\operatorname{frickeScalar}(N, k) \cdot` slashing by $`A \cdot W^{-1}`. This is the form the
  character-space transport will consume, where the two Fricke factors of a conjugated operator have
  to be collapsed onto one representative.

## Where the scalar comes from

Weight-$`k` slashing by $`g` carries the factor
$`|\det g|^{k - 1} \cdot \operatorname{denom}(g, z)^{-k}`. For $`g = W^2` the two factors are the
two halves of {forward (full := TauCeti.frickeScalar)}`frickeScalar`: $`\det W = N` gives
$`|\det W^2| = N^2`, and $`W^2` being the scalar matrix $`(-N) \cdot 1` gives
$`\operatorname{denom}(W^2, z) = -N`, independently of $`z`. The remaining ingredient is that $`W^2`
acts trivially on $`\mathbb{H}`, so the $`f (W^2 \cdot z)` in the slash is just $`f(z)` — mathlib's
{name (full := UpperHalfPlane.glScalar_smul)}`glScalar_smul`.

## Provenance

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Fricke.lean](https://github.com/CBirkbeck/AINTLIB),
commit [340875adfb2][AINTLIB-340875a], Apache-2.0, Chris Birkbeck).

AINTLIB states these over $`\mathbb{Q}` and pushes to $`\mathbb{R}` through a $`\mathrm{GL}_2`
base-change transport at every step; here, as already in
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator`,
{forward_lean (ns := TauCeti)}`frickeGL` is read at $`\mathbb{R}` directly and no transport appears.
That also replaces AINTLIB's hand computation of $`W^2 \cdot z` and $`\operatorname{denom}(W^2, z)`
from the matrix entries: over $`\mathbb{R}` the square is literally a
{name}`Matrix.GeneralLinearGroup.scalar`, so mathlib's
{name (full := UpperHalfPlane.glScalar_smul)}`glScalar_smul` and
{name (full := UpperHalfPlane.denom_scalar)}`denom_scalar` apply, and {name}`UpperHalfPlane.σ` is
discharged from positivity of $`\det W^2` rather than from a rational-determinant side condition.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.

[AINTLIB-340875a]: https://github.com/CBirkbeck/AINTLIB/tree/340875adfb298c189bc2c86e514981c264d7bbbd
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- The scalar $`c` with $`W_N \circ W_N = c \cdot id`, namely
$`c = N^{2 \cdot (k - 1)} \cdot (-N)^{-k}`: the $`|\det|` and {name}`denom` factors of the
weight-{lean}`k` slash by $`W^2 = (-N) \cdot 1`. -/
public noncomputable def frickeScalar (N : ℕ) (k : ℤ) : ℂ :=
  (N : ℂ) ^ (2 * (k - 1)) * (-(N : ℂ)) ^ (-k)

/-- Defining equation for {name}`frickeScalar`. The definition is public but is not marked
{attr}`@[expose]`, so a downstream module rewrites with this rather than unfolding the body.

Deliberately not {attr}`@[simp]`: {lean}`frickeScalar N k` is the normal form here, not the expanded
product. Every statement below is phrased in terms of the named constant, and the two factors only
need to be visible inside {forward}`frickeScalar_eq`, which rewrites with this lemma explicitly. -/
public theorem frickeScalar_def (N : ℕ) (k : ℤ) :
    frickeScalar N k = (N : ℂ) ^ (2 * (k - 1)) * (-(N : ℂ)) ^ (-k) := (rfl)

/-- *The evaluated form of the scalar*, $`(-1)^k \cdot N^{k - 2}`, which is how
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator` describes it and the form
the normalized operator $`\mathcal{W}_N = (\sqrt{N})^{2 - k} \cdot (\cdot \mid[k] W)` needs in
order to be an involution in even weight.

{lean}`[NeZero N]` is load-bearing rather than ambient: at $`N = 0`, $`k = 2` the two sides differ.
-/
public theorem frickeScalar_eq (k : ℤ) :
    frickeScalar N k = (-1) ^ k * (N : ℂ) ^ (k - 2) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hneg : ((-1 : ℂ)) ^ (-k) = (-1 : ℂ) ^ k := by
    rw [_root_.zpow_neg]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
    norm_num
  -- `frickeScalar_def` leaves the sign trapped inside the base of `(-N) ^ (-k)`. Splitting it off
  -- as `-1 * N` is what lets `mul_zpow` separate the two factors, so that `hneg` can turn
  -- `(-1) ^ (-k)` into `(-1) ^ k` and `zpow_add₀` can merge `N ^ (-k)` with `N ^ (2 * (k - 1))`.
  have hsplit : (-(N : ℂ)) = (-1) * (N : ℂ) := by ring
  rw [frickeScalar_def, hsplit, mul_zpow, hneg,
    ← mul_assoc, mul_comm ((N : ℂ) ^ (2 * (k - 1))) ((-1 : ℂ) ^ k), mul_assoc,
    ← zpow_add₀ hN]
  ring_nf

/-- {lean}`frickeScalar N k` is nonzero. This is what makes the Fricke operator invertible, with
inverse $`\operatorname{frickeScalar}(N, k)^{-1} \cdot W_N`; see {forward}`frickeOperatorEquiv`. -/
public theorem frickeScalar_ne_zero (k : ℤ) : frickeScalar N k ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact mul_ne_zero (zpow_ne_zero _ hN) (zpow_ne_zero _ (neg_ne_zero.mpr hN))

/-- *Slashing by $`W^2` is multiplication by {lean}`frickeScalar N k`.* $`W^2 = (-N) \cdot 1` is a
scalar matrix, so it acts trivially on $`\mathbb{H}` and has constant {name}`denom`; what is left of
the weight-{lean}`k` slash is the constant $`|\det W^2|^{k - 1} \cdot (-N)^{-k}`. -/
public theorem frickeGL_sq_slash (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] (frickeGL ℝ N * frickeGL ℝ N) = frickeScalar N k • f := by
  rw [← sq, frickeGL_sq, ModularForm.slash_scalar, frickeScalar_eq, Units.val_mk0]
  congr 1
  -- `ModularForm.slash_scalar` leaves the scalar of `W²`, namely `-N`, raised to `k - 2`.
  -- Splitting the sign off the base is what turns it into the evaluated form of `frickeScalar`.
  push_cast
  rw [neg_eq_neg_one_mul, mul_zpow, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  norm_num

/-- *Collapsing a Fricke factor*: slashing by $`A \cdot W` is
$`\operatorname{frickeScalar}(N, k) \cdot` slashing by $`A \cdot W^{-1}`, because
$`A \cdot W = (A \cdot W^{-1}) \cdot W^2`. This is the step that lets the two Fricke factors of a
$`W`-conjugated operator be replaced by a single one. -/
public theorem slash_mul_frickeGL (k : ℤ) (f : ℍ → ℂ) (A : GL (Fin 2) ℝ) :
    f ∣[k] (A * frickeGL ℝ N) = frickeScalar N k • (f ∣[k] (A * (frickeGL ℝ N)⁻¹)) := by
  have hsplit : A * frickeGL ℝ N = A * (frickeGL ℝ N)⁻¹ * (frickeGL ℝ N * frickeGL ℝ N) := by
    group
  rw [hsplit, SlashAction.slash_mul, frickeGL_sq_slash]

/-- *$`W_N \circ W_N = \operatorname{frickeScalar}(N, k) \cdot id` on $`M_k(\Gamma_1(N))`.*
Composing the operator with itself slashes by $`W^2`, which {name}`frickeGL_sq_slash` identifies
with the scalar. -/
public theorem frickeOperator_frickeOperator (k : ℤ) :
    (frickeOperator (N := N) k).comp (frickeOperator (N := N) k) =
      frickeScalar N k • LinearMap.id := by
  ext f z
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, FunLike.coe_smul, Pi.smul_apply]
  rw [coe_frickeOperator, coe_frickeOperator, ← SlashAction.slash_mul, frickeGL_sq_slash,
    Pi.smul_apply]

/-- *$`W_N(W_N(f)) = \operatorname{frickeScalar}(N, k) \cdot f`* for a modular form {lean}`f`, the
pointwise form of {name}`frickeOperator_frickeOperator`. This, not the composition equality, is the
simp-normal form: a goal mentioning $`W_N` at all mentions it applied to a form. -/
@[simp]
public theorem frickeOperator_frickeOperator_apply (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    frickeOperator k (frickeOperator k f) = frickeScalar N k • f :=
  LinearMap.congr_fun (frickeOperator_frickeOperator (N := N) k) f

/-- *$`c^{-1} \cdot W_N` inverts $`W_N` on the right* on $`M_k(\Gamma_1(N))`, for
{forward_lean}`c = frickeScalar N k`. -/
private theorem frickeOperator_comp_smul_frickeOperator (k : ℤ) :
    (frickeOperator (N := N) k).comp ((frickeScalar N k)⁻¹ • frickeOperator (N := N) k) =
      LinearMap.id := by
  rw [LinearMap.comp_smul, frickeOperator_frickeOperator, smul_smul,
    inv_mul_cancel₀ (frickeScalar_ne_zero (N := N) k), one_smul]

/-- *$`c^{-1} \cdot W_N` inverts $`W_N` on the left* on $`M_k(\Gamma_1(N))`, for
{forward_lean}`c = frickeScalar N k`. -/
private theorem smul_frickeOperator_comp_frickeOperator (k : ℤ) :
    ((frickeScalar N k)⁻¹ • frickeOperator (N := N) k).comp (frickeOperator (N := N) k) =
      LinearMap.id := by
  rw [LinearMap.smul_comp, frickeOperator_frickeOperator, smul_smul,
    inv_mul_cancel₀ (frickeScalar_ne_zero (N := N) k), one_smul]

/-- *The Fricke operator as a linear automorphism of $`M_k(\Gamma_1(N))`*, with inverse
$`\operatorname{frickeScalar}(N, k)^{-1} \cdot W_N`. -/
public noncomputable def frickeOperatorEquiv (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k ≃ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  LinearEquiv.ofLinearMap (frickeOperator k) ((frickeScalar N k)⁻¹ • frickeOperator k)
    (frickeOperator_comp_smul_frickeOperator k) (smul_frickeOperator_comp_frickeOperator k)

/-- The bundled Fricke operator acts as the Fricke operator. -/
@[simp]
public theorem frickeOperatorEquiv_apply (k : ℤ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    frickeOperatorEquiv (N := N) k f = frickeOperator k f := by
  simp [frickeOperatorEquiv]

/-- The inverse of the bundled Fricke operator is
$`\operatorname{frickeScalar}(N, k)^{-1} \cdot W_N`. -/
@[simp]
public theorem frickeOperatorEquiv_symm_apply (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (frickeOperatorEquiv (N := N) k).symm f = (frickeScalar N k)⁻¹ • frickeOperator k f := by
  simp [frickeOperatorEquiv]

/-- *$`W_N \circ W_N = \operatorname{frickeScalar}(N, k) \cdot id` on $`S_k(\Gamma_1(N))`*, the
cusp-form form of {name}`frickeOperator_frickeOperator`. With {name}`frickeScalar_ne_zero` this
makes $`W_N` invertible on cusp forms. -/
public theorem frickeOperatorCusp_frickeOperatorCusp (k : ℤ) :
    (frickeOperatorCusp (N := N) k).comp (frickeOperatorCusp (N := N) k) =
      frickeScalar N k • LinearMap.id := by
  -- Descended from the modular-form statement rather than recomputed: cusp forms embed in
  -- modular forms, and `frickeOperator_coe_cuspForm` says the two operators agree under that
  -- embedding, so the slash-by-`W²` computation lives only in `frickeOperator_frickeOperator`.
  ext f z
  have h := DFunLike.congr_fun (LinearMap.congr_fun
    (frickeOperator_frickeOperator (N := N) k)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) z
  simpa [frickeOperator_coe_cuspForm] using h

/-- *$`W_N(W_N(f)) = \operatorname{frickeScalar}(N, k) \cdot f`* for a cusp form {lean}`f`, the
pointwise and simp-normal form of {name}`frickeOperatorCusp_frickeOperatorCusp`. -/
@[simp]
public theorem frickeOperatorCusp_frickeOperatorCusp_apply (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    frickeOperatorCusp k (frickeOperatorCusp k f) = frickeScalar N k • f :=
  LinearMap.congr_fun (frickeOperatorCusp_frickeOperatorCusp (N := N) k) f

/-- *$`c^{-1} \cdot W_N` inverts $`W_N` on the right* on $`S_k(\Gamma_1(N))`, for
{forward_lean}`c = frickeScalar N k`. -/
private theorem frickeOperatorCusp_comp_smul_frickeOperatorCusp (k : ℤ) :
    (frickeOperatorCusp (N := N) k).comp
        ((frickeScalar N k)⁻¹ • frickeOperatorCusp (N := N) k) = LinearMap.id := by
  rw [LinearMap.comp_smul, frickeOperatorCusp_frickeOperatorCusp, smul_smul,
    inv_mul_cancel₀ (frickeScalar_ne_zero (N := N) k), one_smul]

/-- *$`c^{-1} \cdot W_N` inverts $`W_N` on the left* on $`S_k(\Gamma_1(N))`, for
{forward_lean}`c = frickeScalar N k`. -/
private theorem smul_frickeOperatorCusp_comp_frickeOperatorCusp (k : ℤ) :
    ((frickeScalar N k)⁻¹ • frickeOperatorCusp (N := N) k).comp
        (frickeOperatorCusp (N := N) k) = LinearMap.id := by
  rw [LinearMap.smul_comp, frickeOperatorCusp_frickeOperatorCusp, smul_smul,
    inv_mul_cancel₀ (frickeScalar_ne_zero (N := N) k), one_smul]

/-- *The Fricke operator as a linear automorphism of $`S_k(\Gamma_1(N))`*, with inverse
$`\operatorname{frickeScalar}(N, k)^{-1} \cdot W_N`. -/
public noncomputable def frickeOperatorCuspEquiv (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k ≃ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  LinearEquiv.ofLinearMap (frickeOperatorCusp k) ((frickeScalar N k)⁻¹ • frickeOperatorCusp k)
    (frickeOperatorCusp_comp_smul_frickeOperatorCusp k)
    (smul_frickeOperatorCusp_comp_frickeOperatorCusp k)

/-- The bundled Fricke operator on cusp forms acts as {name}`frickeOperatorCusp`. -/
@[simp]
public theorem frickeOperatorCuspEquiv_apply (k : ℤ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    frickeOperatorCuspEquiv (N := N) k f = frickeOperatorCusp k f := by
  simp [frickeOperatorCuspEquiv]

/-- The inverse of the bundled Fricke operator on cusp forms is
$`\operatorname{frickeScalar}(N, k)^{-1} \cdot W_N`. -/
@[simp]
public theorem frickeOperatorCuspEquiv_symm_apply (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (frickeOperatorCuspEquiv (N := N) k).symm f =
      (frickeScalar N k)⁻¹ • frickeOperatorCusp k f := by
  simp [frickeOperatorCuspEquiv]

end TauCeti
