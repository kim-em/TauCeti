/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Diamond
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke equivariance of the period map

Let $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` be a subgroup of finite index and
$`D = \Gamma' \delta \Gamma' = \bigsqcup_v \Gamma' a_v` a double coset, with $`\Gamma'` the image
({name}`Subgroup.map`) of $`\Gamma` under {name}`Matrix.SpecialLinearGroup.mapGL` into
$`\operatorname{GL}(2, \mathbb{Q})` and $`\delta` an integral matrix of positive determinant. The
same double coset acts on cusp forms of weight $`k = w + 2` on $`\Gamma`, by
$`f \mapsto \sum_v f \mid_k a_v` ({name}`HeckeRing.GL2.heckeSlashCuspFormEnd`), and on the modular
symbols $`\mathbb{M}_w(\Gamma; R)`, by
$`\{\alpha, \beta\} \otimes P \mapsto \sum_v \{a_v\alpha, a_v\beta\} \otimes (P \mid \operatorname{adj} a_v)`
({name}`TauCeti.ModularSymbols.heckeSymbol`). This file proves that the period map
{name}`TauCeti.ModularSymbols.periodMap` intertwines the two actions:

$`\operatorname{periodMap}(T_D(f)) = \operatorname{periodMap}(f) \circ T_D`.

Since the period map sends a cusp form to a functional on the symbols, the symbol-side operator
appears by precomposition, as a transpose. The proof is the substitution $`z \mapsto a_v z` in each
summand ({name}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_slash`):
$`\int_\beta^\alpha (f \mid_k a_v)(z) P(z, 1)\, dz = \int_{a_v\beta}^{a_v\alpha} f(z) (P \mid \operatorname{adj} a_v)(z, 1)\, dz`,
where the determinant factors of the slash action and of the adjugate cancel. Both sides are
computed with the same representatives $`a_v` given by {name}`DoubleCoset.rightCosetRep` applied to
$`D` and $`v`, so no comparison of coset decompositions is needed.

Specialized to $`\Gamma = \Gamma_1(N)` and the double coset of $`\operatorname{diag}(1, n)`, this is
the equivariance $`\operatorname{periodMap}(T_n(f)) = \operatorname{periodMap}(f) \circ T_n` of the
period map for the Hecke operators $`T_n`. This is the input, alongside the injectivity of the
period map, through which integrality of the Hecke operators on modular symbols is transferred to
the Hecke operators on cusp forms.

## Main results

* {forward}`TauCeti.ModularSymbols.periodMap_heckeSlashCuspFormEnd`: the period map intertwines the
  operator of a double coset on cusp forms with the transpose of its operator on modular symbols.
* {forward}`TauCeti.ModularSymbols.periodMap_heckeTCuspNat`: the same for the Hecke operators $`T_n`
  at level $`\Gamma_1(N)`.
* {forward}`TauCeti.ModularSymbols.periodMap_diamondOpCusp`: the corresponding identity for
  diamonds.

## Provenance

The statement corresponds to the source's lemma on Hecke equivariance of the period map in the
AINTLIB LeanModularForms project (file PeriodHecke.lean in the directory
HeckeRIngs/GL2/ModularSymbols, Apache-2.0); no code is transcribed.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §8.2.
* W. Stein, _Modular Forms: A Computational Approach_, Graduate Studies in Mathematics *79*,
  American Mathematical Society, 2007, §8.5.
-/

public section

open DoubleCoset HeckeRing.GL2 HeckeRing.GLn Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace TauCeti.ModularSymbols

variable {R : Type*} [CommRing R] [Algebra R ℂ] {k : ℤ} {w : ℕ}

/-- *Hecke equivariance of the period map.* For a double coset $`D = \Gamma' \delta \Gamma'` with
$`\delta` an integral matrix of positive determinant, the period map intertwines the operator of
{lean}`D` on cusp forms of weight $`w + 2` on {lean}`Γ` with the transpose of its operator on
$`\mathbb{M}_w(\Gamma; R)`:
$`\langle\!\langle T_D f, x \rangle\!\rangle = \langle\!\langle f, T_D x \rangle\!\rangle`. -/
theorem periodMap_heckeSlashCuspFormEnd {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {Δ : Submonoid (GL (Fin 2) ℚ)} (D : HeckeCoset Δ (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)))
    [Finite (DecompQuotient (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
    (hDpos : (D.out : GL (Fin 2) ℚ) ∈ Matrix.GLPos (Fin 2) ℚ)
    (hDint : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2) (hk : k = w + 2)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    periodMap R Γ hk (heckeSlashCuspFormEnd k D hDpos f) =
      periodMap R Γ hk f ∘ₗ heckeSymbol Γ Γ D hDint := by
  refine Representation.Coinvariants.hom_ext (hom_ext_unimodular fun γ P ↦ ?_)
  have hγ : 0 < ((mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
    exact one_pos
  have hpos := det_rightCosetRep_pos D (ModularForm.map_mapGL_le_glpos Γ) hDpos
  have hA (v) := (map_intMatrix 2 ⟨rightCosetRep D v,
    rightCosetRep_mem D hDint (map_mapGL_le_intEntries 2 Γ) v⟩).symm
  -- both sides are read on the symbol `{γ∞, γ0} ⊗ P`: on the left as a period of the slash sum
  -- `∑ᵥ f ∣[k] aᵥ`, on the right as the sum of the periods of `f` on `{aᵥγ∞, aᵥγ0} ⊗ (P ∣ adj aᵥ)`
  simp only [LinearMap.comp_apply, ← symbol_apply, periodMap_symbol, heckeSymbol_symbol, map_sum,
    coe_heckeSlashCuspFormEnd, heckeSlashSum_def, periodIntegrand_sum_left]
  -- each summand is the substitution `z ↦ aᵥ z`; the summands are integrable along the geodesic
  -- because they are themselves periods of `f`, along the geodesic moved by `aᵥ`
  rw [cuspIntegral_sum _ fun v _ ↦ ?_]
  · exact Finset.sum_congr rfl fun v _ ↦
      cuspIntegral_periodIntegrand_slash hk f P (hA v) (hpos v) _ _
  · rw [← periodIntegrand_adjugate_slash hk f P (hA v) (hpos v), ← SlashAction.slash_mul]
    refine integrableOn_resToImagAxis_periodIntegrand_slash f hk _ ?_
    rw [Units.val_mul, Matrix.det_mul]
    exact mul_pos (hpos v) hγ

/-- *Hecke equivariance of the period map for $`T_n`.* At level $`\Gamma_1(N)`, the period map
intertwines the Hecke operator $`T_n` on cusp forms of weight $`w + 2` with the transpose of the
Hecke operator $`T_n` on $`\mathbb{M}_w(\Gamma_1(N); R)`:
$`\langle\!\langle T_n f, x \rangle\!\rangle = \langle\!\langle f, T_n x \rangle\!\rangle`. -/
theorem periodMap_heckeTCuspNat (N : ℕ) [NeZero N] (n : ℕ) [NeZero n] (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    periodMap R (Gamma1 N) hk (heckeTCuspNat k n f) =
      periodMap R (Gamma1 N) hk f ∘ₗ heckeTSymbol R w N n := by
  have h : heckeTCuspNat k n f =
      heckeSlashCuspFormEnd k (diagCosetGamma1 N n) (out_mem_glpos_of_delta0 N _) f :=
    DFunLike.coe_injective (by rw [coe_heckeTCuspNat, coe_heckeSlashCuspFormEnd])
  rw [h, heckeTSymbol_def, periodMap_heckeSlashCuspFormEnd]

/-- *Diamond equivariance of the period map.* A diamond acts on symbols through the single
double coset of any lift in $`\Gamma_0(N)`, and on period functionals by precomposition. -/
theorem periodMap_diamondOpCusp (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    periodMap R (Gamma1 N) hk (diamondOpCusp k d f) =
      periodMap R (Gamma1 N) hk f ∘ₗ diamondSymbol R w N d := by
  let γ := (Gamma0Map_toHomUnits_surjective d).choose
  rw [← (Gamma0Map_toHomUnits_surjective d).choose_spec]
  rw [diamondSymbol_eq_heckeSymbol γ rfl]
  rw [← heckeSlashGamma1CuspFormEnd_diamondCosetGamma1 k γ]
  -- Compare the sealed level-specific and general operators through their slash-sum API.
  have h : heckeSlashGamma1CuspFormEnd k (diamondCosetGamma1 N γ) f =
      heckeSlashCuspFormEnd k (diamondCosetGamma1 N γ) (out_mem_glpos_of_delta0 N _) f :=
    DFunLike.coe_injective (by
      rw [coe_heckeSlashGamma1CuspFormEnd, coe_heckeSlashCuspFormEnd])
  rw [h]
  exact periodMap_heckeSlashCuspFormEnd (R := R) (diamondCosetGamma1 N γ)
    (out_mem_glpos_of_delta0 N _) _ hk f

end TauCeti.ModularSymbols

end
