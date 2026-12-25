/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.LambdaField
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.ModularLambda.WeakForm
import TauCeti.RingTheory.LaurentSeries.Multiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# The bounded-denominator span $`R_2N`

For $`N \ge 1` put $`t = \exp (2 \pi i \tau / (2 N))`. Calegari, Dimitrov and Tang's proof of the
unbounded denominators theorem compares two spans over the field $`\mathbb{Q}(\lambda)` at level
$`2 N` ({forward_lean}`TauCeti.ModularForm.lambdaField N`) inside the Laurent series in $`t`. This
file defines the larger one, the bounded-denominator span $`R_2N`
({forward_lean}`TauCeti.ModularForm.boundedDenominatorSpan N`).

Its generators ({forward_lean}`TauCeti.ModularForm.IsBoundedDenominatorGenerator N f`) are the
weight-zero weak forms $`f` whose Laurent expansion in $`t` has rational coefficients with bounded
denominators (one integer $`D \ge 1` makes every coefficient integral), and which are weak forms on
some finite-index subgroup $`H` of $`\operatorname{SL}_2(\mathbb{Z})` containing $`-I` and every
$`\operatorname{SL}_2(\mathbb{Z})`-conjugate of $`T^{2 N}`. Since $`-I \in H`, the last condition
says that the geometric level of $`H` divides $`2 N`. The subgroup $`H` may depend on $`f`, and is
not required to be a congruence subgroup: the unbounded denominators theorem is the statement that
$`R_2N` is spanned by expansions of congruence modular functions. A generator is $`2 N`-periodic and
meromorphic at $`i\infty`, but may have poles at every cusp; general elements of the span, rational
functions of $`\lambda` times generators, may also have poles in the upper half-plane.

The conjugates of $`T^{2 N}` cannot be replaced by $`T^{2 N}` alone: $`\Gamma_0(3)` contains $`-I`
and $`T`, but has width $`3` at the cusp $`0`, and its Hauptmodul has integral coefficients in $`t`
at $`N = 1` without being a rational function of $`\lambda`.

## Main declarations

* {forward}`TauCeti.ModularForm.IsBoundedDenominatorGenerator`: the generators of $`R_2N`.
* {forward}`TauCeti.ModularForm.boundedDenominatorSpan`: the $`\mathbb{Q}(\lambda)`-span $`R_2N` of
  their expansions, with its universal property
  {forward}`TauCeti.ModularForm.boundedDenominatorSpan_le_iff`.
* {forward}`TauCeti.ModularForm.IsBoundedDenominatorGenerator.mul`: generators are closed under
  products, on the intersection of their subgroups, so $`R_2N` is closed under multiplication
  ({forward}`TauCeti.ModularForm.mul_mem_boundedDenominatorSpan`) and contains
  $`\mathbb{Q}(\lambda)` ({forward}`TauCeti.ModularForm.coe_mem_boundedDenominatorSpan`).
* {forward}`TauCeti.ModularForm.isBoundedDenominatorGenerator_modularLambda`: $`\lambda` is a
  generator.
* {forward}`TauCeti.ModularForm.IsBoundedDenominatorGenerator.exists_modularLambda_pow_mul`:
  multiplying a generator by a power of $`\lambda` gives a generator without pole at $`i\infty`,
  spanning the same line
  ({forward}`TauCeti.ModularForm.IsBoundedDenominatorGenerator.span_singleton_modularLambda_pow_mul`).
* {forward}`TauCeti.ModularForm.expand_mem_boundedDenominatorSpan`: the substitution
  $`t \mapsto t^d` maps $`R_2N` into $`R_{2dN}`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, _The unbounded denominators conjecture_,
  J. Amer. Math. Soc. 38 (2025), 627–702, Definition 4.2.1(2), p. 655, and Proposition 3.0.1,
  p. 650.
-/

public noncomputable section

open UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups ModularForm

namespace TauCeti.ModularForm

/-- A *generator of the bounded-denominator span* at level $`2 N`: a function {lean}`f` on the upper
half-plane that is a weak form of weight $`0` on some finite-index subgroup $`H` of
$`\operatorname{SL}_2(\mathbb{Z})` containing $`-I` whose geometric level divides $`2 N` (so $`H`
contains every conjugate of $`T^{2 N}`), and whose Laurent expansion in
$`\exp (2 \pi i \tau / (2 N))` has rational coefficients with bounded denominators. -/
def IsBoundedDenominatorGenerator (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ (-1 : SL(2, ℤ)) ∈ H ∧ H.geometricLevel ∣ 2 * N ∧
    IsWeakForm H 0 f ∧
    (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f).HasBoundedDenominators ℤ

/-- Unfolding {name}`TauCeti.ModularForm.IsBoundedDenominatorGenerator`. -/
theorem isBoundedDenominatorGenerator_iff {N : ℕ} {f : ℍ → ℂ} :
    IsBoundedDenominatorGenerator N f ↔
      ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ (-1 : SL(2, ℤ)) ∈ H ∧ H.geometricLevel ∣ 2 * N ∧
        IsWeakForm H 0 f ∧
        (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f).HasBoundedDenominators ℤ :=
  Iff.rfl

/-- *The bounded-denominator span* $`R_2N`: the $`\mathbb{Q}(\lambda)`-span, inside the Laurent
series in $`t = \exp (2 \pi i \tau / (2 N))`, of the expansions of the generators
{lean}`TauCeti.ModularForm.IsBoundedDenominatorGenerator N`. -/
def boundedDenominatorSpan (N : ℕ) : Submodule (lambdaField N) (LaurentSeries ℂ) :=
  Submodule.span (lambdaField N)
    (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) '' {f | IsBoundedDenominatorGenerator N f})

/-- The expansion of a generator lies in $`R_2N`. -/
theorem laurentQExpansion_mem_boundedDenominatorSpan {N : ℕ} {f : ℍ → ℂ}
    (hf : IsBoundedDenominatorGenerator N f) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ boundedDenominatorSpan N :=
  Submodule.subset_span ⟨f, hf, rfl⟩

/-- $`R_2N` is the smallest $`\mathbb{Q}(\lambda)`-subspace containing the expansions of the
generators. -/
theorem boundedDenominatorSpan_le_iff {N : ℕ} {p : Submodule (lambdaField N) (LaurentSeries ℂ)} :
    boundedDenominatorSpan N ≤ p ↔ ∀ f, IsBoundedDenominatorGenerator N f →
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ p := by
  rw [boundedDenominatorSpan, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]

/-- The constant function $`1` is a generator of $`R_2N`, on $`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem isBoundedDenominatorGenerator_one (N : ℕ) : IsBoundedDenominatorGenerator N 1 :=
  ⟨⊤, inferInstance, Subgroup.mem_top _, by rw [Subgroup.geometricLevel_top]; exact one_dvd _,
    isWeakForm_const 1, by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_one]
    exact HahnSeries.hasBoundedDenominators_one⟩

namespace IsBoundedDenominatorGenerator

variable {N : ℕ} {f g : ℍ → ℂ}

/-- A generator of $`R_2N` has a period $`w` dividing $`2 N`, the geometric level of its subgroup,
at which its cusp function is meromorphic at $`0`. -/
private theorem exists_periodic_meromorphicAt (hf : IsBoundedDenominatorGenerator N f) :
    ∃ w k : ℕ, 0 < w ∧ k * w = 2 * N ∧ Function.Periodic (f ∘ ofComplex) (w : ℝ) ∧
      MeromorphicAt (cuspFunction (w : ℝ) f) 0 := by
  obtain ⟨H, _, hH, ⟨k, hk⟩, hfH, -⟩ := hf
  have hm := hfH.meromorphicAt_cuspFunction_slash 1
  have hper := periodic_slash_comp_ofComplex hfH.slash_eq 1
  rw [SlashAction.slash_one, ← Subgroup.geometricLevel_eq_strictLevel_of_neg_one_mem hH] at hm hper
  exact ⟨H.geometricLevel, k, H.geometricLevel_pos, (hk.trans (mul_comm _ _)).symm, hper, hm⟩

/-- A generator of $`R_2N` is $`2 N`-periodic. -/
theorem periodic (hf : IsBoundedDenominatorGenerator N f) :
    Function.Periodic (f ∘ ofComplex) (2 * N : ℝ) := by
  obtain ⟨w, k, -, hk, hper, -⟩ := hf.exists_periodic_meromorphicAt
  rw [show ((2 * N : ℝ) : ℂ) = k * w by exact_mod_cast hk.symm]
  exact hper.nat_mul k

/-- The cusp function of a generator of $`R_2N` at period $`2 N` is meromorphic at $`0`. -/
theorem meromorphicAt_cuspFunction {N : ℕ+} (hf : IsBoundedDenominatorGenerator N f) :
    MeromorphicAt (cuspFunction (2 * (N : ℝ)) f) 0 := by
  obtain ⟨w, k, hw, hk, hper, hm⟩ := hf.exists_periodic_meromorphicAt
  have hk₀ : 0 < k := Nat.pos_of_ne_zero <| by
    rintro rfl
    rw [zero_mul] at hk
    exact N.ne_zero (by omega)
  have := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul
    (by exact_mod_cast hw) hper hm ⟨k, hk₀⟩
  rwa [PNat.mk_coe, show ((k : ℕ) : ℝ) * w = 2 * (N : ℝ) by exact_mod_cast hk] at this

/-- *Products of generators are generators*, on the intersection of the two subgroups, whose
geometric level is the least common multiple of theirs. -/
theorem mul {N : ℕ+} (hf : IsBoundedDenominatorGenerator N f)
    (hg : IsBoundedDenominatorGenerator N g) : IsBoundedDenominatorGenerator N (f * g) := by
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_mul hf.meromorphicAt_cuspFunction
    hg.meromorphicAt_cuspFunction
  obtain ⟨H, _, hH, hHN, hfH, hfd⟩ := hf
  obtain ⟨K, _, hK, hKN, hgK, hgd⟩ := hg
  refine ⟨H ⊓ K, inferInstance, ⟨hH, hK⟩, ?_, ?_, ?_⟩
  · rw [Subgroup.geometricLevel_inf_of_neg_one_mem hH]
    exact Nat.lcm_dvd hHN hKN
  · simpa using (hfH.mono inf_le_left).mul (hgK.mono inf_le_right)
  · rw [hexp]
    exact hfd.mul hgd

/-- Powers of generators are generators. -/
theorem pow {N : ℕ+} (hf : IsBoundedDenominatorGenerator N f) (m : ℕ) :
    IsBoundedDenominatorGenerator N (f ^ m) := by
  induction m with
  | zero => exact pow_zero f ▸ isBoundedDenominatorGenerator_one N
  | succ m ih => exact pow_succ f m ▸ ih.mul hf

/-- The substitution $`t \mapsto t^d`: the expansion of a generator of $`R_2N` at period $`2 d N` is
its expansion at period $`2 N` in the variable $`t^d`. -/
theorem laurentQExpansion_pnat_mul {N : ℕ+} (hf : IsBoundedDenominatorGenerator N f)
    (d : ℕ+) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * ((d : ℕ) * N : ℕ)) f =
      LaurentSeries.expand ℂ d (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f) := by
  rw [show (2 * (((d : ℕ) * N : ℕ) : ℝ)) = (d : ℕ) * (2 * (N : ℝ)) by push_cast; ring]
  exact TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hf.periodic
    hf.meromorphicAt_cuspFunction d

/-- A generator of $`R_2N` is a generator of $`R_{2dN}`. -/
theorem pnat_mul {N : ℕ+} (hf : IsBoundedDenominatorGenerator N f) (d : ℕ+) :
    IsBoundedDenominatorGenerator ((d : ℕ) * N) f := by
  have hbd := TauCeti.UpperHalfPlane.hasBoundedDenominators_laurentQExpansion_pnat_mul_iff
    (R := ℤ) hf.periodic hf.meromorphicAt_cuspFunction d
  obtain ⟨H, hfin, hH, hHN, hfH, hfd⟩ := hf
  refine ⟨H, hfin, hH, hHN.trans ⟨d, by ring⟩, hfH, ?_⟩
  rw [show (2 * (((d : ℕ) * N : ℕ) : ℝ)) = (d : ℕ) * (2 * (N : ℝ)) by push_cast; ring]
  exact hbd.mpr hfd

end IsBoundedDenominatorGenerator

/-- *$`\lambda` is a generator of $`R_2N`*, on $`\Gamma(2)`: its expansion
$`16 t^N - 128 t^{2 N} + \cdots` is integral, and $`\Gamma(2)` contains $`-I` and has geometric
level $`2`. -/
theorem isBoundedDenominatorGenerator_modularLambda (N : ℕ+) :
    IsBoundedDenominatorGenerator N fun τ ↦ modularLambda τ := by
  refine ⟨CongruenceSubgroup.Gamma 2, inferInstance,
    CongruenceSubgroup.neg_one_mem_Gamma_iff.mpr dvd_rfl, ?_, isWeakForm_modularLambda, ?_⟩
  · rw [Subgroup.geometricLevel_eq_strictLevel_of_neg_one_mem
      (CongruenceSubgroup.neg_one_mem_Gamma_iff.mpr dvd_rfl), CongruenceSubgroup.strictLevel_Gamma]
    exact dvd_mul_right 2 _
  · rw [laurentQExpansion_modularLambda]
    refine (HahnSeries.HasBoundedDenominators.of_isInteger fun n ↦ ?_).mul
      ((LaurentSeries.hasBoundedDenominators_expand_iff N).mpr
        (HahnSeries.HasBoundedDenominators.of_isInteger fun n ↦ ?_))
    · rw [← map_ofNat HahnSeries.C 16, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs
      · exact ⟨16, by simp⟩
      · exact ⟨0, by simp⟩
    · rw [PowerSeries.coeff_coe]
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨PowerSeries.coeff n.natAbs modularLambdaCoordinate.toPowerSeries, by simp⟩

/-- $`1 \in R_2N`. -/
@[simp]
theorem one_mem_boundedDenominatorSpan (N : ℕ) : 1 ∈ boundedDenominatorSpan N := by
  have := laurentQExpansion_mem_boundedDenominatorSpan (isBoundedDenominatorGenerator_one N)
  rwa [TauCeti.UpperHalfPlane.laurentQExpansion_one] at this

/-- *$`\mathbb{Q}(\lambda) \subseteq R_2N`*: every element of $`\mathbb{Q}(\lambda)` at level $`2 N`
lies in $`R_2N`. -/
@[simp]
theorem coe_mem_boundedDenominatorSpan (N : ℕ) (x : lambdaField N) :
    (x : LaurentSeries ℂ) ∈ boundedDenominatorSpan N := by
  have := (boundedDenominatorSpan N).smul_mem x (one_mem_boundedDenominatorSpan N)
  rwa [Subfield.smul_def, smul_eq_mul, mul_one] at this

/-- *$`R_2N` is closed under multiplication*, since products of generators are generators. -/
theorem mul_mem_boundedDenominatorSpan {N : ℕ+} {x y : LaurentSeries ℂ}
    (hx : x ∈ boundedDenominatorSpan N) (hy : y ∈ boundedDenominatorSpan N) :
    x * y ∈ boundedDenominatorSpan N := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [boundedDenominatorSpan, Submodule.span_mul_span] at hxy
  refine Submodule.span_le.mpr ?_ hxy
  rintro _ ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
  beta_reduce
  rw [← TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (IsBoundedDenominatorGenerator.meromorphicAt_cuspFunction hf)
    (IsBoundedDenominatorGenerator.meromorphicAt_cuspFunction hg)]
  exact laurentQExpansion_mem_boundedDenominatorSpan (IsBoundedDenominatorGenerator.mul hf hg)

/-- *The substitution $`t \mapsto t^d` maps $`R_2N` into $`R_{2dN}`.* -/
theorem expand_mem_boundedDenominatorSpan {N : ℕ+} (d : ℕ+) {x : LaurentSeries ℂ}
    (hx : x ∈ boundedDenominatorSpan N) :
    LaurentSeries.expand ℂ d x ∈ boundedDenominatorSpan ((d : ℕ) * N) := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← IsBoundedDenominatorGenerator.laurentQExpansion_pnat_mul hf d]
    exact laurentQExpansion_mem_boundedDenominatorSpan (IsBoundedDenominatorGenerator.pnat_mul hf d)
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx =>
    have hc : LaurentSeries.expand ℂ d c ∈ lambdaField ((d : ℕ) * N) := by
      rw [← map_expand_lambdaField]
      exact Subfield.mem_map.mpr ⟨c, c.property, rfl⟩
    rw [Subfield.smul_def, smul_eq_mul, map_mul]
    have := (boundedDenominatorSpan ((d : ℕ) * N)).smul_mem ⟨_, hc⟩ hx
    rwa [Subfield.smul_def, smul_eq_mul] at this

namespace IsBoundedDenominatorGenerator

variable {N : ℕ+} {f : ℍ → ℂ}

/-- The expansion of $`\lambda^m f` is the {lean}`m`-th power of the expansion of $`\lambda` times
that of {lean}`f`. -/
private theorem laurentQExpansion_modularLambda_pow_mul (hf : IsBoundedDenominatorGenerator N f)
    (m : ℕ) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
        ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) (fun τ : ℍ ↦ modularLambda τ) ^ m *
        TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f := by
  have hlam := (isBoundedDenominatorGenerator_modularLambda N).meromorphicAt_cuspFunction
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hlam m)
      hf.meromorphicAt_cuspFunction, TauCeti.UpperHalfPlane.laurentQExpansion_pow hlam]

/-- Multiplying by a power of $`\lambda` multiplies the expansion of a generator by the
corresponding power of the expansion of $`\lambda`, a nonzero element of $`\mathbb{Q}(\lambda)`, so
it does not change the line it spans over $`\mathbb{Q}(\lambda)`. -/
theorem span_singleton_modularLambda_pow_mul (hf : IsBoundedDenominatorGenerator N f) (m : ℕ) :
    Submodule.span (lambdaField N)
        {TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
          ((fun τ : ℍ ↦ modularLambda τ) ^ m * f)} =
      Submodule.span (lambdaField N)
        {TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f} := by
  have hL : (⟨_, laurentQExpansion_modularLambda_mem_lambdaField N⟩ : lambdaField N) ≠ 0 :=
    fun h ↦ (transcendental_laurentQExpansion_modularLambda N).ne_zero (congrArg Subtype.val h)
  have hsmul : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
      ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) =
      (⟨_, laurentQExpansion_modularLambda_mem_lambdaField N⟩ : lambdaField N) ^ m •
        TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f := by
    rw [laurentQExpansion_modularLambda_pow_mul hf m, Subfield.smul_def, smul_eq_mul,
      SubmonoidClass.coe_pow]
  rw [hsmul, Submodule.span_singleton_smul_eq (pow_ne_zero m hL).isUnit]

/-- *Clearing the pole at $`i\infty` with a power of $`\lambda`.* For every generator {lean}`f` of
$`R_2N` there is $`m` such that $`\lambda^m f` is a generator whose expansion has no negative powers
of $`t`. -/
theorem exists_modularLambda_pow_mul (hf : IsBoundedDenominatorGenerator N f) :
    ∃ m : ℕ, IsBoundedDenominatorGenerator N ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) ∧
      0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
        ((fun τ : ℍ ↦ modularLambda τ) ^ m * f)).orderTop := by
  have hgen (m : ℕ) := ((isBoundedDenominatorGenerator_modularLambda N).pow m).mul hf
  obtain ⟨L, hLdef⟩ : ∃ L, TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
      (fun τ ↦ modularLambda τ) = L := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F, TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f = F :=
    ⟨_, rfl⟩
  have hexp (m : ℕ) : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
      ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) = L ^ m * F := by
    rw [laurentQExpansion_modularLambda_pow_mul hf m, hLdef, hFdef]
  rcases eq_or_ne F 0 with hF | hF
  · refine ⟨0, hgen 0, ?_⟩
    rw [hexp, hF, mul_zero, HahnSeries.orderTop_zero]
    exact le_top
  have hL : L ≠ 0 := hLdef ▸ (transcendental_laurentQExpansion_modularLambda N).ne_zero
  have hLo : L.order = ((N : ℕ) : ℤ) := hLdef ▸ order_laurentQExpansion_modularLambda N
  have hLm (m : ℕ) : (L ^ m).orderTop = ((m * N : ℤ) : WithTop ℤ) := by
    rw [TauCeti.laurentSeries_orderTop_pow_of_ne_zero m hL, hLo]
  refine ⟨(-F.order).toNat, hgen _, ?_⟩
  rw [hexp, HahnSeries.orderTop_mul, hLm, ← HahnSeries.order_eq_orderTop_of_ne_zero hF,
    ← WithTop.coe_add, WithTop.coe_nonneg]
  have hN : (1 : ℤ) ≤ (N : ℕ) := by
    have := N.pos
    omega
  nlinarith [Int.self_le_toNat (-F.order), Int.natCast_nonneg (-F.order).toNat]

end IsBoundedDenominatorGenerator

end TauCeti.ModularForm
