/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import scripts.DocRoles

set_option doc.verso true

/-!
# The real mixed model of an adapted point

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`, let
$`T_{\xi}`, $`\xi \in \mathbb{A}^p`, be a family of bounded maps
$`\mathcal{S}(V) \to \mathcal{S}(V_0)` with the mixed law of $`D` (for instance the slices), and let
$`g` be adapted to $`t \in \operatorname{GL}_p(\mathbb{A})`, with $`F` the frames of $`D` seen from
$`g` and scaled by $`t`. Write $`v \otimes f` for the real insertion of a Fock vector $`v` of the
real coordinates into $`f \in \mathcal{S}(V)` and $`pr_{\infty} f = e \otimes f` for the real
projection.

Since the real part of $`F` is unitary, a real vector is $`F` applied to its frame coordinates
({name}`TauCeti.IsotropicSplitting.IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt`). The mixed law
in these coordinates and the Gaussian of the real vacuum compute
$`T_0(\omega(g)(\varrho(y) e \otimes f))` for every real $`y`, which gives a bounded map $`L`
between the Fock spaces of the real coordinates of $`V` and $`V_0` with
$`T_0(\omega(g)(v \otimes f)) = L v \otimes T_0(\omega(g) pr_{\infty} f)` and $`L e = e`. When
$`T_0 \ne 0`, the maps $`v \mapsto L(\varrho(\Phi(F_l) a) v)` and the real matrices of the blocks of
$`F` form a mixed model, and in it
$`T_{(t^{-1})^* x}(\omega(g)(v \otimes f)) = v[\kappa^{-1} x_{\infty}] \otimes T_{(t^{-1})\cdot(0, x_f)}(\omega(g) pr_{\infty} f)`:
the slices separate into a real part, read in the mixed model, and a finite part.

## Main definitions

* {forward}`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`: the real mixed model of an adapted
  point.
* {forward}`TauCeti.IsotropicSplitting.adelicInvStar`: the adelic matrix $`(t^{-1})^*` that moves
  the index of the slices.

## Main results

* {forward}`TauCeti.IsotropicSplitting.IsAdapted.apply_zero_dataWeilRep_dataHeisenbergRep_realVec_projReal`:
  the mixed law on $`\varrho(\operatorname{realVec}(y)) pr_{\infty} f` in the frame coordinates of
  $`y`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.exists_apply_zero_dataWeilRep_realIntegrated_eq`:
  there is $`L` with $`L e = e` and
  $`T_0(\omega(g)(v \otimes f)) = L v \otimes T_0(\omega(g) pr_{\infty} f)`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal`:
  for $`T_0 \ne 0`, $`v` is determined by $`v \otimes T_0(\omega(g) pr_{\infty} e)` for the vacuum
  $`e`.
* {forward}`TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_realIntegrated_of_forall`: for
  any such $`L`,
  $`T_{(t^{-1})^* x}(\omega(g)(v \otimes f)) = L(\varrho(\Phi(F_l) \kappa^{-1} x_{\infty}) v) \otimes T_{(t^{-1})\cdot(0, x_f)}(\omega(g) pr_{\infty} f)`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_realIntegrated`,
  {forward}`TauCeti.IsotropicSplitting.IsAdapted.apply_zero_dataWeilRep_realIntegrated`: the slices
  and the zero point of $`v \otimes f` in the real mixed model.

## References

Ported from the source's lemma on the existence of the real integrated map at the zero point in
[src/Lib/Weil/MixedModel/RealTheta.lean][RealTheta] and from the source's lemma that the vector is
determined by the integrated zero term, the source's mixed model (here
{forward}`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`), the source's lemma on the zero term of
an integrated vector and the source's lemma on the slices of an integrated vector in
[src/Lib/Weil/MixedModel/Slices.lean][Slices] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The source states the mixed model for the slices at the point
$`1`; here it holds for every family with the mixed law, nonzero at $`0`, at every adapted point.
The equation $`L e = e` is added here.

[RealTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/RealTheta.lean
[Slices]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/Slices.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}

omit [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [DecidableEq p] in
/-- The adelic matrix $`(t^{-1})^* = ((t_{\infty}^{-1})^{H}, (t_f^{-1})^{H})` of
$`t \in \operatorname{GL}_p(\mathbb{A})`, which moves the index of the slices. -/
abbrev adelicInvStar (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
  ((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ)

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  [DecidableEq (InfinitePlace E)]

include h₄ h₇ in
/-- If {lean}`T` has the mixed law of {lean}`D`, {lean}`g` is adapted to {lean}`t` and $`T_0 \ne 0`,
then a Fock vector {lean}`v` is determined by the vector $`v \otimes T_0(\omega(g) pr_{\infty} e)`
for the vacuum $`e` of $`\mathcal{S}(V)`. -/
theorem IsAdapted.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    {v v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    (h : W.realIntegrated s₀ v (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataVacuum s)))) =
      W.realIntegrated s₀ v' (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataVacuum s))))) :
    v = v' := by
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  have hc0 := hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT0 hc
  have h_vac : T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataVacuum s))) =
      c • W.dataVacuum s₀ := by
    rw [projReal_dataVacuum, hc, map_zero, (W.isVacuum_adelicVacuum (1 : p → ℤˣ)).apply_zero,
      norm_one, Complex.ofReal_one, one_pow, mul_one]
  refine sub_eq_zero.1 (W.eq_zero_of_realIntegrated_eq_zero s₀ (f := c • W.dataVacuum s₀) ?_ ?_)
  · rw [map_smul, projReal_dataVacuum]
    exact smul_ne_zero hc0 (W.dataVacuum_ne_zero s₀)
  · rw [map_sub, ← h_vac]
    exact sub_eq_zero.2 h

include h₄ h₇ in
/-- *The mixed law on the real projection.* Let {lean}`T` have the mixed law of {lean}`D`, let
{lean}`g` be adapted to {lean}`t`, and let $`c = \Phi(F_l)^{H} y`, $`b = \Phi(F_k)^{H} y` and
$`w = \Phi(F_\iota)^{H} y` be the frame coordinates of a real vector {lean}`y`. Then
$`T_0(\omega(g) \varrho(\operatorname{realVec}(y)) pr_{\infty} f) = \beta_1(c, b) e(c)^2 \cdot \varrho(\operatorname{realVec}(w)) pr_{\infty}(T_0(\omega(g) pr_{\infty} f))`,
for the Gaussian $`e`. -/
theorem IsAdapted.apply_zero_dataWeilRep_dataHeisenbergRep_realVec_projReal
    (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (y : InfinitePlace E × n → ℂ)
    (f : W.spaceOfData s) :
    T 0 (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s (W.realVec y) (W.projReal s f))) =
      (Fock.heisenbergDatum 1 ((Φ.realMatrixL (D.adelicFramesAt g t).1)ᴴ *ᵥ y)
          ((Φ.realMatrixK (D.adelicFramesAt g t).1)ᴴ *ᵥ y) *
        Fock.gaussian _ ((Φ.realMatrixL (D.adelicFramesAt g t).1)ᴴ *ᵥ y) ^ 2) •
        W.dataHeisenbergRep s₀ (W.realVec ((Φ.realMatrixI (D.adelicFramesAt g t).1)ᴴ *ᵥ y))
          (W.projReal s₀ (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f)))) := by
  have h_law := hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt D g t W h₄ h₇ 0
    (W.realVec ((Φ.realMatrixL (D.adelicFramesAt g t).1)ᴴ *ᵥ y))
    (W.realVec ((Φ.realMatrixK (D.adelicFramesAt g t).1)ᴴ *ᵥ y))
    (W.realVec ((Φ.realMatrixI (D.adelicFramesAt g t).1)ᴴ *ᵥ y)) (W.projReal s f)
  rw [← hg.realVec_eq_adelicMulVec_adelicFramesAt W, zero_add, zero_add,
    hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT, adelicHeisenbergDatum_realVec,
    Fock.blockSign_one, map_smul, smul_smul] at h_law
  rwa [map_zero] at h_law

include h₄ h₇ in
/-- *The real insertion under a mixed law.* If {lean}`T` has the mixed law of {lean}`D` and
{lean}`g` is adapted to {lean}`t`, there is a bounded map $`L` between the Fock spaces of the real
coordinates of {lean}`V` and {lean}`V₀` with $`L e = e` and
$`T_0(\omega(g)(v \otimes f)) = L v \otimes T_0(\omega(g) pr_{\infty} f)` for all $`v` and $`f`. -/
theorem IsAdapted.exists_apply_zero_dataWeilRep_realIntegrated_eq (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) :
    ∃ L : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀),
      L ReproducingModel.vacuum = ReproducingModel.vacuum ∧
      ∀ v f, T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  by_cases hT0 : T 0 = 0
  · refine ⟨(ReproducingModel.innerSL ReproducingModel.vacuum).smulRight
      ReproducingModel.vacuum, ?_, fun v f ↦ by simp [hT0]⟩
    rw [ContinuousLinearMap.smulRight_apply, ReproducingModel.innerSL_vacuum,
      ReproducingModel.vacuum_apply_zero, one_smul]
  -- `ϱ(y) e ↦ T_0(ω(g) ϱ(realVec y) pr_∞ f)`: write `y = F(c, b, w)` in the frames `F` seen from
  -- `g`; the mixed law and the Gaussian of the real vacuum give the image `K y ⊗ T_0(ω(g) pr_∞ f)`.
  set F := D.adelicFramesAt g t
  set c : (InfinitePlace E × n → ℂ) → InfinitePlace E × p → ℂ := fun y ↦ (Φ.realMatrixL F.1)ᴴ *ᵥ y
  set b : (InfinitePlace E × n → ℂ) → InfinitePlace E × p → ℂ := fun y ↦ (Φ.realMatrixK F.1)ᴴ *ᵥ y
  set w : (InfinitePlace E × n → ℂ) → InfinitePlace E × n₀ → ℂ :=
    fun y ↦ (Φ.realMatrixI F.1)ᴴ *ᵥ y
  set K : (InfinitePlace E × n → ℂ) → Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀) :=
    fun y ↦ (Fock.heisenbergDatum 1 (c y) (b y) * Fock.gaussian _ (c y) ^ 2) •
      ReproducingModel.heisenbergRep (w y) ReproducingModel.vacuum
  have hK : Continuous K :=
    (((Fock.heisenbergDatum 1).continuous_apply_apply (by fun_prop) (by fun_prop)).mul
      ((Fock.continuous_gaussian.comp (by fun_prop : Continuous c)).pow 2)).smul
      (ReproducingModel.heisenbergRep.continuous_apply_apply (by fun_prop) continuous_const)
  have hKC (y) : ‖K y‖ ≤
      ‖(ReproducingModel.vacuum : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀))‖ := by
    rw [norm_smul, HeisenbergDatum.Representation.norm_apply, norm_mul, HeisenbergDatum.norm_apply,
      one_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      ((Fock.isVacuum_gaussian (ε := (1 : InfinitePlace E × p → ℤˣ))).norm_le_one (c y)))
  obtain ⟨L, hL⟩ := ReproducingModel.exists_lift
    (β := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
    (μ := Fock.measure (InfinitePlace E × n)) (e := Fock.gaussian (InfinitePlace E × n))
    (Y := W.spaceOfData s₀) hK hKC
  have h_eq (v f) : T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
    refine (hL ((W.realIntegrated s₀).flip (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))))
      (T 0 ∘L W.dataWeilRep s h₄ h₇ g ∘L (W.realIntegrated s).flip f) (fun y ↦ ?_) v).symm
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, K]
    rw [realIntegrated_heisenbergRep, ← projReal_apply,
      hg.apply_zero_dataWeilRep_dataHeisenbergRep_realVec_projReal W h₄ h₇ hT, map_smul,
      smul_apply, realIntegrated_heisenbergRep, ← projReal_apply]
  refine ⟨L, hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 ?_, h_eq⟩
  -- `T_0(ω(g) pr_∞ e)` is fixed by `pr_∞`, the real vacuum law at `a = 0`
  have h_fix := hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT 0 (W.dataVacuum s)
  rw [realVec_zero, map_zero, Fock.gaussian_zero, one_pow, one_smul] at h_fix
  rw [← h_eq, ← projReal_apply, ← projReal_apply, ← h_fix]

include h₄ h₇ in
/-- *Slices of a real insertion.* Let {lean}`T` have the mixed law of {lean}`D`, let $`g \in G(s)`
and $`t \in \operatorname{GL}_p(\mathbb{A})`, and let {lean}`L` be a map with
$`T_0(\omega(g)(v \otimes f)) = L v \otimes T_0(\omega(g) pr_{\infty} f)` for all {lean}`v` and
{lean}`f`. For $`x \in \mathbb{A}^p` with real coordinates $`a = \kappa^{-1} x_{\infty}`,
$`T_{(t^{-1})^* x}(\omega(g)(v \otimes f)) = L(\varrho(\Phi(F_l) a) v) \otimes T_{(t^{-1})\cdot(0, x_f)}(\omega(g) pr_{\infty} f)`,
where $`F_l` is the {name}`l`-block of the frames of {lean}`D` seen from {lean}`g` and scaled by
{lean}`t`. -/
theorem IsMixedLaw.apply_dataWeilRep_realIntegrated_of_forall (hT : D.IsMixedLaw W T)
    {L : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    (hL : ∀ v f, T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))))
    (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    T ((adelicInvStar t).adelicMulVec x)
        (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ (L (ReproducingModel.heisenbergRep
          (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ
            W.realCoord.symm x.1) v))
        (T ((adelicInvStar t).adelicMulVec (0, x.2))
            (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  set F := D.adelicFramesAt g t
  set a := W.realCoord.symm x.1
  set e := W.dataVacuum s
  -- moving `ϱ(F(a', 0, 0))` out of `ω(g)` translates the index by `a'`
  have h_move (ξ a' : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (h : W.spaceOfData s) :
      T ((adelicInvStar t).adelicMulVec ξ) (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s
        (F.adelicMulVec (Sum.elim (Sum.elim a'.1 0) 0, Sum.elim (Sum.elim a'.2 0) 0)) h)) =
      T ((adelicInvStar t).adelicMulVec (ξ + a')) (W.dataWeilRep s h₄ h₇ g h) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, HeisenbergDatum.apply_zero, one_smul,
      HeisenbergDatum.Representation.zero_apply] using
      hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt D g t W h₄ h₇ ξ a' 0 0 h
  have hx : (0, x.2) + W.realVec a = x := by
    rw [realVec_apply, Prod.mk_add_mk, zero_add, add_zero, ContinuousAddEquiv.apply_symm_apply]
  -- the real translate `F(realVec a, 0, 0)` is `ϱ(Φ(F_l) a)` on the Fock factor
  have h_real : W.realVec (Φ.realMatrixL F.1 *ᵥ a) =
      F.adelicMulVec (Sum.elim (Sum.elim (W.realVec a).1 0) 0,
        Sum.elim (Sum.elim (W.realVec a).2 0) 0) := by
    simpa only [realBlockVec, mulVec_zero, add_zero, realVec_zero, Prod.fst_zero,
      Prod.snd_zero] using
      W.realVec_realMatrix_mulVec_add_add F a 0 0
  -- the finite translate `X = F((0, x_f), 0, 0)` has real part `0`, so it acts on `f` only, and
  -- moving it out of `ω(g)` takes the index from `0` to `(0, x_f)`
  set X := F.adelicMulVec (Sum.elim (Sum.elim (0, x.2).1 0) 0, Sum.elim (Sum.elim (0, x.2).2 0) 0)
  have hX (u : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (h : W.spaceOfData s) :
      W.dataHeisenbergRep s X (W.realIntegrated s u h) =
        W.realIntegrated s u (W.dataHeisenbergRep s (0, X.2) h) := by
    have hX1 : X.1 = 0 := by
      simp only [X, Prod.adelicMulVec_apply, Sum.elim_zero_zero, mulVec_zero]
    rw [dataHeisenbergRep_realIntegrated, hX1, map_zero, HeisenbergDatum.Representation.zero_apply]
  have h_fin (h : W.spaceOfData s) : T 0 (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s X h)) =
      T ((adelicInvStar t).adelicMulVec (0, x.2)) (W.dataWeilRep s h₄ h₇ g h) := by
    simpa only [zero_add, map_zero] using h_move 0 (0, x.2) h
  calc T ((adelicInvStar t).adelicMulVec x) (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f))
      -- split off the real translate `realVec a` of the index
      _ = T ((adelicInvStar t).adelicMulVec (0, x.2)) (W.dataWeilRep s h₄ h₇ g
          (W.realIntegrated s (ReproducingModel.heisenbergRep (Φ.realMatrixL F.1 *ᵥ a) v) f)) := by
        rw [realIntegrated_heisenbergRep, h_real, h_move, hx]
      -- move the finite translate into `ω(g)`, landing at the index `0`
      _ = T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s
          (ReproducingModel.heisenbergRep (Φ.realMatrixL F.1 *ᵥ a) v)
          (W.dataHeisenbergRep s (0, X.2) f))) := by
        rw [← hX, h_fin]
      -- apply `L` at the index `0`
      _ = W.realIntegrated s₀ (L (ReproducingModel.heisenbergRep (Φ.realMatrixL F.1 *ᵥ a) v))
          (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataHeisenbergRep s (0, X.2) f)))) :=
        hL _ _
      -- move the finite translate back out, to the index `(0, x_f)`
      _ = _ := by
        rw [projReal_apply, ← hX, h_fin, ← projReal_apply]

include h₄ h₇ in
/-- The slices of a real insertion at real points: under the hypotheses of
{name}`IsMixedLaw.apply_dataWeilRep_realIntegrated_of_forall`,
$`T_{(t^{-1})^* \operatorname{realVec}(a)}(\omega(g)(v \otimes f)) = L(\varrho(\Phi(F_l) a) v) \otimes T_0(\omega(g) pr_{\infty} f)`.
-/
theorem IsMixedLaw.apply_dataWeilRep_realVec_realIntegrated (hT : D.IsMixedLaw W T)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    {L : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    (hL : ∀ v f, T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))))
    (a : InfinitePlace E × p → ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
    (f : W.spaceOfData s) :
    T ((adelicInvStar t).adelicMulVec
        (W.realVec a)) (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ (L (ReproducingModel.heisenbergRep
          (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a) v))
        (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  have h := hT.apply_dataWeilRep_realIntegrated_of_forall W h₄ h₇ (t := t) hL (W.realVec a) v f
  have h_real : W.realCoord.symm (W.realVec a).1 = a := by
    rw [realVec_apply, ContinuousAddEquiv.symm_apply_apply]
  have h_fin : (adelicInvStar t).adelicMulVec (0, (W.realVec a).2) = 0 := by
    rw [realVec_apply, Prod.mk_zero_zero, map_zero]
  rwa [h_real, h_fin] at h

include h₄ h₇ in
/-- *The real mixed model of an adapted point.* Let {lean}`T` have the mixed law of {lean}`D`,
$`T_0 \ne 0`, and let {lean}`g` be adapted to {lean}`t`, with $`F` the frames of {lean}`D` seen from
{lean}`g` and scaled by {lean}`t`. The real matrices $`\Phi(F_l)`, $`\Phi(F_k)`, $`\Phi(F_{\iota})`
of the blocks of $`F` and the maps $`v \mapsto L(\varrho(\Phi(F_l) a) v)`, with $`L` as in
{name}`IsAdapted.exists_apply_zero_dataWeilRep_realIntegrated_eq`, form a mixed model from the Fock
space of the real coordinates of {lean}`V` to that of {lean}`V₀`. -/
def IsAdapted.mixedModel (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    Fock.MixedModel (InfinitePlace E × p) (Fock.blockSign (InfinitePlace E) s)
      (Fock.blockSign (InfinitePlace E) s₀) where
  L := Φ.realMatrixL (D.adelicFramesAt g t).1
  K := Φ.realMatrixK (D.adelicFramesAt g t).1
  I := Φ.realMatrixI (D.adelicFramesAt g t).1
  slice a := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose ∘L
    ReproducingModel.heisenbergRep (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a)
  exists_decomp := by
    refine ⟨(Φ.realMatrixL (D.adelicFramesAt g t).1)ᴴ, (Φ.realMatrixI (D.adelicFramesAt g t).1)ᴴ,
      (Φ.realMatrixK (D.adelicFramesAt g t).1)ᴴ, fun y ↦ ?_⟩
    have h := (W.realVec_realMatrix_mulVec_add_add (D.adelicFramesAt g t) _ _ _).trans
      (hg.realVec_eq_adelicMulVec_adelicFramesAt W y).symm
    rw [realVec_apply, realVec_apply] at h
    exact W.realCoord.injective (congrArg Prod.fst h)
  slice_heisenbergRep a a' w b v := by
    obtain ⟨-, hL⟩ := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec
    refine hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 ?_
    -- `slice a` is read at the index `(t⁻¹)* realVec(a)`, and `slice (a + a')` at
    -- `(t⁻¹)* realVec(a + a')`
    have h_a := hT.apply_dataWeilRep_realVec_realIntegrated W h₄ h₇ t hL a
    have h_aa' := hT.apply_dataWeilRep_realVec_realIntegrated W h₄ h₇ t hL (a + a') v
      (W.dataVacuum s)
    -- `ϱ(L a' + I w + K b)` on the Fock factor is `ϱ(F(realVec a', realVec b, realVec w))`
    have h_ins := W.realIntegrated_heisenbergRep s
      (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a' + Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ w +
        Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b) v (W.dataVacuum s)
    rw [realVec_realMatrix_mulVec_add_add] at h_ins
    -- the frame law translates the index by `realVec a'`, acts by `realVec w` and multiplies by
    -- the phase `β₁(realVec(2 a + a'), realVec b)`
    have h_law := hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt D g t W h₄ h₇
      (W.realVec a) (W.realVec a') (W.realVec b) (W.realVec w)
      (W.realIntegrated s v (W.dataVacuum s))
    rw [← realVec_add, ← realVec_add, ← add_assoc, ← two_nsmul, adelicHeisenbergDatum_realVec,
      Fock.blockSign_one, h_aa', ← realIntegrated_heisenbergRep] at h_law
    rw [ContinuousLinearMap.comp_apply, ← h_a, h_ins, h_law, map_smul, smul_apply,
      ContinuousLinearMap.comp_apply]
  slice_vacuum a := by
    obtain ⟨-, hL⟩ := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec
    refine hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 ?_
    -- `e(a)² = exp(-|a|²)`
    have h_gauss : Fock.gaussian (InfinitePlace E × p) a ^ 2 = Complex.exp (-(star a ⬝ᵥ a)) := by
      rw [Fock.gaussian_eq_exp_star_dotProduct, sq, ← Complex.exp_add, add_halves]
    -- read `slice a e` at the index `(t⁻¹)* realVec(a)` on `e ⊗ e = pr_∞ e`, where the real vacuum
    -- law multiplies by `e(a)²`
    rw [ContinuousLinearMap.comp_apply, ← hT.apply_dataWeilRep_realVec_realIntegrated W h₄ h₇ t hL,
      ← projReal_apply, hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT, h_gauss, map_smul,
      smul_apply, projReal_apply]

/-- The directions of the real mixed model that translate the argument are the real matrix of
the {name}`l`-block of the frames seen from {lean}`g`. -/
@[simp]
theorem IsAdapted.mixedModel_L (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    (hg.mixedModel W h₄ h₇ hT hT0).L =
      Φ.realMatrixL (D.adelicFramesAt g t).1 :=
  (rfl)

/-- The directions of the real mixed model that multiply by a character are the real matrix of
the {name}`k`-block of the frames seen from {lean}`g`. -/
@[simp]
theorem IsAdapted.mixedModel_K (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    (hg.mixedModel W h₄ h₇ hT hT0).K =
      Φ.realMatrixK (D.adelicFramesAt g t).1 :=
  (rfl)

/-- The directions of the real mixed model that act on the values are the real matrix of the
core block of the frames seen from {lean}`g`. -/
@[simp]
theorem IsAdapted.mixedModel_I (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    (hg.mixedModel W h₄ h₇ hT hT0).I =
      Φ.realMatrixI (D.adelicFramesAt g t).1 :=
  (rfl)

/-- The value of the real mixed model at {lean}`a` is $`v \mapsto L(\varrho(\Phi(F_l) a) v)`. -/
theorem IsAdapted.mixedModel_slice (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    (a : InfinitePlace E × p → ℂ) :
    (hg.mixedModel W h₄ h₇ hT hT0).slice a =
      (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose ∘L
        ReproducingModel.heisenbergRep
          (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a) :=
  (rfl)

/-- *Slices in the real mixed model.* Let {lean}`T` have the mixed law of {lean}`D`, $`T_0 \ne 0`,
and let {lean}`g` be adapted to {lean}`t`. For $`x \in \mathbb{A}^p` with real coordinates
$`a = \kappa^{-1} x_{\infty}`,
$`T_{(t^{-1})^* x}(\omega(g)(v \otimes f)) = v[a] \otimes T_{(t^{-1})\cdot(0, x_f)}(\omega(g) pr_{\infty} f)`,
where $`v[a]` is the value at $`a` of {lean}`v` in the real mixed model of {lean}`g`. -/
theorem IsAdapted.apply_dataWeilRep_realIntegrated (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t)
    (hT0 : T 0 ≠ 0) (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    T ((adelicInvStar t).adelicMulVec x)
        (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ ((hg.mixedModel W h₄ h₇ hT hT0).slice (W.realCoord.symm x.1) v)
        (T ((adelicInvStar t).adelicMulVec (0, x.2))
            (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  simp only [mixedModel_slice, ContinuousLinearMap.comp_apply]
  exact hT.apply_dataWeilRep_realIntegrated_of_forall W h₄ h₇
    (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec.2 x v f

/-- *The zero point in the real mixed model.* Let {lean}`T` have the mixed law of {lean}`D`,
$`T_0 \ne 0`, and let {lean}`g` be adapted to {lean}`t`. Then
$`T_0(\omega(g)(v \otimes f)) = v[0] \otimes T_0(\omega(g) pr_{\infty} f)`, where $`v[0]` is the
value at $`0` of {lean}`v` in the real mixed model of {lean}`g`. -/
theorem IsAdapted.apply_zero_dataWeilRep_realIntegrated (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ ((hg.mixedModel W h₄ h₇ hT hT0).slice 0 v)
        (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  simpa only [map_zero, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero] using
    hg.apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0 0 v f

end IsotropicSplitting

end TauCeti
