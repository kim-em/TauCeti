/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.NamedData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Slices of local data at an adapted point

Let $`E` be a CM field with Weil data $`W`, $`A` a set of finite places disjoint from its conjugate,
and $`\pi : \mathbb{A}_f \to F` a ring homomorphism reading $`A`
($`\operatorname{ReadsAt}(O, A, \pi)`), for instance the projection to the product $`F` of the
completions at a finite set $`A`, with integers $`O`. For a Fock vector $`v` of the real coordinates
and a locally constant function $`\Psi` with compact support on $`F^n`, the *local datum*
$`v \otimes ((\Psi \circ \pi) \cdot \mathrm{vac})` ({forward}`TauCeti.WeilData.localDatum`) is the
real insertion of $`v` into the vacuum named by $`x \mapsto \Psi (\pi \circ x)` above $`A`.

Let $`D` be an isotropic splitting of $`V` over $`V_0` along $`p`, $`g` adapted to
$`t \in \operatorname{GL}_p(\mathbb{A})` with frames $`F` seen from $`g` and scaled by $`t`, and
$`T_{\xi}` a family with the mixed law of $`D`, $`T_0 \ne 0`, with
$`T_0(\omega(g)\,\mathrm{vac}) = c\,\mathrm{vac}_0`. If $`\Psi` factors in the finite frames read
through $`\pi`, that is $`\Psi(F_f^{\pi}(\pi z, w, y)) = \Pi_i 1_O(w_i) f_i(w_i) \cdot \Psi_0(y)`,
then the slice of the local datum at the point $`\kappa(a, z)` of $`\mathbb{A}^p` is a scalar times
the local datum of $`\Psi_0` and of the value $`v[a]` of $`v` in the real mixed model of $`g`:

$`T_{(t^{-1})^* \kappa(a, z)}(\omega(g)(v \otimes (\Psi \circ \pi) \cdot \mathrm{vac})) = c_z \Pi_i \int_O \psi_F(\pi(\operatorname{star}(z_i)) w) f_i(w)\, d\mu(w) \cdot v[a] \otimes (\Psi_0 \circ \pi) \cdot \mathrm{vac}_0`,

where $`c_z = c` if $`z` is integral at every place outside $`A \cup \operatorname{conj}(A)` and
$`0` otherwise, $`\psi_F = \psi_0 \circ \sigma` is the character of $`F` induced by $`\pi`
({name}`TauCeti.ReadsAt.addChar`), and $`\mu` is any left invariant measure on $`F` with
$`\mu O = 1`. The integral over the frame variable in the slice of a named datum
({name}`TauCeti.IsotropicSplitting.sliceDatum`) is carried to $`F^p` by $`\pi`
({name}`TauCeti.ReadsAt.measurePreserving_comp`), where it factors over the coordinates.

## Main definitions

* {forward}`TauCeti.WeilData.localDatum`: the local datum
  $`v \otimes ((\Psi \circ \pi) \cdot \mathrm{vac})`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.sliceDatum_comp_eq_prod_setIntegral_smul`: the slice of the
  function $`x \mapsto \Psi (\pi \circ x)` is
  $`\Pi_i \int_O \psi_F(\pi(\operatorname{star}(z_i)) w) f_i(w)\, d\mu(w)` times
  $`x \mapsto \Psi_0 (\pi \circ x)`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_localDatum`: the slice of a local
  datum.

## References

Ported from the source's definition of the local datum in
[src/Lib/Weil/DualPair/ThetaIntegrals.lean][ThetaIntegrals] and the source's lemma on the slice of a
function read at a set of places and the source's lemma on the slice of the local datum in
[src/Lib/Weil/MixedModel/Slices.lean][Slices] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The source treats the slices at the point $`1` for the fixed
volume on a semilocal field; here $`T` is any family with the mixed law at any adapted point, and
$`\mu` any left invariant measure with $`\mu O = 1`.

[ThetaIntegrals]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean
[Slices]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/Slices.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]
  {F : Type*} [Ring F] [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F}

variable (s : n → ℤˣ) in
/-- The *local datum* $`v \otimes ((\Psi \circ \pi) \cdot \mathrm{vac})`: the real insertion of the
Fock vector {lean}`v` into the vacuum named by the function $`x \mapsto \Psi (\pi \circ x)` above
{lean}`A`, for {lean}`π` reading {lean}`A`, {lean}`A` disjoint from its conjugate and {lean}`Ψ`
locally constant with compact support on $`F^n`. -/
def localDatum (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (h : ReadsAt O A π) (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) : W.spaceOfData s :=
  W.realIntegrated s v (W.schrodingerOp s hc
    ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
      (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
        (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (W.dataVacuum s))

variable (s : n → ℤˣ) in
/-- The defining formula of {name}`TauCeti.WeilData.localDatum`. -/
theorem localDatum_def (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (h : ReadsAt O A π) (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ v = W.realIntegrated s v (W.schrodingerOp s hc
      ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (W.dataVacuum s)) :=
  (rfl)

end WeilData

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {F : Type*} [Ring F] [TopologicalSpace F] [IsTopologicalRing F] [MeasurableSpace F]
  [BorelSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F} (μ : Measure F) [μ.IsAddLeftInvariant]

open scoped Classical in
/-- *The slice of a function read through {lean}`π`.* Let {lean}`π` read {lean}`A`, and {lean}`μ` be
a left invariant measure on {lean}`F` with {lean}`μ O = 1`. Suppose that the continuous function
{lean}`Ψ` on $`F^n` factors in the finite frames $`F_f` of {lean}`D` seen from {lean}`g` and scaled
by {lean}`t`, read through {lean}`π`, at the points with first part $`\pi \circ x`:
$`\Psi(F_f^{\pi}(\pi \circ x, w, y)) = \Pi_i 1_O(w_i) f_i(w_i) \cdot \Psi_0(y)`. Then the slice of
$`u \mapsto \Psi (\pi \circ u)` at {lean}`x` is
$`\Pi_i \int_O \psi_F(\pi(\operatorname{star}(x_i)) w) f_i(w)\, d\mu(w)` times
$`y \mapsto \Psi_0 (\pi \circ y)`, with $`\psi_F` the character of {lean}`F` induced by {lean}`π`.
-/
theorem sliceDatum_comp_eq_prod_setIntegral_smul (h : ReadsAt O A π) (hμ : μ O = 1)
    {Ψ : (n → F) → ℂ} (hΨ : Continuous Ψ) (Ψ₀ : (n₀ → F) → ℂ) (f : p → F → ℂ) (x : p → 𝔸ᶠ[E])
    (h_prod : ∀ (y : n₀ → F) (w : p → F),
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x) w) y) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * Ψ₀ y) :
    D.sliceDatum g t W A (fun u ↦ Ψ (π ∘ u)) x =
      (∏ i, ∫ w in (O : Set F), (h.addChar W.selfDualAddChar (π (star (x i)) * w) : ℂ) * f i w ∂μ) •
        fun y ↦ Ψ₀ (π ∘ y) := by
  -- `μ` is σ-finite, `O` being open with finite mass.
  have := h.secondCountableTopology
  have := h.isTopologicalAddGroup
  have := h.sigmaFinite μ (by rw [hμ]; exact ENNReal.one_ne_top)
  ext y
  set ψ := h.addChar W.selfDualAddChar
  set M := (D.adelicFramesAt g t).2.map π
  -- The integrand of the slice is `G ∘ (π ∘ ·)`, with `G` continuous on `F^p`.
  set G : (p → F) → ℂ := fun w ↦ (∏ i, (ψ (π (star (x i)) * w i) : ℂ)) *
    Ψ (M *ᵥ Sum.elim (Sum.elim (π ∘ x) w) (π ∘ y))
  have hψ : Continuous fun a : F ↦ (ψ a : ℂ) :=
    continuous_subtypeVal.comp (h.continuous_addChar _ W.continuous_selfDualAddChar)
  have hG : Continuous G := by
    refine (continuous_finsetProd _ fun i _ ↦
      hψ.comp (continuous_const.mul (continuous_apply i))).mul (hΨ.comp ?_)
    refine continuous_const.matrix_mulVec (continuous_pi fun j ↦ ?_)
    rcases j with (j | j) | j
    · exact continuous_const
    · exact continuous_apply j
    · exact continuous_const
  have h_integrand (b : p → 𝔸ᶠ[E]) :
      (W.selfDualAddChar (indicatorOne A * (star x ⬝ᵥ b)) : ℂ) *
        Ψ (π ∘ D.finFrameVector g t x y b) = G (π ∘ b) := by
    have h_frame : π ∘ D.finFrameVector g t x y b =
        M *ᵥ Sum.elim (Sum.elim (π ∘ x) (π ∘ b)) (π ∘ y) := by
      ext j
      rw [Function.comp_apply, finFrameVector_def, RingHom.map_mulVec, Sum.comp_elim,
        Sum.comp_elim]
    have h_char : (W.selfDualAddChar (indicatorOne A * (star x ⬝ᵥ b)) : ℂ) =
        ∏ i, (ψ (π (star (x i)) * π (b i)) : ℂ) := by
      simp only [dotProduct, Finset.mul_sum, AddChar.map_sum_eq_prod, Circle.coe_prod, ψ,
        ← map_mul, h.addChar_apply_map, Pi.star_apply]
    rw [h_frame, h_char]
    -- The two sides agree by unfolding the local definition `G`.
    rfl
  -- `G` factors over the coordinates by `h_prod`.
  have h_factor (w : p → F) : G w = (∏ i, (O : Set F).indicator
      (fun a ↦ (ψ (π (star (x i)) * a) : ℂ) * f i a) (w i)) * Ψ₀ (π ∘ y) := by
    simp only [G, M, h_prod, Set.indicator_apply, SetLike.mem_coe, mul_ite, mul_zero, ← mul_assoc,
      ← Finset.prod_mul_distrib]
  calc D.sliceDatum g t W A (fun u ↦ Ψ (π ∘ u)) x y
      = ∫ b in (integralBox (K := E) (ι := p) Aᶜ : Set (p → 𝔸ᶠ[E])), G (π ∘ b)
          ∂finiteVectorMeasure (𝓞 E) E p := by
        simp only [sliceDatum_apply, h_integrand]
    _ = ∫ w, G w ∂Measure.pi fun _ : p ↦ μ :=
        (h.measurePreserving_comp μ hμ).hasLaw.integral_comp hG.aestronglyMeasurable
    _ = _ := by
        simp only [h_factor, integral_mul_const, integral_fintype_prod_eq_prod,
          integral_indicator h.isOpen.measurableSet, Pi.smul_apply, smul_eq_mul]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

include h₄ h₇ in
open scoped Classical in
/-- *The slice of a local datum.* Let {lean}`T` have the mixed law of {lean}`D`, $`T_0 \ne 0`,
{lean}`g` be adapted to {lean}`t`, and $`T_0(\omega(g)\,\mathrm{vac}) = c\,\mathrm{vac}_0`. Let
{lean}`π` read {lean}`A`, with {lean}`A` disjoint from its conjugate, and {lean}`μ` be a left
invariant measure on {lean}`F` with {lean}`μ O = 1`. Suppose that {lean}`Ψ` factors in the finite
frames $`F_f` of {lean}`D` seen from {lean}`g` and scaled by {lean}`t`, read through {lean}`π`, at
the points with first part $`\pi \circ z`:
$`\Psi(F_f^{\pi}(\pi \circ z, w, y)) = \Pi_i 1_O(w_i) f_i(w_i) \cdot \Psi_0(y)`. Then
$`T_{(t^{-1})^* \kappa(a, z)}(\omega(g)(v \otimes (\Psi \circ \pi) \cdot \mathrm{vac}))` is
$`c_z \Pi_i \int_O \psi_F(\pi(\operatorname{star}(z_i)) w) f_i(w)\, d\mu(w)` times the local datum
$`v[a] \otimes (\Psi_0 \circ \pi) \cdot \mathrm{vac}_0`, where $`c_z = c` if {lean}`z` is integral
at every place outside $`A \cup \operatorname{conj}(A)` and $`0` otherwise, $`\psi_F` is the
character of {lean}`F` induced by {lean}`π`, and $`v[a]` is the value of {lean}`v` at {lean}`a` in
the real mixed model of {lean}`g`. -/
theorem IsAdapted.apply_dataWeilRep_localDatum [DecidableEq (InfinitePlace E)]
    (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (hμ : μ O = 1) {c : ℂ}
    (hcD : T 0 (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) = c • W.dataVacuum s₀)
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (Ψ₀ : LocallyConstant.compactlySupported ℂ (n₀ → F) ℂ) (f : p → F → ℂ)
    (a : InfinitePlace E × p → ℂ) (z : p → 𝔸ᶠ[E])
    (h_prod : ∀ (y : n₀ → F) (w : p → F),
      Ψ.val ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ z) w) y) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * Ψ₀.val y)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    T ((adelicInvStar t).adelicMulVec (W.coordEquiv (a, z)))
        (W.dataWeilRep s h₄ h₇ g (W.localDatum s hc h Ψ v)) =
      ((if z ∈ integralBox (K := E) (A ∪ conjPlace ⁻¹' A)ᶜ then c else 0) *
          ∏ i, ∫ w in (O : Set F),
            (h.addChar W.selfDualAddChar (π (star (z i)) * w) : ℂ) * f i w ∂μ) •
        W.localDatum s₀ hc h Ψ₀ ((hg.mixedModel W h₄ h₇ hT hT0).slice a v) := by
  set k := ∏ i, ∫ w in (O : Set F),
    (h.addChar W.selfDualAddChar (π (star (z i)) * w) : ℂ) * f i w ∂μ
  have hΨ := h.isSchwartzBruhatAbove_comp (Φ := Ψ.val) Ψ.val.isLocallyConstant
    (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  -- The named vacuum lies in the finite part, so the real mixed model splits off `v[a]`.
  have h_fin := W.projReal_eq_self_of_mem_finitePart s (W.schrodingerOp_mem_finitePart hc
    ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc hΨ⟩
    (W.dataVacuum_mem_finitePart s))
  -- The real coordinate of `κ(a, z)` is `a` and its finite part is that of `finVec z`.
  have h_re : W.realCoord.symm (W.coordEquiv (a, z)).1 = a := by
    rw [coordEquiv_apply, ContinuousAddEquiv.symm_apply_apply]
  have h_idx : ((0 : p → InfiniteAdeleRing E), (W.coordEquiv (a, z)).2) = W.finVec z := by
    rw [finVec_eq_coordEquiv, coordEquiv_apply, coordEquiv_apply, map_zero]
  -- The slice of the function `x ↦ Ψ (π ∘ x)` is `k` times `x ↦ Ψ₀ (π ∘ x)`.
  have h_slice : (⟨D.sliceDatum g t W A (fun x ↦ Ψ.val (π ∘ x)) z,
      W.mem_range_schrodingerCombination hc (hg.isSchwartzBruhatAbove_sliceDatum W A hc hΨ z)⟩ :
        LinearMap.range (W.schrodingerCombination (n := n₀) A)) =
      k • ⟨fun x ↦ Ψ₀.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ₀.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ₀.property))⟩ :=
    Subtype.ext (sliceDatum_comp_eq_prod_setIntegral_smul W μ h hμ Ψ.val.continuous
      (fun y ↦ Ψ₀.val y) f z h_prod)
  -- The moved vacuum at the index `z − e_U z = e_{Uᶜ} z`, `U = A ∪ conj A`, is `c vac₀` exactly
  -- when `z` is integral outside `U`.
  have h_vac : T ((adelicInvStar t).adelicMulVec
      (W.finVec (z - projectPlaces (A ∪ conjPlace ⁻¹' A) z)))
        (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (if z ∈ integralBox (K := E) (A ∪ conjPlace ⁻¹' A)ᶜ then c else 0) • W.dataVacuum s₀ := by
    have h_sub : z - projectPlaces (A ∪ conjPlace ⁻¹' A) z =
        projectPlaces (A ∪ conjPlace ⁻¹' A)ᶜ z := by
      rw [projectPlaces_eq_smul, projectPlaces_eq_smul, ← one_sub_indicatorOne, sub_smul,
        one_smul]
    rw [h_sub, hg.apply_dataWeilRep_dataVacuum_finVec W h₄ h₇ hT hcD,
      mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles]
  -- The real mixed model splits off `v[a]`; the named vacuum then has slice `k` times that of
  -- `Ψ₀`, at the moved vacuum.
  rw [localDatum_def, hg.apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0, h_re, h_fin, h_idx,
    hg.apply_dataWeilRep_schrodingerOp W A h₄ h₇ hT hc hΨ, projOn_dataVacuum, h_slice, h_vac]
  simp only [map_smul, _root_.smul_apply, smul_smul, localDatum_def]

end IsotropicSplitting

end TauCeti
