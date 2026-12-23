/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior estimates for elliptic pseudodifferential operators

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` with compact spatial support, with values in
operators continuous $`\mathbb{C}`-linear maps from $`V` to $`W` between complex Hilbert spaces, and
let $`\varphi` be a compactly supported Schwartz function. Suppose that $`a` is elliptic near the
support of $`\varphi`, in the sense that a symbol $`e` of order $`-m` is a left inverse of
$`a(x, \xi)` at all large frequencies $`\|\xi\| \ge R` and all positions $`x` near
$`\operatorname{tsupport}(\varphi)`. Then for all real $`r \le s` there is a constant $`C` with

$`\|\varphi u\|_{H^s} \le C (\|\operatorname{Op}(a) u\|_{H^{s - m}} + \|u\|_{H^r})` for all
$`u \in H^s(\mathbb{R}^n; V)`

({forward}`TauCeti.Symbol.exists_norm_smulLeftCLM_le_of_eventually_comp_eq_id`). The norm of
$`\varphi u` in $`H^s` is controlled by the norm of $`\operatorname{Op}(a) u` in $`H^{s - m}`: near
$`\operatorname{tsupport}(\varphi)`, the $`m` derivatives that $`\operatorname{Op}(a)` loses are
recovered, up to an arbitrarily weak norm of $`u`. This is the estimate behind local elliptic
regularity. The typical case is a symbol $`a` agreeing near $`\operatorname{tsupport}(\varphi)` with
a symbol $`p` elliptic above some radius ({name}`TauCeti.Symbol.IsEllipticAbove`), such as the
localization $`a = \psi p` by a function $`\psi` equal to $`1` near
$`\operatorname{tsupport}(\varphi)`, so that $`\operatorname{Op}(a) u = \psi \operatorname{Op}(p) u`
({forward}`TauCeti.Symbol.IsEllipticAbove.exists_norm_smulLeftCLM_le`). Only a left inverse of the
symbol is needed: the estimate holds for injectively elliptic symbols, between fibres of different
dimensions.

## Proof outline

The symbol $`q = \varphi e` of order $`-m` is a parametrix of $`a` near
$`\operatorname{tsupport}(\varphi)`: by the composition expansion,
$`q \# a = \varphi + (q \circ a - \varphi) + (q \# a - q \circ a)`, where $`q \circ a - \varphi`
vanishes at large frequencies, hence is smoothing, and $`q \# a - q \circ a` has order $`-1`
({name}`TauCeti.Symbol.sharp_eq_comp_add_sharpRemainder_one`). Since
$`\operatorname{Op}(q \# a) = \operatorname{Op}(q) \circ \operatorname{Op}(a)`
({name}`TauCeti.Symbol.toDistr_quantizeSobolev_sharp`), this gives
$`\|\varphi u\|_{H^s} \le C (\|\operatorname{Op}(a) u\|_{H^{s - m}} + \|\operatorname{Op}(q \# a - q \circ a) u\|_{H^s} + \|u\|_{H^r})`.
The symbol $`q \# a - q \circ a` vanishes outside $`\operatorname{tsupport}(\varphi)`, so by
locality modulo smoothing operators
({name}`TauCeti.Symbol.exists_norm_quantizeSobolev_le_smulLeftCLM`) its term is bounded by
$`\|\chi u\|` in $`H^{s - 1}` for a cutoff $`\chi` equal to $`1` near
$`\operatorname{tsupport}(\varphi)`, plus $`\|u\|_{H^r}`. The same estimate for $`\chi` in place of
$`\varphi`, at the order $`s - 1`, closes an induction on the number of derivatives $`s - r` to
recover.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (4.6)–(4.11).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open BesselPotentialSpace
open scoped SchwartzMap BesselPotentialSpace ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m R : ℝ}
  {a : Symbol n V W m} {e : Symbol n W V (-m)}

/-- One step of the interior estimate: the parametrix $`q = \varphi e` of {lean}`a` gives
$`\|\varphi u\|_{H^s} \le C (\|\operatorname{Op}(a) u\|_{H^{s - m}} + \|\chi u\|_{H^{s - 1}} + \|u\|_{H^r})`
for a cutoff {lean}`χ` equal to $`1` near {lean}`tsupport φ`. -/
private theorem exists_norm_smulLeftCLM_le_step (ha : a.HasCompactSpatialSupport)
    {U : Set (CoordinateSpace n)}
    (he : ∀ x ∈ U, ∀ ξ, R ≤ ‖ξ‖ → e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {φ χ : 𝓢(CoordinateSpace n, ℂ)} (hφU : tsupport φ ⊆ U)
    (hχ : HasCompactSupport χ) (hχφ : ∀ᶠ x in 𝓝ˢ (tsupport φ), χ x = 1) {r s : ℝ}
    (hrs : r ≤ s) :
    ∃ C, ∀ u : H^{s}(CoordinateSpace n, V), ‖smulLeftCLM s φ u‖ ≤
      C * (‖a.quantizeSobolev ha s u‖ +
        ‖smulLeftCLM (s - 1) χ (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u)‖ +
          ‖BesselPotentialSpace.inclusion hrs u‖) := by
  obtain ⟨q, hq, sm, hsmK, rem, hremK, hsm, -, hrem0, hid⟩ :=
    exists_isSmoothing_toDistr_smulLeftCLM_eq_quantizeSobolev_sub_sub ha he hφU
  obtain ⟨C₁, hC₁⟩ := exists_norm_quantizeSobolev_le_smulLeftCLM hremK hrem0 hχ hχφ
    (min_le_right r (s - 1))
  obtain ⟨T, hT⟩ := hsm.exists_continuousLinearMap_toDistr_quantizeSobolev_eq hsmK r s
  refine ⟨‖q.quantizeSobolev hq (s - m)‖ + ‖T‖ + max C₁ 0, fun u ↦ ?_⟩
  set v := BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u
  set w := T (BesselPotentialSpace.inclusion hrs u)
  have hw := hT (toDistr_inclusion hrs u).symm
  have hwle : ‖w‖ ≤ ‖T‖ * ‖BesselPotentialSpace.inclusion hrs u‖ := T.le_opNorm _
  -- `φ u = Op(q) (Op(a) u) - w - Op(rem) u`, where `w = Op(sm) u`.
  have hφu : smulLeftCLM s φ u =
      BesselPotentialSpace.inclusion (le_of_eq (by ring))
          (q.quantizeSobolev hq (s - m) (a.quantizeSobolev ha s u)) - w -
        BesselPotentialSpace.inclusion (le_of_eq (by ring))
          (rem.quantizeSobolev hremK (s - 1) v) := by
    refine BesselPotentialSpace.ext ?_
    rw [hid s u, toDistr_sub, toDistr_sub, toDistr_inclusion, toDistr_inclusion, ← hw,
      toDistr_quantizeSobolev_congr rfl hremK hremK (toDistr_inclusion _ u).symm]
  have hZ : ‖rem.quantizeSobolev hremK (s - 1) v‖ ≤
      max C₁ 0 * (‖smulLeftCLM (s - 1) χ v‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
    refine (hC₁ v).trans ?_
    have h : ‖BesselPotentialSpace.inclusion (min_le_right r (s - 1)) v‖ ≤
        ‖BesselPotentialSpace.inclusion hrs u‖ :=
      norm_le_of_toDistr_eq (min_le_left r (s - 1)) (by simp [v])
    gcongr
    exact le_max_left _ _
  have hX := (q.quantizeSobolev hq (s - m)).le_opNorm (a.quantizeSobolev ha s u)
  rw [hφu]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_inclusion_apply_le _ _).trans hX) hwle))
      ((norm_inclusion_apply_le _ _).trans hZ)).trans ?_)
  nlinarith [le_max_right C₁ 0, norm_nonneg (q.quantizeSobolev hq (s - m)), norm_nonneg T,
    norm_nonneg (a.quantizeSobolev ha s u), norm_nonneg (smulLeftCLM (s - 1) χ v),
    norm_nonneg (BesselPotentialSpace.inclusion hrs u)]

/-- The interior estimate, by induction on the number $`k \ge s - r` of derivatives to recover. -/
private theorem exists_norm_smulLeftCLM_le_of_sub_le (ha : a.HasCompactSpatialSupport)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    (he : ∀ x ∈ U, ∀ ξ, R ≤ ‖ξ‖ → e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    (r : ℝ) (k : ℕ) :
    ∀ (s : ℝ) (hrs : r ≤ s), s - r ≤ k → ∀ {φ : 𝓢(CoordinateSpace n, ℂ)},
      HasCompactSupport φ → tsupport φ ⊆ U → ∃ C, ∀ u : H^{s}(CoordinateSpace n, V),
        ‖smulLeftCLM s φ u‖ ≤
          C * (‖a.quantizeSobolev ha s u‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
  induction k with
  | zero =>
    intro s hrs hsr φ _ _
    refine ⟨‖(smulLeftCLM s φ : H^{s}(CoordinateSpace n, V) →L[ℂ] _)‖, fun u ↦ ?_⟩
    have h : ‖u‖ ≤ ‖BesselPotentialSpace.inclusion hrs u‖ :=
      norm_le_of_toDistr_eq (by push_cast at hsr; linarith) (toDistr_inclusion hrs u)
    calc ‖smulLeftCLM s φ u‖ ≤ ‖(smulLeftCLM s φ : H^{s}(CoordinateSpace n, V) →L[ℂ] _)‖ * ‖u‖ :=
          (smulLeftCLM s φ).le_opNorm u
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (norm_nonneg _) |>.trans' h
  | succ k ih =>
    intro s hrs hsr φ hφ hφU
    obtain ⟨χ, hχ, hχU, hχφ⟩ := hφ.isCompact.exists_schwartzMap_cutoff hU hφU
    obtain ⟨C₁, hC₁⟩ := exists_norm_smulLeftCLM_le_step ha he hφU hχ hχφ hrs
    -- It remains to bound `χ u` in `H^{s - 1}`.
    obtain ⟨C₂, hC₂⟩ : ∃ C₂, ∀ u : H^{s}(CoordinateSpace n, V),
        ‖smulLeftCLM (s - 1) χ (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u)‖ ≤
          C₂ * (‖a.quantizeSobolev ha s u‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
      rcases le_or_gt r (s - 1) with hr | hr
      · obtain ⟨C, hC⟩ := ih (s - 1) hr (by push_cast at hsr; linarith) hχ hχU
        refine ⟨max C 0, fun u ↦ (hC _).trans ?_⟩
        have hP : ‖a.quantizeSobolev ha (s - 1)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u)‖ ≤
              ‖a.quantizeSobolev ha s u‖ :=
          norm_le_of_toDistr_eq (by linarith)
            (toDistr_quantizeSobolev_congr rfl ha ha (toDistr_inclusion _ u).symm)
        rw [BesselPotentialSpace.inclusion_inclusion]
        gcongr
        · exact le_max_left _ _
      · refine ⟨‖(smulLeftCLM (s - 1) χ : H^{s - 1}(CoordinateSpace n, V) →L[ℂ] _)‖,
          fun u ↦ ((smulLeftCLM (s - 1) χ).le_opNorm _).trans ?_⟩
        have h : ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u‖ ≤
            ‖BesselPotentialSpace.inclusion hrs u‖ :=
          norm_le_of_toDistr_eq hr.le (by simp)
        gcongr
        exact le_add_of_nonneg_left (norm_nonneg _) |>.trans' h
    refine ⟨max C₁ 0 * (1 + max C₂ 0), fun u ↦ (hC₁ u).trans ?_⟩
    have hB := (hC₂ u).trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    nlinarith [le_max_left C₁ 0, le_max_right C₁ 0, le_max_right C₂ 0,
      norm_nonneg (a.quantizeSobolev ha s u), norm_nonneg (BesselPotentialSpace.inclusion hrs u),
      norm_nonneg
        (smulLeftCLM (s - 1) χ (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u))]

/-- *Interior elliptic estimate.* Let {lean}`a` be a symbol of order {lean}`m` with compact spatial
support, and {lean}`φ` a compactly supported Schwartz function. If a symbol {lean}`e` of order $`-m`
is a left inverse of $`a(x, \xi)` at all frequencies $`\|\xi\| \ge R` and all positions $`x` in a
neighbourhood of {lean}`tsupport φ`, then for all real $`r \le s` there is $`C` with

$`\|\varphi u\|_{H^s} \le C (\|\operatorname{Op}(a) u\|_{H^{s - m}} + \|u\|_{H^r})` for every
$`u \in H^s(\mathbb{R}^n; V)`. -/
theorem exists_norm_smulLeftCLM_le_of_eventually_comp_eq_id (ha : a.HasCompactSpatialSupport)
    {φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : HasCompactSupport φ)
    (he : ∀ᶠ x in 𝓝ˢ (tsupport φ), ∀ ξ, R ≤ ‖ξ‖ →
      e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {r s : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ u : H^{s}(CoordinateSpace n, V),
      ‖smulLeftCLM s φ u‖ ≤
        C * (‖a.quantizeSobolev ha s u‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
  obtain ⟨U, hU, hφU, heU⟩ := eventually_nhdsSet_iff_exists.1 he
  exact exists_norm_smulLeftCLM_le_of_sub_le ha hU heU r ⌈s - r⌉₊ s hrs (Nat.le_ceil _) hφ hφU

/-- *Interior estimate for elliptic operators.* Let {lean}`p` be a symbol of order {lean}`m`
elliptic above some radius, {lean}`φ` a compactly supported Schwartz function, and {lean}`a` a
symbol with compact spatial support that agrees with {lean}`p` on a neighbourhood of
{lean}`tsupport φ`, for instance the localization $`a = \psi p` by a function $`\psi` equal to $`1`
near {lean}`tsupport φ`, so that $`\operatorname{Op}(a) = \psi \operatorname{Op}(p)`. Then for all
real $`r \le s` there is $`C` with

$`\|\varphi u\|_{H^s} \le C (\|\operatorname{Op}(a) u\|_{H^{s - m}} + \|u\|_{H^r})` for every
$`u \in H^s(\mathbb{R}^n; V)`. -/
theorem IsEllipticAbove.exists_norm_smulLeftCLM_le {p : Symbol n V W m} (hp : p.IsEllipticAbove R)
    (ha : a.HasCompactSpatialSupport) {φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : HasCompactSupport φ)
    (hap : ∀ᶠ x in 𝓝ˢ (tsupport φ), ∀ ξ, a.coefficient (x, ξ) = p.coefficient (x, ξ))
    {r s : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ u : H^{s}(CoordinateSpace n, V),
      ‖smulLeftCLM s φ u‖ ≤
        C * (‖a.quantizeSobolev ha s u‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
  obtain ⟨e, R', he⟩ := exists_isEllipticAbove_iff.1 ⟨R, hp⟩
  refine exists_norm_smulLeftCLM_le_of_eventually_comp_eq_id (e := e) (R := R') ha hφ
    (hap.mono fun x hx ξ hξ ↦ ?_) hrs
  rw [hx]
  exact (he x ξ hξ).1

end Symbol

end TauCeti
