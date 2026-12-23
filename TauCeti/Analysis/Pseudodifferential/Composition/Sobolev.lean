/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition of quantizations on Sobolev spaces

For symbols $`a` and $`b` of orders $`m'` and $`m` with compact spatial support, the composition
symbol $`a \# b` ({name}`TauCeti.Symbol.sharp`) quantizes on Schwartz functions to
$`\operatorname{Op}(a) \circ \operatorname{Op}(b)`
({name}`TauCeti.Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue`). This file transfers
this to the bounded extensions $`H^s \to H^{s - m}` of {name}`TauCeti.Symbol.quantizeSobolev`: the
operator $`\operatorname{Op}(a \# b) : H^s \to H^{s - (m' + m)}` is
$`\operatorname{Op}(a) \circ \operatorname{Op}(b)`, as maps of tempered distributions
({forward}`TauCeti.Symbol.toDistr_quantizeSobolev_sharp`). In particular, multiplying
$`\operatorname{Op}(a) v` by a compactly supported Schwartz function $`\psi` gives
$`\operatorname{Op}(\psi \# a) v` ({forward}`TauCeti.Symbol.smulLeftCLM_toDistr_quantizeSobolev`),
so $`\psi \operatorname{Op}(a) = \operatorname{Op}(\psi a)` as operators $`H^t \to H^{t - m}`
({forward}`TauCeti.Symbol.smulLeftCLM_comp_quantizeSobolev_eq_quantizeSobolev_smulLeft`).

Combined with the locality of the composition symbol
({name}`TauCeti.Symbol.isSmoothing_sharp_sub_comp`), this shows that $`\operatorname{Op}(c) v` only
depends on $`v` near the positions where the symbol $`c` does not vanish, up to a smoothing
operator: if $`c` has compact spatial support and vanishes outside $`K`, and $`\chi` is a compactly
supported Schwartz function equal to $`1` on a neighbourhood of $`K`, then
$`\operatorname{Op}(c) v = \operatorname{Op}(c) (\chi v) + \operatorname{Op}(e) v` for a smoothing
symbol $`e`
({forward}`TauCeti.Symbol.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add`)
and hence $`\|\operatorname{Op}(c) v\|_{H^{t - m}} \le C (\|\chi v\|_{H^t} + \|v\|_{H^r})` for every
$`r \le t` ({forward}`TauCeti.Symbol.exists_norm_quantizeSobolev_le_smulLeftCLM`). Estimates of this
form localize the lower order terms in elliptic estimates. In the same situation
$`\operatorname{Op}(c) v - \operatorname{Op}(c) (\chi v)` lies in every $`H^r`
({forward}`TauCeti.Symbol.memSobolev_toDistr_quantizeSobolev_sub_quantizeSobolev_smulLeftCLM`), so
$`\operatorname{Op}(c) v` is as regular as $`\chi v` allows.

If a symbol $`e` of order $`-m` is a left inverse of $`a(x, \xi)` at all large frequencies and all
positions $`x` near the support of a Schwartz function $`\varphi`, then the symbol $`q = \varphi e`
is a local parametrix of $`a`:
$`\varphi u = \operatorname{Op}(q) (\operatorname{Op}(a) u) - \operatorname{Op}(\mathrm{sm}) u - \operatorname{Op}(\mathrm{rem}) u`
on every $`H^s`, with $`\mathrm{sm}` smoothing and $`\mathrm{rem}` of order $`-1`, both $`q` and
$`\mathrm{rem}` vanishing outside $`\operatorname{tsupport}(\varphi)`
({forward}`TauCeti.Symbol.exists_isSmoothing_toDistr_smulLeftCLM_eq_quantizeSobolev_sub_sub`). This
identity underlies the interior estimates and interior regularity of elliptic operators.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (2.5)–(2.7) and (3.31).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open scoped SchwartzMap BesselPotentialSpace ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-- *Composition of quantizations on Sobolev spaces.* For symbols {lean}`a` and {lean}`b` with
compact spatial support, the operator $`\operatorname{Op}(a \# b) : H^s \to H^{s - (m' + m)}` is the
composition of $`\operatorname{Op}(b) : H^s \to H^{s - m}` and
$`\operatorname{Op}(a) : H^{s - m} \to H^{s - m - m'}`. -/
theorem toDistr_quantizeSobolev_sharp {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    ((a.sharp b hb).quantizeSobolev (ha.sharp hb) s u).toDistr =
      (a.quantizeSobolev ha (s - m) (b.quantizeSobolev hb s u)).toDistr := by
  have key : BesselPotentialSpace.inclusion (le_of_eq (by ring) : s - m - m' ≤ s - (m' + m)) ∘L
        (a.sharp b hb).quantizeSobolev (ha.sharp hb) s =
      a.quantizeSobolev ha (s - m) ∘L b.quantizeSobolev hb s := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    -- On a Schwartz function `u`, `Op(b) u` is a compactly supported Schwartz function.
    refine BesselPotentialSpace.ext ?_
    ext φ
    simp [hb.quantizeSobolev_toBesselPotentialSpaceCLM,
      quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb]
  simpa using congrArg (fun T ↦ (T u).toDistr) key

/-- *Multiplication after quantization.* For a Schwartz function {lean}`ψ` whose multiplication
symbol $`\psi(x) id` has compact spatial support (for instance {lean}`ψ` compactly supported,
{name}`TauCeti.Symbol.hasCompactSpatialSupport_ofSpatial_smul_id`) and a symbol {lean}`a` with
compact spatial support, multiplying $`\operatorname{Op}(a) v` by {lean}`ψ` gives
$`\operatorname{Op}(\psi \# a) v` for every $`v \in H^t`. -/
theorem smulLeftCLM_toDistr_quantizeSobolev {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ψ : 𝓢(CoordinateSpace n, ℂ)}
    (hψ : (ofSpatial (fun y ↦ ψ y • ContinuousLinearMap.id ℂ W)
      ((ψ.smooth ⊤).smul contDiff_const)).HasCompactSpatialSupport)
    (t : ℝ) (v : H^{t}(CoordinateSpace n, V)) :
    TemperedDistribution.smulLeftCLM W (ψ : CoordinateSpace n → ℂ)
        (a.quantizeSobolev ha t v).toDistr =
      (((ofSpatial _ _).sharp a ha).quantizeSobolev (hψ.sharp ha) t v).toDistr := by
  rw [toDistr_quantizeSobolev_sharp hψ ha, toDistr_quantizeSobolev_ofSpatial_smul_id ψ hψ,
    BesselPotentialSpace.toDistr_smulLeftCLM]

/-- *Multiplication after quantization, as operators on Sobolev spaces.* For a compactly supported
Schwartz function {lean}`ψ` and a symbol {lean}`a` with compact spatial support, multiplying by
{lean}`ψ` after $`\operatorname{Op}(a) : H^t \to H^{t - m}` is the quantization
$`\operatorname{Op}(\psi a)` of the symbol $`\psi(x) a(x, \xi)` ({name}`TauCeti.Symbol.smulLeft`).
-/
theorem smulLeftCLM_comp_quantizeSobolev_eq_quantizeSobolev_smulLeft {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ψ : 𝓢(CoordinateSpace n, ℂ)} (hψ : HasCompactSupport ψ)
    (t : ℝ) :
    BesselPotentialSpace.smulLeftCLM (t - m) ψ ∘L a.quantizeSobolev ha t =
      (smulLeft (ψ.smooth ⊤) a).quantizeSobolev (ha.smulLeft (ψ.smooth ⊤)) t := by
  ext1 v
  refine BesselPotentialSpace.ext ?_
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
    smulLeftCLM_toDistr_quantizeSobolev ha (hasCompactSpatialSupport_ofSpatial_smul_id hψ)]
  -- `ψ # a = ψ a`.
  exact toDistr_quantizeSobolev_congr
    (funext fun p ↦ (coefficient_ofSpatial_smul_id_sharp ha ψ p.1 p.2).trans
      (coefficient_smulLeft _ a p).symm) _ _ rfl

/-- *Locality modulo smoothing operators.* Let the symbol {lean}`c` with compact spatial support
vanish at positions outside {lean}`K`, and let the Schwartz function {lean}`χ` have compact support
and equal $`1` on a neighbourhood of {lean}`K`. Then there is a smoothing symbol $`e` with compact
spatial support such that
$`\operatorname{Op}(c) v = \operatorname{Op}(c) (\chi v) + \operatorname{Op}(e) v` for every
$`v \in H^t` and every real $`t`: the symbol $`e` is $`c \circ \chi - c \# \chi`. -/
theorem exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add
    {c : Symbol n V W m} (hc : c.HasCompactSpatialSupport) {K : Set (CoordinateSpace n)}
    (hcK : ∀ x ∉ K, ∀ ξ, c.coefficient (x, ξ) = 0) {χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ : HasCompactSupport χ) (hχK : ∀ᶠ x in 𝓝ˢ K, χ x = 1) :
    ∃ (e : Symbol n V W m) (he : e.HasCompactSpatialSupport), e.IsSmoothing ∧
      ∀ (t : ℝ) (v : H^{t}(CoordinateSpace n, V)),
        (c.quantizeSobolev hc t v).toDistr =
          (c.quantizeSobolev hc t (BesselPotentialSpace.smulLeftCLM t χ v)).toDistr +
            (e.quantizeSobolev he t v).toDistr := by
  have hF := hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ
  set F := ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) ((χ.smooth ⊤).smul contDiff_const)
  have hχ1 : ∀ x ∈ K, χ x = 1 := fun x hx ↦ hχK.self_of_nhdsSet x hx
  -- `c ∘ χ = c`, and `c ∘ χ - c # χ` is smoothing.
  have hcomp : (c.comp F).coefficient =
      (Symbol.inclusion (le_of_eq (add_zero m).symm) c).coefficient := by
    funext ⟨x, ξ⟩
    by_cases hx : x ∈ K
    · simp [F, hχ1 x hx]
    · simp [F, hcK x hx]
  have hsm : (c.comp F - c.sharp F hF).IsSmoothing := by
    rw [← neg_sub]
    exact (isSmoothing_sharp_sub_comp hF hcK fun x hx ↦
      (hχK.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy ξ ↦ by simp [F, hy, hχ1 x hx]).neg
  have hsmK : (c.comp F - c.sharp F hF).HasCompactSpatialSupport :=
    (hF.comp_left c).sub (hc.sharp hF)
  have hsmK' := hsmK.of_coefficient_eq (coefficient_inclusion (le_of_eq (add_zero m)) _)
  refine ⟨_, hsmK', hsm.inclusion (le_of_eq (add_zero m)), fun t v ↦ ?_⟩
  -- `Op(c) v = Op(c # χ) v + Op(c ∘ χ - c # χ) v` and `Op(c # χ) v = Op(c) (χ v)`.
  have h₁ : (c.quantizeSobolev hc t v).toDistr =
      ((c.sharp F hF).quantizeSobolev (hc.sharp hF) t v).toDistr +
        ((c.comp F - c.sharp F hF).quantizeSobolev hsmK t v).toDistr := by
    rw [toDistr_quantizeSobolev_sub_apply (hF.comp_left c) (hc.sharp hF) hsmK,
      toDistr_quantizeSobolev_congr (hcomp.trans (coefficient_inclusion _ c)) (hF.comp_left c) hc
        rfl, add_sub_cancel]
  have h₂ : ((c.sharp F hF).quantizeSobolev (hc.sharp hF) t v).toDistr =
      (c.quantizeSobolev hc t (BesselPotentialSpace.smulLeftCLM t χ v)).toDistr := by
    rw [toDistr_quantizeSobolev_sharp hc hF]
    exact toDistr_quantizeSobolev_congr rfl hc hc
      (toDistr_quantizeSobolev_ofSpatial_smul_id χ hF t v)
  rw [h₁, h₂, toDistr_quantizeSobolev_congr (coefficient_inclusion _ _).symm hsmK hsmK' rfl]

/-- *Locality modulo smoothing operators, as an estimate.* Let the symbol {lean}`c` with compact
spatial support vanish at positions outside {lean}`K`, and let the Schwartz function {lean}`χ` have
compact support and equal $`1` on a neighbourhood of {lean}`K`. Then $`\operatorname{Op}(c) v` is
controlled by $`\chi v` in $`H^t` and by $`v` in any weaker norm $`H^r`, $`r \le t`:
$`\|\operatorname{Op}(c) v\|_{H^{t - m}} \le C (\|\chi v\|_{H^t} + \|v\|_{H^r})`. -/
theorem exists_norm_quantizeSobolev_le_smulLeftCLM {c : Symbol n V W m}
    (hc : c.HasCompactSpatialSupport) {K : Set (CoordinateSpace n)}
    (hcK : ∀ x ∉ K, ∀ ξ, c.coefficient (x, ξ) = 0) {χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ : HasCompactSupport χ) (hχK : ∀ᶠ x in 𝓝ˢ K, χ x = 1) {r t : ℝ} (hrt : r ≤ t) :
    ∃ C, ∀ v : H^{t}(CoordinateSpace n, V),
      ‖c.quantizeSobolev hc t v‖ ≤ C * (‖BesselPotentialSpace.smulLeftCLM t χ v‖ +
        ‖BesselPotentialSpace.inclusion hrt v‖) := by
  obtain ⟨e, he, hsm, hdec⟩ :=
    exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add hc hcK hχ hχK
  obtain ⟨T, hT⟩ := hsm.exists_continuousLinearMap_toDistr_quantizeSobolev_eq he r (t - m)
  set C := ‖T‖
  refine ⟨‖c.quantizeSobolev hc t‖ + C, fun v ↦ ?_⟩
  set w := T (BesselPotentialSpace.inclusion hrt v)
  have hw := hT (BesselPotentialSpace.toDistr_inclusion hrt v).symm
  have hwle : ‖w‖ ≤ C * ‖BesselPotentialSpace.inclusion hrt v‖ := T.le_opNorm _
  -- `Op(c) v = Op(c) (χ v) + w`.
  have hv : c.quantizeSobolev hc t v =
      c.quantizeSobolev hc t (BesselPotentialSpace.smulLeftCLM t χ v) + w := by
    refine BesselPotentialSpace.ext ?_
    rw [hdec t v, hw, BesselPotentialSpace.toDistr_add]
  rw [hv]
  calc ‖c.quantizeSobolev hc t (BesselPotentialSpace.smulLeftCLM t χ v) + w‖
      ≤ ‖c.quantizeSobolev hc t‖ * ‖BesselPotentialSpace.smulLeftCLM t χ v‖ +
          C * ‖BesselPotentialSpace.inclusion hrt v‖ :=
        (norm_add_le _ _).trans (add_le_add ((c.quantizeSobolev hc t).le_opNorm _) hwle)
    _ ≤ (‖c.quantizeSobolev hc t‖ + C) * (‖BesselPotentialSpace.smulLeftCLM t χ v‖ +
          ‖BesselPotentialSpace.inclusion hrt v‖) := by
        nlinarith [norm_nonneg (c.quantizeSobolev hc t), norm_nonneg T,
          norm_nonneg (BesselPotentialSpace.smulLeftCLM t χ v),
          norm_nonneg (BesselPotentialSpace.inclusion hrt v)]

/-- *Pseudolocality on Sobolev spaces.* $`\operatorname{Op}(c) v` only depends on {lean}`v` near the
positions where the symbol {lean}`c` does not vanish, up to a smoothing operator: if {lean}`c` has
compact spatial support and vanishes at positions outside {lean}`K`, and the Schwartz function
{lean}`χ` has compact support and equals $`1` on a neighbourhood of {lean}`K`, then
$`\operatorname{Op}(c) v - \operatorname{Op}(c) (\chi v)` lies in every $`H^r`, for every
$`v \in H^t`.
-/
theorem memSobolev_toDistr_quantizeSobolev_sub_quantizeSobolev_smulLeftCLM
    {c : Symbol n V W m} (hc : c.HasCompactSpatialSupport) {K : Set (CoordinateSpace n)}
    (hcK : ∀ x ∉ K, ∀ ξ, c.coefficient (x, ξ) = 0) {χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ : HasCompactSupport χ) (hχK : ∀ᶠ x in 𝓝ˢ K, χ x = 1) (t r : ℝ)
    (v : H^{t}(CoordinateSpace n, V)) :
    TemperedDistribution.MemSobolev r 2 ((c.quantizeSobolev hc t v).toDistr -
      (c.quantizeSobolev hc t (BesselPotentialSpace.smulLeftCLM t χ v)).toDistr) := by
  obtain ⟨e, he, hsm, hdec⟩ :=
    exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add hc hcK hχ
      hχK
  rw [hdec t v, add_sub_cancel_left]
  exact hsm.memSobolev_toDistr_quantizeSobolev he t r v

/-- The decomposition $`F = q \# a - (q \circ a - F) - (q \# a - q \circ a)` behind the local
parametrix identity, on $`H^s`, with
$`\operatorname{Op}(q \# a) = \operatorname{Op}(q) \circ \operatorname{Op}(a)`. -/
private theorem toDistr_quantizeSobolev_eq_sub_sub {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {q : Symbol n W V (-m)} (hq : q.HasCompactSpatialSupport)
    {F : Symbol n V V 0} (hF : F.HasCompactSpatialSupport)
    (hsmK : (q.comp a - Symbol.inclusion (le_of_eq (by ring)) F).HasCompactSpatialSupport) (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    (F.quantizeSobolev hF s u).toDistr =
      (q.quantizeSobolev hq (s - m) (a.quantizeSobolev ha s u)).toDistr -
        ((q.comp a - Symbol.inclusion (le_of_eq (by ring)) F).quantizeSobolev hsmK s u).toDistr -
          ((q.sharp a ha - q.comp a).quantizeSobolev ((hq.sharp ha).sub (hq.comp_right a))
            s u).toDistr := by
  rw [← toDistr_quantizeSobolev_sharp hq ha,
    ← toDistr_quantizeSobolev_sub_apply _ _ ((hq.sharp ha).sub hsmK),
    ← toDistr_quantizeSobolev_sub_apply _ _
      (((hq.sharp ha).sub hsmK).sub ((hq.sharp ha).sub (hq.comp_right a)))]
  refine toDistr_quantizeSobolev_congr ?_ hF _ rfl
  funext p
  simp

/-- *The local parametrix identity.* Let {lean}`e` be a left inverse of $`a(x, \xi)` at all
frequencies $`\|\xi\| \ge R` and all positions $`x \in U`, and let {lean}`φ` be a Schwartz function
with {lean}`tsupport φ ⊆ U`. For the parametrix symbol $`q = \varphi e` of order $`-m`,
$`\varphi u = \operatorname{Op}(q) (\operatorname{Op}(a) u) - \operatorname{Op}(\mathrm{sm}) u - \operatorname{Op}(\mathrm{rem}) u`
on every $`H^s`, where $`\mathrm{sm}` is smoothing and $`\mathrm{rem}` has order $`-1`, all with
compact spatial support; both $`q` and $`\mathrm{rem}` vanish at positions outside
{lean}`tsupport φ`. -/
theorem exists_isSmoothing_toDistr_smulLeftCLM_eq_quantizeSobolev_sub_sub
    {a : Symbol n V W m} {e : Symbol n W V (-m)} {R : ℝ} (ha : a.HasCompactSpatialSupport)
    {U : Set (CoordinateSpace n)}
    (he : ∀ x ∈ U, ∀ ξ, R ≤ ‖ξ‖ → e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {φ : 𝓢(CoordinateSpace n, ℂ)} (hφU : tsupport φ ⊆ U) :
    ∃ (q : Symbol n W V (-m)) (hq : q.HasCompactSpatialSupport)
      (sm : Symbol n V V 0) (hsm : sm.HasCompactSpatialSupport)
      (rem : Symbol n V V (-1)) (hrem : rem.HasCompactSpatialSupport),
      sm.IsSmoothing ∧ (∀ x ∉ tsupport φ, ∀ ξ, q.coefficient (x, ξ) = 0) ∧
        (∀ x ∉ tsupport φ, ∀ ξ, rem.coefficient (x, ξ) = 0) ∧
        ∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (BesselPotentialSpace.smulLeftCLM s φ u).toDistr =
            (q.quantizeSobolev hq (s - m) (a.quantizeSobolev ha s u)).toDistr -
              (sm.quantizeSobolev hsm s u).toDistr - (rem.quantizeSobolev hrem s u).toDistr := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, hasCompactSpatialSupport_zero, 0, hasCompactSpatialSupport_zero, 0,
      hasCompactSpatialSupport_zero, isSmoothing_zero, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun s u ↦ ?_⟩
    ext ψ
    exact Subsingleton.elim _ _
  -- For nontrivial `V`, `a` is only invertible at positions in a compact set.
  have hφ : HasCompactSupport φ :=
    (ha.isCompact_closure_of_comp_eq_id he).of_isClosed_subset (isClosed_tsupport φ)
      (hφU.trans subset_closure)
  have hF := hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hφ
  set F := ofSpatial (fun x ↦ φ x • ContinuousLinearMap.id ℂ V) ((φ.smooth ⊤).smul contDiff_const)
  have hφ0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  -- The parametrix symbol `q = φ e`: `q ∘ a - φ` vanishes at large frequencies, and
  -- `q # a - q ∘ a` is a symbol `rem` of order `-1` vanishing outside `tsupport φ`.
  set q := smulLeft (φ.smooth ⊤) e
  have hq : q.HasCompactSpatialSupport := hasCompactSpatialSupport_smulLeft (φ.smooth ⊤) hφ e
  set sm := q.comp a - Symbol.inclusion (le_of_eq (by ring)) F
  have hsm : sm.IsSmoothing := isSmoothing_of_coefficient_eq_zero R fun x ξ hξ ↦ by
    by_cases hx : x ∈ tsupport φ
    · simp only [sm, q, F, coefficient_sub, coefficient_comp, coefficient_smulLeft,
        coefficient_inclusion, coefficient_ofSpatial, Pi.sub_apply, ContinuousLinearMap.smul_comp,
        he x (hφU hx) ξ hξ, sub_self]
    · simp [sm, q, F, hφ0 x hx]
  have hsmK : sm.HasCompactSpatialSupport := (hq.comp_right a).sub (hF.inclusion _)
  set rem := q.sharpRemainder a ha 1
  have hrem : (q.sharp a ha - q.comp a).coefficient = rem.coefficient := by
    rw [sharp_eq_comp_add_sharpRemainder_one ha, add_sub_cancel_left, coefficient_inclusion]
  have hremK : rem.HasCompactSpatialSupport :=
    ((hq.sharp ha).sub (hq.comp_right a)).of_coefficient_eq hrem.symm
  have hsm0 : -m + m ≤ 0 := (neg_add_cancel m).le
  have hrem1 : -m + m - ((1 : ℕ) : ℝ) ≤ -1 := by push_cast; linarith
  refine ⟨q, hq, inclusion hsm0 sm, hsmK.inclusion hsm0, inclusion hrem1 rem,
    hremK.inclusion hrem1, hsm.inclusion hsm0, fun x hx ξ ↦ by simp [q, hφ0 x hx],
    fun x hx ξ ↦ by rw [coefficient_inclusion, ← hrem]; simp [q, hφ0 x hx], fun s u ↦ ?_⟩
  rw [← toDistr_quantizeSobolev_ofSpatial_smul_id φ hF,
    toDistr_quantizeSobolev_eq_sub_sub ha hq hF hsmK,
    toDistr_quantizeSobolev_congr (coefficient_inclusion _ _).symm hsmK (hsmK.inclusion hsm0) rfl,
    toDistr_quantizeSobolev_congr (hrem.trans (coefficient_inclusion _ _).symm) _
      (hremK.inclusion hrem1) rfl]

end Symbol

end TauCeti
