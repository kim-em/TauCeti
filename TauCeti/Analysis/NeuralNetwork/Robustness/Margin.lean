/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz-margin certificates of robustness

A classifier with class index type $`\iota` on a set $`X` is a map $`f : X \to \iota \to \mathbb{R}`
of logits. It predicts the class $`i` at $`x` when $`f(x, j) < f(x, i)` for every $`j \ne i`. A
certificate on a set $`S` says that $`f` predicts $`i` at every point of $`S`. When $`S` is a ball
about $`x`, $`f` predicts $`i` at each point at distance less than the radius from $`x`. The
certified radius of $`f` at $`x` is the supremum of the radii of such balls.

A Lipschitz bound on the logits gives such a certificate. The gap $`f(y, i) - f(y, j)` moves by at
most $`\sqrt{2} L \operatorname{dist} x y` when $`f` is $`L`-Lipschitz into
{forward_lean}`EuclideanSpace ℝ ι`, so a margin $`m` at $`x` certifies every ball of radius
$`\varepsilon` with $`\sqrt{2} L \varepsilon \le m`, and the certified radius is at least
{forward_lean}`ENNReal.ofReal m / (NNReal.sqrt 2 * L : ℝ≥0)`. With one Lipschitz constant for each
gap, the margin of each gap is compared with its own constant, and the certified radius is at
least the infimum of the ratios of the gaps to their constants, which is {lean}`(⊤ : ENNReal)`
when there is no rival class. Since every gap of an $`L`-Lipschitz $`f` is $`\sqrt{2} L`-Lipschitz,
the per-pair bound with constants at most $`\sqrt{2} L` is never smaller than the global bound.

The coordinate bounds behind the constants $`\sqrt{2}` and $`2` are
{name}`EuclideanSpace.abs_sub_le_sqrt_two_mul_norm` and
{name (scope := "TauCeti.Analysis.Normed.Group.Pi")}`Pi.abs_sub_le_two_mul_norm`.

## Main declarations

* {forward_lean}`TauCeti.CertifiedOn f S i`: $`f` predicts the class $`i` at every point of $`S`.
* {forward}`TauCeti.certifiedOn_union`, {forward}`TauCeti.certifiedOn_iUnion`,
  {forward}`TauCeti.certifiedOn_sUnion`, {forward}`TauCeti.CertifiedOn.mono`,
  {forward}`TauCeti.certifiedOn_empty`: the predicate as a function of $`S`.
* {forward}`TauCeti.CertifiedOn.lt_of_ball`: a certificate on a ball of positive radius gives the
  prediction at the centre.
* {forward}`TauCeti.CertifiedOn.comp_ofLp`: a certificate on a sup-norm ball gives one on the
  $`\mathcal{l}^p` ball of the same radius.
* {forward}`TauCeti.certifiedRadius` applied to $`f`, $`x` and $`i`: the supremum in
  $`\mathbb{R}\ge0\infty` of the radii of the open balls about $`x` on which $`f` is certified with
  class $`i`.
* {forward}`TauCeti.certifiedOn_ball_iff_le_certifiedRadius`: a ball is certified exactly when its
  radius is at most the certified radius; {forward}`TauCeti.certifiedRadius_le_iff` bounds the
  certified radius above by the balls that are not certified;
  {forward}`TauCeti.certifiedRadius_eq_top_iff` and {forward}`TauCeti.certifiedRadius_eq_zero` treat
  the two extreme values, and {forward}`TauCeti.certifiedRadius_eq_top_of_subsingleton` gives the
  value {lean}`(⊤ : ENNReal)` with a single class.
* {forward}`TauCeti.certifiedRadius_le_certifiedRadius_ofLp`: the sup-norm certified radius is at
  most the $`\mathcal{l}^p` certified radius.
* {forward}`TauCeti.lipschitzWith_gap_of_lipschitzWith`,
  {forward}`TauCeti.lipschitzWith_gap_of_lipschitzWith_pi`: every gap of $`L`-Lipschitz logits is
  $`\sqrt{2} L`-Lipschitz, respectively $`2 L`-Lipschitz for the sup norm.
* {forward}`TauCeti.certifiedOn_ball_of_lipschitzWith_gap`: the certificate from one Lipschitz
  constant for each gap.
* {forward}`TauCeti.certifiedOn_ball_of_lipschitzWith`: the certificate from one Lipschitz constant
  of the logits in {forward_lean}`EuclideanSpace ℝ ι`.
* {forward}`TauCeti.certifiedOn_ball_of_lipschitzWith_pi`: the same with the logits in the sup norm.
* {forward}`TauCeti.iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap`,
  {forward}`TauCeti.ofReal_div_le_certifiedRadius_of_lipschitzWith`,
  {forward}`TauCeti.ofReal_div_le_certifiedRadius_of_lipschitzWith_pi`: the same three certificates
  as lower bounds on the certified radius.
* {forward}`TauCeti.ofReal_div_le_iInf_ofReal_sub_div`: the per-pair radius bound with constants at
  most $`C` is at least the global bound {forward_lean}`ENNReal.ofReal m / C`.

## References

* Yusuke Tsuzuku, Issei Sato, Masashi Sugiyama, *Lipschitz-Margin Training: Scalable
  Certification of Perturbation Invariance for Deep Neural Networks*, NeurIPS 2018,
  Propositions 1 and 2.
-/

public section

open Metric Set WithLp
open scoped NNReal ENNReal

namespace TauCeti

section CertifiedOn

variable {X Y ι : Type*} {f : X → ι → ℝ} {S T : Set X} {i : ι}

/-- The classifier {lean}`f` with logits $`f x : \iota \to \mathbb{R}` is certified on {lean}`S`
with class {lean}`i` when it predicts {lean}`i` at every point of {lean}`S`: $`f(x, j) < f(x, i)`
for all $`x \in S` and $`j \ne i`. -/
def CertifiedOn (f : X → ι → ℝ) (S : Set X) (i : ι) : Prop :=
  ∀ x ∈ S, ∀ j, j ≠ i → f x j < f x i

/-- The defining property of {name}`CertifiedOn`. -/
theorem certifiedOn_iff : CertifiedOn f S i ↔ ∀ x ∈ S, ∀ j, j ≠ i → f x j < f x i :=
  Iff.rfl

/-- A certificate on {lean}`S` gives the prediction at each point of {lean}`S`. -/
theorem CertifiedOn.lt (h : CertifiedOn f S i) {x : X} (hx : x ∈ S) {j : ι} (hj : j ≠ i) :
    f x j < f x i :=
  h x hx j hj

/-- A certificate on {lean}`S` restricts to every subset of {lean}`S`. -/
theorem CertifiedOn.mono (h : CertifiedOn f S i) (hTS : T ⊆ S) : CertifiedOn f T i :=
  fun x hx => h x (hTS hx)

/-- Every classifier is certified on the empty set with every class. -/
@[simp]
theorem certifiedOn_empty (f : X → ι → ℝ) (i : ι) : CertifiedOn f ∅ i :=
  fun _ hx => hx.elim

/-- A certificate on {lean}`({x} : Set X)` is the prediction of {lean}`i` at {lean}`x`. -/
@[simp]
theorem certifiedOn_singleton {x : X} :
    CertifiedOn f {x} i ↔ ∀ j, j ≠ i → f x j < f x i := by
  simp [certifiedOn_iff]

/-- A certificate on a union of two sets is a certificate on each of them. -/
@[simp]
theorem certifiedOn_union : CertifiedOn f (S ∪ T) i ↔ CertifiedOn f S i ∧ CertifiedOn f T i := by
  simp only [certifiedOn_iff, mem_union, or_imp, forall_and]

/-- A certificate on an indexed union is a certificate on each of its sets. -/
@[simp]
theorem certifiedOn_iUnion {κ : Sort*} {s : κ → Set X} :
    CertifiedOn f (⋃ a, s a) i ↔ ∀ a, CertifiedOn f (s a) i := by
  simp only [certifiedOn_iff, mem_iUnion, forall_exists_index]
  exact forall_comm

/-- A certificate on the union of a family of sets is a certificate on each set of the
family. -/
@[simp]
theorem certifiedOn_sUnion {s : Set (Set X)} :
    CertifiedOn f (⋃₀ s) i ↔ ∀ t ∈ s, CertifiedOn f t i := by
  rw [sUnion_eq_biUnion]
  simp only [certifiedOn_iUnion]

/-- Precomposition by {lean}`φ` certifies {lean}`T` exactly when {lean}`f` is certified on the image
$`\varphi '' T`. -/
theorem certifiedOn_comp_iff {φ : Y → X} {T : Set Y} :
    CertifiedOn (f ∘ φ) T i ↔ CertifiedOn f (φ '' T) i := by
  simp [certifiedOn_iff]

/-- If {lean}`f` maps {lean}`S` into the box {lean}`Set.Icc lo hi` of logits and the upper bound
{lean}`hi j` of every other class lies below the lower bound {lean}`lo i`, then {lean}`f` is
certified on {lean}`S` with class {lean}`i`. -/
theorem certifiedOn_of_mapsTo_Icc {lo hi : ι → ℝ} (hf : MapsTo f S (Icc lo hi))
    (h : ∀ j, j ≠ i → hi j < lo i) : CertifiedOn f S i :=
  fun _ hx j hj => ((hf hx).2 j).trans_lt ((h j hj).trans_le ((hf hx).1 i))

/-- A certificate on a ball of positive radius gives the prediction at its centre. -/
theorem CertifiedOn.lt_of_ball [PseudoMetricSpace X] {x : X} {r : ℝ}
    (h : CertifiedOn f (ball x r) i) (hr : 0 < r) {j : ι} (hj : j ≠ i) : f x j < f x i :=
  h.lt (mem_ball_self hr) hj

/-- A certificate on the sup-norm ball of radius {lean}`r` about {lean}`ofLp x` gives a certificate
on the $`\mathcal{l}^p` ball of radius {lean}`r` about {lean}`x`, since the sup norm is at most the
$`\mathcal{l}^p` norm. For $`p = 2` this transports an $`\ell^\infty` certificate to an
$`\mathcal{l}^2` certificate. -/
theorem CertifiedOn.comp_ofLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Type*} [Fintype η]
    {β : η → Type*} [∀ a, PseudoMetricSpace (β a)] {g : (∀ a, β a) → ι → ℝ} {x : PiLp p β}
    {r : ℝ} (h : CertifiedOn g (ball (ofLp x) r) i) :
    CertifiedOn (fun y : PiLp p β => g (ofLp y)) (ball x r) i :=
  fun _ hy => h _ (PiLp.ball_subset_preimage_ofLp_ball x r hy)

end CertifiedOn

section CertifiedRadius

variable {X ι : Type*} [PseudoMetricSpace X] {f : X → ι → ℝ} {x : X} {i : ι}

/-- The certified radius of {lean}`f` at {lean}`x` with class {lean}`i`: the supremum in
$`\mathbb{R}\ge0\infty` of the radii $`r : \mathbb{R}\ge0` such that {lean}`f` is certified on the
open ball of radius $`r` about {lean}`x` with class {lean}`i`. -/
noncomputable def certifiedRadius (f : X → ι → ℝ) (x : X) (i : ι) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : CertifiedOn f (ball x r) i), (r : ℝ≥0∞)

/-- {lean}`f` is certified on the open ball of radius {lean}`r` about {lean}`x` exactly when
{lean}`r` is at most the certified radius. In particular the supremum defining
{name}`certifiedRadius` is attained whenever it is finite. -/
theorem certifiedOn_ball_iff_le_certifiedRadius {r : ℝ≥0} :
    CertifiedOn f (ball x r) i ↔ (r : ℝ≥0∞) ≤ certifiedRadius f x i := by
  refine ⟨fun h ↦ le_iSup₂ (f := fun (r : ℝ≥0) (_ : CertifiedOn f (ball x r) i) ↦ (r : ℝ≥0∞))
    r h, fun h y hy ↦ ?_⟩
  -- `y` lies in a certified ball whose radius exceeds `dist y x`.
  have hlt : (nnDist y x : ℝ≥0∞) < certifiedRadius f x i :=
    lt_of_lt_of_le (by exact_mod_cast mem_ball.1 hy) h
  obtain ⟨r', hr'⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hcert, hr'⟩ := lt_iSup_iff.1 hr'
  exact hcert y (mem_ball.2 (by exact_mod_cast hr'))

/-- The certified radius is {lean}`(⊤ : ENNReal)` exactly when {lean}`f` is certified on the whole
space. -/
theorem certifiedRadius_eq_top_iff : certifiedRadius f x i = ⊤ ↔ CertifiedOn f univ i := by
  refine ⟨fun h y _ ↦ ?_, fun h ↦ ?_⟩
  · refine (certifiedOn_ball_iff_le_certifiedRadius (r := nnDist y x + 1).2 (h ▸ le_top)) y
      (mem_ball.2 ?_)
    simp [← coe_nnDist]
  · refine eq_top_iff.2 (ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_)
    exact certifiedOn_ball_iff_le_certifiedRadius.1 (h.mono (subset_univ _))

/-- With a single class there is no rival, so every set is certified and the certified radius is
{lean}`(⊤ : ENNReal)`. -/
@[simp]
theorem certifiedRadius_eq_top_of_subsingleton [Subsingleton ι] : certifiedRadius f x i = ⊤ :=
  certifiedRadius_eq_top_iff.2 <| certifiedOn_iff.2 fun _ _ j hj ↦ (hj (Subsingleton.elim j i)).elim

/-- The certified radius is at most {lean}`r` exactly when no open ball about {lean}`x` of radius
greater than {lean}`r` is certified. -/
theorem certifiedRadius_le_iff {r : ℝ≥0∞} :
    certifiedRadius f x i ≤ r ↔ ∀ s : ℝ≥0, r < s → ¬ CertifiedOn f (ball x s) i := by
  simp only [certifiedRadius, iSup₂_le_iff]
  exact forall_congr' fun _ ↦ by rw [← not_lt, imp_not_comm]

/-- If {lean}`f` does not predict {lean}`i` at {lean}`x`, the certified radius is $`0`. -/
theorem certifiedRadius_eq_zero {j : ι} (hj : j ≠ i) (hji : f x i ≤ f x j) :
    certifiedRadius f x i = 0 := by
  by_contra h
  obtain ⟨r, hr, hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 h)
  exact (((certifiedOn_ball_iff_le_certifiedRadius.2 hlt.le).lt_of_ball
    (by exact_mod_cast hr) hj).not_ge hji)

/-- The sup-norm certified radius at {lean}`ofLp x` is at most the $`\mathcal{l}^p` certified radius
at {lean}`x`: each $`\mathcal{l}^p` ball lies in the sup-norm ball of the same radius. For $`p = 2`
this compares the $`\ell^\infty` and $`\mathcal{l}^2` certified radii. -/
theorem certifiedRadius_le_certifiedRadius_ofLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Type*}
    [Fintype η] {β : η → Type*} [∀ a, PseudoMetricSpace (β a)] (g : (∀ a, β a) → ι → ℝ)
    (x : PiLp p β) (i : ι) :
    certifiedRadius g (ofLp x) i ≤ certifiedRadius (fun y : PiLp p β => g (ofLp y)) x i :=
  iSup_mono fun _ ↦ iSup_mono' fun h ↦ ⟨h.comp_ofLp, le_rfl⟩

end CertifiedRadius

section Margin

variable {ι X : Type*} [PseudoMetricSpace X]

/-- If the logits {lean}`f : X → EuclideanSpace ℝ ι` are {lean}`L`-Lipschitz, every gap
$`y \mapsto f y i - f y j` is $`\sqrt{2} L`-Lipschitz. -/
theorem lipschitzWith_gap_of_lipschitzWith [Fintype ι] {f : X → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hf : LipschitzWith L f) (i j : ι) :
    LipschitzWith (NNReal.sqrt 2 * L) fun y => (f y : ι → ℝ) i - f y j :=
  (PiLp.lipschitzWith_apply_sub_apply (E := ℝ) i j).comp hf

/-- If the logits $`f : X \to \iota \to \mathbb{R}` are {lean}`L`-Lipschitz for the sup norm, every
gap $`y \mapsto f y i - f y j` is $`2 L`-Lipschitz. -/
theorem lipschitzWith_gap_of_lipschitzWith_pi [Fintype ι] {f : X → ι → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (i j : ι) :
    LipschitzWith (2 * L) fun y => f y i - f y j := by
  rw [← one_add_one_eq_two]
  exact ((LipschitzWith.eval (α := fun _ : ι => ℝ) i).sub
    (LipschitzWith.eval (α := fun _ : ι => ℝ) j)).comp hf

/-- *Per-pair Lipschitz-margin certificate.* If each gap $`y \mapsto f y i - f y j` with $`j \ne i`
is {lean}`L j`-Lipschitz, positive at {lean}`x`, and at least {lean}`L j * ε` at {lean}`x`, then
{lean}`f` is certified on the open ball of radius {lean}`ε` about {lean}`x` with class {lean}`i`. -/
theorem certifiedOn_ball_of_lipschitzWith_gap {f : X → ι → ℝ} {i : ι} {L : ι → ℝ≥0}
    (hf : ∀ j, j ≠ i → LipschitzWith (L j) fun y => f y i - f y j) {x : X} {ε : ℝ}
    (hpos : ∀ j, j ≠ i → 0 < f x i - f x j) (hε : ∀ j, j ≠ i → (L j : ℝ) * ε ≤ f x i - f x j) :
    CertifiedOn f (ball x ε) i := by
  intro y hy j hj
  have hdist := (hf j hj).le_add_mul x y
  have hlt : (L j : ℝ) * dist x y < f x i - f x j := by
    rcases eq_zero_or_pos (L j) with h0 | h0
    · simpa [h0] using hpos j hj
    · exact (mul_lt_mul_of_pos_left (mem_ball'.1 hy) h0).trans_le (hε j hj)
  linarith

/-- *Lipschitz-margin certificate.* If the logits {lean}`f : X → EuclideanSpace ℝ ι` are
{lean}`L`-Lipschitz, every gap {lean}`f x i - f x j` with $`j \ne i` is at least $`m > 0`, and
$`\sqrt{2} L \varepsilon \le m`, then {lean}`f` is certified on the open ball of radius {lean}`ε`
about {lean}`x` with class {lean}`i`. -/
theorem certifiedOn_ball_of_lipschitzWith [Fintype ι] {f : X → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hf : LipschitzWith L f) {x : X} {i : ι} {m ε : ℝ} (hm : 0 < m)
    (hgap : ∀ j, j ≠ i → m ≤ f x i - f x j) (hε : √2 * L * ε ≤ m) :
    CertifiedOn (fun y => (f y : ι → ℝ)) (ball x ε) i :=
  certifiedOn_ball_of_lipschitzWith_gap (L := fun _ => NNReal.sqrt 2 * L)
    (fun j _ => lipschitzWith_gap_of_lipschitzWith hf i j)
    (fun j hj => hm.trans_le (hgap j hj))
    (fun j hj => by simpa using hε.trans (hgap j hj))

/-- *Lipschitz-margin certificate, sup norm.* If the logits $`f : X \to \iota \to \mathbb{R}` are
{lean}`L`-Lipschitz for the sup norm, every gap {lean}`f x i - f x j` with $`j \ne i` is at least
$`m > 0`, and $`2 L \varepsilon \le m`, then {lean}`f` is certified on the open ball of radius
{lean}`ε` about {lean}`x` with class {lean}`i`. -/
theorem certifiedOn_ball_of_lipschitzWith_pi [Fintype ι] {f : X → ι → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {x : X} {i : ι} {m ε : ℝ} (hm : 0 < m)
    (hgap : ∀ j, j ≠ i → m ≤ f x i - f x j) (hε : 2 * L * ε ≤ m) :
    CertifiedOn f (ball x ε) i :=
  certifiedOn_ball_of_lipschitzWith_gap (L := fun _ => 2 * L)
    (fun j _ => lipschitzWith_gap_of_lipschitzWith_pi hf i j)
    (fun j hj => hm.trans_le (hgap j hj))
    (fun j hj => by simpa using hε.trans (hgap j hj))

/-- *Per-pair Lipschitz-margin radius.* If each gap $`y \mapsto f y i - f y j` with $`j \ne i` is
$`L(j)`-Lipschitz, the certified radius of {lean}`f` at {lean}`x` with class {lean}`i` is at least
the infimum of the ratios over $`j \ne i`,
{lean}`⨅ (j) (_ : j ≠ i), ENNReal.ofReal (f x i - f x j) / L j`, in $`\mathbb{R}\ge0\infty`. A
nonpositive gap contributes $`0`, a positive gap with $`L(j) = 0` contributes
{lean}`(⊤ : ENNReal)`, and with no rival class the bound is {lean}`(⊤ : ENNReal)`. -/
theorem iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap {f : X → ι → ℝ} {i : ι}
    {L : ι → ℝ≥0} (hf : ∀ j, j ≠ i → LipschitzWith (L j) fun y => f y i - f y j) (x : X) :
    ⨅ (j) (_ : j ≠ i), ENNReal.ofReal (f x i - f x j) / L j ≤ certifiedRadius f x i := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ certifiedOn_ball_iff_le_certifiedRadius.1 ?_
  -- Below the least ratio, `r * L j` is below every gap.
  have hlt (j : ι) (hj : j ≠ i) : (r : ℝ≥0∞) * L j < ENNReal.ofReal (f x i - f x j) :=
    (ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).1 (hr.trans_le (iInf₂_le j hj))
  refine certifiedOn_ball_of_lipschitzWith_gap hf (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · exact ENNReal.ofReal_pos.1 (zero_le.trans_lt (hlt j hj))
  · have h := hlt j hj
    rw [← ENNReal.coe_mul, ENNReal.coe_lt_ofReal, NNReal.coe_mul] at h
    linarith

/-- *Per-pair radius dominates the global radius.* If every gap $`v(i) - v(j)` with $`j \ne i` is at
least {lean}`m` and every per-pair constant $`K(j)` with $`j \ne i` is at most {lean}`C`, then the
global ratio {lean}`ENNReal.ofReal m / C` is at most the infimum over $`j \ne i` of the per-pair
ratios, {lean}`⨅ (j) (_ : j ≠ i), ENNReal.ofReal (v i - v j) / K j`. With $`v = f(x)` and
$`C = \sqrt{2} L`, this compares the two radius bounds
{name}`TauCeti.iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap` and
{forward}`TauCeti.ofReal_div_le_certifiedRadius_of_lipschitzWith`. -/
theorem ofReal_div_le_iInf_ofReal_sub_div {v : ι → ℝ} {i : ι} {m : ℝ} {C : ℝ≥0} {K : ι → ℝ≥0}
    (hgap : ∀ j, j ≠ i → m ≤ v i - v j) (hK : ∀ j, j ≠ i → K j ≤ C) :
    ENNReal.ofReal m / C ≤ ⨅ (j) (_ : j ≠ i), ENNReal.ofReal (v i - v j) / K j :=
  le_iInf₂ fun j hj ↦
    ENNReal.div_le_div (ENNReal.ofReal_le_ofReal (hgap j hj)) (ENNReal.coe_le_coe.2 (hK j hj))

/-- *Lipschitz-margin radius.* If the logits {lean}`f : X → EuclideanSpace ℝ ι` are
{lean}`L`-Lipschitz and every gap $`f(x, i) - f(x, j)` with $`j \ne i` is at least {lean}`m`, the
certified radius of {lean}`f` at {lean}`x` with class {lean}`i` is at least
{lean}`ENNReal.ofReal m / (NNReal.sqrt 2 * L : ℝ≥0)` in $`\mathbb{R}\ge0\infty`; a nonpositive
margin {lean}`m` gives the lower bound $`0`. The per-pair bound
{name}`TauCeti.iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap` is never smaller than this
one. -/
theorem ofReal_div_le_certifiedRadius_of_lipschitzWith [Fintype ι] {f : X → EuclideanSpace ℝ ι}
    {L : ℝ≥0} (hf : LipschitzWith L f) {x : X} {i : ι} {m : ℝ}
    (hgap : ∀ j, j ≠ i → m ≤ f x i - f x j) :
    ENNReal.ofReal m / (NNReal.sqrt 2 * L : ℝ≥0) ≤
      certifiedRadius (fun y => (f y : ι → ℝ)) x i :=
  (ofReal_div_le_iInf_ofReal_sub_div (K := fun _ ↦ NNReal.sqrt 2 * L) hgap fun _ _ ↦ le_rfl).trans
    (iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap
      (fun j _ ↦ lipschitzWith_gap_of_lipschitzWith hf i j) x)

/-- *Lipschitz-margin radius, sup norm.* If the logits $`f : X \to \iota \to \mathbb{R}` are
{lean}`L`-Lipschitz for the sup norm and every gap $`f(x, i) - f(x, j)` with $`j \ne i` is at least
{lean}`m`, the certified radius of {lean}`f` at {lean}`x` with class {lean}`i` is at least
{lean}`ENNReal.ofReal m / (2 * L : ℝ≥0)` in $`\mathbb{R}\ge0\infty`; a nonpositive margin {lean}`m`
gives the lower bound $`0`. -/
theorem ofReal_div_le_certifiedRadius_of_lipschitzWith_pi [Fintype ι] {f : X → ι → ℝ}
    {L : ℝ≥0} (hf : LipschitzWith L f) {x : X} {i : ι} {m : ℝ}
    (hgap : ∀ j, j ≠ i → m ≤ f x i - f x j) :
    ENNReal.ofReal m / (2 * L : ℝ≥0) ≤ certifiedRadius f x i :=
  (ofReal_div_le_iInf_ofReal_sub_div (K := fun _ ↦ 2 * L) hgap fun _ _ ↦ le_rfl).trans
    (iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap
      (fun j _ ↦ lipschitzWith_gap_of_lipschitzWith_pi hf i j) x)

/-- A constant classifier whose gaps are at least `m > 0` is `0`-Lipschitz, and its radius bound
`m / 0` is `⊤`: it is certified on every ball. -/
example [Fintype ι] {c : EuclideanSpace ℝ ι} {i : ι} {m : ℝ} (hm : 0 < m)
    (hgap : ∀ j, j ≠ i → m ≤ c i - c j) (x : X) :
    certifiedRadius (fun _ : X => (c : ι → ℝ)) x i = ⊤ := by
  have h := ofReal_div_le_certifiedRadius_of_lipschitzWith (LipschitzWith.const c) (x := x) hgap
  rwa [mul_zero, ENNReal.coe_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 hm).ne', top_le_iff]
    at h

end Margin

end TauCeti
