/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Runge.Basic
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Complex.Wirtinger.Potential
import TauCeti.Analysis.Normed.Module.Exhaustion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dolbeault lemma on open subsets of the plane

Let $`\Omega \subseteq \mathbb{C}` be open and let $`f : \mathbb{C} \to W` be $`C^n` on $`\Omega`,
for $`n \ge 1`, with values in a complex Banach space. Then the inhomogeneous Cauchy–Riemann
equation $`\bar\partial g = f` has a $`C^n` solution $`g` on all of $`\Omega`. Here
$`\bar\partial g` is the conjugate Wirtinger derivative
$`\operatorname{conjWirtingerDeriv}(g, z, 1) = (\partial_x g + i \partial_y g) / 2`. No
connectedness, boundedness or topological condition on $`\Omega` is needed.

Exhaust $`\Omega` by the compact sets $`K(k) = \operatorname{filledExhaustion}(\Omega, k)`
({name}`TauCeti.filledExhaustion`), each filled in $`\Omega` and contained in the interior of the
next. Cutting $`f` off near $`K(k + 1)` and applying the Cauchy transform gives a solution $`h(k)`
of $`\bar\partial(h(k)) = f` on $`K(k + 1)`
({name}`IsCompact.exists_contDiff_conjWirtingerDeriv_apply_one_eq`). These local solutions do not
converge, but consecutive ones differ by a function $`h(k + 1) - h(k)` that is holomorphic on the
interior of $`K(k + 1)`, a neighbourhood of $`K(k)`. Since $`K(k)` is filled in $`\Omega`, Runge's
theorem ({name}`TauCeti.IsFilledIn.exists_differentiableOn_norm_sub_lt`) gives a function $`P(k)`,
holomorphic on all of $`\Omega`, within $`2^{-k}` of that difference on $`K(k)`. The corrected
solutions $`h k - \sum_{j < k} P j` then converge on $`\Omega`: on the interior of $`K(m)` the limit
is $`h(m)` plus a uniform limit of holomorphic functions
({name}`IsOpen.exists_differentiableOn_eqOn_add_tsum`), so it is $`C^n` and has the same
$`\bar\partial` as $`h(m)`, namely $`f`.

In the language of Dolbeault cohomology, this says that $`H^{0,1}(\Omega) = 0` for every open
$`\Omega \subseteq \mathbb{C}`: the structure sheaf of holomorphic functions has no first cohomology
on open subsets of the plane.

## Main results

* {forward}`IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq`: the Dolbeault lemma on an
  open set $`\Omega \subseteq \mathbb{C}`.
* {forward}`IsOpen.exists_contDiffOn_conjWirtingerDeriv_eq_wirtingerDeriv`: closed completion
  $`\bar\partial g = \partial f` on an open set $`\Omega \subseteq \mathbb{C}`.
* {forward}`TauCeti.contDiffOn_and_conjWirtingerDeriv_apply_one_eq_iff`: affine characterization of
  solutions to $`\bar\partial u = f` on $`\Omega` modulo holomorphic functions.
* {forward}`TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eq`: every $`C^n` function on the
  plane is $`\bar\partial` of a $`C^n` function, without any support condition.
* {forward}`IsOpen.exists_contDiffOn_differentiableOn_sub`: smooth functions $`g(k)` on open sets
  covering an open set $`U \subseteq \mathbb{C}`, with holomorphic pairwise differences, are all
  $`f` plus a holomorphic function for one smooth $`f` on $`U`.

## References

* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed.,
  North-Holland, 1990, Theorem 1.4.4.
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  Lemma 13.1 and Theorem 13.2 (Dolbeault's lemma on discs), and the proof of §14.7.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ∞}

/-- *The Dolbeault lemma on an open subset of the plane.* Let {lean}`f` be $`C^n`, $`n \ge 1`, on an
open set $`\Omega \subseteq \mathbb{C}`. Then there is a function $`g`, $`C^n` on {lean}`Ω`, with
$`\bar\partial g = f` on {lean}`Ω`. -/
theorem _root_.IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq {f : ℂ → W}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f Ω) :
    ∃ g : ℂ → W, ContDiffOn ℝ n g Ω ∧ ∀ z ∈ Ω, conjWirtingerDeriv g z 1 = f z := by
  -- The filled exhaustion `K k` of `Ω`, each stage inside the interior of the next.
  set K : ℕ → Set ℂ := filledExhaustion Ω
  have hK_mono : Monotone K := filledExhaustion_monotone Ω
  have hK_int (k : ℕ) : K k ⊆ interior (K (k + 1)) := filledExhaustion_subset_interior_succ Ω k
  -- Local solutions `h k`, with `\bar∂ (h k) = f` on `K (k + 1)`.
  have hloc (k : ℕ) : ∃ h : ℂ → W, ContDiff ℝ n h ∧
      ∀ z ∈ K (k + 1), conjWirtingerDeriv h z 1 = f z :=
    (isCompact_filledExhaustion Ω (k + 1)).exists_contDiff_conjWirtingerDeriv_apply_one_eq hn hΩ
      (filledExhaustion_subset Ω (k + 1)) hf
  choose h hh hh_eq using hloc
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hd (k : ℕ) : Differentiable ℝ (h k) := (hh k).differentiable hn0
  -- Consecutive local solutions differ by a holomorphic function near `K k`.
  have hdiff (k : ℕ) : DifferentiableOn ℂ (h (k + 1) - h k) (interior (K (k + 1))) := fun z hz ↦ by
    refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hd (k + 1)).sub (hd k) z)).2 ?_).differentiableWithinAt
    rw [conjWirtingerDeriv_sub (hd (k + 1) z) (hd k z), sub_apply,
      hh_eq (k + 1) z (hK_mono (k + 1).le_succ (interior_subset hz)),
      hh_eq k z (interior_subset hz), sub_self]
  -- Runge corrections `P k`, holomorphic on `Ω` and within `2⁻ᵏ` of the differences on `K k`.
  have happrox (k : ℕ) : ∃ P : ℂ → W, DifferentiableOn ℂ P Ω ∧
      ∀ z ∈ K k, ‖(h (k + 1) - h k) z - P z‖ < (1 / 2 : ℝ) ^ k :=
    (hΩ.isFilledIn_filledExhaustion k).exists_differentiableOn_norm_sub_lt
      (isCompact_filledExhaustion Ω k) (filledExhaustion_subset Ω k) isOpen_interior
      (hK_int k) (hdiff k) (by positivity)
  choose P hP hP_lt using happrox
  -- On the interior of `K m`, the limit is `h m` plus a holomorphic function.
  set G : ℂ → W := fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z
  have hkey (m : ℕ) : ∃ R : ℂ → W, DifferentiableOn ℂ R (interior (K m)) ∧
      EqOn G (h m + R) (interior (K m)) :=
    isOpen_interior.exists_differentiableOn_eqOn_add_tsum
      (fun k ↦ (hP k).mono (interior_subset.trans (filledExhaustion_subset Ω m)))
      (fun k hk ↦ (hdiff k).mono (interior_mono (hK_mono (hk.trans k.le_succ))))
      fun k hk z hz ↦ (hP_lt k z (hK_mono hk (interior_subset hz))).le
  -- Every point of `Ω` lies in some `K m`, inside the interior of `K (m + 1)`.
  have hglue := contDiffOn_and_conjWirtingerDeriv_eq_of_locally_eq_add (G := G)
    (n := n) (U := Ω) (v := fun _ : Unit ↦ (1 : ℂ)) (f := fun _ ↦ f) (by exact_mod_cast hn)
    fun z hz ↦ by
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hΩ.iUnion_filledExhaustion.symm ▸ hz : z ∈ ⋃ k, K k)
      obtain ⟨R, hR, hGR⟩ := hkey (m + 1)
      exact ⟨interior (K (m + 1)), isOpen_interior, hK_int m hm, h (m + 1), R,
        (hh (m + 1)).contDiffOn,
        fun w hw _ ↦ hh_eq (m + 1) w (hK_mono (m + 1).le_succ (interior_subset hw)),
        hR.contDiffOn isOpen_interior, hGR⟩
  exact ⟨G, hglue.1, fun z hz ↦ hglue.2 z hz ()⟩

/-- *Affine solution space of $`\bar\partial u = f`.* Given a particular $`C^n` solution {lean}`u₀`
of $`\bar\partial u_0 = f` on an open set $`\Omega \subseteq \mathbb{C}`, for $`n \ge 1`, another
function {lean}`u` is a $`C^n` solution of $`\bar\partial u = f` on {lean}`Ω` if and only if
$`u - u_0` is holomorphic on {lean}`Ω`. -/
theorem contDiffOn_and_conjWirtingerDeriv_apply_one_eq_iff {u₀ u f : ℂ → W}
    {Ω : Set ℂ} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu₀ : ContDiffOn ℝ n u₀ Ω)
    (hsol : ∀ z ∈ Ω, conjWirtingerDeriv u₀ z 1 = f z) :
    (ContDiffOn ℝ n u Ω ∧ ∀ z ∈ Ω, conjWirtingerDeriv u z 1 = f z) ↔
      DifferentiableOn ℂ (u - u₀) Ω := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  constructor
  · rintro ⟨hu, huf⟩
    exact differentiableOn_sub_of_conjWirtingerDeriv_eq hΩ (hu.differentiableOn hn0)
      (hu₀.differentiableOn hn0) fun z hz ↦ by rw [huf z hz, hsol z hz]
  · intro hdiff
    have hcd : ContDiffOn ℝ n (u - u₀) Ω :=
      ((DifferentiableOn.contDiffOn hdiff hΩ).of_le le_top).restrict_scalars ℝ
    have hu_eq : u = u₀ + (u - u₀) := by ext z; simp
    refine ⟨hu_eq ▸ hu₀.add hcd, fun z hz ↦ ?_⟩
    have hd₀ : DifferentiableAt ℝ u₀ z :=
      (hu₀.contDiffAt (hΩ.mem_nhds hz)).differentiableAt hn0
    have hdh : DifferentiableAt ℂ (u - u₀) z := hdiff.differentiableAt (hΩ.mem_nhds hz)
    rw [hu_eq, conjWirtingerDeriv_add hd₀ (hdh.restrictScalars ℝ), add_apply, hsol z hz,
      hdh.conjWirtingerDeriv_eq_zero, zero_apply, add_zero]

/-- *Closed completion on an open subset of $`\mathbb{C}`.* For every $`C^n` function
$`f : \mathbb{C} \to W` on an arbitrary open set $`\Omega \subseteq \mathbb{C}` with $`1 \le m` and
$`m + 1 \le n`, there exists a $`C^m` function $`g : \mathbb{C} \to W` on {lean}`Ω` solving
$`\bar\partial g = \partial f` on {lean}`Ω`. When $`W = \mathbb{C}`, this is the coefficient
equation for $`g\,dz + f\,d\bar{z}` to be closed. -/
theorem _root_.IsOpen.exists_contDiffOn_conjWirtingerDeriv_eq_wirtingerDeriv {m n : ℕ∞}
    {f : ℂ → W} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    (hf : ContDiffOn ℝ n f Ω) :
    ∃ g : ℂ → W, ContDiffOn ℝ m g Ω ∧
      ∀ z ∈ Ω, conjWirtingerDeriv g z 1 = wirtingerDeriv f z 1 :=
  hΩ.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq hm
    (hf.wirtingerDeriv_apply_of_isOpen hΩ (by exact_mod_cast hmn) 1)

/-- *The Dolbeault lemma on the plane.* Every $`C^n` function $`f : \mathbb{C} \to W`, $`n \ge 1`,
is $`\bar\partial g` for a $`C^n` function $`g`; no support condition on {lean}`f` is needed. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eq {f : ℂ → W} (hn : 1 ≤ n)
    (hf : ContDiff ℝ n f) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ z, conjWirtingerDeriv g z 1 = f z := by
  obtain ⟨g, hg, hgf⟩ :=
    isOpen_univ.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq hn hf.contDiffOn
  exact ⟨g, contDiffOn_univ.1 hg, fun z ↦ hgf z (mem_univ z)⟩

/-! ### Smooth data with holomorphic differences

Smooth functions $`g(k)` on open sets $`\Omega k \subseteq \mathbb{C}` whose pairwise differences
are holomorphic have conjugate Wirtinger derivatives that agree on overlaps. On an open set $`U`
covered by the $`\Omega k` these glue to one smooth function, and the Dolbeault lemma solves for it:
some smooth $`f` on $`U` has every $`f - g(k)` holomorphic. -/

/-- *Smooth data with holomorphic differences glue on an open set.* Let $`g(k)` be smooth on open
sets $`\Omega k` covering an open set $`U \subseteq \mathbb{C}`, with $`g(k) - g(l)` complex
differentiable on $`\Omega k \cap \Omega l`. Then some $`f`, smooth on {lean}`U`, has $`f - g(k)`
complex differentiable on $`U \cap \Omega k` for every $`k`. -/
theorem _root_.IsOpen.exists_contDiffOn_differentiableOn_sub {U : Set ℂ} (hU : IsOpen U)
    {ι : Type*} {Ω : ι → Set ℂ} {g : ι → ℂ → W} (hΩ : ∀ k, IsOpen (Ω k))
    (hg : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (g k) (Ω k))
    (hgg : ∀ k l, DifferentiableOn ℂ (g k - g l) (Ω k ∩ Ω l))
    (hcov : U ⊆ ⋃ k, Ω k) :
    ∃ f : ℂ → W, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      ∀ k, DifferentiableOn ℂ (f - g k) (U ∩ Ω k) := by
  classical
  -- The real differentiability of `g k` at points of `Ω k`.
  have hgd (k : ι) {z : ℂ} (hz : z ∈ Ω k) : DifferentiableAt ℝ (g k) z :=
    ((hg k).contDiffAt ((hΩ k).mem_nhds hz)).differentiableAt (by simp)
  -- `\bar∂ (g k)` and `\bar∂ (g l)` agree on `Ω k ∩ Ω l`.
  have hagree (k l : ι) {z : ℂ} (hk : z ∈ Ω k) (hl : z ∈ Ω l) :
      conjWirtingerDeriv (g k) z 1 = conjWirtingerDeriv (g l) z 1 := by
    have hkl : DifferentiableAt ℂ (g k - g l) z :=
      (hgg k l).differentiableAt (((hΩ k).inter (hΩ l)).mem_nhds ⟨hk, hl⟩)
    have := congrArg (· 1) hkl.conjWirtingerDeriv_eq_zero
    simp only [conjWirtingerDeriv_sub (hgd k hk) (hgd l hl)] at this
    simpa [sub_eq_zero] using this
  -- The glued datum: `\bar∂` of any `g k` defined at the point.
  let θ : ℂ → W := fun z ↦
    if h : ∃ k, z ∈ Ω k then conjWirtingerDeriv (g h.choose) z 1 else 0
  have hθ (k : ι) {z : ℂ} (hz : z ∈ Ω k) : θ z = conjWirtingerDeriv (g k) z 1 := by
    have h : ∃ k, z ∈ Ω k := ⟨k, hz⟩
    simp only [θ, h, ↓reduceDIte]
    exact hagree _ _ h.choose_spec hz
  have hθs : ContDiffOn ℝ (⊤ : ℕ∞) θ U := by
    refine contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hz)
    refine ⟨Ω k, hΩ k, hk, ?_⟩
    refine (((hg k).conjWirtingerDeriv_apply_of_isOpen (hΩ k) (by simp) 1).mono
      inter_subset_right).congr ?_
    exact fun w hw ↦ hθ k hw.2
  obtain ⟨f, hf, hfθ⟩ :=
    hU.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq (n := ⊤) le_top hθs
  refine ⟨f, hf, fun k z hz ↦ ?_⟩
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (f - g k) z := hfd.sub (hgd k hz.2)
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hd).2 ?_)
    |>.differentiableWithinAt
  rw [conjWirtingerDeriv_sub hfd (hgd k hz.2), sub_apply, hfθ z hz.1,
    hθ k hz.2, sub_self]

end TauCeti
