/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.RealInterpolation
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov
public import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import scripts.DocRoles

set_option doc.verso true

/-!
# Real interpolation of Bessel-potential Sobolev spaces

Let $`E` be a finite-dimensional real inner product space and $`F` a complex Banach space. For
$`1 \le p, q \le \infty`, distinct smoothness orders $`s_0 \ne s_1`, and $`0 < \theta < 1`, the
Bessel-potential spaces $`H^{s_0,p}(E, F)` and $`H^{s_1,p}(E, F)` embed continuously and injectively
into the tempered distributions ({name}`BesselPotentialSpace.toDistrCLM`), forming a compatible
couple ({name}`TauCeti.CompatibleCouple.besselPotentialSpace`). Its real interpolation space is the
inhomogeneous Besov space of order $`s_{\theta} = (1 - \theta) s_0 + \theta s_1` and fine index
$`q`:

$`(H^{s_0,p}(E, F), H^{s_1,p}(E, F))_{\theta,q}` is isomorphic, by a continuous $`\mathbb{C}`-linear
equivalence, to $`B^{s_\theta}_{p,q}(E, F)`,

built from the Littlewood–Paley blocks $`\Delta_j` of any bump function $`\varphi`.

For $`p = q = 2` and values in a complex Hilbert space $`H`, $`B^{s_{\theta}}_{2,2}(E, H)` agrees
with $`H^{s_{\theta}}(E, H)` ({name}`TauCeti.BesovSpace.besselPotentialSpaceEquiv`), giving the
Hilbert-space Sobolev interpolation identity

$`(H^{s_0}(E, H), H^{s_1}(E, H))_{\theta,2}` is isomorphic, by a continuous $`\mathbb{C}`-linear
equivalence, to $`H^{s_\theta}(E, H)`

with no auxiliary Littlewood–Paley bump function in its statement.

The proof follows Bergh–Löfström, Theorems 6.2.4 and 6.4.5(4), by sandwiching the Bessel-potential
couple between two Besov couples at the extreme fine indices $`1` and $`\infty`:

* Each endpoint satisfies the continuous inclusions
  $`B^{s_i}_{p,1}(E, F) \subseteq H^{s_i,p}(E, F) \subseteq B^{s_i}_{p,\infty}(E, F)`
  ({name}`TauCeti.BesovSpace.toBesselPotentialSpace` and {name}`BesselPotentialSpace.toBesovSpace`).
* Lifting these inclusions to the sum spaces gives couple morphisms
  {forward}`TauCeti.CompatibleCouple.besovOneToBesselPotentialSpaceSum` and
  {forward}`TauCeti.CompatibleCouple.besselPotentialSpaceToBesovTopSum` that preserve the ambient
  tempered distribution.
* Because $`(B^{s_0}_{p,q_0}, B^{s_1}_{p,q_1})_{\theta,q}` is isomorphic, by a continuous
  $`\mathbb{C}`-linear equivalence, to $`B^{s_\theta}_{p,q}`
  ({name}`TauCeti.CompatibleCouple.besovKMethodEquiv`) does not depend on $`q_0` or $`q_1`, both
  outer couples have the same real interpolation space $`B^{s_{\theta}}_{p,q}`, and functoriality of
  the $`K`-method ({name}`TauCeti.CompatibleCouple.KMethodSpace.map`) furnishes mutually inverse
  continuous linear maps between $`(H^{s_0,p}, H^{s_1,p})_{\theta,q}` and $`B^{s_{\theta}}_{p,q}`.

The isomorphism need not be isometric, and the interpolation norm depends on $`q`: for
$`p = \infty`, $`\theta = 1 / 2` and $`q = 2` the constant $`1` has interpolation norm $`\sqrt{2}`
and Besov norm $`1`. For $`s_0 \le s_1` the inclusion $`H^{s_1,p} \subseteq H^{s_0,p}` does not
increase norms ({name}`BesselPotentialSpace.norm_inclusion_apply_le`), so the sum
$`H^{s_0,p} + H^{s_1,p}` is $`H^{s_0,p}` with its own norm, and an element $`u \in H^{s_1,p}` with
the same norm in $`H^{s_0,p}` has $`K(t, u) = \min(1, t) \, \|u\|` and interpolation norm
$`c_{\theta,q} \|u\|`, where $`c_{\theta,q}` is {name}`TauCeti.CompatibleCouple.kMethodConst`: $`1`
for $`q = \infty` and $`0 \le \theta \le 1` ({name}`TauCeti.CompatibleCouple.kMethodConst_top`), and
$`\sqrt{2}` for $`\theta = 1 / 2`, $`q = 2`
({name}`TauCeti.CompatibleCouple.kMethodConst_half_two`). Examples are the constant $`1` in
$`H^{s,\infty}` and, in $`H^{s,1}`, the Bessel potentials of nonnegative integrable functions
({name}`BesselPotentialSpace.norm_inclusion_ofLp_of_norm_integral_eq`).

## Main declarations

* {forward}`TauCeti.CompatibleCouple.besselPotentialSpaceSumToMin`: the inclusion of the sum space
  of the couple $`(H^{s_0,p}(E, F), H^{s_1,p}(E, F))` into $`H^{\min s_0 s_1, p}`.
* {forward}`TauCeti.CompatibleCouple.besovOneToBesselPotentialSpaceSum` and
  {forward}`TauCeti.CompatibleCouple.besselPotentialSpaceToBesovTopSum`: the sandwich morphisms of
  sum spaces induced by $`B^s_{p,1} \subseteq H^{s,p} \subseteq B^s_{p,\infty}`.
* {forward}`TauCeti.CompatibleCouple.besselPotentialSpaceKMethodEquiv`: the Banach-space isomorphism
  $`(H^{s_0,p}(E, F), H^{s_1,p}(E, F))_{\theta,q}` is isomorphic, by a continuous
  $`\mathbb{C}`-linear equivalence, to $`B^{(1 - \theta) s_0 + \theta s_1}_{p,q}(E, F)`, keeping the
  underlying tempered distribution.
* {forward}`TauCeti.CompatibleCouple.mem_range_sumSpaceEmbed_besselPotentialSpace`,
  {forward}`TauCeti.CompatibleCouple.mem_kMethod_besselPotentialSpace_iff`, and
  {forward}`TauCeti.CompatibleCouple.memBesov_iff_exists_mem_kMethod_besselPotentialSpace`:
  membership and image characterizations of $`(H^{s_0,p}, H^{s_1,p})_{\theta,q}`.
* {forward}`TauCeti.CompatibleCouple.norm_besselPotentialSpace_fstToSum`,
  {forward}`TauCeti.CompatibleCouple.kFunctional_besselPotentialSpace_sndToSum` and
  {forward}`TauCeti.CompatibleCouple.kMethodENorm_besselPotentialSpace_sndToSum`: for
  $`s_0 \le s_1`, the sum norm, and the $`K`-functional and interpolation norm of an element of
  $`H^{s_1,p}` whose two norms agree.
* {forward}`TauCeti.CompatibleCouple.mem_kMethod_besselPotentialSpace_two_iff`,
  {forward}`TauCeti.CompatibleCouple.memSobolev_iff_exists_mem_kMethod_besselPotentialSpace_two`,
  and {forward}`TauCeti.CompatibleCouple.besselPotentialSpaceHilbertKMethodEquiv`: the Hilbert-space
  specialization $`(H^{s_0}(E, H), H^{s_1}(E, H))_{\theta,2}` is isomorphic, by a continuous
  $`\mathbb{C}`-linear equivalence, to $`H^{(1 - \theta) s_0 + \theta s_1}(E, H)`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Grundlehren 223, Springer,
  1976, Theorems 6.2.4 and 6.4.5(4).
* H. Triebel, _Interpolation Theory, Function Spaces, Differential Operators_, North-Holland,
  1978, §2.4.2.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace CompatibleCouple

open BesselPotentialSpace TemperedDistribution KMethodSpace

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-! ### The Bessel-potential compatible couple and its Besov sandwich -/

section Couple

section Exponents

variable {s₀ s₁ : ℝ} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- A Schwartz function has the same class in the sum space $`H^{s_0,p_0} + H^{s_1,p_1}` whether it
is read in $`H^{s_0,p_0}` or in $`H^{s_1,p_1}`. -/
theorem besselPotentialSpace_fstToSum_toBesselPotentialSpaceCLM (f : 𝓢(E, F)) :
    (besselPotentialSpace E F s₀ p₀ s₁ p₁).fstToSum
        (SchwartzMap.toBesselPotentialSpaceCLM s₀ p₀ f) =
      (besselPotentialSpace E F s₀ p₀ s₁ p₁).sndToSum
        (SchwartzMap.toBesselPotentialSpaceCLM s₁ p₁ f) :=
  (besselPotentialSpace E F s₀ p₀ s₁ p₁).sumSpace_ext <| by
    simp [SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

/-- A pair $`(u_0, u_1)` lies in the intersection of $`(H^{s_0,p_0}, H^{s_1,p_1})` if and only if
$`u_0` and $`u_1` represent the same tempered distribution. -/
theorem mem_besselPotentialSpace_inter_iff {x : H^{s₀, p₀}(E, F) × H^{s₁, p₁}(E, F)} :
    x ∈ (besselPotentialSpace E F s₀ p₀ s₁ p₁).inter ↔ x.1.toDistr = x.2.toDistr := by
  simp [mem_inter_iff]

/-- Two decompositions in $`H^{s_0,p_0} + H^{s_1,p_1}` agree if and only if their sums agree in
$`\mathcal{S}'(E, F)`. -/
theorem besselPotentialSpace_fstToSum_add_sndToSum_eq_iff
    {u₀ v₀ : H^{s₀, p₀}(E, F)} {u₁ v₁ : H^{s₁, p₁}(E, F)} :
    (besselPotentialSpace E F s₀ p₀ s₁ p₁).fstToSum u₀ +
          (besselPotentialSpace E F s₀ p₀ s₁ p₁).sndToSum u₁ =
        (besselPotentialSpace E F s₀ p₀ s₁ p₁).fstToSum v₀ +
          (besselPotentialSpace E F s₀ p₀ s₁ p₁).sndToSum v₁ ↔
      u₀.toDistr + u₁.toDistr = v₀.toDistr + v₁.toDistr := by
  rw [← (besselPotentialSpace E F s₀ p₀ s₁ p₁).sumSpaceEmbed_injective.eq_iff]
  simp

end Exponents

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {s₀ s₁ : ℝ}

variable (E F p s₀ s₁) in
/-- The sum space $`H^{s_0,p} + H^{s_1,p}` lies in $`H^{\min s_0 s_1, p}`: the map induced by the
inclusions of $`H^{s_0,p}` and $`H^{s_1,p}` into $`H^{\min s_0 s_1, p}`. It keeps the underlying
tempered distribution ({forward}`TauCeti.CompatibleCouple.toDistr_besselPotentialSpaceSumToMin`). -/
def besselPotentialSpaceSumToMin :
    (besselPotentialSpace E F s₀ p s₁ p).SumSpace →L[ℂ] H^{min s₀ s₁, p}(E, F) :=
  (besselPotentialSpace E F s₀ p s₁ p).sumLift (inclusion (min_le_left s₀ s₁))
    (inclusion (min_le_right s₀ s₁)) fun x ↦ BesselPotentialSpace.ext <| by
      simpa [toDistr_inclusion] using (besselPotentialSpace E F s₀ p s₁ p).embed₀_interFst x

@[simp]
theorem besselPotentialSpaceSumToMin_fstToSum (x : H^{s₀, p}(E, F)) :
    besselPotentialSpaceSumToMin E F p s₀ s₁ ((besselPotentialSpace E F s₀ p s₁ p).fstToSum x) =
      inclusion (min_le_left s₀ s₁) x :=
  sumLift_fstToSum _ _ _ _ x

@[simp]
theorem besselPotentialSpaceSumToMin_sndToSum (x : H^{s₁, p}(E, F)) :
    besselPotentialSpaceSumToMin E F p s₀ s₁ ((besselPotentialSpace E F s₀ p s₁ p).sndToSum x) =
      inclusion (min_le_right s₀ s₁) x :=
  sumLift_sndToSum _ _ _ _ x

@[simp]
theorem toDistr_besselPotentialSpaceSumToMin (w : (besselPotentialSpace E F s₀ p s₁ p).SumSpace) :
    (besselPotentialSpaceSumToMin E F p s₀ s₁ w).toDistr =
      (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed w := by
  obtain ⟨x₀, x₁, rfl⟩ := (besselPotentialSpace E F s₀ p s₁ p).exists_fstToSum_add_sndToSum_eq w
  simp [toDistr_inclusion]

private theorem besovOneToBesselPotentialSpaceSum_compat {φ : ContDiffBump (0 : E)}
    (x : (besov F φ s₀ s₁ p 1 1).inter) :
    (besselPotentialSpace E F s₀ p s₁ p).fstToSum
        (BesovSpace.toBesselPotentialSpace ((besov F φ s₀ s₁ p 1 1).interFst x)) =
      (besselPotentialSpace E F s₀ p s₁ p).sndToSum
        (BesovSpace.toBesselPotentialSpace ((besov F φ s₀ s₁ p 1 1).interSnd x)) :=
  (besselPotentialSpace E F s₀ p s₁ p).sumSpace_ext <| by
    simpa using (besov F φ s₀ s₁ p 1 1).embed₀_interFst x

/-- The continuous inclusion from $`B^{s_0}_{p,1} + B^{s_1}_{p,1}` into $`H^{s_0,p} + H^{s_1,p}` (a
continuous $`\mathbb{C}`-linear map) induced by {name}`TauCeti.BesovSpace.toBesselPotentialSpace` on
each endpoint. -/
def besovOneToBesselPotentialSpaceSum {φ : ContDiffBump (0 : E)} :
    (besov F φ s₀ s₁ p 1 1).SumSpace →L[ℂ] (besselPotentialSpace E F s₀ p s₁ p).SumSpace :=
  (besov F φ s₀ s₁ p 1 1).sumLift
    ((besselPotentialSpace E F s₀ p s₁ p).fstToSum.comp BesovSpace.toBesselPotentialSpace)
    ((besselPotentialSpace E F s₀ p s₁ p).sndToSum.comp BesovSpace.toBesselPotentialSpace)
    besovOneToBesselPotentialSpaceSum_compat

@[simp]
theorem besovOneToBesselPotentialSpaceSum_fstToSum {φ : ContDiffBump (0 : E)}
    (u₀ : BesovSpace F φ s₀ p 1) :
    besovOneToBesselPotentialSpaceSum ((besov F φ s₀ s₁ p 1 1).fstToSum u₀) =
      (besselPotentialSpace E F s₀ p s₁ p).fstToSum (BesovSpace.toBesselPotentialSpace u₀) := by
  rw [besovOneToBesselPotentialSpaceSum]
  exact ((besov F φ s₀ s₁ p 1 1).sumLift_fstToSum _ _ _ u₀).trans (by simp)

@[simp]
theorem besovOneToBesselPotentialSpaceSum_sndToSum {φ : ContDiffBump (0 : E)}
    (u₁ : BesovSpace F φ s₁ p 1) :
    besovOneToBesselPotentialSpaceSum ((besov F φ s₀ s₁ p 1 1).sndToSum u₁) =
      (besselPotentialSpace E F s₀ p s₁ p).sndToSum (BesovSpace.toBesselPotentialSpace u₁) := by
  rw [besovOneToBesselPotentialSpaceSum]
  exact ((besov F φ s₀ s₁ p 1 1).sumLift_sndToSum _ _ _ u₁).trans (by simp)

@[simp]
theorem sumSpaceEmbed_besovOneToBesselPotentialSpaceSum {φ : ContDiffBump (0 : E)}
    (u : (besov F φ s₀ s₁ p 1 1).SumSpace) :
    (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed (besovOneToBesselPotentialSpaceSum u) =
      (besov F φ s₀ s₁ p 1 1).sumSpaceEmbed u := by
  obtain ⟨u₀, u₁, rfl⟩ := (besov F φ s₀ s₁ p 1 1).exists_fstToSum_add_sndToSum_eq u
  simp

private theorem besselPotentialSpaceToBesovTopSum_compat (φ : ContDiffBump (0 : E))
    (x : (besselPotentialSpace E F s₀ p s₁ p).inter) :
    (besov F φ s₀ s₁ p ∞ ∞).fstToSum
        (toBesovSpace φ ((besselPotentialSpace E F s₀ p s₁ p).interFst x)) =
      (besov F φ s₀ s₁ p ∞ ∞).sndToSum
        (toBesovSpace φ ((besselPotentialSpace E F s₀ p s₁ p).interSnd x)) :=
  (besov F φ s₀ s₁ p ∞ ∞).sumSpace_ext <| by
    simpa using (besselPotentialSpace E F s₀ p s₁ p).embed₀_interFst x

/-- The continuous inclusion from $`H^{s_0,p} + H^{s_1,p}` into
$`B^{s_0}_{p,\infty} + B^{s_1}_{p,\infty}` (a continuous $`\mathbb{C}`-linear map) induced by
{name}`BesselPotentialSpace.toBesovSpace` on each endpoint. -/
def besselPotentialSpaceToBesovTopSum (φ : ContDiffBump (0 : E)) :
    (besselPotentialSpace E F s₀ p s₁ p).SumSpace →L[ℂ] (besov F φ s₀ s₁ p ∞ ∞).SumSpace :=
  (besselPotentialSpace E F s₀ p s₁ p).sumLift
    ((besov F φ s₀ s₁ p ∞ ∞).fstToSum.comp (toBesovSpace φ))
    ((besov F φ s₀ s₁ p ∞ ∞).sndToSum.comp (toBesovSpace φ))
    (besselPotentialSpaceToBesovTopSum_compat φ)

@[simp]
theorem besselPotentialSpaceToBesovTopSum_fstToSum (φ : ContDiffBump (0 : E))
    (u₀ : H^{s₀, p}(E, F)) :
    besselPotentialSpaceToBesovTopSum φ ((besselPotentialSpace E F s₀ p s₁ p).fstToSum u₀) =
      (besov F φ s₀ s₁ p ∞ ∞).fstToSum (toBesovSpace φ u₀) := by
  rw [besselPotentialSpaceToBesovTopSum]
  exact ((besselPotentialSpace E F s₀ p s₁ p).sumLift_fstToSum _ _ _ u₀).trans (by simp)

@[simp]
theorem besselPotentialSpaceToBesovTopSum_sndToSum (φ : ContDiffBump (0 : E))
    (u₁ : H^{s₁, p}(E, F)) :
    besselPotentialSpaceToBesovTopSum φ ((besselPotentialSpace E F s₀ p s₁ p).sndToSum u₁) =
      (besov F φ s₀ s₁ p ∞ ∞).sndToSum (toBesovSpace φ u₁) := by
  rw [besselPotentialSpaceToBesovTopSum]
  exact ((besselPotentialSpace E F s₀ p s₁ p).sumLift_sndToSum _ _ _ u₁).trans (by simp)

@[simp]
theorem sumSpaceEmbed_besselPotentialSpaceToBesovTopSum (φ : ContDiffBump (0 : E))
    (u : (besselPotentialSpace E F s₀ p s₁ p).SumSpace) :
    (besov F φ s₀ s₁ p ∞ ∞).sumSpaceEmbed (besselPotentialSpaceToBesovTopSum φ u) =
      (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed u := by
  obtain ⟨u₀, u₁, rfl⟩ := (besselPotentialSpace E F s₀ p s₁ p).exists_fstToSum_add_sndToSum_eq u
  simp

end Couple

/-! ### Real interpolation of $`H^{s,p}` -/

/-- Every tempered distribution in $`B^{(1 - \theta) s_0 + \theta s_1}_{p,q}` lies in the sum space
of $`(H^{s_0,p}, H^{s_1,p})` when $`s_0 \ne s_1` and $`0 < \theta < 1`: it lies in
$`B^{s_0}_{p,1} + B^{s_1}_{p,1}`, which embeds into $`H^{s_0,p} + H^{s_1,p}`. -/
theorem mem_range_sumSpaceEmbed_besselPotentialSpace {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ContDiffBump (0 : E)} {s₀ s₁ θ : ℝ} (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1) {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ ((1 - θ) * s₀ + θ * s₁) p q) :
    u ∈ range (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed := by
  obtain ⟨w, rfl⟩ := mem_range_sumSpaceEmbed_besov (q₀ := 1) (q₁ := 1) hs hθ hu
  exact ⟨besovOneToBesselPotentialSpaceSum w, by simp⟩

section Interpolation

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : ContDiffBump (0 : E)) {s₀ s₁ θ : ℝ} {q : ℝ≥0∞}

section Equiv

variable [Fact (1 ≤ q)] (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)

private def besovOneToBesselPotentialSpaceKMethod {φ : ContDiffBump (0 : E)} :
    (besov F φ s₀ s₁ p 1 1).KMethodSpace θ q →L[ℂ]
      (besselPotentialSpace E F s₀ p s₁ p).KMethodSpace θ q :=
  map besovOneToBesselPotentialSpaceSum.toLinearMap
    (T₀ := BesovSpace.toBesselPotentialSpace)
    (T₁ := BesovSpace.toBesselPotentialSpace)
    (fun x ↦ by simp) (fun x ↦ by simp)

private def besselPotentialSpaceToBesovTopKMethod :
    (besselPotentialSpace E F s₀ p s₁ p).KMethodSpace θ q →L[ℂ]
      (besov F φ s₀ s₁ p ∞ ∞).KMethodSpace θ q :=
  map (besselPotentialSpaceToBesovTopSum φ).toLinearMap
    (T₀ := toBesovSpace φ)
    (T₁ := toBesovSpace φ)
    (fun x ↦ by simp) (fun x ↦ by simp)

/-- *Real interpolation of Bessel-potential spaces* (Bergh–Löfström, Theorems 6.2.4 and 6.4.5(4)).
For $`s_0 \ne s_1`, $`0 < \theta < 1`, $`1 \le p \le \infty` and $`1 \le q \le \infty`, the real
interpolation space $`(H^{s_0,p}, H^{s_1,p})_{\theta,q}` is the Besov space $`B^{s_{\theta}}_{p,q}`
with $`s_{\theta} = (1 - \theta) s_0 + \theta s_1`, with equivalent norms. The isomorphism keeps the
underlying tempered distribution
({forward}`TauCeti.CompatibleCouple.toDistr_besselPotentialSpaceKMethodEquiv_apply`). -/
def besselPotentialSpaceKMethodEquiv :
    (besselPotentialSpace E F s₀ p s₁ p).KMethodSpace θ q ≃L[ℂ]
      BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((besovKMethodEquiv (q₀ := ∞) (q₁ := ∞) hs hθ).toContinuousLinearMap.comp
      (besselPotentialSpaceToBesovTopKMethod φ))
    (besovOneToBesselPotentialSpaceKMethod.comp
      (besovKMethodEquiv (q₀ := 1) (q₁ := 1) hs hθ).symm.toContinuousLinearMap)
    (ContinuousLinearMap.ext fun v ↦ BesovSpace.ext <| by
      simp [besovOneToBesselPotentialSpaceKMethod, besselPotentialSpaceToBesovTopKMethod])
    (ContinuousLinearMap.ext fun u ↦ KMethodSpace.ext <|
      (besselPotentialSpace E F s₀ p s₁ p).sumSpace_ext <| by
        simp [besovOneToBesselPotentialSpaceKMethod, besselPotentialSpaceToBesovTopKMethod])

@[simp]
theorem toDistr_besselPotentialSpaceKMethodEquiv_apply
    (u : (besselPotentialSpace E F s₀ p s₁ p).KMethodSpace θ q) :
    (besselPotentialSpaceKMethodEquiv φ hs hθ u).toDistr =
      (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed (toSumₗ u) := by
  simp [besselPotentialSpaceKMethodEquiv, besselPotentialSpaceToBesovTopKMethod]

@[simp]
theorem sumSpaceEmbed_toSumₗ_besselPotentialSpaceKMethodEquiv_symm_apply
    (v : BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q) :
    (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed
        (toSumₗ ((besselPotentialSpaceKMethodEquiv φ hs hθ).symm v)) = v.toDistr := by
  rw [← toDistr_besselPotentialSpaceKMethodEquiv_apply φ hs hθ,
    ContinuousLinearEquiv.apply_symm_apply]

end Equiv

/-- *Real interpolation of Bessel-potential spaces*, membership form: for $`s_0 \ne s_1`,
$`0 < \theta < 1` and $`1 \le q`, an element {lean}`u` of $`H^{s_0,p} + H^{s_1,p}` lies in
$`(H^{s_0,p}, H^{s_1,p})_{\theta,q}` exactly when its tempered distribution lies in the Besov space
$`B^{s_{\theta}}_{p,q}`, where $`s_{\theta} = (1 - \theta) s_0 + \theta s_1`. -/
theorem mem_kMethod_besselPotentialSpace_iff (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1) (hq : 1 ≤ q)
    {u : (besselPotentialSpace E F s₀ p s₁ p).SumSpace} :
    u ∈ (besselPotentialSpace E F s₀ p s₁ p).kMethod θ q ↔
      ((besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed u).MemBesov φ
        ((1 - θ) * s₀ + θ * s₁) p q := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simpa using (besselPotentialSpaceKMethodEquiv φ hs hθ (KMethodSpace.mk u hu)).memBesov_toDistr
  · have h := sumSpaceEmbed_toSumₗ_besselPotentialSpaceKMethodEquiv_symm_apply φ hs hθ
      hu.toBesovSpace
    rw [MemBesov.toDistr_toBesovSpace] at h
    rw [← sumSpace_ext _ h]
    exact toSumₗ_mem _

/-- *Real interpolation of Bessel-potential spaces*, image form: for $`s_0 \ne s_1`,
$`0 < \theta < 1` and $`1 \le q`, a tempered distribution lies in the Besov space
$`B^{s_{\theta}}_{p,q}`, where $`s_{\theta} = (1 - \theta) s_0 + \theta s_1`, exactly when it is the
image of an element of $`(H^{s_0,p}, H^{s_1,p})_{\theta,q}`. -/
theorem memBesov_iff_exists_mem_kMethod_besselPotentialSpace (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)
    (hq : 1 ≤ q) {v : 𝓢'(E, F)} :
    v.MemBesov φ ((1 - θ) * s₀ + θ * s₁) p q ↔
      ∃ u ∈ (besselPotentialSpace E F s₀ p s₁ p).kMethod θ q,
        (besselPotentialSpace E F s₀ p s₁ p).sumSpaceEmbed u = v := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have : Fact (1 ≤ q) := ⟨hq⟩
    exact ⟨_, toSumₗ_mem ((besselPotentialSpaceKMethodEquiv φ hs hθ).symm hv.toBesovSpace),
      by simp⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_kMethod_besselPotentialSpace_iff φ hs hθ hq).1 hu

end Interpolation

/-! ### Elements with equal norms in $`H^{s_0,p}` and $`H^{s_1,p}` -/

section Contraction

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {s₀ s₁ : ℝ}

/-- The inclusion $`H^{s_1,p} \subseteq H^{s_0,p}` is compatible with the embeddings of the couple
$`(H^{s_0,p}, H^{s_1,p})` into the tempered distributions. -/
private theorem besselPotentialSpace_embed₀_inclusion (h : s₀ ≤ s₁) (u : H^{s₁, p}(E, F)) :
    (besselPotentialSpace E F s₀ p s₁ p).embed₀ (inclusion h u) =
      (besselPotentialSpace E F s₀ p s₁ p).embed₁ u := by
  simp

/-- *The sum norm of the Bessel-potential couple.* For $`s_0 \le s_1`, the sum
$`H^{s_0,p} + H^{s_1,p}` is $`H^{s_0,p}` with its own norm. -/
theorem norm_besselPotentialSpace_fstToSum (h : s₀ ≤ s₁) (u : H^{s₀, p}(E, F)) :
    ‖(besselPotentialSpace E F s₀ p s₁ p).fstToSum u‖ = ‖u‖ :=
  norm_fstToSum_of_norm_le (besselPotentialSpace_embed₀_inclusion h)
    (norm_inclusion_apply_le h) u

/-- *The $`K`-functional in the Bessel-potential couple.* For $`s_0 \le s_1` and $`u \in H^{s_1,p}`
with the same norm in $`H^{s_0,p}`, $`K(t, u) = \min(1, t) \, \|u\|` for $`t \ge 0`. -/
theorem kFunctional_besselPotentialSpace_sndToSum (h : s₀ ≤ s₁) {u : H^{s₁, p}(E, F)}
    (hu : ‖inclusion h u‖ = ‖u‖) {t : ℝ} (ht : 0 ≤ t) :
    (besselPotentialSpace E F s₀ p s₁ p).kFunctional t
        ((besselPotentialSpace E F s₀ p s₁ p).sndToSum u) = min 1 t * ‖u‖ :=
  kFunctional_sndToSum_of_norm_le (besselPotentialSpace_embed₀_inclusion h)
    (norm_inclusion_apply_le h) hu ht

/-- *The real interpolation norm in the Bessel-potential couple.* For $`s_0 \le s_1` and
$`u \in H^{s_1,p}` with the same norm in $`H^{s_0,p}`, the $`K`-method norm of {lean}`u` is
$`c_{\theta,q} \|u\|`, where $`c_{\theta,q}` is {name}`TauCeti.CompatibleCouple.kMethodConst`. -/
theorem kMethodENorm_besselPotentialSpace_sndToSum (h : s₀ ≤ s₁) {u : H^{s₁, p}(E, F)}
    (hu : ‖inclusion h u‖ = ‖u‖) (θ : ℝ) (q : ℝ≥0∞) :
    (besselPotentialSpace E F s₀ p s₁ p).kMethodENorm θ q
        ((besselPotentialSpace E F s₀ p s₁ p).sndToSum u) = kMethodConst θ q * ‖u‖ₑ :=
  kMethodENorm_sndToSum_of_norm_le (besselPotentialSpace_embed₀_inclusion h)
    (norm_inclusion_apply_le h) hu θ q

end Contraction

end Banach

/-! ### The $`L^2` Hilbert-space Sobolev scale -/

section Hilbert

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {s₀ s₁ θ : ℝ}

/-- Every tempered distribution in $`H^{(1 - \theta) s_0 + \theta s_1}(E, H)` lies in the sum space
of $`(H^{s_0}(E, H), H^{s_1}(E, H))` when $`s_0 \ne s_1` and $`0 < \theta < 1`. -/
theorem mem_range_sumSpaceEmbed_besselPotentialSpace_two (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)
    {u : 𝓢'(E, H)} (hu : u.MemSobolev ((1 - θ) * s₀ + θ * s₁) 2) :
    u ∈ range (besselPotentialSpace E H s₀ 2 s₁ 2).sumSpaceEmbed :=
  mem_range_sumSpaceEmbed_besselPotentialSpace hs hθ
    ((memBesov_two_two_iff_memSobolev (default : ContDiffBump (0 : E))).2 hu)

/-- *Real interpolation of Hilbert-space Sobolev spaces*, membership form: for $`s_0 \ne s_1` and
$`0 < \theta < 1`, an element of $`H^{s_0}(E, H) + H^{s_1}(E, H)` lies in
$`(H^{s_0}(E, H), H^{s_1}(E, H))_{\theta,2}` if and only if its ambient tempered distribution lies
in $`H^{(1 - \theta) s_0 + \theta s_1}(E, H)`. -/
theorem mem_kMethod_besselPotentialSpace_two_iff (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)
    {u : (besselPotentialSpace E H s₀ 2 s₁ 2).SumSpace} :
    u ∈ (besselPotentialSpace E H s₀ 2 s₁ 2).kMethod θ 2 ↔
      ((besselPotentialSpace E H s₀ 2 s₁ 2).sumSpaceEmbed u).MemSobolev
        ((1 - θ) * s₀ + θ * s₁) 2 := by
  rw [mem_kMethod_besselPotentialSpace_iff (default : ContDiffBump (0 : E)) hs hθ
    (Fact.out : (1 : ℝ≥0∞) ≤ 2), memBesov_two_two_iff_memSobolev]

/-- *Real interpolation of Hilbert-space Sobolev spaces*, image form: for $`s_0 \ne s_1` and
$`0 < \theta < 1`, a tempered distribution lies in $`H^{(1 - \theta) s_0 + \theta s_1}(E, H)` if and
only if it is the image of an element of $`(H^{s_0}(E, H), H^{s_1}(E, H))_{\theta,2}`. -/
theorem memSobolev_iff_exists_mem_kMethod_besselPotentialSpace_two (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)
    {v : 𝓢'(E, H)} :
    v.MemSobolev ((1 - θ) * s₀ + θ * s₁) 2 ↔
      ∃ u ∈ (besselPotentialSpace E H s₀ 2 s₁ 2).kMethod θ 2,
        (besselPotentialSpace E H s₀ 2 s₁ 2).sumSpaceEmbed u = v := by
  rw [← memBesov_two_two_iff_memSobolev (default : ContDiffBump (0 : E)),
    memBesov_iff_exists_mem_kMethod_besselPotentialSpace _ hs hθ (Fact.out : (1 : ℝ≥0∞) ≤ 2)]

/-- *Real interpolation of Hilbert-space Sobolev spaces.* For distinct orders $`s_0 \ne s_1` and
$`0 < \theta < 1`, the real interpolation space $`(H^{s_0}(E, H), H^{s_1}(E, H))_{\theta,2}` is
isomorphic as a Banach space to $`H^{(1 - \theta) s_0 + \theta s_1}(E, H)` via the ambient tempered
distribution. -/
def besselPotentialSpaceHilbertKMethodEquiv (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1) :
    (besselPotentialSpace E H s₀ 2 s₁ 2).KMethodSpace θ 2 ≃L[ℂ]
      H^{(1 - θ) * s₀ + θ * s₁}(E, H) :=
  (besselPotentialSpaceKMethodEquiv (default : ContDiffBump (0 : E)) hs hθ).trans
    (BesovSpace.besselPotentialSpaceEquiv H (default : ContDiffBump (0 : E))
      ((1 - θ) * s₀ + θ * s₁))

@[simp]
theorem toDistr_besselPotentialSpaceHilbertKMethodEquiv_apply (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)
    (u : (besselPotentialSpace E H s₀ 2 s₁ 2).KMethodSpace θ 2) :
    (besselPotentialSpaceHilbertKMethodEquiv hs hθ u).toDistr =
      (besselPotentialSpace E H s₀ 2 s₁ 2).sumSpaceEmbed (toSumₗ u) := by
  simp [besselPotentialSpaceHilbertKMethodEquiv]

@[simp]
theorem sumSpaceEmbed_toSumₗ_besselPotentialSpaceHilbertKMethodEquiv_symm_apply
    (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1)
    (v : H^{(1 - θ) * s₀ + θ * s₁}(E, H)) :
    (besselPotentialSpace E H s₀ 2 s₁ 2).sumSpaceEmbed
        (toSumₗ ((besselPotentialSpaceHilbertKMethodEquiv hs hθ).symm v)) =
      v.toDistr := by
  rw [← toDistr_besselPotentialSpaceHilbertKMethodEquiv_apply hs hθ,
    ContinuousLinearEquiv.apply_symm_apply]

end Hilbert

end CompatibleCouple

end TauCeti
