/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.VectorValued
public import TauCeti.Analysis.Pseudodifferential.Microlocality
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Localization
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
import TauCeti.Analysis.Pseudodifferential.Microlocal
import TauCeti.Analysis.Pseudodifferential.MicrolocalCutoff
import TauCeti.Analysis.Pseudodifferential.Symbol.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic set and microlocal elliptic regularity

A point $`(x_0, \xi_0)` with $`\xi_0 \ne 0` is _noncharacteristic_ for a symbol $`a` of order $`m`
if $`a` is elliptic in a conic neighbourhood of it at large frequencies: for a neighbourhood $`U` of
$`x_0`, an open cone $`\Gamma` containing $`\xi_0` and a radius $`R`, the value $`a(x, \xi)` is
invertible with $`\|a(x, \xi)^{-1}\| \le C \langle\xi\rangle^{-m}` whenever $`x \in U`,
$`\xi \in \Gamma` and $`\|\xi\| \ge R`, with $`C` uniform for $`x` in compact sets
({name}`TauCeti.Symbol.IsEllipticOn`). The other points $`(x_0, \xi_0)` with $`\xi_0 \ne 0` form the
*characteristic set* $`\operatorname{Char}(a)` ({forward}`TauCeti.Symbol.characteristicSet`). It is
conic, and empty for a symbol elliptic above some radius. Terms of lower order do not change it
({forward}`TauCeti.Symbol.characteristicSet_add_inclusion`): at large frequencies they are small
relative to the inverse bound, so a Neumann series keeps the perturbed symbol invertible. In
particular symbols differing by a smoothing symbol have the same characteristic set
({forward}`TauCeti.Symbol.characteristicSet_eq_of_isSmoothing_sub`).

For a classical symbol $`a` the characteristic set is read off the principal symbol: it consists of
the points $`(x, \xi)`, $`\xi \ne 0`, at which $`a_m(x, \xi)` is not invertible
({forward}`TauCeti.ClassicalSymbol.mem_characteristicSet_toSymbol_iff`). If $`a_m(x_0, \xi_0)` is
invertible, then $`a` is elliptic on the cone over a neighbourhood of $`\xi_0` at large frequencies
({name}`TauCeti.ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal`).
Conversely, if $`a` is elliptic along the ray of $`\xi`, then $`a_m(x, \xi)` is invertible
({name}`TauCeti.ClassicalSymbol.isInvertible_coefficient_principal_of_isEllipticOn`). In particular
a classical symbol has empty characteristic set exactly when it is elliptic
({forward}`TauCeti.ClassicalSymbol.characteristicSet_toSymbol_eq_empty_iff`).

This file proves *microlocal elliptic regularity* for a symbol $`a` with compact spatial support
acting on a Bessel-potential space $`H^t`: the operator $`\operatorname{Op}(a)` recovers every
singularity of $`v \in H^t` away from its characteristic set,

$`\operatorname{WF}(v) \subseteq \operatorname{WF}(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`.

It holds for *systems*, symbols with values in the continuous $`\mathbb{C}`-linear maps from $`V` to
$`W` for finite-dimensional $`W`, acting on $`v \in H^t(\mathbb{R}^n; V)`, with the wave front set
of vector-valued distributions, the union of the wave front sets of the components
({name}`Distribution.vectorWaveFrontSet`)
({forward}`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`).
In a local frame an operator between vector bundles has such a symbol, and ellipticity of a system
is invertibility of the matrix $`a(x, \xi)`, not of its entries. For a scalar symbol the wave front
set of a scalar distribution as a vector-valued one is its wave front set, and this is
{forward}`TauCeti.Symbol.waveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`.
Together with the microlocality
$`\operatorname{WF}(\operatorname{Op}(a) v) \subseteq \operatorname{WF}(v)`
({name}`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_quantizeSobolev_subset`), the two wave
front sets agree off $`\operatorname{Char}(a)`, and the singular supports agree over the points
above which $`a` has no characteristic covector.

These are consequences of their $`H^s` refinements, which measure the Sobolev regularity of a
vector-valued distribution in a direction by its $`H^s` wave front set, the union of the $`H^s` wave
front sets of its components ({name}`Distribution.vectorSobolevWaveFrontSet`). A system of order
$`m` loses at most $`m` orders of microlocal Sobolev regularity,
$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) v) \subseteq \operatorname{WF}_s(v)`
({forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`), and off
its characteristic set gains them back,
$`\operatorname{WF}_{s + m}(v) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`
({forward (full := TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet)}`Symbol.vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`).
The wave front set is the closure of the union of the $`H^s` wave front sets away from the zero
section, so the conic $`C^{\infty}` statement follows from the conic $`H^s` one
({name}`Distribution.vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet`).

Conversely, elliptic operators of order $`0` detect the covectors at which $`v` is smooth. If
$`(x_0, \xi_0) \notin \operatorname{WF}(v)`, a microlocal cutoff $`c` living in a small conic
neighbourhood of $`(x_0, \xi_0)` on which $`v` is microlocally smooth is the identity near
$`(x_0, \xi_0)`, so not characteristic there, and $`\operatorname{Op}(c) v` has empty wave front set
({forward (full := TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_toDistribution_quantizeSobolev_eq_empty)}`Symbol.exists_notMem_characteristicSet_and_waveFrontSet_toDistribution_quantizeSobolev_eq_empty`).
An empty wave front set means that $`\operatorname{Op}(c) v` is a smooth function
({name}`Distribution.singularSupport_eq_empty_iff_waveFrontSet_eq_empty`,
{name}`Distribution.singularSupport_eq_empty_iff`). With microlocal elliptic regularity this
identifies the Fourier-decay definition of the wave front set with the definition by elliptic test
operators:

$`\operatorname{WF}(v) = \bigcap \{\operatorname{Char}(c) \mid c \text{ of order } 0,\ \operatorname{Op}(c) v \text{ smooth}\}`

({forward}`TauCeti.Symbol.waveFrontSet_toDistribution_eq_iInter_characteristicSet`), the
intersection being over symbols $`c` with compact spatial support.

## Proof

Let $`a` be elliptic on the points $`(x, \xi)` with $`x \in U`, $`\xi \in \Gamma` and
$`\|\xi\| \ge R`, and let $`(x_0, \xi_0) \in U \times \Gamma`. A microlocal cutoff, multiplied by
the dilated frequency cutoff $`\chi(\xi / t)`, gives a symbol $`c` of order $`0` with compact
spatial support which vanishes outside that set and is the identity at large frequencies over a
neighbourhood $`U'` of $`x_0` and an open cone $`\Gamma'` containing $`\xi_0`
({name}`TauCeti.Symbol.exists_microlocalCutoff_of_mem`). A microlocal left parametrix symbol $`b` of
order $`-m` has $`c \sim \sum_k \operatorname{sharpTerm}(b, a, k)`
({name}`TauCeti.Symbol.IsEllipticOn.exists_isAsymptoticSum_sharpTerm_left`). Since $`b \# a` is an
asymptotic sum of the same terms, $`b \# a - c` is smoothing; multiplying $`b` by a cutoff
$`\psi(x)` equal to $`1` where $`c` lives gives a symbol $`q` with compact spatial support and

$`\operatorname{Op}(c) v = \operatorname{Op}(q) (\operatorname{Op}(a) v) - \operatorname{Op}(e) v`,
$`e` smoothing ({forward}`TauCeti.Symbol.exists_toDistr_quantizeSobolev_eq_sub`).

If $`\operatorname{Op}(a) v` is microlocally $`H^s` at $`(x_0, \xi_0)`, then
$`\operatorname{Op}(q) (\operatorname{Op}(a) v)` is microlocally $`H^{s + m}` there by the order
shift, and $`\operatorname{Op}(e) v` lies in every $`H^r`. So $`\operatorname{Op}(c) v` is
microlocally $`H^{s + m}` at $`(x_0, \xi_0)`, and since $`c` is elliptic of order $`0` near
$`(x_0, \xi_0)`, so is $`v`
({name (full := TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev)}`HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`).

For a system the parametrix $`b` has values in the continuous $`\mathbb{C}`-linear maps from $`W` to
$`V`, but the cutoff $`c` can be taken scalar, $`c = c_1 \operatorname{Id}_V` for a scalar
microlocal cutoff $`c_1`. Then $`\operatorname{Op}(c)` acts on each component separately,
$`\mathcal{l} (\operatorname{Op}(c) v) = \operatorname{Op}(c_1) (\mathcal{l} v)` for every
functional $`\mathcal{l}` on $`V`
({name}`TauCeti.Symbol.postcomp_comp_quantizeSobolev_map_smulRight_id`), so it is microlocally the
identity on every component, and the argument above runs on the component $`\mathcal{l} v` that is
not microlocally $`H^{s + m}` at $`(x_0, \xi_0)`. The order shift for systems is entrywise: the
component of $`\operatorname{Op}(a) v` along $`\mathcal{l}` is a sum of scalar quantizations of the
coordinates of $`v` ({name}`TauCeti.Symbol.mapCLM_toDistribution_quantizeSobolev_eq_sum`).

## Main results

* {forward}`TauCeti.Symbol.characteristicSet`: the characteristic set of a symbol.
* {forward}`TauCeti.Symbol.mem_characteristicSet_congr`: it only depends on the symbol near each
  position.
* {forward}`TauCeti.Symbol.characteristicSet_add_inclusion`,
  {forward}`TauCeti.Symbol.characteristicSet_eq_of_isSmoothing_sub`: adding a symbol of lower order,
  or a smoothing symbol, does not change the characteristic set.
* {forward}`TauCeti.Symbol.subset_union_characteristicSet`,
  {forward}`TauCeti.Symbol.sdiff_characteristicSet_eq_of_subset`: from inclusions
  $`S \cap (U \times \Gamma) \subseteq S'` on the conic regions where $`a` is elliptic to
  $`S \subseteq S' \cup \operatorname{Char}(a)`, and to
  $`S' \setminus \operatorname{Char}(a) = S \setminus \operatorname{Char}(a)` when also
  $`S' \subseteq S`.
* {forward}`TauCeti.Symbol.exists_toDistr_quantizeSobolev_eq_sub`: the microlocal parametrix
  identity
  $`\operatorname{Op}(c) v = \operatorname{Op}(q) (\operatorname{Op}(a) v) - \operatorname{Op}(e) v`
  on $`H^t`, with $`e` smoothing.
* {forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`: the
  order shift $`\operatorname{WF}_{s - m}(\operatorname{Op}(a) v) \subseteq \operatorname{WF}_s(v)`
  for systems.
* {forward (full := TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn)}`Symbol.vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn`,
  {forward (full := TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet)}`Symbol.vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`:
  *microlocal Sobolev elliptic regularity for systems*:
  $`\operatorname{WF}_{s + m}(v) \cap (U \times \Gamma) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) v)`
  if $`a` is elliptic on $`U \times \Gamma` at large frequencies, and so
  $`\operatorname{WF}_{s + m}(v) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`.
* {forward}`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn`:
  if the system $`a` is elliptic on $`U \times \Gamma` at large frequencies, then
  $`\operatorname{WF}(v) \cap (U \times \Gamma) \subseteq \operatorname{WF}(\operatorname{Op}(a) v)`.
* {forward}`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`:
  *microlocal elliptic regularity for systems*,
  $`\operatorname{WF}(v) \subseteq \operatorname{WF}(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`.
* {forward}`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_quantizeSobolev_sdiff_characteristicSet_eq`:
  $`\operatorname{WF}(\operatorname{Op}(a) v) \setminus \operatorname{Char}(a) = \operatorname{WF}(v) \setminus \operatorname{Char}(a)`.
* {forward}`TauCeti.Symbol.singularSupport_toDistribution_subset_singularSupport_quantizeSobolev_union`:
  the singular support of $`v` lies in that of $`\operatorname{Op}(a) v` together with the positions
  of $`\operatorname{Char}(a)`.
* {forward}`TauCeti.Symbol.waveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn`,
  {forward}`TauCeti.Symbol.waveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`,
  {forward}`TauCeti.Symbol.waveFrontSet_toDistribution_quantizeSobolev_sdiff_characteristicSet_eq`:
  the same for scalar symbols, with the wave front set of scalar distributions.
* {forward}`TauCeti.Symbol.notMem_waveFrontSet_toDistribution_iff_exists`:
  $`(x_0, \xi_0) \notin \operatorname{WF}(v)` if and only if some $`c` of order $`0`, not
  characteristic at $`(x_0, \xi_0)`, gives $`\operatorname{WF}(\operatorname{Op}(c) v) = \emptyset`.
* {forward}`TauCeti.Symbol.waveFrontSet_toDistribution_eq_iInter_characteristicSet`: the wave front
  set is the intersection of the characteristic sets of the test operators $`c` with
  $`\operatorname{WF}(\operatorname{Op}(c) v) = \emptyset`.
* {forward}`TauCeti.ClassicalSymbol.mem_characteristicSet_toSymbol_iff`,
  {forward}`TauCeti.ClassicalSymbol.characteristicSet_toSymbol`: the characteristic set of a
  classical symbol is the set of points at which its principal symbol is not invertible, and
  {forward}`TauCeti.ClassicalSymbol.characteristicSet_toSymbol_eq_empty_iff`: it is empty exactly
  when the symbol is elliptic.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §7
  (microlocal parametrices,
  $`\operatorname{WF}(u) \subseteq \operatorname{WF}(Pu) \cup \operatorname{Char}(P)`, and the wave
  front set as the intersection of the characteristic sets of the operators of order $`0` smoothing
  $`u`).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985, §18.1,
  Theorem 18.1.28 (elliptic regularity) and the description of $`\operatorname{WF}(u)` by the
  operators of order $`0` mapping $`u` to a smooth function, in the same section.
* L. Hörmander, _Lectures on Nonlinear Hyperbolic Differential Equations_, Springer, 1997,
  §11.1 (the $`H^s` wave front set and its behaviour under pseudodifferential operators).
-/

public section

noncomputable section

open Filter Metric Set TemperedDistribution Distribution
open scoped BesselPotentialSpace Topology ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### The characteristic set -/

section CharacteristicSet

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The *characteristic set* $`\operatorname{Char}(a)` of a symbol {lean}`a` of order {lean}`m`: the
points $`(x, \xi)` with $`\xi \ne 0` such that {lean}`a` is not elliptic
({name}`TauCeti.Symbol.IsEllipticOn`) on the points $`(y, \eta)` with $`y \in U`, $`\eta \in \Gamma`
and $`\|\eta\| \ge R` for any neighbourhood $`U` of $`x`, open cone $`\Gamma` containing $`\xi` and
radius $`R`. -/
def characteristicSet (a : Symbol n V W m) : Set (CoordinateSpace n × CoordinateSpace n) :=
  {p | p.2 ≠ 0 ∧ ¬ ∃ U ∈ 𝓝 p.1, ∃ Γ : Set (CoordinateSpace n), IsOpen Γ ∧ p.2 ∈ Γ ∧
    (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∃ R : ℝ, a.IsEllipticOn {q | q.1 ∈ U ∧ q.2 ∈ Γ ∧ R ≤ ‖q.2‖}}

theorem mem_characteristicSet_iff {a : Symbol n V W m} {x ξ : CoordinateSpace n} :
    (x, ξ) ∈ a.characteristicSet ↔ ξ ≠ 0 ∧ ¬ ∃ U ∈ 𝓝 x, ∃ Γ : Set (CoordinateSpace n),
      IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        ∃ R : ℝ, a.IsEllipticOn {q | q.1 ∈ U ∧ q.2 ∈ Γ ∧ R ≤ ‖q.2‖} :=
  Iff.rfl

/-- The characteristic set is conic: it depends on the frequency only through its ray. -/
theorem smul_mem_characteristicSet_iff {a : Symbol n V W m} {x ξ : CoordinateSpace n} {t : ℝ}
    (ht : 0 < t) : (x, t • ξ) ∈ a.characteristicSet ↔ (x, ξ) ∈ a.characteristicSet := by
  have key {Γ : Set (CoordinateSpace n)} (hΓ : ∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ) :
      t • ξ ∈ Γ ↔ ξ ∈ Γ :=
    ⟨fun h ↦ by simpa [smul_smul, ht.ne'] using hΓ t⁻¹ (inv_pos.2 ht) _ h, hΓ t ht ξ⟩
  refine and_congr (by simp [ht.ne']) (not_congr (exists_congr fun U ↦
    and_congr_right fun _ ↦ exists_congr fun Γ ↦ ?_))
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, (key h₃).1 h₂, h₃, h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, (key h₃).2 h₂, h₃, h₄⟩⟩

/-- *The characteristic set is local.* If the coefficients of two symbols of order {lean}`m` agree
at all positions near {lean}`x`, then $`(x, \xi)` is a characteristic point of one exactly when it
is one of the other. -/
theorem mem_characteristicSet_congr {a b : Symbol n V W m} {x ξ : CoordinateSpace n}
    (h : ∀ᶠ y in 𝓝 x, ∀ η, a.coefficient (y, η) = b.coefficient (y, η)) :
    (x, ξ) ∈ a.characteristicSet ↔ (x, ξ) ∈ b.characteristicSet := by
  -- Ellipticity on a conic neighbourhood passes between `a` and `b` over the positions where
  -- they agree.
  have key {a b : Symbol n V W m} (h : ∀ᶠ y in 𝓝 x, ∀ η, a.coefficient (y, η) =
      b.coefficient (y, η)) (hb : (x, ξ) ∉ b.characteristicSet) :
      (x, ξ) ∉ a.characteristicSet := fun ha ↦ by
    obtain ⟨U, hU, Γ, hΓ, hξΓ, hcone, R, hell⟩ :=
      not_not.1 (not_and.1 (mem_characteristicSet_iff.not.1 hb) ha.1)
    set U' := U ∩ {y | ∀ η, a.coefficient (y, η) = b.coefficient (y, η)}
    exact ha.2 ⟨U', inter_mem hU h, Γ, hΓ, hξΓ, hcone, R,
      (hell.mono (S' := {q | q.1 ∈ U' ∧ q.2 ∈ Γ ∧ R ≤ ‖q.2‖}) fun p hp ↦ ⟨hp.1.1, hp.2⟩).congr rfl
        fun p hp ↦ hp.1.2 p.2⟩
  exact ⟨not_imp_not.1 (key h), not_imp_not.1 (key (h.mono fun _ hy η ↦ (hy η).symm))⟩

/-- A symbol elliptic above some radius has no characteristic points. -/
theorem IsEllipticAbove.characteristicSet_eq_empty {a : Symbol n V W m} {R : ℝ}
    (ha : a.IsEllipticAbove R) : a.characteristicSet = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hp ↦ hp.2 ⟨univ, univ_mem, univ, isOpen_univ, mem_univ _,
    fun _ _ _ _ ↦ mem_univ _, R, (isEllipticAbove_iff_isEllipticOn.1 ha).mono fun _ hq ↦ hq.2.2⟩

/-- A symbol of order {lean}`m` that agrees with a symbol {lean}`a` elliptic above some radius at
large frequencies over a neighbourhood of {lean}`x₀` and an open cone containing {lean}`ξ₀` is not
characteristic at $`(x_0, \xi_0)`. -/
theorem notMem_characteristicSet_of_coefficient_eq {a c : Symbol n V W m} {R₀ : ℝ}
    (ha : a.IsEllipticAbove R₀) {x₀ ξ₀ : CoordinateSpace n} {U Γ : Set (CoordinateSpace n)}
    (hU : U ∈ 𝓝 x₀) (hΓ : IsOpen Γ) (hξ₀ : ξ₀ ∈ Γ) (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ)
    {R : ℝ} (hcΓ : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c.coefficient (x, ξ) = a.coefficient (x, ξ)) :
    (x₀, ξ₀) ∉ c.characteristicSet := fun h ↦
  h.2 ⟨U, hU, Γ, hΓ, hξ₀, hcone, max R R₀,
    ((isEllipticAbove_iff_isEllipticOn.1 ha).mono
      (S' := {q | q.1 ∈ U ∧ q.2 ∈ Γ ∧ max R R₀ ≤ ‖q.2‖}) fun _ hp ↦ le_of_max_le_right hp.2.2).congr
      rfl fun p hp ↦ hcΓ p.1 hp.1 p.2 hp.2.1 (le_of_max_le_left hp.2.2)⟩

/-- A symbol of order $`0` that is the identity at large frequencies over a neighbourhood of
{lean}`x₀` and an open cone containing {lean}`ξ₀` is not characteristic at $`(x_0, \xi_0)`. -/
theorem notMem_characteristicSet_of_eq_id {c : Symbol n V V 0} {x₀ ξ₀ : CoordinateSpace n}
    {U Γ : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x₀) (hΓ : IsOpen Γ) (hξ₀ : ξ₀ ∈ Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) {R : ℝ}
    (hcΓ : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c.coefficient (x, ξ) = ContinuousLinearMap.id ℂ V) :
    (x₀, ξ₀) ∉ c.characteristicSet :=
  notMem_characteristicSet_of_coefficient_eq
    (isUniformlyEllipticAbove_const (T := ContinuousLinearMap.id ℂ V)
      ⟨ContinuousLinearEquiv.refl ℂ V, rfl⟩ 0).isEllipticAbove hU hΓ hξ₀ hcone
    fun x hx ξ hξ hR ↦ by rw [hcΓ x hx ξ hξ hR, coefficient_const]

/-- A symbol elliptic in a conic neighbourhood of $`(x_0, \xi_0)` stays elliptic there, at larger
frequencies, after adding a symbol of lower order: over a compact ball of positions the perturbation
is $`O(\langle\xi\rangle^{m' - m})` relative to the inverse bound, so it is small at large
frequencies and the Neumann series applies. -/
private theorem notMem_characteristicSet_add_inclusion [CompleteSpace V] {m' : ℝ} (h : m' < m)
    {a : Symbol n V W m} (d : Symbol n V W m') {x₀ ξ₀ : CoordinateSpace n}
    (ha : (x₀, ξ₀) ∉ a.characteristicSet) :
    (x₀, ξ₀) ∉ (a + inclusion h.le d).characteristicSet := by
  rintro ⟨hξ₀, hn⟩
  obtain ⟨U, hU, Γ, hΓ, hξ₀Γ, hcone, R, hell⟩ := not_not.1 (not_and.1 ha hξ₀)
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have hK := isCompact_closedBall x₀ δ
  obtain ⟨C₀, hC₀⟩ := isEllipticOn_iff.1 hell _ hK
  obtain ⟨C₁, hC₁, hd⟩ := d.exists_bound _ hK [] []
  set C := max C₀ 0 * C₁
  -- A radius `t ≥ 1` with `C t^(m' - m) ≤ 1 / 2`.
  obtain ⟨t, ht, ht1⟩ := (((tendsto_rpow_neg_atTop (y := m - m') (by linarith)).eventually
    (gt_mem_nhds (inv_pos.2 (by positivity : (0 : ℝ) < 2 * C + 1)))).and
      (eventually_ge_atTop 1)).exists
  rw [neg_sub] at ht
  have ht0 : 0 < t := one_pos.trans_le ht1
  refine hn ⟨closedBall x₀ δ, closedBall_mem_nhds x₀ hδ, Γ, hΓ, hξ₀Γ, hcone, max R t,
    isEllipticOn_iff.2 fun _ _ ↦ ⟨2 * max C₀ 0, fun p hp _ ↦ ?_⟩⟩
  obtain ⟨hA, hAinv⟩ := hC₀ p ⟨hδU hp.1, hp.2.1, (le_max_left _ _).trans hp.2.2⟩ hp.1
  set w := (1 + ‖p.2‖ ^ 2) ^ (-m / 2)
  have hw : 0 < w := rpow_weight_pos p.2 (-m)
  set A := a.coefficient p
  set M := max C₀ 0 * w
  have hAM : ‖A.inverse‖ ≤ M := hAinv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
  -- `M ‖d(p)‖ ≤ C ⟨ξ⟩^(m' - m) ≤ C t^(m' - m) ≤ 1 / 2`.
  have hdp : ‖d.coefficient p‖ ≤ C₁ * (1 + ‖p.2‖ ^ 2) ^ (m' / 2) := by
    simpa using hd p.1 hp.1 p.2
  have hwt : (1 + ‖p.2‖ ^ 2) ^ ((m' - m) / 2) ≤ t ^ (m' - m) := by
    simpa using rpow_weight_le_rpow_mul_rpow_weight (s := m' - m) (s' := 0) ht0
      ((le_max_right _ _).trans hp.2.2) (by linarith)
  have hsmall : M * ‖(a + inclusion h.le d).coefficient p - A‖ ≤ 1 / 2 := by
    rw [coefficient_add, coefficient_inclusion, Pi.add_apply, add_sub_cancel_left]
    calc M * ‖d.coefficient p‖ ≤ M * (C₁ * (1 + ‖p.2‖ ^ 2) ^ (m' / 2)) := by
          gcongr
      _ = C * (1 + ‖p.2‖ ^ 2) ^ ((m' - m) / 2) := by
          rw [show (m' - m) / 2 = -m / 2 + m' / 2 by ring, Real.rpow_add (by positivity)]
          ring
      _ ≤ C * (2 * C + 1)⁻¹ := by gcongr; exact hwt.trans ht.le
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
  have hlt := hsmall.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt hA hAM hlt,
    (ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt hA hAM hlt).trans ?_⟩
  rw [div_le_iff₀ (sub_pos.2 hlt)]
  nlinarith [mul_nonneg (le_max_right C₀ 0) hw.le]

/-- *Lower-order terms do not change the characteristic set.* Adding a symbol of order
$`m' < m` to a symbol of order {lean}`m` leaves its characteristic set unchanged. -/
theorem characteristicSet_add_inclusion [CompleteSpace V] {m' : ℝ} (h : m' < m)
    (a : Symbol n V W m) (d : Symbol n V W m') :
    (a + inclusion h.le d).characteristicSet = a.characteristicSet := by
  refine Subset.antisymm (by
    rintro ⟨x, ξ⟩ hp
    by_contra ha
    exact notMem_characteristicSet_add_inclusion h d ha hp) ?_
  rintro ⟨x, ξ⟩ hp
  by_contra ha
  refine notMem_characteristicSet_add_inclusion h (-d) ha ?_
  convert hp using 2
  ext
  simp

/-- *Smoothing perturbations do not change the characteristic set.* Two symbols differing by a
smoothing symbol have the same characteristic set. -/
theorem characteristicSet_eq_of_isSmoothing_sub [CompleteSpace V] {a b : Symbol n V W m}
    (h : (a - b).IsSmoothing) : a.characteristicSet = b.characteristicSet := by
  obtain ⟨d, hd⟩ := isSmoothing_iff.1 h (m - 1)
  have hab : a = b + inclusion (sub_one_lt m).le d := by
    ext
    simp [hd]
  rw [hab, characteristicSet_add_inclusion (sub_one_lt m)]

/-- *Elliptic regularity from its conic form.* Let {lean}`S` be a set of points $`(x, \xi)` with
$`\xi \ne 0`, such as a wave front set, with $`S \cap (U \times \Gamma) \subseteq S'` whenever
{lean}`a` is elliptic on the points $`(x, \xi)` with $`x \in U`, $`\xi \in \Gamma` and
$`\|\xi\| \ge R`, for an open set $`U` and an open cone $`\Gamma`. Then
$`S \subseteq S' \cup \operatorname{Char}(a)`. -/
theorem subset_union_characteristicSet {a : Symbol n V W m}
    {S S' : Set (CoordinateSpace n × CoordinateSpace n)} (hS : ∀ p ∈ S, p.2 ≠ 0)
    (h : ∀ {U Γ : Set (CoordinateSpace n)}, IsOpen U → IsOpen Γ →
      (∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ) → ∀ {R : ℝ},
        a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖} → S ∩ U ×ˢ Γ ⊆ S') :
    S ⊆ S' ∪ a.characteristicSet := by
  rintro ⟨x, ξ⟩ hp
  by_contra h'
  rw [mem_union, not_or, mem_characteristicSet_iff, not_and, not_not] at h'
  obtain ⟨U, hU, Γ, hΓ, hξ, hcone, R, hell⟩ := h'.2 (hS _ hp)
  exact h'.1 (h isOpen_interior hΓ hcone (hell.mono fun _ hq ↦ ⟨interior_subset hq.1, hq.2⟩)
    ⟨hp, mem_interior_iff_mem_nhds.2 hU, hξ⟩)

/-- If $`S' \subseteq S \subseteq S' \cup \operatorname{Char}(a)`, as for the wave front sets of
$`\operatorname{Op}(a) v` and $`v`, then {lean}`S` and {lean}`S'` agree off the characteristic set:
$`S' \setminus \operatorname{Char}(a) = S \setminus \operatorname{Char}(a)`. -/
theorem sdiff_characteristicSet_eq_of_subset {a : Symbol n V W m}
    {S S' : Set (CoordinateSpace n × CoordinateSpace n)} (h₁ : S' ⊆ S)
    (h₂ : S ⊆ S' ∪ a.characteristicSet) :
    S' \ a.characteristicSet = S \ a.characteristicSet :=
  (sdiff_subset_sdiff_left h₁).antisymm ((sdiff_subset_sdiff_left h₂).trans_eq union_sdiff_right)

end CharacteristicSet

/-! ### Microlocal elliptic regularity -/

section ParametrixIdentity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- *The microlocal parametrix identity on Sobolev spaces.* Let {lean}`a` have compact spatial
support and be elliptic on a set {lean}`S`, and let {lean}`c` of order $`0` have compact spatial
support and vanish outside {lean}`S`. Then there are a symbol $`q` of order $`-m` and a smoothing
symbol $`e`, both with compact spatial support, such that
$`\operatorname{Op}(c) v = \operatorname{Op}(q) (\operatorname{Op}(a) v) - \operatorname{Op}(e) v`
for every $`v \in H^t`. -/
theorem exists_toDistr_quantizeSobolev_eq_sub {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {S : Set (CoordinateSpace n × CoordinateSpace n)}
    (hell : a.IsEllipticOn S) {c : Symbol n V V 0} (hc : c.HasCompactSpatialSupport)
    (hcS : ∀ p ∉ S, c.coefficient p = 0) :
    ∃ (q : Symbol n W V (-m)) (hq : q.HasCompactSpatialSupport) (e : Symbol n V V (-m + m))
      (he : e.HasCompactSpatialSupport), e.IsSmoothing ∧
      ∀ (t : ℝ) (v : H^{t}(CoordinateSpace n, V)), (c.quantizeSobolev hc t v).toDistr =
        (q.quantizeSobolev hq (t - m) (a.quantizeSobolev ha t v)).toDistr -
          (e.quantizeSobolev he t v).toDistr := by
  obtain ⟨b, hb⟩ := hell.exists_isAsymptoticSum_sharpTerm_left hcS
  -- `b # a` and `c` are asymptotic sums of the same terms, so `b # a - c` is smoothing.
  have hm' : Tendsto (fun k : ℕ ↦ -m + m - k) atTop atBot :=
    tendsto_atBot_add_const_left atTop _ <|
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hsm : (b.sharp a ha - inclusion (neg_add_cancel m).ge c).IsSmoothing :=
    ((isAsymptoticSum_sharp ha).isAsymptoticSum_inclusion_iff_isSmoothing_sub hm' (by simp)
      (by simp) (neg_add_cancel m).ge).1 hb
  -- A cutoff `ψ` equal to `1` on the spatial support `K` of `c`, and `q = ψ b`.
  obtain ⟨K, hK, hKc⟩ := hasCompactSpatialSupport_iff.1 hc
  obtain ⟨φ, hφ, -, hφ1, hφc, -⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ K)
  have hψ : ContDiff ℝ ∞ fun x ↦ (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
  have hq := hasCompactSpatialSupport_smulLeft hψ (hφc.comp_left Complex.ofReal_zero) b
  have hcψ (x ξ : CoordinateSpace n) : (φ x : ℂ) • c.coefficient (x, ξ) = c.coefficient (x, ξ) := by
    by_cases hx : x ∈ K
    · simp [(hφ1 x hx).self_of_nhds]
    · simp [hKc x hx ξ]
  -- `q # a - c = ψ (b # a - c)` is smoothing.
  have he : (((smulLeft hψ b).sharp a ha) - inclusion (neg_add_cancel m).ge c).IsSmoothing := by
    convert hsm.smulLeft hψ using 1
    refine Symbol.ext (funext fun ⟨x, ξ⟩ ↦ ?_)
    simp only [coefficient_sub, coefficient_inclusion, coefficient_smulLeft, Pi.sub_apply,
      coefficient_sharp_of_coefficient_eq_smul (a := b) (a' := smulLeft hψ b) ha (x := x)
        (t := (φ x : ℂ)) (fun η ↦ coefficient_smulLeft hψ b (x, η)), smul_sub, hcψ]
  have hsub := (hq.sharp ha).sub (hc.inclusion (neg_add_cancel m).ge)
  refine ⟨_, hq, _, hsub, he, fun t v ↦ ?_⟩
  rw [← toDistr_quantizeSobolev_sharp hq ha, toDistr_quantizeSobolev_sub_apply (hq.sharp ha)
    (hc.inclusion _) hsub, sub_sub_cancel]
  exact toDistr_quantizeSobolev_congr (coefficient_inclusion _ _).symm hc _ rfl

end ParametrixIdentity

/-! ### Microlocal Sobolev regularity of systems

A symbol with values in the continuous $`\mathbb{C}`-linear maps from $`V` to $`W` is a system of
pseudodifferential operators, the form in which an operator between vector bundles appears in local
frames. The $`H^s` regularity of a $`V`-valued distribution in a direction is measured by its $`H^s`
wave front set, the union of the $`H^s` wave front sets of its components
({name}`Distribution.vectorSobolevWaveFrontSet`). Ellipticity of the system is invertibility of the
matrix $`a(x, \xi)`, not of its entries, so microlocal elliptic regularity does not follow entry by
entry from the scalar statement
{name}`HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`; the
parametrix is built for the system, with a scalar microlocal cutoff $`c = c_1 \operatorname{Id}_V`.
-/

section SobolevOrderShift

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- *Systems lose their order microlocally.* For a symbol {lean}`a` of order {lean}`m` with values
in {lean}`V →L[ℂ] W` and compact spatial support, where {lean}`V` is finite-dimensional, and every
$`v \in H^t(\mathbb{R}^n; V)`,
$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) v) \subseteq \operatorname{WF}_s(v)`, for the
$`H^s` wave front sets of vector-valued distributions. -/
theorem vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s t : ℝ) :
    haveI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorSobolevWaveFrontSet (s - m) ⊆
        (toDistribution ⊤ v.toDistr).vectorSobolevWaveFrontSet s := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  intro v p hp
  let b := Module.finBasis ℂ V
  obtain ⟨ℓ, hp⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  -- The component of `Op(a) v` along `ℓ` is a sum of scalar quantizations of components of `v`.
  rw [mapCLM_toDistribution_quantizeSobolev_eq_sum ha b ℓ t v] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (sobolevWaveFrontSet_sum_subset _ _ _ hp)
  refine sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s
    (b.coord j).toContinuousLinearMap _ ?_
  rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp]
  exact (ha.map _).sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset s _ hj

end SobolevOrderShift

section SobolevEllipticRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- *Microlocal Sobolev elliptic regularity for systems on a conic region.* Let the symbol {lean}`a`
of order {lean}`m` with values in {lean}`V →L[ℂ] W` and compact spatial support be elliptic on the
points $`(x, \xi)` with $`x \in U`, $`\xi \in \Gamma` and $`\|\xi\| \ge R`, for an open set
{lean}`U` and an open cone {lean}`Γ`. Then for every $`v \in H^t(\mathbb{R}^n; V)`,
$`\operatorname{WF}_{s + m}(v) \cap (U \times \Gamma) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) v)`,
for the $`H^s` wave front sets of vector-valued distributions. -/
theorem vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (s t : ℝ) :
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ (v : H^{t}(CoordinateSpace n, V)) {U Γ : Set (CoordinateSpace n)}, IsOpen U → IsOpen Γ →
      (∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) → ∀ {R : ℝ},
        a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖} →
        (toDistribution ⊤ v.toDistr).vectorSobolevWaveFrontSet (s + m) ∩ U ×ˢ Γ ⊆
          (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorSobolevWaveFrontSet s := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  intro v U Γ hU hΓ hcone R hell
  rintro ⟨x₀, ξ₀⟩ ⟨hp, hx₀, hξ₀⟩
  -- A scalar microlocal cutoff `c₁`, the identity near `(x₀, ξ₀)` and supported where `a` is
  -- elliptic, and the microlocal parametrix identity `Op(c) v = Op(q) (Op(a) v) - Op(e) v` for
  -- `c = c₁ Id_V`.
  obtain ⟨c₁, hc₁, hc₁S, U', Γ', hU', hx₀', hΓ', hξ₀', hcone', R', hc₁1⟩ :=
    exists_microlocalCutoff_of_mem (V := ℂ) hU hx₀ hΓ hξ₀ hcone R
  set Ψ := ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
    (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ
  obtain ⟨q, hq, e, he, hes, hid⟩ := exists_toDistr_quantizeSobolev_eq_sub ha hell
    (hc₁.map Ψ) (c := c₁.map Ψ) fun p hp ↦ by simp [Ψ, hc₁S p hp]
  -- A component `ℓ v` of `v` is not microlocally `H^{s + m}` at `(x₀, ξ₀)`, so neither is
  -- `Op(c₁) (ℓ v) = ℓ (Op(c) v)`, since `c₁` is elliptic of order `0` near `(x₀, ξ₀)`.
  obtain ⟨ℓ, hℓ⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  obtain ⟨-, hξ0, hℓ⟩ := mem_sobolevWaveFrontSet_iff.1 hℓ
  have h : (x₀, ξ₀) ∈ (toDistribution ⊤ (c₁.quantizeSobolev hc₁ t
      (BesselPotentialSpace.postcomp _ t 2 ℓ v)).toDistr).sobolevWaveFrontSet (s + m) := by
    refine mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hξ0, fun h ↦ hℓ ?_⟩
    have h' := hc₁.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev
      (hU'.mem_nhds hx₀') hΓ' hcone' hξ₀'
      (isEllipticOn_of_coefficient_eq_id fun p hp ↦ hc₁1 p.1 hp.1 p.2 hp.2.1 hp.2.2) h
    rwa [add_zero, BesselPotentialSpace.toDistribution_toDistr_postcomp] at h'
  rw [← postcomp_quantizeSobolev_map_smulRight_id hc₁ ℓ t v,
    BesselPotentialSpace.toDistribution_toDistr_postcomp, hid t v, map_sub, map_sub] at h
  rcases sobolevWaveFrontSet_sub_subset _ _ _ h with h | h
  · -- The component of `Op(q) (Op(a) v)` is `H^{s + m}` wherever `Op(a) v` is `H^s`.
    rw [← sub_neg_eq_add] at h
    exact vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset hq s (t - m) _
      (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ ℓ _ h)
  · -- The component of `Op(e) v` lies in every `H^r`, since `e` is smoothing.
    rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp,
      MemSobolev.sobolevWaveFrontSet_toDistribution_eq_empty (by
        rw [BesselPotentialSpace.toDistr_postcomp]
        exact (hes.memSobolev_toDistr_quantizeSobolev he t (s + m) v).postcomp ℓ)] at h
    exact h.elim

/-- *Microlocal Sobolev elliptic regularity for systems.* For a symbol {lean}`a` of order {lean}`m`
with values in {lean}`V →L[ℂ] W` and compact spatial support, and every
$`v \in H^t(\mathbb{R}^n; V)`, every direction in which {lean}`v` is not $`H^{s + m}` is one in
which $`\operatorname{Op}(a) v` is not $`H^s`, or a characteristic point of {lean}`a`:
$`\operatorname{WF}_{s + m}(v) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`.
-/
theorem vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (s t : ℝ) :
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ v.toDistr).vectorSobolevWaveFrontSet (s + m) ⊆
        (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorSobolevWaveFrontSet s ∪
          a.characteristicSet := by
  intro v
  exact subset_union_characteristicSet (fun _ hp ↦ (vectorSobolevWaveFrontSet_subset _ _ hp).2)
    (vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn ha s t
      v)

end SobolevEllipticRegularity

/-! ### Microlocal elliptic regularity for systems

The singularities of a $`V`-valued distribution are measured by the wave front set of vector-valued
distributions, the union of the wave front sets of the components
({name}`Distribution.vectorWaveFrontSet`). Away from the zero section, the wave front set of each
component is the closure of the union of its $`H^s` wave front sets. Since the set of covectors in
$`U \times \Gamma` at which $`\operatorname{Op}(a) v` is microlocally smooth is open, microlocal
elliptic regularity for systems follows from its $`H^s` form above
({name}`Distribution.vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet`). -/

section EllipticRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- *Microlocal elliptic regularity for systems on a conic region.* Let the symbol {lean}`a` with
values in {lean}`V →L[ℂ] W` and compact spatial support be elliptic on the points $`(x, \xi)` with
$`x \in U`, $`\xi \in \Gamma` and $`\|\xi\| \ge R`, for an open set {lean}`U` and an open cone
{lean}`Γ`. Then $`\operatorname{Op}(a)` keeps every singularity of $`v \in H^t(\mathbb{R}^n; V)` in
$`U \times \Gamma`:
$`\operatorname{WF}(v) \cap (U \times \Gamma) \subseteq \operatorname{WF}(\operatorname{Op}(a) v)`,
for the wave front sets of vector-valued distributions. -/
theorem vectorWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ (v : H^{t}(CoordinateSpace n, V)) {U Γ : Set (CoordinateSpace n)}, IsOpen U → IsOpen Γ →
      (∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ) → ∀ {R : ℝ},
        a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖} →
        (toDistribution ⊤ v.toDistr).vectorWaveFrontSet ∩ U ×ˢ Γ ⊆
          (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorWaveFrontSet := by
  intro v U Γ hU hΓ hcone R hell
  exact vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet (hU.prod hΓ) m
    fun s ↦ vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn ha
      s t v hU hΓ hcone hell

/-- *Microlocal elliptic regularity for systems.* For a symbol {lean}`a` with values in
{lean}`V →L[ℂ] W` and compact spatial support, and every $`v \in H^t(\mathbb{R}^n; V)`, every
singularity of {lean}`v` is a singularity of $`\operatorname{Op}(a) v` or a characteristic point of
{lean}`a`:
$`\operatorname{WF}(v) \subseteq \operatorname{WF}(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`,
for the wave front sets of vector-valued distributions. -/
theorem vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ v.toDistr).vectorWaveFrontSet ⊆
        (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorWaveFrontSet ∪
          a.characteristicSet := by
  intro v
  exact subset_union_characteristicSet (fun _ hp ↦ (vectorWaveFrontSet_subset _ hp).2)
    (vectorWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn ha t v)

end EllipticRegularity

section FiniteDimensionalValues

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- Off the characteristic set of a symbol {lean}`a` with values in {lean}`V →L[ℂ] W` and compact
spatial support, $`\operatorname{Op}(a)` neither creates nor removes singularities:
$`\operatorname{WF}(\operatorname{Op}(a) v) \setminus \operatorname{Char}(a) = \operatorname{WF}(v) \setminus \operatorname{Char}(a)`
for every $`v \in H^t(\mathbb{R}^n; V)`, for the wave front sets of vector-valued distributions. -/
theorem vectorWaveFrontSet_toDistribution_quantizeSobolev_sdiff_characteristicSet_eq
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    haveI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorWaveFrontSet \
          a.characteristicSet =
        (toDistribution ⊤ v.toDistr).vectorWaveFrontSet \ a.characteristicSet := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  intro v
  exact sdiff_characteristicSet_eq_of_subset
    (vectorWaveFrontSet_toDistribution_quantizeSobolev_subset ha t v)
    (vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet ha t v)

/-- *Elliptic regularity for singular supports.* For a symbol {lean}`a` with values in
{lean}`V →L[ℂ] W` and compact spatial support, and every $`v \in H^t(\mathbb{R}^n; V)`, the singular
support of {lean}`v` lies in that of $`\operatorname{Op}(a) v` together with the positions of the
characteristic points of {lean}`a`. -/
theorem singularSupport_toDistribution_subset_singularSupport_quantizeSobolev_union
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    haveI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ v.toDistr).singularSupport ⊆
        (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).singularSupport ∪
          Prod.fst '' a.characteristicSet := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  intro v
  rw [← fst_image_vectorWaveFrontSet, ← fst_image_vectorWaveFrontSet, ← image_union]
  exact image_mono
    (vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet ha t v)

end FiniteDimensionalValues

/-! ### Scalar symbols

For a scalar symbol the wave front set of the vector-valued distribution $`\operatorname{Op}(a) v`
is its wave front set ({name}`Distribution.vectorWaveFrontSet_eq_waveFrontSet`), so the statements
above specialize to the following. -/

section Scalar

/-- *Microlocal elliptic regularity on a conic region.* Let the scalar symbol {lean}`a` with compact
spatial support be elliptic on the points $`(x, \xi)` with $`x \in U`, $`\xi \in \Gamma` and
$`\|\xi\| \ge R`, for an open set {lean}`U` and an open cone {lean}`Γ`. Then $`\operatorname{Op}(a)`
keeps every singularity of $`v \in H^t` in $`U \times \Gamma`:
$`\operatorname{WF}(v) \cap (U \times \Gamma) \subseteq \operatorname{WF}(\operatorname{Op}(a) v)`.
-/
theorem waveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn
    {a : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport) (t : ℝ)
    (v : H^{t}(CoordinateSpace n, ℂ)) {U Γ : Set (CoordinateSpace n)} (hU : IsOpen U)
    (hΓ : IsOpen Γ) (hcone : ∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ) {R : ℝ}
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖}) :
    (toDistribution ⊤ v.toDistr).waveFrontSet ∩ U ×ˢ Γ ⊆
      (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).waveFrontSet := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    vectorWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn ha t v hU hΓ
      hcone hell

/-- *Microlocal elliptic regularity.* For a scalar symbol {lean}`a` with compact spatial support and
every $`v \in H^t`, every singularity of {lean}`v` is a singularity of $`\operatorname{Op}(a) v` or
a characteristic point of {lean}`a`:
$`\operatorname{WF}(v) \subseteq \operatorname{WF}(\operatorname{Op}(a) v) \cup \operatorname{Char}(a)`.
-/
theorem waveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet
    {a : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport) (t : ℝ)
    (v : H^{t}(CoordinateSpace n, ℂ)) :
    (toDistribution ⊤ v.toDistr).waveFrontSet ⊆
      (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).waveFrontSet ∪
        a.characteristicSet := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet ha t v

/-- Off the characteristic set of a scalar symbol {lean}`a` with compact spatial support,
$`\operatorname{Op}(a)` neither creates nor removes singularities:
$`\operatorname{WF}(\operatorname{Op}(a) v) \setminus \operatorname{Char}(a) = \operatorname{WF}(v) \setminus \operatorname{Char}(a)`
for every $`v \in H^t`. -/
theorem waveFrontSet_toDistribution_quantizeSobolev_sdiff_characteristicSet_eq
    {a : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport) (t : ℝ)
    (v : H^{t}(CoordinateSpace n, ℂ)) :
    (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).waveFrontSet \ a.characteristicSet =
      (toDistribution ⊤ v.toDistr).waveFrontSet \ a.characteristicSet := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    vectorWaveFrontSet_toDistribution_quantizeSobolev_sdiff_characteristicSet_eq ha t v

end Scalar

/-! ### Elliptic test operators

A covector $`(x_0, \xi_0)` lies outside the wave front set of $`v` exactly when some operator of
order $`0`, elliptic at $`(x_0, \xi_0)`, maps $`v` to a smooth function. -/

section TestOperators

/-- *Elliptic test operators detect regular covectors.* If $`v \in H^t` is microlocally smooth at
$`(x_0, \xi_0)`, there is a symbol $`c` of order $`0` with compact spatial support, not
characteristic at $`(x_0, \xi_0)`, such that $`\operatorname{Op}(c) v` has empty wave front set. -/
theorem exists_notMem_characteristicSet_and_waveFrontSet_toDistribution_quantizeSobolev_eq_empty
    (t : ℝ) (v : H^{t}(CoordinateSpace n, ℂ)) {x₀ ξ₀ : CoordinateSpace n}
    (hv : (x₀, ξ₀) ∉ (toDistribution ⊤ v.toDistr).waveFrontSet) :
    ∃ (c : Symbol n ℂ ℂ 0) (hc : c.HasCompactSpatialSupport), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (toDistribution ⊤ (c.quantizeSobolev hc t v).toDistr).waveFrontSet = ∅ := by
  -- At the zero frequency every symbol is noncharacteristic, and the zero symbol will do.
  rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
  · exact ⟨0, hasCompactSpatialSupport_zero, fun h ↦ h.1 rfl, by simp⟩
  set T := toDistribution ⊤ v.toDistr
  have hs : T.IsMicrolocallySmoothAt x₀ ξ₀ := by simpa [hξ₀] using hv
  -- The witnesses of microlocal smoothness at `(x₀, ξ₀)`, a cutoff `φ` and an open cone `Γ`,
  -- witness it at every `(x, η)` with `φ x ≠ 0` and `η ∈ Γ`.
  obtain ⟨φ, hφ, Γ, hΓ, hξ₀Γ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 hs
  have hsm (x : CoordinateSpace n) (hx : φ x ≠ 0) (η : CoordinateSpace n) (hη : η ∈ Γ) :
      T.IsMicrolocallySmoothAt x η :=
    isMicrolocallySmoothAt_iff.2 ⟨φ, hx, Γ, hΓ, hη, hcone, hdecay⟩
  obtain ⟨δ, hδ, hδφ⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun φ.continuous continuous_const) x₀ hφ
  -- A closed cone `F` with `Γ' ⊆ F` and `F \ {0} ⊆ Γ`, and a cutoff `c` living in
  -- `ball x₀ (δ / 2) × Γ'` which is the identity near `(x₀, ξ₀)`.
  obtain ⟨F, Γ', hF, hFcone, hFΓ, hΓ', hξ₀Γ', hcone', hΓ'F⟩ :=
    hΓ.exists_isOpen_cone_subset_isClosed_cone hcone hξ₀Γ
  obtain ⟨c, hc, hc0, U', Γ'', hU', hx₀U', hΓ'', hξ₀Γ'', hcone'', R', hc1⟩ :=
    exists_microlocalCutoff_of_mem (V := ℂ) isOpen_ball (mem_ball_self (half_pos hδ)) hΓ'
      hξ₀Γ' hcone' 0
  refine ⟨c, hc, notMem_characteristicSet_of_eq_id (hU'.mem_nhds hx₀U') hΓ'' hξ₀Γ'' hcone'' hc1,
    eq_empty_iff_forall_notMem.2 fun ⟨x, ξ⟩ hp ↦ ?_⟩
  -- A covector of `WF(Op(c) v)` lies in `WF(v)`, so outside `closedBall x₀ (δ / 2) × F`, where
  -- `c` vanishes conically.
  obtain ⟨-, hξ0, hns⟩ := mem_waveFrontSet_iff.1
    (waveFrontSet_toDistribution_quantizeSobolev_subset hc t v hp)
  by_cases hx : x ∈ closedBall x₀ (δ / 2)
  · by_cases hξ : ξ ∈ F
    · exact hns (hsm x (hδφ (closedBall_subset_ball (half_lt_self hδ) hx)) ξ (hFΓ ξ hξ hξ0))
    · exact notMem_waveFrontSet_toDistribution_quantizeSobolev_of_eq_zero hc t v univ_mem
        hF.isOpen_compl hξ (forall_smul_mem_compl hFcone) (R := 0)
        (fun _ _ _ hξ' _ ↦ hc0 _ fun hq ↦ hξ' (hΓ'F hq.2.1)) hp
  · exact notMem_waveFrontSet_toDistribution_quantizeSobolev_of_eq_zero hc t v
      (isClosed_closedBall.isOpen_compl.mem_nhds hx) isOpen_univ (mem_univ ξ)
      (fun _ _ _ _ ↦ mem_univ _) (R := 0)
      (fun _ hx' _ _ _ ↦ hc0 _ fun hq ↦ hx' (ball_subset_closedBall hq.1)) hp

/-- *The wave front set by elliptic test operators.* For $`v \in H^t`, the covector $`(x_0, \xi_0)`
lies outside $`\operatorname{WF}(v)` if and only if some symbol $`c` of order $`0` with compact
spatial support, not characteristic at $`(x_0, \xi_0)`, gives $`\operatorname{Op}(c) v` empty wave
front set. -/
theorem notMem_waveFrontSet_toDistribution_iff_exists (t : ℝ) (v : H^{t}(CoordinateSpace n, ℂ))
    {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ (toDistribution ⊤ v.toDistr).waveFrontSet ↔
      ∃ (c : Symbol n ℂ ℂ 0) (hc : c.HasCompactSpatialSupport), (x₀, ξ₀) ∉ c.characteristicSet ∧
        (toDistribution ⊤ (c.quantizeSobolev hc t v).toDistr).waveFrontSet = ∅ := by
  refine
    ⟨exists_notMem_characteristicSet_and_waveFrontSet_toDistribution_quantizeSobolev_eq_empty t v,
      fun ⟨c, hc, hchar, hWF⟩ hp ↦ hchar ?_⟩
  simpa [hWF] using waveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet hc t
    v hp

/-- *The wave front set as an intersection of characteristic sets.* For $`v \in H^t`,
$`\operatorname{WF}(v)` is the intersection of the characteristic sets of the symbols $`c` of order
$`0` with compact spatial support for which $`\operatorname{Op}(c) v` has empty wave front set. -/
theorem waveFrontSet_toDistribution_eq_iInter_characteristicSet (t : ℝ)
    (v : H^{t}(CoordinateSpace n, ℂ)) :
    (toDistribution ⊤ v.toDistr).waveFrontSet =
      ⋂ (c : Symbol n ℂ ℂ 0) (hc : c.HasCompactSpatialSupport)
        (_ : (toDistribution ⊤ (c.quantizeSobolev hc t v).toDistr).waveFrontSet = ∅),
        c.characteristicSet := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp c hc hWF ↦ ?_, fun h ↦ ?_⟩
  · simpa [hWF] using
      waveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet hc t v hp
  · by_contra hp
    obtain ⟨c, hc, hchar, hWF⟩ :=
      exists_notMem_characteristicSet_and_waveFrontSet_toDistribution_quantizeSobolev_eq_empty t v
        hp
    exact hchar (h c hc hWF)

end TestOperators

end Symbol

/-! ### The characteristic set of a classical symbol -/

namespace ClassicalSymbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {a : ClassicalSymbol n V W m}

/-- *The characteristic set of a classical symbol* consists of the points $`(x, \xi)`, $`\xi \ne 0`,
at which its principal symbol $`a_m(x, \xi)` is not invertible. -/
@[simp]
theorem mem_characteristicSet_toSymbol_iff {p : CoordinateSpace n × CoordinateSpace n} :
    p ∈ a.toSymbol.characteristicSet ↔
      p.2 ≠ 0 ∧ ¬ (a.principal.coefficient p).IsInvertible := by
  obtain ⟨x, ξ⟩ := p
  exact and_congr_right fun hξ ↦ not_congr ⟨fun ⟨_, hU, _, _, hξΓ, hcone, _, hR⟩ ↦
    isInvertible_coefficient_principal_of_isEllipticOn hξ (mem_of_mem_nhds hU)
      (fun t ht ↦ hcone t ht ξ hξΓ) hR,
    exists_isEllipticOn_of_isInvertible_coefficient_principal hξ⟩

/-- The characteristic set of a classical symbol is the set of points $`(x, \xi)`, $`\xi \ne 0`, at
which its principal symbol is not invertible. -/
theorem characteristicSet_toSymbol :
    a.toSymbol.characteristicSet = {p | p.2 ≠ 0 ∧ ¬ (a.principal.coefficient p).IsInvertible} :=
  Set.ext fun _ ↦ mem_characteristicSet_toSymbol_iff

/-- A classical symbol has no characteristic points exactly when it is elliptic. -/
@[simp]
theorem characteristicSet_toSymbol_eq_empty_iff :
    a.toSymbol.characteristicSet = ∅ ↔ a.IsElliptic := by
  simp [eq_empty_iff_forall_notMem, isElliptic_iff]

end ClassicalSymbol

end TauCeti
