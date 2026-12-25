/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Probability.Gibbs.Quasilocal
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import scripts.DocRoles

set_option doc.verso true

/-!
# Potentials and their Hamiltonians

A _potential_ on the configurations $`I \to S` ({forward_lean}`TauCeti.Potential I S`) assigns to
every finite set $`B` of sites an interaction energy $`\Phi_B : (I \to S) \to \mathbb{R}` which
depends only on the spins in $`B` (Mathlib's {name}`DependsOn`); the empty set has energy $`0`. The
Hamiltonian in a finite volume $`\Lambda` ({forward}`TauCeti.Potential.hamiltonian`) is the energy
of all finite sets meeting $`\Lambda`,
$`H_{\Lambda}(\omega) = \sum_{B \cap \Lambda \ne \emptyset} \Phi_B(\omega)`, the interaction across
the boundary of $`\Lambda` included. It is the energy in the Boltzmann weight $`\exp (-H_{\Lambda})`
of the Gibbs distribution in $`\Lambda`, evaluated at the configurations
$`\operatorname{updateFinset}(\omega, \Lambda, \zeta)` equal to the boundary condition $`\omega` off
$`\Lambda`. No structure on the spin space $`S` is needed to state any of this.

A potential is absolutely summable ({forward}`TauCeti.Potential.IsAbsSummable`) when, at every site
$`i`, $`\sum_{B \ni i} \|\Phi_B\|\infty < \infty`, with the sup norm $`\|\Phi_B\|\infty` given by
{forward}`TauCeti.Potential.supNorm`. The oscillation {forward}`TauCeti.Potential.osc` is the
diameter of the energy range, and {forward}`TauCeti.Potential.smul` forms the potential $`\beta\Phi`
with energies $`\beta \cdot \Phi_B`. The extended oscillation
{forward}`TauCeti.Potential.oscENNReal` is the extended diameter {name}`Metric.ediam` of the energy
range, in $`\mathbb{R}\ge0\infty`, where an unbounded energy has oscillation $`\infty`; it is what
Dobrushin-type criteria for potentials with an unbounded self-energy are stated with.

## Main statements

* {forward}`TauCeti.Potential.IsAbsSummable.hasSum_hamiltonian`: for an absolutely summable
  potential with bounded energies the series defining $`H_{\Lambda}(\omega)` converges absolutely,
  and {forward}`TauCeti.Potential.IsAbsSummable.abs_hamiltonian_le` bounds it by
  $`\sum_{i \in \Lambda} \sum_{B \ni i} \|\Phi_B\|\infty`.
* {forward}`TauCeti.Potential.abs_hamiltonian_sub_le_tsum_osc`: changing only the spin at $`j`
  changes $`H_{\Lambda}` by at most the summed oscillations of the sets meeting $`\Lambda` and
  containing $`j`, assuming bounded energies and summable oscillations for those sets; it is derived
  from {forward}`TauCeti.Potential.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal`, the same bound in
  $`\mathbb{R}\ge0\infty` with extended oscillations and no hypothesis.
* {forward}`TauCeti.Potential.oscENNReal_eq_ofReal_osc`,
  {forward}`TauCeti.Potential.oscENNReal_eq_top_iff`: the extended oscillation is the real one for a
  bounded energy, and $`\infty` exactly for an unbounded one.
* {forward}`TauCeti.Potential.hamiltonian_eq_hamiltonian_add_tsum`: for $`\Lambda \subseteq \Delta`,
  $`H_{\Delta}` is $`H_{\Lambda}` plus the energy of the sets meeting $`\Delta` but not $`\Lambda`;
  so, when the series of $`H_{\Delta}` converges at every configuration, $`H_{\Delta} - H_{\Lambda}`
  does not depend on the spins in $`\Lambda`
  ({forward}`TauCeti.Potential.dependsOn_hamiltonian_sub_hamiltonian`). This is the identity behind
  the consistency of the Gibbs distributions of a potential.
* {forward}`TauCeti.Potential.IsAbsSummable.isQuasilocalFun_hamiltonian`: the Hamiltonian of an
  absolutely summable potential with bounded energies is quasilocal
  ({name}`TauCeti.IsQuasilocalFun`): for every $`\varepsilon > 0` there is a finite $`\Delta` such
  that $`H_{\Lambda}` moves by at most $`\varepsilon` between configurations that agree on
  $`\Delta`. Over a discrete spin space the Hamiltonian is therefore continuous
  ({forward}`TauCeti.Potential.IsAbsSummable.continuous_hamiltonian`).
* {forward}`TauCeti.Potential.measurable_hamiltonian`: on countably many sites, the Hamiltonian of a
  potential with measurable energies is measurable when its series converges at every
  configuration.
* {forward}`TauCeti.Potential.measurable_apply`: over a countable spin space with measurable points,
  every energy is measurable.

## Implementation notes

The Hamiltonian is an unconditional sum ({name}`tsum`) over the finite sets meeting $`\Lambda`; it
takes the junk value $`0` at a configuration where the series does not converge. The sup norm is a
real supremum, with the junk value $`0` for an unbounded energy, so the results that need bounded
energies assume it. The oscillation is defined using {name}`Metric.diam` and also takes the junk
value $`0` for an unbounded energy. For a finite spin space every energy is bounded
({forward}`TauCeti.Potential.bddAbove_range_abs_apply`).

## References

* H.-O. Georgii, _Gibbs Measures and Phase Transitions_, 2nd ed., de Gruyter (2011),
  Definition (2.2), (2.6) and (2.11)–(2.13), pp. 27–29.
* S. Friedli and Y. Velenik, _Statistical Mechanics of Lattice Systems_, Cambridge University
  Press (2017), Definition 6.14 and (6.24)–(6.25), p. 277.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A potential on the configurations $`I \to S`: for each finite set $`B` of sites an interaction
energy $`\Phi_B`, a real function of the configuration that depends only on the spins in $`B`. The
empty set, which meets no volume and so contributes to no Hamiltonian, has energy $`0`; as in
Georgii, a potential is thus determined by the energies of the nonempty sets
({forward}`Potential.ext`). -/
structure Potential (I S : Type*) where
  /-- The interaction energy $`\Phi_B` of the finite set $`B`. -/
  toFun : Finset I → (I → S) → ℝ
  /-- The energy of {lean}`B` depends only on the spins in {lean}`B`. -/
  dependsOn' : ∀ B, DependsOn (toFun B) (B : Set I)
  /-- The empty set has energy $`0`. -/
  toFun_empty' : toFun ∅ = 0

namespace Potential

variable {I S : Type*}

instance : FunLike (Potential I S) (Finset I) ((I → S) → ℝ) where
  coe := toFun
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr

variable (Φ : Potential I S)

@[simp]
theorem toFun_eq_coe : Φ.toFun = ⇑Φ :=
  (rfl)

@[simp]
theorem coe_mk (f : Finset I → (I → S) → ℝ) (hf : ∀ B, DependsOn (f B) (B : Set I))
    (hf₀ : f ∅ = 0) : ⇑(⟨f, hf, hf₀⟩ : Potential I S) = f :=
  (rfl)

/-- The energy of {lean}`B` depends only on the spins in {lean}`B`. -/
theorem dependsOn (B : Finset I) : DependsOn (Φ B) (B : Set I) :=
  Φ.dependsOn' B

/-- The empty set has energy $`0`. -/
@[simp]
theorem apply_empty : Φ ∅ = 0 :=
  Φ.toFun_empty'

/-- Two potentials are equal when the energies of all nonempty sets agree. -/
@[ext]
theorem ext {Φ Ψ : Potential I S} (h : ∀ B : Finset I, B.Nonempty → ∀ ω, Φ B ω = Ψ B ω) :
    Φ = Ψ := by
  refine DFunLike.ext _ _ fun B ↦ ?_
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  · exact funext (h B hB)

/-! ### The sup norm and absolute summability -/

/-- The sup norm $`\|\Phi_B\|\infty = \sup_{\omega} |\Phi_B(\omega)|` of the energy of {lean}`B`. It
is the junk value $`0` when the energy is unbounded. -/
noncomputable def supNorm (B : Finset I) : ℝ :=
  ⨆ ω, |Φ B ω|

theorem supNorm_def (B : Finset I) : Φ.supNorm B = ⨆ ω, |Φ B ω| :=
  (rfl)

theorem supNorm_nonneg (B : Finset I) : 0 ≤ Φ.supNorm B :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem abs_apply_le_supNorm {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|))
    (ω : I → S) : |Φ B ω| ≤ Φ.supNorm B :=
  le_ciSup hB ω

theorem supNorm_le {B : Finset I} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω, |Φ B ω| ≤ c) :
    Φ.supNorm B ≤ c :=
  Real.iSup_le h hc

/-- Over a finite spin space every energy is bounded, since it is a function of the finitely many
spins in its set. -/
theorem bddAbove_range_abs_apply [Finite S] (B : Finset I) :
    BddAbove (range fun ω ↦ |Φ B ω|) := by
  obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp (Φ.dependsOn B)
  refine ((finite_range fun ζ ↦ |g ζ|).subset ?_).bddAbove
  rintro _ ⟨ω, rfl⟩
  exact ⟨(B : Set I).domRestrict ω, by simp [hg]⟩

/-- A potential is absolutely summable when, at every site $`i`, the sup norms of the energies of
the finite sets containing $`i` are summable: $`\sum_{B \ni i} \|\Phi_B\|\infty < \infty`. -/
def IsAbsSummable : Prop :=
  ∀ i : I, Summable fun B : {B : Finset I | i ∈ B} ↦ Φ.supNorm B

theorem isAbsSummable_iff :
    Φ.IsAbsSummable ↔ ∀ i : I, Summable fun B : {B : Finset I | i ∈ B} ↦ Φ.supNorm B :=
  Iff.rfl

/-! ### The oscillation and multiples of a potential -/

/-- The oscillation $`\delta(\Phi_B) = \sup_{\omega, \eta} |\Phi_B(\omega) - \Phi_B(\eta)|` of the
energy of {lean}`B`. It is the junk value $`0` when the energy is unbounded. -/
noncomputable def osc (B : Finset I) : ℝ :=
  Metric.diam (range (Φ B))

theorem osc_def (B : Finset I) : Φ.osc B = Metric.diam (range (Φ B)) :=
  (rfl)

theorem osc_nonneg (B : Finset I) : 0 ≤ Φ.osc B :=
  Metric.diam_nonneg

@[simp]
theorem osc_empty : Φ.osc ∅ = 0 := by
  apply Metric.diam_subsingleton
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  simp

/-- An unbounded absolute energy has oscillation zero, the diameter's junk value. -/
theorem osc_of_not_bddAbove {B : Finset I} (hB : ¬BddAbove (range fun ω ↦ |Φ B ω|)) :
    Φ.osc B = 0 :=
  Metric.diam_eq_zero_of_unbounded (mt (isBounded_range_iff_bddAbove_norm (f := Φ B)).1 hB)

theorem abs_sub_le_osc {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|)) (ω η : I → S) :
    |Φ B ω - Φ B η| ≤ Φ.osc B :=
  Metric.dist_le_diam_of_mem ((isBounded_range_iff_bddAbove_norm (f := Φ B)).2 hB)
    (mem_range_self ω) (mem_range_self η)

theorem osc_le {B : Finset I} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω η, |Φ B ω - Φ B η| ≤ c) :
    Φ.osc B ≤ c := by
  apply Metric.diam_le_of_forall_dist_le hc
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  exact h ω η

/-- The oscillation of an energy is at most twice its sup norm. -/
theorem osc_le_two_mul_supNorm (B : Finset I) : Φ.osc B ≤ 2 * Φ.supNorm B := by
  by_cases hB : BddAbove (range fun ω ↦ |Φ B ω|)
  · apply Metric.diam_le_of_subset_closedBall (Φ.supNorm_nonneg B) (x := (0 : ℝ))
    rintro _ ⟨ω, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using Φ.abs_apply_le_supNorm hB ω
  · rw [Φ.osc_of_not_bddAbove hB]
    exact mul_nonneg (by norm_num) (Φ.supNorm_nonneg B)

/-- The potential $`\beta \Phi`, with energies $`\beta \Phi_B`: the potential {lean}`Φ` at inverse
temperature {lean}`β`. -/
def smul (β : ℝ) : Potential I S where
  toFun B ω := β * Φ B ω
  dependsOn' B _ _ h := congrArg (β * ·) (Φ.dependsOn B h)
  toFun_empty' := funext fun _ ↦ by simp

@[simp]
theorem smul_apply (β : ℝ) (B : Finset I) (ω : I → S) : Φ.smul β B ω = β * Φ B ω :=
  (rfl)

@[simp]
theorem supNorm_smul (β : ℝ) (B : Finset I) : (Φ.smul β).supNorm B = |β| * Φ.supNorm B := by
  simp only [supNorm_def, smul_apply, abs_mul, Real.mul_iSup_of_nonneg (abs_nonneg β)]

@[simp]
theorem osc_smul (β : ℝ) (B : Finset I) : (Φ.smul β).osc B = |β| * Φ.osc B := by
  have hfun : (Φ.smul β) B = fun ω ↦ β • Φ B ω := funext fun ω ↦ Φ.smul_apply β B ω
  rw [osc_def, osc_def, hfun, Set.range_smul, diam_smul₀, Real.norm_eq_abs]

variable {Φ} in
theorem IsAbsSummable.smul (hΦ : Φ.IsAbsSummable) (β : ℝ) : (Φ.smul β).IsAbsSummable :=
  fun i ↦ by simpa only [supNorm_smul] using (hΦ i).mul_left |β|

/-! ### The extended oscillation -/

/-- The oscillation $`\delta(\Phi_B) = \sup_{\omega, \eta} (\Phi_B(\omega) - \Phi_B(\eta))` of the
energy of {lean}`B` in $`\mathbb{R}\ge0\infty`: the extended diameter {name}`Metric.ediam` of the
energy range, whose diameter is the real oscillation. It is $`\infty` exactly when the energy is
unbounded ({forward}`TauCeti.Potential.oscENNReal_eq_top_iff`), and the real oscillation
{name}`TauCeti.Potential.osc` otherwise ({forward}`TauCeti.Potential.oscENNReal_eq_ofReal_osc`). -/
noncomputable def oscENNReal (B : Finset I) : ℝ≥0∞ :=
  Metric.ediam (range (Φ B))

theorem oscENNReal_def (B : Finset I) : Φ.oscENNReal B = Metric.ediam (range (Φ B)) :=
  (rfl)

theorem ofReal_abs_sub_le_oscENNReal (B : Finset I) (ω η : I → S) :
    ENNReal.ofReal |Φ B ω - Φ B η| ≤ Φ.oscENNReal B := by
  rw [← Real.dist_eq, ← edist_dist]
  exact Metric.edist_le_ediam_of_mem (mem_range_self ω) (mem_range_self η)

theorem ofReal_sub_le_oscENNReal (B : Finset I) (ω η : I → S) :
    ENNReal.ofReal (Φ B ω - Φ B η) ≤ Φ.oscENNReal B :=
  (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (Φ.ofReal_abs_sub_le_oscENNReal B ω η)

theorem oscENNReal_le {B : Finset I} {a : ℝ≥0∞}
    (h : ∀ ω η, ENNReal.ofReal (Φ B ω - Φ B η) ≤ a) : Φ.oscENNReal B ≤ a := by
  refine Metric.ediam_le ?_
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
  exact max_le (h ω η) (h η ω)

@[simp]
theorem oscENNReal_empty : Φ.oscENNReal ∅ = 0 := by
  apply Metric.ediam_subsingleton
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  simp

/-- The real oscillation is the extended oscillation in $`\mathbb{R}`, with $`\infty` sent to the
junk value $`0`. -/
@[simp]
theorem toReal_oscENNReal (B : Finset I) : (Φ.oscENNReal B).toReal = Φ.osc B :=
  (rfl)

/-- The extended oscillation is infinite exactly when the energy is unbounded. -/
theorem oscENNReal_eq_top_iff {B : Finset I} :
    Φ.oscENNReal B = ∞ ↔ ¬BddAbove (range fun ω ↦ |Φ B ω|) := by
  rw [oscENNReal_def, Metric.ediam_eq_top_iff_unbounded]
  exact not_congr isBounded_range_iff_bddAbove_norm

/-- For a bounded energy the extended oscillation is the real oscillation. -/
theorem oscENNReal_eq_ofReal_osc {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|)) :
    Φ.oscENNReal B = ENNReal.ofReal (Φ.osc B) := by
  rw [← toReal_oscENNReal, ENNReal.ofReal_toReal (mt Φ.oscENNReal_eq_top_iff.1 (not_not.2 hB))]

/-- Scaling a potential by {lean}`β` scales its extended oscillations by $`|\beta|`, with
$`0 \cdot \infty = 0`. -/
@[simp]
theorem oscENNReal_smul (β : ℝ) (B : Finset I) :
    (Φ.smul β).oscENNReal B = ENNReal.ofReal |β| * Φ.oscENNReal B := by
  have hfun : (Φ.smul β) B = fun ω ↦ β • Φ B ω := funext fun ω ↦ Φ.smul_apply β B ω
  rw [oscENNReal_def, oscENNReal_def, hfun, Set.range_smul, ediam_smul₀, ENNReal.smul_def,
    smul_eq_mul, ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]

/-! ### The Hamiltonian -/

/-- The Hamiltonian $`H_{\Lambda}(\omega) = \sum_{B \cap \Lambda \ne \emptyset} \Phi_B(\omega)` in
the finite volume {lean}`Λ`: the energy of all finite sets of sites meeting {lean}`Λ`. It is an
unconditional sum, $`0` where the series does not converge. -/
noncomputable def hamiltonian (Λ : Finset I) (ω : I → S) : ℝ :=
  ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ B ω

theorem hamiltonian_def (Λ : Finset I) (ω : I → S) :
    Φ.hamiltonian Λ ω = ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ B ω :=
  (rfl)

@[simp]
theorem hamiltonian_empty (ω : I → S) : Φ.hamiltonian ∅ ω = 0 := by
  simp [hamiltonian_def]

/-- Scaling a potential scales its Hamiltonian, including at the unconditional sum's junk value. -/
@[simp]
theorem hamiltonian_smul (β : ℝ) (Λ : Finset I) (ω : I → S) :
    (Φ.smul β).hamiltonian Λ ω = β * Φ.hamiltonian Λ ω := by
  simp only [hamiltonian_def, smul_apply, tsum_mul_left]

variable {Φ}

/-- The sum over $`i \in \Lambda` of the sup norms of the energies of the sets containing $`i`, as a
function of the set, dominates the sup norms of the sets meeting {lean}`Λ`. -/
private theorem summable_sum_indicator_supNorm (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    Summable fun B : Finset I ↦ ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
  summable_sum fun i _ ↦ summable_subtype_iff_indicator.mp (hΦ i)

private theorem supNorm_le_sum_indicator {Λ B : Finset I} (hB : ¬Disjoint B Λ) :
    Φ.supNorm B ≤ ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B := by
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.mp hB
  calc Φ.supNorm B = {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
        (indicator_of_mem (s := {B : Finset I | i ∈ B}) hiB _).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ {B : Finset I | j ∈ B}.indicator Φ.supNorm B)
        (fun j _ ↦ indicator_nonneg (fun _ _ ↦ Φ.supNorm_nonneg _) _) hiΛ

/-- For an absolutely summable potential, the sup norms of the energies of the sets meeting a
finite volume are summable. -/
theorem IsAbsSummable.summable_supNorm (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ.supNorm B :=
  Summable.of_nonneg_of_le (fun _ ↦ Φ.supNorm_nonneg _)
    (fun B ↦ supNorm_le_sum_indicator B.property) ((summable_sum_indicator_supNorm hΦ Λ).subtype _)

/-- The Hamiltonian series converges when the sup norms are summable and the energies are
bounded for the sets meeting the volume. -/
theorem hasSum_hamiltonian (Λ : Finset I)
    (hs : Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ.supNorm B)
    (hb : ∀ B, ¬Disjoint B Λ → BddAbove (range fun ω ↦ |Φ B ω|)) (ω : I → S) :
    HasSum (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) (Φ.hamiltonian Λ ω) :=
  (Summable.of_norm_bounded hs fun B ↦
    (Real.norm_eq_abs _).le.trans (Φ.abs_apply_le_supNorm (hb B B.property) ω)).hasSum

/-- For an absolutely summable potential with bounded energies in the volume, the series
defining the Hamiltonian converges absolutely to it. -/
theorem IsAbsSummable.hasSum_hamiltonian (hΦ : Φ.IsAbsSummable)
    (Λ : Finset I) (hb : ∀ B, ¬Disjoint B Λ → BddAbove (range fun ω ↦ |Φ B ω|)) (ω : I → S) :
    HasSum (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) (Φ.hamiltonian Λ ω) :=
  Potential.hasSum_hamiltonian Λ (hΦ.summable_supNorm Λ) hb ω

/-- The Hamiltonian in {lean}`Λ` of an absolutely summable potential with bounded energies is
bounded by $`\sum_{i \in \Lambda} \sum_{B \ni i} \|\Phi_B\|\infty`. -/
theorem IsAbsSummable.abs_hamiltonian_le (hΦ : Φ.IsAbsSummable)
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) (ω : I → S) :
    |Φ.hamiltonian Λ ω| ≤ ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B := by
  have hg := summable_sum_indicator_supNorm hΦ Λ
  calc |Φ.hamiltonian Λ ω|
      ≤ ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ.supNorm B :=
        (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hb B) ω).norm_le_of_bounded
          (hΦ.summable_supNorm Λ).hasSum
          fun B ↦ Φ.abs_apply_le_supNorm (hb B) ω
    _ ≤ ∑' B : {B : Finset I | ¬Disjoint B Λ},
          ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
        (hΦ.summable_supNorm Λ).tsum_le_tsum (fun B ↦ supNorm_le_sum_indicator B.property)
          (hg.subtype _)
    _ ≤ ∑' B, ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
        hg.tsum_subtype_le _ _ fun B ↦
          Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ Φ.supNorm_nonneg _) _
    _ = ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B := by
        rw [Summable.tsum_finsetSum fun i _ ↦ summable_subtype_iff_indicator.mp (hΦ i)]
        simp_rw [tsum_subtype]

/-- Changing a configuration only at the site {lean}`j` changes the Hamiltonian in {lean}`Λ` by at
most the summed extended oscillations of the energies of the sets that meet {lean}`Λ` and contain
{lean}`j`. No energy needs to be bounded, since an unbounded one has oscillation $`\infty`, and no
series needs to converge: when the right side is finite, the two Hamiltonian series converge or
diverge together. Generalizes B. Braams's single-site bound on the change of the Hamiltonian in
[lean-MSSS](https://github.com/bjbraams/lean-MSSS), the file MSSS/Lattice/Gibbs/Dobrushin.lean
({url}`https://github.com/bjbraams/lean-MSSS`). -/
theorem ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal (Λ : Finset I) {j : I} {ω η : I → S}
    (h : ∀ k, k ≠ j → ω k = η k) :
    ENNReal.ofReal |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.oscENNReal B := by
  set T := {B : Finset I | ¬Disjoint B Λ}
  set g : T → ℝ≥0∞ := fun B ↦ {B : Finset I | j ∈ B}.indicator Φ.oscENNReal B
  have hg : ∑' B : T, g B = ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.oscENNReal B := by
    simp only [g]
    rw [tsum_subtype T, indicator_indicator]
    exact (tsum_subtype (T ∩ {B : Finset I | j ∈ B}) Φ.oscENNReal).symm
  -- Only the sets containing `j` change their energy, each by at most its oscillation.
  have hf (B : T) : ‖Φ B ω - Φ B η‖ₑ ≤ g B := by
    by_cases hjB : j ∈ (B : Finset I)
    · rw [Real.eNorm_eq_ofReal_abs]
      simpa [g, indicator_of_mem (s := {B : Finset I | j ∈ B}) hjB] using
        Φ.ofReal_abs_sub_le_oscENNReal B ω η
    · rw [Φ.dependsOn B fun k hk ↦ h k (ne_of_mem_of_not_mem hk hjB), sub_self]
      simp
  rw [← hg]
  rcases eq_or_ne (∑' B : T, g B) ∞ with hS | hS
  · rw [hS]
    exact le_top
  have hfs : Summable fun B : T ↦ Φ B ω - Φ B η :=
    .of_norm_bounded (ENNReal.summable_toReal hS) fun B ↦ by
      simpa [toReal_eNorm'] using
        ENNReal.toReal_mono (ne_top_of_le_ne_top hS (le_tsum g B)) (hf B)
  by_cases hω : Summable fun B : T ↦ Φ B ω
  · have hη : Summable fun B : T ↦ Φ B η := by simpa using hω.sub hfs
    rw [← Real.eNorm_eq_ofReal_abs, hamiltonian_def, hamiltonian_def, ← hω.tsum_sub hη]
    exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum hf)
  · -- Both series diverge, and both Hamiltonians take the junk value `0`.
    have hη : ¬Summable fun B : T ↦ Φ B η := fun hη ↦ hω (by simpa using hη.add hfs)
    rw [hamiltonian_def, hamiltonian_def, tsum_eq_zero_of_not_summable hω,
      tsum_eq_zero_of_not_summable hη, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Changing a configuration only at the site {lean}`j` changes the Hamiltonian in {lean}`Λ` by at
most the summed oscillations of the energies of the sets that meet {lean}`Λ` and contain {lean}`j`,
assuming only that these sets have bounded energies and summable oscillations. Generalizes B.
Braams's single-site bound on the change of the Hamiltonian in
[lean-MSSS](https://github.com/bjbraams/lean-MSSS), the file MSSS/Lattice/Gibbs/Dobrushin.lean
({url}`https://github.com/bjbraams/lean-MSSS`). -/
theorem abs_hamiltonian_sub_le_tsum_osc (Λ : Finset I) {j : I}
    (hs : Summable fun B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B} ↦ Φ.osc B)
    (hb : ∀ B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, BddAbove (range fun ω ↦ |Φ B ω|))
    {ω η : I → S} (h : ∀ k, k ≠ j → ω k = η k) :
    |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.osc B := by
  -- Under these hypotheses every extended oscillation is the real one, and their sum is finite.
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ Φ.osc_nonneg _)).1 ?_
  refine (Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal Λ h).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Φ.osc_nonneg _) hs]
  exact tsum_congr fun B ↦ Φ.oscENNReal_eq_ofReal_osc (hb B)

variable (Φ)

/-- For $`\Lambda \subseteq \Delta`, the Hamiltonian in {lean}`Δ` is the Hamiltonian in {lean}`Λ`
plus the energy of the sets meeting {lean}`Δ` but not {lean}`Λ`, wherever the series of
$`H_{\Delta}` converges. -/
theorem hamiltonian_eq_hamiltonian_add_tsum {Λ Δ : Finset I} (hΛΔ : Λ ⊆ Δ) {ω : I → S}
    (h : Summable fun B : {B : Finset I | ¬Disjoint B Δ} ↦ Φ B ω) :
    Φ.hamiltonian Δ ω = Φ.hamiltonian Λ ω +
      ∑' B : {B : Finset I | ¬Disjoint B Δ ∧ Disjoint B Λ}, Φ B ω := by
  set s := {B : Finset I | ¬Disjoint B Λ}
  set t := {B : Finset I | ¬Disjoint B Δ ∧ Disjoint B Λ}
  have hst : {B : Finset I | ¬Disjoint B Δ} = s ∪ t := by
    ext B
    have := fun h : Disjoint B Δ ↦ h.mono_right hΛΔ
    simp only [s, t, mem_ofPred_eq, mem_union]
    tauto
  rw [hst] at h
  have hs : Summable fun B : s ↦ Φ B ω := h.comp_injective (inclusion_injective subset_union_left)
  have ht : Summable fun B : t ↦ Φ B ω := h.comp_injective (inclusion_injective subset_union_right)
  rw [hamiltonian_def, hamiltonian_def, hst]
  have hd : Disjoint s t := disjoint_left.mpr fun B (hB : B ∈ s) (hB' : B ∈ t) ↦ hB hB'.2
  exact Summable.tsum_union_of_disjoint (f := fun B ↦ Φ B ω) hd hs ht

/-- For $`\Lambda \subseteq \Delta`, the difference $`H_{\Delta} - H_{\Lambda}` does not depend on
the spins in {lean}`Λ`, provided the series of $`H_{\Delta}` converges at every configuration. -/
theorem dependsOn_hamiltonian_sub_hamiltonian {Λ Δ : Finset I} (hΛΔ : Λ ⊆ Δ)
    (h : ∀ ω, Summable fun B : {B : Finset I | ¬Disjoint B Δ} ↦ Φ B ω) :
    DependsOn (fun ω ↦ Φ.hamiltonian Δ ω - Φ.hamiltonian Λ ω) (Λ : Set I)ᶜ := by
  intro ω η hωη
  simp only [Φ.hamiltonian_eq_hamiltonian_add_tsum hΛΔ (h _), add_sub_cancel_left]
  exact tsum_congr fun B ↦ Φ.dependsOn B fun i hi ↦
    hωη i fun hiΛ ↦ Finset.disjoint_left.mp B.property.right hi hiΛ

variable {Φ}

/-- The Hamiltonian of an absolutely summable potential with bounded energies is quasilocal: for
every $`\varepsilon > 0` there is a finite set $`\Delta` of sites such that $`H_{\Lambda}` moves by
at most {lean}`ε` between configurations that agree on $`\Delta`. -/
theorem IsAbsSummable.isQuasilocalFun_hamiltonian (hΦ : Φ.IsAbsSummable)
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) :
    IsQuasilocalFun (Φ.hamiltonian Λ) := by
  classical
  refine isQuasilocalFun_iff.2 fun ε hε ↦ ?_
  set s := {B : Finset I | ¬Disjoint B Λ}
  set g := s.indicator Φ.supNorm
  have hg : Summable g := summable_subtype_iff_indicator.mp (hΦ.summable_supNorm Λ)
  -- A finite family `F` of sets carries all but `ε / 2` of the sup norms: an unconditional
  -- `HasSum` is convergence of the finite partial sums along `atTop`.
  obtain ⟨F, hF⟩ :=
    ((tendsto_order.1 hg.hasSum).1 (∑' B, g B - ε / 2) (by linarith)).exists
  have hF' : ∑' B : ↥((F : Set (Finset I))ᶜ), g B < ε / 2 := by
    linarith [hg.sum_add_tsum_compl (s := F)]
  refine ⟨F.sup id, fun ω η hωη ↦ ?_⟩
  -- The energies of the sets in `F` agree at `ω` and `η`, and the others differ by at most twice
  -- their sup norms.
  have hbound : ∀ B, ‖s.indicator (Φ · ω) B - s.indicator (Φ · η) B‖ ≤
      (F : Set (Finset I))ᶜ.indicator (fun B ↦ 2 * g B) B := by
    intro B
    by_cases hBF : B ∈ F
    · have : Φ B ω = Φ B η := Φ.dependsOn B fun i hi ↦ hωη i (Finset.mem_sup.mpr ⟨B, hBF, hi⟩)
      rw [indicator_of_notMem (s := (F : Set (Finset I))ᶜ) (by simpa using hBF), norm_le_zero_iff,
        sub_eq_zero]
      simp only [indicator_apply, this]
    · by_cases hB : B ∈ s
      · have h₁ := Φ.abs_apply_le_supNorm (hb B) ω
        have h₂ := Φ.abs_apply_le_supNorm (hb B) η
        simp only [Real.norm_eq_abs, indicator_of_mem hB, g,
          indicator_of_mem (s := (F : Set (Finset I))ᶜ) (by simpa using hBF)]
        exact (abs_sub _ _).trans (by linarith)
      · simp only [indicator_of_notMem hB, sub_self, norm_zero]
        exact indicator_nonneg (fun B _ ↦ mul_nonneg zero_le_two
          (indicator_nonneg (fun _ _ ↦ Φ.supNorm_nonneg _) _)) _
  have hsum : HasSum (fun B ↦ s.indicator (Φ · ω) B - s.indicator (Φ · η) B)
      (Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η) := by
    have := (hasSum_subtype_iff_indicator (s := s) (f := fun B ↦ Φ B ω - Φ B η)).mp
      ((hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hb B) ω).sub
        (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hb B) η))
    rwa [indicator_sub] at this
  have hc : HasSum ((F : Set (Finset I))ᶜ.indicator fun B ↦ 2 * g B)
      (2 * ∑' B : ↥((F : Set (Finset I))ᶜ), g B) :=
    hasSum_subtype_iff_indicator.mp ((hg.subtype _).hasSum.mul_left 2)
  have := hsum.norm_le_of_bounded hc hbound
  rw [Real.norm_eq_abs] at this
  linarith

/-- Over a discrete spin space, the Hamiltonian of an absolutely summable potential with bounded
energies is a continuous function of the configuration, since it is quasilocal. -/
theorem IsAbsSummable.continuous_hamiltonian [TopologicalSpace S] [DiscreteTopology S]
    (hΦ : Φ.IsAbsSummable) (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) :
    Continuous (Φ.hamiltonian Λ) :=
  (hΦ.isQuasilocalFun_hamiltonian hb Λ).continuous

variable (Φ) in
/-- Over a countable spin space in which points are measurable, every energy is measurable, since
it is a function of the finitely many spins in its set. -/
theorem measurable_apply [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (B : Finset I) : Measurable (Φ B) :=
  (Φ.dependsOn B).measurable B.finite_toSet

/-- On countably many sites, the Hamiltonian of a potential with measurable energies is measurable
when its series converges at every configuration. -/
theorem measurable_hamiltonian [MeasurableSpace S] [Countable I] (hm : ∀ B, Measurable (Φ B))
    {Λ : Finset I} (h : ∀ ω, Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) :
    Measurable (Φ.hamiltonian Λ) :=
  measurable_of_tendsto_metrizable' (f := fun (t : Finset {B : Finset I | ¬Disjoint B Λ}) ω ↦
      ∑ B ∈ t, Φ B ω) atTop (fun t ↦ Finset.measurable_sum t fun B _ ↦ hm B)
    (tendsto_pi_nhds.mpr fun ω ↦ by
      -- an unconditional `HasSum` is convergence of the finite partial sums along `atTop`
      rw [hamiltonian_def]
      exact (h ω).hasSum)

end Potential

end TauCeti
