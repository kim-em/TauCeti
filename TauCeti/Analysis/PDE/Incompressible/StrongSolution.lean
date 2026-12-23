/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Data.ENNReal.Inv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import scripts.DocRoles

set_option doc.verso true

/-!
# Strong solutions of the Navier–Stokes equations

A weak solution $`u` of the Navier–Stokes equations on $`(a, b)` is _strong_
({forward}`TauCeti.IsNavierStokesStrongSolution`) if its gradient lies in $`L^{\infty}(a, b; L^2)`
and its Laplacian, in the sense of distributions, lies in $`L^2(a, b; L^2)`. On the whole space a
field of $`L^2` whose Laplacian lies in $`L^2` is a field of $`H^2`, so the strong solutions are the
weak solutions in $`L^{\infty}(a, b; H^1) \cap L^2(a, b; H^2)`.

In dimension three Sobolev's inequality $`\|u\|_6 \le C \|\nabla u\|_2` puts every time-dependent
field of $`H^1_{\sigma}` with gradient in $`L^{\infty}(L^2)`, in particular a strong solution, in
$`L^{\infty}(L^6)` ({name}`TauCeti.exists_memLp_top_six_of_memLp_weakFDerivL`, in
{module}`TauCeti.Analysis.PDE.Incompressible.Sobolev`), and so a strong solution in
$`L^4(a, b; L^6)` on the bounded interval $`(a, b)`
({forward}`TauCeti.IsNavierStokesStrongSolution.exists_memLp_four_six`). Strong solutions restrict
to shorter intervals ({forward}`TauCeti.IsNavierStokesStrongSolution.mono`). This is the
Prodi–Serrin class with $`(q, r) = (4, 6)`, since $`2 / 4 + 3 / 6 = 1`, so weak–strong uniqueness
applies to strong solutions in dimension three, and a strong solution in dimension three is a
Leray–Hopf solution ({forward}`TauCeti.IsNavierStokesStrongSolution.isLerayHopfSolution`).

Strong solutions can be translated in time
({forward}`TauCeti.IsNavierStokesStrongSolution.comp_add_right`,
{forward}`TauCeti.IsNavierStokesStrongSolution.comp_sub_right`), changed on a null set of times
({forward}`TauCeti.IsNavierStokesStrongSolution.congr_ae`), and restarted from almost every time
with the value there as the initial value
({forward}`TauCeti.IsNavierStokesStrongSolution.ae_isNavierStokesStrongSolution`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set TopologicalSpace SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *Strong solutions of the Navier–Stokes equations* on $`(a, b)`: weak solutions whose gradient
lies in $`L^{\infty}(a, b; L^2)` and whose Laplacian, in the sense of distributions, lies in
$`L^2(a, b; L^2)`. On the whole space $`\{u \in L^2 : \Delta u \in L^2\}` is $`H^2`, so these are
the weak solutions in $`L^{\infty}(a, b; H^1) \cap L^2(a, b; H^2)`. -/
structure IsNavierStokesStrongSolution (ν : ℝ) (f : ℝ → Lp E 2 (volume : Measure E))
    (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) (a b : ℝ)
    (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)) : Prop
    extends IsNavierStokesWeakSolution ν f u₀ a b u where
  /-- The gradient of a strong solution lies in $`L^{\infty}(a, b; L^2)`. -/
  memLp_weakFDerivL_top :
    MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo a b))
  /-- The Laplacian of a strong solution lies in $`L^2(a, b; L^2)`. -/
  exists_memLp_laplacian : ∃ L : ℝ → Lp E 2 (volume : Measure E),
    MemLp L 2 (volume.restrict (Ioo a b)) ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈ (weakLaplacianLp E E 2).graph

namespace IsNavierStokesStrongSolution

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- *Restriction in time.* A strong solution on $`(a, b)` is a strong solution on $`(a, b')` for
every $`b' \le b`. -/
theorem mono (h : IsNavierStokesStrongSolution ν f u₀ a b u) {b' : ℝ} (hb : b' ≤ b) :
    IsNavierStokesStrongSolution ν f u₀ a b' u where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.mono hb
  memLp_weakFDerivL_top := h.memLp_weakFDerivL_top.mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl)
  exists_memLp_laplacian := by
    obtain ⟨L, hL, hLu⟩ := h.exists_memLp_laplacian
    exact ⟨L, hL.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb) hLu⟩

/-- *Translation in time.* If {lean}`u` is a strong solution on $`(a, b)` with force {lean}`f` and
initial value {lean}`u₀`, then $`t \mapsto u (t + c)` is a strong solution on $`(a - c, b - c)` with
force $`t \mapsto f (t + c)` and the same initial value. -/
theorem comp_add_right (h : IsNavierStokesStrongSolution ν f u₀ a b u) (c : ℝ) :
    IsNavierStokesStrongSolution ν (fun t ↦ f (t + c)) u₀ (a - c) (b - c) fun t ↦ u (t + c) where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.comp_add_right c
  memLp_weakFDerivL_top := h.memLp_weakFDerivL_top.comp_measurePreserving
    (measurePreserving_add_right_restrict_Ioo a b c)
  exists_memLp_laplacian := by
    obtain ⟨L, hL, hLu⟩ := h.exists_memLp_laplacian
    have hm := measurePreserving_add_right_restrict_Ioo a b c
    exact ⟨fun t ↦ L (t + c), hL.comp_measurePreserving hm, hm.quasiMeasurePreserving.ae hLu⟩

/-- *Translation in time, forwards.* If {lean}`u` is a strong solution on $`(a, b)` with force
{lean}`f` and initial value {lean}`u₀`, then $`t \mapsto u (t - c)` is a strong solution on
$`(a + c, b + c)` with force $`t \mapsto f (t - c)` and the same initial value. -/
theorem comp_sub_right (h : IsNavierStokesStrongSolution ν f u₀ a b u) (c : ℝ) :
    IsNavierStokesStrongSolution ν (fun t ↦ f (t - c)) u₀ (a + c) (b + c) fun t ↦ u (t - c) := by
  simpa only [sub_eq_add_neg, neg_neg] using h.comp_add_right (-c)

/-- *Changing a strong solution on a null set of times.* If $`a < b`, a function of time equal
almost everywhere on $`(a, b)` to a strong solution of the Navier–Stokes equations is a strong
solution. -/
theorem congr_ae (h : IsNavierStokesStrongSolution ν f u₀ a b u) (hab : a < b)
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    IsNavierStokesStrongSolution ν f u₀ a b v where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.congr_ae hab huv
  memLp_weakFDerivL_top := h.memLp_weakFDerivL_top.ae_eq (huv.mono fun t ht ↦ by simp only [ht])
  exists_memLp_laplacian := by
    obtain ⟨L, hL, hLu⟩ := h.exists_memLp_laplacian
    refine ⟨L, hL, ?_⟩
    filter_upwards [hLu, huv] with t h₁ h₂
    rwa [← h₂]

/-- *Restriction in time, from a later initial time.* Let {lean}`w` be a representative of a strong
solution {lean}`u` on $`(a, b)` that is weakly continuous on $`[a, b]`, as given by
{name}`TauCeti.IsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner`. Then for every
$`s \in [a, b)`, {lean}`u` is a strong solution on $`(s, b)` with initial value {lean}`w s`. -/
theorem mono_left (h : IsNavierStokesStrongSolution ν f u₀ a b u)
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hw : ∀ g : Lp E 2 (volume : Measure E),
      ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 (volume : Measure E)), g⟫_ℝ) (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s : ℝ}
    (hs : s ∈ Ico a b) :
    IsNavierStokesStrongSolution ν f (w s) s b u where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.mono_left hw hwu hs
  memLp_weakFDerivL_top := h.memLp_weakFDerivL_top.mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl)
  exists_memLp_laplacian := by
    obtain ⟨L, hL, hLu⟩ := h.exists_memLp_laplacian
    exact ⟨L, hL.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1) hLu⟩

/-- *Restarting a strong solution.* If $`f \in L^1(a, b; L^2)`, then for almost every
$`s \in (a, b)` a strong solution on $`(a, b)` is a strong solution on $`(s, b)` with initial value
$`u(s)`. -/
theorem ae_isNavierStokesStrongSolution (h : IsNavierStokesStrongSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ s ∂volume.restrict (Ioo a b),
      IsNavierStokesStrongSolution ν f (toLpL E 2 volume (u s)) s b u := by
  obtain ⟨w, hw, hwu, -⟩ := h.exists_ae_eq_forall_continuousOn_inner hf
  filter_upwards [hwu, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  rw [hs]
  exact h.mono_left hw hwu ⟨hsI.1.le, hsI.2⟩

/-- *A strong solution in dimension three lies in the Prodi–Serrin class $`(q, r) = (4, 6)`.* By
Sobolev's inequality $`\|u\|_6 \le C \|\nabla u\|_2`, a strong solution agrees almost everywhere on
$`(a, b)` with a function in $`L^{\infty}(a, b; L^6)`
({name}`TauCeti.exists_memLp_top_six_of_memLp_weakFDerivL`), which lies in $`L^4(a, b; L^6)` because
$`(a, b)` is bounded. The exponents satisfy $`2 / 4 + 3 / 6 = 1`. -/
theorem exists_memLp_four_six (hd : finrank ℝ E = 3)
    (h : IsNavierStokesStrongSolution ν f u₀ a b u) :
    ∃ w : ℝ → Lp E 6 (volume : Measure E), MemLp w 4 (volume.restrict (Ioo a b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨w, hw, huw⟩ := exists_memLp_top_six_of_memLp_weakFDerivL hd
    h.memLp.aestronglyMeasurable h.memLp_weakFDerivL_top
  exact ⟨w, hw.mono_exponent le_top, .of_forall huw⟩

/-- *Strong solutions in dimension three are Leray–Hopf solutions.* A strong solution in
dimension three with force $`f \in L^1(a, b; L^2)` lies in the Prodi–Serrin class $`(q, r) = (4, 6)`
({name}`TauCeti.IsNavierStokesStrongSolution.exists_memLp_four_six`), so it satisfies the energy
equality ({name}`TauCeti.IsNavierStokesWeakSolution.isLerayHopfSolution_of_memLp`). -/
theorem isLerayHopfSolution (hd : finrank ℝ E = 3) (h : IsNavierStokesStrongSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) : IsLerayHopfSolution ν f u₀ a b u := by
  obtain ⟨w, hw, hvw⟩ := h.exists_memLp_four_six hd
  exact h.toIsNavierStokesWeakSolution.isLerayHopfSolution_of_memLp (r := 6) (q := 4)
    (by rw [hd]; norm_num) hf (by rw [hd]; norm_num) (by rw [hd]; norm_num) (by simpa using hw) hvw

end IsNavierStokesStrongSolution

end TauCeti
