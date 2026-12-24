/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Domain
import TauCeti.Geometry.Manifold.Flow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial function on the boundary collar of a Liouville domain

Let $`W \subseteq M` be a Liouville domain ({name}`TauCeti.IsLiouvilleDomain`) for the form
$`\omega` with primitive $`\alpha`, $`d\alpha = \omega`, and Liouville field $`Z`,
$`\iota_Z \omega = \alpha`, and let $`\iota : S \to M` parametrize part of its boundary by a compact
manifold. The boundary collar
({name}`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`) is
the local flow map $`\Phi(t, s) = \varphi_t(\iota s)` of $`Z`, a diffeomorphism from
$`(-\varepsilon, \varepsilon) \times S` onto an open neighbourhood $`U` of $`\iota(S)`. Its radial
coordinate $`\rho = e^t \circ \Phi^{-1}` is a radial function of $`Z` on $`U`
({forward}`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`):

* $`\rho` is smooth on $`U` and $`d\rho(Z) = \rho` there, since $`\rho(\varphi_u x) = e^u \rho(x)`
  for small $`u`;
* $`\rho = 1` on $`\iota(S)`, and a point of $`U` lies in $`W` exactly when $`\rho \le 1`, in the
  interior of $`W` exactly when $`\rho < 1`;
* $`\rho` takes its values in $`(e^{-\varepsilon}, e^{\varepsilon})`, and each level $`\{\rho = c\}`
  of $`U` is compact, the image of $`\{\log c\} \times S`, as is each band $`\{c \le \rho \le d\}`
  of $`U` with $`e^{-\varepsilon} < c` and $`d < e^{\varepsilon}`, the image of
  $`[\log c, \log d] \times S`.

So the results on Hamiltonians that are functions of a radial function, in
{module -checked}`TauCeti.Geometry.Symplectic.Liouville.RadialFunction`, apply on $`U`, on both
sides of the boundary. For a Hamiltonian that is a function $`\varphi \circ \rho` on $`U`, its
orbits meeting $`U` stay on the compact, hence closed, levels of $`\rho`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.RadialFunction")}`TauCeti.SmoothTwoForm.IsNondegenerate.mem_and_apply_eq_of_isMIntegralCurve`),
and an orbit on the level $`c` has action $`c \varphi'(c) - \varphi(c)`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.RadialFunction")}`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve`).
This is the computation behind the Viterbo transfer map $`SH_*(W) \to SH_*(V)` of a Liouville
subdomain $`V \subseteq W`: it is defined through Hamiltonians on the completion of $`W` that are
functions of the radial coordinate of a collar of $`\partial V` inside $`W`, rising steeply across
the collar, whose $`1`-periodic orbits on the collar are separated by these actions. Unlike the
radial coordinate of the cylindrical end of a completion
({name}`TauCeti.liouvilleRadialCoordinate`), this one is defined near a boundary that may lie inside
a larger symplectic manifold, and the Liouville field need not be complete.

## Main results

* {forward}`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`: the radial coordinate of the
  boundary collar of a Liouville domain is a radial function of the Liouville field, with compact
  levels.

## References

* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Sections 3 and 7(7a).
* C. Viterbo, _Functors and computations in Floer homology with applications. I_, Geom. Funct.
  Anal. 9 (1999), 985–1033, Section 1.
-/

public section

open Function Module Set
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S] {ι : S → M}

/-! ### The radial coordinate of a flow collar -/

section FlowCollar

variable {Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M (⊤ : ℕ∞)} {ε : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
/-- The radial coordinate $`e^t \circ \Phi^{-1}` of a collar is smooth on its image. -/
private theorem contMDiffOn_collarRadial :
    ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ Real.exp (Φ.symm x).1) Φ.target :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_fst).comp_contMDiffOn Φ.symm.contMDiffOn

variable (hs : Φ.source = Ioo (-ε) ε ×ˢ univ) (hΦ : ⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2))
  (hD : ∀ p ∈ Φ.source, (p.1, ι p.2) ∈ flowDomain Z) (hv : ContMDiff I I.tangent 1 (T% Z))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hs in
/-- A point lies in the source $`(-\varepsilon, \varepsilon) \times S` of a collar exactly when its
time lies in $`(-\varepsilon, \varepsilon)`. -/
private theorem mem_source_iff_of_collar {p : ℝ × S} : p ∈ Φ.source ↔ p.1 ∈ Ioo (-ε) ε := by
  simp [hs]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hs hΦ hD hv in
/-- The radial coordinate $`\rho = e^t \circ \Phi^{-1}` of a collar
$`\Phi(t, s) = \varphi_t(\iota s)` of the field {lean}`Z`, along whose trajectories {lean}`Φ` is
defined, is a radial function of {lean}`Z`, $`d\rho(Z) = \rho`, since
$`\rho(\varphi_u x) = e^u \rho(x)` for small $`u`. -/
private theorem mvfderiv_collarRadial_apply :
    ∀ x ∈ Φ.target,
      mvfderiv I (fun x ↦ Real.exp (Φ.symm x).1) x (Z x) = Real.exp (Φ.symm x).1 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Φ.image_source_eq_target ▸ hx
  have hp1 : p.1 ∈ Ioo (-ε) ε := (mem_source_iff_of_collar hs).1 hp
  refine mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq hv
    ((contMDiffOn_collarRadial _ hx).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Φ.open_target.mem_nhds hx)) ?_
  filter_upwards [(isOpen_Ioo.preimage (continuous_const_add p.1)).mem_nhds
    (show p.1 + 0 ∈ Ioo (-ε) ε by simpa using hp1)] with u hu
  -- Flowing `Φ (t, s) = φₜ(ι s)` for the time `u` gives `Φ (t + u, s)`, where `ρ` is `e^{t + u}`.
  have hpu : (p.1 + u, p.2) ∈ Φ.source := (mem_source_iff_of_collar hs).2 hu
  have hflow : flowOf Z u (Φ p) = Φ (p.1 + u, p.2) := by
    simpa [hΦ] using (flowOf_add hv (hD p hp) ((mem_flowDomain_flowOf_iff hv (hD p hp)).2
      (hD _ hpu))).2
  simp only [comp_apply, hflow, Φ.symm_apply_apply hpu, Φ.symm_apply_apply hp, Real.exp_add]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hs in
/-- The bands $`\{c \le \rho \le d\}` of the radial coordinate $`e^t \circ \Phi^{-1}` of a collar on
$`(-\varepsilon, \varepsilon) \times S`, for compact {lean}`S` and $`e^{-\varepsilon} < c`,
$`d < e^{\varepsilon}`, are compact: such a band is the image of $`[\log c, \log d] \times S`. -/
private theorem isCompact_collarRadial_band [CompactSpace S] {c d : ℝ} (hc : Real.exp (-ε) < c)
    (hd : d < Real.exp ε) :
    IsCompact {x | x ∈ Φ.target ∧ Real.exp (Φ.symm x).1 ∈ Icc c d} := by
  have hc0 : 0 < c := (Real.exp_pos _).trans hc
  rcases lt_or_ge d c with hdc | hcd
  · convert isCompact_empty using 1
    exact eq_empty_iff_forall_notMem.2 fun x hx ↦ (hx.2.1.trans hx.2.2).not_gt hdc
  have hsrc : ∀ p ∈ (Icc (Real.log c) (Real.log d) ×ˢ univ : Set (ℝ × S)), p ∈ Φ.source :=
    fun p hp ↦ (mem_source_iff_of_collar hs).2
      ⟨(Real.lt_log_iff_exp_lt hc0).2 hc |>.trans_le hp.1.1,
        hp.1.2.trans_lt ((Real.log_lt_iff_lt_exp (hc0.trans_le hcd)).2 hd)⟩
  convert (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (Φ.contMDiffOn.continuousOn.mono hsrc) using 1
  ext x
  constructor
  · rintro ⟨hx, hρx⟩
    refine ⟨Φ.symm x, ⟨?_, mem_univ _⟩, Φ.right_inv hx⟩
    rw [← Real.log_exp (Φ.symm x).1]
    exact ⟨Real.log_le_log hc0 hρx.1, Real.log_le_log (Real.exp_pos _) hρx.2⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Φ.map_source (hsrc p hp), ?_⟩
    rw [Φ.symm_apply_apply (hsrc p hp)]
    exact ⟨(Real.log_le_iff_le_exp hc0).1 hp.1.1,
      (Real.le_log_iff_exp_le (hc0.trans_le hcd)).1 hp.1.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hs in
/-- The levels of the radial coordinate $`e^t \circ \Phi^{-1}` of a collar on
$`(-\varepsilon, \varepsilon) \times S`, for compact {lean}`S`, are compact: the level {lean}`c` is
the band from {lean}`c` to {lean}`c`, or empty. -/
private theorem isCompact_collarRadial_level [CompactSpace S] (c : ℝ) :
    IsCompact {x | x ∈ Φ.target ∧ Real.exp (Φ.symm x).1 = c} := by
  by_cases hc : c ∈ Ioo (Real.exp (-ε)) (Real.exp ε)
  · simpa only [Icc_self, mem_singleton_iff] using isCompact_collarRadial_band hs hc.1 hc.2
  · convert isCompact_empty using 1
    refine eq_empty_iff_forall_notMem.2 fun x hxc ↦ hc ?_
    obtain ⟨hx, hρx⟩ := hxc
    have ht := (mem_source_iff_of_collar hs).1 (Φ.map_target hx)
    rw [← hρx]
    exact ⟨Real.exp_lt_exp.2 ht.1, Real.exp_lt_exp.2 ht.2⟩

end FlowCollar

/-- *The radial function of the boundary collar of a Liouville domain.* Let {lean}`W` be a Liouville
domain for the form {lean}`ω` with primitive {lean}`α` and Liouville field {lean}`Z`,
$`\iota_Z \omega = \alpha`, and let $`\iota : S \to M` be a smooth injective immersion into the
boundary of {lean}`W` of a nonempty compact boundaryless manifold of one dimension less. Then for
some $`\varepsilon > 0` there are an open neighbourhood $`U` of $`\iota(S)` and a function $`\rho`,
smooth on $`U`, such that

* $`d\rho(Z) = \rho` on $`U`, and $`\rho = 1` on $`\iota(S)`;
* a point of $`U` lies in {lean}`W` exactly when $`\rho \le 1`, and in the interior of {lean}`W`
  exactly when $`\rho < 1`;
* $`\rho` maps $`U` onto $`(e^{-\varepsilon}, e^{\varepsilon})`, and the part
  $`\{x \in U \mid \rho(x) = c\}` of each of its levels is compact, as is each band
  $`\{x \in U \mid c \le \rho(x) \le d\}` with $`e^{-\varepsilon} < c` and $`d < e^{\varepsilon}`.

It is $`e^t \circ \Phi^{-1}` for the collar $`\Phi(t, s) = \varphi_t(\iota s)` of
{name}`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`. -/
theorem exists_collarRadialFunction [Nonempty S] [CompactSpace S]
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιi : Injective ι) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε > 0, ∃ U : Set M, ∃ ρ : M → ℝ, IsOpen U ∧ range ι ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U ∧ (∀ x ∈ U, mvfderiv I ρ x (Z x) = ρ x) ∧
      (∀ s, ρ (ι s) = 1) ∧ (∀ x ∈ U, x ∈ W ↔ ρ x ≤ 1) ∧ (∀ x ∈ U, x ∈ interior W ↔ ρ x < 1) ∧
      ρ '' U = Ioo (Real.exp (-ε)) (Real.exp ε) ∧
      (∀ c, IsCompact {x | x ∈ U ∧ ρ x = c}) ∧
      ∀ c d, Real.exp (-ε) < c → d < Real.exp ε → IsCompact {x | x ∈ U ∧ ρ x ∈ Icc c d} := by
  obtain ⟨ε, hε, Φ, hs, hΦ, hD, hW, hint, -, -⟩ :=
    h.exists_pos_partialDiffeomorph_mpullback_eq_symplectization hZ hι hιs hιi hιW hdim
  have hv : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have h0 : ∀ s, (0, s) ∈ Φ.source := fun s ↦ (mem_source_iff_of_collar hs).2 ⟨by linarith, hε⟩
  refine ⟨ε, hε, Φ.target, fun x ↦ Real.exp (Φ.symm x).1, Φ.open_target, ?_,
    contMDiffOn_collarRadial, mvfderiv_collarRadial_apply hs hΦ hD hv, fun s ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, isCompact_collarRadial_level hs,
    fun _ _ ↦ isCompact_collarRadial_band hs⟩
  · rintro _ ⟨s, rfl⟩
    simpa [hΦ, flowOf_zero] using Φ.map_source (h0 s)
  · have hι0 : Φ (0, s) = ι s := by simp [hΦ]
    beta_reduce
    rw [← hι0, Φ.symm_apply_apply (h0 s)]
    simp
  · obtain ⟨p, hp, rfl⟩ := Φ.image_source_eq_target ▸ hx
    simp only [hW p hp, Φ.symm_apply_apply hp, Real.exp_le_one_iff]
  · obtain ⟨p, hp, rfl⟩ := Φ.image_source_eq_target ▸ hx
    simp only [hint p hp, Φ.symm_apply_apply hp, Real.exp_lt_one_iff]
  · ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := Φ.image_source_eq_target ▸ hx
      obtain ⟨h1, h2⟩ := (mem_source_iff_of_collar hs).1 hp
      simp only [Φ.symm_apply_apply hp]
      exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩
    · rintro ⟨h1, h2⟩
      have hc : 0 < c := (Real.exp_pos _).trans h1
      obtain ⟨s⟩ := ‹Nonempty S›
      have hp : (Real.log c, s) ∈ Φ.source := (mem_source_iff_of_collar hs).2
        ⟨by rwa [Real.lt_log_iff_exp_lt hc], by rwa [Real.log_lt_iff_lt_exp hc]⟩
      exact ⟨Φ (Real.log c, s), Φ.map_source hp, by
        simp only [Φ.symm_apply_apply hp, Real.exp_log hc]⟩

end IsLiouvilleDomain

end TauCeti
