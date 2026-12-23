/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.RootSum
public import TauCeti.Topology.PiCurry.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic coordinate changes across families of root blocks

An elementary-symmetric chart on a symmetric power of a complex surface separates a tuple into
points lying in finitely many disjoint coordinate patches. If the multiplicity in patch $`i` is
$`m(i)`, its coordinates form a block $`\operatorname{Fin}(m(i)) \to \mathbb{C}`; a bijection
$`\left(\Sigma_i \operatorname{Fin}(m(i))\right) \simeq \operatorname{Fin}(n)` regroups those blocks
into the model space {forward_lean}`Fin n → ℂ`.

{name}`Sym.analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt` proves that changing a
holomorphic surface coordinate is analytic on one block, including where roots collide. This file
applies that result to a finite family of blocks and then conjugates the family by the possibly
different source and target regroupings. The multiplicity-free {name}`RCLike` version remains in
{module -checked}`TauCeti.Analysis.Polynomial.SimpleRoots.Family`; the assembled complex statement
is {forward}`Sym.analyticAt_piSigmaConstHomeomorph_coeffEquiv_map_coeffEquiv_symm_of_analyticAt`.

Thus the blockwise coordinate-change expression used by elementary-symmetric charts sharing one
block partition is analytic at every represented tuple. The transition between charts with arbitrary
block partitions is proved directly from the filtered root sums of
{name}`Sym.analyticAt_sum_map_filter_coeffEquiv_symm` in
{module -checked}`TauCeti.Geometry.Manifold.SymmetricPower.Transition`. For background on the
symmetric-power setting, see Ozsváth--Szabó,
[arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Section 2.2. The blockwise analytic
statement and proof in this file are developed here, rather than attributed to that section.
-/

public section

open Topology
open TauCeti (piSigmaConstHomeomorph analyticAt_piSigmaConstHomeomorph
  analyticAt_piSigmaConstHomeomorph_symm)

namespace Sym

variable {ι : Type*} [Finite ι] {m : ι → ℕ} {n : ℕ}

attribute [local instance] Fintype.ofFinite

/-- *Coordinate changes on a finite family of root blocks are analytic.*

For each $`i`, the coefficient tuple $`c_0 i` determines a finite multiset of complex points.
Applying $`\varphi i` to those points and returning to elementary-symmetric coordinates is analytic
jointly in the family of coefficient blocks, provided $`\varphi i` is analytic at every represented
point. -/
private theorem analyticAt_pi_coeffEquiv_map_coeffEquiv_symm
    {φ : ι → ℂ → ℂ} {c₀ : ∀ i, Fin (m i) → ℂ}
    (hφ : ∀ i z, z ∈ (coeffEquiv ℂ (m i)).symm (c₀ i) → AnalyticAt ℂ (φ i) z) :
    AnalyticAt ℂ
      (fun c i => coeffEquiv ℂ (m i)
        (Sym.map (φ i) ((coeffEquiv ℂ (m i)).symm (c i)))) c₀ := by
  refine AnalyticAt.pi fun i => ?_
  exact AnalyticAt.comp (f := fun c : (∀ i, Fin (m i) → ℂ) => c i)
    (analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt (hφ i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i => Fin (m i) → ℂ) i).analyticAt c₀)

/-- *A blockwise elementary-symmetric coordinate change is analytic after regrouping.*

The bijections {lean}`e` and {lean}`e'` are the independent choices used to identify the source and
target families of coefficient blocks with {lean}`Fin n → ℂ`. The transition first undoes {lean}`e`,
changes the underlying coordinate separately on each root block, and then regroups along {lean}`e'`.
It is analytic at every represented tuple, including tuples with repeated points. -/
theorem analyticAt_piSigmaConstHomeomorph_coeffEquiv_map_coeffEquiv_symm_of_analyticAt
    (e e' : (Σ i, Fin (m i)) ≃ Fin n)
    {φ : ι → ℂ → ℂ} {c₀ : ∀ i, Fin (m i) → ℂ}
    (hφ : ∀ i z, z ∈ (coeffEquiv ℂ (m i)).symm (c₀ i) → AnalyticAt ℂ (φ i) z) :
    AnalyticAt ℂ
      (fun c => piSigmaConstHomeomorph ℂ e' (fun i =>
        coeffEquiv ℂ (m i) (Sym.map (φ i)
          ((coeffEquiv ℂ (m i)).symm ((piSigmaConstHomeomorph ℂ e).symm c i)))))
      (piSigmaConstHomeomorph ℂ e c₀) := by
  have hin := analyticAt_piSigmaConstHomeomorph_symm e
    (piSigmaConstHomeomorph ℂ e c₀)
  have hblocks := analyticAt_pi_coeffEquiv_map_coeffEquiv_symm hφ
  have hblocks' : AnalyticAt ℂ
      (fun c => fun i => coeffEquiv ℂ (m i) (Sym.map (φ i)
        ((coeffEquiv ℂ (m i)).symm (c i))))
      ((piSigmaConstHomeomorph ℂ e).symm (piSigmaConstHomeomorph ℂ e c₀)) := by
    rw [Homeomorph.symm_apply_apply]
    exact hblocks
  have hmiddle := AnalyticAt.comp
    (f := (piSigmaConstHomeomorph ℂ e).symm) hblocks' hin
  have hmiddle' : AnalyticAt ℂ
      (fun c => fun i => coeffEquiv ℂ (m i) (Sym.map (φ i)
        ((coeffEquiv ℂ (m i)).symm ((piSigmaConstHomeomorph ℂ e).symm c i))))
      (piSigmaConstHomeomorph ℂ e c₀) := by
    convert hmiddle using 1
    rfl
  convert AnalyticAt.comp
    (f := fun c => fun i => coeffEquiv ℂ (m i) (Sym.map (φ i)
      ((coeffEquiv ℂ (m i)).symm ((piSigmaConstHomeomorph ℂ e).symm c i))))
    (analyticAt_piSigmaConstHomeomorph e' _) hmiddle' using 1
  rfl

end Sym
