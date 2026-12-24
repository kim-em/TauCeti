/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Exact
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian images of exact Lagrangian maps

Let $`\sigma` be a nondegenerate two-form on $`M` with primitive $`\theta`, $`\sigma = -d\theta`. A
Hamiltonian diffeomorphism $`\varphi \in \operatorname{Ham}(M, \sigma)` preserves $`\sigma` and
pulls $`\theta` back to $`\theta + dg` for a smooth function $`g` on $`M`
({name}`TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup`). So it carries
exact Lagrangian maps to exact Lagrangian maps: for every smooth $`f : N \to M`, the image
$`\varphi \circ f` is an exact Lagrangian map with primitive $`h + g \circ f` exactly when $`f` is
one with primitive $`h`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup)}`exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). The function $`g` depends only on
$`\varphi`, not on $`f`. For a compactly supported Hamiltonian diffeomorphism
$`\varphi \in \operatorname{Ham}_c(M, \sigma)`, $`g` can be chosen with compact support, so the
primitive of the image agrees with that of $`f` wherever $`f` maps outside a compact set; this keeps
the primitives of exact Lagrangians fixed near infinity, for instance on the cylindrical end of a
Liouville manifold.

Along a Hamiltonian isotopy $`\varphi_t`, with a Hamiltonian $`F` read along the motion
({name}`TauCeti.Diffeotopy.HasHamiltonian`), the same holds at every time with a primitive depending
smoothly on the time: there is one smooth function $`g` on $`M \times [0, 1]`, vanishing at time
$`0`, such that $`\varphi_t \circ f` is an exact Lagrangian map with primitive
$`h + g (\cdot, t) \circ f` exactly when $`f` is one with primitive $`h`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_isExactLagrangianMap_timeSlice_comp_iff_of_hasHamiltonian)}`exists_forall_isExactLagrangianMap_timeSlice_comp_iff_of_hasHamiltonian`).
It is the integral $`g(x, t) = \int_0^t (\theta(X_u(\varphi_u(x))) - F(x, u)) \, du` along the
trajectories, for the velocity field $`X_u` of the isotopy. So an exact Lagrangian map $`f` with
primitive $`h` moves through exact Lagrangian maps $`\varphi_t \circ f` whose primitives form one
smooth function on $`N \times [0, 1]` starting at $`h`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.exists_timeSlice_comp_of_hasHamiltonian)}`IsExactLagrangianMap.exists_timeSlice_comp_of_hasHamiltonian`).
These moving primitives are what the action of a moving exact Lagrangian $`\varphi_t(L)` is computed
from, for instance in the energy identity of continuation strips with boundary on a Hamiltonian
isotopy ({module -checked}`TauCeti.Geometry.Symplectic.Floer.StripAction.HamiltonianIsotopy`). Only
$`\sigma = -d\theta` is used here, not that $`\varphi_t` preserves $`\sigma`: this follows from
$`\varphi_t^* \theta = \theta + d g_t`.

In exact Lagrangian Floer theory the generators of the complex of an exact Lagrangian $`L` and its
Hamiltonian image $`\varphi(L)` are the points of $`L \cap \varphi(L)`, and their actions are
computed from the primitives of $`L` and $`\varphi(L)`; this file supplies the exactness of
$`\varphi(L)` and its primitive. The cotangent examples, Hamiltonian images of the zero section and
of graphs of exact one-forms, are in
{module -checked}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.HamiltonianImage`.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup)}`exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup`:
  Hamiltonian diffeomorphisms carry exact Lagrangian maps with primitive $`h` to exact Lagrangian
  maps with primitive $`h + g \circ f`, for a smooth $`g` depending only on the diffeomorphism.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_isExactLagrangianMap_comp_iff_of_mem_compactHamiltonianGroup)}`exists_forall_isExactLagrangianMap_comp_iff_of_mem_compactHamiltonianGroup`:
  the same for compactly supported Hamiltonian diffeomorphisms, with a compactly supported $`g`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.exists_comp_of_mem_hamiltonianGroup)}`IsExactLagrangianMap.exists_comp_of_mem_hamiltonianGroup`:
  the Hamiltonian image of an exact Lagrangian map is exact Lagrangian.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_isExactLagrangianMap_timeSlice_comp_iff_of_hasHamiltonian)}`exists_forall_isExactLagrangianMap_timeSlice_comp_iff_of_hasHamiltonian`:
  along a Hamiltonian isotopy $`\varphi_t`, the images $`\varphi_t \circ f` of exact Lagrangian maps
  with primitive $`h` are exact Lagrangian maps with primitive $`h + g (\cdot, t) \circ f`, for one
  smooth $`g` on $`M \times [0, 1]`, given by
  $`g(x, t) = \int_0^t (\theta(X_u(\varphi_u(x))) - F(x, u)) \, du`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.exists_timeSlice_comp_of_hasHamiltonian)}`IsExactLagrangianMap.exists_timeSlice_comp_of_hasHamiltonian`:
  the primitives of the moving exact Lagrangian maps $`\varphi_t \circ f` can be chosen as one
  smooth function on $`N \times [0, 1]`.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Sections 9.2 and 10.2.
* Paul Seidel, _Fukaya categories and Picard–Lefschetz theory_, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 7a.
* Denis Auroux, _A beginner's introduction to Fukaya categories_, arXiv:1301.7056, Section 1.2.
-/

public section

noncomputable section

open Manifold Set
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {θ : SmoothForm I M ℝ 1}
  {φ : M ≃ₘ⟮I, I⟯ M}

/-- The common transport step: if {lean}`φ` is a Hamiltonian diffeomorphism of {lean}`σ` and
$`dg = \varphi^* \theta - \theta`, then $`\varphi \circ f` is an exact Lagrangian map with primitive
$`h + g \circ f` exactly when {lean}`f` is one with primitive {lean}`h`. -/
private theorem isExactLagrangianMap_comp_iff_of_mextDeriv_eq
    (hφ : φ ∈ SmoothForm.hamiltonianGroup σ) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hdg : mextDeriv (RoughForm.ofFunction I g) =
      ((SmoothForm.mpullback φ φ.contMDiff θ - θ : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1))
    {f : N → M} {h : N → ℝ} (hf : ContMDiff J I ∞ f) :
    hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h :=
  φ.isExactLagrangianMap_comp_iff (SmoothForm.mpullback_eq_of_mem_hamiltonianGroup hφ) hg
    (by rw [hdg, Submodule.coe_sub, SmoothForm.coe_mpullback, add_sub_cancel]) hf

/-- *Hamiltonian images of exact Lagrangian maps.* Let $`\sigma = -d\theta` and let {lean}`φ` be a
Hamiltonian diffeomorphism of {lean}`σ`. There is a smooth function $`g` on {lean}`M` such that, for
every smooth map $`f : N \to M`, the image $`\varphi \circ f` is an exact Lagrangian map with
primitive $`h + g \circ f` exactly when $`f` is an exact Lagrangian map with primitive $`h`. -/
theorem exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup
    (hθ : σ = -mextDerivₗ I 1 θ) (hφ : φ ∈ SmoothForm.hamiltonianGroup σ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ {f : N → M} {h : N → ℝ}, ContMDiff J I ∞ f →
      (hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h) := by
  obtain ⟨g, hg, hdg⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms I
    (SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup hθ hφ)
  exact ⟨g, hg, isExactLagrangianMap_comp_iff_of_mextDeriv_eq hφ hg hdg⟩

/-- *Compactly supported Hamiltonian images of exact Lagrangian maps.* Let $`\sigma = -d\theta` and
let {lean}`φ` be a compactly supported Hamiltonian diffeomorphism of {lean}`σ`. There is a smooth
compactly supported function $`g` on {lean}`M` such that, for every smooth map $`f : N \to M`, the
image $`\varphi \circ f` is an exact Lagrangian map with primitive $`h + g \circ f` exactly when
$`f` is an exact Lagrangian map with primitive $`h`. In particular the two primitives agree at every
point that $`f` maps outside the support of $`g`. -/
theorem exists_forall_isExactLagrangianMap_comp_iff_of_mem_compactHamiltonianGroup [R1Space M]
    (hθ : σ = -mextDerivₗ I 1 θ) (hφ : φ ∈ SmoothForm.compactHamiltonianGroup σ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      ∀ {f : N → M} {h : N → ℝ}, ContMDiff J I ∞ f →
        (hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h) := by
  obtain ⟨g, hg, hgc, hdg⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I
      (SmoothForm.mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup
        hθ hφ)
  exact ⟨g, hg, hgc, isExactLagrangianMap_comp_iff_of_mextDeriv_eq
    (SmoothForm.compactHamiltonianGroup_le_hamiltonianGroup hφ) hg hdg⟩

/-- *The Hamiltonian image of an exact Lagrangian map is exact Lagrangian.* If $`\sigma = -d\theta`,
{lean}`φ` is a Hamiltonian diffeomorphism of {lean}`σ` and the smooth map {lean}`f` is an exact
Lagrangian map with primitive {lean}`h`, then $`\varphi \circ f` is an exact Lagrangian map with
primitive $`h + g \circ f` for a smooth function $`g` on {lean}`M`. A choice of $`g` that works for
every {lean}`f` at once is given by
{name}`exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup`. -/
theorem IsExactLagrangianMap.exists_comp_of_mem_hamiltonianGroup {f : N → M} {h : N → ℝ}
    (hL : hσ.IsExactLagrangianMap J θ f h) (hf : ContMDiff J I ∞ f) (hθ : σ = -mextDerivₗ I 1 θ)
    (hφ : φ ∈ SmoothForm.hamiltonianGroup σ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) := by
  obtain ⟨g, hg, hφf⟩ :=
    exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup (N := N) (J := J)
      (hσ := hσ) hθ hφ
  exact ⟨g, hg, (hφf hf).2 hL⟩

/-! ### Hamiltonian isotopies of exact Lagrangian maps -/

section Isotopy

variable {Φ : Diffeotopy I ∞ M} {F : M × unitInterval → ℝ}

/-- *Hamiltonian isotopies of exact Lagrangian maps, at every time.* Let $`\sigma = -d\theta` and
let the diffeotopy $`\varphi_t` have a Hamiltonian {lean}`F` for {lean}`σ`, read along the motion.
There is a smooth function $`g` on the cylinder $`M \times [0, 1]` such that, for every time $`t`
and every smooth map $`f : N \to M`, the image $`\varphi_t \circ f` is an exact Lagrangian map with
primitive $`h + g (\cdot, t) \circ f` exactly when $`f` is an exact Lagrangian map with primitive
$`h`. The function $`g` vanishes at time $`0`, and at every time over each point which no
$`\varphi_t` moves and at which {lean}`F` vanishes at every time. It is
$`g(x, t) = \int_0^t (\theta(X_u(\varphi_u(x))) - F(x, u)) \, du` for the velocity field $`X_u` of
the isotopy. -/
theorem exists_forall_isExactLagrangianMap_timeSlice_comp_iff_of_hasHamiltonian
    (hθ : σ = -mextDerivₗ I 1 θ) (hΦ : Φ.HasHamiltonian σ F) :
    ∃ g : M × unitInterval → ℝ, ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ g ∧ (∀ x, g (x, 0) = 0) ∧
      (∀ x, (∀ t, Φ (t, x) = x) → (∀ t, F (x, t) = 0) → ∀ t, g (x, t) = 0) ∧
      (∀ t {f : N → M} {h : N → ℝ}, ContMDiff J I ∞ f →
        (hσ.IsExactLagrangianMap J θ (Φ.timeSlice t ∘ f) (h + (fun x ↦ g (x, t)) ∘ f) ↔
          hσ.IsExactLagrangianMap J θ f h)) ∧
      ∀ x (t : unitInterval), g (x, t) =
        ∫ u in (0 : ℝ)..t, (θ.val (Φ (projIcc 0 1 zero_le_one u, x))
            (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x))) -
          F (x, projIcc 0 1 zero_le_one u)) := by
  obtain ⟨g, hg0, hgfix, hg, hgint⟩ := hΦ.exists_mpullback_timeSlice_eq_add_mextDerivₗ hθ
  refine ⟨fun p ↦ g.val p 0, g.contMDiff_apply_zero, fun x ↦ by simp [hg0],
    fun x hx hFx t ↦ by simp [hgfix x hx hFx t], fun t f h hf ↦ ?_, hgint⟩
  set ψ := Φ.timeSlice t
  have hgt : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ g.val (x, t) 0 :=
    g.contMDiff_apply_zero.comp (contMDiff_id.prodMk contMDiff_const)
  -- The slice of `g` at time `t`, as a `0`-form on `M`, is the function `x ↦ g (x, t)`.
  have hslice : (SmoothForm.mpullback (fun x ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const)
      g).val = RoughForm.ofFunction I fun x ↦ g.val (x, t) 0 := by
    rw [SmoothForm.coe_mpullback]
    nth_rw 1 [RoughForm.eq_ofFunction g.val]
    rw [mpullback_ofFunction]
    rfl
  have hψθ : mpullback I I ψ θ.val =
      θ.val + mextDeriv (RoughForm.ofFunction I fun x ↦ g.val (x, t) 0) := by
    rw [← SmoothForm.coe_mpullback ψ ψ.contMDiff, hg t, Submodule.coe_add, mextDerivₗ_apply,
      hslice]
  -- `φ_t` changes `θ` by an exact form, so it preserves `σ = -dθ`.
  have hψσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ := by
    have hdd : mextDerivₗ I 1 (mextDerivₗ I 0
        (SmoothForm.mpullback (fun x ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const) g)) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) _
    have hdθ := congrArg (mextDerivₗ I 1) (hg t)
    rw [SmoothForm.mextDerivₗ_mpullback, map_add, hdd, add_zero] at hdθ
    rw [hθ, map_neg, hdθ]
  exact ψ.isExactLagrangianMap_comp_iff hψσ hgt hψθ hf

/-- *Moving primitives along a Hamiltonian isotopy.* Let $`\sigma = -d\theta`, let the diffeotopy
$`\varphi_t` have a Hamiltonian {lean}`F` for {lean}`σ`, read along the motion, and let the smooth
map {lean}`f` be an exact Lagrangian map with primitive {lean}`h`. Then there is a smooth function
$`k` on $`N \times [0, 1]` with $`k (\cdot, 0) = h` such that every $`\varphi_t \circ f` is an exact
Lagrangian map with primitive $`k (\cdot, t)`. It can be chosen equal to {lean}`h` at every time
over each point $`y` such that no $`\varphi_t` moves $`f(y)` and {lean}`F` vanishes at $`f(y)` at
every time, and given by
$`k(y, t) = h(y) + \int_0^t (\theta(X_u(\varphi_u(f(y)))) - F(f(y), u)) \, du` for the velocity
field $`X_u` of the isotopy. -/
theorem IsExactLagrangianMap.exists_timeSlice_comp_of_hasHamiltonian {f : N → M} {h : N → ℝ}
    (hL : hσ.IsExactLagrangianMap J θ f h) (hf : ContMDiff J I ∞ f) (hθ : σ = -mextDerivₗ I 1 θ)
    (hΦ : Φ.HasHamiltonian σ F) :
    ∃ k : N × unitInterval → ℝ, ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ k ∧ (∀ y, k (y, 0) = h y) ∧
      (∀ y, (∀ t, Φ (t, f y) = f y) → (∀ t, F (f y, t) = 0) → ∀ t, k (y, t) = h y) ∧
      (∀ t, hσ.IsExactLagrangianMap J θ (Φ.timeSlice t ∘ f) fun y ↦ k (y, t)) ∧
      ∀ y (t : unitInterval), k (y, t) = h y +
        ∫ u in (0 : ℝ)..t, (θ.val (Φ (projIcc 0 1 zero_le_one u, f y))
            (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, f y))) -
          F (f y, projIcc 0 1 zero_le_one u)) := by
  obtain ⟨g, hg, hg0, hgfix, hΦf, hgint⟩ :=
    exists_forall_isExactLagrangianMap_timeSlice_comp_iff_of_hasHamiltonian (N := N) (J := J)
      (hσ := hσ) hθ hΦ
  refine ⟨fun p ↦ h p.1 + g (f p.1, p.2),
    (hL.contMDiff_primitive.comp contMDiff_fst).add
      (hg.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd)),
    fun y ↦ by simp [hg0], fun y hy hFy t ↦ by simp [hgfix _ hy hFy t],
    fun t ↦ (hΦf t hf).2 hL, fun y t ↦ congrArg (h y + ·) (hgint (f y) t)⟩

end Isotopy

end IsNondegenerate

end SmoothTwoForm

end TauCeti
