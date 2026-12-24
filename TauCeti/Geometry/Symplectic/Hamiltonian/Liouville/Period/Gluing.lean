/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Lagrangian sections and the gluing criterion for a global one

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M`, let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda_b \subseteq T^*_b B`, and fix a smooth section $`s` of $`\pi`, with section map
$`\Phi_s : T\cdot B \to M`, $`\Phi_s(\xi) = (-\xi) \cdot s(b)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap)}`IsLagrangianTorusFibration.sectionMap`).
Duistermaat's Lagrangian class of $`\pi` is the obstruction to a global Lagrangian section. This
file describes it relative to $`s`, through local covector fields on $`B` and their differences
modulo $`\Lambda`.

Write $`\omega = -d\lambda` for the canonical symplectic form of $`T\cdot B`. A section $`a` of
$`T\cdot B \to B` over an open set $`U` moves $`s` to the section $`\Phi_s \circ a` of $`\pi` over
$`U`, and

$`(\Phi_s \circ a)^* \sigma = a^* \omega + s^* \sigma`

({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq)}`IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq`).
So $`\Phi_s \circ a` is Lagrangian at $`b` exactly when $`a^* \omega = -s^* \sigma` at $`b`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq)}`IsLagrangianTorusFibration.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq`).
For the graph of a one-form $`\alpha` this condition reads $`d\alpha = s^* \sigma`, since the graph
pulls $`\omega` back to $`-d\alpha`.

* *Local Lagrangian sections.* The form $`s^* \sigma` is closed, so by the Poincaré lemma
  ({name}`TauCeti.exists_mextDeriv_eq_nhds`) it has a smooth primitive $`\alpha` near every point
  $`b_0`, and the smooth section $`\Phi_s \circ \alpha` of $`\pi` is Lagrangian near $`b_0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero)}`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`).
* *Gluing.* Let $`(U_i)` be an open cover of $`B` and $`a_i` smooth sections of $`T\cdot B` over
  $`U_i` with $`a_i^* \omega = -s^* \sigma`, the local data of local Lagrangian sections
  $`\Phi_s \circ a_i`. Two such sections agree on $`U_i \cap U_j` exactly when $`a_i - a_j` takes
  values in $`\Lambda` there
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap_mk_eq_sectionMap_mk_iff)}`IsLagrangianTorusFibration.sectionMap_mk_eq_sectionMap_mk_iff`).
  If they do, the local sections $`\Phi_s \circ a_i` glue to a global smooth Lagrangian section of
  $`\pi`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice)}`IsLagrangianTorusFibration.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice`).
* *Conversely*, every smooth Lagrangian section $`s'` of $`\pi` arises in this way, from the local
  lifts of $`s'` through $`\Phi_s`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_forall_sub_mem_periodLattice_of_isLagrangianMap)}`IsLagrangianTorusFibration.exists_forall_sub_mem_periodLattice_of_isLagrangianMap`).

Hence $`\pi` has a smooth Lagrangian section if and only if the local primitives $`a_i` of
$`-s^* \sigma` can be chosen with differences $`a_i - a_j` in the period lattice
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice`),
that is, exactly when the local primitives can be chosen so that the cocycle of differences
$`a_i - a_j` modulo $`\Lambda` vanishes. Informally, in Duistermaat's terms this cocycle represents
the Lagrangian class of $`\pi` in the cohomology of the sheaf $`Z^1/\Lambda` of closed one-forms
modulo periods, written through the reference section $`s`, and a global Lagrangian section exists
exactly when it is a coboundary; that cohomological reading is motivation only and is not formalised
here. When $`s^* \sigma` is exact, $`s^* \sigma = d\alpha`, the single global primitive $`\alpha`
already gives the Lagrangian section $`\Phi_s \circ \alpha`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff)}`IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff`).

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero)}`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`:
  local Lagrangian sections exist near every point.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice)}`IsLagrangianTorusFibration.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice`:
  local lifts with differences in the period lattice glue to a smooth Lagrangian section.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_forall_sub_mem_periodLattice_of_isLagrangianMap)}`IsLagrangianTorusFibration.exists_forall_sub_mem_periodLattice_of_isLagrangianMap`:
  every smooth Lagrangian section has such local lifts.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice`:
  the gluing criterion for a global smooth Lagrangian section.

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (local Lagrangian sections, the sheaf of closed one-forms modulo the period
  lattice and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the Lagrangian class as
  the obstruction to a global Lagrangian section).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

namespace IsLagrangianTorusFibration

variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) {s : B → M}
  (hs : ∀ b, π (s b) = b)

/-! ### Local Lagrangian sections -/

/-- *Local Lagrangian sections exist.* Near every point {lean}`b₀` of {lean}`B` there is a smooth
one-form $`\alpha` on {lean}`B` such that the smooth section $`\Phi_s \circ \alpha` of {lean}`π`
({name}`sectionMapGraph`) pulls {lean}`σ` back to zero on a neighbourhood of {lean}`b₀`: by the
Poincaré lemma the closed form $`s^* \sigma` is $`d\alpha` near {lean}`b₀`. -/
theorem exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero (hsm : ContMDiff J I ∞ s)
    (b₀ : B) :
    ∃ α : SmoothForm J B ℝ 1, ∀ᶠ b in 𝓝 b₀, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (h.sectionMapGraph hσc hs α b)
        (mfderiv J I (h.sectionMapGraph hσc hs α) b v)
        (mfderiv J I (h.sectionMapGraph hσc hs α) b w) = 0 := by
  -- A smooth primitive `ψ` of the closed form `s^* σ` near `b₀`.
  obtain ⟨U, hU, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds (r := ⊤) le_top
    (SmoothForm.mpullback s hsm σ).isSmoothForm
    (Eventually.of_forall fun b ↦ congrFun ((SmoothForm.isClosed_def _).1 (hσc.mpullback s hsm)) b)
  let α : SmoothForm J B ℝ 1 := ⟨ψ, hψ.mem_smoothBundleForms⟩
  -- `dα = dψ = s^* σ` near `b₀`.
  refine ⟨α, Filter.mem_of_superset hU fun b hb v w ↦
    h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs hsm α ?_ v w⟩
  rw [mextDerivₗ_apply]
  exact hdψ b hb

/-! ### Gluing local lifts -/

/-- *Local lifts with differences in the period lattice glue to a Lagrangian section.* Let $`(U_i)`
be an open cover of {lean}`B` and let $`a_i` be covector fields on {lean}`B`, smooth on $`U_i`,
which pull the canonical symplectic form $`\omega` of $`T\cdot B` back to $`-s^* \sigma` on $`U_i`,
so that each $`\Phi_s \circ a_i` is a Lagrangian section of {lean}`π` over $`U_i`. If $`a_i - a_j`
takes values in the period lattice on every overlap $`U_i \cap U_j`, then there is a smooth
Lagrangian section $`s'` of {lean}`π` with $`s' = \Phi_s \circ a_i` on each $`U_i`. -/
theorem exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice
    (hsm : ContMDiff J I ∞ s) {ι : Type*} {U : ι → Set B}
    {a : ι → (b : B) → TangentSpace J b →L[ℝ] ℝ}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ b, ∃ i, b ∈ U i)
    (ha : ∀ i, ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) (U i))
    (hω : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B)
          (TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b))
          (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
            (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) b v)
          (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
            (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) b w) =
        -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w))
    (hΛ : ∀ i j, ∀ b ∈ U i ∩ U j, a i b - a j b ∈ h.periodLattice hσc b) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s' ∧
      ∀ i, ∀ b ∈ U i, s' b = h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) := by
  choose idx hidx using hcov
  set s' : B → M := fun b ↦ h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a (idx b) b))
  -- On overlaps the local sections `Φ_s ∘ a_i` agree, since the lifts differ by periods.
  have hs'eq : ∀ i, ∀ b ∈ U i, s' b = h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) :=
    fun i b hb ↦ (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b _ _).2 (hΛ _ i b ⟨hidx b, hb⟩)
  -- Near each `b`, `s'` is `Φ_s ∘ a_i` for the chosen index `i` of `b`.
  have hloc : ∀ b, h.sectionMap hσc hs ∘ (fun b' ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b' (a (idx b) b'))
      =ᶠ[𝓝 b] s' := fun b ↦
    Filter.mem_of_superset ((hU (idx b)).mem_nhds (hidx b)) fun b' hb' ↦ (hs'eq _ b' hb').symm
  have hsmooth : ContMDiff J I ∞ s' := fun b ↦
    (((h.contMDiff_sectionMap hσc hs hsm) _).comp b
      ((ha (idx b)).contMDiffAt ((hU (idx b)).mem_nhds (hidx b)))).congr_of_eventuallyEq
      (hloc b).symm
  have hsec : ∀ b, π (s' b) = b := fun b ↦ h.proj_sectionMap hσc hs _
  refine ⟨s', hsmooth, hsec, ?_, hs'eq⟩
  rw [h.isLagrangianMap_iff_isIsotropicMap hsec (hsmooth.mdifferentiable (by simp)),
    isIsotropicMap_iff]
  intro b
  exact (h.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq hσc hs hsm
    (((ha (idx b)).contMDiffAt ((hU (idx b)).mem_nhds (hidx b))).mdifferentiableAt (by simp))
    (Eventually.of_forall fun _ ↦ rfl) (hloc b)).2 (hω _ b (hidx b))

/-- *Every smooth Lagrangian section has local lifts with differences in the period lattice.* If
{lean}`s'` is a smooth Lagrangian section of {lean}`π`, then every point $`x` of {lean}`B` has an
open neighbourhood $`U(x)` and a covector field $`a(x)`, smooth on $`U(x)`, with
$`\Phi_s \circ a x = s'` on $`U(x)`; these lifts pull the canonical symplectic form $`\omega` of
$`T\cdot B` back to $`-s^* \sigma`, and on every overlap their difference takes values in the period
lattice. -/
theorem exists_forall_sub_mem_periodLattice_of_isLagrangianMap (hsm : ContMDiff J I ∞ s)
    {s' : B → M} (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b)
    (hL : hσ.IsLagrangianMap J s') :
    ∃ U : B → Set B, ∃ a : B → (b : B) → TangentSpace J b →L[ℝ] ℝ,
      (∀ x, IsOpen (U x) ∧ x ∈ U x) ∧
      (∀ x, ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) (U x)) ∧
      (∀ x, ∀ b ∈ U x, h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) = s' b) ∧
      (∀ x, ∀ b ∈ U x, ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B)
            (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b))
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
              (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b v)
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
              (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b w) =
          -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w)) ∧
      ∀ x y, ∀ b ∈ U x ∩ U y, a x b - a y b ∈ h.periodLattice hσc b := by
  choose U _ hUo hxU a ha hab using fun x : B ↦
    h.exists_contMDiffOn_sectionMap_eq hσc hs hsm isOpen_univ hs'm.contMDiffOn
      (fun b _ ↦ hs' b) (mem_univ x)
  -- On `U x` the lift `a x` is the covector field `b ↦ (a x b).snd` read at `b`.
  have hmk : ∀ x, ∀ b ∈ U x, a x b = TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b).snd :=
    fun x b hb ↦ TotalSpace.ext (hab x b hb).1 HEq.rfl
  have hloc : ∀ x, ∀ b ∈ U x,
      (fun b' ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b' (a x b').snd) =ᶠ[𝓝 b] a x := fun x b hb ↦
    Filter.mem_of_superset ((hUo x).mem_nhds hb) fun b' hb' ↦ (hmk x b' hb').symm
  have hsec : ∀ x, ∀ b ∈ U x,
      h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b).snd) = s' b := fun x b hb ↦ by
    rw [← hmk x b hb]
    exact (hab x b hb).2
  have hiso := (isIsotropicMap_iff (hσ := hσ)).1 hL.isIsotropicMap
  refine ⟨U, fun x b ↦ (a x b).snd, fun x ↦ ⟨hUo x, hxU x⟩,
    fun x ↦ (ha x).congr fun b hb ↦ (hmk x b hb).symm, hsec, fun x b hb ↦ ?_,
    fun x y b hb ↦ ?_⟩
  · exact (h.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq hσc hs hsm
      ((((ha x).contMDiffAt ((hUo x).mem_nhds hb)).congr_of_eventuallyEq (hloc x b hb)
        ).mdifferentiableAt (by simp))
      (Eventually.of_forall fun _ ↦ rfl)
      (Filter.mem_of_superset ((hUo x).mem_nhds hb) fun b' hb' ↦ hsec x b' hb')).1 (hiso b)
  · exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b _ _).1
      ((hsec x b hb.1).trans (hsec y b hb.2).symm)

include hs in
/-- *The gluing criterion for a global Lagrangian section.* Relative to a smooth section {lean}`s`,
the fibration {lean}`π` has a smooth Lagrangian section if and only if every point $`x` of {lean}`B`
has an open neighbourhood $`U(x)` with a covector field $`a(x)`, smooth on $`U(x)`, pulling the
canonical symplectic form $`\omega` of $`T\cdot B` back to $`-s^* \sigma` on $`U(x)`, such that on
every overlap $`U x \cap U y` the difference $`a(x) - a(y)` takes values in the period lattice. -/
theorem exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice
    (hsm : ContMDiff J I ∞ s) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ U : B → Set B, ∃ a : B → (b : B) → TangentSpace J b →L[ℝ] ℝ,
        (∀ x, IsOpen (U x) ∧ x ∈ U x) ∧
        (∀ x, ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
          (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) (U x)) ∧
        (∀ x, ∀ b ∈ U x, ∀ v w : TangentSpace J b,
          SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B)
              (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b))
              (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
                (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b v)
              (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
                (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b w) =
            -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w)) ∧
        ∀ x y, ∀ b ∈ U x ∩ U y, a x b - a y b ∈ h.periodLattice hσc b := by
  refine ⟨fun ⟨s', hs'm, hs', hL⟩ ↦ ?_, fun ⟨U, a, hU, ha, hω, hΛ⟩ ↦ ?_⟩
  · obtain ⟨U, a, hU, ha, -, hω, hΛ⟩ :=
      h.exists_forall_sub_mem_periodLattice_of_isLagrangianMap hσc hs hsm hs'm hs' hL
    exact ⟨U, a, hU, ha, hω, hΛ⟩
  · obtain ⟨s', hs'm, hs', hL, -⟩ :=
      h.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice hσc hs hsm
        (fun x ↦ (hU x).1) (fun b ↦ ⟨b, (hU b).2⟩) ha hω hΛ
    exact ⟨s', hs'm, hs', hL⟩

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
