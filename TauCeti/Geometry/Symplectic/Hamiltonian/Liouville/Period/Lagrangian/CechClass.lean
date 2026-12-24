/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Torsor
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
import TauCeti.Topology.Sets.OpenCover
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrangian class of a regular Lagrangian torus fibration in $`H^1(B; Z^1/\Lambda)`

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M`, let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda_b \subseteq T^*_b B`, and let $`Z^1/\Lambda` be the sheaf of closed one-forms on $`B`
modulo $`\Lambda` ({name}`TauCeti.closedFormModPresheaf`). Local Lagrangian sections $`s(i)` of
$`\pi` over the members of an open cover $`(U(i))` of $`B` have a torsor cocycle
$`t_{ij} = s(j) -_{v} s(i)`, a Čech one-cocycle with values in $`Z^1/\Lambda`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.torsorCocycle)}`IsLagrangianTorusFibration.torsorCocycle`),
whose class in the Čech cohomology of the cover does not depend on the sections. This file shows
that its image in the Čech cohomology $`H^1(B; Z^1/\Lambda)` of $`B`, the colimit over all open
covers, does not depend on the cover either. This image is Duistermaat's *Lagrangian class* of
$`\pi`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass)}`IsLagrangianTorusFibration.lagrangianClass`).
No global section of $`\pi` is assumed.

* *Refinement.* Restricted along a refinement $`V \to U` of covers, the torsor cocycle of the
  sections $`s(i)` is the torsor cocycle of the restricted sections
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.cocyclesMap₁_torsorCocycle)}`IsLagrangianTorusFibration.cocyclesMap₁_torsorCocycle`).
  Two open covers carrying local Lagrangian sections have the common refinement by their pairwise
  intersections, on which the two restricted torsor cocycles have the same class. So every open
  cover with local Lagrangian sections, and every choice of these sections, computes the Lagrangian
  class
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle)}`IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle`).
  Such covers exist, since local Lagrangian sections exist near every point of $`B`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero)}`IsLagrangianTorusFibration.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero`).
* *Vanishing.* Since $`Z^1/\Lambda` is a sheaf ({name}`TauCeti.formModPresheaf.isSheaf`), the map
  from the Čech cohomology of a cover to $`H^1(B; Z^1/\Lambda)` is injective, so the Lagrangian
  class vanishes exactly when the torsor cocycle on one, or any, cover with local Lagrangian
  sections is a coboundary
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_zero_iff)}`IsLagrangianTorusFibration.lagrangianClass_eq_zero_iff`).
  Hence it vanishes exactly when $`\pi` has a smooth Lagrangian section
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero`),
  and exactly when $`\pi` is symplectomorphic over $`B` to its model, the period torus bundle
  $`T\cdot B/\Lambda`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero`).
* *Fibrations with a section.* When $`\pi` has a smooth section $`s_0`, the Lagrangian class is the
  class $`[s_0^* \sigma]_{\Lambda}` of the closed two-form $`s_0^* \sigma` in $`H^1(B; Z^1/\Lambda)`
  ({name}`TauCeti.primitiveCechClass`), with no sign
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass)}`IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass`):
  for local primitives $`\alpha i` of $`s_0^* \sigma`, the sections $`\Phi_{s_0} \circ \alpha i` are
  Lagrangian and their torsor cocycle is the primitive cocycle $`[\alpha j - \alpha i]` of
  $`s_0^* \sigma`. In particular $`[s_0^* \sigma]_{\Lambda}` does not depend on the section $`s_0`.
  On a σ-compact base, the Lagrangian class is therefore the image of the de Rham class of
  $`s_0^* \sigma` under the Čech–de Rham isomorphism $`H^2_{\mathrm{dR}}(B) \cong H^1(B; Z^1)`
  followed by the map induced by $`Z^1 \to Z^1/\Lambda`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_cechCohomology_map_deRhamCohomologyTwoEquivCech)}`IsLagrangianTorusFibration.lagrangianClass_eq_cechCohomology_map_deRhamCohomologyTwoEquivCech`).
* *Sections with a prescribed pullback.* Conversely, for a closed two-form $`\eta`, $`\pi` has a
  smooth section $`s_0` with $`s_0^* \sigma = \eta` exactly when the Lagrangian class is
  $`[\eta]_{\Lambda}`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass)}`IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass`).
  On a common refinement the torsor cocycle and the primitive cocycle of $`\eta` then differ by a
  coboundary, which glues local sections pulling $`\sigma` back to $`\eta`. Over a σ-compact base,
  where every class of $`H^1(B; Z^1)` is the class of a closed two-form, $`\pi` therefore has a
  smooth section exactly when its Lagrangian class lies in the image of
  $`H^1(B; Z^1) \to H^1(B; Z^1/\Lambda)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass)}`IsLagrangianTorusFibration.exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass`).

The relation of the Lagrangian class with the Chern class of $`\pi` through the connecting map
$`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)` is in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.ChernClass`.

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## Main definitions

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass)}`IsLagrangianTorusFibration.lagrangianClass`:
  the Lagrangian class of $`\pi` in $`H^1(B; Z^1/\Lambda)`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle)}`IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle`:
  every open cover with local Lagrangian sections computes the Lagrangian class.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_zero_iff)}`IsLagrangianTorusFibration.lagrangianClass_eq_zero_iff`:
  the class vanishes exactly when the torsor cocycle on a given cover is a coboundary.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_lagrangian_section_iff_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_lagrangian_section_iff_lagrangianClass_eq_zero`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero)}`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero`:
  the class vanishes exactly when $`\pi` has a smooth Lagrangian section, equivalently a smooth
  section $`s` with $`s^* \sigma = 0`, and exactly when $`\pi` is symplectomorphic over $`B` to
  $`T\cdot B/\Lambda`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass)}`IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass`:
  for a fibration with a smooth section $`s_0`, the class is $`[s_0^* \sigma]_{\Lambda}`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass_eq_cechCohomology_map_deRhamCohomologyTwoEquivCech)}`IsLagrangianTorusFibration.lagrangianClass_eq_cechCohomology_map_deRhamCohomologyTwoEquivCech`:
  for a fibration with a smooth section $`s_0` over a σ-compact base, the class is the image of the
  de Rham class of $`s_0^* \sigma` under
  $`H^2_{\mathrm{dR}}(B) \cong H^1(B; Z^1) \to H^1(B; Z^1/\Lambda)`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass)}`IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass`:
  for a closed two-form $`\eta`, $`\pi` has a smooth section pulling $`\sigma` back to $`\eta`
  exactly when the class is $`[\eta]_{\Lambda}`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass)}`IsLagrangianTorusFibration.exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass`:
  over a σ-compact base, $`\pi` has a smooth section exactly when the class comes from
  $`H^1(B; Z^1)`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class in $`H^1(B; Z^1/\Lambda)`).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the torsor cocycle of local
  Lagrangian sections).
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### Refining the torsor cocycle -/

section Refinement

variable {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {s : ι → B → M} (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

/-- *The torsor cocycle is natural under refinement*: restricted along a refinement {lean}`φ`, the
torsor cocycle of local Lagrangian sections $`s(i)` over the $`U(i)` is the torsor cocycle of the
sections $`s(\varphi(k))` over the members $`V(k)` of the refinement. -/
@[simp]
theorem cocyclesMap₁_torsorCocycle :
    Topology.CechOne.cocyclesMap₁ φ (h.torsorCocycle hσc hsm hs hL) =
      h.torsorCocycle hσc (fun k ↦ (hsm (φ.f k)).mono (leOfHom (φ.φ k)))
        (fun k b hb ↦ hs (φ.f k) b (leOfHom (φ.φ k) hb))
        (fun k b hb ↦ hL (φ.f k) b (leOfHom (φ.φ k) hb)) :=
  Subtype.ext <| funext fun _ ↦ funext fun _ ↦ formModPresheaf.ext fun _ ↦ by
    rw [Topology.CechOne.cocyclesMap₁_apply_coe, Topology.CechOne.cochainsMap₁_apply,
      formModPresheaf_map_apply, coe_torsorCocycle, coe_torsorCocycle, torsorCochain_apply,
      torsorCochain_apply]

end Refinement

/-! ### The Lagrangian class -/

section Class

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)

include h hσc in
/-- *Local Lagrangian sections over an open cover.* The base of a regular Lagrangian torus fibration
{lean}`π` has an open cover $`(U(b))`, indexed by its points, together with smooth sections $`s(b)`
of {lean}`π` over the $`U(b)` pulling {lean}`σ` back to zero. -/
theorem exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero :
    ∃ (U : B → Opens (TopCat.of B)) (s : B → B → M), IsOpenCover U ∧
      (∀ i, ContMDiffOn J I ∞ (s i) (U i)) ∧ (∀ i, ∀ b ∈ U i, π (s i b) = b) ∧
        ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
          SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0 := by
  choose W hW hbW s hsm hs hL using h.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  exact ⟨fun b ↦ ⟨W b, hW b⟩, s, IsOpenCover.of_forall_exists_mem fun b ↦ ⟨b, hbW b⟩, hsm, hs,
    hL⟩

/-- Two open covers with local Lagrangian sections give the same class in $`H^1(B; Z^1/\Lambda)`:
both restrict to the cover by the pairwise intersections, where the restricted torsor cocycles have
the same class. -/
private theorem toCechCohomology_toHomology_torsorCocycle_eq {κ : Type u}
    {V : κ → Opens (TopCat.of B)} (hU : IsOpenCover U) (hV : IsOpenCover V) {s' : κ → B → M}
    (hs'm : ∀ k, ContMDiffOn J I ∞ (s' k) (V k)) (hs' : ∀ k, ∀ b ∈ V k, π (s' k b) = b)
    (hL' : ∀ k, ∀ b ∈ V k, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' k b) (mfderiv J I (s' k) b v) (mfderiv J I (s' k) b w) = 0) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (closedFormModPresheaf J (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.torsorCocycle hσc hsm hs hL)) =
      (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 V hV).app
        (closedFormModPresheaf J (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ V (h.torsorCocycle hσc hs'm hs' hL')) :=
  Topology.CechOne.toCechCohomology_toHomology_eq_of_toHomology_inf_eq hU hV <| by
    rw [cocyclesMap₁_torsorCocycle, cocyclesMap₁_torsorCocycle, h.toHomology_torsorCocycle_eq hσc]

/-- *The Lagrangian class* of a regular Lagrangian torus fibration {lean}`π` in the Čech cohomology
$`H^1(B; Z^1/\Lambda)` of {lean}`B` with values in the sheaf of closed one-forms modulo the period
lattice: the image of the class of the torsor cocycle $`s(j) -_{v} s(i)` of local Lagrangian
sections $`s(i)` of {lean}`π` over an open cover of {lean}`B`. Every such cover and every choice of
the sections give this class
({forward}`IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle`). -/
def lagrangianClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (closedFormModPresheaf J (h.periodLatticeFamily hσc)) :=
  have hc := h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 _ hc.choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _ (h.torsorCocycle hσc hc.choose_spec.choose_spec.2.1
      hc.choose_spec.choose_spec.2.2.1 hc.choose_spec.choose_spec.2.2.2))

/-- *Every cover computes the Lagrangian class.* For local Lagrangian sections $`s(i)` of {lean}`π`
over the members of an open cover $`(U(i))` of {lean}`B`, the image of the class of their torsor
cocycle in $`H^1(B; Z^1/\Lambda)` is the Lagrangian class of {lean}`π`. -/
theorem toCechCohomology_toHomology_torsorCocycle (hU : IsOpenCover U) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (closedFormModPresheaf J (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.torsorCocycle hσc hsm hs hL)) =
      h.lagrangianClass hσc :=
  h.toCechCohomology_toHomology_torsorCocycle_eq hσc hsm hs hL hU _ _ _ _

/-- *The Lagrangian class vanishes exactly when the torsor cocycle is a coboundary*, on any open
cover carrying local Lagrangian sections: since $`Z^1/\Lambda` is a sheaf, the map from the Čech
cohomology of the cover to $`H^1(B; Z^1/\Lambda)` is injective. -/
theorem lagrangianClass_eq_zero_iff (hU : IsOpenCover U) :
    h.lagrangianClass hσc = 0 ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (h.torsorCocycle hσc hsm hs hL) = 0 := by
  rw [← h.toCechCohomology_toHomology_torsorCocycle hσc hsm hs hL hU,
    Topology.CechOne.toHomology_eq_zero_iff]
  exact Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    (closedFormModSheaf J _) hU _

/-- *The Lagrangian class is the obstruction to a Lagrangian section.* A regular Lagrangian torus
fibration {lean}`π` has a smooth Lagrangian section exactly when its Lagrangian class in
$`H^1(B; Z^1/\Lambda)` vanishes. No global section of {lean}`π` is assumed. -/
theorem exists_isLagrangianMap_iff_lagrangianClass_eq_zero :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      h.lagrangianClass hσc = 0 := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  rw [h.lagrangianClass_eq_zero_iff hσc hsm hs hL hU]
  exact h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc hsm hs hL hU.exists_mem

/-- *The Lagrangian class vanishes exactly when the fibration is its model $`T\cdot B/\Lambda`.* The
Lagrangian class of {lean}`π` in $`H^1(B; Z^1/\Lambda)` vanishes if and only if there is a
diffeomorphism $`T\cdot B/\Lambda \simeq M` over {lean}`B` from the period torus bundle pulling
{lean}`σ` back to the symplectic form of $`T\cdot B/\Lambda`. -/
theorem exists_periodTorusBundle_iff_lagrangianClass_eq_zero :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      h.lagrangianClass hσc = 0 := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  rw [h.lagrangianClass_eq_zero_iff hσc hsm hs hL hU]
  exact h.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero hσc hsm hs hL
    hU.exists_mem

/-- *The Lagrangian class is the obstruction to a section pulling {lean}`σ` back to zero.* A regular
Lagrangian torus fibration {lean}`π` has a smooth section $`s` with $`s^* \sigma = 0` exactly when
its Lagrangian class in $`H^1(B; Z^1/\Lambda)` vanishes: both conditions say that {lean}`π` is its
model $`T\cdot B/\Lambda`. -/
theorem exists_lagrangian_section_iff_lagrangianClass_eq_zero :
    (∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0) ↔
      h.lagrangianClass hσc = 0 :=
  (h.exists_lagrangian_section_iff_periodTorusBundle hσc).trans
    (h.exists_periodTorusBundle_iff_lagrangianClass_eq_zero hσc)

/-- *The Lagrangian class of a fibration with a section.* If {lean}`π` has a smooth section
{lean}`s₀`, its Lagrangian class is the class $`[s_0^* \sigma]_{\Lambda}` of the closed two-form
$`s_0^* \sigma` in $`H^1(B; Z^1/\Lambda)`: for local primitives $`\alpha i` of $`s_0^* \sigma`, the
torsor cocycle of the Lagrangian sections $`\Phi_{s_0} \circ \alpha i` is the primitive cocycle
$`[\alpha j - \alpha i]`. In particular $`[s_0^* \sigma]_{\Lambda}` does not depend on {lean}`s₀`.
-/
theorem lagrangianClass_eq_primitiveCechClass {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) :
    h.lagrangianClass hσc = primitiveCechClass (h.periodLatticeFamily hσc)
      (SmoothForm.mpullback s₀ hs₀m σ) (hσc.mpullback s₀ hs₀m) := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s₀ hs₀m)
  rw [← toCechCohomology_toHomology_primitiveCocycle _ hU hα,
    ← h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs₀ hs₀m hα,
    h.toCechCohomology_toHomology_torsorCocycle]

/-- *The Lagrangian class through the Čech–de Rham isomorphism.* If {lean}`π` has a smooth section
{lean}`s₀` and {lean}`B` is σ-compact, the Lagrangian class of {lean}`π` is the image of the de Rham
class of $`s_0^* \sigma` under the Čech–de Rham isomorphism
$`H^2_{\mathrm{dR}}(B) \cong H^1(B; Z^1)` ({name}`TauCeti.deRhamCohomologyTwoEquivCech`) followed by
the map $`H^1(B; Z^1) \to H^1(B; Z^1/\Lambda)` induced by $`Z^1 \to Z^1/\Lambda`. -/
theorem lagrangianClass_eq_cechCohomology_map_deRhamCohomologyTwoEquivCech [SigmaCompactSpace B]
    {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b) (hs₀m : ContMDiff J I ∞ s₀) :
    h.lagrangianClass hσc =
      (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (formModPresheafMap J (closedAtForms J 1) fun _ ↦ bot_le)
        (deRhamCohomologyTwoEquivCech J B (deRhamCohomology.mk J 2
          ⟨SmoothForm.mpullback s₀ hs₀m σ, (hσc.mpullback s₀ hs₀m).mem_closedForms⟩)) := by
  rw [deRhamCohomologyTwoEquivCech_apply, cechCohomology_map_primitiveCechClassHom,
    primitiveCechClassHom_mk, h.lagrangianClass_eq_primitiveCechClass hσc hs₀ hs₀m]

/-- *Sections with a prescribed pullback of {lean}`σ`.* For a closed two-form {lean}`η` on
{lean}`B`, {lean}`π` has a smooth section $`s_0` with $`s_0^* \sigma = \eta` exactly when the
Lagrangian class of {lean}`π` is the class $`[\eta]_{\Lambda}` of {lean}`η` in
$`H^1(B; Z^1/\Lambda)`. For $`\eta = 0` this says that the Lagrangian class is the obstruction to a
smooth Lagrangian section
({name}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero`). -/
theorem exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass {η : SmoothForm J B ℝ 2}
    (hη : η.IsClosed) :
    (∃ s₀ : B → M, ∃ hs₀m : ContMDiff J I ∞ s₀, (∀ b, π (s₀ b) = b) ∧
        SmoothForm.mpullback s₀ hs₀m σ = η) ↔
      h.lagrangianClass hσc = primitiveCechClass (h.periodLatticeFamily hσc) η hη := by
  refine ⟨fun ⟨s₀, hs₀m, hs₀, hs₀η⟩ ↦ ?_, fun hc ↦ ?_⟩
  · subst hs₀η
    exact h.lagrangianClass_eq_primitiveCechClass hσc hs₀ hs₀m
  -- On the cover by the intersections of neighbourhoods carrying local Lagrangian sections and
  -- local primitives of `η`, the torsor cocycle and the primitive cocycle have the same class in
  -- `H¹(B; Z¹/Λ)`, so, `Z¹/Λ` being a sheaf, their difference is a coboundary.
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  obtain ⟨U', α, hU', hα⟩ := exists_isOpenCover_primitive hη
  have hsmW (p : B × B) : ContMDiffOn J I ∞ (s p.1) (U p.1 ⊓ U' p.2) :=
    (hsm p.1).mono inf_le_left
  have hsW (p : B × B) : ∀ b ∈ U p.1 ⊓ U' p.2, π (s p.1 b) = b := fun b hb ↦ hs p.1 b hb.1
  have hLW (p : B × B) : ∀ b ∈ U p.1 ⊓ U' p.2, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s p.1 b) (mfderiv J I (s p.1) b v) (mfderiv J I (s p.1) b w) = 0 :=
    fun b hb ↦ hL p.1 b hb.1
  have hαW (p : B × B) : ∀ y ∈ U p.1 ⊓ U' p.2, (mextDerivₗ J 1 (α p.2)).val y = η.val y :=
    fun y hy ↦ hα p.2 y hy.2
  have hW := hU.inf hU'
  rw [← h.toCechCohomology_toHomology_torsorCocycle hσc hsmW hsW hLW hW,
    ← toCechCohomology_toHomology_primitiveCocycle _ hW hαW hη, ← sub_eq_zero, ← map_sub,
    ← map_sub] at hc
  obtain ⟨β, hβ⟩ := (Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    (closedFormModSheaf J _) hW _).1 hc
  refine (h.exists_mpullback_eq_iff_exists_d₀₁_eq_torsorCochain_sub_primitiveCochain hσc hsmW
    hsW hLW hW.exists_mem hαW).2 ⟨β, ?_⟩
  refine hβ.trans ?_
  rw [AddSubgroupClass.coe_sub, coe_torsorCocycle, coe_primitiveCocycle]

/-- *The Lagrangian class detects sections.* Over a σ-compact base, {lean}`π` has a smooth section
exactly when its Lagrangian class lies in the image of the map
$`H^1(B; Z^1) \to H^1(B; Z^1/\Lambda)` induced by $`Z^1 \to Z^1/\Lambda`. Every class of
$`H^1(B; Z^1)` is the class of a closed two-form $`\eta`
({name}`TauCeti.deRhamCohomologyTwoEquivCech`), and a section with $`s_0^* \sigma = \eta` is then
given by
{name}`IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass`. -/
theorem exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass [SigmaCompactSpace B] :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔
      ∃ c, (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
          (formModPresheafMap J (closedAtForms J 1)
            fun b ↦ (bot_le : ⊥ ≤ h.periodLatticeFamily hσc b)) c =
        h.lagrangianClass hσc := by
  refine ⟨fun ⟨s₀, hs₀m, hs₀⟩ ↦ ⟨_,
    (h.lagrangianClass_eq_cechCohomology_map_deRhamCohomologyTwoEquivCech hσc hs₀ hs₀m).symm⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (deRhamCohomologyTwoEquivCech J B).surjective c
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J 2 x
  rw [deRhamCohomologyTwoEquivCech_apply, cechCohomology_map_primitiveCechClassHom,
    primitiveCechClassHom_mk] at hc
  obtain ⟨s₀, hs₀m, hs₀, -⟩ :=
    (h.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass hσc _).2 hc.symm
  exact ⟨s₀, hs₀m, hs₀⟩

end Class

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
