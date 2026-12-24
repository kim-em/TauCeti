/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.ActionAngle
import scripts.DocRoles

set_option doc.verso true

/-!
# A regular Lagrangian torus fibration with a Lagrangian section is its model $`T\cdot B/\Lambda`

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` and let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda_b \subseteq T^*_b B`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice)}`IsLagrangianTorusFibration.periodLattice`).
Suppose that the period lattice is spanned at every point by a global frame
$`\alpha_1, \ldots, \alpha_n` of one-forms on $`B`:

$`\Lambda_b = \mathbb{Z} \alpha_1(b) + \cdots + \mathbb{Z} \alpha_n(b)` for every $`b \in B`.

Then the quotient $`T\cdot B/\Lambda` ({name}`TauCeti.CotangentBundle.LatticeQuotient` applied to α
and hα) is defined, and this file identifies $`M` with it. Every smooth section $`s` of $`\pi` has a
section map $`\Phi_s : T\cdot B \to M`, $`\Phi_s(\xi) = (-\xi) \cdot s(b)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap)}`IsLagrangianTorusFibration.sectionMap`),
whose fibres are exactly the cosets of $`\Lambda`. So it descends to a diffeomorphism over $`B` from
the torus bundle of the lattices spanned by $`\alpha`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.torusBundleSectionDiffeomorph)}`IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`),
and composing with the comparison diffeomorphism of that torus bundle with $`T\cdot B/\Lambda`
({name}`TauCeti.CotangentBundle.LatticeQuotient.diffeomorphTorusBundle`) gives a diffeomorphism
$`T\cdot B/\Lambda \simeq M` over $`B`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionDiffeomorph)}`IsLagrangianTorusFibration.sectionDiffeomorph`).

The translations of $`T\cdot B` by the forms $`\alpha_i` preserve $`\Phi_s`, hence the pullback
$`\Phi_s^* \sigma = \omega + \pi^* (s^* \sigma)`, and so they preserve the canonical form
$`\omega = -d\lambda`. A translation by a one-form preserves $`\omega` exactly when the form is
closed, so *the frame $`\alpha` is closed*
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isClosed_of_periodLattice_eq)}`IsLagrangianTorusFibration.isClosed_of_periodLattice_eq`),
and $`T\cdot B/\Lambda` carries the symplectic form descended from $`\omega`
({name}`TauCeti.CotangentBundle.LatticeQuotient.symplecticForm`). The diffeomorphism pulls $`\sigma`
back to that form plus $`\pi^* (s^* \sigma)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mpullback_sectionDiffeomorph)}`IsLagrangianTorusFibration.mpullback_sectionDiffeomorph`).
Hence:

* *A Lagrangian section trivializes the fibration symplectically.* If $`s^* \sigma = 0`, the
  diffeomorphism $`T\cdot B/\Lambda \simeq M` over $`B` is a symplectomorphism
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mpullback_sectionDiffeomorph_eq_symplecticForm)}`IsLagrangianTorusFibration.mpullback_sectionDiffeomorph_eq_symplecticForm`).
  Conversely the zero section of $`T\cdot B/\Lambda` is Lagrangian, so $`\pi` has a smooth
  Lagrangian section exactly when there is a symplectomorphism $`T\cdot B/\Lambda \simeq M` over
  $`B`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_lagrangian_section_iff)}`IsLagrangianTorusFibration.exists_lagrangian_section_iff`).
  This is the comparison of a regular Lagrangian torus fibration with its model in the case of a
  globally framed period lattice.
* *Action–angle coordinates.* If moreover the frame is exact, $`\alpha_i = p \cdot da_i` for a
  smooth developing map $`a : B \to \mathbb{R}^n` and a period $`p > 0`, then composing the inverse
  of the diffeomorphism with the action–angle chart of $`T\cdot B/\Lambda`
  ({name}`TauCeti.CotangentBundle.LatticeQuotient.actionAngleChart`) gives a symplectic local
  diffeomorphism from $`M` into the cotangent bundle of the torus $`(\mathbb{R}/p\mathbb{Z})^n`
  whose actions are $`a \circ \pi` and which is injective on every fibre of $`\pi`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_actionAngle_of_lagrangian_section)}`IsLagrangianTorusFibration.exists_actionAngle_of_lagrangian_section`).
  It is injective exactly when $`a` is, and then its image is open, the covectors with actions in
  $`a(B)`, and on it $`\sigma = \sum_j d\theta_j \wedge dI_j`. This is the sufficiency half of
  Duistermaat's criterion for action–angle coordinates: trivial monodromy and exact period forms,
  together with a Lagrangian section, and for global coordinates into $`T\cdot T^n` an injective
  developing map.

## Main definitions

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionDiffeomorph)}`IsLagrangianTorusFibration.sectionDiffeomorph`:
  for a smooth section, the diffeomorphism $`T\cdot B/\Lambda \simeq M` induced by its section map.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionDiffeomorph_mk)}`IsLagrangianTorusFibration.sectionDiffeomorph_mk`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.proj_sectionDiffeomorph)}`IsLagrangianTorusFibration.proj_sectionDiffeomorph`:
  the diffeomorphism lifts the section map and lies over $`B`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isClosed_of_periodLattice_eq)}`IsLagrangianTorusFibration.isClosed_of_periodLattice_eq`:
  a frame spanning the period lattice of a fibration with a smooth section consists of closed
  one-forms.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mpullback_sectionDiffeomorph)}`IsLagrangianTorusFibration.mpullback_sectionDiffeomorph`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mpullback_sectionDiffeomorph_eq_symplecticForm)}`IsLagrangianTorusFibration.mpullback_sectionDiffeomorph_eq_symplecticForm`:
  the diffeomorphism pulls $`\sigma` back to the model form plus $`\pi^* (s^* \sigma)`, and to the
  model form for a Lagrangian section.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_lagrangian_section_iff)}`IsLagrangianTorusFibration.exists_lagrangian_section_iff`:
  $`\pi` has a smooth Lagrangian section exactly when it is symplectomorphic over $`B` to its model
  $`T\cdot B/\Lambda`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_actionAngle_of_lagrangian_section)}`IsLagrangianTorusFibration.exists_actionAngle_of_lagrangian_section`:
  action–angle coordinates from a Lagrangian section and an exact frame, global when the developing
  map is injective.

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Sections 1 and 2 (the identification of a fibration with a Lagrangian section with
  $`T\cdot B / \Lambda`, and the obstructions to global action–angle coordinates).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle CotangentBundle.LatticeQuotient

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  {ι : Type*} [Fintype ι] {α : ι → SmoothForm J B ℝ 1}

variable (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) {s : B → M}
  (hs : ∀ b, π (s b) = b)
  (hα : IsLocalFrameOn J (F →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ)
  (hΛ : ∀ b, h.periodLattice hσc b =
    AddSubgroup.closure (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ)))

/-! ### The diffeomorphism $`T\cdot B/\Lambda \simeq M` of a section -/

omit [Fintype ι] in
include hΛ in
/-- Each covector $`\alpha i b` of the frame is a period. -/
theorem degreeOneEquiv_mem_periodLattice (i : ι) (b : B) :
    (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ) ∈ h.periodLattice hσc b := by
  rw [hΛ]
  exact AddSubgroup.subset_closure ⟨i, rfl⟩

variable [BoundarylessManifold J B]

include hΛ in
/-- *The diffeomorphism $`T\cdot B/\Lambda \simeq M` defined by a smooth section* {lean}`s` of a
regular Lagrangian torus fibration whose period lattice is spanned by the frame {lean}`α`: the class
of a covector $`\xi` at $`b` goes to $`(-\xi) \cdot s(b)`. It is the comparison diffeomorphism of
$`T\cdot B/\Lambda` with the torus bundle of the lattices spanned by {lean}`α`
({name}`TauCeti.CotangentBundle.LatticeQuotient.diffeomorphTorusBundle`), followed by the
diffeomorphism of that torus bundle with {lean}`M` defined by {lean}`s`
({name}`IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`). It lies over {lean}`B`
({forward}`proj_sectionDiffeomorph`). -/
def sectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    LatticeQuotient α hα ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M :=
  (diffeomorphTorusBundle hα).trans
    (h.torusBundleSectionDiffeomorph hσc (isSmoothLatticeFamily_closure_range hα)
      (fun b ↦ Eq.symm (hΛ b)) hs hsm)

/-- The diffeomorphism defined by a smooth section sends the class of a covector to the image of
that covector under the section map. -/
@[simp]
theorem sectionDiffeomorph_mk (hsm : ContMDiff J I ∞ s) (z : CotangentBundle J B) :
    h.sectionDiffeomorph hσc hs hα hΛ hsm (LatticeQuotient.mk hα z) = h.sectionMap hσc hs z := by
  simp [sectionDiffeomorph]

/-- *The diffeomorphism defined by a smooth section lies over the base.* -/
theorem proj_sectionDiffeomorph (hsm : ContMDiff J I ∞ s) (z : LatticeQuotient α hα) :
    π (h.sectionDiffeomorph hσc hs hα hΛ hsm z) = LatticeQuotient.proj hα z := by
  simp [sectionDiffeomorph, h.proj_torusBundleSectionMap hσc]

/-! ### The frame is closed, and the pullback of the symplectic form -/

omit [Fintype ι] in
include hs hΛ in
/-- *A frame spanning the period lattice is closed.* If the period lattice of a regular Lagrangian
torus fibration with a smooth section is spanned at every point by the frame {lean}`α`, then every
{lean}`α i` is a closed one-form. Translation of $`T\cdot B` by {lean}`α i` preserves the section
map, which pulls {lean}`σ` back to $`\omega + \pi^* (s^* \sigma)`; it preserves
$`\pi^* (s^* \sigma)` as it lies over {lean}`B`, so it preserves the canonical form $`\omega`, which
happens exactly when {lean}`α i` is closed. -/
theorem isClosed_of_periodLattice_eq (hsm : ContMDiff J I ∞ s) (i : ι) : (α i).IsClosed := by
  set T := vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (α i))
    (SmoothForm.degreeOneEquiv (α i)).contMDiff
  have hT : h.sectionMap hσc hs ∘ T = h.sectionMap hσc hs := by
    funext ⟨b, ξ⟩
    rw [comp_apply, vectorBundleTranslateDiffeomorph_apply]
    exact h.sectionMap_mk_add_of_mem hσc hs b ξ _ (h.degreeOneEquiv_mem_periodLattice hσc hΛ i b)
  have hproj : (TotalSpace.proj : CotangentBundle J B → B) ∘ T = TotalSpace.proj :=
    funext fun _ ↦ by rw [comp_apply, vectorBundleTranslateDiffeomorph_apply]
  have hpull := congrArg (SmoothForm.mpullback T T.contMDiff)
    (h.mpullback_sectionMap hσc hs hsm)
  rw [SmoothForm.mpullback_mpullback, map_add, SmoothForm.mpullback_mpullback] at hpull
  simp only [hT, hproj, h.mpullback_sectionMap hσc hs hsm, add_left_inj] at hpull
  exact (mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff (α i)).1 hpull.symm

/-- *The pullback of the symplectic form along the diffeomorphism of a smooth section* is the
symplectic form of $`T\cdot B/\Lambda` plus the pullback of $`s^* \sigma` along the projection
$`T\cdot B/\Lambda \to B`. -/
theorem mpullback_sectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    SmoothForm.mpullback (h.sectionDiffeomorph hσc hs hα hΛ hsm)
        (h.sectionDiffeomorph hσc hs hα hΛ hsm).contMDiff σ =
      LatticeQuotient.symplecticForm hα (h.isClosed_of_periodLattice_eq hσc hs hΛ hsm) +
        SmoothForm.mpullback (LatticeQuotient.proj hα) (LatticeQuotient.contMDiff_proj hα)
          (SmoothForm.mpullback s hsm σ) := by
  have hclosed := h.isClosed_of_periodLattice_eq hσc hs hΛ hsm
  rw [sectionDiffeomorph, SmoothForm.mpullback_trans,
    h.mpullback_torusBundleSectionDiffeomorph hσc (isSmoothLatticeFamily_closure_range hα) _ hs
      (isClosedLatticeFamily_closure_range hα hclosed),
    map_add, mpullback_diffeomorphTorusBundle_symplecticForm _ hclosed,
    SmoothForm.mpullback_mpullback]
  congr 1
  exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ by simp) _

/-- *A Lagrangian section identifies the fibration with its model.* If {lean}`s` is a smooth
Lagrangian section, $`s^* \sigma = 0`, the diffeomorphism $`T\cdot B/\Lambda \simeq M` it defines
over {lean}`B` pulls {lean}`σ` back to the symplectic form of $`T\cdot B/\Lambda` descended from the
canonical form $`\omega = -d\lambda`. -/
theorem mpullback_sectionDiffeomorph_eq_symplecticForm (hsm : ContMDiff J I ∞ s)
    (hsσ : SmoothForm.mpullback s hsm σ = 0) :
    SmoothForm.mpullback (h.sectionDiffeomorph hσc hs hα hΛ hsm)
        (h.sectionDiffeomorph hσc hs hα hΛ hsm).contMDiff σ =
      LatticeQuotient.symplecticForm hα (h.isClosed_of_periodLattice_eq hσc hs hΛ hsm) := by
  rw [mpullback_sectionDiffeomorph, hsσ, map_zero, add_zero]

include hΛ in
/-- *Lagrangian sections and the model $`T\cdot B/\Lambda`.* For a regular Lagrangian torus
fibration whose period lattice is spanned at every point by a closed frame {lean}`α`, the projection
{lean}`π` has a smooth Lagrangian section exactly when there is a diffeomorphism
$`T\cdot B/\Lambda \simeq M` over {lean}`B` pulling {lean}`σ` back to the symplectic form of
$`T\cdot B/\Lambda`. Closedness of {lean}`α` is automatic as soon as {lean}`π` has a smooth section
({name}`isClosed_of_periodLattice_eq`). -/
theorem exists_lagrangian_section_iff (hclosed : ∀ i, (α i).IsClosed) :
    (∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0) ↔
      ∃ Ψ : LatticeQuotient α hα ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ z, π (Ψ z) = LatticeQuotient.proj hα z) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ = LatticeQuotient.symplecticForm hα hclosed := by
  have hc := isClosedLatticeFamily_closure_range hα hclosed
  rw [h.exists_lagrangian_section_iff_torusBundle hσc (isSmoothLatticeFamily_closure_range hα)
    (fun b ↦ Eq.symm (hΛ b)) hc]
  -- Transport along the comparison diffeomorphism with the torus bundle of the lattices.
  constructor
  · rintro ⟨Ψ, hΨπ, hΨσ⟩
    refine ⟨(diffeomorphTorusBundle hα).trans Ψ, fun z ↦ ?_, ?_⟩
    · simp [hΨπ]
    · rw [SmoothForm.mpullback_trans, hΨσ, mpullback_diffeomorphTorusBundle_symplecticForm]
  · rintro ⟨Ψ, hΨπ, hΨσ⟩
    refine ⟨(diffeomorphTorusBundle hα).symm.trans Ψ, fun y ↦ ?_, ?_⟩
    · simp [hΨπ]
    · rw [SmoothForm.mpullback_trans, hΨσ]
      exact SmoothForm.mpullback_symm_eq_of_mpullback_eq
        (mpullback_diffeomorphTorusBundle_symplecticForm hα hclosed)

/-! ### Global action–angle coordinates -/

variable [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}

include hs hα hΛ in
/-- *Action–angle coordinates from a Lagrangian section.* Let the period lattice of a regular
Lagrangian torus fibration be spanned at every point by the exact frame $`\alpha_i = p \cdot da_i`
of a smooth developing map $`a : B \to \mathbb{R}^{\iota}`, and let {lean}`π` have a smooth
Lagrangian section {lean}`s`. Then there is a local diffeomorphism $`\Phi` from {lean}`M` into the
cotangent bundle of the torus {lean}`ι → AddCircle p` which pulls the canonical form back to
{lean}`σ`, whose actions are $`a \circ \pi`, which is injective on every fibre of {lean}`π`, and
whose image is the set of covectors with actions in $`a(B)`. It is injective exactly when {lean}`a`
is; then $`\Phi` is a symplectomorphism of {lean}`M` onto this open set of covectors, on which
$`\sigma = \sum_j d\theta_j \wedge dI_j` and {lean}`π` reads $`I = a`. The map is the inverse of
{name}`sectionDiffeomorph` followed by the action–angle chart of $`T\cdot B/\Lambda`. -/
theorem exists_actionAngle_of_lagrangian_section (hsm : ContMDiff J I ∞ s)
    (hsσ : SmoothForm.mpullback s hsm σ = 0) (ha : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ a)
    (hαa : ∀ i x v, SmoothForm.degreeOneEquiv (α i) x v = p * mfderiv J 𝓘(ℝ, ι → ℝ) a x v i) :
    ∃ (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b, InjOn Φ (π ⁻¹' {b})) ∧ (Injective Φ ↔ Injective a) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        (∀ y, torusActions p (Φ y) = a (π y)) ∧
        range Φ = {z | torusActions p z ∈ range a} := by
  set Ψ := h.sectionDiffeomorph hσc hs hα hΛ hsm
  have hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
      𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ (actionAngleChart hα p a ∘ Ψ.symm) := fun y ↦
    IsLocalDiffeomorphAt.comp (hf := Ψ.symm.isLocalDiffeomorph y)
      (hg := isLocalDiffeomorph_actionAngleChart hα ha hαa _)
  -- `Ψ⁻¹` maps the fibre of `π` over `b` into the fibre of `T*B/Λ` over `b`.
  have hΨπ (y : M) : LatticeQuotient.proj hα (Ψ.symm y) = π y := by
    rw [← h.proj_sectionDiffeomorph hσc hs hα hΛ hsm, Diffeomorph.apply_symm_apply]
  refine ⟨actionAngleChart hα p a ∘ Ψ.symm, hΦ, fun b y hy y' hy' hyy' ↦ ?_,
    ((Injective.of_comp_iff' _ Ψ.symm.bijective).trans (actionAngleChart_injective_iff hα)), ?_,
    fun y ↦ ?_, ?_⟩
  · exact Ψ.symm.injective
      (injOn_actionAngleChart hα b ((hΨπ y).trans hy) ((hΨπ y').trans hy') hyy')
  · rw [← SmoothForm.mpullback_mpullback _ _ Ψ.symm.contMDiff
      (contMDiff_actionAngleChart hα ha hαa), mpullback_actionAngleChart_symplecticForm hα ha hαa]
    exact SmoothForm.mpullback_symm_eq_of_mpullback_eq
      (h.mpullback_sectionDiffeomorph_eq_symplecticForm hσc hs hα hΛ hsm hsσ)
  · rw [comp_apply, torusActions_actionAngleChart, hΨπ]
  · exact (Ψ.symm.surjective.range_comp _).trans (range_actionAngleChart hα)

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
