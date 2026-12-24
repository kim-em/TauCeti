/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Localized
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.VerticalFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The period lattice of the torus bundle $`T\cdot B/\Lambda` of a lattice family

Let $`\Lambda_x \le T^*_x B` be a closed lattice family on a manifold $`B`
({name}`TauCeti.CotangentBundle.IsClosedLatticeFamily`): near every point, $`\Lambda` is the integer
span of a frame of one-forms which are closed there. No global frame is assumed, so $`\Lambda` may
have nontrivial monodromy. With the symplectic form descended from the canonical form of
$`T\cdot B`, the projection of the torus bundle $`T^*B/\Lambda`
({name}`TauCeti.CotangentBundle.TorusBundle`) to $`B` is a regular Lagrangian torus fibration
({name}`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`), so it has a period
lattice $`\Lambda'_b \subseteq T^*_b B` at every point
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice`). This file
proves that it is the lattice family the bundle was built from:

$`\Lambda'_b = \Lambda_b`

({forward}`TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`). So $`T\cdot B/\Lambda` is the
torus bundle of its own period lattice. This is the general form, without a global frame, of
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PeriodLattice")}`TauCeti.CotangentBundle.LatticeQuotient.periodLattice_eq_closure`.
Since a fibrewise symplectomorphism preserves period lattices
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_eq_of_comp_eq`),
distinct closed lattice families have torus bundles which are not symplectomorphic over $`B`
({forward}`TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq`).

The proof computes the action of $`T^*_b B` on the fibre over $`b`. On $`T\cdot B` the Hamiltonian
flow of $`g \circ \pi` translates each covector $`p` over $`x` to $`p - t dg_x`
({name}`TauCeti.CotangentBundle.flowOf_hamiltonianVectorField_comp_proj`). The quotient map
$`T\cdot B \to T\cdot B/\Lambda` is a local diffeomorphism pulling the descended form back to the
canonical one, so it carries these trajectories to trajectories of the Hamiltonian flow of
$`g \circ \operatorname{proj}` on $`T\cdot B/\Lambda`
({forward}`TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`). Hence a
covector $`\beta` at $`b` acts on the fibre by $`[b, p] \mapsto [b, p - \beta]`
({forward}`TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`), which fixes a point exactly
when $`\beta \in \Lambda_b` ({name}`TauCeti.CotangentBundle.TorusBundle.mk_mk_eq_mk_mk_iff`).

## Main results

* {forward}`TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`: the
  Hamiltonian flow of $`g \circ \operatorname{proj}` on $`T\cdot B/\Lambda` is
  $`[x, p] \mapsto [x, p - t dg_x]`.
* {forward}`TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`: a covector $`\beta` at $`b`
  acts on the fibre over $`b` by $`[b, p] \mapsto [b, p - \beta]`.
* {forward}`TauCeti.CotangentBundle.TorusBundle.mem_periodLattice_iff`,
  {forward}`TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`: the period lattice of
  $`T\cdot B/\Lambda \to B` at $`b` is $`\Lambda_b`.
* {forward}`TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq`: the torus bundles of two
  closed lattice families are symplectomorphic over $`B` exactly when the families are equal.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice $`\Lambda \subset T\cdot B` and the torus bundle
  $`T\cdot B/\Lambda`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

namespace TorusBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {B : Type*}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] {ι : Type*} [Finite ι]
  {Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hΛ : IsSmoothLatticeFamily ι Λ) (hc : IsClosedLatticeFamily ι Λ)

/-- *Hamiltonian flows of functions on the base of $`T\cdot B/\Lambda`.* For a $`C^2` function
{lean}`g` on {lean}`B`, the Hamiltonian flow of $`g \circ \operatorname{proj}` for the descended
symplectic form moves the class of a covector $`p` over $`x` to the class of $`p - t dg_x` at time
{lean}`t`. -/
theorem flowOf_hamiltonianVectorField_comp_proj_mk {g : B → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (t : ℝ) (z : CotangentBundle I B) :
    flowOf ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) t (mk hΛ z) =
      mk hΛ ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ := by
  have hσ := (isSymplectic_symplecticForm hΛ hc).isNondegenerate
  have hgπ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) 2 (g ∘ proj hΛ) :=
    hg.comp ((contMDiff_proj hΛ).of_le (by simp))
  -- The vertical line through `z` is a trajectory upstairs, and the quotient map carries it to a
  -- trajectory of the descended Hamiltonian vector field.
  have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj (M := B)
    ((hg z.proj).mdifferentiableAt (by simp)) z.snd
  rw [← congrArg (g ∘ ·) (proj_comp_mk hΛ)] at hγ
  have hγ' := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := B)).isNondegenerate
    |>.isMIntegralCurve_comp_hamiltonianVectorField hσ (contMDiff_mk hΛ)
      (mpullback_mk_symplecticForm hΛ hc)
    (fun s ↦ by
      obtain ⟨e, he⟩ := (isLocalDiffeomorph_mk hΛ).isInvertible_mfderiv (by simp)
        (⟨z.proj, z.snd - s • mvfderiv I g z.proj⟩ : CotangentBundle I B)
      rw [← he]
      exact e.surjective)
    (fun s ↦ ((hgπ _).mdifferentiableAt (by simp))) hγ
  have h := flowOf_eq_of_isMIntegralCurve
    ((isLagrangianTorusFibration_proj hΛ hc).contMDiff_hamiltonianVectorField_comp hg) hγ' t
  simpa using h

/-- *The action of $`T^*_b B` on a fibre of $`T\cdot B/\Lambda`.* A covector {lean}`β` at {lean}`b`
acts on the fibre of $`T\cdot B/\Lambda \to B` over {lean}`b` by $`[b, p] \mapsto [b, p - \beta]`:
this is the time-one map of the Hamiltonian flow of $`g \circ \operatorname{proj}` for any $`C^2`
function $`g` with $`dg_b = \beta`. -/
@[simp]
theorem coe_fiberAction_mk {b : B} (β p : E →L[ℝ] ℝ) (hp : mk hΛ ⟨b, p⟩ ∈ proj hΛ ⁻¹' {b}) :
    ((isLagrangianTorusFibration_proj hΛ hc).fiberAction
        (isSymplectic_symplecticForm hΛ hc).isClosed b β ⟨mk hΛ ⟨b, p⟩, hp⟩ :
          TorusBundle Λ hΛ) =
      mk hΛ ⟨b, p - β⟩ := by
  obtain ⟨g, -, hgβ⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b (0 : ℝ) β
  rw [(isLagrangianTorusFibration_proj hΛ hc).coe_fiberAction_eq_flowOf _ b
      (g.contMDiff.of_le (by simp)) hgβ,
    flowOf_hamiltonianVectorField_comp_proj_mk hΛ hc (g.contMDiff.of_le (by simp)), one_smul]
  exact congrArg (fun q : E →L[ℝ] ℝ ↦ mk hΛ ⟨b, p - q⟩) hgβ

/-- *The period lattice of $`T\cdot B/\Lambda` is {lean}`Λ`.* A covector at {lean}`b` lies in the
period lattice of the fibration $`T\cdot B/\Lambda \to B` exactly when it lies in $`\Lambda_b`. -/
theorem mem_periodLattice_iff (b : B) {β : E →L[ℝ] ℝ} :
    β ∈ (isLagrangianTorusFibration_proj hΛ hc).periodLattice
        (isSymplectic_symplecticForm hΛ hc).isClosed b ↔ β ∈ Λ b := by
  have hp : mk hΛ ⟨b, 0⟩ ∈ proj hΛ ⁻¹' {b} := proj_mk hΛ _
  -- `β` lies in the period lattice exactly when it fixes the class of the zero covector.
  refine ((isLagrangianTorusFibration_proj hΛ hc).mem_periodLattice_iff_fiberAction_eq _ b
    ⟨_, hp⟩).trans <| (Subtype.ext_iff.trans <|
      Eq.congr_left (coe_fiberAction_mk hΛ hc β 0 hp)).trans <| (mk_mk_eq_mk_mk_iff hΛ).trans ?_
  -- Read `β` in the cotangent space `T*_b B`, where the subgroup `Λ b` lives.
  have h (q : TangentSpace I b →L[ℝ] ℝ) : 0 - q - 0 ∈ Λ b ↔ q ∈ Λ b := by
    rw [sub_zero, zero_sub, neg_mem_iff]
  exact h β

/-- *The period lattice of $`T\cdot B/\Lambda` is {lean}`Λ`*: the torus bundle of a closed lattice
family is the torus bundle of its own period lattice. -/
@[simp]
theorem periodLattice_eq (b : B) :
    (isLagrangianTorusFibration_proj hΛ hc).periodLattice
        (isSymplectic_symplecticForm hΛ hc).isClosed b = Λ b :=
  AddSubgroup.ext fun _ ↦ mem_periodLattice_iff hΛ hc b

variable {Λ' : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hΛ' : IsSmoothLatticeFamily ι Λ') (hc' : IsClosedLatticeFamily ι Λ')

/-- *Torus bundles classify closed lattice families.* The torus bundles $`T\cdot B/\Lambda` and
$`T\cdot B/\Lambda'` of two closed lattice families are symplectomorphic over {lean}`B` exactly when
$`\Lambda = \Lambda'`: a fibrewise symplectomorphism preserves period lattices, and the period
lattice of a torus bundle recovers its lattice family. -/
theorem exists_diffeomorph_iff_eq :
    (∃ Ψ : TorusBundle Λ hΛ ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
          TorusBundle Λ' hΛ',
        (∀ y, proj hΛ' (Ψ y) = proj hΛ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff (symplecticForm hΛ' hc') = symplecticForm hΛ hc) ↔
      Λ = Λ' := by
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ funext fun b ↦ (periodLattice_eq hΛ hc b).symm.trans <|
    (((isLagrangianTorusFibration_proj hΛ hc).periodLattice_eq_of_diffeomorph
      (isSymplectic_symplecticForm hΛ hc).isClosed (isSymplectic_symplecticForm hΛ' hc').isClosed
      Ψ hΨσ (funext hΨπ) (isLagrangianTorusFibration_proj hΛ' hc') b).symm.trans
        (periodLattice_eq hΛ' hc' b)), ?_⟩
  rintro rfl
  exact ⟨Diffeomorph.refl _ _ _, fun _ ↦ rfl, LinearMap.congr_fun SmoothForm.mpullback_id _⟩

end TorusBundle

end CotangentBundle

end TauCeti
