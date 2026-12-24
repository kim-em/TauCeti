/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Capacity.Relative
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Hofer–Zehnder capacities with contractibility tested in a retract

The $`\pi_1`-sensitive Hofer–Zehnder capacities $`c^\circ_{HZ}(U; W)` and $`c^\circ_{HZ}(V, Z)` of a
nondegenerate two-form on $`M` test the contractibility of fast periodic orbits in a set
$`W \subseteq M`. Testing it in a retract $`W` of $`M` containing the support region gives the same
capacities as testing it in $`M`: a nonconstant orbit of a nonnegative Hamiltonian lies in its
support
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.pos_of_isMIntegralCurve_hamiltonianVectorField)}`SmoothTwoForm.IsNondegenerate.pos_of_isMIntegralCurve_hamiltonianVectorField`),
hence in $`W`, and the retraction carries a null-homotopy in $`M` to one in $`W`. So
$`c^\circ_{HZ}(U; W) = c^\circ_{HZ}(U; M)` for $`U \subseteq W`, and likewise for the relative
capacity. A Liouville domain is a retract of its completion
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Retraction")}`TauCeti.liouvilleRetraction`),
so the capacity $`c^\circ_{HZ}(W)` of a Liouville domain is that of $`W` in its completion.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isContractibleHZAdmissible_univ_of_retraction`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isRelContractibleHZAdmissible_univ_of_retraction`:
  a Hamiltonian admissible in the retract $`W` is admissible in $`M`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_univ_eq_of_retraction`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.relContractibleHZCapacity_univ_eq_of_retraction`:
  testing contractibility in a retract containing the support region does not change the capacities.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {F : M → ℝ}

variable {U W : Set M}

/-- A Hamiltonian normalised for $`U \subseteq W`, with no nonconstant fast periodic orbit
contractible in the retract {lean}`W` of {lean}`M`, has none contractible in {lean}`M`: such an
orbit lies in the support of the Hamiltonian, hence in {lean}`W`, and the retraction carries a
null-homotopy in {lean}`M` to one in {lean}`W`. -/
private theorem eq_of_isMIntegralCurve_of_retraction (h : σ.IsNondegenerate) (r : C(M, W))
    (hr : ∀ x : W, r x = x) (hUW : U ⊆ W) (hF : IsHZNormalized I U F)
    (hfast : ∀ (T : ℝ) (γ : ℝ → M), 0 < T → T ≤ 1 →
      IsMIntegralCurve γ (σ.hamiltonianVectorField F) → Function.Periodic γ T →
      (∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t) → ∀ t, γ t = γ 0)
    (T : ℝ) (γ : ℝ → M) (hT : 0 < T) (hT1 : T ≤ 1)
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField F)) (hper : Function.Periodic γ T)
    (hg : ∃ g : C(AddCircle T, (univ : Set M)), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t) :
    ∀ t, γ t = γ 0 := by
  by_contra! hne
  obtain ⟨g, hg, hgγ⟩ := hg
  have hW (t : ℝ) : γ t ∈ W := hUW <| interior_subset <| hF.tsupport_subset_interior <|
    subset_tsupport F <| Function.mem_support.2
      (h.pos_of_isMIntegralCurve_hamiltonianVectorField (hF.contMDiff.of_le (by simp)) hF.nonneg hγ
        hne t).ne'
  obtain ⟨t₁, ht₁⟩ := hne
  refine ht₁ (hfast T γ hT hT1 hγ hper
    ⟨(r.comp ⟨Subtype.val, continuous_subtypeVal⟩).comp g, hg.comp_right _, fun t ↦ ?_⟩ t₁)
  simpa [hgγ] using congrArg Subtype.val (hr ⟨γ t, hW t⟩)

/-- *Admissibility tested in a retract.* Let {lean}`W` be a retract of {lean}`M` containing
{lean}`U`. A Hamiltonian admissible for {lean}`U` in {lean}`W` is admissible for {lean}`U` in
{lean}`M`. -/
theorem isContractibleHZAdmissible_univ_of_retraction (h : σ.IsNondegenerate) (r : C(M, W))
    (hr : ∀ x : W, r x = x) (hUW : U ⊆ W) (hF : σ.IsContractibleHZAdmissible W U F) :
    σ.IsContractibleHZAdmissible univ U F where
  toIsHZNormalized := hF.toIsHZNormalized
  exists_isOpen_isMaxOn := hF.exists_isOpen_isMaxOn
  eq_of_isMIntegralCurve :=
    eq_of_isMIntegralCurve_of_retraction h r hr hUW hF.toIsHZNormalized hF.eq_of_isMIntegralCurve

/-- *The capacity in a retract.* If {lean}`W` is a retract of {lean}`M` containing {lean}`U`, then
$`c^\circ_{HZ}(U; W) = c^\circ_{HZ}(U; M)`: a loop in {lean}`W` is contractible in {lean}`W` exactly
when it is contractible in {lean}`M`, as far as the fast periodic orbits of admissible Hamiltonians
are concerned. This applies to a Liouville domain inside its completion, through the Liouville
retraction. -/
theorem contractibleHZCapacity_univ_eq_of_retraction (h : σ.IsNondegenerate) (r : C(M, W))
    (hr : ∀ x : W, r x = x) (hUW : U ⊆ W) :
    σ.contractibleHZCapacity univ U = σ.contractibleHZCapacity W U :=
  le_antisymm (contractibleHZCapacity_mono (subset_univ W) subset_rfl)
    (contractibleHZCapacity_le_iff.2 fun _ hF ↦
      (isContractibleHZAdmissible_univ_of_retraction h r hr hUW
        hF).ofReal_iSup_le_contractibleHZCapacity)

/-- *Relative admissibility tested in a retract.* Let {lean}`W` be a retract of {lean}`M` containing
{lean}`V`. A $`(V, Z)`-admissible Hamiltonian in {lean}`W` is $`(V, Z)`-admissible in {lean}`M`. -/
theorem isRelContractibleHZAdmissible_univ_of_retraction (h : σ.IsNondegenerate) (r : C(M, W))
    (hr : ∀ x : W, r x = x) {V Z : Set M} (hVW : V ⊆ W)
    (hF : σ.IsRelContractibleHZAdmissible W V Z F) :
    σ.IsRelContractibleHZAdmissible univ V Z F where
  toIsHZNormalized := hF.toIsHZNormalized
  isMaxOn := hF.isMaxOn
  eq_of_isMIntegralCurve :=
    eq_of_isMIntegralCurve_of_retraction h r hr hVW hF.toIsHZNormalized hF.eq_of_isMIntegralCurve

/-- *The relative capacity in a retract.* If {lean}`W` is a retract of {lean}`M` containing
{lean}`V`, then the relative capacity $`c^\circ_{HZ}(V, Z)` in {lean}`W` equals that in {lean}`M`.
-/
theorem relContractibleHZCapacity_univ_eq_of_retraction (h : σ.IsNondegenerate) (r : C(M, W))
    (hr : ∀ x : W, r x = x) {V Z : Set M} (hVW : V ⊆ W) :
    σ.relContractibleHZCapacity univ V Z = σ.relContractibleHZCapacity W V Z :=
  le_antisymm (relContractibleHZCapacity_mono (subset_univ W) subset_rfl subset_rfl)
    (relContractibleHZCapacity_le_iff.2 fun _ hF ↦
      (isRelContractibleHZAdmissible_univ_of_retraction h r hr hVW
        hF).ofReal_iSup_le_relContractibleHZCapacity)

end IsNondegenerate

end SmoothTwoForm

end TauCeti
