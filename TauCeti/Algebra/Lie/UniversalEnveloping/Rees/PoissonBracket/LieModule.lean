/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.PoissonBracket.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie-module action, invariants, and grading for the zero-fibre Poisson bracket

Relates the zero-fibre Poisson bracket $`\operatorname{reesZeroFiberBracket}(R, L)` on
{name}`SymmetricAlgebra` of $`L` over $`R` to the adjoint Lie-module action
{name}`TauCeti.SymmetricAlgebra.lieModuleDerivation`, identifies its Poisson centre with
{name}`TauCeti.SymmetricAlgebra.lieInvariants` applied to $`R`, $`L`, $`L`, shows that central
elements of $`\operatorname{reesAlgebra}(R, L)` specialize to Lie invariants, and proves degree
$`-1` homogeneity.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberBracket_ι_left`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberBracket_ι_right`: bracketing with a
  generator agrees up to sign with {name}`TauCeti.SymmetricAlgebra.lieModuleDerivation`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.forall_reesZeroFiberBracket_eq_zero_iff_mem_lieInvariants`:
  the Poisson centre of $`\operatorname{reesZeroFiberBracket}(R, L)` equals
  $`\operatorname{lieInvariants}(R, L, L)`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesSpecializationZero_mem_lieInvariants_of_mem_center`:
  central Rees elements specialize to Lie invariants.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberBracket_mem_homogeneousSubmodule`:
  degree $`-1` homogeneity of $`\operatorname{reesZeroFiberBracket}(R, L)`.

## References

* J. Dixmier, _Enveloping Algebras_, Graduate Studies in Mathematics 11, AMS (1996), §§2.3–2.4, for
  filtered enveloping algebras, their Rees algebras, and Lie invariants in the symmetric algebra.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

section LieModule

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

/-- Bracketing on the left with a generator $`\iota x` agrees with the adjoint Lie-module derivation
{lean}`⁅x, q⁆` of {name}`TauCeti.SymmetricAlgebra.lieModuleDerivation`. -/
theorem reesZeroFiberBracket_ι_left (x : L) (q : SymmetricAlgebra R L) :
    reesZeroFiberBracket R L (SymmetricAlgebra.ι R L x) q = ⁅x, q⁆ := by
  rw [← reesZeroFiberDerivation_apply, TauCeti.SymmetricAlgebra.lie_eq_lieModuleDerivation]
  exact Derivation.congr_fun (SymmetricAlgebra.derivation_ext fun y ↦ by simp) q

/-- Bracketing on the right with a generator $`\iota y` is {lean}`-⁅y, p⁆`. -/
theorem reesZeroFiberBracket_ι_right (p : SymmetricAlgebra R L) (y : L) :
    reesZeroFiberBracket R L p (SymmetricAlgebra.ι R L y) = -⁅y, p⁆ := by
  rw [reesZeroFiberBracket_swap, reesZeroFiberBracket_ι_left]

/-- *Poisson centre equals Lie invariants.* An element of {lean}`SymmetricAlgebra R L`
Poisson-commutes with all of {lean}`SymmetricAlgebra R L` if and only if it belongs to
{lean}`TauCeti.SymmetricAlgebra.lieInvariants R L L`. -/
theorem forall_reesZeroFiberBracket_eq_zero_iff_mem_lieInvariants {p : SymmetricAlgebra R L} :
    (∀ q : SymmetricAlgebra R L, reesZeroFiberBracket R L p q = 0) ↔
      p ∈ TauCeti.SymmetricAlgebra.lieInvariants R L L := by
  rw [TauCeti.SymmetricAlgebra.mem_lieInvariants]
  refine ⟨fun h x ↦ ?_, fun hp q ↦ ?_⟩
  · have hx := h (SymmetricAlgebra.ι R L x)
    rw [reesZeroFiberBracket_ι_right, neg_eq_zero,
      TauCeti.SymmetricAlgebra.lie_eq_lieModuleDerivation] at hx
    exact hx
  · rw [← reesZeroFiberDerivation_apply]
    simpa using Derivation.congr_fun (SymmetricAlgebra.derivation_ext
      (D₁ := reesZeroFiberDerivation R L p) (D₂ := 0) fun x ↦ by
        simp [reesZeroFiberBracket_ι_right, hp x]) q

/-- Every central element of {lean}`reesAlgebra R L` specializes to a Lie-invariant
(Poisson-central) element of {lean}`SymmetricAlgebra R L`. -/
theorem reesSpecializationZero_mem_lieInvariants_of_mem_center {z : reesAlgebra R L}
    (hz : z ∈ Subalgebra.center R (reesAlgebra R L)) :
    reesSpecializationZero R L z ∈ TauCeti.SymmetricAlgebra.lieInvariants R L L := by
  rw [← forall_reesZeroFiberBracket_eq_zero_iff_mem_lieInvariants]
  intro q
  obtain ⟨b, rfl⟩ := reesSpecializationZero_surjective R L q
  exact reesZeroFiberBracket_reesSpecializationZero_eq_zero_of_commute R L
    (Subalgebra.mem_center_iff.mp hz b).symm

/-- *Degree $`-1` homogeneity.* The zero-fibre Poisson bracket carries degrees $`(m, n)` into degree
$`m + n - 1` (with $`0 - 1 = 0`, where the bracket with a scalar vanishes). -/
theorem reesZeroFiberBracket_mem_homogeneousSubmodule {m n : ℕ}
    {p q : SymmetricAlgebra R L}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R L m)
    (hq : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R L n) :
    reesZeroFiberBracket R L p q ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R L (m + n - 1) := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add p₁ p₂ k _ _ ih₁ ih₂ =>
    rw [LinearMap.map_add₂]
    exact Submodule.add_mem _ ih₁ ih₂
  | mem_mul a ha k p' hp' ih =>
    obtain ⟨x, rfl⟩ := ha
    rw [Nat.succ_add, Nat.succ_sub_one, reesZeroFiberBracket_mul_left,
      reesZeroFiberBracket_ι_left]
    refine Submodule.add_mem _ ?_ ?_
    · rcases Nat.eq_zero_or_pos (k + n) with hkn | hkn
      · obtain ⟨-, rfl⟩ := Nat.add_eq_zero_iff.mp hkn
        obtain ⟨r, rfl⟩ : q ∈ (1 : Submodule R (SymmetricAlgebra R L)) := by
          simpa [pow_zero] using hq
        simp
      · have hdeg : 1 + (k + n - 1) = k + n := by omega
        rw [← hdeg]
        exact SetLike.mul_mem_graded
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R L x) ih
    · rw [add_comm k n]
      exact SetLike.mul_mem_graded
        (TauCeti.SymmetricAlgebra.lieModuleDerivation_mem_homogeneousSubmodule R L L x hq) hp'

end LieModule

end TauCeti.UniversalEnvelopingAlgebra
