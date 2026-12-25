/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Profinite
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Invariant.Galois
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitivity of the absolute Galois group on primes above a prime

Let $`F` be a perfect field (for instance a number field), $`G_F = `
{name}`Field.absoluteGaloisGroup` $`F` and $`O` the integral closure of $`\mathcal{O} F` in
$`F^{\mathrm{alg}} = ` {name}`AlgebraicClosure` $`F`. The elements of $`O` fixed by all of $`G_F`
are exactly those of $`\mathcal{O} F` ({forward}`TauCeti.GaloisRep.isInvariant_integralClosure`),
and $`O` with the discrete topology is a continuous $`G_F`-module, since the stabilizer of an
algebraic element is open in the Krull topology. Mathlib's transitivity theorem for profinite
groups, {name}`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`, then says that $`G_F` acts
transitively on the prime ideals of $`O` lying over a given prime of $`\mathcal{O} F`
({forward}`TauCeti.GaloisRep.exists_smul_eq_of_under_eq`).

Combined with $`I_{\sigma Q} = \sigma I_Q \sigma^{-1}` (Mathlib's {name}`Ideal.inertia_smul`), the
inertia groups at the primes of $`O` above a prime of $`\mathcal{O} F` form a single conjugacy class
of subgroups of $`G_F` ({forward}`TauCeti.GaloisRep.exists_inertiaGroup_eq_map_conj`).

## Main results

* {forward}`TauCeti.GaloisRep.isInvariant_integralClosure`: $`O^{G_F} = \mathcal{O} F`.
* {forward}`TauCeti.GaloisRep.exists_smul_eq_of_under_eq`: two primes of $`O` over the same prime of
  $`\mathcal{O} F` are $`G_F`-conjugate.
* {forward}`TauCeti.GaloisRep.exists_inertiaGroup_eq_map_conj`: their inertia groups are conjugate.
* {forward}`TauCeti.GaloisRep.inertiaGroup_le_of_under_eq`: so a normal subgroup containing one of
  them contains them all.
-/

public section

noncomputable section

open NumberField Pointwise

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- For a perfect field {lean}`F`, the elements of $`O` fixed by $`G_F` are those of {lean}`𝓞 F`. -/
instance isInvariant_integralClosure [PerfectField F] :
    Algebra.IsInvariant (𝓞 F) (integralClosure (𝓞 F) (AlgebraicClosure F))
      (Field.absoluteGaloisGroup F) :=
  TauCeti.Algebra.isInvariant_integralClosure (𝓞 F) F (AlgebraicClosure F)
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

variable (F) in
/-- The action of $`G_F` on $`O` is continuous for the discrete topology on $`O`. -/
theorem continuousSMul_integralClosure
    [TopologicalSpace (integralClosure (𝓞 F) (AlgebraicClosure F))]
    [DiscreteTopology (integralClosure (𝓞 F) (AlgebraicClosure F))] :
    ContinuousSMul (Field.absoluteGaloisGroup F) (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  InfiniteGalois.continuousSMul_integralClosure (𝓞 F) F (AlgebraicClosure F)

/-- For a perfect field {lean}`F`, $`G_F` acts transitively on the prime ideals of the integral
closure $`O` of {lean}`𝓞 F` in $`F^{\mathrm{alg}}` lying over a given prime of {lean}`𝓞 F`. -/
theorem exists_smul_eq_of_under_eq [PerfectField F]
    (P Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [P.IsPrime] [Q.IsPrime]
    (hPQ : P.under (𝓞 F) = Q.under (𝓞 F)) :
    ∃ σ : Field.absoluteGaloisGroup F, Q = σ • P := by
  let _ : TopologicalSpace (integralClosure (𝓞 F) (AlgebraicClosure F)) := ⊥
  have : DiscreteTopology (integralClosure (𝓞 F) (AlgebraicClosure F)) := ⟨rfl⟩
  have := continuousSMul_integralClosure F
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q hPQ

/-- For a perfect field {lean}`F`, the inertia groups at two primes of $`O` over the same prime of
{lean}`𝓞 F` are conjugate in $`G_F`. -/
theorem exists_inertiaGroup_eq_map_conj [PerfectField F]
    (P Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [P.IsPrime] [Q.IsPrime]
    (hPQ : P.under (𝓞 F) = Q.under (𝓞 F)) :
    ∃ σ : Field.absoluteGaloisGroup F,
      inertiaGroup F Q = (inertiaGroup F P).map (MulAut.conj σ) := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq P Q hPQ
  exact ⟨σ, Ideal.inertia_smul σ P⟩

/-- For a perfect field {lean}`F`, a normal subgroup of $`G_F` that contains the inertia group at
one prime of $`O` contains the inertia group at every prime of $`O` over the same prime of
{lean}`𝓞 F`, since these inertia groups are conjugate. -/
theorem inertiaGroup_le_of_under_eq [PerfectField F]
    {P Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [P.IsPrime] [Q.IsPrime]
    (hPQ : P.under (𝓞 F) = Q.under (𝓞 F)) {N : Subgroup (Field.absoluteGaloisGroup F)}
    [N.Normal] (hP : inertiaGroup F P ≤ N) : inertiaGroup F Q ≤ N := by
  obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj P Q hPQ
  rw [hσ, Subgroup.map_le_iff_le_comap]
  exact fun g hg ↦ ‹N.Normal›.conj_mem g (hP hg) σ

end TauCeti.GaloisRep
