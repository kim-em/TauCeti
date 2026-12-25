/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.IntegerRing.Padic
public import TauCeti.NumberTheory.LocalField.NormalBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.PadicInt
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice defect of the ring of integers

Let $`L/K` be a finite Galois extension of nonarchimedean local fields with Galois group
$`G = (L \simeq_{K\text{-alg}} L)` of $`K`-algebra automorphisms of $`L`, where $`K` is a finite
extension of $`\mathbb{Q}_p`, and let $`k` be a field of characteristic $`p`. This file computes
the lattice defect ({name}`TauCeti.latticeDefect`) of the $`G`-module $`\mathcal{O}[L]` in the
Grothendieck group $`G_0(k[G])`:

$`\operatorname{latticeDefect}(\mathcal{O}[L]) = [K : \mathbb{Q}_p] \cdot [k[G]]`
({forward}`TauCeti.latticeDefect_integerRing_eq_finrank_smul`).

The ring $`\mathcal{O}[L]` need not be free over $`\mathcal{O}[K][G]`, but it contains a lattice
which is. For $`\theta \in \mathcal{O}[L]` whose conjugates form a $`K`-basis of $`L`, a scaled
normal basis element ({name}`TauCeti.exists_linearIndependent_algEquiv_apply_integerRing`), the
$`\mathcal{O}[K]`-span $`M` of the orbit of $`\theta` contains a power of $`\mathcal{m}[L]`
({name}`TauCeti.exists_pow_maximalIdeal_le_span_orbit`), so it has finite index in
$`\mathcal{O}[L]`, and the two have the same defect
({name}`TauCeti.latticeDefect_eq_of_finiteIndex`). Through a basis $`b` of $`\mathcal{O}[K]` over
$`\mathbb{Z}_p`, the elements $`b_j \cdot \sigma \theta` form a $`\mathbb{Z}_p`-basis of $`M`
permuted by $`G`, so $`M` is the $`p`-adic permutation lattice $`\mathbb{Z}_p[X]` on the disjoint
union $`X` of $`[K : \mathbb{Q}_p]` copies of $`G`. Finally
$`\mathbb{Z}[X] \subseteq \mathbb{Z}_p[X]` has a uniquely $`p`-divisible cokernel, so
$`\mathbb{Z}_p[X]` has the defect of the permutation lattice $`\mathbb{Z}[X]`, which is the
permutation class $`[k[X]] = [K : \mathbb{Q}_p] \cdot [k[G]]`
({name}`TauCeti.latticeDefect_finsupp_padicInt`, {name}`TauCeti.permK0_sigma_fin`).

## Main results

* {forward}`TauCeti.latticeDefect_integerRing_eq_finrank_smul`: the $`p`-defect of $`\mathcal{O}[L]`
  is $`[K : \mathbb{Q}_p] \cdot [k[G]]`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  §VII.3, proof of (7.3.1).
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, Lemma 2.12 and the proof of
  Theorem 2.8.
-/

public section

open Function ValuativeRel IsNonarchimedeanLocalField Module
open scoped Pointwise

namespace TauCeti

section Galois

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

variable (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] [FinitePadicExtension K p]
  [NeZero (p : L)]

/-- *The lattice defect of the ring of integers*: for a finite Galois extension $`L/K` of
nonarchimedean local fields, with $`K/\mathbb{Q}_p` finite, the {lean}`p`-defect of
$`\mathcal{O}[L]` in $`G_0(k[\operatorname{Gal}(L/K)])` is $`[K : \mathbb{Q}_p] \cdot [k[G]]`, for
{lean}`k` of characteristic {lean}`p`. The instance {lean}`NeZero (p : L)`, which holds since
{lean}`L` has characteristic zero, is what makes the defect of $`\mathcal{O}[L]` defined. -/
theorem latticeDefect_integerRing_eq_finrank_smul :
    latticeDefect k (L ≃ₐ[K] L) p 𝒪[L] =
      finrank ℚ_[p] K • permK0 k (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
  classical
  set d := finrank ℚ_[p] K
  -- `θ ∈ 𝒪[L]` whose conjugates form a `K`-basis of `L`, and whose orbit spans a lattice
  obtain ⟨θ, hθ⟩ := exists_linearIndependent_algEquiv_apply_integerRing K L
  obtain ⟨n, hn⟩ := exists_pow_maximalIdeal_le_span_orbit hθ
  -- `𝒪[K]` and `𝒪[L]` as `ℤ_p`-algebras, through `𝒪[ℚ_p] ≃ ℤ_p` and `𝒪[K] → 𝒪[L]`
  let : Algebra ℤ_[p] 𝒪[K] :=
    ((algebraMap 𝒪[ℚ_[p]] 𝒪[K]).comp (Padic.integerRingEquiv p).symm.toRingHom).toAlgebra
  let : Algebra ℤ_[p] 𝒪[L] := ((algebraMap 𝒪[K] 𝒪[L]).comp (algebraMap ℤ_[p] 𝒪[K])).toAlgebra
  have : IsScalarTower ℤ_[p] 𝒪[K] 𝒪[L] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b : Basis (Fin d) ℤ_[p] 𝒪[K] :=
    (Module.finBasisOfFinrankEq 𝒪[ℚ_[p]] 𝒪[K] (finrank_integerRing ℚ_[p] K)).mapCoeffs
      (Padic.integerRingEquiv p) fun c x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  -- the lattice `∑_{j,σ} ℤ_p b_j σθ = ∑_σ 𝒪[K] σθ`, free over `ℤ_p[G]`
  let e : (Σ _ : Fin d, L ≃ₐ[K] L) → 𝒪[L] := fun x ↦ b x.1 • x.2 • θ
  have he : LinearIndependent ℤ_[p] e :=
    (linearIndependent_smul b.linearIndependent (linearIndependent_smul_integerRing hθ)).comp
      (Equiv.sigmaEquivProd _ _) (Equiv.injective _)
  let ψ : ((Σ _ : Fin d, L ≃ₐ[K] L) →₀ ℤ_[p]) →+[L ≃ₐ[K] L] 𝒪[L] :=
    { (Finsupp.linearCombination ℤ_[p] e).toAddMonoidHom with
      map_smul' g f := by
        -- the underlying function of `ψ` is `Finsupp.linearCombination ℤ_[p] e`
        change Finsupp.linearCombination ℤ_[p] e (g • f) = g • Finsupp.linearCombination ℤ_[p] e f
        induction f using Finsupp.induction_linear with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add f₁ f₂ h₁ h₂ =>
          rw [smul_add, map_add, map_add, h₁, h₂]
          exact (smul_add (A := 𝒪[L]) g _ _).symm
        | single x c =>
          obtain ⟨j, σ⟩ := x
          rw [Finsupp.comapSMul_single, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, ← algebraMap_smul 𝒪[K] c,
            ← algebraMap_smul 𝒪[K] c (e _), smul_comm g (algebraMap ℤ_[p] 𝒪[K] c)]
          -- unfold `e` at `g • ⟨j, σ⟩ = ⟨j, g • σ⟩`
          change _ • b j • (g • σ) • θ = _ • g • b j • σ • θ
          rw [smul_comm g (b j), smul_eq_mul, mul_smul] }
  have : (ψ : ((Σ _ : Fin d, L ≃ₐ[K] L) →₀ ℤ_[p]) →+ 𝒪[L]).range.FiniteIndex := by
    -- a quotient by an ideal is by definition the quotient by its additive subgroup
    have : Finite (𝒪[L] ⧸ (𝓂[L] ^ n).toAddSubgroup) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n (IsDiscreteValuationRing.not_a_field _))
    have := AddSubgroup.finiteIndex_of_finite_quotient (H := (𝓂[L] ^ n).toAddSubgroup)
    refine AddSubgroup.finiteIndex_of_le (H := (𝓂[L] ^ n).toAddSubgroup) fun y hy ↦ ?_
    have hmem : y ∈ (Submodule.span 𝒪[K] (MulAction.orbit (L ≃ₐ[K] L) θ)).restrictScalars
        ℤ_[p] := hn hy
    have hrange : Set.range b • MulAction.orbit (L ≃ₐ[K] L) θ = Set.range e := by
      rw [MulAction.orbit, Set.range_smul_range]
      exact ((Equiv.sigmaEquivProd _ _).surjective.range_comp _).symm
    rw [← Submodule.span_smul_of_span_eq_top b.span_eq, hrange,
      ← Finsupp.range_linearCombination] at hmem
    exact hmem
  rw [← latticeDefect_eq_of_finiteIndex k _ p ψ he, latticeDefect_finsupp_padicInt,
    permK0_sigma_fin]

end Galois

end TauCeti
