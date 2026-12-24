/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.InjectiveGrading
public import TauCeti.RingTheory.NovikovModule.DiscretePeriod
public import TauCeti.Geometry.Symplectic.Floer.PeriodGroup
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Cochain degrees of supported Floer products

For a raw grading $`\mu` and half-dimension $`n`, the cochain degree of a capped generator is
$`n - \mu`. The corresponding homogeneous completed combinations are exactly those of raw degree
$`n - k`. A supported kernel of raw degree $`-n` therefore gives a degree-zero product in the
cochain grading. This is a statement about the completed kernel product itself, including its
finite coefficient sums, rather than just about its expected index.

The same holds for any additive image of the cochain degree
({forward}`TauCeti.Floer.kernelProduct_mem_map_cochain_gradeBy`), and the image that matters is the
_residue_ of the cochain degree modulo the degrees $`2 c_1(\gamma)` of the period group $`\Gamma`.
Recapping a generator by $`\gamma` shifts its grading by $`2 c_1(\gamma)`, so an orbit meets
infinitely many integer degrees as soon as $`c_1` is nonzero on spheres; a completed combination may
then meet infinitely many degrees and is not a finite sum of integer-homogeneous combinations. The
residue, by contrast, is constant on orbits ({forward}`TauCeti.Floer.quotientMk_sub_vadd`). By
{name (scope := "TauCeti.RingTheory.NovikovModule.Residue")}`TauCeti.NovikovModule.isInternal_novikovGradeBy`,
the completed module over finitely many orbits is therefore the internal direct sum of its residue
pieces, as a module over the Floer Novikov ring, and the supported product is additive in residues.
When $`c_1` vanishes on spheres the grading itself is constant on orbits
({forward}`TauCeti.Floer.vadd_eq_of_chern_eq_zero`), which gives the completed integer grading of
that case. Residues still determine parity, since every degree of $`\Gamma` is even
({name}`TauCeti.Floer.PeriodGroup.negOnePow_eq_negOnePow_of_quotientMk_eq`); thus Koszul signs
$`(-1)^{ab}` are defined on residue pieces.

In the opposite case, when every spherical class of vanishing first Chern number has vanishing area
(for instance for a spherically monotone target), $`2 c_1` is injective on $`\Gamma`, so each orbit
carries exactly one cap of each grading in $`\mu + 2 c_1(\Gamma)`. The grading of a capped generator
then determines its action up to a constant depending only on the orbit. Consequently the action
change $`A_1 + A_2 - A_0`, which is the energy of a pair of pants up to the curvature term of its
perturbation, is bounded over all capped generator triples of a fixed index
({forward}`TauCeti.Floer.exists_abs_add_sub_le_of_ker_le`), independently of the class of the pair
of pants. A product kernel of raw degree $`-n` therefore satisfies the potential bound of
{name}`TauCeti.NovikovModule.kernelProduct` by its grading alone, and it has only finitely many
nonzero outputs at each pair of inputs ({forward}`TauCeti.Floer.mem_novikovModule_of_ker_le`). This
is the energy ceiling of the monotone branch. When $`c_1` vanishes on spheres but the area does not,
the grading gives no such bound.

Without an energy ceiling, a geometric kernel still obeys the energy bound
$`A_0 p_0 \le A_1 p_1 + A_2 p_2 + C` of its configurations, but this bound and the grading together
give the finiteness hypothesis of {name}`TauCeti.NovikovModule.kernelProduct` exactly when the areas
of the Chern-zero classes of $`\Gamma` form a discrete subgroup of $`\mathbb{R}`. Then only finitely
many caps of each orbit have a given grading and action in a bounded window
({forward}`TauCeti.Floer.mem_novikovModule_of_discreteTopology`). This includes targets whose area
periods are dense in $`\mathbb{R}` while the Chern-zero periods are not. If instead the Chern-zero
periods are dense, every capped generator carries a coefficient function of its own grading with
action bounded by its own that is not a completed combination
({forward}`TauCeti.Floer.exists_notMem_novikovModule_of_dense`); finiteness of geometric counts
below each energy level must then come from compactness.

Otherwise the kernel's grading and support hypotheses remain explicit: establishing them for
geometric counts requires the index and compactness theorems of the chosen Floer problem. No
complex, orientation line, differential or geometric count is constructed here.

The cochain regrading is the only affine regrading $`k = c + \sigma \mu` of the raw grading in which
the product has degree zero and the differential has degree $`+1`. A product kernel of raw degree
$`-n` with a nonzero coefficient has degree zero exactly when $`c = -\sigma n`
({forward}`TauCeti.Floer.forall_kernelProduct_mem_gradeBy_affine_iff`), and a differential of raw
degree $`-1` with a nonzero coefficient raises the degree by one exactly when $`\sigma = -1`
({forward}`TauCeti.Floer.forall_kernelMap_mem_gradeBy_affine_iff`); so both hold exactly for
$`k = n - \mu`
({forward}`TauCeti.Floer.forall_kernelProduct_mem_gradeBy_and_forall_kernelMap_mem_gradeBy_affine_iff`).
The regrading $`C^k = CF_{n+k}`, for instance, also gives a product of degree zero, but its
differential lowers degrees. Both directions concern the actual completed maps, read off on
generators ({name}`TauCeti.NovikovModule.forall_kernelProduct_mem_gradeBy_iff`,
{name}`TauCeti.NovikovModule.forall_kernelMap_mem_gradeBy_iff`).

The product is {name}`TauCeti.NovikovModule.kernelProduct`, and its homogeneity follows from
{name}`TauCeti.NovikovModule.kernelProduct_mem_gradeBy`.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

namespace TauCeti.Floer

open NovikovModule

section Product

variable {R S₁ S₂ S₀ : Type*} [CommSemiring R]
  {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {C : ℝ} {κ : S₁ → S₂ → S₀ → R}
  (hκ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, κ p₁ p₂ ∈ NovikovModule R F₀)
  {μ₁ : S₁ → ℤ} {μ₂ : S₂ → ℤ} {μ₀ : S₀ → ℤ} {n : ℤ}
  (hμ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n)

include hμ

/-- A supported product kernel of raw Floer degree $`-n` is additive in any additive image {lean}`f`
of the cochain degree $`k = n - \mu`; for {lean}`f` the quotient map modulo the degrees of the
period group this is the residue grading. The degree hypothesis concerns nonzero kernel
coefficients, and the conclusion concerns the actual extended bilinear product. -/
theorem kernelProduct_mem_map_cochain_gradeBy {D : Type*} [AddMonoid D] (f : ℤ →+ D)
    {i j : D} {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ gradeBy R F₁ (fun p => f (n - μ₁ p)) i)
    (hb : b ∈ gradeBy R F₂ (fun p => f (n - μ₂ p)) j) :
    kernelProduct hκ hfin a b ∈ gradeBy R F₀ (fun p => f (n - μ₀ p)) (i + j) := by
  have hm := kernelProduct_mem_gradeBy hκ hfin (d₀ := fun p => f (n - μ₀ p)) (ε := 0)
    (fun p₁ p₂ p₀ h => by
      rw [hμ p₁ p₂ p₀ h, add_zero, ← map_add]
      congr 1
      ring) ha hb
  rwa [add_zero] at hm

/-- A supported product kernel of raw Floer degree $`-n` has degree zero on completed
combinations regraded by $`k = n - \mu`. The degree hypothesis concerns nonzero kernel
coefficients, and the conclusion concerns the actual extended bilinear product. -/
theorem kernelProduct_mem_cochain_gradeBy {i j : ℤ} {a : NovikovModule R F₁}
    {b : NovikovModule R F₂}
    (ha : a ∈ gradeBy R F₁ (fun p => n - μ₁ p) i)
    (hb : b ∈ gradeBy R F₂ (fun p => n - μ₂ p) j) :
    kernelProduct hκ hfin a b ∈ gradeBy R F₀ (fun p => n - μ₀ p) (i + j) :=
  kernelProduct_mem_map_cochain_gradeBy hκ hfin hμ (AddMonoidHom.id ℤ) ha hb

end Product

section Regrading

variable {R S S₁ S₂ S₀ : Type*}
  {F : S → ℝ} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {μ : S → ℤ} {μ₁ : S₁ → ℤ} {μ₂ : S₂ → ℤ} {μ₀ : S₀ → ℤ} {n σ c : ℤ}

section Product

variable [CommSemiring R] {C : ℝ} {κ : S₁ → S₂ → S₀ → R}
  (hκ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, κ p₁ p₂ ∈ NovikovModule R F₀)
  (hμ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n)

include hμ in
/-- Regrade the raw Floer grading $`\mu` affinely, by $`k = c + \sigma \mu`. A supported product
kernel of raw degree $`-n` with a nonzero coefficient has degree zero in this grading exactly when
$`c = -\sigma n`. For $`\sigma = -1` this is the cochain regrading $`C^k = CF_{n-k}`, and for
$`\sigma = 1` it is $`C^k = CF_{n+k}`: the product has degree zero in both. -/
theorem forall_kernelProduct_mem_gradeBy_affine_iff {p₁ : S₁} {p₂ : S₂} {p₀ : S₀}
    (hp : κ p₁ p₂ p₀ ≠ 0) :
    (∀ i j (a : NovikovModule R F₁) (b : NovikovModule R F₂),
      a ∈ gradeBy R F₁ (fun p => c + σ * μ₁ p) i →
      b ∈ gradeBy R F₂ (fun p => c + σ * μ₂ p) j →
      kernelProduct hκ hfin a b ∈ gradeBy R F₀ (fun p => c + σ * μ₀ p) (i + j)) ↔
      c = -(σ * n) := by
  have key := forall_kernelProduct_mem_gradeBy_iff hκ hfin (d₁ := fun p => c + σ * μ₁ p)
    (d₂ := fun p => c + σ * μ₂ p) (d₀ := fun p => c + σ * μ₀ p) (ε := 0)
  simp only [add_zero] at key
  refine key.trans ⟨fun h => ?_, fun h p₁ p₂ p₀ hp => ?_⟩
  · linear_combination σ * hμ p₁ p₂ p₀ hp - h p₁ p₂ p₀ hp
  · linear_combination σ * hμ p₁ p₂ p₀ hp - h

end Product

section Differential

variable [Semiring R] {C : ℝ} {δ : S → S → R}
  (hδ : ∀ p q, δ p q ≠ 0 → F q ≤ F p + C) (hδfin : ∀ p, δ p ∈ NovikovModule R F)
  (hδμ : ∀ p q, δ p q ≠ 0 → μ q = μ p - 1)

include hδμ in
/-- Regrade the raw Floer grading {lean}`μ` affinely, by $`k = c + \sigma \mu`. A supported
differential of raw degree $`-1` with a nonzero coefficient raises this grading by one exactly when
$`\sigma = -1`, as for the cochain regrading $`C^k = CF_{c-k}`. For $`\sigma = 1`, the regrading
$`C^k = CF_{k-c}`, it lowers the grading by one instead
({name}`TauCeti.NovikovModule.kernelMap_mem_gradeBy`). -/
theorem forall_kernelMap_mem_gradeBy_affine_iff {p q : S} (hp : δ p q ≠ 0) :
    (∀ k (a : NovikovModule R F), a ∈ gradeBy R F (fun p => c + σ * μ p) k →
      kernelMap hδ hδfin a ∈ gradeBy R F (fun p => c + σ * μ p) (k + 1)) ↔ σ = -1 := by
  refine (forall_kernelMap_mem_gradeBy_iff hδ hδfin).trans ⟨fun h => ?_, fun h p q hp => ?_⟩
  · linear_combination σ * hδμ p q hp - h p q hp
  · linear_combination σ * hδμ p q hp - h

end Differential

variable [CommSemiring R] {C C' : ℝ} {κ : S₁ → S₂ → S₀ → R}
  (hκ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, κ p₁ p₂ ∈ NovikovModule R F₀)
  (hμ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n)
  {δ : S₀ → S₀ → R} (hδ : ∀ p q, δ p q ≠ 0 → F₀ q ≤ F₀ p + C')
  (hδfin : ∀ p, δ p ∈ NovikovModule R F₀) (hδμ : ∀ p q, δ p q ≠ 0 → μ₀ q = μ₀ p - 1)

include hμ hδμ in
/-- The cochain regrading $`k = n - \mu` is the only affine regrading $`k = c + \sigma \mu` of the
raw Floer grading in which both a supported product kernel of raw degree $`-n` has degree zero and a
supported differential of raw degree $`-1` on its output has degree $`+1`, provided each has a
nonzero coefficient. For $`\sigma = 1`, the regrading $`C^k = CF_{k-c}`, the product has degree zero
only for $`c = -n`, that is for $`C^k = CF_{n+k}`, whose differential has degree $`-1`; for
$`\sigma = -1`, the regrading $`C^k = CF_{c-k}`, it needs $`c = n`. -/
theorem forall_kernelProduct_mem_gradeBy_and_forall_kernelMap_mem_gradeBy_affine_iff
    {p₁ : S₁} {p₂ : S₂} {p₀ : S₀} (hp : κ p₁ p₂ p₀ ≠ 0) {q q₀ : S₀} (hq : δ q q₀ ≠ 0) :
    ((∀ i j (a : NovikovModule R F₁) (b : NovikovModule R F₂),
      a ∈ gradeBy R F₁ (fun p => c + σ * μ₁ p) i →
      b ∈ gradeBy R F₂ (fun p => c + σ * μ₂ p) j →
      kernelProduct hκ hfin a b ∈ gradeBy R F₀ (fun p => c + σ * μ₀ p) (i + j)) ∧
      ∀ k (a : NovikovModule R F₀), a ∈ gradeBy R F₀ (fun p => c + σ * μ₀ p) k →
        kernelMap hδ hδfin a ∈ gradeBy R F₀ (fun p => c + σ * μ₀ p) (k + 1)) ↔
      σ = -1 ∧ c = n := by
  rw [forall_kernelProduct_mem_gradeBy_affine_iff hκ hfin hμ hp,
    forall_kernelMap_mem_gradeBy_affine_iff hδ hδfin hδμ hq]
  constructor
  · rintro ⟨hc, rfl⟩
    exact ⟨rfl, by linear_combination hc⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, rfl⟩

end Regrading

section Residue

variable {S : Type*} [AddGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}

variable {ι : Type*} {P : ι → Type*} [∀ i, AddTorsor (PeriodGroup ω c) (P i)]
  {μ : (Σ i, P i) → ℤ}
  (hμ : ∀ i γ (D : P i), μ ⟨i, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ ⟨i, D⟩)

include hμ

/-- If recapping a generator by {lean}`γ` shifts its grading by the degree $`2 c_1(\gamma)`, then
the residue of the cochain degree $`n - \mu` modulo the degrees of the period group does not depend
on the cap. Hence it is constant on each orbit, and the completed module over finitely many orbits
is the direct sum of its residue pieces as a module over the Floer Novikov ring
({name (scope := "TauCeti.RingTheory.NovikovModule.Residue")}`TauCeti.NovikovModule.isInternal_novikovGradeBy`).
-/
theorem quotientMk_sub_vadd (n : ℤ) (i : ι) (γ : PeriodGroup ω c) (D : P i) :
    ((n - μ ⟨i, γ +ᵥ D⟩ : ℤ) : ℤ ⧸ (PeriodGroup.degree ω c).range) =
      ((n - μ ⟨i, D⟩ : ℤ) : ℤ ⧸ (PeriodGroup.degree ω c).range) :=
  QuotientAddGroup.eq_iff_sub_mem.2 ⟨-γ, by rw [hμ, map_neg]; ring⟩

/-- Recapping by {lean}`γ` changes the cochain degree $`n - \mu` by the even number
$`-2 c_1(\gamma)`. -/
theorem even_cochain_vadd_sub (n : ℤ) (i : ι) (γ : PeriodGroup ω c) (D : P i) :
    Even (n - μ ⟨i, γ +ᵥ D⟩ - (n - μ ⟨i, D⟩)) := by
  rw [hμ, show n - (PeriodGroup.degree ω c γ + μ ⟨i, D⟩) - (n - μ ⟨i, D⟩) =
    -PeriodGroup.degree ω c γ by ring]
  exact (PeriodGroup.even_degree ω c γ).neg

/-- If the first Chern number vanishes on spherical classes, recapping does not change the grading
of a generator. Hence the integer grading is constant on each orbit, and the completed module over
finitely many orbits is the direct sum of its integer-homogeneous pieces as a module over the Floer
Novikov ring
({name (scope := "TauCeti.RingTheory.NovikovModule.Residue")}`TauCeti.NovikovModule.isInternal_novikovGradeBy`).
-/
theorem vadd_eq_of_chern_eq_zero (hc : ∀ s, c s = 0) (i : ι) (γ : PeriodGroup ω c) (D : P i) :
    μ ⟨i, γ +ᵥ D⟩ = μ ⟨i, D⟩ := by
  rw [hμ, PeriodGroup.degree_apply, PeriodGroup.chern_eq_zero hc, mul_zero, zero_add]

end Residue

section KerLE

variable {S : Type*} [AddGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}

/-- The recapping law of the action says that it is a potential for the valuation
$`-\operatorname{area}`, in the convention of {name}`TauCeti.NovikovModule`. -/
private theorem action_vadd {ι : Type*} {P : ι → Type*} [∀ i, AddTorsor (PeriodGroup ω c) (P i)]
    {A : (Σ i, P i) → ℝ}
    (hA : ∀ i γ (D : P i), A ⟨i, γ +ᵥ D⟩ = PeriodGroup.area ω c γ + A ⟨i, D⟩) (i : ι)
    (γ : PeriodGroup ω c) (D : P i) :
    A ⟨i, γ +ᵥ D⟩ = A ⟨i, D⟩ - (-PeriodGroup.area ω c) γ := by
  rw [hA, AddMonoidHom.neg_apply, sub_neg_eq_add, add_comm]

variable (hker : c.ker ≤ ω.ker)
  {ι₀ : Type*} [Finite ι₀] {P₀ : ι₀ → Type*} [∀ k, AddTorsor (PeriodGroup ω c) (P₀ k)]
  {μ₀ : (Σ k, P₀ k) → ℤ}
  (hμ₀ : ∀ k γ (D : P₀ k), μ₀ ⟨k, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ₀ ⟨k, D⟩)
  {n : ℤ}
include hker hμ₀

/-- If every spherical class of vanishing first Chern number has vanishing area, for instance for a
spherically monotone target, then a product kernel of raw Floer degree $`-n` on capped output
generators has only finitely many nonzero outputs at each pair of inputs. This is the finiteness
hypothesis of {name}`TauCeti.NovikovModule.kernelProduct`, for every action functional {lean}`F₀`.
-/
theorem mem_novikovModule_of_ker_le {R S₁ S₂ : Type*} [Semiring R] {μ₁ : S₁ → ℤ}
    {μ₂ : S₂ → ℤ} {κ : S₁ → S₂ → (Σ k, P₀ k) → R}
    (hμ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n) (F₀ : (Σ k, P₀ k) → ℝ)
    (p₁ : S₁) (p₂ : S₂) : κ p₁ p₂ ∈ NovikovModule R F₀ :=
  NovikovModule.mem_of_finite_support <| NovikovModule.finite_support_productKernel_of_eq_add_add
    hμ₀ (PeriodGroup.degree_injective_iff.2 (PeriodGroup.chern_injective_iff.2 hker))
    (ε := -n) (fun p₁ p₂ p₀ h => by rw [hμ p₁ p₂ p₀ h, sub_eq_add_neg]) p₁ p₂

/-- If every spherical class of vanishing first Chern number has vanishing area, for instance for a
spherically monotone target, then the action change $`A_1 p_1 + A_2 p_2 - A_0 p_0` is bounded over
all triples of capped generators with $`\mu_0 p_0 = \mu_1 p_1 + \mu_2 p_2 - n`, the grading
condition for rigid pairs of pants. Here the actions and gradings obey the recapping laws for the
area and twice the first Chern number. Up to the curvature term of the perturbation this action
change is the energy of a pair of pants, so the energy of the pairs of pants counted by a product
kernel of raw degree $`-n` is bounded independently of their class; in particular such a kernel
satisfies the potential bound of {name}`TauCeti.NovikovModule.kernelProduct`. -/
theorem exists_abs_add_sub_le_of_ker_le {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} [∀ i, AddTorsor (PeriodGroup ω c) (P₁ i)]
    [∀ j, AddTorsor (PeriodGroup ω c) (P₂ j)] {μ₁ : (Σ i, P₁ i) → ℤ} {μ₂ : (Σ j, P₂ j) → ℤ}
    (hμ₁ : ∀ i γ (D : P₁ i), μ₁ ⟨i, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ₁ ⟨i, D⟩)
    (hμ₂ : ∀ j γ (D : P₂ j), μ₂ ⟨j, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ₂ ⟨j, D⟩)
    {A₁ : (Σ i, P₁ i) → ℝ} {A₂ : (Σ j, P₂ j) → ℝ} {A₀ : (Σ k, P₀ k) → ℝ}
    (hA₁ : ∀ i γ (D : P₁ i), A₁ ⟨i, γ +ᵥ D⟩ = PeriodGroup.area ω c γ + A₁ ⟨i, D⟩)
    (hA₂ : ∀ j γ (D : P₂ j), A₂ ⟨j, γ +ᵥ D⟩ = PeriodGroup.area ω c γ + A₂ ⟨j, D⟩)
    (hA₀ : ∀ k γ (D : P₀ k), A₀ ⟨k, γ +ᵥ D⟩ = PeriodGroup.area ω c γ + A₀ ⟨k, D⟩) :
    ∃ C, ∀ p₁ p₂ p₀, μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n → |A₁ p₁ + A₂ p₂ - A₀ p₀| ≤ C := by
  obtain ⟨C, hC⟩ := NovikovModule.exists_abs_sub_add_le_of_eq_add_add (action_vadd hA₁)
    (action_vadd hA₀) (action_vadd hA₂) hμ₁ hμ₂ hμ₀
    (PeriodGroup.degree_injective_iff.2 (PeriodGroup.chern_injective_iff.2 hker)) (-n)
  refine ⟨C, fun p₁ p₂ p₀ h => ?_⟩
  rw [abs_sub_comm]
  exact hC p₁ p₂ p₀ (by rw [h, sub_eq_add_neg])

end KerLE

section DiscreteChernZero

variable {S : Type*} [AddGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {ι₀ : Type*} {P₀ : ι₀ → Type*} [∀ k, AddTorsor (PeriodGroup ω c) (P₀ k)]
  {A₀ : (Σ k, P₀ k) → ℝ} {μ₀ : (Σ k, P₀ k) → ℤ}
  (hA₀ : ∀ k γ (D : P₀ k), A₀ ⟨k, γ +ᵥ D⟩ = PeriodGroup.area ω c γ + A₀ ⟨k, D⟩)
  (hμ₀ : ∀ k γ (D : P₀ k), μ₀ ⟨k, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ₀ ⟨k, D⟩)
include hA₀ hμ₀

/-- If the areas of the Chern-zero classes of the period group form a discrete subgroup of
$`\mathbb{R}`, then a product kernel of raw Floer degree $`-n` on capped output generators whose
nonzero coefficients obey the energy bound $`A_0 p_0 \le A_1 p_1 + A_2 p_2 + C` has completed rows.
This is the finiteness hypothesis of {name}`TauCeti.NovikovModule.kernelProduct`; the actions
{lean}`A₀` and gradings {lean}`μ₀` obey the recapping laws for the area and twice the first Chern
number. -/
theorem mem_novikovModule_of_discreteTopology [Finite ι₀]
    (hdisc : DiscreteTopology ((PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c)))
    {R S₁ S₂ : Type*} [Semiring R] {A₁ : S₁ → ℝ} {A₂ : S₂ → ℝ} {μ₁ : S₁ → ℤ} {μ₂ : S₂ → ℤ}
    {n : ℤ} {C : ℝ} {κ : S₁ → S₂ → (Σ k, P₀ k) → R}
    (hκ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → A₀ p₀ ≤ A₁ p₁ + A₂ p₂ + C)
    (hμ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n) (p₁ : S₁) (p₂ : S₂) :
    κ p₁ p₂ ∈ NovikovModule R A₀ :=
  NovikovModule.mem_of_le_add_add_of_eq_add_add hA₀ hμ₀
    (by rw [PeriodGroup.ker_degree]; exact PeriodGroup.disjoint_ker_area_ker_chern ω c)
    (by rwa [PeriodGroup.ker_degree]) hκ
    (fun p₁ p₂ p₀ h => by rw [hμ p₁ p₂ p₀ h, sub_eq_add_neg]) p₁ p₂

/-- If the areas of the Chern-zero classes of the period group are dense in $`\mathbb{R}`, every
capped generator {lean}`p` carries a coefficient function supported in the grading of {lean}`p`,
with action at most that of {lean}`p`, which is not a completed combination. Thus the energy bound
and the grading of a product kernel do not imply the finiteness hypothesis of
{name}`TauCeti.NovikovModule.kernelProduct`. -/
theorem exists_notMem_novikovModule_of_dense {R : Type*} [Semiring R] [Nontrivial R]
    (hdense : Dense (((PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c) :
      AddSubgroup ℝ) : Set ℝ))
    (p : Σ k, P₀ k) :
    ∃ a : (Σ k, P₀ k) → R, (∀ q, a q ≠ 0 → μ₀ q = μ₀ p ∧ A₀ q ≤ A₀ p) ∧
      a ∉ NovikovModule R A₀ :=
  NovikovModule.exists_notMem_of_dense hA₀ hμ₀ (by rwa [PeriodGroup.ker_degree]) p

end DiscreteChernZero

end TauCeti.Floer
