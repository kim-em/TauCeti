/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NoncommSymmetricFunction.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# The ribbon basis of the noncommutative symmetric functions

Over a commutative ring $`R`, the *ribbon function* of a composition $`\alpha` of $`n` is the signed
sum

$`R_{\alpha} = \sum_{\beta} (-1)^{\mathcal{l}(\alpha) - \mathcal{l}(\beta)} H_{\beta}`

over the compositions $`\beta` of $`n` that $`\alpha` refines, that is, whose boundaries are among
those of $`\alpha`. For instance $`R_n = H_n` and $`R_{1,1} = H_1 H_1 - H_2`. The signs are the
Möbius function of the refinement order, which through the boundaries is the Boolean lattice of
subsets of $`\{1, \ldots, n - 1\}`; so the relation inverts to
$`H_{\alpha} = \sum_{\beta} R_{\beta}`, over the same $`\beta`, and the $`R_{\alpha}` form a basis
of $`\operatorname{NSym}`, the *ribbon basis*.

The ribbon functions multiply by the rule

$`R_{\alpha} R_{\beta} = R_{\alpha \cdot \beta} + R_{\alpha \odot \beta}`

for nonempty $`\alpha` and $`\beta`, where $`\alpha \cdot \beta` is the concatenation and
$`\alpha \odot \beta` the near-concatenation, which adds the last part of $`\alpha` to the first
part of $`\beta`. The coarsenings of $`\alpha \cdot \beta` are the $`\gamma \cdot \delta` and the
$`\gamma \odot \delta`, with $`\gamma` coarser than $`\alpha` and $`\delta` coarser than $`\beta`
({name}`Composition.sum_boundaries_subset_append`), and the coarsenings of $`\alpha \odot \beta` are
the $`\gamma \odot \delta` ({name}`Composition.sum_boundaries_subset_nearAppend`); comparing the
signs gives the rule.

As mathematical background, not formalized here: under the projection of $`\operatorname{NSym}` onto
the symmetric functions, $`R_{\alpha}` maps to the skew Schur function of the ribbon diagram of
$`\alpha`, which is where the name comes from. The pairing of $`\operatorname{NSym}` with the
quasisymmetric functions, for which the ribbon basis is dual to the fundamental quasisymmetric
functions, is in {module -checked}`TauCeti.RingTheory.NoncommSymmetricFunction.Pairing`.

## Main definitions

* {forward}`TauCeti.NoncommSymmetricFunction.ribbon` applied to $`R` and $`\alpha`: the ribbon
  function $`R_{\alpha}`.
* {forward}`TauCeti.NoncommSymmetricFunction.basisRibbon` applied to $`R`: the ribbon basis of
  $`\operatorname{NSym}`, indexed by the compositions of all sizes.

## Main results

* {forward}`TauCeti.NoncommSymmetricFunction.hsymmComposition_eq_sum_ribbon`:
  $`H_{\alpha} = \sum_{\beta} R_{\beta}` over the $`\beta` that $`\alpha` refines.
* {forward}`TauCeti.NoncommSymmetricFunction.basisRibbon_apply`: the basis vector of the ribbon
  basis at $`\alpha` is $`R_{\alpha}`.
* {forward}`TauCeti.NoncommSymmetricFunction.ribbon_mul_ribbon`:
  $`R_{\alpha} R_{\beta} = R_{\alpha \cdot \beta} + R_{\alpha \odot \beta}` for nonempty $`\alpha`
  and $`\beta`.
* {forward}`TauCeti.NoncommSymmetricFunction.ribbon_of_composition_zero`,
  {forward}`TauCeti.NoncommSymmetricFunction.ribbon_single`,
  {forward}`TauCeti.NoncommSymmetricFunction.ribbon_ones_two`: $`R_{\emptyset} = 1`, $`R_n = H_n`
  and $`R_{1,1} = H_1 H_1 - H_2`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  _Noncommutative symmetric functions_, Adv. Math. 112 (1995), 218–348, §3.2: the ribbon
  Schur functions and their product.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356, §5.4.
-/

public section

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommRing R]

/-- The *ribbon function*
$`R_{\alpha} = \sum_{\beta} (-1)^{\mathcal{l}(\alpha) - \mathcal{l}(\beta)} H_{\beta}` of a
composition {lean}`α`, the sum over the compositions $`\beta` of {lean}`n` that {lean}`α` refines,
that is, whose boundaries are among those of {lean}`α`. -/
def ribbon {n : ℕ} (α : Composition n) : NoncommSymmetricFunction R :=
  ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
    (-1 : R) ^ (α.length - β.length) • hsymmComposition R β

/-- $`R_{\alpha}` is the signed sum of the $`H_{\beta}` over the compositions $`\beta` that
{lean}`α` refines. -/
theorem ribbon_def {n : ℕ} (α : Composition n) :
    ribbon R α = ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : R) ^ (α.length - β.length) • hsymmComposition R β := (rfl)

/-- $`R_{\alpha}` lies in degree {lean}`n` for {lean}`α` a composition of {lean}`n`. -/
@[simp]
theorem ribbon_mem_homogeneousSubmodule {n : ℕ} (α : Composition n) :
    ribbon R α ∈ homogeneousSubmodule R n :=
  Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
    (hsymmComposition_mem_homogeneousSubmodule R β)

/-- *The complete products in the ribbon basis*: $`H_{\alpha} = \sum_{\beta} R_{\beta}`, the sum
over the compositions $`\beta` that {lean}`α` refines. -/
theorem hsymmComposition_eq_sum_ribbon {n : ℕ} (α : Composition n) :
    hsymmComposition R α = ∑ β : Composition n with β.boundaries ⊆ α.boundaries, ribbon R β := by
  simp_rw [ribbon_def, Composition.sum_sum_boundaries_subset_comm α fun β γ =>
      (-1 : R) ^ (β.length - γ.length) • hsymmComposition R γ, ← Finset.sum_smul,
    Composition.sum_neg_one_pow_length_sub_length, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

/-- The ribbon functions are the image of the basis $`H_{\alpha}` under the linear map
$`H_{\alpha} \mapsto R_{\alpha}`. -/
private noncomputable def toRibbon : NoncommSymmetricFunction R →ₗ[R] NoncommSymmetricFunction R :=
  (basisHsymm R).constr R fun α => ribbon R α.2

/-- The inverse of {name}`toRibbon`: $`H_{\alpha} \mapsto \sum_{\beta} H_{\beta}`, over the $`\beta`
that $`\alpha` refines. -/
private noncomputable def ofRibbon : NoncommSymmetricFunction R →ₗ[R] NoncommSymmetricFunction R :=
  (basisHsymm R).constr R fun α =>
    ∑ β : Composition α.1 with β.boundaries ⊆ α.2.boundaries, hsymmComposition R β

private theorem toRibbon_hsymmComposition {n : ℕ} (α : Composition n) :
    toRibbon R (hsymmComposition R α) = ribbon R α := by
  rw [← basisHsymm_apply R ⟨n, α⟩, toRibbon, Module.Basis.constr_basis]

private theorem ofRibbon_hsymmComposition {n : ℕ} (α : Composition n) :
    ofRibbon R (hsymmComposition R α) =
      ∑ β : Composition n with β.boundaries ⊆ α.boundaries, hsymmComposition R β := by
  rw [← basisHsymm_apply R ⟨n, α⟩, ofRibbon, Module.Basis.constr_basis]

private theorem toRibbon_comp_ofRibbon : toRibbon R ∘ₗ ofRibbon R = LinearMap.id := by
  refine (basisHsymm R).ext fun α => ?_
  rw [LinearMap.comp_apply, basisHsymm_apply, ofRibbon_hsymmComposition, map_sum,
    LinearMap.id_apply, hsymmComposition_eq_sum_ribbon]
  exact Finset.sum_congr rfl fun β _ => toRibbon_hsymmComposition R β

private theorem ofRibbon_comp_toRibbon : ofRibbon R ∘ₗ toRibbon R = LinearMap.id := by
  refine (basisHsymm R).ext fun α => ?_
  rw [LinearMap.comp_apply, basisHsymm_apply, toRibbon_hsymmComposition, LinearMap.id_apply,
    ribbon_def, map_sum]
  simp_rw [map_smul, ofRibbon_hsymmComposition, Finset.smul_sum,
    Composition.sum_sum_boundaries_subset_comm α.2 fun β γ =>
      (-1 : R) ^ (α.2.length - β.length) • hsymmComposition R γ, ← Finset.sum_smul,
    Composition.sum_neg_one_pow_length_sub_length_right, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

/-- *The ribbon basis* $`R_{\alpha}` of $`\operatorname{NSym}`, indexed by the compositions of all
sizes. -/
noncomputable def basisRibbon :
    Module.Basis (Σ n, Composition n) R (NoncommSymmetricFunction R) :=
  (basisHsymm R).map
    (LinearEquiv.ofLinearMap (toRibbon R) (ofRibbon R) (toRibbon_comp_ofRibbon R)
      (ofRibbon_comp_toRibbon R))

/-- *The basis vector of {name}`TauCeti.NoncommSymmetricFunction.basisRibbon` at {lean}`α` is
$`R_{\alpha}`.* -/
@[simp]
theorem basisRibbon_apply (α : Σ n, Composition n) : basisRibbon R α = ribbon R α.2 := by
  rw [basisRibbon, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap, basisHsymm_apply,
    toRibbon_hsymmComposition]

/-- *The ribbon coordinates of a ribbon function*: $`R_{\alpha}` is the basis vector of index
{lean}`α`. -/
@[simp]
theorem basisRibbon_repr_ribbon {n : ℕ} (α : Composition n) :
    (basisRibbon R).repr (ribbon R α) = Finsupp.single ⟨n, α⟩ 1 := by
  rw [← basisRibbon_apply R ⟨n, α⟩, Module.Basis.repr_self]

/-- *The ribbon coordinates of a complete product*: the coordinate of $`H_{\alpha}` at $`R_{\beta}`
is $`1` if {lean}`α` refines {lean}`β` and $`0` otherwise. -/
@[simp]
theorem basisRibbon_repr_hsymmComposition {n : ℕ} (α β : Composition n) :
    (basisRibbon R).repr (hsymmComposition R α) ⟨n, β⟩ =
      if β.boundaries ⊆ α.boundaries then 1 else 0 := by
  classical
  simp [hsymmComposition_eq_sum_ribbon, Finsupp.single_apply]

/-- *The coordinates of a ribbon function in the basis $`H_{\alpha}`*: the coordinate of
$`R_{\alpha}` at $`H_{\beta}` is $`(-1)^{\mathcal{l}(\alpha) - \mathcal{l}(\beta)}` if {lean}`α`
refines {lean}`β` and $`0` otherwise. -/
@[simp]
theorem basisHsymm_repr_ribbon {n : ℕ} (α β : Composition n) :
    (basisHsymm R).repr (ribbon R α) ⟨n, β⟩ =
      if β.boundaries ⊆ α.boundaries then (-1) ^ (α.length - β.length) else 0 := by
  classical
  simp [ribbon_def, Finsupp.single_apply]

/-- *The ribbon function of a single part* is the complete homogeneous function:
$`R_n = H_n`. -/
@[simp]
theorem ribbon_single {n : ℕ} (h : 0 < n) : ribbon R (Composition.single n h) = hsymm R n := by
  rw [ribbon_def, Finset.sum_eq_single_of_mem (Composition.single n h) (by simp),
    Nat.sub_self, pow_zero, one_smul, hsymmComposition_single]
  intro β hβ hne
  refine absurd ((Composition.eq_single_iff_length h).2 ?_) hne
  have h₁ := Composition.length_le_length_of_boundaries_subset (Finset.mem_filter.1 hβ).2
  have h₂ := β.length_pos_of_pos h
  rw [Composition.single_length] at h₁
  omega

/-- *The ribbon function of the empty composition* is $`1`: $`R_{\emptyset} = H_{\emptyset} = 1`. -/
@[simp]
theorem ribbon_of_composition_zero (α : Composition 0) : ribbon R α = 1 := by
  have hα : ∀ β : Composition 0, β = α := fun β =>
    Composition.ext (by rw [β.blocks_eq_nil.2 rfl, α.blocks_eq_nil.2 rfl])
  rw [ribbon_def, Finset.sum_eq_single_of_mem α (by simp) fun β _ hβ => absurd (hα β) hβ,
    Nat.sub_self, pow_zero, one_smul, hsymmComposition_def, α.blocks_eq_nil.2 rfl]
  simp

/-- *The product rule of the ribbon functions*: for nonempty compositions {lean}`α` and {lean}`β`,
$`R_{\alpha} R_{\beta} = R_{\alpha \cdot \beta} + R_{\alpha \odot \beta}`, with
$`\alpha \cdot \beta` the concatenation and $`\alpha \odot \beta` the near-concatenation, which adds
the last part of {lean}`α` to the first part of {lean}`β`. -/
theorem ribbon_mul_ribbon {m n : ℕ} (α : Composition m) (β : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    ribbon R α * ribbon R β = ribbon R (α.append β) + ribbon R (α.nearAppend β) := by
  rw [ribbon_def, ribbon_def, Finset.sum_mul_sum, ribbon_def, ribbon_def,
    Composition.sum_boundaries_subset_append α β hm hn,
    Composition.sum_boundaries_subset_nearAppend α β hm hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hγα := Composition.length_le_length_of_boundaries_subset (Finset.mem_filter.1 hγ).2
  have hδβ := Composition.length_le_length_of_boundaries_subset (Finset.mem_filter.1 hδ).2
  have hγ₀ := γ.length_pos_of_pos (Nat.pos_of_ne_zero hm)
  have hδ₀ := δ.length_pos_of_pos (Nat.pos_of_ne_zero hn)
  -- The three signs are `ε`, `-ε` and `ε` for `ε = (-1)^(ℓ(α) - ℓ(γ)) (-1)^(ℓ(β) - ℓ(δ))`.
  have h₁ : α.length + β.length - (γ.length + δ.length) =
      α.length - γ.length + (β.length - δ.length) := by omega
  have h₂ : α.length + β.length - (γ.length + δ.length - 1) =
      α.length - γ.length + (β.length - δ.length) + 1 := by omega
  have h₃ : α.length + β.length - 1 - (γ.length + δ.length - 1) =
      α.length - γ.length + (β.length - δ.length) := by omega
  rw [smul_mul_smul_comm, ← hsymmComposition_append, Composition.length_append,
    Composition.length_append, Composition.length_nearAppend _ _ hm hn,
    Composition.length_nearAppend _ _ hm hn, ← pow_add, h₁, h₂, h₃, pow_succ, mul_neg_one,
    neg_smul, add_assoc, neg_add_cancel, add_zero]

/-- $`R_{1,1} = H_1 H_1 - H_2`, from the product rule $`R_1 R_1 = R_{1,1} + R_2`. -/
theorem ribbon_ones_two :
    ribbon R (Composition.ones 2) = hsymm R 1 * hsymm R 1 - hsymm R 2 := by
  have h := ribbon_mul_ribbon R (Composition.single 1 one_pos) (Composition.single 1 one_pos)
    one_ne_zero one_ne_zero
  have happ : (Composition.single 1 one_pos).append (Composition.single 1 one_pos) =
      Composition.ones 2 := Composition.ext rfl
  rw [ribbon_single, happ, Composition.single_nearAppend_single, ribbon_single] at h
  rw [h, add_sub_cancel_right]

end NoncommSymmetricFunction

end TauCeti
