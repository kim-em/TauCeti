/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Reduction
public import TauCeti.RepresentationTheory.Lattice
-- Non-public: `IsSMulRegular.submodule` is used only in proofs.
import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Reductions of stable lattices

Let $`O` be a discrete valuation ring with fraction field $`K` and residue field $`k`, and $`G` a
monoid. The *reduction* of a $`G`-stable $`O`-lattice $`L` is the representation $`k \otimes_O L` of
$`G` over $`k`, with class {name}`TauCeti.reductionK0` $`k` in the Grothendieck group $`G_0(k[G])`
of finitely generated $`k[G]`-modules.

Different lattices can have non-isomorphic reductions, but the class of the reduction does not
depend on the lattice ({forward}`TauCeti.reductionK0_residueField_eq_of_nonempty_equiv_baseChange`):
two $`G`-stable lattices, finitely generated and torsion-free over $`O`, whose scalar extensions to
$`K` are equivalent have reductions with the same class. For two full lattices in the same
representation $`\rho` over $`K` this is
{forward}`TauCeti.reductionK0_residueField_eq_of_isFullLattice`; such lattices exist when $`G` is
finite ({name}`TauCeti.exists_isFullLattice_subrepresentation`). So the reduction class depends only
on the representation over $`K`; together with additivity for products of lattices
({forward}`TauCeti.reductionK0_prod_subrepresentation`, proved below) and along short exact
sequences (proved in the decomposition-map file), this yields the decomposition map
$`G_0(K[G]) \to G_0(k[G])` of modular representation theory.

The argument is Serre's. Clearing denominators in an equivalence
$`K \otimes_O L_1 \simeq K \otimes_O L_2`
({name}`Representation.Equiv.exists_intertwiningMap_comp_eq_smul`) embeds $`L_1` in $`L_2` with
image containing $`\varpi^n L_2`, for a uniformizer $`\varpi`. Between $`L_1` and $`L_2` lies the
chain of $`G`-stable lattices $`L_1 + \varpi^i L_2`, each containing $`\varpi` times the next one
({forward}`TauCeti.reductionK0_eq_of_pow_smul_le`). For a single step $`\varpi T \le P \le T`, the
inclusion $`a : P \to T` and multiplication by $`\varpi`, $`b : T \to P`, compose in both orders to
$`\varpi`. Their reductions modulo $`\varpi` therefore form a periodic exact sequence
$`k \otimes P \to k \otimes T \to k \otimes P \to k \otimes T`
({name}`LinearMap.exact_lTensor_of_ker_eq_span_singleton`), so each of $`[k \otimes P]` and
$`[k \otimes T]` is the sum of the classes of the images of the two reduced maps
({forward}`TauCeti.reductionK0_eq_of_comp_eq_smul`).

For $`O = \mathbb{Z}` (not a discrete valuation ring) the same independence is
{name (scope := "TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Lattice")}`TauCeti.reductionK0_eq_of_nonempty_equiv_baseChange_rat`,
proved through the lattice defect. For continuous representations over a field with a valuative
topology, stable lattices are the integral models
{name (scope := "TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic")}`TauCeti.GaloisLattice.IntegralModel`;
the lattices here carry no topology, and $`K` is the fraction field of an arbitrary discrete
valuation ring, with no completeness needed.

## Main results

* {forward}`TauCeti.reductionK0_eq_of_comp_eq_smul`: intertwining maps composing in both orders to a
  regular scalar $`r` give reductions modulo $`r` with the same class.
* {forward}`TauCeti.reductionK0_eq_of_pow_smul_le`: two $`G`-stable submodules $`P \le Q` with
  $`r^n Q \le P` have reductions with the same class.
* {forward}`TauCeti.reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal`: over a
  discrete valuation ring, lattices with equivalent scalar extensions to the fraction field
  have reductions to any commutative $`O`-algebra $`k` whose structure map is surjective
  with kernel the maximal ideal with the same class.
* {forward}`TauCeti.reductionK0_residueField_eq_of_nonempty_equiv_baseChange`: over a discrete
  valuation ring, lattices with equivalent scalar extensions to the fraction field have reductions
  to the residue field with the same class.
* {forward}`TauCeti.reductionK0_residueField_eq_of_isFullLattice`: two $`G`-stable full lattices in
  the same representation have reductions with the same class.

## Attribution

The general-residue-ring invariance theorem
{forward}`TauCeti.reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal`
is ported from PaperLib:
[PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean)
in google-deepmind/formal-papers (commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6),
licensed under the Apache License 2.0.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2.
* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge University Press (2016),
  Theorem 9.4.8.
-/

public section

open TensorProduct

namespace TauCeti

open scoped MonoidAlgebra Pointwise
open _root_.Representation (IntertwiningMap)

universe u

variable {O G : Type u} [CommRing O] [Monoid G]
  {M N : Type u} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
  {ρ : Representation O G M} {σ : Representation O G N}

/-! ### Reductions of representations over a commutative ring -/

section Reduction

variable {k : Type u} [CommRing k] [Algebra O k]

/-- *Reductions along a factorization of a scalar.* Let $`a : \rho \to \sigma` and
$`b : \sigma \to \rho` be intertwining maps composing in both orders to multiplication by {lean}`r`,
with {lean}`r` regular on {lean}`M` and on {lean}`N`, and let {lean}`k` be an {lean}`O`-algebra
whose structure map is surjective with kernel $`(r)`. Then the reductions $`k \otimes_O M` and
$`k \otimes_O N` have the same class in $`G_0(k[G])`, although they need not be isomorphic. -/
theorem reductionK0_eq_of_comp_eq_smul {r : O} (hk : Function.Surjective (algebraMap O k))
    (hker : RingHom.ker (algebraMap O k) = Ideal.span {r}) [Module.Finite k (k ⊗[O] M)]
    [Module.Finite k (k ⊗[O] N)] (a : IntertwiningMap ρ σ) (b : IntertwiningMap σ ρ)
    (hab : ∀ w, a (b w) = r • w) (hba : ∀ v, b (a v) = r • v) (hM : IsSMulRegular M r)
    (hN : IsSMulRegular N r) :
    reductionK0 k ρ = reductionK0 k σ := by
  have hab' : a.toLinearMap ∘ₗ b.toLinearMap = r • LinearMap.id := LinearMap.ext hab
  have hba' : b.toLinearMap ∘ₗ a.toLinearMap = r • LinearMap.id := LinearMap.ext hba
  let A := IntertwiningMap.equivLinearMapAsModule _ _ (a.baseChange k)
  let B := IntertwiningMap.equivLinearMapAsModule _ _ (b.baseChange k)
  have hBA : Function.Exact B A := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.exact_lTensor_of_ker_eq_span_singleton hk hker _ _ hab' hba' hM
  have hAB : Function.Exact A B := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.exact_lTensor_of_ker_eq_span_singleton hk hker _ _ hba' hab' hN
  -- Each class is the sum of the classes of the images of `k ⊗ a` and `k ⊗ b`.
  -- The module types are given explicitly: the instances of `Representation.asModule` used by
  -- `equivLinearMapAsModule` differ syntactically from those `FGModuleCat.of` asks for.
  rw [reductionK0_def, reductionK0_def,
    exactK0_of_eq_range_add_range (M := (σ.baseChange k).asModule)
      (N := (ρ.baseChange k).asModule) (P := (σ.baseChange k).asModule) _ hBA,
    exactK0_of_eq_range_add_range (M := (ρ.baseChange k).asModule)
      (N := (σ.baseChange k).asModule) (P := (ρ.baseChange k).asModule) _ hAB, add_comm]

variable (k)

/-- *Reductions of nested stable submodules.* Let {lean}`r` be regular on {lean}`N` and {lean}`k` an
{lean}`O`-algebra whose structure map is surjective with kernel $`(r)`. For {lean}`G`-stable
submodules $`P \le Q` of {lean}`N` with $`r^n Q \le P`, the reductions $`k \otimes_O P` and
$`k \otimes_O Q` have the same class in $`G_0(k[G])`. -/
theorem reductionK0_eq_of_pow_smul_le [IsNoetherianRing O] [Module.Finite O N] {r : O}
    (hk : Function.Surjective (algebraMap O k))
    (hker : RingHom.ker (algebraMap O k) = Ideal.span {r}) (hN : IsSMulRegular N r) (n : ℕ) :
    ∀ {P Q : Subrepresentation σ}, P ≤ Q → r ^ n • Q.toSubmodule ≤ P.toSubmodule →
      reductionK0 k P.toRepresentation = reductionK0 k Q.toRepresentation := by
  -- Induction on `n`: the submodule `P + rⁿ⁻¹ Q` is one step from `P` and `n - 1` steps from `Q`.
  induction n with
  | zero =>
    intro P Q hPQ hQP
    rw [pow_zero, one_smul, Subrepresentation.toSubmodule_le_toSubmodule] at hQP
    obtain rfl : P = Q := le_antisymm hPQ hQP
    rfl
  | succ n ih =>
    intro P Q hPQ hQP
    -- `rⁿ Q` is a subrepresentation, and so is `T = P + rⁿ Q`, with `r T ≤ P` and `rⁿ Q ≤ T`.
    let S : Subrepresentation σ :=
      ⟨r ^ n • Q.toSubmodule, fun g v hv ↦ by
        obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
        rw [map_smul]
        exact Submodule.smul_mem_pointwise_smul _ _ _ (Q.apply_mem_toSubmodule g hw)⟩
    let T := P ⊔ S
    have hrT : r • T.toSubmodule ≤ P.toSubmodule := by
      rw [Subrepresentation.toSubmodule_sup, Submodule.smul_sup', smul_smul, ← pow_succ']
      exact sup_le (Submodule.smul_le_self_of_tower _ _) hQP
    have hTQ : T ≤ Q := sup_le hPQ <|
      Subrepresentation.toSubmodule_le_toSubmodule.mp (Submodule.smul_le_self_of_tower _ _)
    have hPT : P.toSubmodule ≤ T.toSubmodule :=
      Subrepresentation.toSubmodule_le_toSubmodule.mpr le_sup_left
    -- The inclusion `P → T` and multiplication by `r` from `T` to `P` compose to `r`.
    let a : IntertwiningMap P.toRepresentation T.toRepresentation :=
      ⟨Submodule.inclusion hPT, fun g ↦ rfl⟩
    let b : IntertwiningMap T.toRepresentation P.toRepresentation :=
      ⟨(r • T.toSubmodule.subtype).codRestrict P.toSubmodule fun v ↦
        hrT (Submodule.smul_mem_pointwise_smul _ _ _ v.property), fun g ↦
        LinearMap.ext fun v ↦ Subtype.ext <| by simp⟩
    have hab (w : T.toSubmodule) : a (b w) = r • w := Subtype.ext <| by
      simp [a, b, ← IntertwiningMap.toLinearMap_apply]
    have hba (v : P.toSubmodule) : b (a v) = r • v := Subtype.ext <| by
      simp [a, b, ← IntertwiningMap.toLinearMap_apply]
    exact (reductionK0_eq_of_comp_eq_smul hk hker a b hab hba
      (IsSMulRegular.submodule P.toSubmodule r hN)
      (IsSMulRegular.submodule T.toSubmodule r hN)).trans (ih hTQ le_sup_right)

/-- *The reduction class of a product of subrepresentations.* For subrepresentations {lean}`Lρ` and
{lean}`Lσ` whose reductions {lean}`k ⊗[O] Lρ.toSubmodule` and {lean}`k ⊗[O] Lσ.toSubmodule` are
finitely generated over {lean}`k`, the reduction class of the product subrepresentation is the sum
of the reduction classes of the factors. -/
theorem reductionK0_prod_subrepresentation (Lρ : Subrepresentation ρ)
    (Lσ : Subrepresentation σ) [Module.Finite k (k ⊗[O] ↥Lρ.toSubmodule)]
    [Module.Finite k (k ⊗[O] ↥Lσ.toSubmodule)] :
    letI : Module.Finite k (k ⊗[O] (↥Lρ.toSubmodule × ↥Lσ.toSubmodule)) :=
      Module.Finite.equiv (TensorProduct.prodRight O k k ↥Lρ.toSubmodule ↥Lσ.toSubmodule).symm
    letI : Module.Finite k (k ⊗[O] ↥(Lρ.prod Lσ).toSubmodule) :=
      Module.Finite.equiv ((Lρ.prodEquivProd Lσ).toLinearEquiv.baseChange O k _ _).symm
    reductionK0 k (Lρ.prod Lσ).toRepresentation =
      reductionK0 k Lρ.toRepresentation + reductionK0 k Lσ.toRepresentation := by
  have : Module.Finite k (k ⊗[O] (↥Lρ.toSubmodule × ↥Lσ.toSubmodule)) :=
    Module.Finite.equiv (TensorProduct.prodRight O k k ↥Lρ.toSubmodule ↥Lσ.toSubmodule).symm
  have : Module.Finite k (k ⊗[O] ↥(Lρ.prod Lσ).toSubmodule) :=
    Module.Finite.equiv ((Lρ.prodEquivProd Lσ).toLinearEquiv.baseChange O k _ _).symm
  exact (reductionK0_congr k (Lρ.prodEquivProd Lσ)).trans (reductionK0_prod k _ _)

end Reduction

/-! ### Lattices over a discrete valuation ring -/

/-- *The reduction of a stable lattice is well defined in $`G_0(k[G])`, for a general residue ring.*
Let {lean}`O` be a discrete valuation ring with fraction field {lean}`K`, let {lean}`k` be a
commutative ring, and let $`O \to k` be a surjective ring homomorphism whose kernel is the maximal
ideal of {lean}`O`. Let {lean}`ρ` and {lean}`σ` be representations of {lean}`G` on finitely
generated torsion-free {lean}`O`-modules, for instance {lean}`G`-stable lattices, whose scalar
extensions to {lean}`K` are equivalent. Then the reductions $`k \otimes_O M` and $`k \otimes_O N`
have the same class in $`G_0(k[G])`. They need not be isomorphic.

This is the general form ported from PaperLib:
[PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean)
in google-deepmind/formal-papers (commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6),
licensed under the Apache License 2.0. The residue-field case
{forward}`TauCeti.reductionK0_residueField_eq_of_nonempty_equiv_baseChange` is a corollary. -/
theorem reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal
    [IsDomain O] [IsDiscreteValuationRing O] (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] {k : Type u} [CommRing k] [Algebra O k]
    [Module.Finite O M] [Module.IsTorsionFree O M] [Module.Finite O N]
    [Module.IsTorsionFree O N]
    (hk : Function.Surjective (algebraMap O k))
    (h : Nonempty ((ρ.baseChange K).Equiv (σ.baseChange K)))
    (hker_max : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O) :
    reductionK0 k ρ = reductionK0 k σ := by
  obtain ⟨e⟩ := h
  -- Clear denominators: `f' ∘ f` and `f ∘ f'` are multiplication by some `s ≠ 0`.
  obtain ⟨f, f', s, hf'f, hff'⟩ := e.exists_intertwiningMap_comp_eq_smul (nonZeroDivisors O)
    (fun s ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero s))
    (fun s ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero s))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hs⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.coe_ne_zero s) hϖ
  have hker : RingHom.ker (algebraMap O k) = Ideal.span {ϖ} := by
    rw [hker_max, hϖ.maximalIdeal_eq]
  have hf : Function.Injective f := fun v w hvw ↦
    IsSMulRegular.of_ne_zero (M := M) (nonZeroDivisors.coe_ne_zero s) <| by
      simp only [← hf'f, hvw]
  -- The image of `f` contains `ϖⁿ N`, so it is joined to `N` by a chain of lattices.
  have hle : ϖ ^ n • (⊤ : Subrepresentation σ).toSubmodule ≤ f.range.toSubmodule := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    refine ⟨f' ((u⁻¹ : Oˣ) • x), ?_⟩
    simp [hff', hs, mul_comm (u : O), mul_smul, ← Units.smul_def]
  let eρ : ρ.Equiv f.range.toRepresentation :=
    .mk (LinearEquiv.ofInjective f.toLinearMap hf) fun g ↦
      -- `ofInjective` sends `v` to `f v` and the range acts through `σ`; both hold by `rfl`
      -- (`LinearEquiv.ofInjective_apply`, `Subrepresentation.coe_toRepresentation_apply`), but
      -- `simp` cannot rewrite with them here, as the codomain `f.range.toSubmodule` is
      -- `LinearMap.range f.toLinearMap` only after unfolding `IntertwiningMap.range`.
      LinearMap.ext fun v ↦ Subtype.ext <| by
        change f (ρ g v) = σ g (f v)
        exact f.isIntertwining _ _ g v
  let eσ : (⊤ : Subrepresentation σ).toRepresentation.Equiv σ :=
    .mk Submodule.topEquiv fun g ↦ rfl
  exact (reductionK0_congr k eρ).trans <|
    (reductionK0_eq_of_pow_smul_le k hk hker
      (.of_ne_zero hϖ.ne_zero) n le_top hle).trans (reductionK0_congr k eσ)

/-- *The reduction of a stable lattice is well defined in $`G_0(k[G])`.* Let {lean}`O` be a discrete
valuation ring with fraction field {lean}`K` and residue field $`k`, and let {lean}`ρ` and {lean}`σ`
be representations of {lean}`G` on finitely generated torsion-free {lean}`O`-modules, for instance
{lean}`G`-stable lattices, whose scalar extensions to {lean}`K` are equivalent. Then the reductions
$`k \otimes_O M` and $`k \otimes_O N` have the same class in $`G_0(k[G])`. They need not be
isomorphic. -/
theorem reductionK0_residueField_eq_of_nonempty_equiv_baseChange [IsDomain O]
    [IsDiscreteValuationRing O] (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    [Module.Finite O M] [Module.IsTorsionFree O M] [Module.Finite O N] [Module.IsTorsionFree O N]
    (h : Nonempty ((ρ.baseChange K).Equiv (σ.baseChange K))) :
    reductionK0 (IsLocalRing.ResidueField O) ρ = reductionK0 (IsLocalRing.ResidueField O) σ :=
  reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal K
    IsLocalRing.residue_surjective h IsLocalRing.ker_residue

variable {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- *Lattices in equivalent representations have the same reduction class.* If {lean}`ρ` and
{lean}`σ` are equivalent representations of {lean}`G` over {lean}`K`, then the reductions of
{lean}`G`-stable full lattices in {lean}`ρ` and in {lean}`σ` have the same class in $`G_0(k[G])`. -/
theorem reductionK0_eq_of_equiv_of_isFullLattice {V W : Type u} [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O))
    [Lρ.toSubmodule.IsFullLattice K] [Lσ.toSubmodule.IsFullLattice K] (e : ρ.Equiv σ) :
    letI : Module.Finite O Lρ.toSubmodule := Submodule.IsLattice.finite K _
    letI : Module.Finite O Lσ.toSubmodule := Submodule.IsLattice.finite K _
    reductionK0 (IsLocalRing.ResidueField O) Lρ.toRepresentation =
      reductionK0 (IsLocalRing.ResidueField O) Lσ.toRepresentation := by
  let : Module.Finite O Lρ.toSubmodule := Submodule.IsLattice.finite K _
  let : Module.Finite O Lσ.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O Lρ.toSubmodule := Submodule.IsLattice.free K _
  have : Module.Free O Lσ.toSubmodule := Submodule.IsLattice.free K _
  have := Module.IsTorsionFree.trans_faithfulSMul O K V
  have := Module.IsTorsionFree.trans_faithfulSMul O K W
  exact reductionK0_residueField_eq_of_nonempty_equiv_baseChange K
    ⟨Lρ.rationalizationEquiv.trans (e.trans Lσ.rationalizationEquiv.symm)⟩

variable {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]

/-- *Stable full lattices in one representation have reductions with the same class.* Let {lean}`O`
be a discrete valuation ring with fraction field {lean}`K` and residue field $`k`, and {lean}`L₁`,
{lean}`L₂` two {lean}`G`-stable full {lean}`O`-lattices in a representation {lean}`ρ` over
{lean}`K`. Then $`[k \otimes_O L_1]` and $`[k \otimes_O L_2]` agree in $`G_0(k[G])`. -/
theorem reductionK0_residueField_eq_of_isFullLattice
    {V : Type u} [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
    {ρ : Representation K G V} (L₁ L₂ : Subrepresentation (ρ.restrictScalars O))
    [L₁.toSubmodule.IsFullLattice K] [L₂.toSubmodule.IsFullLattice K] :
    letI := Submodule.IsLattice.finite K L₁.toSubmodule
    letI := Submodule.IsLattice.finite K L₂.toSubmodule
    reductionK0 (IsLocalRing.ResidueField O) L₁.toRepresentation =
      reductionK0 (IsLocalRing.ResidueField O) L₂.toRepresentation :=
  reductionK0_eq_of_equiv_of_isFullLattice (O := O) (K := K) L₁ L₂ (Representation.Equiv.refl ρ)

end TauCeti
