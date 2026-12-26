/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Tensor
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Reduction
public import TauCeti.RepresentationTheory.TorsionBy
-- Non-public: `DistribMulActionHom.toIntertwiningMap` is used only in proofs.
import TauCeti.RepresentationTheory.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction classes and the lattice defect of a $`G`-module

Let $`G` be a monoid and $`k` a commutative ring, typically a field. A representation $`\rho` of
$`G` on an abelian group $`W` has a *reduction* $`k \otimes_{\mathbb{Z}} W`, with $`G` acting on the
second factor ({name}`Representation.baseChange`). When it is finitely generated over $`k`, for
instance because $`W` is a finitely generated abelian group, it has a class

$`\operatorname{reductionK0}(k, \rho) = [k \otimes_{\mathbb{Z}} W] \in G_0(k[G])`

in the exact Grothendieck group of finitely generated $`k[G]`-modules. The class and its basic
API are defined, for a representation over any commutative ring, in a separate file.

For a $`G`-module $`V` (an abelian group with a distributive $`G`-action) and a natural number
$`\mathcal{l}` such that $`V / \ell V` and the $`\mathcal{l}`-torsion $`V[\mathcal{l}]` are finite,
the *lattice defect* is

$`\operatorname{latticeDefect}(k, G, \ell, V) = [k \otimes_{\mathbb{Z}} (V / \ell V)] - [k \otimes_{\mathbb{Z}} V[\ell]] \in G_0(k[G])`.

Here $`V / \ell V` is $`\operatorname{QuotSMulTop}(\ell, V)` and $`V[\mathcal{l}]` is
{name}`Submodule.torsionBy` over ℤ of V and ℓ, with the $`G`-actions
{name}`Representation.quotSMulTop` and {name}`Representation.torsionBy`. At
$`k = \mathbb{F}_{\mathcal{l}}` the defect is $`[V / \ell V] - [V[\ell]]`, the invariant of
Neukirch–Schmidt–Wingberg (7.3.3).

Its main property is *additivity* ({forward}`TauCeti.latticeDefect_add_of_exact`): for a prime
$`\mathcal{l}` and a short exact sequence $`0 \to A \to B \to C \to 0` of $`G`-modules, the defect
of $`B` is the sum of the defects of $`A` and $`C`. The snake lemma for multiplication by
$`\mathcal{l}` gives the six-term exact sequence of representations

$`0 \to A[\ell] \to B[\ell] \to C[\ell] \to A / \ell A \to B / \ell B \to C / \ell C \to 0`

({name}`Representation.IntertwiningMap.torsionByδ`). Every term is killed by $`\mathcal{l}`, so
tensoring over $`\mathbb{Z}` with $`k` keeps it exact, although $`k` need not be flat over
$`\mathbb{Z}` ({name}`TauCeti.lTensor_exact_of_isTorsionBy`). Along a six-term exact sequence of
finitely generated $`k[G]`-modules the odd-indexed and even-indexed classes have the same sum
({name}`TauCeti.exactK0_add_add_eq_add_add_of_exact`), and the six classes regroup into the three
defects. Neither the characteristic of $`k` nor finiteness of $`G` is used.

## Main definitions

* {forward}`TauCeti.latticeDefect`: the class
  $`[k \otimes_{\mathbb{Z}} (V / \ell V)] - [k \otimes_{\mathbb{Z}} V[\ell]]`.

## Main results

* {forward}`TauCeti.reductionK0_quotSMulTop`: in characteristic $`\mathcal{l}`, the reduction class
  of $`W / \ell W` is that of $`W`.
* {forward}`TauCeti.latticeDefect_eq_reductionK0_sub`: in characteristic $`\mathcal{l}`, the lattice
  defect is $`[k \otimes_{\mathbb{Z}} V] - [k \otimes_{\mathbb{Z}} V[\ell]]`.
* {forward}`TauCeti.latticeDefect_add_of_exact`: additivity of the lattice defect.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  §VII.3, (7.3.3).
-/

public section

namespace TauCeti

open Function TensorProduct
open _root_.Representation (IntertwiningMap)
open scoped MonoidAlgebra

-- The `ℤ`-module structures on submodules, quotients and tensor products agree with the canonical
-- one of an abelian group, but not definitionally; prefer the structural ones, as the torsion and
-- reduction representations do.
attribute [local instance high] Submodule.module Submodule.Quotient.module TensorProduct.instModule

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G]

/-- *The reduction of $`W / \ell W` is that of {lean}`W`* in characteristic {lean}`ℓ`: the reduction
classes of {lean}`ρ.quotSMulTop ℓ` and of {lean}`ρ` agree. Here $`k \otimes_{\mathbb{Z}} W` is
finitely generated over {lean}`k` as soon as $`k \otimes_{\mathbb{Z}} (W / \ell W)` is, even when
{lean}`W` is not. -/
theorem reductionK0_quotSMulTop (ℓ : ℕ) [CharP k ℓ] {W : Type u} [AddCommGroup W] [Module ℤ W]
    [Module.Finite k (k ⊗[ℤ] QuotSMulTop (ℓ : ℤ) W)] (ρ : Representation ℤ G W) :
    haveI : Module.Finite k (k ⊗[ℤ] W) :=
      Module.Finite.equiv
        (ρ.baseChangeQuotSMulTopEquiv (A := k) (r := (ℓ : ℤ)) (by simp)).symm.toLinearEquiv
    reductionK0 k (ρ.quotSMulTop ℓ) = reductionK0 k ρ :=
  haveI : Module.Finite k (k ⊗[ℤ] W) :=
    Module.Finite.equiv
      (ρ.baseChangeQuotSMulTopEquiv (A := k) (r := (ℓ : ℤ)) (by simp)).symm.toLinearEquiv
  reductionK0_congr_baseChange k (ρ.baseChangeQuotSMulTopEquiv (by simp)).symm

/-! ### The six-term sequence of reductions -/

section SixTerm

variable {W W' : Type u} [AddCommGroup W] [Module ℤ W] [AddCommGroup W'] [Module ℤ W']

/-- The module $`k \otimes_{\mathbb{Z}} W` of the reduction of a representation {lean}`ρ` on
{lean}`W`. -/
private abbrev reductionModule (ρ : Representation ℤ G W) : Type u :=
  (Representation.baseChange k ρ).asModule

/-- The $`k[G]`-linear map between the reductions induced by an intertwining map. -/
private noncomputable abbrev reductionLinearMap {ρ : Representation ℤ G W}
    {σ : Representation ℤ G W'} (f : IntertwiningMap ρ σ) :
    reductionModule k ρ →ₗ[k[G]] reductionModule k σ :=
  IntertwiningMap.equivLinearMapAsModule _ _ (f.baseChange k)

variable (ℓ : ℕ) [Fact ℓ.Prime] {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module ℤ V₁]
  [AddCommGroup V₂] [Module ℤ V₂] [AddCommGroup V₃] [Module ℤ V₃] {ρ₁ : Representation ℤ G V₁}
  {ρ₂ : Representation ℤ G V₂} {ρ₃ : Representation ℤ G V₃} {f : IntertwiningMap ρ₁ ρ₂}
  {g : IntertwiningMap ρ₂ ρ₃}

/-- *The Euler relation of the reduced torsion–reduction sequence.* For a short exact sequence
$`0 \to V_1 \to V_2 \to V_3 \to 0` of representations on abelian groups, tensoring the six-term
sequence
$`0 \to V_1[\ell] \to V_2[\ell] \to V_3[\ell] \to V_1 / \ell V_1 \to V_2 / \ell V_2 \to V_3 / \ell V_3 \to 0`
with {lean}`k` keeps it exact, since all its terms are killed by {lean}`ℓ`; so its odd-indexed and
even-indexed reduction classes have the same sum. -/
private theorem reductionK0_six_term (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    [Module.Finite ℤ (Submodule.torsionBy ℤ V₁ ℓ)] [Module.Finite ℤ (Submodule.torsionBy ℤ V₂ ℓ)]
    [Module.Finite ℤ (Submodule.torsionBy ℤ V₃ ℓ)] [Module.Finite ℤ (QuotSMulTop (ℓ : ℤ) V₁)]
    [Module.Finite ℤ (QuotSMulTop (ℓ : ℤ) V₂)] [Module.Finite ℤ (QuotSMulTop (ℓ : ℤ) V₃)] :
    reductionK0 k (ρ₁.torsionBy ℓ) + reductionK0 k (ρ₃.torsionBy ℓ) +
        reductionK0 k (ρ₂.quotSMulTop ℓ) =
      reductionK0 k (ρ₂.torsionBy ℓ) + reductionK0 k (ρ₁.quotSMulTop ℓ) +
        reductionK0 k (ρ₃.quotSMulTop ℓ) := by
  have htors {M : Type u} [AddCommGroup M] [Module ℤ M] :
      Module.IsTorsionBy ℤ (Submodule.torsionBy ℤ M ℓ) (ℓ : ℤ) :=
    Submodule.torsionBy_isTorsionBy _
  -- Exactness of each of the five reduced maps, from the tensored snake sequence.
  have h₁ : Injective (reductionLinearMap k (f.torsionBy ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy]
    exact LinearMap.lTensor_injective_of_isTorsionBy k _ ℓ (injective_torsionByMap hf) htors
  have h₁₂ : Exact (reductionLinearMap k (f.torsionBy ℓ))
      (reductionLinearMap k (g.torsionBy ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy, IntertwiningMap.toLinearMap_torsionBy]
    exact lTensor_exact_of_isTorsionBy k ℓ (exact_torsionByMap hfg hf) htors
  have h₂₃ : Exact (reductionLinearMap k (g.torsionBy ℓ))
      (reductionLinearMap k (IntertwiningMap.torsionByδ (ℓ : ℤ) hfg hf hg)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy, IntertwiningMap.toLinearMap_torsionByδ]
    exact lTensor_exact_torsionByMap_torsionByδ k ℓ hfg hf hg
  have h₃₄ : Exact (reductionLinearMap k (IntertwiningMap.torsionByδ (ℓ : ℤ) hfg hf hg))
      (reductionLinearMap k (f.quotSMulTop ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionByδ, IntertwiningMap.toLinearMap_quotSMulTop]
    exact lTensor_exact_torsionByδ_quotSMulTop_map k ℓ hfg hf hg
  have h₄₅ : Exact (reductionLinearMap k (f.quotSMulTop ℓ))
      (reductionLinearMap k (g.quotSMulTop ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_quotSMulTop, IntertwiningMap.toLinearMap_quotSMulTop]
    exact lTensor_exact k (QuotSMulTop.map_exact _ hfg hg) (QuotSMulTop.map_surjective _ hg)
  have h₅ : Surjective (reductionLinearMap k (g.quotSMulTop ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_quotSMulTop]
    exact LinearMap.lTensor_surjective k (QuotSMulTop.map_surjective _ hg)
  -- The module types are given explicitly: the instances of `Representation.asModule` used by
  -- `reductionLinearMap` differ syntactically from those `FGModuleCat.of` asks for.
  simp only [reductionK0_def]
  exact exactK0_add_add_eq_add_add_of_exact (R := k[G])
    (M₁ := reductionModule k (ρ₁.torsionBy ℓ)) (M₂ := reductionModule k (ρ₂.torsionBy ℓ))
    (M₃ := reductionModule k (ρ₃.torsionBy ℓ)) (M₄ := reductionModule k (ρ₁.quotSMulTop ℓ))
    (M₅ := reductionModule k (ρ₂.quotSMulTop ℓ)) (M₆ := reductionModule k (ρ₃.quotSMulTop ℓ))
    h₁ h₁₂ h₂₃ h₃₄ h₄₅ h₅

end SixTerm

/-! ### The lattice defect -/

section Defect

variable (G) (ℓ : ℕ)

/-- *The lattice defect* $`[k \otimes_{\mathbb{Z}} (V / \ell V)] - [k \otimes_{\mathbb{Z}} V[\ell]]`
of a {lean}`G`-module {lean}`V` with $`V / \ell V` and $`V[\mathcal{l}]` finite, in $`G_0(k[G])`. At
$`k = \mathbb{F}_{\mathcal{l}}` it is $`[V / \ell V] - [V[\ell]]`; it is additive in short exact
sequences ({forward}`TauCeti.latticeDefect_add_of_exact`). -/
noncomputable def latticeDefect (V : Type u) [AddCommGroup V] [DistribMulAction G V]
    [Finite (QuotSMulTop (ℓ : ℤ) V)] [Finite (Submodule.torsionBy ℤ V ℓ)] :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  haveI := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
  haveI := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ V ℓ)
  reductionK0 k ((Representation.ofDistribMulAction ℤ G V).quotSMulTop ℓ) -
    reductionK0 k ((Representation.ofDistribMulAction ℤ G V).torsionBy ℓ)

/-- The lattice defect is the difference of the reduction classes of $`V / \ell V` and of
$`V[\mathcal{l}]`. -/
theorem latticeDefect_def (V : Type u) [AddCommGroup V] [DistribMulAction G V]
    [Finite (QuotSMulTop (ℓ : ℤ) V)] [Finite (Submodule.torsionBy ℤ V ℓ)] :
    haveI := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
    haveI := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ V ℓ)
    latticeDefect k G ℓ V =
      reductionK0 k ((Representation.ofDistribMulAction ℤ G V).quotSMulTop ℓ) -
        reductionK0 k ((Representation.ofDistribMulAction ℤ G V).torsionBy ℓ) :=
  (rfl)

/-- *The lattice defect is $`[k \otimes_{\mathbb{Z}} V] - [k \otimes_{\mathbb{Z}} V[\ell]]`* in
characteristic {lean}`ℓ`: the reduction of $`V / \ell V` in the definition of
{name}`TauCeti.latticeDefect` may be replaced by the reduction of {lean}`V` itself, which is then
finitely generated over {lean}`k` ({name}`TauCeti.finite_baseChange_of_finite_quotSMulTop`). -/
theorem latticeDefect_eq_reductionK0_sub [CharP k ℓ] (V : Type u) [AddCommGroup V]
    [DistribMulAction G V] [Finite (QuotSMulTop (ℓ : ℤ) V)]
    [Finite (Submodule.torsionBy ℤ V ℓ)] :
    haveI := finite_baseChange_of_finite_quotSMulTop k ℓ V
    haveI := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ V ℓ)
    latticeDefect k G ℓ V = reductionK0 k (Representation.ofDistribMulAction ℤ G V) -
      reductionK0 k ((Representation.ofDistribMulAction ℤ G V).torsionBy ℓ) := by
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
  rw [latticeDefect_def, reductionK0_quotSMulTop k ℓ]

/-- *Additivity of the lattice defect* (Neukirch–Schmidt–Wingberg (7.3.3)): for a short exact
sequence $`0 \to A \to B \to C \to 0` of {lean}`G`-modules whose reductions modulo {lean}`ℓ` and
{lean}`ℓ`-torsion are finite, the defect of {lean}`B` is the sum of the defects of {lean}`A` and
{lean}`C`. -/
theorem latticeDefect_add_of_exact [Fact ℓ.Prime] {A B C : Type u} [AddCommGroup A]
    [DistribMulAction G A] [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C]
    [DistribMulAction G C] (f : A →+[G] B) (g : B →+[G] C) (hf : Injective f)
    (hfg : Exact f g) (hg : Surjective g)
    [Finite (QuotSMulTop (ℓ : ℤ) A)] [Finite (Submodule.torsionBy ℤ A ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) B)] [Finite (Submodule.torsionBy ℤ B ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) C)] [Finite (Submodule.torsionBy ℤ C ℓ)] :
    latticeDefect k G ℓ B = latticeDefect k G ℓ A + latticeDefect k G ℓ C := by
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) A)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ A ℓ)
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) B)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ B ℓ)
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) C)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ C ℓ)
  have key := reductionK0_six_term k ℓ (f := f.toIntertwiningMap)
    (g := g.toIntertwiningMap)
    (by simpa only [DistribMulActionHom.coe_toIntertwiningMap] using hfg)
    (by simpa only [DistribMulActionHom.coe_toIntertwiningMap] using hf)
    (by simpa only [DistribMulActionHom.coe_toIntertwiningMap] using hg)
  rw [latticeDefect_def, latticeDefect_def, latticeDefect_def]
  linear_combination (norm := abel) key

end Defect

end TauCeti
