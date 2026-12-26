/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.Algebra.Module.Torsion.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice defect of the trivial module $`\mathbb{Z}`

Let $`G` be a finite group and $`k` a field of characteristic $`\mathcal{l}`. The group
$`\mathbb{Z}` with the trivial action of $`G` has no $`\mathcal{l}`-torsion, and its reduction
$`k \otimes_{\mathbb{Z}} (\mathbb{Z} / \ell\mathbb{Z})` is the trivial line $`k`. So its lattice
defect is the unit $`1 = [k]` of the ring $`G_0(k[G])`
({forward}`TauCeti.latticeDefect_int_eq_one`).

This is the contribution of the value group whenever a $`G`-module $`V` is an extension of
$`\mathbb{Z}` with trivial action, $`0 \to V_0 \to V \to \mathbb{Z} \to 0`: by additivity, the
defect of $`V` is $`1` plus that of $`V_0`. The main example is the valuation sequence
$`0 \to \mathcal{O}[L]^x \to L^x \to \mathbb{Z} \to 0` of a Galois extension of local fields.

The action of $`G` on $`\mathbb{Z}` is an arbitrary {name}`DistribMulAction` together with the
hypothesis that it is trivial, since Mathlib has no trivial-action instance on $`\mathbb{Z}`. The
finiteness of $`\mathbb{Z} / \ell\mathbb{Z}` and of the $`\mathcal{l}`-torsion of $`\mathbb{Z}`,
which the definition of the defect asks for, are the instances
{name}`TauCeti.finite_quotSMulTop_int` and {name}`TauCeti.subsingleton_torsionBy_int`.

## Main results

* {forward}`TauCeti.latticeDefect_int_eq_one`: the lattice defect of $`\mathbb{Z}` with the trivial
  action is $`1`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  §VII.3, (7.3.3) and the proof of (7.3.1).
-/

public section

namespace TauCeti

open scoped _root_.MonoidAlgebra TensorProduct

variable (k G : Type) [Field k] [Monoid G] [Finite G] (ℓ : ℕ)

/-- *The lattice defect of $`\mathbb{Z}` with the trivial action is the class of the trivial line*:
in $`G_0(k[G])` with {lean}`k` of characteristic {lean}`ℓ`,
$`[k \otimes_{\mathbb{Z}} (\mathbb{Z} / \ell\mathbb{Z})] - [k \otimes_{\mathbb{Z}} \mathbb{Z}[\ell]] = [k] = 1`.
-/
theorem latticeDefect_int_eq_one [NeZero ℓ] [CharP k ℓ] [DistribMulAction G ℤ]
    (h : ∀ (g : G) (n : ℤ), g • n = n) : latticeDefect k G ℓ ℤ = 1 := by
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) ℤ)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ ℤ (ℓ : ℤ))
  let ρ := Representation.ofDistribMulAction ℤ G ℤ
  -- the action is trivial, hence so is its reduction
  have hρ (g : G) : ρ g = LinearMap.id := LinearMap.ext fun n ↦ by
    rw [Representation.ofDistribMulAction_apply_apply, h, LinearMap.id_apply]
  -- `k ⊗_ℤ (ℤ ⧸ ℓℤ) ≅ k ⊗_ℤ ℤ ≅ k`, as `ℓ` vanishes in `k`
  let e : (Representation.baseChange k (ρ.quotSMulTop ℓ)).Equiv
      (Representation.trivial k G k) :=
    (ρ.baseChangeQuotSMulTopEquiv (by simp)).symm.trans
      { toLinearEquiv := TensorProduct.AlgebraTensorModule.rid ℤ k k
        isIntertwining' g := by
          ext
          simp [hρ] }
  rw [latticeDefect_def, reductionK0_eq_zero_of_subsingleton k (ρ.torsionBy ℓ), sub_zero,
    reductionK0_def, exactK0_one_eq_of_trivial]
  have : Module.Finite k[G] (Representation.trivial k G k).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

end TauCeti
