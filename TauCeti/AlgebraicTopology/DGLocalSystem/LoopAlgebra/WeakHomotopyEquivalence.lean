/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Regular
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# The loop chains along a weak homotopy equivalence of Moore loop spaces

A map $`\varphi : B \to B'` with $`\varphi b = b'` induces the morphism $`C_*(\Omega\varphi)` of
chain algebras of Moore loops ({name}`TauCeti.loopChainMap`), and so a morphism of right DG modules
over $`C_*(\Omega_b B)`, from the loop chains at $`b` acting on themselves to the loop chains at
$`b'` restricted along $`C_*(\Omega\varphi)` ({name}`TauCeti.DGAlgHom.toRestrictScalars`). When the
Moore loop map $`\Omega\varphi : \Omega_b B \to \Omega_{b'} B'` is a weak homotopy equivalence, it
induces a quasi-isomorphism of cubical chains (in the namespace
{name}`ContinuousMap.IsWeakHomotopyEquivalence`,
{name (full := ContinuousMap.IsWeakHomotopyEquivalence.exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq)}`exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq`),
so this morphism of right DG modules is a quasi-isomorphism.

## Main results

* {forward}`TauCeti.isQuasiIso_toRestrictScalars_loopChainMap`: $`C_*(\Omega\varphi)` is a
  quasi-isomorphism of right modules over the loop chains at $`b` when $`\Omega\varphi` is a weak
  homotopy equivalence.
-/

public section

universe u

namespace TauCeti

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} (R : Type u)
  [CommRing R]

/-- *$`C_*(\Omega\varphi)` is a quasi-isomorphism of right modules over the loop chains at
{lean}`b`* when the Moore loop map $`\Omega\varphi : \Omega_b B \to \Omega_{b'} B'` is a weak
homotopy equivalence: from the loop chains at {lean}`b` acting on themselves to the loop chains at
{lean}`b'` restricted along $`C_*(\Omega\varphi)`. -/
theorem isQuasiIso_toRestrictScalars_loopChainMap (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence) :
    (loopChainMap R φ hb).toRestrictScalars.IsQuasiIso :=
  (DGAlgHom.isQuasiIso_toRestrictScalars_iff _).2 fun _ _ hc hcv ↦ by
    rw [loopChainMap_apply] at hcv
    simpa only [loopChainMap_apply] using
      hφ.exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq hc hcv

end TauCeti
