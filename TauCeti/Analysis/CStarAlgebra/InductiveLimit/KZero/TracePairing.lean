/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.DirectLimit
public import TauCeti.Analysis.CStarAlgebra.TracePairing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace pairing under C⋆-inductive limits

Let $`(A(i), f(i, j))` be a directed system of C⋆-algebras with C⋆-inductive limit $`L` =
{name}`TauCeti.CStarInductiveLimit` $`A` $`f`, and let $`\tau` be a positive tracial functional on
$`L`, a tracial state for instance. Its restriction $`\tau i = \tau \circ of i` to the stage $`A(i)`
is a positive tracial functional on $`A(i)`, which need not be a state. The pairing of $`\tau i`
with $`K_0(A i)` is the pairing of $`\tau` after the map $`K_0(A i) \to K_0(L)`
({name}`TauCeti.PositiveTracialFunctional.kZeroPairing_comp`, the naturality of the trace pairing),
and these pairings are compatible with the connecting maps
({forward}`TauCeti.CStarInductiveLimit.kZeroPairing_comp_of_comp_projectionKZeroSystem`).

They therefore induce a homomorphism $`\lim K_0(A i) \to \mathbb{R}`
({forward}`TauCeti.CStarInductiveLimit.kZeroPairingDirectLimit`), and under the continuity
isomorphism $`\lim K_0(A i) \simeq_{+} K_0(L)`
({name}`TauCeti.CStarInductiveLimit.projectionKZeroDirectLimitEquiv`) it is the pairing of $`\tau`
with $`K_0(L)`
({forward}`TauCeti.CStarInductiveLimit.kZeroPairing_comp_projectionKZeroDirectLimitEquiv`).

Here $`K_0` is the projection $`K_0`-group {name}`TauCeti.ProjectionKZero`, as in
{name}`TauCeti.CStarInductiveLimit.projectionKZeroDirectLimitEquiv`.

## Main declarations

* {forward}`TauCeti.CStarInductiveLimit.kZeroPairingDirectLimit`: the homomorphism
  $`\lim K_0(A i) \to \mathbb{R}` induced by the pairings of the restrictions $`\tau \circ of i`.

## Main statements

* {forward}`TauCeti.CStarInductiveLimit.kZeroPairing_comp_projectionKZeroDirectLimitEquiv`: the
  pairing of $`\tau` on $`K_0(L) \cong \lim K_0(A i)` is induced by the pairings of the
  restrictions.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarInductiveLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]
  {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]
  [PartialOrder (CStarInductiveLimit A f)] [StarOrderedRing (CStarInductiveLimit A f)]
  (τ : PositiveTracialFunctional (CStarInductiveLimit A f))

/-- The pairings of the restrictions of {lean}`τ` to the stages are compatible with the connecting
maps. -/
theorem kZeroPairing_comp_of_comp_projectionKZeroSystem {i j : ι} (hij : i ≤ j) :
    (τ.comp (of A f j)).kZeroPairing.comp (projectionKZeroSystem A f i j hij) =
      (τ.comp (of A f i)).kZeroPairing := by
  ext y
  simp only [PositiveTracialFunctional.kZeroPairing_comp, AddMonoidHom.comp_apply,
    projectionKZeroSystem_apply, projectionKZero_map_of_map_f]

variable [DecidableEq ι]

/-- The homomorphism $`\lim K_0(A i) \to \mathbb{R}` induced by the pairings of the restrictions
$`\tau \circ of i` of a positive tracial functional {lean}`τ` on the C⋆-inductive limit. -/
def kZeroPairingDirectLimit :
    AddCommGroup.DirectLimit (fun i ↦ ProjectionKZero (A i)) (projectionKZeroSystem A f) →+ ℝ :=
  AddCommGroup.DirectLimit.lift _ _ _ (fun i ↦ (τ.comp (of A f i)).kZeroPairing)
    fun _ _ hij y ↦ congrArg (· y) (kZeroPairing_comp_of_comp_projectionKZeroSystem τ hij)

@[simp]
theorem kZeroPairingDirectLimit_of (i : ι) (y : ProjectionKZero (A i)) :
    kZeroPairingDirectLimit τ (AddCommGroup.DirectLimit.of _ _ i y) =
      (τ.comp (of A f i)).kZeroPairing y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- *The trace pairing under inductive limits.* Under the continuity isomorphism
$`\lim K_0(A i) \simeq_{+} K_0(L)`, the pairing of a positive tracial functional {lean}`τ` on $`L`
with $`K_0(L)` is the homomorphism induced by the pairings of its restrictions $`\tau \circ of i` to
the stages. -/
theorem kZeroPairing_comp_projectionKZeroDirectLimitEquiv :
    τ.kZeroPairing.comp (projectionKZeroDirectLimitEquiv A f).toAddMonoidHom =
      kZeroPairingDirectLimit τ := by
  refine AddCommGroup.DirectLimit.hom_ext (h := fun i ↦ AddMonoidHom.ext fun y ↦ ?_)
  simp [PositiveTracialFunctional.kZeroPairing_comp]

/-- The pairing of {lean}`τ` on $`K_0(L)` through the inverse continuity isomorphism. -/
theorem kZeroPairing_eq_kZeroPairingDirectLimit_symm
    (x : ProjectionKZero (CStarInductiveLimit A f)) :
    τ.kZeroPairing x =
      kZeroPairingDirectLimit τ ((projectionKZeroDirectLimitEquiv A f).symm x) := by
  rw [← kZeroPairing_comp_projectionKZeroDirectLimitEquiv, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

end CStarInductiveLimit

end TauCeti
