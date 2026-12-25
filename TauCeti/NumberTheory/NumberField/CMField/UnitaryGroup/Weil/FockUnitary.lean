/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The archimedean components of $`G_{\infty}(s)` in the unitary groups of the Fock model

Let $`E` be a CM field with a CM type $`\Phi`. The component of $`g \in G_{\infty}(s)` at an
infinite place $`w`, read in $`\mathbb{C}` through the embedding $`\Phi_w`
({name}`TauCeti.CMType.unitaryAt`), lies in $`U(\operatorname{diag}(s))(\mathbb{C})`. This file
transports it to the unitary group $`U(s)` ({name}`TauCeti.Fock.unitaryGroup`) of the Fock model,
the group on which the Fock multiplier and the Weil actions of the Fock model are defined.

For a number field $`E` and signs $`s` on $`\iota`, the components at all infinite places together
give the block diagonal element $`(\Phi_w g_w)_w` of the unitary group of the Fock model on
$`\mathbb{C}^{\Phi \times \iota}`, for the signs $`(w, i) \mapsto s_i`
({forward}`TauCeti.fockBlockUnitary`).

## Main definitions

* {forward}`TauCeti.fockUnitaryAt`: the component at $`w` of $`g \in G_{\infty}(s)` read through
  $`\Phi_w`, in the unitary group $`U(s)` ({name}`TauCeti.Fock.unitaryGroup`) of the Fock model,
  with topological group isomorphism $`G_{\infty}(s) \simeq_{t*} \prod_w U(s)`
  ({forward}`TauCeti.fockUnitaryEquiv`).
* {forward}`TauCeti.fockBlockUnitary`: the block diagonal element $`(\Phi_w g_w)_w` of the unitary
  group of the Fock model on $`\mathbb{C}^{\Phi \times \iota}` attached to $`g \in G_{\infty}(s)`.

## Main results

* {forward}`TauCeti.coe_fockUnitaryAt`: the transport does not change the matrix.
* {forward}`TauCeti.continuous_fockUnitaryAt`: the component is continuous.
* {forward}`TauCeti.fockUnitaryAt_ofPlaces`: the Fock unitary component at $`w` of the
  element with prescribed components $`p` ({name}`TauCeti.CMType.ofPlaces`).
* {forward}`TauCeti.fockUnitaryEquiv_apply`, {forward}`TauCeti.fockUnitaryEquiv_symm_apply`:
  evaluating {forward}`TauCeti.fockUnitaryEquiv` and its inverse on components.
* {forward}`TauCeti.multiplier_fockBlockUnitary`: the Fock multiplier of $`(\Phi_w g_w)_w` is
  $`\prod_w \Delta_{\infty}(\Phi_w g_w)`.

## Attribution

{forward}`TauCeti.fockBlockUnitary` and {forward}`TauCeti.multiplier_fockBlockUnitary` are ported
from the source's block diagonal unitary definition and the source's lemma on the real multiplier of
that block diagonal unitary in [src/Lib/Weil/Fock/Basic.lean][Basic] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the blocks are arbitrary unitary matrices; here they are
the components $`\Phi_w g_w` of $`g \in G_{\infty}(s)`.

[Basic]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/Basic.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open NumberField Matrix

namespace TauCeti

section Component

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- The component of $`g \in G_{\infty}(s)` at {lean}`w` read through $`\Phi_w`, as an element of
the unitary group {lean}`TauCeti.Fock.unitaryGroup s` of the Fock model:
{name}`TauCeti.CMType.unitaryAt` followed by the identification {name}`TauCeti.Fock.signMatrixEquiv`
of $`U(\operatorname{diag}(s))(\mathbb{C})` with $`U(s)`. -/
def fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup s :=
  (Fock.signMatrixEquiv s).toMonoidHom.comp (Φ.unitaryAt w s)

/-- The transport to $`U(s)` does not change the matrix. -/
@[simp]
theorem coe_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    (fockUnitaryAt Φ w s g : GL ι ℂ) = Φ.unitaryAt w s g := by
  simp [fockUnitaryAt]

/-- The component of $`G_{\infty}(s)` at {lean}`w`, read in $`U(s)` through $`\Phi_w`, is
continuous. -/
@[fun_prop]
theorem continuous_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    Continuous (fockUnitaryAt Φ w s) :=
  (Fock.signMatrixEquiv s).continuous.comp (Φ.continuous_unitaryAt w s)

/-- The Fock unitary component of {lean}`Φ.ofPlaces s p` at {lean}`w` is
{lean}`Fock.signMatrixEquiv s (p w)`. -/
@[simp]
theorem fockUnitaryAt_ofPlaces (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    fockUnitaryAt Φ w s (Φ.ofPlaces s p) = Fock.signMatrixEquiv s (p w) := by
  simp [fockUnitaryAt]

/-- The *product identification of $`G_{\infty}(s)` through a CM type {lean}`Φ`*: the topological
group isomorphism $`G_{\infty}(s) \simeq_{t*} \prod_w U(s)` whose $`w`-th component is
{name}`TauCeti.fockUnitaryAt` at $`w`. -/
def fockUnitaryEquiv (Φ : CMType E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* (InfinitePlace E → Fock.unitaryGroup s) :=
  (Φ.placeEquiv s).trans
    { MulEquiv.piCongrRight fun _ ↦ (Fock.signMatrixEquiv s).toMulEquiv with
      continuous_toFun := continuous_pi fun w ↦
        (Fock.signMatrixEquiv s).continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w ↦
        (Fock.signMatrixEquiv s).symm.continuous.comp (continuous_apply w) }

/-- Evaluating {lean}`fockUnitaryEquiv Φ s` at an infinite place {lean}`w` gives
{lean}`fockUnitaryAt Φ w s`. -/
@[simp]
theorem fockUnitaryEquiv_apply (Φ : CMType E) (s : ι → ℤˣ)
    (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    fockUnitaryEquiv Φ s g w = fockUnitaryAt Φ w s g := by
  simp [fockUnitaryEquiv, fockUnitaryAt]

/-- The inverse of {lean}`fockUnitaryEquiv Φ s` reconstructs the archimedean element from its Fock
unitary components via {name}`TauCeti.CMType.ofPlaces` of {lean}`Φ` and
{lean}`(Fock.signMatrixEquiv s).symm`. -/
@[simp]
theorem fockUnitaryEquiv_symm_apply (Φ : CMType E) (s : ι → ℤˣ)
    (h : InfinitePlace E → Fock.unitaryGroup s) :
    (fockUnitaryEquiv Φ s).symm h = Φ.ofPlaces s fun w ↦ (Fock.signMatrixEquiv s).symm (h w) := by
  apply (fockUnitaryEquiv Φ s).injective
  funext w
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp

end Component

section Block

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *block diagonal Fock element* of $`g \in G_{\infty}(s)`: the element $`(\Phi_w g_w)_w` of
the unitary group of the Fock model on $`\mathbb{C}^{\Phi \times \iota}` for the signs
$`(w, i) \mapsto s_i`, whose block at the infinite place $`w` is the component $`g_w` read through
$`\Phi_w` ({name}`TauCeti.fockUnitaryAt`). -/
def fockBlockUnitary (Φ : CMType E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup (Fock.blockSign (InfinitePlace E) s) :=
  (Fock.blockDiagonalHom (InfinitePlace E)).comp (MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s)

/-- The block of the block diagonal Fock element of {lean}`g` at $`w` is $`\Phi_w g_w`. -/
theorem fockBlockUnitary_apply (Φ : CMType E) {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    fockBlockUnitary Φ s g =
      Fock.blockDiagonalHom (InfinitePlace E) fun w ↦ fockUnitaryAt Φ w s g :=
  (rfl)

/-- The Fock multiplier of the block diagonal Fock element of {lean}`g` is the product of the Fock
multipliers of its blocks: $`\Delta_{\infty}((\Phi_w g_w)_w) = \prod_w \Delta_{\infty}(\Phi_w g_w)`.
-/
theorem multiplier_fockBlockUnitary (Φ : CMType E) {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    Fock.multiplier (Fock.blockSign (InfinitePlace E) s) (fockBlockUnitary Φ s g) =
      ∏ w : InfinitePlace E, Fock.multiplier s (fockUnitaryAt Φ w s g) := by
  rw [fockBlockUnitary_apply, Fock.multiplier_blockDiagonalHom]

end Block

end TauCeti
