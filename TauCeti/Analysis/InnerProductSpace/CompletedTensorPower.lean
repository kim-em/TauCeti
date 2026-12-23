/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Completed Hilbert tensor powers

Given an inner product space $`H` over $`\mathbb{k}` ($`\mathbb{R}` or $`\mathbb{C}`), its $`n`-th
_completed Hilbert tensor power_ $`H^{\widehat{\otimes} n}`
($`\operatorname{CompletedTensorPower}(\mathbb{k}, H, n)`) is defined recursively by setting grade
$`0` to a $`1`-dimensional Hilbert copy of $`\mathbb{k}` and grade $`n + 1` to the uniform
completion of the algebraic inner-product tensor product
$`H \otimes_{\mathbb{k}} \operatorname{CompletedTensorPower}(\mathbb{k}, H, n)`. Completing at every
step makes $`\operatorname{CompletedTensorPower}(\mathbb{k}, H, n)` unconditionally a complete inner
product space ({name}`CompleteSpace`) without assuming {name}`CompleteSpace` for $`H`.

External callers interact with grade $`0` and grade $`n + 1` through the canonical linear isometric
equivalences
{forward (full := TauCeti.CompletedTensorPower.zeroEquiv)}`CompletedTensorPower.zeroEquiv` and
{forward (full := TauCeti.CompletedTensorPower.succEquiv)}`CompletedTensorPower.succEquiv`, while
the recursive inner-product instances are marked {attr}`@[no_expose]`.

## Main definitions

* $`\operatorname{CompletedTensorPower}(\mathbb{k}, H, n)`: the $`n`-th completed Hilbert tensor
  power $`H^{\widehat{\otimes} n}` of $`H`.
* {forward}`TauCeti.CompletedTensorPower.zeroEquiv`: canonical linear isometric equivalence
  $`\operatorname{CompletedTensorPower}(\mathbb{k}, H, 0) \simeq_{\ell i[\mathbb{k}]} \mathbb{k}`.
* {forward}`TauCeti.CompletedTensorPower.succEquiv`: canonical linear isometric equivalence
  $`\operatorname{CompletedTensorPower}(\mathbb{k}, H, n + 1) \simeq_{\ell i[\mathbb{k}]} \operatorname{Completion}(H \otimes_{\mathbb{k}} \operatorname{CompletedTensorPower}(\mathbb{k}, H, n))`.

## References

* D. V. Voiculescu, K. J. Dykema, A. Nica, _Free Random Variables_, CRM Monograph Series, Vol. 1,
  American Mathematical Society, 1992, §2.6.
* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, London Mathematical
  Society Lecture Note Series, Vol. 335, Cambridge University Press, 2006, Lecture 7.
* K. R. Parthasarathy, _An Introduction to Quantum Stochastic Calculus_, Birkhäuser, 1992, §II.19.
-/

public section

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace TauCeti

universe u v

/-- A complete inner product space bundled with its carrier in {lean}`Type (max u v)`.
Used to construct tensor powers and heterogeneous prefixes together with their instances. -/
structure BundledHilbert (𝕜 : Type u) [RCLike 𝕜] : Type (max u v + 1) where
  /-- The underlying type of vectors. -/
  carrier : Type (max u v)
  /-- The norm and additive group on the carrier. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- The inner product inducing the norm. -/
  [innerProductSpace : InnerProductSpace 𝕜 carrier]
  /-- Completeness of the carrier for its norm topology. -/
  [completeSpace : CompleteSpace carrier]

attribute [local instance] BundledHilbert.normedAddCommGroup BundledHilbert.innerProductSpace
  BundledHilbert.completeSpace

private def completedTensorPowerAux (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : ℕ → BundledHilbert.{u, v} 𝕜
  | 0 => ⟨EuclideanSpace 𝕜 (ULift.{v} Unit)⟩
  | n + 1 =>
    let prev := completedTensorPowerAux 𝕜 H n
    ⟨UniformSpace.Completion (H ⊗[𝕜] prev.carrier)⟩

/-! The Hilbert-space instances of {forward}`CompletedTensorPower` are {attr}`@[no_expose]`d so
their private recursive bundle stays opaque to downstream modules; external callers interact with
grade $`0` and grade $`n + 1` exclusively through {forward}`CompletedTensorPower.zeroEquiv` and
{forward}`CompletedTensorPower.succEquiv`. -/

/-- The {lean}`n`-th completed Hilbert tensor power $`H^{\widehat{\otimes} n}` of an inner product
space {lean}`H` over {lean}`𝕜`. Grade $`0` is canonically isometric to {lean}`𝕜`
({forward}`CompletedTensorPower.zeroEquiv`), and grade $`n + 1` is canonically isometric to
{lean}`UniformSpace.Completion (H ⊗[𝕜] CompletedTensorPower 𝕜 H n)`
({forward}`CompletedTensorPower.succEquiv`). -/
def CompletedTensorPower (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) : Type (max u v) :=
  (completedTensorPowerAux 𝕜 H n).carrier

namespace CompletedTensorPower

@[no_expose]
instance instNormedAddCommGroup {𝕜 : Type u} {H : Type v} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) :
    NormedAddCommGroup (CompletedTensorPower 𝕜 H n) :=
  (completedTensorPowerAux 𝕜 H n).normedAddCommGroup

@[no_expose]
instance instInnerProductSpace {𝕜 : Type u} {H : Type v} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) :
    InnerProductSpace 𝕜 (CompletedTensorPower 𝕜 H n) :=
  (completedTensorPowerAux 𝕜 H n).innerProductSpace

instance instCompleteSpace {𝕜 : Type u} {H : Type v} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) :
    CompleteSpace (CompletedTensorPower 𝕜 H n) :=
  (completedTensorPowerAux 𝕜 H n).completeSpace

/-- Grade $`0` of {lean}`CompletedTensorPower 𝕜 H` is canonically linearly isometric to {lean}`𝕜`.
-/
def zeroEquiv (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    CompletedTensorPower 𝕜 H 0 ≃ₗᵢ[𝕜] 𝕜 :=
  (OrthonormalBasis.singleton (ULift.{v} Unit) 𝕜).repr.symm

/-- Grade $`n + 1` of {lean}`CompletedTensorPower 𝕜 H` is canonically linearly isometric to the
completion of {lean}`H ⊗[𝕜] CompletedTensorPower 𝕜 H n`. -/
def succEquiv (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) :
    CompletedTensorPower 𝕜 H (n + 1) ≃ₗᵢ[𝕜]
      UniformSpace.Completion (H ⊗[𝕜] CompletedTensorPower 𝕜 H n) :=
  LinearIsometryEquiv.refl 𝕜 _

end CompletedTensorPower

end TauCeti
