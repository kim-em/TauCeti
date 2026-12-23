/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.CompletedTensorPower

set_option doc.verso true

/-!
# The full Fock space

Given an inner product space $`H` over $`\mathbb{k}` ($`\mathbb{R}` or $`\mathbb{C}`), its _full_
(or _Boltzmann_) _Fock space_ is the $`\mathcal{l}^2` Hilbert direct sum
$$`\mathcal{F}(H) = \mathbb{k}\,\Omega \oplus \bigoplus_{n \ge 1} H^{\widehat{\otimes} n}`
of all completed Hilbert tensor powers $`H^{\widehat{\otimes} n}` (defined in
{module}`TauCeti.Analysis.InnerProductSpace.CompletedTensorPower`). Because every tensor grade is
completed individually before forming the $`\mathcal{l}^2` direct sum, $`\mathcal{F}(H)` is
unconditionally a complete inner product space ({name}`CompleteSpace`) even when $`H` itself is not
complete.

Vacuum operators, creation and annihilation operators, pure tensor words, and {name}`HilbertBasis`
expansions are developed in
{module -checked}`TauCeti.Analysis.InnerProductSpace.FullFockSpace.Basic`; free gauge operators are
developed in {module -checked}`TauCeti.Analysis.InnerProductSpace.FullFockSpace.Gauge`.

## Main definitions

* {forward}`TauCeti.FullFockSpace`: the full Fock space over $`H`, the space {name}`lp` (with
  $`p = 2`) of square-summable families of the grades {name}`TauCeti.CompletedTensorPower`.

## References

* D. V. Voiculescu, K. J. Dykema, A. Nica, _Free Random Variables_, CRM Monograph Series, Vol. 1,
  American Mathematical Society, 1992, §2.6.
* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, London Mathematical
  Society Lecture Note Series, Vol. 335, Cambridge University Press, 2006, Lecture 7.
* K. R. Parthasarathy, _An Introduction to Quantum Stochastic Calculus_, Birkhäuser, 1992, §II.19.
-/

public section

noncomputable section

namespace TauCeti

universe u v

/-- The _full_ (or _Boltzmann_) _Fock space_
$`\mathcal{F}(H) = \bigoplus_{n \ge 0} H^{\widehat{\otimes} n}` over an inner product space
{lean}`H`, realized as the $`\mathcal{l}^2` Hilbert direct sum of {lean}`CompletedTensorPower 𝕜 H`.
Because each tensor grade is completed individually, {lean}`FullFockSpace 𝕜 H` is always a Hilbert
space ({name}`CompleteSpace`). -/
abbrev FullFockSpace (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : Type (max u v) :=
  lp (CompletedTensorPower 𝕜 H) 2

end TauCeti
