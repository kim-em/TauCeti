/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairings of linear combinations of roots

For a root pairing over $`R` whose pairings take values in a subring $`S`, the $`S`-valued pairing
{name}`RootPairing.pairingIn` is linear in the root. Mathlib records this for a sum of two roots
({name}`RootPairing.pairingIn_eq_add_of_root_eq_add`) and for a combination of two roots
({name}`RootPairing.pairingIn_eq_add_of_root_eq_smul_add_smul`). This file records it for any finite
$`S`-linear combination of roots. For $`S = \mathbb{Z}` it reads the Cartan integers of an integral
combination of roots, such as the expansion of a root in the simple roots of a base, off those of
its summands.

## Main results

* {forward}`RootPairing.pairingIn_eq_sum_of_root_eq_sum`: if $`\alpha_i = \sum_k f_k \alpha_{e(k)}`
  with coefficients in $`S`, then
  $`\langle \alpha_i, \alpha_l^\vee \rangle = \sum_k f_k \langle \alpha_{e(k)}, \alpha_l^\vee \rangle`
  in $`S`.
-/

public section

namespace RootPairing

/-- *The pairings of a linear combination of roots* are the matching combination of pairings: if
$`\alpha_i = \sum_k f_k \alpha_{e(k)}` with coefficients in a ring $`S \subseteq R` containing every
pairing, then
$`\langle \alpha_i, \alpha_l^\vee \rangle = \sum_k f_k \langle \alpha_{e(k)}, \alpha_l^\vee \rangle`
in {lean}`S`. The summands are indexed by any type {lean}`κ`, so an expansion over a subtype of the
root indices, such as the simple roots of a base, applies directly. For $`S = \mathbb{Z}` these are
the Cartan integers of an integral combination of roots.

This generalizes the computation that Mathlib carries out inline for integral expansions in the
simple roots, in
{name (scope := "Mathlib.LinearAlgebra.RootSystem.CartanMatrix")}`RootPairing.Base.injective_pairingIn`
and
{name (scope := "Mathlib.LinearAlgebra.RootSystem.Base")}`RootPairing.Base.IsPos.exists_mem_support_pos_pairingIn`:
apply the coroot to the expansion and use that {lean}`algebraMap S R` is injective. -/
theorem pairingIn_eq_sum_of_root_eq_sum {ι R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra S R] [FaithfulSMul S R] [AddCommGroup M] [Module R M] [SMul S M]
    [IsScalarTower S R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsValuedIn S] {κ : Type*} {s : Finset κ} {e : κ → ι} {f : κ → S} {i : ι}
    (h : P.root i = ∑ k ∈ s, f k • P.root (e k)) (l : ι) :
    P.pairingIn S i l = ∑ k ∈ s, f k * P.pairingIn S (e k) l :=
  FaithfulSMul.algebraMap_injective S R <| by
    simpa [Algebra.smul_def] using congrArg (P.coroot' l) h

end RootPairing
