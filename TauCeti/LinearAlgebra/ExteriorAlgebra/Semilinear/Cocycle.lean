/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
public import TauCeti.LinearAlgebra.LinearMap.SemilinearPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Cocycle composition law for semilinear exterior contraction

This module establishes the 1-cocycle identity for {name}`ExteriorAlgebra.semilinearContraction`
under the twisted pair-map composition {name}`LinearMap.pairComp`.

## Main results

* {forward}`ExteriorAlgebra.semilinearMap_snd_pairComp`: functoriality of
  {name}`ExteriorAlgebra.semilinearMap` on the module component of {name}`LinearMap.pairComp`.
* {forward}`ExteriorAlgebra.semilinearContraction_pairComp`: the 1-cocycle chain rule
  $`\operatorname{semilinearContraction}(\operatorname{pairComp}(\psi, \varphi))(x) = \operatorname{semilinearMap}(\operatorname{snd} \circ \psi)(\operatorname{semilinearContraction}(\varphi)(x)) + \operatorname{semilinearContraction}(\psi)(\operatorname{semilinearMap}(\operatorname{snd} \circ \varphi)(x))`.

## Provenance

Adapted and generalized from the source project's contraction cocycle definition
New.Variety.HodgeTatePair.contractionCocycle in the source file
src/Lib/PadicComparison/HodgeTate/Map.lean of [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace ExteriorAlgebra

variable {R R' R'' M M' M'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R'' M'']

/-- Functoriality of {name}`semilinearMap` on the module component of {name}`LinearMap.pairComp`. -/
theorem semilinearMap_snd_pairComp {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M')
    (x : ExteriorAlgebra R M) :
    semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ.pairComp (c := c) φ) x =
      semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ)
        (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) := by
  rw [LinearMap.snd_comp_pairComp, semilinearMap_comp_apply]

/-- *1-cocycle chain rule for semilinear exterior contraction.* For pair maps
{lean}`φ : M →ₛₗ[a] R' × M'` and {lean}`ψ : M' →ₛₗ[b] R'' × M''`, contraction along
{lean}`ψ.pairComp φ` splits as
$`\operatorname{semilinearMap}(\operatorname{snd} \circ \psi) \circ \operatorname{semilinearContraction}(\varphi) + \operatorname{semilinearContraction}(\psi) \circ \operatorname{semilinearMap}(\operatorname{snd} \circ \varphi)`.
-/
theorem semilinearContraction_pairComp {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M')
    (x : ExteriorAlgebra R M) :
    semilinearContraction (ψ.pairComp (c := c) φ) x =
      semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ) (semilinearContraction φ x) +
        semilinearContraction ψ (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [map_add]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | mul x y hx hy =>
    simp only [semilinearContraction_mul, semilinearMap_snd_pairComp, map_mul,
      semilinearMap_involute, map_add, hx, hy, mul_add, add_mul]
    abel

end ExteriorAlgebra
