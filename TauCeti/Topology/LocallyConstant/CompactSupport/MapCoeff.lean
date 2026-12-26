/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of coefficients for locally constant functions with compact support

Let $`X` be a topological space, $`\sigma` from $`A` to $`B` a homomorphism of semirings and
$`\varphi : M \to N` a $`\sigma`-semilinear map. Composing with $`\varphi` sends a locally constant
function $`f : X \to M` with compact support to $`\varphi \circ f`, which again has compact support
since $`\varphi 0 = 0`. This is a $`\sigma`-semilinear map
$`C_c^{\infty}(X, M) \to C_c^{\infty}(X, N)` ({forward}`LocallyConstant.compactlySupported.map`),
functorial in $`\varphi` and sending the indicator $`1_K \cdot m` of a compact open set to
$`1_K \cdot \varphi m`. Taking $`\varphi = \sigma`, viewed as a $`\sigma`-semilinear map $`A \to B`
({name}`RingHom.toSemilinearMap`), gives the change of coefficients
$`C_c^{\infty}(X, A) \to C_c^{\infty}(X, B)`.

## Main definitions

* {forward}`LocallyConstant.compactlySupported.map` φ: the pushforward
  $`C_c^{\infty}(X, M) \to C_c^{\infty}(X, N)`, $`f \mapsto \varphi \circ f`, along a semilinear map
  $`\varphi`.

## Main results

* {forward}`LocallyConstant.compactlySupported.map_compactOpenIndicator`: pushing $`1_K \cdot m`
  forward along $`\varphi` gives $`1_K \cdot \varphi m`.
* {forward}`LocallyConstant.compactlySupported.map_id`,
  {forward}`LocallyConstant.compactlySupported.map_comp`: functoriality of the pushforward.
-/

public section

open TopologicalSpace

namespace LocallyConstant.compactlySupported

variable {X : Type*} [TopologicalSpace X] {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]

section Map

variable {M N : Type*} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module B N]
  {σ : A →+* B}

/-- Pushforward of test functions along a {lean}`σ`-semilinear map $`\varphi : M \to N`:
$`f \mapsto \varphi \circ f`, a {lean}`σ`-semilinear map
$`C_c^{\infty}(X, M) \to C_c^{\infty}(X, N)`. -/
noncomputable def map (φ : M →ₛₗ[σ] N) :
    compactlySupported A X M →ₛₗ[σ] compactlySupported B X N where
  toFun f := ⟨(f : LocallyConstant X M).map φ, map_mem_compactlySupported f.property (map_zero φ)⟩
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

/-- The value of $`\varphi \circ f` at {lean}`x` is {lean}`φ ((f : LocallyConstant X M) x)`. -/
@[simp]
theorem map_apply (φ : M →ₛₗ[σ] N) (f : compactlySupported A X M) (x : X) :
    (map φ f : LocallyConstant X N) x = φ ((f : LocallyConstant X M) x) :=
  (rfl)

/-- Pushing the indicator $`1_K \cdot m` forward along {lean}`φ` gives the indicator
$`1_K \cdot \varphi m`. -/
@[simp]
theorem map_compactOpenIndicator [T2Space X] (φ : M →ₛₗ[σ] N) (K : CompactOpens X) (m : M) :
    map φ ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ =
      ⟨compactOpenIndicator K (φ m), compactOpenIndicator_mem_compactlySupported K (φ m)⟩ :=
  Subtype.ext (LocallyConstant.map_compactOpenIndicator (map_zero φ) K m)

/-- Pushing forward along the identity does nothing. -/
@[simp]
theorem map_id (f : compactlySupported A X M) : map (LinearMap.id : M →ₗ[A] M) f = f :=
  (rfl)

/-- Pushing forward along $`\psi \circ \varphi` is pushing forward along {lean}`φ` and then along
{lean}`ψ`. -/
theorem map_comp {P : Type*} [AddCommMonoid P] [Module C P] {τ : B →+* C} {ρ : A →+* C}
    [RingHomCompTriple σ τ ρ] (ψ : N →ₛₗ[τ] P) (φ : M →ₛₗ[σ] N) (f : compactlySupported A X M) :
    map (ψ.comp φ) f = map ψ (map φ f) :=
  (rfl)

end Map

end LocallyConstant.compactlySupported
