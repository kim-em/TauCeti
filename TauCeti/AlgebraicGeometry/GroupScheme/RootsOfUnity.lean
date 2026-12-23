/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import scripts.DocRoles

set_option doc.verso true

/-!
# The group scheme $`\mu_N` of roots of unity over a base

For a scheme $`S` and an integer $`N \ge 1`, the group scheme $`\mu_{N,S}` of $`N`-th roots of unity
is the diagonalizable group scheme $`D_S(\mathbb{Z}/N\mathbb{Z})`, the spectrum of
$`O_S[t]/(t^N - 1)` ({forward}`TauCeti.GroupScheme.mu`). For $`a \in \mathbb{Z}/N\mathbb{Z}` the
power map $`[a] : \zeta \mapsto \zeta^a` is the homomorphism induced by multiplication by $`a` on
the character group $`\mathbb{Z}/N\mathbb{Z}` ({forward}`TauCeti.GroupScheme.muPow`); $`[1]` is the
identity and $`[ab] = [a] \gg [b]`, so $`[a]` is an automorphism when $`a` is a unit.

A morphism $`f : S' \longrightarrow S` induces the morphism $`\mu_{N,S'} \longrightarrow \mu_{N,S}`,
which exhibits $`\mu_{N,S'}` as the base change of $`\mu_{N,S}`: it is the case
$`M = \mathbb{Z}/N\mathbb{Z}` of {name}`TauCeti.GroupScheme.diagonalizableBaseChangeMap`. It
commutes with the power maps, by
{name}`TauCeti.GroupScheme.diagonalizableMap_left_diagonalizableBaseChangeMap` and
{forward (full := TauCeti.GroupScheme.muPow_def)}`muPow_def`.

## Main declarations

* {forward}`TauCeti.GroupScheme.mu` of $`S` and $`N`: the group scheme $`\mu_{N,S}`.
* {forward}`TauCeti.GroupScheme.muPow` of $`S`, $`N` and $`a`: the power map $`[a]` of $`\mu_{N,S}`,
  with {forward (full := TauCeti.GroupScheme.muPow_def)}`muPow_def`,
  {forward (full := TauCeti.GroupScheme.muPow_one)}`muPow_one`,
  {forward (full := TauCeti.GroupScheme.muPow_mul)}`muPow_mul` and, for a unit $`a`, the
  automorphism {forward (full := TauCeti.GroupScheme.muPowIso)}`muPowIso`
  ({forward (full := TauCeti.GroupScheme.muPowIso_hom)}`muPowIso_hom`,
  {forward (full := TauCeti.GroupScheme.muPowIso_inv)}`muPowIso_inv`).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (N : ℕ) [NeZero N]

/-- *The group scheme $`\mu_{N,S}` of {lean}`N`-th roots of unity* over a scheme {lean}`S`: the
diagonalizable group scheme $`D_S(\mathbb{Z}/N\mathbb{Z})`, the spectrum of $`O_S[t]/(t^N - 1)`. -/
noncomputable abbrev mu : Grp (Over S) :=
  diagonalizable S (ULift.{u} (ZMod N))

/-- *The power map $`[a] : \zeta \mapsto \zeta^a`* of $`\mu_{N,S}`, for
$`a \in \mathbb{Z}/N\mathbb{Z}`: the homomorphism induced by multiplication by {lean}`a` on the
character group $`\mathbb{Z}/N\mathbb{Z}`. -/
noncomputable def muPow (a : ZMod N) : mu S N ⟶ mu S N :=
  diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a))

/-- The power map $`[a]` is {name}`diagonalizableMap` of multiplication by {lean}`a` on
$`\mathbb{Z}/N\mathbb{Z}`. -/
theorem muPow_def (a : ZMod N) :
    muPow S N a = diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a)) :=
  (rfl)

/-- The power map $`[1]` is the identity. -/
@[simp]
theorem muPow_one : muPow S N 1 = 𝟙 _ := by
  have : AddMonoidHom.mulLeft (ULift.up (1 : ZMod N)) = AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp)
  rw [muPow, this, diagonalizableMap_id]

/-- The power maps compose by multiplying exponents: $`[ab] = [a] \gg [b]`. -/
theorem muPow_mul (a b : ZMod N) : muPow S N (a * b) = muPow S N a ≫ muPow S N b := by
  have : AddMonoidHom.mulLeft (ULift.up (a * b)) =
      (AddMonoidHom.mulLeft (ULift.up a)).comp (AddMonoidHom.mulLeft (ULift.up.{u} b)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp [mul_assoc])
  rw [muPow, this, diagonalizableMap_comp, muPow, muPow]

/-- For a unit {lean}`a` of $`\mathbb{Z}/N\mathbb{Z}`, the power map $`[a]` is an automorphism of
$`\mu_{N,S}`, with inverse $`[a^{-1}]`. -/
noncomputable def muPowIso (a : (ZMod N)ˣ) : mu S N ≅ mu S N where
  hom := muPow S N a
  inv := muPow S N ↑a⁻¹
  hom_inv_id := by rw [← muPow_mul, Units.mul_inv, muPow_one]
  inv_hom_id := by rw [← muPow_mul, Units.inv_mul, muPow_one]

/-- The automorphism {lean}`muPowIso S N a` is the power map $`[a]`. -/
@[simp]
theorem muPowIso_hom (a : (ZMod N)ˣ) : (muPowIso S N a).hom = muPow S N a :=
  (rfl)

/-- The inverse of the automorphism {lean}`muPowIso S N a` is the power map $`[a^{-1}]`. -/
@[simp]
theorem muPowIso_inv (a : (ZMod N)ˣ) : (muPowIso S N a).inv = muPow S N ↑a⁻¹ :=
  (rfl)

/-- For a unit {lean}`a` of $`\mathbb{Z}/N\mathbb{Z}`, the power map $`[a]` is an isomorphism of
schemes. -/
instance isIso_muPow_left (a : (ZMod N)ˣ) : IsIso (muPow S N a).hom.hom.left :=
  inferInstanceAs <| IsIso ((Grp.forget _ ⋙ Over.forget _).map (muPowIso S N a).hom)

end TauCeti.GroupScheme
