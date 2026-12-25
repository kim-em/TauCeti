/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import scripts.DocRoles

set_option doc.verso true

/-!
# Even Clifford algebras along a change of base ring

Let $`R \to S` be an algebra, $`Q` a quadratic form over $`R` on $`M` and $`Q'` a quadratic form
over $`S` on $`N`, where $`N` is also an $`R`-module through $`S`. An $`R`-linear map $`f : M \to N`
with $`Q'(f(m)) = Q(m)` in $`S` induces an $`R`-algebra map
$`\iota(m_1)\, \iota(m_2) \mapsto \iota(f(m_1))\, \iota(f(m_2))` between the even Clifford algebras.
No hypothesis on $`2` is needed, unlike for Mathlib's
{name (scope := "Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange")}`CliffordAlgebra.ofBaseChange`,
and $`N` need not be the tensor product $`S \otimes_{R} M`.

## Main definitions

* {forward}`TauCeti.evenBaseChange`: the $`R`-algebra map from the even Clifford algebra of $`Q`
  to the even Clifford algebra of $`Q'` induced by such an $`f`.

## Main results

* {forward}`TauCeti.evenBaseChange_ι`: the map sends $`\iota m_1 \iota m_2` to
  $`\iota(f(m_1))\, \iota(f(m_2))`.
-/

public section

namespace TauCeti

open _root_.CliffordAlgebra

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {Q : QuadraticForm R M} {Q' : QuadraticForm S N}

/-- The bilinear map $`(m_1, m_2) \mapsto \iota(f(m_1))\, \iota(f(m_2))`. -/
private noncomputable def evenBaseChangeHom (f : M →ₗ[R] N)
    (hf : ∀ m, Q' (f m) = algebraMap R S (Q m)) : EvenHom Q (even Q') where
  bilin := LinearMap.mk₂ R (fun m₁ m₂ ↦ (even.ι Q').bilin (f m₁) (f m₂))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c _ _ ↦ by
      simp only [map_smul, ← algebraMap_smul S c, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun c _ _ ↦ by simp only [map_smul, ← algebraMap_smul S c])
  contract m := by
    rw [LinearMap.mk₂_apply, (even.ι _).contract, hf, ← IsScalarTower.algebraMap_apply]
  contract_mid m₁ m₂ m₃ := by
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, LinearMap.mk₂_apply,
      (even.ι _).contract_mid, hf, algebraMap_smul]

/-- The {lean}`R`-algebra map {lean}`CliffordAlgebra.even Q → CliffordAlgebra.even Q'` induced by an
{lean}`R`-linear map $`f : M \to N` into an {lean}`S`-module with
{lean}`∀ m, Q' (f m) = algebraMap R S (Q m)`, sending $`\iota m_1 \iota m_2` to
$`\iota(f(m_1))\, \iota(f(m_2))`. -/
noncomputable def evenBaseChange (f : M →ₗ[R] N) (hf : ∀ m, Q' (f m) = algebraMap R S (Q m)) :
    even Q →ₐ[R] even Q' :=
  even.lift Q (evenBaseChangeHom f hf)

/-- The map {lean}`evenBaseChange f hf` sends $`\iota m_1 \iota m_2` to
$`\iota(f(m_1))\, \iota(f(m_2))`. -/
@[simp]
theorem evenBaseChange_ι (f : M →ₗ[R] N) (hf : ∀ m, Q' (f m) = algebraMap R S (Q m))
    (m₁ m₂ : M) :
    evenBaseChange f hf ((even.ι Q).bilin m₁ m₂) = (even.ι Q').bilin (f m₁) (f m₂) := by
  simp [evenBaseChange, evenBaseChangeHom]

end TauCeti
