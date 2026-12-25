/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence level subgroups $`\Gamma_0`, $`\Gamma_1`, $`\Gamma` of the symplectic group

Write a symplectic matrix in $`l \times l` blocks as
$`\gamma = \begin{pmatrix} A & B \\ C & D \end{pmatrix}`. For a ring morphism $`f` from $`R` to
$`S`, such as reduction from $`\mathbb{Z}` to $`\mathbb{Z}/N`, the *congruence level subgroups* of
the symplectic group {name}`TauCeti.GLSymplectic` (for $`l` over $`R`) are

* $`\Gamma(f) = \{\gamma : f(\gamma) = 1\}` ({forward}`TauCeti.GLSymplectic.Gamma`), the kernel of
  reduction;
* $`\Gamma_1(f) = \{\gamma : f(A) = 1,\ f(C) = 0,\ f(D) = 1\}`
  ({forward}`TauCeti.GLSymplectic.Gamma1`);
* $`\Gamma_0(f) = \{\gamma : f(C) = 0\}` ({forward}`TauCeti.GLSymplectic.Gamma0`).

They are the symplectic members of the similitude level groups {name}`TauCeti.GSp.Gamma`,
{name}`TauCeti.GSp.Gamma1` and {name}`TauCeti.GSp.Gamma0`, from which they inherit
$`\Gamma(f) \le \Gamma_1(f) \le \Gamma_0(f)` and the normality of $`\Gamma(f)`. On symplectic
matrices the multiplier condition of the similitude group $`\Gamma_0` is automatic. For $`f` equal
to {name}`Int.castRingHom` into {name}`ZMod` $`N` these are Siegel's $`\Gamma_g(N)`,
$`\Gamma_1^{(g)}(N)` and $`\Gamma_0^{(g)}(N)`. When the target ring is finite, as $`\mathbb{Z}/N` is
for $`N \ge 1`, all three have finite index. For $`N = 0`, reduction is the identity of
$`\mathbb{Z}`, so $`\Gamma_g(0)` is trivial.

Finally, $`-1` lies in $`\Gamma_0(f)` for every $`f`, and in $`\Gamma(f)` exactly when $`2 = 0` in
the target ring.

## Main definitions

* {forward}`TauCeti.GLSymplectic.Gamma`, {forward}`TauCeti.GLSymplectic.Gamma1`,
  {forward}`TauCeti.GLSymplectic.Gamma0`: the congruence level subgroups of the symplectic group at
  a ring morphism $`f`.

## Main results

* {forward}`TauCeti.GLSymplectic.mem_Gamma_iff`, {forward}`TauCeti.GLSymplectic.mem_Gamma1_iff`,
  {forward}`TauCeti.GLSymplectic.mem_Gamma0_iff`: the congruence conditions.
* {forward}`TauCeti.GLSymplectic.Gamma_eq_ker`, {forward}`TauCeti.GLSymplectic.Gamma.normal`:
  $`\Gamma(f)` is the kernel of reduction, hence normal.
* {forward}`TauCeti.GLSymplectic.Gamma_le_Gamma1`, {forward}`TauCeti.GLSymplectic.Gamma1_le_Gamma0`:
  $`\Gamma(f) \le \Gamma_1(f) \le \Gamma_0(f)`.
* {forward}`TauCeti.GLSymplectic.mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one`,
  {forward}`TauCeti.GLSymplectic.mem_Gamma0_of_coe_eq_neg_one`: the membership of $`-1`.

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of Modular
  Forms* (2008), §§2–3: the groups $`\Gamma_g(N)` and $`\Gamma_0(N)`.
* H. Klingen, _Introductory lectures on Siegel modular forms_ (1990), Chapter I, §§1–3.
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

variable {R S : Type*} [CommRing R] [CommRing S]

variable (l) in
/-- The *principal congruence subgroup* $`\Gamma(f)` of the symplectic group: the symplectic
matrices whose reduction along {lean}`f` is the identity. For $`f` equal to {name}`Int.castRingHom`
into {name}`ZMod` $`N` this is Siegel's $`\Gamma_g(N)`. -/
def Gamma (f : R →+* S) : Subgroup (GLSymplectic l R) :=
  (GSp.Gamma l f).comap (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R))

/-- Membership in $`\Gamma(f)`: the reduction is the identity matrix. -/
@[simp]
theorem mem_Gamma_iff {f : R →+* S} {M : GLSymplectic l R} :
    M ∈ Gamma l f ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).map f = 1 := by
  simp [Gamma]

/-- $`\Gamma(f)` is a normal subgroup of the symplectic group. -/
instance Gamma.normal (f : R →+* S) : (Gamma l f).Normal :=
  Subgroup.normal_comap _

/-- $`\Gamma(f)` is the kernel of reduction along {lean}`f`. -/
theorem Gamma_eq_ker (f : R →+* S) : Gamma l f = (map l f).ker := by
  ext M
  rw [mem_Gamma_iff, MonoidHom.mem_ker, ← Subtype.coe_inj, Units.ext_iff]
  simp

/-- Over a finite target ring, $`\Gamma(f)` has finite index. -/
instance Gamma.finiteIndex [Finite S] (f : R →+* S) : (Gamma l f).FiniteIndex := by
  rw [Gamma_eq_ker]
  infer_instance

variable [Nonempty l]

variable (l) in
/-- The *congruence subgroup* $`\Gamma_0(f)` of the symplectic group: the symplectic matrices whose
lower-left block vanishes after reduction along {lean}`f`. For $`f` equal to {name}`Int.castRingHom`
into {name}`ZMod` $`N` this is Siegel's $`\Gamma_0^{(g)}(N) = \{\gamma : C \equiv 0 \bmod N\}`. -/
noncomputable def Gamma0 (f : R →+* S) : Subgroup (GLSymplectic l R) :=
  (GSp.Gamma0 l f).comap (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R))

/-- Membership in $`\Gamma_0(f)`: the reduction of the lower-left block vanishes. -/
@[simp]
theorem mem_Gamma0_iff {f : R →+* S} {M : GLSymplectic l R} :
    M ∈ Gamma0 l f ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0 := by
  rw [Gamma0, Subgroup.mem_comap, GSp.mem_Gamma0_iff, GSp.multiplier_inclusion]
  simp

variable (l) in
/-- The *congruence subgroup* $`\Gamma_1(f)` of the symplectic group: the symplectic matrices whose
reduction along {lean}`f` has the form $`\begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix}`. For $`f`
equal to {name}`Int.castRingHom` into {name}`ZMod` $`N` this is Siegel's
$`\Gamma_1^{(g)}(N) = \{\gamma : A \equiv D \equiv 1,\ C \equiv 0 \bmod N\}`. -/
noncomputable def Gamma1 (f : R →+* S) : Subgroup (GLSymplectic l R) :=
  (GSp.Gamma1 l f).comap (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R))

/-- Membership in $`\Gamma_1(f)`: the reduction is $`\begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix}`.
-/
@[simp]
theorem mem_Gamma1_iff {f : R →+* S} {M : GLSymplectic l R} :
    M ∈ Gamma1 l f ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁.map f = 1 ∧
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0 ∧
          ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂.map f = 1 := by
  rw [Gamma1, Subgroup.mem_comap, GSp.mem_Gamma1_iff, Subgroup.coe_inclusion]

/-- $`\Gamma(f) \le \Gamma_1(f)`. -/
theorem Gamma_le_Gamma1 (f : R →+* S) : Gamma l f ≤ Gamma1 l f :=
  Subgroup.comap_mono (GSp.Gamma_le_Gamma1 f)

/-- $`\Gamma_1(f) \le \Gamma_0(f)`. -/
theorem Gamma1_le_Gamma0 (f : R →+* S) : Gamma1 l f ≤ Gamma0 l f :=
  Subgroup.comap_mono (GSp.Gamma1_le_Gamma0 f)

/-- Over a finite target ring, $`\Gamma_1(f)` has finite index. -/
instance Gamma1.finiteIndex [Finite S] (f : R →+* S) : (Gamma1 l f).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 f)

/-- Over a finite target ring, $`\Gamma_0(f)` has finite index. -/
instance Gamma0.finiteIndex [Finite S] (f : R →+* S) : (Gamma0 l f).FiniteIndex :=
  Subgroup.finiteIndex_of_le ((Gamma_le_Gamma1 f).trans (Gamma1_le_Gamma0 f))

/-- $`-1` lies in $`\Gamma(f)` exactly when $`2 = 0` in the target ring. -/
theorem mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one {f : R →+* S} {M : GLSymplectic l R}
    (hM : (M : GL (l ⊕ l) R) = -1) : M ∈ Gamma l f ↔ (2 : S) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty l›
  rw [mem_Gamma_iff, hM, ← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
  refine ⟨fun h ↦ by simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inl i), fun h ↦ ?_⟩
  ext a b
  rcases eq_or_ne a b with rfl | hab <;> simp [*]

/-- $`-1` lies in $`\Gamma_0(f)` for every {lean}`f`. -/
theorem mem_Gamma0_of_coe_eq_neg_one {f : R →+* S} {M : GLSymplectic l R}
    (hM : (M : GL (l ⊕ l) R) = -1) : M ∈ Gamma0 l f := by
  rw [mem_Gamma0_iff, hM, Units.val_neg, Units.val_one]
  ext i j
  simp [toBlocks₂₁]

end GLSymplectic

end TauCeti
