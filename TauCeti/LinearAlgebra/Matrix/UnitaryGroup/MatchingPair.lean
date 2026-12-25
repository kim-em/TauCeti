/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Algebra.IdempotentCut
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Splitting
public import TauCeti.Algebra.Star.RootQuotient
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Map
import TauCeti.Algebra.Polynomial.AlgebraMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm roots, matching pairs and split cocycles for unitary matrices

Let $`R` be a commutative ring with involution, $`\sigma` a ring endomorphism of $`R` commuting with
{name}`star`, $`q` a length and $`u : R`. On the unitary group of {forward_lean}`Matrix n n R`,
$`\sigma` acts entrywise ({name}`Matrix.unitaryMap`), and $`N` denotes the twisted norm of length
$`q` of this action. An element of twisted norm $`\gamma` is produced as a root quotient
$`a \cdot z(\gamma)^{\mathsf{H}} = z(\gamma)` ({name}`Polynomial.IsRootQuotient`) of a polynomial
$`z` attached to the characteristic polynomial of $`\gamma`; the element $`u` records where this is
required, with the conditions multiplied by $`u` or by $`1 - u`.

## Main definitions

* {forward}`Matrix.IsNormRoot` n σ q u D P z: $`z` is a norm root for $`P`:
  $`(1 - u) \cdot z = (1 - u) \cdot 1`, and for every unitary $`\gamma` with characteristic
  polynomial $`P`, the determinant of $`z(B)` lies in $`D \le R^x` at every square matrix root $`B`
  of $`P`, and $`1 + u \cdot (\gamma - 1)` is a root quotient at $`\gamma` of the twisted norm of
  $`z` under $`\sigma` on coefficients.
* {forward}`Matrix.IsMatchingPair` hσ q u D j K f φ: the functions $`f` on $`A` and $`\varphi` on
  the unitary group match: $`\varphi` is invariant under the twisted conjugation
  $`\delta \mapsto k^{-1} \cdot \delta \cdot \sigma(k)` by $`K`, and every $`\sigma`-fixed
  characteristic polynomial of some $`j(g)` with $`f g \ne 0` or of some $`N \delta` with
  $`\varphi \delta \ne 0` has a norm root $`z` such that the unitary root quotients $`a` of
  $`u \cdot z` at each unitary $`\gamma` with that characteristic polynomial compare $`f` and
  $`\varphi`.
* {forward}`Matrix.unitaryCuts` hu: the cuts {name}`IsIdempotentElem.cut` at $`u` (index
  {name}`true`) and at $`1 - u` (index {name}`false`) of a unitary matrix, where the cut of $`g` at
  $`e` is $`e \cdot g + (1 - e) \cdot 1`, which is $`g` where $`e` is $`1` and $`1` where $`e` is
  $`0`. The cocycles of a subgroup $`K` split on the support of $`u` when
  {name}`MonoidHom.TwistedCocycleSplitsOn` holds for the cuts {forward}`Matrix.unitaryCuts` hu,
  the action {name}`Matrix.unitaryMap` σ hσ, the length $`q`, the index set
  {lean}`({true} : Set Bool)` and $`K`, which
  {forward}`Matrix.twistedCocycleSplitsOn_unitaryCuts_iff` unfolds.

## Main results

* {forward}`Matrix.isNormRoot_iff`, {forward}`Matrix.isMatchingPair_iff`: the defining conditions of
  norm roots and matching pairs, with projections such as
  {forward}`Matrix.IsNormRoot.isRootQuotient` and {forward}`Matrix.IsMatchingPair.invariant`.
* {forward}`Matrix.unitaryCuts_unitaryMap`: if $`\sigma` fixes $`u`, the cuts at $`u` and at
  $`1 - u` commute with the entrywise action of $`\sigma`.
* {forward}`Matrix.twistedCocycleSplitsOn_unitaryCuts_iff`: for a monoid endomorphism $`\tau` of the
  unitary group, {name}`MonoidHom.TwistedCocycleSplitsOn` holds for the cuts
  {forward}`Matrix.unitaryCuts` hu, $`\tau`, $`q`, the index set {lean}`({true} : Set Bool)` and
  $`K` exactly when every $`s \in K` with $`\operatorname{twistedNorm}(\tau, q, s) = 1` has
  $`t \in K` with $`(1 - u) \cdot t = (1 - u) \cdot 1` and
  $`u \cdot (t^{-1} \cdot s \cdot \tau(t)) = u \cdot 1`.
* {forward}`Matrix.isNormRoot_X_add_one`: $`X + 1` is a norm root, with $`q = 1`, $`u = 1` and
  $`D = \top`, for every $`P` coprime to $`X + 1`.
* {forward}`Matrix.isMatchingPair_id_self`: with $`q = 1`, $`u = 1`, $`D = \top` and
  $`j = \operatorname{id}`, a function $`\varphi` invariant under the twisted conjugation by $`K`,
  supported on unitaries whose characteristic polynomial is coprime to $`X + 1`, forms a matching
  pair with itself.

## Provenance

Ported from the source's New.IsNormRoot, the source's New.IsMatchingPair and the source's
New.CocyclesSplit in [src/Lib/GaloisRep/BaseChange/Defs.lean][Defs] of the Riemann Hypothesis
repository ({url}`https://github.com/leanprover-community/riemann-hypothesis`, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
{url}`https://github.com/lsernau/grh-lean`). Here the unitary group is {name}`unitary` of the matrix
ring, the values of $`f` and $`\varphi` lie in any type with a zero, and the split cocycles are an
instance of {name}`MonoidHom.TwistedCocycleSplitsOn`.

[Defs]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/GaloisRep/BaseChange/Defs.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

variable (n) in
/-- {lean}`z` is a *norm root* for {lean}`P`, with {lean}`σ`, the length {lean}`q`, {lean}`u` and
$`D \le R^x`, if $`(1 - u) \cdot z = (1 - u) \cdot 1`, and every unitary $`\gamma` with
characteristic polynomial {lean}`P` has: $`\det z(B)` is the value of a unit in {lean}`D` for every
square matrix $`B` with $`P(B) = 0`, and $`1 + u \cdot (\gamma - 1)` is a root quotient at $`\gamma`
of the twisted norm of length {lean}`q` of {lean}`z` under {lean}`σ` on coefficients. -/
def IsNormRoot (σ : R →+* R) (q : ℕ) (u : R) (D : Subgroup Rˣ) (P z : R[X]) : Prop :=
  (1 - u) • z = (1 - u) • 1 ∧
  ∀ γ : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
    (∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), aeval B P = 0 →
      ∃ d ∈ D, (d : R) = (aeval B z).det) ∧
    IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
      (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1))

/-- The defining conditions of a norm root. -/
theorem isNormRoot_iff {σ : R →+* R} {q : ℕ} {u : R} {D : Subgroup Rˣ} {P z : R[X]} :
    IsNormRoot n σ q u D P z ↔
      (1 - u) • z = (1 - u) • 1 ∧
      ∀ γ : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        (∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), aeval B P = 0 →
          ∃ d ∈ D, (d : R) = (aeval B z).det) ∧
        IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
          (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1)) :=
  Iff.rfl

namespace IsNormRoot

variable {σ : R →+* R} {q : ℕ} {u : R} {D : Subgroup Rˣ} {P z : R[X]}

/-- A norm root {lean}`z` satisfies $`(1 - u) \cdot z = (1 - u) \cdot 1`. -/
theorem one_sub_smul_eq (hz : IsNormRoot n σ q u D P z) : (1 - u) • z = (1 - u) • 1 :=
  hz.1

/-- If some unitary matrix has characteristic polynomial {lean}`P`, then for a norm root {lean}`z`
for {lean}`P`, $`\det z(B)` is the value of a unit in {lean}`D` at every square matrix root
{lean}`B` of {lean}`P`. -/
theorem exists_mem_eq_det (hz : IsNormRoot n σ q u D P z) {γ : unitary (Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P) {k : ℕ} {B : Matrix (Fin k) (Fin k) R}
    (hB : aeval B P = 0) : ∃ d ∈ D, (d : R) = (aeval B z).det :=
  (hz.2 γ hγ).1 k B hB

/-- For a norm root {lean}`z` for {lean}`P` and a unitary {lean}`γ` with characteristic polynomial
{lean}`P`, $`1 + u \cdot (\gamma - 1)` is a root quotient at {lean}`γ` of the twisted norm of
{lean}`z`. -/
theorem isRootQuotient (hz : IsNormRoot n σ q u D P z) {γ : unitary (Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P) :
    IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
      (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1)) :=
  (hz.2 γ hγ).2

end IsNormRoot

/-- The functions {lean}`f` on {lean}`A` and {lean}`φ` on the unitary group form a *matching pair*,
for {lean}`j : A → unitary (Matrix n n R)`, a subgroup {lean}`K`, the twisted norm $`N` of length
{lean}`q` of {name}`Matrix.unitaryMap` σ hσ, {lean}`u` and {lean}`D`, if {lean}`φ` is invariant
under $`\delta \mapsto k^{-1} \cdot \delta \cdot \sigma(k)` for $`k \in K`, and every
{lean}`σ`-fixed characteristic polynomial $`P` of some $`j(g)` with $`f g \ne 0` or of some
$`N \delta` with $`\varphi \delta \ne 0` has a norm root $`z` ({name}`Matrix.IsNormRoot`) such that
for all unitary $`\gamma` with characteristic polynomial $`P` and every unitary root quotient $`a`
of $`u \cdot z` at $`\gamma`: $`f g = \varphi a` whenever $`j g = \gamma = N a`, and
$`a^{-1} \cdot \delta \in K` whenever $`N \delta = \gamma` and $`\varphi \delta \ne 0`. -/
def IsMatchingPair {σ : R →+* R} (hσ : ∀ x, σ (star x) = star (σ x)) (q : ℕ) (u : R)
    (D : Subgroup Rˣ) {A M : Type*} [Zero M] (j : A → unitary (Matrix n n R))
    (K : Subgroup (unitary (Matrix n n R))) (f : A → M) (φ : unitary (Matrix n n R) → M) :
    Prop :=
  (∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ) ∧
  ∀ P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
      (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ),
    P.map σ = P → ∃ z : R[X], IsNormRoot n σ q u D P z ∧
      ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
        ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K

/-- The defining conditions of a matching pair. -/
theorem isMatchingPair_iff {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)} {q : ℕ} {u : R}
    {D : Subgroup Rˣ} {A M : Type*} [Zero M] {j : A → unitary (Matrix n n R)}
    {K : Subgroup (unitary (Matrix n n R))} {f : A → M} {φ : unitary (Matrix n n R) → M} :
    IsMatchingPair hσ q u D j K f φ ↔
      (∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ) ∧
      ∀ P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
          (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ),
        P.map σ = P → ∃ z : R[X], IsNormRoot n σ q u D P z ∧
          ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
            IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
            (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
            ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K :=
  Iff.rfl

namespace IsMatchingPair

variable {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)} {q : ℕ} {u : R} {D : Subgroup Rˣ}
  {A M : Type*} [Zero M] {j : A → unitary (Matrix n n R)} {K : Subgroup (unitary (Matrix n n R))}
  {f : A → M} {φ : unitary (Matrix n n R) → M}

/-- In a matching pair, {lean}`φ` is invariant under the twisted conjugation
$`\delta \mapsto k^{-1} \cdot \delta \cdot \sigma(k)` by $`k \in K`. -/
theorem invariant (h : IsMatchingPair hσ q u D j K f φ) {k : unitary (Matrix n n R)} (hk : k ∈ K)
    (δ : unitary (Matrix n n R)) : φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ :=
  h.1 k hk δ

/-- In a matching pair, every {lean}`σ`-fixed characteristic polynomial {lean}`P` of some $`j(g)`
with $`f g \ne 0` or of some $`N \delta` with $`\varphi \delta \ne 0` has a norm root $`z` such that
the unitary root quotients $`a` of $`u \cdot z` at each unitary $`\gamma` with characteristic
polynomial {lean}`P` compare {lean}`f` and {lean}`φ`. -/
theorem exists_isNormRoot (h : IsMatchingPair hσ q u D j K f φ) {P : R[X]}
    (hP : P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
      (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ))
    (hPσ : P.map σ = P) :
    ∃ z : R[X], IsNormRoot n σ q u D P z ∧
      ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
        ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K :=
  h.2 P hP hPσ

end IsMatchingPair

/-- $`X + 1` is a norm root, with $`q = 1`, $`u = 1` and $`D = \top`, for every {lean}`P` coprime to
$`X + 1` (equivalently, $`P(-1)` is a unit, by
{name (scope := "TauCeti.Algebra.Polynomial.RingDivision")}`Polynomial.isCoprime_X_sub_C_iff_isUnit_eval`).
-/
theorem isNormRoot_X_add_one (σ : R →+* R) {P : R[X]} (hP : IsCoprime P (X + 1)) :
    IsNormRoot n σ 1 1 ⊤ P (X + 1) := by
  refine isNormRoot_iff.2 ⟨by simp, fun γ _ ↦ ⟨fun k B hB ↦ ?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := (isUnit_iff_isUnit_det _).1 (isUnit_aeval_of_isCoprime hB hP)
    exact ⟨d, Subgroup.mem_top d, hd⟩
  · simp only [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero, map_one, mul_one,
      one_smul, add_sub_cancel, isRootQuotient_iff, map_add, aeval_X, star_add, star_one,
      mul_add, add_comm]
    rw [Unitary.mul_star_self_of_mem γ.property]

/-- With $`q = 1`, $`u = 1`, $`D = \top` and $`j = \operatorname{id}`, a function {lean}`φ` on the
unitary group forms a matching pair with itself if it is invariant under the twisted conjugation by
{lean}`K` and the characteristic polynomial of every $`\delta` with $`\varphi \delta \ne 0` is
coprime to $`X + 1`. -/
theorem isMatchingPair_id_self {σ : R →+* R} (hσ : ∀ x, σ (star x) = star (σ x)) {M : Type*}
    [Zero M] {K : Subgroup (unitary (Matrix n n R))} {φ : unitary (Matrix n n R) → M}
    (hK : ∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ)
    (hφ : ∀ δ, φ δ ≠ 0 → IsCoprime (δ : Matrix n n R).charpoly (X + 1)) :
    IsMatchingPair hσ 1 1 ⊤ id K φ φ := by
  have hN : ∀ δ : unitary (Matrix n n R), (unitaryMap σ hσ).twistedNorm 1 δ = δ := fun δ ↦ by
    simp
  refine isMatchingPair_iff.2 ⟨hK, ?_⟩
  rintro P hPmem -
  simp only [Set.image_id, hN, Set.image_id', Set.union_self, Set.mem_image] at hPmem
  obtain ⟨δ, hδ, rfl⟩ := hPmem
  have hz := isNormRoot_X_add_one (n := n) σ (hφ δ hδ)
  refine ⟨X + 1, hz, fun γ a hγ ha ↦ ?_⟩
  have hu : IsUnit (aeval (γ : Matrix n n R) (X + 1 : R[X])) :=
    isUnit_aeval_of_isCoprime (by rw [← hγ]; exact aeval_self_charpoly _) (hφ δ hδ)
  have hγa : a = γ := Subtype.ext <| IsRootQuotient.eq_of_isUnit hu (by simpa using ha)
    (by simpa using hz.isRootQuotient hγ)
  subst hγa
  simp

/-- The cuts of a unitary matrix at the idempotent {lean}`u` (index {name}`true`) and at $`1 - u`
(index {name}`false`). -/
def unitaryCuts {u : R} (hu : IsIdempotentElem u) (b : Bool) :
    unitary (Matrix n n R) →* Matrix n n R :=
  (cond b hu.cut hu.one_sub.cut).comp (Submonoid.subtype _)

/-- The cut of a unitary matrix {lean}`g` at index {name}`true` is its cut
{name}`IsIdempotentElem.cut` at {lean}`u`. -/
@[simp]
theorem unitaryCuts_true_apply {u : R} (hu : IsIdempotentElem u) (g : unitary (Matrix n n R)) :
    unitaryCuts hu true g = hu.cut (g : Matrix n n R) :=
  (rfl)

/-- The cut of a unitary matrix {lean}`g` at index {name}`false` is its cut
{name}`IsIdempotentElem.cut` at $`1 - u`. -/
@[simp]
theorem unitaryCuts_false_apply {u : R} (hu : IsIdempotentElem u) (g : unitary (Matrix n n R)) :
    unitaryCuts hu false g = hu.one_sub.cut (g : Matrix n n R) :=
  (rfl)

/-- If {lean}`σ` fixes the idempotent {lean}`u`, the cuts of a unitary matrix at {lean}`u` and at
$`1 - u` commute with the entrywise action of {lean}`σ`. -/
theorem unitaryCuts_unitaryMap {u : R} (hu : IsIdempotentElem u) {σ : R →+* R}
    (hσ : ∀ x, σ (star x) = star (σ x)) (hσu : σ u = u) (b : Bool) (x : unitary (Matrix n n R)) :
    unitaryCuts hu b (unitaryMap σ hσ x) = (unitaryCuts hu b x).map σ := by
  have hf (r : R) (M : Matrix n n R) : (r • M).map σ = σ r • M.map σ :=
    Matrix.map_smul' _ _ _ (map_mul σ)
  cases b
  · simpa using (hu.one_sub.map_cut hu.one_sub (φ := σ) (by simp [hσu]) σ.mapMatrix hf x.val).symm
  · simpa using (hu.map_cut hu hσu σ.mapMatrix hf x.val).symm

/-- {lean}`MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) τ q {true} K` holds exactly when every
$`s \in K` with $`\operatorname{twistedNorm}(\tau, q, s) = 1` has some $`t \in K` with
$`(1 - u) \cdot t = (1 - u) \cdot 1` and $`u \cdot (t^{-1} \cdot s \cdot \tau(t)) = u \cdot 1`. For
$`\tau` equal to {name}`Matrix.unitaryMap` σ hσ, this says that the cocycles of {lean}`K` *split on
the support of the idempotent {lean}`u`*: $`t` is $`1` off the support of {lean}`u`, and
$`t^{-1} \cdot s \cdot \sigma(t) = 1` on it. -/
theorem twistedCocycleSplitsOn_unitaryCuts_iff {u : R} (hu : IsIdempotentElem u)
    {τ : unitary (Matrix n n R) →* unitary (Matrix n n R)} {q : ℕ}
    {K : Subgroup (unitary (Matrix n n R))} :
    MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) τ q {true} K ↔
      ∀ s ∈ K, τ.twistedNorm q s = 1 → ∃ t ∈ K,
        (1 - u) • (t : Matrix n n R) = (1 - u) • 1 ∧
        u • ((t⁻¹ * s * τ t : unitary (Matrix n n R)) : Matrix n n R) = u • 1 := by
  have h_compl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  simp only [MonoidHom.twistedCocycleSplitsOn_iff, MonoidHom.mem_kerOn, h_compl,
    Set.mem_singleton_iff, forall_eq, unitaryCuts_true_apply, unitaryCuts_false_apply,
    IsIdempotentElem.cut_eq_one_iff]

end Matrix
