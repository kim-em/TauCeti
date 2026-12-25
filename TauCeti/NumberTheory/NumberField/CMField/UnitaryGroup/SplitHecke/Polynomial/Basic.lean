/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Split-place Hecke polynomials and eigenforms for the finite adelic unitary group

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` its finite adelic unitary group
({name}`TauCeti.finiteAdelicUnitaryGroup`), and $`\rho` a representation of $`G_f` on an $`A`-module
$`W` over a commutative ring $`A`. At a split finite place $`w` of $`E`
($`\operatorname{conjPlace}(w) \ne w`) with residue cardinality $`q_w = \#(\mathcal{O}_E / w)`,
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic` defines the
spherical subspace $`\operatorname{splitSphericalVectors}_\rho(w, hw)` and the Hecke operators
$`T_{w,j}` = {name}`Representation.splitHeckeOperator` applied to ρ, w, hw and j.

A vector $`v : W` *has Hecke polynomial $`P \in A[X]` at $`w`*
({forward}`Representation.HasSplitHeckePolynomialAt`) if $`v` is spherical at $`w` and there is a
sequence $`t : \operatorname{Fin}(n + 1) \to A` of eigenvalues with $`T_{w,j} v = t j \cdot v` for
all $`j : \operatorname{Fin}(n + 1)` such that $`P` is the $`\operatorname{GL}_n` Hecke polynomial
$`\operatorname{glnHeckePolynomial}(n, q_w, t) = \sum_{j=0}^n (-1)^j q_w^{j(j-1)/2} t_j X^{n-j}`.
When scalar multiplication $`a \mapsto a \cdot v` is injective (for instance, for any nonzero vector
over a field), $`T_{w,0} v = v` forces $`t(0) = 1`, so $`P` is unique, monic, and of degree $`n`
(when $`A` is nontrivial).

Building on {forward (full := Representation.HasSplitHeckePolynomialAt)}`HasSplitHeckePolynomialAt`,
a nonzero vector $`v` is a *split Hecke eigenform* for a system $`P` of polynomials
({forward}`Representation.IsSplitHeckeEigenform`) if for all but finitely many places $`w` whose
residue cardinality is prime, $`w` is split and $`v` has Hecke polynomial $`P(w)` at $`w`. It is
*spherical off a set $`S`* of places ({forward}`Representation.IsSphericalOff`) if $`v \ne 0`, $`v`
is fixed by the elements of $`K_0` trivial on $`S`, and $`v` has Hecke polynomial $`P(w)` at every
split $`w` with $`w \notin S` and $`\operatorname{conjPlace}(w) \notin S`.

## Main definitions

* {forward}`Representation.HasSplitHeckePolynomialAt` ρ w hw v P: $`v` is spherical at the split
  place $`w` and its Hecke eigenvalues $`t : \operatorname{Fin}(n + 1) \to A` assemble into
  $`P = \operatorname{glnHeckePolynomial}(n, q_w, t)`.
* {forward}`Representation.IsSplitHeckeEigenform` ρ v P: $`v \ne 0` and cofinitely many prime-norm
  places are split with Hecke polynomial $`P(w)`.
* {forward}`Representation.IsSphericalOff` ρ S v P: $`v \ne 0`, fixed by
  $`K_0 \cap \operatorname{supportedOn}(S^c)`, and with Hecke polynomial $`P(w)` at every split $`w`
  outside $`S \cup \operatorname{conj}(S)`.

## Main results

* {forward}`Representation.hasSplitHeckePolynomialAt_iff`,
  {forward}`Representation.hasSplitHeckePolynomialAt_glnHeckePolynomial`,
  {forward}`Representation.HasSplitHeckePolynomialAt.mem_splitSphericalVectors`,
  {forward}`Representation.HasSplitHeckePolynomialAt.exists_eigenvalues`: characteristic API for
  {forward (full := Representation.HasSplitHeckePolynomialAt)}`HasSplitHeckePolynomialAt`.
* {forward}`Representation.HasSplitHeckePolynomialAt.exists_eigenvalues_zero_eq_one`,
  {forward}`Representation.HasSplitHeckePolynomialAt.monic`,
  {forward}`Representation.HasSplitHeckePolynomialAt.natDegree_eq`,
  {forward}`Representation.HasSplitHeckePolynomialAt.unique`: when $`a \mapsto a \cdot v` is
  injective, the zeroth eigenvalue is $`1`, so $`P` is monic, of degree $`n` (when $`A` is
  nontrivial), and unique.
* {forward}`Representation.HasSplitHeckePolynomialAt.coeff_smul`,
  {forward}`Representation.HasSplitHeckePolynomialAt.smul`,
  {forward}`Representation.HasSplitHeckePolynomialAt.map`,
  {forward}`Representation.HasSplitHeckePolynomialAt.map_semilinear`,
  {forward}`Representation.HasSplitHeckePolynomialAt.apply_of_mem_supportedOn`: coefficient action
  and stability under scalars, intertwiners of $`\rho \circ \iota_w`, and group elements trivial at
  $`\{w, \operatorname{conj}(w)\}`.
* {forward}`Representation.isSplitHeckeEigenform_iff`,
  {forward}`Representation.IsSplitHeckeEigenform.ne_zero`,
  {forward}`Representation.IsSplitHeckeEigenform.eventually`,
  {forward}`Representation.IsSplitHeckeEigenform.eventually_eq`: characteristic API and eventual
  uniqueness for {forward (full := Representation.IsSplitHeckeEigenform)}`IsSplitHeckeEigenform`.
* {forward}`Representation.isSphericalOff_iff`, {forward}`Representation.IsSphericalOff.ne_zero`,
  {forward}`Representation.IsSphericalOff.apply_eq`,
  {forward}`Representation.IsSphericalOff.hasSplitHeckePolynomialAt`,
  {forward}`Representation.IsSphericalOff.mono`: characteristic API and monotonicity in $`S` for
  {forward (full := Representation.IsSphericalOff)}`IsSphericalOff`.
* {forward}`Representation.IsSphericalOff.isSplitHeckeEigenform`: a vector spherical off a finite
  set is a split Hecke eigenform.

## Attribution

Adapted and generalized from the source's New.HasHeckePolyAt, the source's New.IsEigenform, the
source's New.IsSphericalOff, the source's New.HasHeckePolyAt.isMonicOfDegree, and the source's
New.HasHeckePolyAt.unique in the file grh/src/Lib/GaloisRep/Main/Defs.lean and the file
grh/src/Lib/GaloisRep/Main/OddRank.lean of https://github.com/lsernau/grh-lean (Apache 2.0,
Copyright 2026 Anthropic, PBC), using Tau Ceti's {name}`TauCeti.glnHeckePolynomial` and
{name}`Representation.splitHeckeOperator` for arbitrary representations over a commutative ring.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W]

/-- A vector {lean}`v` of a representation {lean}`ρ` of $`G_f` *has Hecke polynomial {lean}`P`* at a
split finite place {lean}`w` ({lean}`w.conjPlace ≠ w`): {lean}`v` is spherical at {lean}`w`, and
there are eigenvalues $`t : \operatorname{Fin}(n + 1) \to A` with $`T_{w,j} v = t j \cdot v` for
every $`j : \operatorname{Fin}(n + 1)` such that
{lean}`fun t : Fin (n + 1) → A => P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t`.
-/
def HasSplitHeckePolynomialAt (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (v : W) (P : A[X]) : Prop :=
  v ∈ ρ.splitSphericalVectors w hw ∧
    ∃ t : Fin (n + 1) → A,
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v

/-- A vector {lean}`v` is a *split Hecke eigenform* for a system {lean}`P` of polynomials if
$`v \ne 0` and, for all but finitely many finite places $`w` of {lean}`E`, whenever
the residue cardinality $`\#(\mathcal{O}_E / w)` is prime, $`w` is split
($`\operatorname{conjPlace}(w) \ne w`) and {lean}`v` has Hecke polynomial $`P(w)` at $`w`. -/
def IsSplitHeckeEigenform (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (v : W) (P : HeightOneSpectrum (𝓞 E) → A[X]) : Prop :=
  v ≠ 0 ∧
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
        ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolynomialAt w hw v (P w)

/-- A vector {lean}`v` is *spherical off a set {lean}`S`* of finite places with Hecke polynomials
{lean}`P` if $`v \ne 0`, {lean}`v` is fixed by $`K_0 \cap \operatorname{supportedOn}(S^c)`, and
{lean}`v` has Hecke polynomial $`P(w)` at every split place $`w` with $`w \notin S` and
$`\operatorname{conjPlace}(w) \notin S`. -/
def IsSphericalOff (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (S : Set (HeightOneSpectrum (𝓞 E))) (v : W) (P : HeightOneSpectrum (𝓞 E) → A[X]) : Prop :=
  v ≠ 0 ∧
    (∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ, ρ g v = v) ∧
    ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w),
      w ∉ S → w.conjPlace ∉ S → ρ.HasSplitHeckePolynomialAt w hw v (P w)

section HasSplitHeckePolynomialAt

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W} {P P' : A[X]}

/-- Characterization of {name}`HasSplitHeckePolynomialAt`. -/
@[grind =]
theorem hasSplitHeckePolynomialAt_iff :
    ρ.HasSplitHeckePolynomialAt w hw v P ↔
      v ∈ ρ.splitSphericalVectors w hw ∧
        ∃ t : Fin (n + 1) → A,
          P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
          ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v :=
  Iff.rfl

/-- Constructor for {name}`HasSplitHeckePolynomialAt` from a spherical eigenvector and its
eigenvalues. -/
theorem hasSplitHeckePolynomialAt_glnHeckePolynomial (h_sph : v ∈ ρ.splitSphericalVectors w hw)
    {t : Fin (n + 1) → A} (ht : ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v) :
    ρ.HasSplitHeckePolynomialAt w hw v
      (TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t) :=
  ⟨h_sph, t, rfl, ht⟩

/-- A vector with a Hecke polynomial at {lean}`w` is spherical at {lean}`w`. -/
theorem HasSplitHeckePolynomialAt.mem_splitSphericalVectors
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : v ∈ ρ.splitSphericalVectors w hw :=
  hP.left

/-- A vector with Hecke polynomial {lean}`P` at {lean}`w` has a witnessing sequence of eigenvalues.
-/
theorem HasSplitHeckePolynomialAt.exists_eigenvalues
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ∃ t : Fin (n + 1) → A,
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v :=
  hP.right

/-- If $`a \mapsto a \cdot v` is injective and {lean}`v` has Hecke polynomial {lean}`P` at
{lean}`w`, then {lean}`P` arises from a sequence of eigenvalues with $`t(0) = 1`. -/
theorem HasSplitHeckePolynomialAt.exists_eigenvalues_zero_eq_one
    (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ∃ t : Fin (n + 1) → A, t 0 = 1 ∧
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨t, hv ?_, rfl, ht⟩
  have h0 := ht 0
  rw [Fin.val_zero, splitHeckeOperator_zero_apply hw h_sph] at h0
  dsimp only
  rw [← h0, one_smul]

/-- Each coefficient {lean}`P.coeff (n - j)` acts on {lean}`v` as
$`(-1)^j \cdot q_w^{j(j-1)/2}` times $`T_{w,j} v`. -/
theorem HasSplitHeckePolynomialAt.coeff_smul (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (j : Fin (n + 1)) :
    P.coeff (n - j) • v =
      ((-1) ^ (j : ℕ) * (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ (j : ℕ).choose 2) •
        ρ.splitHeckeOperator w hw j v := by
  rcases hP with ⟨_, t, rfl, ht⟩
  rw [TauCeti.coeff_glnHeckePolynomial, ht j, mul_smul]

/-- If $`a \mapsto a \cdot v` is injective, any Hecke polynomial of {lean}`v` at {lean}`w` is monic.
-/
theorem HasSplitHeckePolynomialAt.monic (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : P.Monic := by
  obtain ⟨_, ht0, rfl, _⟩ := hP.exists_eigenvalues_zero_eq_one hv
  exact TauCeti.monic_glnHeckePolynomial ht0

/-- If {lean}`A` is nontrivial and $`a \mapsto a \cdot v` is injective, any Hecke polynomial of
{lean}`v` at {lean}`w` has degree {lean}`n`. -/
theorem HasSplitHeckePolynomialAt.natDegree_eq [Nontrivial A]
    (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : P.natDegree = n := by
  obtain ⟨_, ht0, rfl, _⟩ := hP.exists_eigenvalues_zero_eq_one hv
  exact TauCeti.natDegree_glnHeckePolynomial (by rw [ht0]; exact one_ne_zero)

/-- If $`a \mapsto a \cdot v` is injective, a vector has at most one Hecke polynomial at a split
place {lean}`w`. -/
theorem HasSplitHeckePolynomialAt.unique (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) (hP' : ρ.HasSplitHeckePolynomialAt w hw v P') :
    P = P' := by
  rcases hP with ⟨_, t, rfl, ht⟩
  rcases hP' with ⟨_, t', rfl, ht'⟩
  congr 1
  ext j
  exact hv ((ht j).symm.trans (ht' j))

/-- Scaling a vector preserves its split-place Hecke polynomial. -/
theorem HasSplitHeckePolynomialAt.smul (hP : ρ.HasSplitHeckePolynomialAt w hw v P) (c : A) :
    ρ.HasSplitHeckePolynomialAt w hw (c • v) P := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨(ρ.splitSphericalVectors w hw).smul_mem c h_sph, t, rfl, fun j ↦ ?_⟩
  rw [map_smul, ht j, smul_comm]

/-- A {lean}`σ`-semilinear map intertwining $`\rho \circ \iota_w` and $`\rho' \circ \iota_w` sends a
vector with Hecke polynomial {lean}`P` at {lean}`w` to a vector with Hecke polynomial
{lean}`P.map σ` at {lean}`w`. -/
theorem HasSplitHeckePolynomialAt.map_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
    (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ρ'.HasSplitHeckePolynomialAt w hw (L v) (P.map σ) := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨map_mem_splitSphericalVectors_semilinear hw L hL h_sph, fun j ↦ σ (t j), ?_, fun j ↦ ?_⟩
  · rw [map_glnHeckePolynomial, map_natCast]
  · rw [← map_splitHeckeOperator_apply_semilinear hw L hL j v, ht j, LinearMap.map_smulₛₗ]

/-- A linear map intertwining $`\rho \circ \iota_w` and $`\rho' \circ \iota_w` preserves
{name}`HasSplitHeckePolynomialAt`. -/
theorem HasSplitHeckePolynomialAt.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : ρ'.HasSplitHeckePolynomialAt w hw (L v) P := by
  simpa using hP.map_semilinear L hL

/-- Elements of $`G_f` trivial at {lean}`w` and {lean}`w.conjPlace` preserve
{name}`HasSplitHeckePolynomialAt`. -/
theorem HasSplitHeckePolynomialAt.apply_of_mem_supportedOn
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : ρ.HasSplitHeckePolynomialAt w hw (ρ g v) P :=
  hP.map (ρ g) (apply_ofSplitPlace_comm hw hg)

end HasSplitHeckePolynomialAt

section IsSplitHeckeEigenform

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {v : W} {P P' : HeightOneSpectrum (𝓞 E) → A[X]}

/-- Characterization of {name}`IsSplitHeckeEigenform`. -/
@[grind =]
theorem isSplitHeckeEigenform_iff :
    ρ.IsSplitHeckeEigenform v P ↔
      v ≠ 0 ∧
        ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
          (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
            ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  Iff.rfl

/-- A split Hecke eigenform is nonzero. -/
theorem IsSplitHeckeEigenform.ne_zero (hP : ρ.IsSplitHeckeEigenform v P) : v ≠ 0 :=
  hP.left

/-- Cofinitely many prime-norm places of a split Hecke eigenform are split with Hecke polynomial
$`P(w)`. -/
theorem IsSplitHeckeEigenform.eventually (hP : ρ.IsSplitHeckeEigenform v P) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
        ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  hP.right

/-- If $`a \mapsto a \cdot v` is injective, any two Hecke polynomial systems for the same split
Hecke eigenform agree at all but finitely many prime-norm places. -/
theorem IsSplitHeckeEigenform.eventually_eq (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.IsSplitHeckeEigenform v P) (hP' : ρ.IsSplitHeckeEigenform v P') :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime → P w = P' w := by
  filter_upwards [hP.eventually, hP'.eventually] with w hw hw' hq
  obtain ⟨hsplit, hPw⟩ := hw hq
  obtain ⟨_, hP'w⟩ := hw' hq
  exact hPw.unique hv hP'w

end IsSplitHeckeEigenform

section IsSphericalOff

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {S S' : Set (HeightOneSpectrum (𝓞 E))} {v : W} {P : HeightOneSpectrum (𝓞 E) → A[X]}

/-- Characterization of {name}`IsSphericalOff`. -/
@[grind =]
theorem isSphericalOff_iff :
    ρ.IsSphericalOff S v P ↔
      v ≠ 0 ∧
        (∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ, ρ g v = v) ∧
        ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w),
          w ∉ S → w.conjPlace ∉ S → ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  Iff.rfl

/-- A vector spherical off {lean}`S` is nonzero. -/
theorem IsSphericalOff.ne_zero (hP : ρ.IsSphericalOff S v P) : v ≠ 0 :=
  hP.left

/-- A vector spherical off {lean}`S` is fixed by every element of $`K_0` trivial on {lean}`S`. -/
theorem IsSphericalOff.apply_eq (hP : ρ.IsSphericalOff S v P)
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ) :
    ρ g v = v :=
  hP.right.left g hg

/-- A vector spherical off {lean}`S` has Hecke polynomial {lean}`P w` at every split place {lean}`w`
with $`w \notin S` and {lean}`w.conjPlace ∉ S`. -/
theorem IsSphericalOff.hasSplitHeckePolynomialAt (hP : ρ.IsSphericalOff S v P)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (hwS : w ∉ S)
    (hwcS : w.conjPlace ∉ S) : ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  hP.right.right w hw hwS hwcS

/-- Enlarging the set {lean}`S` of excluded places preserves {name}`IsSphericalOff`. -/
theorem IsSphericalOff.mono (hS : S ⊆ S') (hP : ρ.IsSphericalOff S v P) :
    ρ.IsSphericalOff S' v P :=
  ⟨hP.ne_zero, fun _ hg ↦ hP.apply_eq ⟨hg.left, supportedOn_mono (Set.compl_subset_compl.mpr hS)
      hg.right⟩,
    fun _ hw hw' hwc' ↦ hP.hasSplitHeckePolynomialAt hw (fun h ↦ hw' (hS h))
      (fun h ↦ hwc' (hS h))⟩

/-- A vector spherical off a finite set {lean}`S` with Hecke polynomials {lean}`P` is a split Hecke
eigenform for {lean}`P`. -/
theorem IsSphericalOff.isSplitHeckeEigenform (hS : S.Finite) (hv : ρ.IsSphericalOff S v P) :
    ρ.IsSplitHeckeEigenform v P := by
  refine isSplitHeckeEigenform_iff.mpr ⟨hv.ne_zero, ?_⟩
  filter_upwards [hS.union_preimage_conjPlace.compl_mem_cofinite,
    (TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq E).compl_mem_cofinite]
    with w hw hsplit hq
  have hs : w.conjPlace ≠ w := fun heq ↦
    hsplit ⟨by rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply], heq⟩
  exact ⟨hs, hv.hasSplitHeckePolynomialAt hs (fun h ↦ hw (.inl h)) fun h ↦ hw (.inr h)⟩

end IsSphericalOff

end Representation
