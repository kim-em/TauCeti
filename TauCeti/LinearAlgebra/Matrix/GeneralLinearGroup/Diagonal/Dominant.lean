/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dominant diagonal matrices in $`\operatorname{GL}_m(R)` for a valuation

Given a valuation $`v : \operatorname{Valuation}(R, \Gamma_0)` on a ring $`R` and a finite
preordered index type $`m`, a diagonal matrix
{name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`t`
($`t : m \to R^x`) is _dominant_ if its diagonal entries have weakly increasing multiplicative
valuations ($`i \le j \to v(t(i)) \le v(t(j))`).

This file packages these matrices as the submonoid {forward}`Valuation.dominantDiagSubmonoid` for
$`v` and $`m` of $`\operatorname{GL}(m, R)`, defined as the image of {name}`TauCeti.dominantTorus`
for $`m` and $`v` under {name}`Matrix.GeneralLinearGroup.diagonal`:

* {forward}`Valuation.dominantDiagSubmonoid`: the submonoid $`T^+ \subseteq \operatorname{GL}_m(R)`
  of dominant diagonal matrices.
* {forward}`Valuation.mem_dominantDiagSubmonoid_iff`: existential membership characterization.
* {forward}`Valuation.diagGL_mem_dominantDiagSubmonoid_iff`:
  {name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`t` lies in
  {forward}`Valuation.dominantDiagSubmonoid` for $`v` and $`m` iff $`i \mapsto v(t(i))` is monotone.
* {forward}`Valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid`: if $`v (\varpi : R) \le 1`, then
  {name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` of
  $`i \mapsto (\text{if } a \le i \text{ then } \varpi^{-1} \text{ else } 1)` lies in
  {forward}`Valuation.dominantDiagSubmonoid` for $`v` and $`m`.
* {forward}`Valuation.dominantDiagSubmonoid_mul_comm`: elements of
  {forward}`Valuation.dominantDiagSubmonoid` for $`v` and $`m` commute when $`R` is commutative.
* {forward}`ValuationSubring.unitDiag`: the monoid homomorphism embedding integral unit diagonal
  matrices $`d : m \to A^x` into {forward}`Valuation.dominantDiagSubmonoid` for
  {name}`ValuationSubring.valuation` of $`A` and $`m`.
* {forward}`ValuationSubring.unitDiag_mul_permutationGL`: commuting
  {forward}`ValuationSubring.unitDiag` of $`A` applied to $`d` past
  $`\operatorname{permutationGL}(\sigma)` permutes its entries to $`d \circ \sigma`.
* {forward}`ValuationSubring.unitDiag_mulSingle_coe`,
  {forward}`ValuationSubring.unitDiag_mulSingle_mul_permutationGL`: evaluation of
  {forward}`ValuationSubring.unitDiag` of $`A` on {name}`Pi.mulSingle` and its commutation with
  $`\operatorname{permutationGL}(\sigma)`.
* {forward}`Valuation.IsEquiv.map_diagGL_mem_dominantDiagSubmonoid_iff`: invariance of
  {forward (full := Valuation.dominantDiagSubmonoid)}`dominantDiagSubmonoid` under equivalent
  valuations.
-/

public section

open Matrix TauCeti

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
  {m : Type*} [Fintype m] [DecidableEq m] [Preorder m]

/-- The submonoid of $`\operatorname{GL}_m(R)` consisting of dominant diagonal matrices
{name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`t`, where
$`t : m \to R^x` has weakly increasing multiplicative valuations
($`i \le j \to v(t(i)) \le v(t(j))`). -/
def dominantDiagSubmonoid (m : Type*) [Fintype m] [DecidableEq m] [Preorder m] :
    Submonoid (GL m R) :=
  (dominantTorus m v).map GeneralLinearGroup.diagonal

/-- A matrix lies in {lean}`v.dominantDiagSubmonoid m` iff it is
{name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`t` for some
$`t : m \to R^x` with weakly increasing multiplicative valuations. -/
theorem mem_dominantDiagSubmonoid_iff {g : GL m R} :
    g ∈ v.dominantDiagSubmonoid m ↔
      ∃ t : m → Rˣ, (Monotone fun i ↦ v (t i : R)) ∧ GeneralLinearGroup.diagonal t = g := by
  simp [dominantDiagSubmonoid]

/-- A diagonal matrix {lean}`GeneralLinearGroup.diagonal t` lies in
{lean}`v.dominantDiagSubmonoid m` iff its diagonal entries have weakly increasing multiplicative
valuations. -/
@[simp]
theorem diagGL_mem_dominantDiagSubmonoid_iff {t : m → Rˣ} :
    GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m ↔ Monotone fun i ↦ v (t i : R) := by
  simpa only [dominantDiagSubmonoid, mem_dominantTorus_iff] using
    (Submonoid.mem_map_iff_mem GeneralLinearGroup.diagonal_injective (S := dominantTorus m v)
        (x := t))

/-- If {lean}`v (ϖ : R) ≤ 1`, then the step diagonal matrix
{lean}`GeneralLinearGroup.diagonal (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` lies in
{lean}`v.dominantDiagSubmonoid m`. -/
theorem diagGL_ite_inv_mem_dominantDiagSubmonoid {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {m : Type*} [Fintype m]
    [DecidableEq m] [Preorder m] [DecidableLE m] {ϖ : Rˣ} (hϖ : v (ϖ : R) ≤ 1) (a : m) :
    GeneralLinearGroup.diagonal (fun i ↦ if a ≤ i then ϖ⁻¹ else 1) ∈ v.dominantDiagSubmonoid m := by
  have hne : v (ϖ : R) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← map_mul, Units.mul_inv, map_one]; exact one_ne_zero)
  have h1 : 1 ≤ (v (ϖ : R))⁻¹ := (one_le_inv₀ (pos_iff_ne_zero.mpr hne)).mpr hϖ
  rw [diagGL_mem_dominantDiagSubmonoid_iff]
  intro i j hij
  by_cases hi : a ≤ i
  · simp [hi, hi.trans hij]
  · by_cases hj : a ≤ j <;> simp [hi, hj, h1]

/-- Elements of {lean}`v.dominantDiagSubmonoid m` commute when {lean}`R` is a commutative ring. -/
theorem dominantDiagSubmonoid_mul_comm {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
    {m : Type*} [Fintype m] [DecidableEq m] [Preorder m]
    (s t : v.dominantDiagSubmonoid m) : s * t = t * s := by
  obtain ⟨ds, -, hds⟩ := v.mem_dominantDiagSubmonoid_iff.mp s.property
  obtain ⟨dt, -, hdt⟩ := v.mem_dominantDiagSubmonoid_iff.mp t.property
  exact Subtype.ext <| by
    simpa only [Submonoid.coe_mul, ← hds, ← hdt] using ((Commute.all ds dt).map
        GeneralLinearGroup.diagonal).eq

end Valuation

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [DecidableEq m]
  [Preorder m]

/-- The monoid homomorphism embedding integral unit diagonal matrices
{name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal` $`d`
($`d : m \to A^x`) into the dominant diagonal submonoid {lean}`A.valuation.dominantDiagSubmonoid m`
of $`\operatorname{GL}_m(K)`. -/
def unitDiag : (m → Aˣ) →* A.valuation.dominantDiagSubmonoid m where
  toFun d :=
    ⟨GeneralLinearGroup.diagonal fun i ↦ Units.map (algebraMap A K : A →* K) (d i),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩
  map_one' := Subtype.ext <| by simp
  map_mul' d e := Subtype.ext <| by
    simp only [Submonoid.coe_mul, ← map_mul]
    rfl

/-- The underlying element of $`\operatorname{GL}_m(K)` of {lean}`A.unitDiag d` is
{name}`Matrix.GeneralLinearGroup.diagonal` of the mapped units. -/
@[simp]
theorem unitDiag_coe (d : m → Aˣ) :
    (A.unitDiag d : GL m K) = GeneralLinearGroup.diagonal fun i ↦
        Units.map (algebraMap A K : A →* K) (d i) := by
  rfl

/-- Moving an integral unit diagonal matrix {lean}`A.unitDiag d` past
$`\operatorname{permutationGL}(\sigma)` permutes its diagonal entries to {lean}`d ∘ ⇑σ`. -/
theorem unitDiag_mul_permutationGL (d : m → Aˣ) (σ : Equiv.Perm m) :
    (A.unitDiag d : GL m K) * permutationGL σ =
      permutationGL σ * (A.unitDiag (d ∘ ⇑σ) : GL m K) := by
  rw [unitDiag_coe, unitDiag_coe]
  exact diagGL_mul_permutationGL (k := K) σ (fun i ↦ Units.map (algebraMap A K : A →* K) (d i))

/-- On a single-coordinate unit diagonal {lean}`(Pi.mulSingle i ε : m → Aˣ)`,
{forward}`ValuationSubring.unitDiag` of $`A` maps to the single-coordinate
diagonal matrix in $`\operatorname{GL}_m(K)`. -/
theorem unitDiag_mulSingle_coe (i : m) (ε : Aˣ) :
    (A.unitDiag (Pi.mulSingle i ε) : GL m K) =
      GeneralLinearGroup.diagonal (Pi.mulSingle i (Units.map (algebraMap A K : A →* K) ε)) := by
  rw [unitDiag_coe]
  congr 1
  exact funext fun j ↦ Pi.apply_mulSingle
    (fun _ : m ↦ (Units.map (algebraMap A K : A →* K) : Aˣ → Kˣ)) (fun _ ↦ map_one _) i ε j

/-- Moving a single-coordinate integral unit diagonal past $`\operatorname{permutationGL}(\sigma)`
shifts its active index between {lean}`i` and {lean}`σ i`. -/
theorem unitDiag_mulSingle_mul_permutationGL (σ : Equiv.Perm m) (i : m) (ε : Aˣ) :
    (A.unitDiag (Pi.mulSingle (σ i) ε) : GL m K) * permutationGL σ =
      permutationGL σ * (A.unitDiag (Pi.mulSingle i ε) : GL m K) := by
  rw [unitDiag_mulSingle_coe, unitDiag_mulSingle_coe]
  exact (permutationGL_mul_diagGL_mulSingle σ i _).symm

end ValuationSubring

namespace Valuation.IsEquiv

variable {R S Γ₀ Γ₀' m : Type*} [CommRing R] [CommRing S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀']
  [Fintype m] [DecidableEq m] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under {lean}`ι : R →+* S` with {lean}`(w.comap ι).IsEquiv v`,
{lean}`GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal t)` lies in
{lean}`w.dominantDiagSubmonoid m` iff
{lean}`GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m`. -/
theorem map_diagGL_mem_dominantDiagSubmonoid_iff (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    Matrix.GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal t) ∈ w.dominantDiagSubmonoid m ↔
      GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m := by
  rw [TauCeti.map_diagGL, Valuation.diagGL_mem_dominantDiagSubmonoid_iff,
    Valuation.diagGL_mem_dominantDiagSubmonoid_iff]
  simpa only [TauCeti.mem_dominantTorus_iff, RingHom.toMonoidHom_eq_coe] using
    hι.map_mem_dominantTorus_iff (m := m) (t := t)

end Valuation.IsEquiv
