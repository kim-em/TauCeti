/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Dual
public import TauCeti.LowDimTopology.Instanton.ReducedHomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Frøyshov's cohomological reducible maps and their dual

Frøyshov writes the instanton complex of an integral homology sphere as a {lean}`ZMod 8`-graded
cochain complex $`CF` with $`d : CF^i \to CF^{i+1}`. His reducible maps are

$`\delta_F : CF^4 \to R`,  $`\delta'_F \in CF^1`,  $`v_F : CF^i \to CF^{i+4}`,

subject to $`\delta_F d = 0`, $`d \delta'_F = 0` and
$`d v_F - v_F d + 2 \delta_F \otimes \delta'_F = 0`, where $`\delta_F \otimes \delta'_F` is the map
$`x \mapsto \delta_F(x) \delta'_F` ({forward}`TauCeti.Instanton.CochainReducibleMaps`).

The homological package {name}`TauCeti.Instanton.ReducibleMaps` lives on the dual chain complex
$`C_i = (CF^i)^\vee` ({name}`HomologicalComplex.dual`), whose differential $`\partial` is the
transpose of $`d`. Transposing reverses composition, so it turns the commutator $`d v_F - v_F d`
into $`\nu \partial - \partial \nu` for $`\nu = v_F^\vee`, and the extra term into
$`2 (\delta_F)^\vee (\delta'_F)^\vee`. The adapter
{forward}`TauCeti.Instanton.CochainReducibleMaps.dual` therefore takes

$`\nu = v_F^\vee`, $`\delta = (\delta'_F)^\vee`, the evaluation $`f \mapsto f(\delta'_F)`,
$`\delta'(1) = -\delta_F`,

and the sign of {forward (full := TauCeti.Instanton.CochainReducibleMaps.δ')}`δ'` is forced: with
$`\delta'(1) = +\delta_F` the relation would read
$`\partial \nu - \nu \partial - 2 \delta' \delta = 0`. The iterates correspond as
$`\delta(\nu^k) = \operatorname{evaluation}(at, v_F^k, \delta'_F)` and
$`\nu^k \delta'(1) = -\delta_F v_F^k` ({forward}`TauCeti.Instanton.CochainReducibleMaps.dual_δIter`,
{forward}`TauCeti.Instanton.CochainReducibleMaps.dual_δ'Iter`). So, of the data defining the reduced
homology of the dual package, the maps $`\delta_j` are the transposes of the iterates
$`v_F^k \delta'_F`, and the classes $`\delta'_j` are the negatives of the transposes of the iterates
$`\delta_F v_F^k`.

The cochain complex and its maps are dualized before homology is taken. The homology of the dual
complex is not the dual of the cohomology of $`CF` over $`\mathbb{Z}`: the two differ by
$`\operatorname{Ext}` terms, and so do the two reduced groups.

## Main definitions and results

* {forward}`TauCeti.Instanton.CochainReducibleMaps`: Frøyshov's maps $`\delta_F`, $`\delta'_F` and
  $`v_F` with their relations.
* {forward}`TauCeti.Instanton.CochainReducibleMaps.δIter`,
  {forward}`TauCeti.Instanton.CochainReducibleMaps.δ'Iter`: the iterates $`\delta_F v_F^k` and
  $`v_F^k \delta'_F`.
* {forward}`TauCeti.Instanton.CochainReducibleMaps.dual`: the reducible maps on the dual chain
  complex.
* {forward}`TauCeti.Instanton.CochainReducibleMaps.dual_δIter`,
  {forward}`TauCeti.Instanton.CochainReducibleMaps.dual_δ'Iter`: the iterates of the dual package.

## References

* K. A. Frøyshov, _Equivariant aspects of Yang–Mills Floer theory_, Topology 41 (2002),
  Section 2, Theorem 4 and Proposition 2.
-/

public section

noncomputable section

namespace TauCeti.Instanton

variable {R : Type*}

section Ring

variable [Ring R]

variable (CF : CochainComplex (ModuleCat R) (ZMod 8)) in
/-- *Frøyshov's reducible maps* on a {lean}`ZMod 8`-graded cochain complex {lean}`CF` with
$`d : CF^i \to CF^{i+1}`: the maps $`\delta_F : CF^4 \to R`, $`\delta'_F \in CF^1` and
$`v_F : CF^i \to CF^{i+4}`, satisfying $`\delta_F d = 0`, $`d \delta'_F = 0` and
$`d v_F - v_F d + 2 \delta_F \otimes \delta'_F = 0`. Each map is recorded as a family over all
degrees which vanishes off its degree, so that a structure is determined by $`\delta_F` on $`CF^4`,
$`\delta'_F` in $`CF^1` and the maps $`CF^i \to CF^{i+4}`. -/
@[ext]
structure CochainReducibleMaps where
  /-- The map $`\delta_F`, as a family vanishing outside degree $`4`. -/
  δ (i : ZMod 8) : CF.X i →ₗ[R] R
  /-- The element $`\delta'_F`, as a family vanishing outside degree $`1`. -/
  δ' (i : ZMod 8) : CF.X i
  /-- The map $`v_F`, as a family $`CF^i \to CF^j` vanishing unless $`j = i + 4`. -/
  v (i j : ZMod 8) : CF.X i →ₗ[R] CF.X j
  δ_eq_zero (i : ZMod 8) (hi : i ≠ 4) : δ i = 0
  δ'_eq_zero (i : ZMod 8) (hi : i ≠ 1) : δ' i = 0
  v_eq_zero (i j : ZMod 8) (hij : j ≠ i + 4) : v i j = 0
  /-- $`\delta_F d = 0`. -/
  δ_comp_d (i j : ZMod 8) : δ j ∘ₗ (CF.d i j).hom = 0
  /-- $`d \delta'_F = 0`. -/
  d_δ' (i j : ZMod 8) : (CF.d i j).hom (δ' i) = 0
  /-- $`d v_F - v_F d + 2 \delta_F \otimes \delta'_F = 0`, as maps $`CF^i \to CF^j`; only
  $`j = i + 5` carries information. -/
  comm (i j : ZMod 8) : (CF.d (j - 1) j).hom ∘ₗ v i (j - 1) - v (i + 1) j ∘ₗ (CF.d i (i + 1)).hom +
    2 • (δ i).smulRight (δ' j) = 0

namespace CochainReducibleMaps

variable {CF : CochainComplex (ModuleCat R) (ZMod 8)} (F : CochainReducibleMaps CF)

/-- The relation $`d v_F - v_F d + 2 \delta_F \otimes \delta'_F = 0` on an element, for any
presentation of the degrees. -/
lemma d_v_apply {i m n j : ZMod 8} (hm : i + 1 = m) (hn : n + 1 = j) (x : CF.X i) :
    (CF.d n j).hom (F.v i n x) = F.v m j ((CF.d i m).hom x) - (2 * F.δ i x) • F.δ' j := by
  subst hm
  obtain rfl : n = j - 1 := eq_sub_of_add_eq hn
  have h := LinearMap.congr_fun (F.comm i j) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, LinearMap.zero_apply, two_nsmul] at h
  rw [mul_smul, two_smul]
  linear_combination (norm := abel) h

/-- The relation $`v_F d = d v_F + 2 \delta_F \otimes \delta'_F` on an element, for any presentation
of the degrees. -/
lemma v_d_apply {i m n j : ZMod 8} (hm : i + 1 = m) (hn : n + 1 = j) (x : CF.X i) :
    F.v m j ((CF.d i m).hom x) = (CF.d n j).hom (F.v i n x) + (2 * F.δ i x) • F.δ' j := by
  rw [F.d_v_apply hm hn, sub_add_cancel]

/-- The iterate $`\delta_F v_F^k : CF^i \to R`, vanishing unless $`i + 4k = 4`. -/
def δIter : ℕ → (i : ZMod 8) → CF.X i →ₗ[R] R
  | 0, i => F.δ i
  | k + 1, i => δIter k (i + 4) ∘ₗ F.v i (i + 4)

/-- The iterate $`v_F^k \delta'_F`, an element of $`CF^i` vanishing unless $`i = 1 + 4k`. -/
def δ'Iter : ℕ → (i : ZMod 8) → CF.X i
  | 0, i => F.δ' i
  | k + 1, i => F.v (i - 4) i (δ'Iter k (i - 4))

@[simp]
lemma δIter_zero (i : ZMod 8) : F.δIter 0 i = F.δ i := (rfl)

lemma δIter_succ (k : ℕ) (i : ZMod 8) :
    F.δIter (k + 1) i = F.δIter k (i + 4) ∘ₗ F.v i (i + 4) := (rfl)

@[simp]
lemma δ'Iter_zero (i : ZMod 8) : F.δ'Iter 0 i = F.δ' i := (rfl)

/-- $`v_F^{k+1} \delta'_F = v_F(v_F^k \delta'_F)`, for any presentation of the degrees. -/
lemma δ'Iter_succ (k : ℕ) {i j : ZMod 8} (h : i + 4 = j) :
    F.δ'Iter (k + 1) j = F.v i j (F.δ'Iter k i) := by
  obtain rfl : i = j - 4 := eq_sub_of_add_eq h
  exact (rfl)

lemma δIter_eq_zero (k : ℕ) {i : ZMod 8} (hi : i + 4 * k ≠ 4) : F.δIter k i = 0 := by
  induction k generalizing i with
  | zero => exact F.δ_eq_zero i (by simpa using hi)
  | succ k ih =>
    rw [δIter_succ, ih fun h ↦ hi (by push_cast; linear_combination h), LinearMap.zero_comp]

lemma δ'Iter_eq_zero (k : ℕ) {i : ZMod 8} (hi : i ≠ 1 + 4 * k) : F.δ'Iter k i = 0 := by
  induction k generalizing i with
  | zero => exact F.δ'_eq_zero i (by simpa using hi)
  | succ k ih =>
    rw [F.δ'Iter_succ k (sub_add_cancel i 4), ih fun h ↦ hi (by push_cast; linear_combination h),
      map_zero]

end CochainReducibleMaps

end Ring

namespace CochainReducibleMaps

variable [CommRing R] {CF : CochainComplex (ModuleCat R) (ZMod 8)} (F : CochainReducibleMaps CF)

/-- The *dual* of Frøyshov's reducible maps: the reducible maps on the dual chain complex
$`C_i = (CF^i)^\vee` given by $`\nu = v_F^\vee`, $`\delta = (\delta'_F)^\vee`, the evaluation at
$`\delta'_F`, and $`\delta'(1) = -\delta_F`. -/
def dual : ReducibleMaps CF.dual where
  δ i := Module.Dual.eval R (CF.X i) (F.δ' i)
  δ' i := -F.δ i
  ν i j := (F.v j i).dualMap
  δ_eq_zero i hi := by rw [F.δ'_eq_zero i hi, map_zero]
  δ'_eq_zero i hi := by rw [F.δ_eq_zero i hi, neg_zero]
  ν_eq_zero i j hij := by
    rw [F.v_eq_zero j i hij]
    ext f x
    simp
  δ_comp_d i j := by
    ext f
    simp [F.d_δ']
  d_δ' i j := by
    ext x
    simpa using LinearMap.congr_fun (F.δ_comp_d j i) x
  comm i j := by
    ext f x
    have h := congrArg f (F.d_v_apply rfl (sub_add_cancel i 1) x)
    simp only [map_sub, map_smul, smul_eq_mul] at h
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.zero_apply,
      ModuleCat.hom_ofHom, LinearMap.dualMap_apply, Module.Dual.eval_apply,
      LinearMap.neg_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    linear_combination -h

@[simp]
lemma dual_δ (i : ZMod 8) : F.dual.δ i = Module.Dual.eval R (CF.X i) (F.δ' i) := (rfl)

@[simp]
lemma dual_δ' (i : ZMod 8) : F.dual.δ' i = -F.δ i := (rfl)

@[simp]
lemma dual_ν (i j : ZMod 8) : F.dual.ν i j = (F.v j i).dualMap := (rfl)

/-- The iterate $`\delta \nu^k` of the dual package is the evaluation at $`v_F^k \delta'_F`. -/
@[simp]
theorem dual_δIter (k : ℕ) (i : ZMod 8) :
    F.dual.δIter k i = Module.Dual.eval R (CF.X i) (F.δ'Iter k i) := by
  induction k generalizing i with
  | zero => rw [ReducibleMaps.δIter_zero, δ'Iter_zero, dual_δ]
  | succ k ih =>
    ext f
    simp [ReducibleMaps.δIter_succ, ih, F.δ'Iter_succ k (sub_add_cancel i 4)]

/-- The iterate $`\nu^k \delta'(1)` of the dual package is $`-\delta_F v_F^k`. -/
@[simp]
theorem dual_δ'Iter (k : ℕ) (i : ZMod 8) : F.dual.δ'Iter k i = -F.δIter k i := by
  induction k generalizing i with
  | zero => rw [ReducibleMaps.δ'Iter_zero, δIter_zero, dual_δ']
  | succ k ih =>
    rw [F.dual.δ'Iter_succ k rfl, ih, δIter_succ, dual_ν, map_neg, LinearMap.dualMap_apply']

end CochainReducibleMaps

end TauCeti.Instanton
