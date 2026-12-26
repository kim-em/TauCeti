/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal series of $`\operatorname{GL}_2(\mathbb{R})` as explicit
$`\mathfrak{gl}_2(\mathbb{C})`-modules

Let $`\chi_1 = \operatorname{sgn}^{e_1} |\cdot|^{s_1}` and
$`\chi_2 = \operatorname{sgn}^{e_2} |\cdot|^{s_2}` be characters of $`\mathbb{R}^\times`. The
principal series of $`\operatorname{GL}_2(\mathbb{R})` induced from $`\chi_1 \otimes \chi_2` on the
upper triangular subgroup, restricted to $`\operatorname{SO}(2)`, has the weights
$`\ell \equiv e_1 + e_2 \pmod 2`, each with multiplicity one. In the compact picture, the weight
vectors $`f_{\mathcal{l}}` with $`f_\ell(r_\theta) = e^{i\ell\theta}` satisfy, in the compact Cartan
basis $`H_c, X_c, Y_c` of $`\mathfrak{gl}_2(\mathbb{C})` ({name}`TauCeti.compactCartanH` and its
siblings),

$`H_c f_{\mathcal{l}} = \mathcal{l} f_{\mathcal{l}}`,
$`X_c f_{\mathcal{l}} = (k + \mathcal{l}) / 2 f_{\mathcal{l} + 2}`,
$`Y_c f_{\mathcal{l}} = (k - \mathcal{l}) / 2 f_{\mathcal{l} - 2}`,

with $`k = 1 + s_1 - s_2`, and the identity matrix acts by $`\mu = s_1 + s_2`: decompose $`X_c` and
$`Y_c` into an upper triangular part, which acts through the inducing character and the half
modulus, and a multiple of the rotation generator. These are the formulas of the module
{forward_lean}`TauCeti.CompactWeightModule k μ` of all compact weights, so the principal series is
its Lie submodule {forward_lean}`TauCeti.principalSeries ε k μ` of the vectors supported on the
weights of parity $`\varepsilon = e_1 + e_2` ({forward_lean}`TauCeti.principalSeriesWeights ε`).
Both raising and lowering preserve a parity class, so this is a Lie submodule for every $`k` and
$`\mu`. Its Casimir operator is $`k (k - 2) / 4 = (\nu^2 - 1) / 4`, with $`\nu = k - 1 = s_1 - s_2`.

The coefficient $`(k + \mathcal{l}) / 2` of $`X_c` vanishes only at $`\mathcal{l} = -k`, and the
coefficient $`(k - \mathcal{l}) / 2` of $`Y_c` only at $`\mathcal{l} = k`. So when $`k` is not an
integer of parity $`\varepsilon`, one weight vector generates every weight vector, and the principal
series is an irreducible $`\mathfrak{gl}_2(\mathbb{C})`-module
({forward}`TauCeti.eq_bot_or_eq_principalSeries`). When $`k = 1` and $`\varepsilon = 1`, the
principal series is the sum of the two limits of discrete series $`D_1^\pm`; a Lie submodule stable
under the reflection $`v_{\mathcal{l}} \mapsto v_{-\mathcal{l}}` is still $`\bot` or everything
({forward}`TauCeti.eq_bot_or_eq_principalSeries_of_reflection`), since the principal series is then
$`D_1(\mu)` ({forward}`TauCeti.discreteSeries_one_eq_principalSeries`) and the reflection
interchanges the two rays. For $`k \ge 1`, the discrete series $`D_k(\mu)` is a Lie submodule of the
principal series of parity $`k` ({forward}`TauCeti.discreteSeries_le_principalSeries`), as in
Casselman's embedding of the discrete series.

## Main definitions

* {forward_lean}`TauCeti.principalSeriesWeights ε`: the weights $`\ell \equiv \varepsilon \pmod 2`.
* {forward_lean}`TauCeti.principalSeries ε k μ`: the principal series as a Lie submodule of
  {forward_lean}`TauCeti.CompactWeightModule k μ`.

## Main results

* {forward}`TauCeti.one_lie_principalSeries`: the central scalar of the principal series is $`\mu`.
* {forward}`TauCeti.gl2Casimir_principalSeries`: its Casimir operator is $`k(k - 2) / 4`.
* {forward}`TauCeti.discreteSeries_le_principalSeries`: $`D_k(\mu)` is a Lie submodule of the
  principal series of parity $`k`.
* {forward}`TauCeti.discreteSeries_one_eq_principalSeries`: at $`k = 1` the odd principal series is
  $`D_1(\mu)`.
* {forward}`TauCeti.eq_bot_or_eq_principalSeries`: when $`k` is not an integer of parity
  $`\varepsilon`, the principal series is an irreducible $`\mathfrak{gl}_2(\mathbb{C})`-module.
* {forward}`TauCeti.eq_bot_or_eq_principalSeries_of_reflection`: when $`k` is not an integer of
  parity $`\varepsilon` other than $`1`, a reflection-stable Lie submodule of the principal series
  is $`\bot` or everything.

## Implementation notes

$`\mathfrak{gl}_2(\mathbb{C})` is {lean}`Matrix (Fin 2) (Fin 2) ℂ` with the commutator bracket,
through the local instance {name}`LieRing.ofAssociativeRing`, as elsewhere in Tau Ceti.

## References

* D. Bump, _Automorphic Forms and Representations_, Cambridge Stud. Adv. Math. 55, Cambridge
  University Press, 1997, §2.5.
* A. W. Knapp, _Local Langlands correspondence: the Archimedean case_, in _Motives_, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* W. Casselman, _Representations of SL₂(ℝ)_, lecture notes, §§2, 5–6, pp. 9–11, 17–20.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule

variable {ε : ZMod 2} {k μ : ℂ}

/-! ### The weights of the principal series -/

/-- The weights of the principal series of parity {lean}`ε`: the $`\mathcal{l} \in \mathbb{Z}` with
$`\ell \equiv \varepsilon \pmod 2`. -/
def principalSeriesWeights (ε : ZMod 2) : Set ℤ := {ℓ | (ℓ : ZMod 2) = ε}

/-- Membership in the weights of the principal series of parity {lean}`ε`. -/
@[simp]
theorem mem_principalSeriesWeights {ℓ : ℤ} : ℓ ∈ principalSeriesWeights ε ↔ (ℓ : ZMod 2) = ε :=
  Iff.rfl

/-- Two weights of the same parity differ by an even integer. -/
theorem two_dvd_sub_of_mem_principalSeriesWeights {ℓ j : ℤ} (hℓ : ℓ ∈ principalSeriesWeights ε)
    (hj : j ∈ principalSeriesWeights ε) : 2 ∣ j - ℓ := by
  rw [mem_principalSeriesWeights] at hℓ hj
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub ℓ j 2).1 (hℓ.trans hj.symm)

/-- A weight of the same parity as a weight of the principal series is one of its weights. -/
theorem mem_principalSeriesWeights_of_two_dvd_sub {ℓ j : ℤ} (hℓ : ℓ ∈ principalSeriesWeights ε)
    (h : 2 ∣ j - ℓ) : j ∈ principalSeriesWeights ε := by
  rw [mem_principalSeriesWeights] at hℓ ⊢
  rw [← hℓ, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rcases h with ⟨c, hc⟩
  exact ⟨-c, by push_cast; linarith⟩

/-- The weights of the principal series form a symmetric set. -/
theorem neg_mem_principalSeriesWeights_iff {ℓ : ℤ} :
    -ℓ ∈ principalSeriesWeights ε ↔ ℓ ∈ principalSeriesWeights ε := by
  simp [ZMod.neg_eq_self_mod_two]

/-- $`X_c` never leaves the weights of the principal series: $`\mathcal{l} + 2` has the parity of
{lean}`ℓ`. -/
theorem principalSeriesWeights_raise :
    ∀ ℓ ∈ principalSeriesWeights ε, ℓ + 2 ∉ principalSeriesWeights ε → k + ℓ = 0 :=
  fun _ hℓ h ↦ absurd (mem_principalSeriesWeights_of_two_dvd_sub hℓ (by simp)) h

/-- $`Y_c` never leaves the weights of the principal series: $`\mathcal{l} - 2` has the parity of
{lean}`ℓ`. -/
theorem principalSeriesWeights_lower :
    ∀ ℓ ∈ principalSeriesWeights ε, ℓ - 2 ∉ principalSeriesWeights ε → k - ℓ = 0 :=
  fun _ hℓ h ↦ absurd (mem_principalSeriesWeights_of_two_dvd_sub hℓ (by simp)) h

/-! ### The principal series -/

variable (ε k μ) in
/-- *The principal series of $`\operatorname{GL}_2(\mathbb{R})`* as an explicit
$`\mathfrak{gl}_2(\mathbb{C})`-module: the finitely supported vectors on the weights
$`\ell \equiv \varepsilon \pmod 2`, with $`H_c v_{\mathcal{l}} = \mathcal{l} v_{\mathcal{l}}`,
$`X_c v_{\mathcal{l}} = (k + \mathcal{l}) / 2 v_{\mathcal{l} + 2}`,
$`Y_c v_{\mathcal{l}} = (k - \mathcal{l}) / 2 v_{\mathcal{l} - 2}`, central scalar {lean}`μ` and
Casimir $`k(k - 2) / 4`. It is the module of compact-finite vectors of the principal series induced
from $`\operatorname{sgn}^{e_1} |\cdot|^{s_1} \otimes \operatorname{sgn}^{e_2} |\cdot|^{s_2}` with
$`\varepsilon = e_1 + e_2`, $`k = 1 + s_1 - s_2` and $`\mu = s_1 + s_2`. -/
def principalSeries : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ) :=
  weightLieSubmodule k μ (principalSeriesWeights ε) principalSeriesWeights_raise
    principalSeriesWeights_lower

/-- Membership in the principal series: the coordinates are supported on the weights of parity
{lean}`ε`. -/
theorem mem_principalSeries_iff {v : CompactWeightModule k μ} :
    v ∈ principalSeries ε k μ ↔
      equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ (principalSeriesWeights ε) :=
  mem_weightLieSubmodule

/-- A nonzero coordinate of a vector of the principal series sits at a weight of parity {lean}`ε`.
-/
theorem mem_principalSeriesWeights_of_equivFinsupp_ne_zero {v : CompactWeightModule k μ}
    (hv : v ∈ principalSeries ε k μ) {j : ℤ} (hj : equivFinsupp k μ v j ≠ 0) :
    j ∈ principalSeriesWeights ε :=
  (Finsupp.mem_supported ℂ _).mp (mem_principalSeries_iff.mp hv) (Finsupp.mem_support_iff.mpr hj)

/-- $`v_{\mathcal{l}}` lies in the principal series for every weight
$`\ell \equiv \varepsilon \pmod 2`. -/
theorem weightVector_mem_principalSeries {ℓ : ℤ} (hℓ : ℓ ∈ principalSeriesWeights ε) :
    weightVector k μ ℓ ∈ principalSeries ε k μ :=
  weightVector_mem_weightLieSubmodule hℓ

/-- The principal series is nonzero: it contains $`v_{\mathcal{l}}` for any
$`\ell \equiv \varepsilon \pmod 2`. -/
instance nontrivial_principalSeries (ε : ZMod 2) (k μ : ℂ) :
    Nontrivial (principalSeries ε k μ) := by
  have hmem : weightVector k μ (ε.val : ℤ) ∈ principalSeries ε k μ :=
    weightVector_mem_principalSeries (by simp)
  exact ⟨⟨⟨_, hmem⟩, 0, fun h ↦ weightVector_ne_zero _ (congrArg Subtype.val h)⟩⟩

/-- *The central scalar of the principal series is {lean}`μ`.* -/
theorem one_lie_principalSeries (v : principalSeries ε k μ) :
    ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v :=
  one_lie_lieSubmodule _ v

/-- *The Casimir operator of the principal series is $`k(k - 2) / 4`*, that is $`(\nu^2 - 1) / 4`
with $`\nu = k - 1`. -/
theorem gl2Casimir_principalSeries (v : principalSeries ε k μ) :
    gl2Casimir (principalSeries ε k μ) v = (k * (k - 2) / 4) • v :=
  gl2Casimir_lieSubmodule _ v

/-- The reflection $`v_{\mathcal{l}} \mapsto v_{-\mathcal{l}}` preserves the principal series. -/
theorem CompactWeightModule.reflection_mem_principalSeries_iff {v : CompactWeightModule k μ} :
    reflection k μ v ∈ principalSeries ε k μ ↔ v ∈ principalSeries ε k μ :=
  reflection_mem_weightLieSubmodule_iff fun _ ↦ neg_mem_principalSeriesWeights_iff

/-- *The discrete series is a submodule of the principal series*: $`D_k(\mu)` is a Lie submodule of
the principal series of parity {lean}`k`, as in Casselman's embedding of the discrete series. -/
theorem discreteSeries_le_principalSeries (k : ℕ) (μ : ℂ) :
    discreteSeries k μ ≤ principalSeries (k : ZMod 2) (k : ℂ) μ := by
  intro v hv
  refine mem_principalSeries_iff.2 ((Finsupp.mem_supported ℂ _).2 fun j hj ↦ ?_)
  have hj := (mem_discreteSeriesWeights.1 (mem_discreteSeriesWeights_of_equivFinsupp_ne_zero hv
    (Finsupp.mem_support_iff.mp hj))).2
  rw [mem_principalSeriesWeights, ← Int.cast_natCast (R := ZMod 2),
    ZMod.intCast_eq_intCast_iff']
  exact_mod_cast hj

/-- At $`k = 1` the odd principal series is $`D_1(\mu)`, the sum of the limits of discrete series
$`D_1^\pm`: every odd weight $`\mathcal{l}` has $`|\mathcal{l}| \ge 1`. -/
theorem discreteSeries_one_eq_principalSeries (μ : ℂ) :
    discreteSeries 1 μ = principalSeries ((1 : ℕ) : ZMod 2) ((1 : ℕ) : ℂ) μ := by
  ext v
  rw [mem_discreteSeries_iff, mem_principalSeries_iff]
  congr! 2
  ext ℓ
  simp only [mem_discreteSeriesWeights, mem_principalSeriesWeights, Nat.cast_one]
  rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff']
  rcases abs_cases ℓ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

/-! ### Irreducibility -/

/-- When {lean}`k` is not an integer of parity {lean}`ε`, every raising and lowering coefficient on
the weights of parity {lean}`ε` is nonzero, so one weight vector of parity {lean}`ε` generates all
of them. -/
private theorem weightVector_mem_of_forall_ne
    (hk : ∀ m : ℤ, (m : ZMod 2) = ε → k ≠ m)
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)} {ℓ : ℤ}
    (hℓ : ℓ ∈ principalSeriesWeights ε) {j : ℤ} (hj : j ∈ principalSeriesWeights ε)
    (h : weightVector k μ ℓ ∈ N) : weightVector k μ j ∈ N := by
  obtain ⟨c, hc⟩ := two_dvd_sub_of_mem_principalSeriesWeights hℓ hj
  rcases le_total 0 c with hc0 | hc0
  · -- Raise from `v_ℓ` to `v_j = v_{ℓ + 2c}`.
    rw [show j = ℓ + 2 * (c.toNat : ℕ) by omega]
    refine weightVector_add_two_mul_mem (fun s _ hs ↦ hk (-(ℓ + 2 * s))
      (mem_principalSeriesWeights_of_two_dvd_sub hℓ ⟨-ℓ - s, by ring⟩) ?_) h
    push_cast at hs ⊢
    linear_combination hs
  · -- Lower from `v_ℓ` to `v_j = v_{ℓ - 2(-c)}`.
    rw [show j = ℓ - 2 * ((-c).toNat : ℕ) by omega]
    refine weightVector_sub_two_mul_mem (fun s _ hs ↦ hk (ℓ - 2 * s)
      (mem_principalSeriesWeights_of_two_dvd_sub hℓ ⟨-s, by ring⟩) ?_) h
    push_cast at hs ⊢
    linear_combination hs

/-- *Irreducibility of the principal series as a $`\mathfrak{gl}_2(\mathbb{C})`-module.* When
{lean}`k` is not an integer of parity {lean}`ε`, a Lie submodule of the principal series of parity
{lean}`ε` is $`\bot` or everything. -/
theorem eq_bot_or_eq_principalSeries (hk : ∀ m : ℤ, (m : ZMod 2) = ε → k ≠ m)
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
    (hN : N ≤ principalSeries ε k μ) : N = ⊥ ∨ N = principalSeries ε k μ :=
  eq_bot_or_eq_of_forall_weightVector_mem (fun _ ↦ mem_principalSeries_iff) hN
    fun _ hℓ _ hj h ↦ weightVector_mem_of_forall_ne hk hℓ hj h

/-- *Irreducibility of the principal series for the full group $`\operatorname{GL}_2(\mathbb{R})`.*
When {lean}`k` is not an integer of parity {lean}`ε` other than $`1`, a Lie submodule of the
principal series of parity {lean}`ε` stable under the reflection
$`v_{\mathcal{l}} \mapsto v_{-\mathcal{l}}` is $`\bot` or everything. At $`k = 1` and
$`\varepsilon = 1` the principal series is the sum of the limits of discrete series $`D_1^\pm`,
which the reflection interchanges. -/
theorem eq_bot_or_eq_principalSeries_of_reflection
    (hk : ∀ m : ℤ, (m : ZMod 2) = ε → k = m → m = 1)
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
    (hN : N ≤ principalSeries ε k μ) (hrefl : ∀ v ∈ N, reflection k μ v ∈ N) :
    N = ⊥ ∨ N = principalSeries ε k μ := by
  by_cases hk1 : (1 : ℤ) ∈ principalSeriesWeights ε ∧ k = 1
  · -- At `k = 1` and `ε = 1` the principal series is `D₁(μ)`.
    obtain ⟨hε, hk1⟩ := hk1
    obtain rfl : ε = ((1 : ℕ) : ZMod 2) := by simpa using hε.symm
    obtain rfl : k = ((1 : ℕ) : ℂ) := by simpa using hk1
    rw [← discreteSeries_one_eq_principalSeries] at hN ⊢
    exact eq_bot_or_eq_discreteSeries le_rfl hN hrefl
  · refine eq_bot_or_eq_principalSeries (fun m hm hkm ↦ hk1 ?_) hN
    obtain rfl := hk m hm hkm
    exact ⟨hm, by simpa using hkm⟩

end TauCeti
