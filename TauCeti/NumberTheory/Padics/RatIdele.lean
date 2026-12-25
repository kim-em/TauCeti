/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.Padics.UnitFiltration
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.NumberTheory.Padics.RatCast
import scripts.DocRoles

set_option doc.verso true

/-!
# The idele group of $`\mathbb{Q}` in $`p`-adic coordinates

The idele group of $`\mathbb{Q}` is the restricted product of the groups $`\mathbb{Q}_p^x`, over all
primes $`p`, relative to the subgroups $`\mathbb{Z}_p^x` of $`p`-adic units, together with the
unrestricted real factor $`\mathbb{R}^x`. Here $`\mathbb{Z}_p^x` is the depth-zero step
$`U(\mathbb{Q}_p,0)` of the unit filtration of $`\mathbb{Q}_p`, the units of norm one
({name}`Padic.mem_unitFiltration_zero_iff_norm_eq_one`). The nonzero rational numbers sit in it
diagonally, since a nonzero rational number is a $`p`-adic unit at almost every prime.

The group is indexed by {name}`Nat.Primes` and has the fields $`\mathbb{Q}_p` as coordinates, the
same shape as the adelic orthogonal groups
{name (scope := "TauCeti.NumberTheory.QuadraticForm.OrthogonalGroup.FullAdelic")}`TauCeti.QuadraticMap.OrthogonalCompactOpens.fullAdelicOrthogonal`
and the local spinor norms, whose values lie in $`\mathbb{Q}_p^x / (\mathbb{Q}_p^x)^2`. Mathlib's
$`\operatorname{IdeleGroup}(\mathcal{O} \mathbb{Q}, \mathbb{Q})` is the same group with coordinates
the adic completions of $`\mathbb{Q}` at the height one primes of $`\mathcal{O} \mathbb{Q}`; the
present form is the one in which ideles can be compared directly with values of spinor norms.

Since $`\mathbb{Z}` is a principal ideal domain, every idele is a principal idele times an idele
which is a $`p`-adic unit at every prime
({forward}`TauCeti.RatIdeleGroup.exists_forall_inv_diagonal_mul_mem`): the rational number
$`\prod_p p^v_p(j_p)` has the same $`p`-adic valuations as $`j`.

## Main definitions

* {forward}`TauCeti.RatIdeleGroup`: the idele group $`\mathbb{R}^x \times \prod'_p \mathbb{Q}_p^x`
  of $`\mathbb{Q}`.
* {forward}`TauCeti.RatIdeleGroup.diagonal`: the diagonal embedding
  {forward_lean (ns := TauCeti.RatIdeleGroup)}`ℚˣ → RatIdeleGroup`.

## Main results

* {forward}`TauCeti.RatIdeleGroup.exists_forall_inv_diagonal_mul_mem`: every idele is a principal
  idele times an idele which is a $`p`-adic unit at every prime.

## References

* J. W. S. Cassels, _Global fields_, Chapter II of J. W. S. Cassels, A. Fröhlich (eds.),
  _Algebraic Number Theory_, §16.
-/

public section

open Filter

namespace TauCeti

/-- The idele group $`\mathbb{R}^x \times \prod'_p \mathbb{Q}_p^x` of $`\mathbb{Q}`: the real
factor, and the restricted product over all primes $`p` of the groups $`\mathbb{Q}_p^x` relative to
the subgroups $`\mathbb{Z}_p^x = U(\mathbb{Q}_p,0)`. -/
abbrev RatIdeleGroup : Type :=
  RestrictedProductGroupWithFactor ℝˣ fun p : Nat.Primes ↦ unitFiltration ℚ_[p] 0

namespace RatIdeleGroup

/-- The diagonal embedding of $`\mathbb{Q}^x` in the idele group of $`\mathbb{Q}`, whose image is
the group of principal ideles. A nonzero rational number is a $`p`-adic unit at almost every prime
({name}`Padic.eventually_norm_rat_eq_one`), so its image lies in the restricted product. -/
noncomputable def diagonal : ℚˣ →* RatIdeleGroup where
  toFun q := (Units.map (Rat.castHom ℝ).toMonoidHom q,
    .mk (fun p ↦ Units.map (Rat.castHom ℚ_[p]).toMonoidHom q) <| by
      filter_upwards [Padic.eventually_norm_rat_eq_one q.ne_zero] with p hp
      exact Padic.mem_unitFiltration_zero_iff_norm_eq_one.mpr hp)
  map_one' := Prod.ext (map_one _) (RestrictedProduct.ext (h := fun p ↦
    map_one (Units.map (Rat.castHom ℚ_[p]).toMonoidHom)))
  map_mul' q r := Prod.ext (map_mul _ q r) (RestrictedProduct.ext (h := fun p ↦
    map_mul (Units.map (Rat.castHom ℚ_[p]).toMonoidHom) q r))

/-- The real coordinate of a principal idele is the rational number itself. -/
@[simp]
theorem coe_diagonal_fst (q : ℚˣ) : ((diagonal q).1 : ℝ) = q :=
  (rfl)

/-- The {lean}`p`-adic coordinate of a principal idele is the rational number itself. -/
@[simp]
theorem coe_diagonal_snd_apply (q : ℚˣ) (p : Nat.Primes) : ((diagonal q).2 p : ℚ_[p]) = q :=
  (rfl)

/-- The {lean}`p`-adic coordinate of the principal idele of a power of a prime {lean}`ℓ` is a
{lean}`p`-adic unit at every prime $`p \ne \mathcal{l}`. -/
private theorem diagonal_snd_apply_mem_of_ne {ℓ p : Nat.Primes} (h : p ≠ ℓ) (k : ℤ) :
    (diagonal (Units.mk0 (ℓ : ℚ) (Nat.cast_ne_zero.mpr ℓ.prop.ne_zero) ^ k)).2 p ∈
      unitFiltration ℚ_[p] 0 := by
  rw [Padic.mem_unitFiltration_zero_iff_norm_eq_one]
  simp [-map_zpow, Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes p.prop ℓ.prop).mpr (Subtype.coe_injective.ne h))]

/-- If an idele is a $`p`-adic unit at every prime outside the finite set {lean}`T`, it is a
principal idele times an idele which is a $`p`-adic unit at every prime. The induction on {lean}`T`
divides out by one prime power at a time. -/
private theorem exists_forall_inv_diagonal_mul_mem_of_finset (T : Finset Nat.Primes) :
    ∀ j : RatIdeleGroup, (∀ p : Nat.Primes, p ∉ T → j.2 p ∈ unitFiltration ℚ_[p] 0) →
      ∃ q : ℚˣ, ∀ p : Nat.Primes, ((diagonal q)⁻¹ * j).2 p ∈ unitFiltration ℚ_[p] 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun j hj ↦ ⟨1, fun p ↦ by simpa using hj p (Finset.notMem_empty p)⟩
  | insert ℓ T hℓ ih =>
    intro j hj
    -- Divide `j` by the principal idele of `ℓ ^ v_ℓ(j_ℓ)`, which makes it a unit at `ℓ`.
    let k : ℤ := (j.2 ℓ : ℚ_[ℓ]).valuation
    let r : ℚˣ := Units.mk0 (ℓ : ℚ) (Nat.cast_ne_zero.mpr ℓ.prop.ne_zero) ^ k
    obtain ⟨q, hq⟩ := ih ((diagonal r)⁻¹ * j) fun p hp ↦ by
      rcases eq_or_ne p ℓ with rfl | hpℓ
      · rw [Padic.mem_unitFiltration_zero_iff_norm_eq_one]
        have hp0 : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
        simp [r, k, -map_zpow, Padic.norm_eq_zpow_neg_valuation (j.2 p).ne_zero, zpow_ne_zero _ hp0]
      · exact mul_mem (inv_mem (diagonal_snd_apply_mem_of_ne hpℓ k))
          (hj p (by simp [hpℓ, hp]))
    exact ⟨r * q, by simpa [mul_assoc] using hq⟩

/-- *Every idele is a principal idele times a unit idele.* For every idele {lean}`j` of
$`\mathbb{Q}` there is a nonzero rational number $`q` such that $`q^{-1} j` is a $`p`-adic unit at
every prime $`p`. -/
theorem exists_forall_inv_diagonal_mul_mem (j : RatIdeleGroup) :
    ∃ q : ℚˣ, ∀ p : Nat.Primes, ((diagonal q)⁻¹ * j).2 p ∈ unitFiltration ℚ_[p] 0 := by
  have hfin : {p : Nat.Primes | j.2 p ∉ unitFiltration ℚ_[p] 0}.Finite :=
    eventually_cofinite.mp j.2.prop
  exact exists_forall_inv_diagonal_mul_mem_of_finset hfin.toFinset j fun p hp ↦ by
    simpa using hp

end RatIdeleGroup

end TauCeti
