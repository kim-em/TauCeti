/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine changes of coordinates on restricted power series

Let $`R` be a complete ultrametric normed commutative ring and let $`r`, $`s` be positive polyradii
for variables $`X_1, \ldots, X_k` and $`Y_1, \ldots, Y_k`. For constants $`a_i, u_i \in R` with
$`\|a_i\| \le r_i` and $`\|u_i\| s_i \le r_i`, the affine map $`Y_i \mapsto a_i + u_i Y_i` sends the
closed polydisc of radii $`s` into the closed polydisc of radii $`r`. Pulling back along it is the
analytic substitution

```
R{X/r} → R{Y/s},   f(X) ↦ f(a + u Y),
```

an $`R`-algebra homomorphism that does not increase Gauss norms. Affine substitutions compose as
affine maps do, and evaluating $`f(a + u Y)` at $`b` is evaluating $`f` at $`a + u b`. They contain
both translation $`X_i \mapsto X_i + a_i` ($`u_i = 1`) and rescaling by units $`X_i \mapsto u_i X_i`
($`a_i = 0`).

When each $`u_i` is a unit with $`\|u_i^{-1}\| r_i \le s_i`, the inverse affine map
$`X_i \mapsto u_i^{-1} (X_i - a_i)` satisfies the same bounds in the opposite direction, so the
affine substitution is an isometric $`R`-algebra isomorphism $`R\{X/r\} \simeq R\{Y/s\}`. Both
bounds hold, for instance, when $`u_i` is a multiplicative unit with $`\|u_i\| s_i = r_i`, since
then $`\|u_i^{-1}\| = \|u_i\|^{-1}`. These isomorphisms are the changes of coordinates between
closed polydiscs, of arbitrary positive real radii, centred at points of $`R`.

When the $`u_i` are only non-zero-divisors, for instance $`u_i = \pi` with $`\|\pi\| < 1` and the
radii $`r = s = 1`, affine substitution is still injective
({forward}`TauCeti.MvPowerSeries.restrictedAffine_injective`): it is translation by $`a`, an
automorphism, followed by the formal rescaling $`g \mapsto g(u Y)`, which multiplies the coefficient
of $`Y^m` by $`u^m`. So a function on the closed polydisc of radii $`r` is determined by its
pullback along the affine map $`Y \mapsto a + u Y`, the restriction of the function to the polydisc
of radii $`\|u_i\| s_i` about $`a`.

## Main definitions

* {forward}`TauCeti.MvPowerSeries.restrictedAffine`: the substitution $`f \mapsto f(a + u Y)` as an
  $`R`-algebra homomorphism from $`R\{X/r\}` to $`R\{Y/s\}`.
* {forward}`TauCeti.MvPowerSeries.restrictedAffineEquiv`: the affine substitution by units, as an
  $`R`-algebra isomorphism with inverse the substitution of the inverse affine map.

## Main results

* {forward}`TauCeti.MvPowerSeries.norm_restrictedAffine_le`: affine substitution is contractive.
* {forward}`TauCeti.MvPowerSeries.restrictedAffine_comp`: the composition law.
* {forward}`TauCeti.MvPowerSeries.restrictedEval₂_restrictedAffine`: the evaluation law.
* {forward}`TauCeti.MvPowerSeries.restrictedAffine_one`: the case $`u = 1` is translation.
* {forward}`TauCeti.MvPowerSeries.restrictedAffine_zero`: the case $`a = 0` is rescaling.
* {forward}`TauCeti.MvPowerSeries.coe_restrictedAffine_zero`: for arbitrary $`u`, the case $`a = 0`
  is Mathlib's formal rescaling.
* {forward}`TauCeti.MvPowerSeries.restrictedAffine_injective`: affine substitution is injective when
  no $`u_i` is a zero divisor.
* {forward}`TauCeti.MvPowerSeries.norm_restrictedAffineEquiv`: affine isomorphisms are isometries.

## References

* S. Bosch, U. Güntzer and R. Remmert, _Non-Archimedean Analysis_, Grundlehren 261, §5.1, for
  Tate algebras and their homomorphisms.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {k : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  {r s t : Fin k → ℝ}

section AffineHom

variable [∀ i, Fact (0 < s i)]

omit [CompleteSpace R] in
/-- The affine series $`a + u Y_i` has Gauss norm at most {lean}`ρ` at the radii {lean}`s` when
$`\|a\| \le \rho` and $`\|u\| s_i \le \rho`. -/
theorem norm_algebraMap_add_algebraMap_mul_X_le {i : Fin k} {a u : R} {ρ : ℝ} (ha : ‖a‖ ≤ ρ)
    (hu : ‖u‖ * s i ≤ ρ) :
    ‖(algebraMap R _ a + algebraMap R _ u * ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ :
      IsRestricted.subring (R := R) s)‖ ≤ ρ := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rwa [norm_algebraMap_isRestrictedSubring]
  · -- `u Yᵢ` is the monomial of exponent `single i 1` and coefficient `u`
    have h : (algebraMap R _ u * ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ :
        IsRestricted.subring (R := R) s) =
          ⟨monomial (Finsupp.single i 1) u, isRestricted_monomial s _ u⟩ :=
      by rw [mk_monomial_eq_algebraMap_mul_prod, Finsupp.prod_single_index (by simp), pow_one]
    rw [h, norm_monomial]
    simpa using hu

variable (a u : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) (hu : ∀ i, ‖u i‖ * s i ≤ r i)

/-- *Affine substitution* $`X_i \mapsto a_i + u_i Y_i`, from the polyradius {lean}`r` to the
polyradius {lean}`s`, for constants with $`\|a_i\| \le r_i` and $`\|u_i\| s_i \le r_i`. -/
noncomputable def restrictedAffine :
    IsRestricted.subring (R := R) r →ₐ[R] IsRestricted.subring (R := R) s :=
  restrictedAnalyticSubst
    (fun i ↦ (algebraMap R _ (a i) + algebraMap R _ (u i) *
      ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ : IsRestricted.subring (R := R) s))
    -- the bound is elaborated after the series it bounds; as a term, unification times out
    fun i ↦ by exact norm_algebraMap_add_algebraMap_mul_X_le (ha i) (hu i)

/-- Affine substitution is the analytic substitution $`X_i \mapsto a_i + u_i Y_i`, so the
substitution API (coefficient formula, coefficient maps, comparison with formal substitution)
applies to it. -/
theorem restrictedAffine_def :
    restrictedAffine a u ha hu = restrictedAnalyticSubst
      (fun i ↦ (algebraMap R _ (a i) + algebraMap R _ (u i) *
        ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ : IsRestricted.subring (R := R) s))
      (fun i ↦ by exact norm_algebraMap_add_algebraMap_mul_X_le (ha i) (hu i)) := (rfl)

/-- Affine substitution sends $`X_i` to $`a_i + u_i Y_i`. -/
@[simp]
theorem restrictedAffine_X (i : Fin k) :
    restrictedAffine a u ha hu ⟨X i, isRestricted_monomial r (Finsupp.single i 1) 1⟩ =
      (algebraMap R _ (a i) + algebraMap R _ (u i) *
        ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ : IsRestricted.subring (R := R) s) :=
  restrictedAnalyticSubst_X _ _ i

variable [∀ i, Fact (0 < r i)]

/-- *Affine substitution does not increase the Gauss norm*: $`\|f(a + u Y)\|_s \le \|f\|_r`. -/
theorem norm_restrictedAffine_le (f : IsRestricted.subring (R := R) r) :
    ‖restrictedAffine a u ha hu f‖ ≤ ‖f‖ :=
  norm_restrictedAnalyticSubst_le _ _ f

/-- Affine substitution is continuous for the Gauss norms. -/
theorem continuous_restrictedAffine : Continuous (restrictedAffine a u ha hu) :=
  continuous_restrictedAnalyticSubst _ _

/-- *Uniqueness of affine substitution*: a continuous {lean}`R`-algebra homomorphism
$`R\{X/r\} \to R\{Y/s\}` sending each $`X_i` to $`a_i + u_i Y_i` is the affine substitution. -/
theorem eq_restrictedAffine
    (ψ : IsRestricted.subring (R := R) r →ₐ[R] IsRestricted.subring (R := R) s)
    (hψ : Continuous ψ)
    (hX : ∀ i, ψ ⟨X i, isRestricted_monomial r (Finsupp.single i 1) 1⟩ =
      (algebraMap R _ (a i) + algebraMap R _ (u i) *
        ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ : IsRestricted.subring (R := R) s)) :
    ψ = restrictedAffine a u ha hu :=
  eq_restrictedAnalyticSubst _ _ ψ hψ hX

/-- *Affine substitutions compose as affine maps*: substituting $`Y_i \mapsto b_i + v_i Z_i` into
$`f(a + u Y)` gives $`f((a + u b) + (u v) Z)`. -/
theorem restrictedAffine_comp [∀ i, Fact (0 < t i)] (b v : Fin k → R) (hb : ∀ i, ‖b i‖ ≤ s i)
    (hv : ∀ i, ‖v i‖ * t i ≤ s i) :
    (restrictedAffine b v hb hv).comp (restrictedAffine a u ha hu) =
      restrictedAffine (a + u * b) (u * v)
        (fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le (ha i) <|
          (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)).trans
            (hu i))
        (fun i ↦ ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (Fact.out : 0 < t i).le).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))).trans
            (hu i)) :=
  eq_restrictedAffine _ _ _ _ _
    ((continuous_restrictedAffine b v hb hv).comp (continuous_restrictedAffine a u ha hu))
    fun i ↦ by
      simp only [AlgHom.comp_apply, restrictedAffine_X, map_add, map_mul, AlgHom.commutes,
        Pi.add_apply, Pi.mul_apply]
      ring

/-- *Evaluation of an affine substitution*: for {lean}`b` in a complete ultrametric ring with
$`\|b_i\| \le s_i`, evaluating $`f(a + u Y)` at {lean}`b` is evaluating {lean}`f` at
$`\varphi(a) + \varphi(u) b`. -/
theorem restrictedEval₂_restrictedAffine {S : Type*} [NormedCommRing S] [IsUltrametricDist S]
    [CompleteSpace S] (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (b : Fin k → S)
    (hb : ∀ i, ‖b i‖ ≤ s i) (f : IsRestricted.subring (R := R) r) :
    restrictedEval₂ φ b hφ hb (restrictedAffine a u ha hu f) =
      restrictedEval₂ φ (fun i ↦ φ (a i) + φ (u i) * b i) hφ
        (fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le ((hφ _).trans (ha i)) <|
          (norm_mul_le _ _).trans <| (mul_le_mul (hφ _) (hb i) (norm_nonneg _)
            (norm_nonneg _)).trans (hu i)) f := by
  rw [restrictedAffine_def, restrictedEval₂_restrictedAnalyticSubst]
  congr 1
  ext i
  simp

end AffineHom

section Special

variable [NormOneClass R] [∀ i, Fact (0 < r i)]

/-- *The case $`u = 1` is translation*: substituting $`X_i \mapsto a_i + X_i` is
{name}`TauCeti.MvPowerSeries.restrictedTranslate`. -/
theorem restrictedAffine_one (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) :
    restrictedAffine a 1 ha (fun i ↦ by simp) = restrictedTranslate a ha :=
  (eq_restrictedAffine _ _ _ _ _ (continuous_restrictedTranslate a ha) fun i ↦ by
    simp [add_comm]).symm

/-- *The identity is an affine substitution*: substituting $`X_i \mapsto 0 + 1 \cdot X_i` is the
identity. -/
@[simp]
theorem restrictedAffine_zero_one :
    restrictedAffine (r := r) 0 1 (fun i ↦ by simpa using (Fact.out : 0 < r i).le)
      (fun i ↦ by simp) = AlgHom.id R _ :=
  (eq_restrictedAffine _ _ _ _ _ continuous_id fun i ↦ by simp).symm

end Special

section Rescale

variable [∀ i, Fact (0 < r i)] [∀ i, Fact (0 < s i)]

/-- *The case $`a = 0` is rescaling*: for multiplicative units with $`\|u_i\| s_i = r_i`,
substituting $`X_i \mapsto u_i Y_i` is {name}`TauCeti.MvPowerSeries.restrictedRescaleEquiv`. -/
theorem restrictedAffine_zero (u : Fin k → Rˣ)
    (hu : ∀ i, IsNormMulUnit (u i : R)) (hrs : ∀ i, ‖(u i : R)‖ * s i = r i) :
    restrictedAffine 0 (fun i ↦ (u i : R)) (fun i ↦ by simpa using (Fact.out : 0 < r i).le)
        (fun i ↦ (hrs i).le) =
      (restrictedRescaleEquiv u hu hrs : IsRestricted.subring (R := R) r →ₐ[R] _) :=
  (eq_restrictedAffine _ _ _ _ _ (isometry_restrictedRescaleEquiv u hu hrs).continuous
    fun i ↦ by simp).symm

end Rescale

section AffineEquiv

variable [∀ i, Fact (0 < r i)] [∀ i, Fact (0 < s i)]
  (a : Fin k → R) (u : Fin k → Rˣ) (ha : ∀ i, ‖a i‖ ≤ r i) (hu : ∀ i, ‖(u i : R)‖ * s i ≤ r i)
  (hu' : ∀ i, ‖(((u i)⁻¹ : Rˣ) : R)‖ * r i ≤ s i)

/-- *Affine substitution by units is an isomorphism*: if each $`u_i` is a unit with
$`\|u_i\| s_i \le r_i` and $`\|u_i^{-1}\| r_i \le s_i`, substituting $`X_i \mapsto a_i + u_i Y_i` is
an {lean}`R`-algebra isomorphism $`R\{X/r\} \simeq R\{Y/s\}`, with inverse the substitution
$`Y_i \mapsto u_i^{-1} (X_i - a_i)`. -/
noncomputable def restrictedAffineEquiv :
    IsRestricted.subring (R := R) r ≃ₐ[R] IsRestricted.subring (R := R) s :=
  AlgEquiv.ofAlgHom (restrictedAffine a (fun i ↦ (u i : R)) ha hu)
    (restrictedAffine (fun i ↦ -((((u i)⁻¹ : Rˣ) : R) * a i)) (fun i ↦ (((u i)⁻¹ : Rˣ) : R))
      (fun i ↦ (norm_neg _).trans_le <| (norm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)).trans (hu' i)) hu')
    (by
      rw [restrictedAffine_comp]
      exact (eq_restrictedAffine _ _ _ _ (AlgHom.id R _) continuous_id fun i ↦ by simp).symm)
    (by
      rw [restrictedAffine_comp]
      exact (eq_restrictedAffine _ _ _ _ (AlgHom.id R _) continuous_id fun i ↦ by simp).symm)

/-- The isomorphism {name}`restrictedAffineEquiv` for $`a` and $`u` is the affine substitution
$`X_i \mapsto a_i + u_i Y_i`. -/
@[simp]
theorem coe_restrictedAffineEquiv :
    ⇑(restrictedAffineEquiv a u ha hu hu') = restrictedAffine a (fun i ↦ (u i : R)) ha hu := (rfl)

/-- The inverse of the affine isomorphism is the substitution $`Y_i \mapsto u_i^{-1} (X_i - a_i)`.
-/
@[simp]
theorem restrictedAffineEquiv_symm :
    ⇑(restrictedAffineEquiv a u ha hu hu').symm =
      restrictedAffine (fun i ↦ -((((u i)⁻¹ : Rˣ) : R) * a i)) (fun i ↦ (((u i)⁻¹ : Rˣ) : R))
        (fun i ↦ (norm_neg _).trans_le <| (norm_mul_le _ _).trans <|
          (mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)).trans (hu' i)) hu' := (rfl)

/-- *Affine isomorphisms are isometries* for the Gauss norms at the radii {lean}`r` and {lean}`s`.
-/
theorem norm_restrictedAffineEquiv (f : IsRestricted.subring (R := R) r) :
    ‖restrictedAffineEquiv a u ha hu hu' f‖ = ‖f‖ := by
  refine le_antisymm (norm_restrictedAffine_le _ _ _ _ f) ?_
  calc ‖f‖ = ‖(restrictedAffineEquiv a u ha hu hu').symm (restrictedAffineEquiv a u ha hu hu' f)‖ :=
        by rw [AlgEquiv.symm_apply_apply]
    _ ≤ ‖restrictedAffineEquiv a u ha hu hu' f‖ := by
        rw [restrictedAffineEquiv_symm]
        exact norm_restrictedAffine_le _ _ _ _ _

/-- Affine isomorphisms are isometries for the Gauss norms. -/
theorem isometry_restrictedAffineEquiv : Isometry (restrictedAffineEquiv a u ha hu hu') :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr (norm_restrictedAffineEquiv a u ha hu hu')

end AffineEquiv

section Injective

variable [∀ i, Fact (0 < s i)]

/-- *The case $`a = 0` is formal rescaling*: the formal power series underlying $`f(u Y)` is
{lean}`MvPowerSeries.rescale u f`, whose coefficient of $`Y^m` is $`u^m f_m`. Here the $`u_i` are
arbitrary constants with $`\|u_i\| s_i \le r_i`, not necessarily units. -/
theorem coe_restrictedAffine_zero (u : Fin k → R) (h0 : ∀ i, ‖(0 : Fin k → R) i‖ ≤ r i)
    (hu : ∀ i, ‖u i‖ * s i ≤ r i) (f : IsRestricted.subring (R := R) r) :
    (restrictedAffine 0 u h0 hu f : MvPowerSeries (Fin k) R) = MvPowerSeries.rescale u f := by
  -- the substituted series `0 + uᵢ Yᵢ` are the formal series `uᵢ • Yᵢ`
  have hg : (fun i ↦ ((algebraMap R _ ((0 : Fin k → R) i) + algebraMap R _ (u i) *
      ⟨X i, isRestricted_monomial s (Finsupp.single i 1) 1⟩ : IsRestricted.subring (R := R) s) :
        MvPowerSeries (Fin k) R)) = u • X := by
    funext i
    simp [smul_eq_C_mul]
  rw [restrictedAffine_def, coe_restrictedAnalyticSubst_eq_subst _ _ (by
    rw [hg]; exact HasSubst.smul_X u), hg, rescale_eq_subst]

/-- *Affine substitution by non-zero-divisors is injective*: if no $`u_i` is a zero divisor of
{lean}`R`, then $`f(a + u Y)` determines $`f`. Translation by {lean}`a` is an automorphism, and the
coefficient of $`Y^m` in $`g(u Y)` is $`u^m g_m`. -/
theorem restrictedAffine_injective [NormOneClass R] (a u : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i)
    (hu : ∀ i, ‖u i‖ * s i ≤ r i) (hu₀ : ∀ i, u i ∈ nonZeroDivisors R) :
    Function.Injective (restrictedAffine a u ha hu) := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · exact fun f g _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _
  -- the radii `r` are positive, since `0 < ‖uᵢ‖ sᵢ ≤ rᵢ`
  have : ∀ i, Fact (0 < r i) := fun i ↦ ⟨(mul_pos (norm_pos_iff.2 (nonZeroDivisors.ne_zero
    (hu₀ i))) (Fact.out : 0 < s i)).trans_le (hu i)⟩
  have h0 : ∀ i, ‖(0 : Fin k → R) i‖ ≤ r i := fun i ↦ by simpa using (Fact.out : 0 < r i).le
  -- `f(a + u Y)` is the rescaling by `u` of the translate `f(a + X)`
  have hcomp : restrictedAffine a u ha hu =
      (restrictedAffine 0 u h0 hu).comp (restrictedTranslate a ha) :=
    (eq_restrictedAffine a u ha hu ((restrictedAffine 0 u h0 hu).comp (restrictedTranslate a ha))
      ((continuous_restrictedAffine 0 u h0 hu).comp (continuous_restrictedTranslate a ha))
      fun i ↦ by simp [add_comm]).symm
  rw [hcomp, AlgHom.coe_comp]
  refine Function.Injective.comp ?_
    (coe_restrictedTranslateEquiv a ha ▸ (restrictedTranslateEquiv a ha).injective)
  exact fun f g hfg ↦ Subtype.ext <| rescale_injective hu₀ <| by
    rw [← coe_restrictedAffine_zero u h0 hu, ← coe_restrictedAffine_zero u h0 hu, hfg]

end Injective

end TauCeti.MvPowerSeries
