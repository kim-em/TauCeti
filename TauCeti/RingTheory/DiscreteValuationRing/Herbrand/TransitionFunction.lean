/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
public import TauCeti.RingTheory.LocalRing.Herbrand.TransitionFunction
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The transition function $`\psi_{L/K}` does not depend on the Galois level

Let $`L/K` be a finite separable extension of fields complete for a discrete valuation, with a
separable residue extension, and let $`M/K` be a finite Galois extension containing $`L`. Serre's
*transition function* of $`L/K` is

$`\psi_{L/K} = \varphi_{M/L} \circ \psi_{M/K}`,

with inverse $`\varphi_{L/K} = \varphi_{M/K} \circ \psi_{M/L}`. In group-theoretic form, for
$`G = \operatorname{Gal}(M/K)` acting on the integer ring $`B` of $`M` and its subgroup
$`H = \operatorname{Gal}(M/L)`, these are $`\varphi_H \circ \psi_G` and $`\varphi_G \circ \psi_H`
({name}`TauCeti.IsLocalRing.herbrandFun`, {name}`TauCeti.IsLocalRing.inverseHerbrandFun`). They
reindex the upper filtration along $`H \cap G^u = H^{\psi_{L/K}(u)}`
({name}`TauCeti.IsLocalRing.subgroupOf_upperRamificationGroup`), and they are only well defined
invariants of $`L/K` because they do not depend on the choice of $`M`. This file proves that
independence, and that for $`L/K` Galois the transition function is the inverse Herbrand function of
$`\operatorname{Gal}(L/K)`.

In group-theoretic form, passing from $`M` to a smaller Galois level $`M^N \supseteq L` replaces
$`G` by $`G / N` acting on the fixed ring $`B^N` and $`H` by its image $`H N / N`, for a normal
subgroup $`N \le H`. By Herbrand's theorem $`(G/N)^t = G^t N / N`, so the integrands
$`[G : G^t H] / [G : G_0 H]` of the integral formula
{name}`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_eq_integral` at the two levels coincide.
In field form, the same statement follows from tower transitivity of the Herbrand functions
({name}`TauCeti.IsLocalRing.herbrandFun_integralClosure_tower`,
{name}`TauCeti.IsLocalRing.inverseHerbrandFun_integralClosure_tower`) for a tower
$`K \subseteq F \subseteq E \subseteq L` with $`L/K` finite Galois and $`E/K` normal: $`F` plays the
role of the non-Galois extension and $`E` and $`L` the two Galois levels.

Neither completeness nor finiteness of the residue field is assumed: the base is a local ring $`A`
and the integer rings are discrete valuation rings with separable residue extension over $`A`.

## Main results

* {forward}`TauCeti.IsLocalRing.herbrandFun_map_mk'_inverseHerbrandFun_quotient`,
  {forward}`TauCeti.IsLocalRing.herbrandFun_quotient_inverseHerbrandFun_map_mk'`: for $`N` normal
  and $`N \le H`, $`\varphi_{HN/N} \circ \psi_{G/N} = \varphi_H \circ \psi_G` and
  $`\varphi_{G/N} \circ \psi_{HN/N} = \varphi_G \circ \psi_H`.
* {forward}`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_eq_inverseHerbrandFun_quotient`: for
  $`N` normal, $`\varphi_N \circ \psi_G = \psi_{G/N}`.
* {forward}`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_tower`,
  {forward}`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_tower'`: in a tower
  $`K \subseteq F \subseteq E \subseteq L`,
  $`\varphi_{L/F} \circ \psi_{L/K} = \varphi_{E/F} \circ \psi_{E/K}` and
  $`\varphi_{L/K} \circ \psi_{L/F} = \varphi_{E/K} \circ \psi_{E/F}`.
* {forward}`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_eq_inverseHerbrandFun`:
  for $`E/K` normal, $`\varphi_{L/E} \circ \psi_{L/K} = \psi_{E/K}`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §1, Proposition 2, and §3,
  Propositions 14 and 15.
* J.-P. Serre, _Sur les corps locaux à corps résiduel algébriquement clos_, Bull. Soc. Math.
  France 89 (1961), n° 3.1, Proposition 4 and the remark after it.
-/

public section
noncomputable section
open IsLocalRing
namespace TauCeti.IsLocalRing

/-! ### Independence of the Galois level for a group action on a DVR -/

section Group

variable {A B : Type*} [CommRing A] [IsLocalRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] [Algebra.IsSeparable (ResidueField A) (ResidueField B)]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  [FaithfulSMul G B]
  (N : Subgroup G) [N.Normal]

variable (A) in
/-- *The transition function does not depend on the Galois level.* For a normal subgroup {lean}`N`
of {lean}`G` contained in the subgroup {lean}`H`, the transition function of $`H N / N \le G / N`,
acting on the fixed ring $`B^N`, is that of $`H \le G` acting on {lean}`B`:
$`\varphi_{HN/N} \circ \psi_{G/N} = \varphi_H \circ \psi_G`. For $`G = \operatorname{Gal}(M/K)`,
$`H = \operatorname{Gal}(M/L)` and $`N = \operatorname{Gal}(M/M')` with
$`L \subseteq M' \subseteq M` and $`M'/K` Galois, this says that
$`\psi_{L/K} = \varphi_{M/L} \circ \psi_{M/K}` can be computed at $`M'` as well as at $`M`. -/
theorem herbrandFun_map_mk'_inverseHerbrandFun_quotient {H : Subgroup G} (hNH : N ≤ H) (u : ℝ) :
    herbrandFun (H.map (QuotientGroup.mk' N)) (FixedPoints.subalgebra A B N)
        (inverseHerbrandFun (G ⧸ N) (FixedPoints.subalgebra A B N) u) =
      herbrandFun H B (inverseHerbrandFun G B u) := by
  rw [herbrandFun_inverseHerbrandFun_eq_integral, herbrandFun_inverseHerbrandFun_eq_integral]
  -- The integrands agree: `(G/N)^t = G^t N / N` and `(G/N)_0 = G_0 N / N` by Herbrand's theorem.
  have h₀ : ramificationGroup (G ⧸ N) (FixedPoints.subalgebra A B N) 0 =
      (ramificationGroup G B 0).map (QuotientGroup.mk' N) := by
    have h := map_mk'_upperRamificationGroup (B := B) A N 0
    rwa [upperRamificationGroup_of_le_zero _ _ le_rfl, upperRamificationGroup_of_le_zero _ _ le_rfl,
      ← Int.cast_zero, ramificationGroupReal_intCast, ramificationGroupReal_intCast, eq_comm] at h
  -- Passing to `G ⧸ N` keeps the index `[G : X H]`, since `N ≤ H`.
  have hidx (X : Subgroup G) :
      (X.map (QuotientGroup.mk' N) ⊔ H.map (QuotientGroup.mk' N)).index = (X ⊔ H).index := by
    rw [← Subgroup.map_sup]
    exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N)
      (by rw [QuotientGroup.ker_mk']; exact hNH.trans le_sup_right)
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [← map_mk'_upperRamificationGroup (B := B) A N t, h₀, hidx]

variable (A) in
/-- *The inverse transition function does not depend on the Galois level.* For a normal subgroup
{lean}`N` of {lean}`G` contained in the subgroup {lean}`H`,
$`\varphi_{G/N} \circ \psi_{HN/N} = \varphi_G \circ \psi_H`: the function
$`\varphi_{L/K} = \varphi_{M/K} \circ \psi_{M/L}` can be computed at any Galois level
$`M' \supseteq L`. -/
theorem herbrandFun_quotient_inverseHerbrandFun_map_mk' {H : Subgroup G} (hNH : N ≤ H) (v : ℝ) :
    herbrandFun (G ⧸ N) (FixedPoints.subalgebra A B N)
        (inverseHerbrandFun (H.map (QuotientGroup.mk' N)) (FixedPoints.subalgebra A B N) v) =
      herbrandFun G B (inverseHerbrandFun H B v) := by
  have h := herbrandFun_map_mk'_inverseHerbrandFun_quotient (B := B) A N hNH
    (herbrandFun G B (inverseHerbrandFun H B v))
  rw [inverseHerbrandFun_herbrandFun, herbrandFun_inverseHerbrandFun] at h
  conv_lhs => rw [← h]
  rw [inverseHerbrandFun_herbrandFun, herbrandFun_inverseHerbrandFun]

variable (A) in
/-- *The transition function of a normal subgroup.* For {lean}`N` normal in {lean}`G`, the
transition function of $`N \le G` is the inverse Herbrand function of $`G / N` acting on $`B^N`:
$`\varphi_N \circ \psi_G = \psi_{G/N}`. For $`G = \operatorname{Gal}(M/K)` and
$`N = \operatorname{Gal}(M/L)` with $`L/K` Galois, this says that
$`\psi_{L/K} = \varphi_{M/L} \circ \psi_{M/K}` is the inverse Herbrand function of
$`\operatorname{Gal}(L/K)`. -/
theorem herbrandFun_inverseHerbrandFun_eq_inverseHerbrandFun_quotient (u : ℝ) :
    herbrandFun N B (inverseHerbrandFun G B u) =
      inverseHerbrandFun (G ⧸ N) (FixedPoints.subalgebra A B N) u := by
  rw [← inverseHerbrandFun_tower A N, herbrandFun_inverseHerbrandFun]

end Group

/-! ### Independence of the Galois level in field towers -/

section Field

variable (A : Type*) {K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  [IsLocalRing A] [FaithfulSMul (L ≃ₐ[K] L) (integralClosure A L)]
  [IsDiscreteValuationRing (integralClosure A L)]
  [IsLocalHom (algebraMap A (integralClosure A L))]
  [Algebra.IsSeparable (ResidueField A) (ResidueField (integralClosure A L))]
  (E : Type*) [Field E] [Algebra K E] [Algebra E L] [Algebra A E] [IsScalarTower A K E]
  [IsScalarTower K E L] [IsScalarTower A E L] [IsLocalRing (integralClosure A E)] [Normal K E]

/-- *The transition function of a Galois subextension.* In a tower $`K \subseteq E \subseteq L` with
$`L/K` finite Galois and $`E/K` normal, $`\psi_{E/K}` computed at {lean}`L` is the inverse Herbrand
function of $`\operatorname{Gal}(E/K)`: $`\varphi_{L/E} \circ \psi_{L/K} = \psi_{E/K}`. -/
theorem herbrandFun_inverseHerbrandFun_integralClosure_eq_inverseHerbrandFun (u : ℝ) :
    herbrandFun (L ≃ₐ[E] L) (integralClosure A L)
        (inverseHerbrandFun (L ≃ₐ[K] L) (integralClosure A L) u) =
      inverseHerbrandFun (E ≃ₐ[K] E) (integralClosure A E) u := by
  have := Module.Finite.of_restrictScalars_finite K E L
  rw [inverseHerbrandFun_integralClosure_tower A E, herbrandFun_inverseHerbrandFun]

variable (F : Type*) [Field F] [Algebra K F] [Algebra F E] [Algebra F L] [Algebra A F]
  [IsScalarTower K F E] [IsScalarTower K F L] [IsScalarTower F E L] [IsScalarTower A F E]
  [IsScalarTower A F L]

/-- *The transition function does not depend on the Galois level, in a field tower.* Let
$`K \subseteq F \subseteq E \subseteq L` with $`L/K` finite Galois and $`E/K` normal. Then
$`\psi_{F/K}` computed at {lean}`L` equals $`\psi_{F/K}` computed at {lean}`E`:
$`\varphi_{L/F} \circ \psi_{L/K} = \varphi_{E/F} \circ \psi_{E/K}`. -/
theorem herbrandFun_inverseHerbrandFun_integralClosure_tower (u : ℝ) :
    herbrandFun (L ≃ₐ[F] L) (integralClosure A L)
        (inverseHerbrandFun (L ≃ₐ[K] L) (integralClosure A L) u) =
      herbrandFun (E ≃ₐ[F] E) (integralClosure A E)
        (inverseHerbrandFun (E ≃ₐ[K] E) (integralClosure A E) u) := by
  have := Module.Finite.of_restrictScalars_finite K F L
  have := IsGalois.tower_top_of_isGalois K F L
  have := Normal.tower_top_of_normal K F E
  have := Module.Finite.of_restrictScalars_finite K E L
  have := TauCeti.faithfulSMul_algEquiv_integralClosure_of_isScalarTower A K (E := F) (L := L)
  rw [inverseHerbrandFun_integralClosure_tower A E, herbrandFun_integralClosure_tower A (K := F) E,
    herbrandFun_inverseHerbrandFun]

/-- *The inverse transition function does not depend on the Galois level, in a field tower.* Let
$`K \subseteq F \subseteq E \subseteq L` with $`L/K` finite Galois and $`E/K` normal. Then
$`\varphi_{F/K}` computed at {lean}`L` equals $`\varphi_{F/K}` computed at {lean}`E`:
$`\varphi_{L/K} \circ \psi_{L/F} = \varphi_{E/K} \circ \psi_{E/F}`. -/
theorem herbrandFun_inverseHerbrandFun_integralClosure_tower' (v : ℝ) :
    herbrandFun (L ≃ₐ[K] L) (integralClosure A L)
        (inverseHerbrandFun (L ≃ₐ[F] L) (integralClosure A L) v) =
      herbrandFun (E ≃ₐ[K] E) (integralClosure A E)
        (inverseHerbrandFun (E ≃ₐ[F] E) (integralClosure A E) v) := by
  have := Module.Finite.of_restrictScalars_finite K F L
  have := IsGalois.tower_top_of_isGalois K F L
  have := Normal.tower_top_of_normal K F E
  have := Module.Finite.of_restrictScalars_finite K E L
  have := TauCeti.faithfulSMul_algEquiv_integralClosure_of_isScalarTower A K (E := F) (L := L)
  rw [inverseHerbrandFun_integralClosure_tower A (K := F) E, herbrandFun_integralClosure_tower A E,
    herbrandFun_inverseHerbrandFun]

end Field

end TauCeti.IsLocalRing
