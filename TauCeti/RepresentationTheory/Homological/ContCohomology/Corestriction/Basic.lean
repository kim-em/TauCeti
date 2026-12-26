/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.TransversalWord

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.Index
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Corestriction in degrees zero, one and two

For a finite-index subgroup $`U` of a group $`G` acting on an abelian group $`M`, the corestriction
attached to a transversal $`t : G / U \to G` is, in the three lowest degrees,

```
cor⁰_t(m) = ∑ u : G ⧸ U, t u • m,
(cor¹_t f) γ = ∑ u : G ⧸ U, t u • f (ℓᵗ_u γ),
(cor²_t f) (γ, η) = ∑ u : G ⧸ U, t u • f (ℓᵗ_u γ, ℓᵗ_{γ⁻¹ • u} η),
```

where $`\ell^t_u(\gamma) = t(u)^{-1} \gamma \, t(\gamma^{-1} \cdot u)` is the transversal word
{name}`TauCeti.lWord`. In degree zero, if $`m` is fixed by $`U` then the sum is fixed by $`G`; in
degrees one and two, if $`f` is a cocycle on $`U` then $`\operatorname{cor}^i_t(f)` is a cocycle on
$`G`, and $`\operatorname{cor}^i_t` carries coboundaries to coboundaries. All three therefore
descend to additive maps $`H^i(U, M) \to H^i(G, M)`. The transversal is kept variable until its
independence has been proved, and the public maps
{forward (full := TauCeti.ContCohomology.explicitCor0)}`explicitCor0`,
{forward (full := TauCeti.ContCohomology.explicitCor1)}`explicitCor1` and
{forward (full := TauCeti.ContCohomology.explicitCor2)}`explicitCor2` then use {name}`Quotient.out`.

The factor $`t u \cdot` is essential for nontrivial coefficient actions. It is exactly the identity
$`t(u) \cdot \mathcal{l}^t_u(\gamma) = \gamma \cdot t(\gamma^{-1} \cdot u)` of
{name}`TauCeti.transversal_mul_lWord` that turns the $`U`-cocycle law for $`f` into the $`G`-cocycle
law for $`\operatorname{cor}^1_t(f)`; without the action factor the sums are not cocycles. A
trivial-action formula that omits it is correct for trivial coefficients and wrong in general.

Degree one is where the two normalizations start to differ from degree zero. Independence of the
transversal is no longer an equality of cochains but an explicit coboundary
({forward (full := TauCeti.ContCohomology.cochainsCor1_changeTransversal)}`cochainsCor1_changeTransversal`),
and $`\operatorname{cor}^1 \circ \operatorname{res}^1` is not the index on cochains either: it
differs from it by the coboundary of $`\sum_u c(t(u))`
({forward (full := TauCeti.ContCohomology.cochainsCor1_res)}`cochainsCor1_res`). Only after passing
to cohomology do the clean statements
{forward (full := TauCeti.ContCohomology.explicitCor1_changeTransversal)}`explicitCor1_changeTransversal`
and {forward (full := TauCeti.ContCohomology.explicitCor1_comp_res1)}`explicitCor1_comp_res1` hold.
Degree two repeats that pattern with longer correction terms: the two transversals differ by the
coboundary of
$`\gamma \mapsto \sum_u t(u) \cdot (f(d_u, \ell^{t'}_u(\gamma)) - f(\ell^t_u(\gamma), d_{\gamma^{-1} \cdot u}))`
({forward (full := TauCeti.ContCohomology.cochainsCor2_changeTransversal)}`cochainsCor2_changeTransversal`),
and $`\operatorname{cor}^2 \circ \operatorname{res}^2` differs from the index by the coboundary of
$`\gamma \mapsto \sum_u (c(t(u), \ell^t_u(\gamma)) - c(\gamma, t(u)))`
({forward (full := TauCeti.ContCohomology.cochainsCor2_res)}`cochainsCor2_res`).

Continuity is needed only for the passage from cochains to $`H^1` and $`H^2`, and only through
openness of $`U`: {name}`TauCeti.continuous_lWord` makes $`\gamma \mapsto \mathcal{l}^t_u(\gamma)`
continuous for an open $`U` and _any_ map $`t`, and {name}`TauCeti.continuous_lWord_inv_smul` does
the same for the second transversal word of the degree-two sum, whose coset index moves with the
first variable. So no continuity is required of the transversal itself.

The degree-zero formulas and proof organization are adapted from the degree-zero portion of
[Tau Ceti PR #4061](https://github.com/TauCetiProject/TauCeti/pull/4061).

## Main declarations

* {forward}`TauCeti.ContCohomology.explicitCor0Transversal`: the norm for a variable transversal.
* {forward}`TauCeti.ContCohomology.explicitCor0_changeTransversal`: independence of that
  transversal.
* {forward}`TauCeti.ContCohomology.explicitCor0`: the canonical degree-zero corestriction.
* {forward}`TauCeti.ContCohomology.explicitCor0_comp_res0`: the normalization
  $`\operatorname{cor}^0 \circ \operatorname{res}^0 = (G : U) \cdot \operatorname{id}`.
* {forward}`TauCeti.ContCohomology.cochainsCor1`: the degree-one corestriction cochain for a
  variable transversal, with
  {forward (full := TauCeti.ContCohomology.cochainsCor1_isCocycle₁)}`cochainsCor1_isCocycle₁` and
  {forward (full := TauCeti.ContCohomology.cochainsCor1_mem_B1)}`cochainsCor1_mem_B1`.
* {forward}`TauCeti.ContCohomology.cochainsCor1_changeTransversal` and
  {forward}`TauCeti.ContCohomology.cochainsCor1_res`: the two cochain-level correction terms.
* {forward}`TauCeti.ContCohomology.explicitCor1Transversal` and
  {forward}`TauCeti.ContCohomology.explicitCor1`: degree-one corestriction on $`H^1`, for a variable
  and for the canonical transversal.
* {forward}`TauCeti.ContCohomology.explicitCor1_comp_res1`: the normalization
  $`\operatorname{cor}^1 \circ \operatorname{res}^1 = (G : U) \cdot \operatorname{id}` on $`H^1`.
* {forward}`TauCeti.ContCohomology.explicitCor1_explicitMap1_id`: degree-one corestriction is
  natural in an equivariant coefficient map.
* {forward}`TauCeti.ContCohomology.cochainsCor2`: the degree-two corestriction cochain for a
  variable transversal, with
  {forward (full := TauCeti.ContCohomology.cochainsCor2_isCocycle₂)}`cochainsCor2_isCocycle₂` and
  {forward (full := TauCeti.ContCohomology.cochainsCor2_mem_B2)}`cochainsCor2_mem_B2`.
* {forward}`TauCeti.ContCohomology.cochainsCor2_changeTransversal` and
  {forward}`TauCeti.ContCohomology.cochainsCor2_res`: the two degree-two cochain-level correction
  terms.
* {forward}`TauCeti.ContCohomology.explicitCor2Transversal` and
  {forward}`TauCeti.ContCohomology.explicitCor2`: degree-two corestriction on $`H^2`, for a variable
  and for the canonical transversal.
* {forward}`TauCeti.ContCohomology.explicitCor2_comp_res2`: the normalization
  $`\operatorname{cor}^2 \circ \operatorname{res}^2 = (G : U) \cdot \operatorname{id}` on $`H^2`.

## References

The normalization is Neukirch--Schmidt--Wingberg, _Cohomology of Number Fields_, 2nd ed.,
(1.5.7), and Serre, _Local Fields_, VII §7 Proposition 6.  In positive degrees it is an identity
of cohomology classes; in degree zero, a cocycle is already an invariant element.
-/

public section

open scoped Pointwise

namespace TauCeti.ContCohomology

universe u v w

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]
  (U : Subgroup G)

/-- A {lean}`U`-fixed element is fixed by any element whose underlying value belongs to {lean}`U`.
-/
private theorem smul_eq_self_of_mem {m : M} (hm : m ∈ H0 U M) {x : G} (hx : x ∈ U) :
    x • m = m :=
  (FixedPoints.mem_addSubgroup U M m).1 hm ⟨x, hx⟩

section Reindex

variable [U.FiniteIndex] {N : Type w} [AddCommMonoid N]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Translating the index of a finite sum over $`G / U` permutes its terms. -/
private theorem sum_translate (F : G ⧸ U → N) (γ : G) :
    ∑ u : G ⧸ U, F (γ • u) = ∑ u : G ⧸ U, F u :=
  Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun _ => rfl

end Reindex

section Transversal

variable [U.FiniteIndex] (t : G ⧸ U → G)
  (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

include ht

/-- The transversal norm of a {lean}`U`-invariant element is {lean}`G`-invariant. -/
theorem sum_transversal_smul_mem_H0 {m : M} (hm : m ∈ H0 U M) :
    ∑ u : G ⧸ U, t u • m ∈ H0 G M := by
  refine (FixedPoints.mem_addSubgroup G M _).2 fun γ => ?_
  calc
    γ • ∑ u : G ⧸ U, t u • m = ∑ u : G ⧸ U, t (γ • u) • m := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_smul, ← transversal_smul_mul_lWord U t u γ, ← smul_smul,
        smul_eq_self_of_mem G M U hm (lWord_mem U t ht (γ • u) γ)]
    _ = ∑ u : G ⧸ U, t u • m := sum_translate G U (fun u => t u • m) γ

/-- *Corestriction in degree zero for a variable transversal*, the norm
$`m \mapsto \sum_u t(u) \cdot m : H^0(U, M) \to H^0(G, M)`. -/
noncomputable def explicitCor0Transversal : H0 U M →+ H0 G M where
  toFun m := ⟨∑ u : G ⧸ U, t u • (m : M), sum_transversal_smul_mem_H0 G M U t ht m.property⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [smul_add, Finset.sum_add_distrib]

/-- The underlying coefficient of the transversal corestriction is its defining norm sum. -/
@[simp]
theorem coe_explicitCor0Transversal (m : H0 U M) :
    (explicitCor0Transversal G M U t ht m : M) = ∑ u : G ⧸ U, t u • (m : M) := (rfl)

/-- For a trivial coefficient action, the transversal norm is multiplication by the index. -/
theorem coe_explicitCor0Transversal_of_smul_eq_self
    (htriv : ∀ (g : G) (m : M), g • m = m) (m : H0 U M) :
    (explicitCor0Transversal G M U t ht m : M) = U.index • (m : M) := by
  simp [htriv, U.index_eq_card, Nat.card_eq_fintype_card]

/-- Naturality of the transversal norm in an equivariant coefficient homomorphism. -/
theorem map_explicitCor0Transversal {N : Type w} [AddCommGroup N]
    [DistribMulAction G N] (f : M →+[G] N) (m : H0 U M) :
    explicitCoeff0 G M f (explicitCor0Transversal G M U t ht m) =
      explicitCor0Transversal G N U t ht (f.fixedPointsMap U m) := by
  apply Subtype.ext
  rw [coe_explicitCoeff0, coe_explicitCor0Transversal]
  -- `DistribMulActionHom.fixedPointsMap` uses `addSubmonoid`, whereas `H0` uses `addSubgroup`;
  -- expose the underlying coefficient after Lean inserts the carrier-preserving coercions.
  change f (∑ u : G ⧸ U, t u • (m : M)) =
    ∑ u : G ⧸ U, t u • (f.fixedPointsMap U m : N)
  have hfm : (f.fixedPointsMap U m : N) = f (m : M) := f.coe_fixedPointsMap U m
  rw [hfm]
  simp [map_sum]

/-- *$`\operatorname{cor}^0_t \circ \operatorname{res}^0 = (G : U) \cdot \operatorname{id}`* for a
variable transversal. -/
theorem explicitCor0Transversal_comp_res0 (m : H0 G M) :
    explicitCor0Transversal G M U t ht (explicitRes0 G M U m) = U.index • m := by
  have hm : ∀ u : G ⧸ U, t u • (m : M) = m := fun u =>
    (FixedPoints.mem_addSubgroup G M m).1 m.property (t u)
  ext
  simp [hm, U.index_eq_card, Nat.card_eq_fintype_card]

end Transversal

variable [U.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- *Independence of the transversal in degree zero.* Two transversals differ by a {lean}`U`-valued
factor, which acts trivially on $`H^0(U, M)`, so their norms agree on the nose. -/
theorem explicitCor0_changeTransversal (t t' : G ⧸ U → G)
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) :
    explicitCor0Transversal G M U t ht = explicitCor0Transversal G M U t' ht' := by
  ext m
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← transversal_mul_transversalDiff U t t' u, ← smul_smul,
    smul_eq_self_of_mem G M U m.property (transversalDiff_mem U t t' ht ht' u)]

/-- *Corestriction in degree zero*, the canonical norm
$`H^0(U, M) \to H^0(G, M)`, $`m \mapsto \sum_u \operatorname{out}(u) \cdot m`, where
{name}`Quotient.out` picks a representative of each coset. -/
noncomputable def explicitCor0 : H0 U M →+ H0 G M :=
  explicitCor0Transversal G M U Quotient.out Quotient.out_eq

/-- The underlying coefficient of canonical degree-zero corestriction is the norm over
{name}`Quotient.out`. -/
@[simp]
theorem coe_explicitCor0 (m : H0 U M) :
    (explicitCor0 G M U m : M) = ∑ u : G ⧸ U, Quotient.out u • (m : M) := (rfl)

/-- For a trivial coefficient action, canonical degree-zero corestriction is multiplication by
the subgroup index. -/
theorem coe_explicitCor0_of_smul_eq_self (htriv : ∀ (g : G) (m : M), g • m = m)
    (m : H0 U M) :
    (explicitCor0 G M U m : M) = U.index • (m : M) := by
  simpa [explicitCor0] using
    coe_explicitCor0Transversal_of_smul_eq_self G M U Quotient.out Quotient.out_eq htriv m

/-- The canonical degree-zero corestriction can be computed using any transversal. -/
theorem explicitCor0_eq_transversal (t : G ⧸ U → G)
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u) :
    explicitCor0 G M U = explicitCor0Transversal G M U t ht :=
  explicitCor0_changeTransversal G M U _ t _ ht

/-- Naturality of canonical degree-zero corestriction in an equivariant coefficient homomorphism. -/
theorem map_explicitCor0 {N : Type w} [AddCommGroup N] [DistribMulAction G N]
    (f : M →+[G] N) (m : H0 U M) :
    explicitCoeff0 G M f (explicitCor0 G M U m) =
      explicitCor0 G N U (f.fixedPointsMap U m) :=
  map_explicitCor0Transversal G M U Quotient.out Quotient.out_eq f m

/-- *$`\operatorname{cor}^0 \circ \operatorname{res}^0 = (G : U) \cdot \operatorname{id}`* on
$`H^0(G, M)`. -/
theorem explicitCor0_comp_res0 (m : H0 G M) :
    explicitCor0 G M U (explicitRes0 G M U m) = U.index • m :=
  explicitCor0Transversal_comp_res0 G M U Quotient.out Quotient.out_eq m

section DegreeOneCochain

/-! ### The degree-one corestriction cochain

No topology is needed to write $`\operatorname{cor}^1_t` down, to check that it carries
$`1`-cocycles to $`1`-cocycles and $`1`-coboundaries to $`1`-coboundaries, or to compare two
transversals. Continuity enters only in the next section, where the cochain is pushed to $`H^1`. -/

variable (t : G ⧸ U → G)
  (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)

omit [U.FiniteIndex] in
/-- The *Shapiro $`1`-cochain* attached to $`f : U \to M` and a transversal $`t : G / U \to G`,
mapping $`\gamma : G` to the $`G / U`-indexed family $`u \mapsto t(u) \cdot f(\ell^t_u(\gamma))`. -/
noncomputable def shapiroCochain1 (f : U → M) (γ : G) (u : G ⧸ U) : M :=
  t u • f ⟨lWord U t u γ, lWord_mem U t ht u γ⟩

omit [U.FiniteIndex] in
/-- The defining formula for the Shapiro $`1`-cochain. -/
@[simp]
theorem shapiroCochain1_apply (f : U → M) (γ : G) (u : G ⧸ U) :
    shapiroCochain1 G M U t ht f γ u = t u • f ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ := by
  rfl

omit [U.FiniteIndex] in
/-- For a normalized transversal {lean}`t (⟦1⟧) = 1`, evaluating {name}`shapiroCochain1` on
$`u \in U` at {lean}`⟦1⟧` recovers {lean}`f u`. -/
theorem shapiroCochain1_apply_mk_one (ht1 : t (QuotientGroup.mk 1) = 1) (f : U → M) (u : U) :
    shapiroCochain1 G M U t ht f u.val (QuotientGroup.mk 1) = f u := by
  have hu : (⟨lWord U t (QuotientGroup.mk 1) u.val,
      lWord_mem U t ht (QuotientGroup.mk 1) u.val⟩ : U) = u := by
    ext
    simpa [ht1] using lWord_mk_one_of_mem U t u.property
  simp [shapiroCochain1_apply, ht1, hu]

/-- *The degree-one corestriction cochain* for a transversal {lean}`t`,
$`(\operatorname{cor}^1_t f)(\gamma) = \sum_{u : G / U} \operatorname{shapiroCochain1}(G, M, U, t, ht, f, \gamma, u)`,
where $`\mathcal{l}^t` is the transversal word {name}`TauCeti.lWord`, which lands in {lean}`U` by
{name}`TauCeti.lWord_mem`. -/
noncomputable def cochainsCor1 : (U → M) →+ (G → M) where
  toFun f γ := ∑ u : G ⧸ U, shapiroCochain1 G M U t ht f γ u
  map_zero' := by ext γ; simp [shapiroCochain1_apply]
  map_add' f g := by ext γ; simp [shapiroCochain1_apply, smul_add, Finset.sum_add_distrib]

/-- The defining formula for the degree-one corestriction cochain. -/
@[simp]
theorem cochainsCor1_apply (f : U → M) (γ : G) :
    cochainsCor1 G M U t ht f γ =
      ∑ u : G ⧸ U, t u • f ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ := (rfl)

/-- Summing {name}`shapiroCochain1` over $`G / U` recovers {name}`cochainsCor1`. -/
theorem sum_shapiroCochain1_eq_cochainsCor1 (f : U → M) (γ : G) :
    ∑ u : G ⧸ U, shapiroCochain1 G M U t ht f γ u = cochainsCor1 G M U t ht f γ := by
  simp [cochainsCor1_apply, shapiroCochain1_apply]

/-- For a trivial coefficient action the representative factor $`t u \cdot` disappears, and the
degree-one corestriction is the plain sum of the values of the cochain on the transversal words. -/
theorem cochainsCor1_apply_of_smul_eq_self (htriv : ∀ (g : G) (m : M), g • m = m)
    (f : U → M) (γ : G) :
    cochainsCor1 G M U t ht f γ = ∑ u : G ⧸ U, f ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ := by
  simp [htriv]

/-- Naturality of the degree-one corestriction cochain in an equivariant coefficient
homomorphism. -/
theorem map_cochainsCor1 {N : Type w} [AddCommGroup N] [DistribMulAction G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (f : U → M) (γ : G) :
    φ (cochainsCor1 G M U t ht f γ) = cochainsCor1 G N U t ht (fun x => φ (f x)) γ := by
  simp [map_sum, hφ]

omit [U.FiniteIndex] in
/-- The $`1`-cocycle law of a cochain {lean}`c` on {lean}`G` at the factorization
$`t(\gamma \cdot u) \cdot \mathcal{l}^t_{\gamma \cdot u}(\gamma) = \gamma \cdot t(u)` of
{name}`TauCeti.transversal_smul_mul_lWord`: the value of {lean}`c` at the transversal word
$`\mathcal{l}^t_{\gamma \cdot u}(\gamma)`, translated by {lean}`t (γ • u)`, is
{lean}`γ • c (t u) - c (t (γ • u)) + c γ`. -/
theorem smul_apply_lWord_of_isCocycle₁ {c : G → M} (hc : groupCohomology.IsCocycle₁ c) (γ : G)
    (u : G ⧸ U) : t (γ • u) • c (lWord U t (γ • u) γ) = γ • c (t u) - c (t (γ • u)) + c γ := by
  -- Both sides of the rearranged goal are cocycle expansions of `c (γ * t u)`.
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, ← hc, ← hc, transversal_smul_mul_lWord]

omit [U.FiniteIndex] in
/-- The Shapiro $`1`-cochain of a $`1`-cocycle {lean}`f` satisfies the $`1`-cocycle law for the
induced action $`(\gamma \cdot F) u = \gamma \cdot F (\gamma^{-1} \cdot u)`: by the factorization
$`\mathcal{l}^t_u(\gamma \cdot \eta) = \mathcal{l}^t_u(\gamma) \cdot \mathcal{l}^t_{\gamma^{-1} \cdot u}(\eta)`
of {name}`TauCeti.lWord_mul_lWord`,
$`\operatorname{shapiroCochain1}(f, \gamma \eta, u) = \operatorname{shapiroCochain1}(f, \gamma, u) + \gamma \cdot \operatorname{shapiroCochain1}(f, \eta, \gamma^{-1} \cdot u)`.
-/
theorem shapiroCochain1_mul_apply {f : U → M} (hf : groupCohomology.IsCocycle₁ f)
    (γ η : G) (u : G ⧸ U) :
    shapiroCochain1 G M U t ht f (γ * η) u =
      shapiroCochain1 G M U t ht f γ u + γ • shapiroCochain1 G M U t ht f η (γ⁻¹ • u) := by
  simp only [shapiroCochain1_apply, ← mul_smul]
  rw [← mk_lWord_mul_mk_lWord U t ht u γ η, hf, Subgroup.smul_def, smul_add, smul_smul,
    transversal_mul_lWord, add_comm]

/-- *The corestriction of a $`1`-cocycle is a $`1`-cocycle.* The factor $`t u \cdot` is what makes
this true: the transversal identity
$`t(u) \cdot \mathcal{l}^t_u(\gamma) = \gamma \cdot t(\gamma^{-1} \cdot u)` of
{name}`TauCeti.transversal_mul_lWord` is what converts the {lean}`U`-cocycle law for {lean}`f` into
the {lean}`G`-cocycle law for $`\operatorname{cor}^1_t(f)`, and the reindexed sum is what produces
the leading $`\gamma \cdot`. -/
theorem cochainsCor1_isCocycle₁ {f : U → M} (hf : groupCohomology.IsCocycle₁ f) :
    groupCohomology.IsCocycle₁ (cochainsCor1 G M U t ht f) := by
  intro γ η
  simp only [← sum_shapiroCochain1_eq_cochainsCor1, shapiroCochain1_mul_apply G M U t ht hf γ η,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_translate G U (fun u => shapiroCochain1 G M U t ht f η u) γ⁻¹, add_comm]

/-- The degree-one corestriction of a coboundary is the coboundary of the degree-zero
corestriction. -/
theorem cochainsCor1_d0 (m : M) :
    cochainsCor1 G M U t ht (d0 U M m) = d0 G M (∑ u : G ⧸ U, t u • m) := by
  ext γ
  rw [d0_apply, cochainsCor1_apply]
  have key : ∀ u : G ⧸ U,
      t u • d0 U M m ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ =
        γ • (t (γ⁻¹ • u) • m) - t u • m := by
    intro u
    rw [d0_apply, smul_sub, Subgroup.mk_smul, smul_smul, transversal_mul_lWord, mul_smul]
  rw [Finset.sum_congr rfl fun u _ => key u, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_translate G U (fun u => t u • m) γ⁻¹]

/-- The degree-one corestriction cochain preserves $`1`-coboundaries. -/
theorem cochainsCor1_mem_B1 {f : U → M} (hf : f ∈ B1 U M) :
    cochainsCor1 G M U t ht f ∈ B1 G M := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hf
  have hfd : f = d0 U M m := funext fun x => by rw [d0_apply, hm]
  rw [hfd, cochainsCor1_d0]
  exact d0_mem_B1 _

omit [U.FiniteIndex] in
/-- The summand identity behind {forward}`cochainsCor1_changeTransversal`. For a $`1`-cocycle
{lean}`f` on {lean}`U`, with $`D v \in U` the transversal difference $`t(v)^{-1} t'(v)`, the
{lean}`t'`-summand at {lean}`u` is the {lean}`t`-summand plus
{lean}`γ • (t (γ⁻¹ • u) • f (D (γ⁻¹ • u))) - t u • f (D u)`. -/
private theorem cochainsCor1_changeTransversal_summand (t' : G ⧸ U → G)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) (D : G ⧸ U → U)
    (hD : ∀ v, (D v : G) = transversalDiff U t t' v) {f : U → M} (hf : groupCohomology.IsCocycle₁ f)
    (γ : G) (u : G ⧸ U) :
    t' u • f ⟨lWord U t' u γ, lWord_mem U t' ht' u γ⟩ =
      γ • (t (γ⁻¹ • u) • f (D (γ⁻¹ • u))) +
        t u • f ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ - t u • f (D u) := by
  -- The `1`-cocycle law of `f`, applied along the identity intertwining the two words by the
  -- transversal difference: `D u * ℓᵗ'_u(γ) = ℓᵗ_u(γ) * D (γ⁻¹ • u)`.
  have hmul : D u * ⟨lWord U t' u γ, lWord_mem U t' ht' u γ⟩ =
      ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ * D (γ⁻¹ • u) := Subtype.ext <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hD, hD]
    exact transversalDiff_mul_lWord U t t' u γ
  have h1 := hf (D u) ⟨lWord U t' u γ, lWord_mem U t' ht' u γ⟩
  rw [hmul, hf] at h1
  -- `h1 : ℓᵗ_u(γ) • f (D (γ⁻¹ • u)) + f ℓᵗ_u(γ) = D u • f ℓᵗ'_u(γ) + f (D u)`.
  rw [← transversal_mul_transversalDiff U t t' u, ← hD, mul_smul, ← Subgroup.smul_def,
    eq_sub_of_add_eq h1.symm, smul_sub, smul_add, Subgroup.mk_smul, smul_smul,
    transversal_mul_lWord, mul_smul]

/-- *Change of transversal in degree one, as an explicit coboundary.* Two transversals give
corestriction cochains differing by $`d^0` of the degree-zero corestriction of the values of
{lean}`f` on the transversal difference {name}`TauCeti.transversalDiff`. Unlike in degree zero, the
two cochains need not agree; their classes in $`H^1(G, M)` agree. -/
theorem cochainsCor1_changeTransversal (t' : G ⧸ U → G)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u)
    {f : U → M} (hf : groupCohomology.IsCocycle₁ f) :
    cochainsCor1 G M U t' ht' f = cochainsCor1 G M U t ht f +
      d0 G M (∑ v : G ⧸ U,
        t v • f ⟨transversalDiff U t t' v, transversalDiff_mem U t t' ht ht' v⟩) := by
  ext γ
  set D : G ⧸ U → U := fun v => ⟨transversalDiff U t t' v, transversalDiff_mem U t t' ht ht' v⟩
  simp only [cochainsCor1_apply, Pi.add_apply, d0_apply]
  rw [Finset.sum_congr rfl fun u _ =>
      cochainsCor1_changeTransversal_summand G M U t ht t' ht' D (fun _ => rfl) hf γ u,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_translate G U (fun u => t u • f (D u)) γ⁻¹]
  abel

/-- *$`\operatorname{cor}^1_t \circ \operatorname{res}^1` on cochains*, with its correction term:
for a $`1`-cocycle {lean}`c` on {lean}`G`,
$`\operatorname{cor}^1_t(\operatorname{res}(c)) = (G : U) \cdot c + d^0(\sum_u c(t(u)))`. The
correction term is genuinely there — unlike in degree zero,
$`\operatorname{cor} \circ \operatorname{res}` is _not_ multiplication by the index on cochains —
and it is a coboundary, which is what makes {forward}`TauCeti.ContCohomology.explicitCor1_comp_res1`
true on classes. -/
theorem cochainsCor1_res {c : G → M} (hc : groupCohomology.IsCocycle₁ c) :
    cochainsCor1 G M U t ht (fun x : U => c (x : G)) =
      U.index • c + d0 G M (∑ u : G ⧸ U, c (t u)) := by
  ext γ
  have key (u : G ⧸ U) : t u • c (lWord U t u γ) = γ • c (t (γ⁻¹ • u)) - c (t u) + c γ := by
    simpa only [smul_inv_smul] using smul_apply_lWord_of_isCocycle₁ G M U t hc γ (γ⁻¹ • u)
  simp only [cochainsCor1_apply, Pi.add_apply, Pi.smul_apply, d0_apply]
  rw [Finset.sum_congr rfl fun u _ => key u, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, sum_translate G U (fun u => c (t u)) γ⁻¹, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← U.index_eq_card]
  abel

end DegreeOneCochain

section DegreeOne

/-! ### Corestriction on $`H^1`

Openness of $`U` makes every corestriction cochain continuous, so the cochain layer above descends
to $`H^1 = Z^1/B^1`. -/

section Continuity

variable [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul G M]
  (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
  (hU : IsOpen (U : Set G))

include hU

omit [U.FiniteIndex] [ContinuousAdd M] in
/-- The Shapiro $`1`-cochain of a continuous cochain along an open subgroup {lean}`U` is continuous.
-/
theorem continuous_shapiroCochain1 {f : U → M} (hf : Continuous f) :
    Continuous (shapiroCochain1 G M U t ht f) :=
  continuous_pi fun u => (continuous_const_smul (t u)).comp <|
    hf.comp ((continuous_lWord U t hU u).subtype_mk _)

/-- The corestriction of a continuous cochain along an _open_ subgroup is continuous. Continuity of
the transversal {lean}`t` is not required: {name}`TauCeti.continuous_lWord` needs only openness of
{lean}`U`. -/
theorem continuous_cochainsCor1 {f : U → M} (hf : Continuous f) :
    Continuous (cochainsCor1 G M U t ht f) := by
  rw [funext fun γ => (sum_shapiroCochain1_eq_cochainsCor1 G M U t ht f γ).symm]
  exact continuous_finsetSum _ fun u _ =>
    (continuous_apply u).comp (continuous_shapiroCochain1 G M U t ht hU hf)

end Continuity

section Cocycles

variable [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul G M]
  (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
  (hU : IsOpen (U : Set G))

include hU

/-- The degree-one corestriction cochain preserves continuous $`1`-cocycles. -/
theorem cochainsCor1_mem_Z1 {f : U → M} (hf : f ∈ Z1 U M) :
    cochainsCor1 G M U t ht f ∈ Z1 G M :=
  mem_Z1_iff.2 ⟨continuous_cochainsCor1 G M U t ht hU (mem_Z1_iff.1 hf).1,
    cochainsCor1_isCocycle₁ G M U t ht (mem_Z1_iff.1 hf).2⟩

/-- *Corestriction in degree one for a variable transversal, on continuous cocycles.* -/
noncomputable def cocyclesCor1 : Z1 U M →+ Z1 G M :=
  AddMonoidHom.codRestrict ((cochainsCor1 G M U t ht).domRestrict (Z1 U M)) (Z1 G M)
    fun f => cochainsCor1_mem_Z1 G M U t ht hU f.property

/-- The underlying cochain of the corestriction of a continuous cocycle. -/
@[simp]
theorem coe_cocyclesCor1 (f : Z1 U M) :
    (cocyclesCor1 G M U t ht hU f : G → M) = cochainsCor1 G M U t ht f := (rfl)

end Cocycles

variable [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
  (hU : IsOpen (U : Set G))

include hU

/-- *Corestriction in degree one for a variable transversal.* -/
noncomputable def explicitCor1Transversal : H1 U M →+ H1 G M :=
  QuotientAddGroup.map ((B1 U M).addSubgroupOf (Z1 U M)) ((B1 G M).addSubgroupOf (Z1 G M))
    (cocyclesCor1 G M U t ht hU) fun _ hc => cochainsCor1_mem_B1 G M U t ht hc

/-- Degree-one corestriction sends the class of a continuous $`1`-cocycle to the class of its
corestriction cochain. -/
@[simp]
theorem explicitCor1Transversal_mk (f : Z1 U M) :
    explicitCor1Transversal G M U t ht hU (f : H1 U M) =
      (cocyclesCor1 G M U t ht hU f : H1 G M) :=
  QuotientAddGroup.map_mk _ _ _ _ f

/-- *Independence of the transversal in degree one.* Two transversals give the same map on
$`H^1(U, M)`, because by {name}`TauCeti.ContCohomology.cochainsCor1_changeTransversal` their
corestriction cochains differ by a $`1`-coboundary. -/
theorem explicitCor1_changeTransversal (t' : G ⧸ U → G)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) :
    explicitCor1Transversal G M U t ht hU = explicitCor1Transversal G M U t' ht' hU := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [explicitCor1Transversal_mk, explicitCor1Transversal_mk, H1pi_eq_iff,
      coe_cocyclesCor1, coe_cocyclesCor1,
      cochainsCor1_changeTransversal G M U t ht t' ht' (mem_Z1_iff.1 f.property).2,
      sub_add_eq_sub_sub, sub_self, zero_sub]
    exact neg_mem (d0_mem_B1 _)

/-- *Corestriction in degree one*, at the canonical transversal {name}`Quotient.out`. -/
noncomputable def explicitCor1 : H1 U M →+ H1 G M :=
  explicitCor1Transversal G M U Quotient.out Quotient.out_eq hU

/-- The canonical degree-one corestriction can be computed using any transversal. -/
theorem explicitCor1_eq_transversal :
    explicitCor1 G M U hU = explicitCor1Transversal G M U t ht hU :=
  explicitCor1_changeTransversal G M U Quotient.out Quotient.out_eq hU t ht

/-- Canonical degree-one corestriction sends the class of a continuous $`1`-cocycle to the class of
its corestriction cochain over {name}`Quotient.out`. -/
@[simp]
theorem explicitCor1_mk (f : Z1 U M) :
    explicitCor1 G M U hU (f : H1 U M) =
      (cocyclesCor1 G M U Quotient.out Quotient.out_eq hU f : H1 G M) :=
  explicitCor1Transversal_mk G M U Quotient.out Quotient.out_eq hU f

/-- *$`\operatorname{cor}^1_t \circ \operatorname{res}^1 = (G : U) \cdot \operatorname{id}`* on
$`H^1(G, M)`, for a variable transversal. On cochains the two sides differ by the coboundary
recorded in {name}`TauCeti.ContCohomology.cochainsCor1_res`. -/
theorem explicitCor1Transversal_comp_res1 (x : H1 G M) :
    explicitCor1Transversal G M U t ht hU (explicitRes1 G M U x) = U.index • x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hns : ((U.index • c : Z1 G M) : H1 G M) = U.index • (c : H1 G M) :=
      map_nsmul (H1pi G M) U.index c
    -- Restriction is evaluation of the cochain at the inclusion, by `cocyclesMap1_apply`; the
    -- identity coefficient map and the inclusion contribute nothing.
    have hres : ((cocyclesMap1 G M U M (ContinuousMonoidHom.subgroupSubtype U)
        (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) c : Z1 U M) : U → M) =
          fun x : U => (c : G → M) (x : G) :=
      funext fun x => cocyclesMap1_apply G M U M (ContinuousMonoidHom.subgroupSubtype U)
        (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) c x
    rw [explicitRes1_mk, explicitCor1Transversal_mk, ← hns, H1pi_eq_iff,
      coe_cocyclesCor1, hres, cochainsCor1_res G M U t ht (mem_Z1_iff.1 c.property).2]
    have hcoe : ((U.index • c : Z1 G M) : G → M) = U.index • (c : G → M) := by
      simp
    rw [hcoe, add_sub_cancel_left]
    exact d0_mem_B1 _

/-- *$`\operatorname{cor}^1 \circ \operatorname{res}^1 = (G : U) \cdot \operatorname{id}`* on
$`H^1(G, M)`. -/
theorem explicitCor1_comp_res1 (x : H1 G M) :
    explicitCor1 G M U hU (explicitRes1 G M U x) = U.index • x :=
  explicitCor1Transversal_comp_res1 G M U Quotient.out Quotient.out_eq hU x

/-- *Degree-one corestriction is natural in the coefficients*: for a continuous
{lean}`G`-equivariant {lean}`f : M →+ N`, applying {lean}`f` on $`H^1(U, -)` and then corestricting
agrees with corestricting and then applying {lean}`f`. On cochains this is
{name}`TauCeti.ContCohomology.map_cochainsCor1`. -/
theorem explicitCor1_explicitMap1_id {N : Type w} [AddCommGroup N] [DistribMulAction G N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul G N]
    (f : M →+ N) (hf : Continuous f) (hequiv : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (x : H1 U M) :
    explicitCor1 G N U hU
        (explicitMap1 U M U N (ContinuousMonoidHom.id U) f hf
          (fun u m => by simpa [Subgroup.smul_def] using hequiv u m) x) =
      explicitMap1 G M G N (ContinuousMonoidHom.id G) f hf (fun g m => by simpa using hequiv g m)
        (explicitCor1 G M U hU x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitMap1_mk, explicitCor1_mk, explicitCor1_mk, explicitMap1_mk]
    refine congrArg (fun z : Z1 G N => (z : H1 G N)) (Subtype.ext (funext fun γ => ?_))
    rw [coe_cocyclesCor1, coe_cocyclesMap1, cocyclesMap1_apply, coe_cocyclesCor1,
      map_cochainsCor1 G M U _ _ f hequiv]
    simp

end DegreeOne

section DegreeTwoCochain

/-! ### The degree-two corestriction cochain

As in degree one, nothing in this section needs a topology: the $`2`-cocycle law for
$`\operatorname{cor}^2_t`, the comparison of two transversals and the correction term of
$`\operatorname{cor}^2 \circ \operatorname{res}^2` are all identities of plain cochains. Continuity
enters only in the next section, where the cochain is pushed to $`H^2`. -/

variable (t : G ⧸ U → G)
  (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)

/-- *The degree-two corestriction cochain* for a transversal {lean}`t`,
$`(\operatorname{cor}^2_t f)(\gamma, \eta) = \sum_{u : G / U} t(u) \cdot f(\ell^t_u(\gamma), \ell^t_{\gamma^{-1} \cdot u}(\eta))`.

Both transversal words lie in {lean}`U` by {name}`TauCeti.lWord_mem`. The coset index of the
_second_ one is translated by $`\gamma^{-1}`, exactly as in the transversal cocycle law
{name}`TauCeti.lWord_mul_lWord`; that translation is what makes the sum a $`2`-cocycle. -/
noncomputable def cochainsCor2 : (U × U → M) →+ (G × G → M) where
  toFun f q := ∑ u : G ⧸ U, t u • f (⟨lWord U t u q.1, lWord_mem U t ht u q.1⟩,
    ⟨lWord U t (q.1⁻¹ • u) q.2, lWord_mem U t ht (q.1⁻¹ • u) q.2⟩)
  map_zero' := by ext q; simp
  map_add' f g := by ext q; simp [smul_add, Finset.sum_add_distrib]

/-- The defining formula for the degree-two corestriction cochain. -/
@[simp]
theorem cochainsCor2_apply (f : U × U → M) (γ η : G) :
    cochainsCor2 G M U t ht f (γ, η) =
      ∑ u : G ⧸ U, t u • f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
        ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩) := (rfl)

/-- For a trivial coefficient action the representative factor $`t u \cdot` disappears, and the
degree-two corestriction is the plain sum of the values of the cochain on the transversal words. -/
theorem cochainsCor2_apply_of_smul_eq_self (htriv : ∀ (g : G) (m : M), g • m = m)
    (f : U × U → M) (γ η : G) :
    cochainsCor2 G M U t ht f (γ, η) =
      ∑ u : G ⧸ U, f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
        ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩) := by
  simp [htriv]

/-- Naturality of the degree-two corestriction cochain in an equivariant coefficient
homomorphism. -/
theorem map_cochainsCor2 {N : Type w} [AddCommGroup N] [DistribMulAction G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (f : U × U → M) (γ η : G) :
    φ (cochainsCor2 G M U t ht f (γ, η)) =
      cochainsCor2 G N U t ht (fun q => φ (f q)) (γ, η) := by
  simp [map_sum, hφ]

/-- *The corestriction of a $`2`-cocycle is a $`2`-cocycle.* The three arguments to which the
{lean}`U`-cocycle law of {lean}`f` is applied are $`\mathcal{l}^t_u(\gamma)`,
$`\mathcal{l}^t_{\gamma^{-1} \cdot u}(\eta)` and $`\ell^t_{(\gamma\eta)^{-1} \cdot u}(\zeta)`; their
two consecutive products are $`\ell^t_u(\gamma\eta)` and $`\ell^t_{\gamma^{-1} \cdot u}(\eta\zeta)`
by {name}`TauCeti.lWord_mul_lWord`, which is what matches the four terms of the law with the four
corestriction sums. The leading $`\gamma \cdot` comes, as in degree one, from
{name}`TauCeti.transversal_mul_lWord` together with a translation of the summation index. -/
theorem cochainsCor2_isCocycle₂ {f : U × U → M} (hf : groupCohomology.IsCocycle₂ f) :
    groupCohomology.IsCocycle₂ (cochainsCor2 G M U t ht f) := by
  intro γ η ζ
  have key : ∀ u : G ⧸ U,
      t u • f (⟨lWord U t u (γ * η), lWord_mem U t ht u (γ * η)⟩,
          ⟨lWord U t ((γ * η)⁻¹ • u) ζ, lWord_mem U t ht ((γ * η)⁻¹ • u) ζ⟩) +
        t u • f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
          ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩) =
      γ • (t (γ⁻¹ • u) • f (⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩,
          ⟨lWord U t (η⁻¹ • γ⁻¹ • u) ζ, lWord_mem U t ht (η⁻¹ • γ⁻¹ • u) ζ⟩)) +
        t u • f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
          ⟨lWord U t (γ⁻¹ • u) (η * ζ), lWord_mem U t ht (γ⁻¹ • u) (η * ζ)⟩) := by
    intro u
    have hab := mk_lWord_mul_mk_lWord U t ht u γ η
    have hbc := mk_lWord_mul_mk_lWord U t ht (γ⁻¹ • u) η ζ
    have hcc : (⟨lWord U t ((γ * η)⁻¹ • u) ζ, lWord_mem U t ht ((γ * η)⁻¹ • u) ζ⟩ : U) =
        ⟨lWord U t (η⁻¹ • γ⁻¹ • u) ζ, lWord_mem U t ht (η⁻¹ • γ⁻¹ • u) ζ⟩ :=
      Subtype.ext (by rw [mul_inv_rev, mul_smul])
    rw [hcc, ← hab, ← hbc, ← smul_add, hf, smul_add, Subgroup.mk_smul, smul_smul,
      transversal_mul_lWord, mul_smul]
  simp only [cochainsCor2_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ => key u, Finset.sum_add_distrib,
    ← Finset.smul_sum,
    sum_translate G U (fun u : G ⧸ U => t u • f (⟨lWord U t u η, lWord_mem U t ht u η⟩,
      ⟨lWord U t (η⁻¹ • u) ζ, lWord_mem U t ht (η⁻¹ • u) ζ⟩)) γ⁻¹]

/-- *Corestriction commutes with the degree-one differential*: the degree-two corestriction of
$`d^1 c` is $`d^1` of the degree-one corestriction of {lean}`c`. -/
theorem cochainsCor2_d1 (c : U → M) :
    cochainsCor2 G M U t ht (d1 U M c) = d1 G M (cochainsCor1 G M U t ht c) := by
  ext q
  obtain ⟨γ, η⟩ := q
  have key : ∀ u : G ⧸ U,
      t u • d1 U M c (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
          ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩) =
        γ • (t (γ⁻¹ • u) • c ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩) -
            t u • c ⟨lWord U t u (γ * η), lWord_mem U t ht u (γ * η)⟩ +
          t u • c ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ := by
    intro u
    have hab := mk_lWord_mul_mk_lWord U t ht u γ η
    rw [d1_apply, hab, smul_add, smul_sub, Subgroup.mk_smul, smul_smul,
      transversal_mul_lWord, mul_smul]
  rw [d1_apply]
  simp only [cochainsCor2_apply, cochainsCor1_apply]
  rw [Finset.sum_congr rfl fun u _ => key u, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum,
    sum_translate G U
      (fun u : G ⧸ U => t u • c ⟨lWord U t u η, lWord_mem U t ht u η⟩) γ⁻¹]

omit [U.FiniteIndex] in
/-- The summand identity behind {forward}`cochainsCor2_changeTransversal`. For a $`2`-cocycle
{lean}`f` on {lean}`U`, with $`D v \in U` the transversal difference $`t(v)^{-1} t'(v)`, the
{lean}`t'`-summand at {lean}`u` is the {lean}`t`-summand plus the {lean}`u`-summand of $`d^1` of the
correction cochain
$`\gamma \mapsto \sum_v t(v) \cdot (f(D(v), \ell^{t'}_v(\gamma)) - f(\ell^t_v(\gamma), D(\gamma^{-1} \cdot v)))`,
before reindexing.
-/
private theorem cochainsCor2_changeTransversal_summand (t' : G ⧸ U → G)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) (D : G ⧸ U → U)
    (hD : ∀ v, (D v : G) = transversalDiff U t t' v) {f : U × U → M}
    (hf : groupCohomology.IsCocycle₂ f) (γ η : G) (u : G ⧸ U) :
    t' u • f (⟨lWord U t' u γ, lWord_mem U t' ht' u γ⟩,
        ⟨lWord U t' (γ⁻¹ • u) η, lWord_mem U t' ht' (γ⁻¹ • u) η⟩) =
      γ • (t (γ⁻¹ • u) •
            (f (D (γ⁻¹ • u), ⟨lWord U t' (γ⁻¹ • u) η, lWord_mem U t' ht' (γ⁻¹ • u) η⟩) -
              f (⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩,
                D (η⁻¹ • γ⁻¹ • u)))) -
          t u • (f (D u, ⟨lWord U t' u (γ * η), lWord_mem U t' ht' u (γ * η)⟩) -
            f (⟨lWord U t u (γ * η), lWord_mem U t ht u (γ * η)⟩, D ((γ * η)⁻¹ • u))) +
          t u • (f (D u, ⟨lWord U t' u γ, lWord_mem U t' ht' u γ⟩) -
            f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩, D (γ⁻¹ • u))) +
        t u • f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
          ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩) := by
  -- Three applications of the `2`-cocycle law of `f`
  -- (`TauCeti.groupCohomology.smul_map_eq_of_isCocycle₂_of_mul_eq_mul`), matched along identities
  -- between words: the transversal difference intertwines the two families of words,
  -- `D v * ℓᵗ'_v(g) = ℓᵗ_v(g) * D (g⁻¹ • v)`, and each family multiplies.
  have hD' : ∀ v g, D v * ⟨lWord U t' v g, lWord_mem U t' ht' v g⟩ =
      ⟨lWord U t v g, lWord_mem U t ht v g⟩ * D (g⁻¹ • v) := fun v g => Subtype.ext <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hD, hD]
    exact transversalDiff_mul_lWord U t t' v g
  rw [← transversal_mul_transversalDiff U t t' u, ← hD, mul_smul, ← Subgroup.smul_def,
    groupCohomology.smul_map_eq_of_isCocycle₂_of_mul_eq_mul hf (hD' u γ) (hD' (γ⁻¹ • u) η),
    mk_lWord_mul_mk_lWord U t' ht' u γ η,
    mk_lWord_mul_mk_lWord U t ht u γ η, mul_inv_rev]
  simp only [smul_add, smul_sub, Subgroup.mk_smul, smul_smul, transversal_mul_lWord]
  abel

/-- *Change of transversal in degree two, as an explicit coboundary.* Two transversals give
degree-two corestriction cochains differing by $`d^1` of the $`1`-cochain

```
γ ↦ ∑ u, t u • (f (d_u, ℓᵗ'_u γ) - f (ℓᵗ_u γ, d_{γ⁻¹ • u})),
```

built from the transversal difference {name}`TauCeti.transversalDiff`. As in degree one the two
cochains need not agree; their classes in $`H^2(G, M)` agree. -/
theorem cochainsCor2_changeTransversal (t' : G ⧸ U → G)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u)
    {f : U × U → M} (hf : groupCohomology.IsCocycle₂ f) :
    cochainsCor2 G M U t' ht' f = cochainsCor2 G M U t ht f +
      d1 G M (fun γ => ∑ u : G ⧸ U, t u •
        (f (⟨transversalDiff U t t' u, transversalDiff_mem U t t' ht ht' u⟩,
            ⟨lWord U t' u γ, lWord_mem U t' ht' u γ⟩) -
          f (⟨lWord U t u γ, lWord_mem U t ht u γ⟩,
            ⟨transversalDiff U t t' (γ⁻¹ • u),
              transversalDiff_mem U t t' ht ht' (γ⁻¹ • u)⟩))) := by
  ext ⟨γ, η⟩
  set D : G ⧸ U → U := fun v => ⟨transversalDiff U t t' v, transversalDiff_mem U t t' ht ht' v⟩
  simp only [cochainsCor2_apply, Pi.add_apply, d1_apply]
  rw [Finset.sum_congr rfl fun u _ =>
      cochainsCor2_changeTransversal_summand G M U t ht t' ht' D (fun _ => rfl) hf γ η u,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_translate G U (fun v : G ⧸ U => t v •
      (f (D v, ⟨lWord U t' v η, lWord_mem U t' ht' v η⟩) -
        f (⟨lWord U t v η, lWord_mem U t ht v η⟩, D (η⁻¹ • v)))) γ⁻¹]
  abel

omit [U.FiniteIndex] in
/-- The summand identity behind {forward}`cochainsCor2_res`. For a $`2`-cocycle {lean}`c` on
{lean}`G`, the {lean}`u`-summand of $`\operatorname{cor}^2_t(\operatorname{res}(c))` at
$`(\gamma, \eta)` is {lean}`c (γ, η)` plus terms that sum, after reindexing, to $`d^1` of the
correction cochain $`\gamma \mapsto \sum_v (c(t(v), \ell^t_v(\gamma)) - c(\gamma, t(v)))`. -/
private theorem cochainsCor2_res_summand {c : G × G → M} (hc : groupCohomology.IsCocycle₂ c)
    (γ η : G) (u : G ⧸ U) :
    t u • c (lWord U t u γ, lWord U t (γ⁻¹ • u) η) =
      γ • c (t (γ⁻¹ • u), lWord U t (γ⁻¹ • u) η) - γ • c (η, t (η⁻¹ • γ⁻¹ • u)) +
            c (γ * η, t ((γ * η)⁻¹ • u)) - c (t u, lWord U t u (γ * η)) +
          c (t u, lWord U t u γ) - c (γ, t (γ⁻¹ • u)) + c (γ, η) := by
  -- Three applications of the `G`-cocycle law of `c`, along the factorizations
  -- `t u * ℓᵗ_u(γ) = γ * t (γ⁻¹ • u)` and `t v * ℓᵗ_v(η) = η * t (η⁻¹ • v)`.
  rw [groupCohomology.smul_map_eq_of_isCocycle₂_of_mul_eq_mul hc (transversal_mul_lWord U t u γ)
    (transversal_mul_lWord U t (γ⁻¹ • u) η), lWord_mul_lWord, mul_inv_rev, mul_smul]
  abel

/-- *$`\operatorname{cor}^2_t \circ \operatorname{res}^2` on cochains*, with its correction term:
for a $`2`-cocycle {lean}`c` on {lean}`G`,
$`\operatorname{cor}^2_t(\operatorname{res}(c)) = (G : U) \cdot c + d^1(k)` with
$`k(\gamma) = \sum_u (c(t(u), \ell^t_u(\gamma)) - c(\gamma, t(u)))`. The correction term is a
coboundary, which is what makes {forward}`TauCeti.ContCohomology.explicitCor2_comp_res2` true on
classes. -/
theorem cochainsCor2_res {c : G × G → M} (hc : groupCohomology.IsCocycle₂ c) :
    cochainsCor2 G M U t ht (fun q : U × U => c ((q.1 : G), (q.2 : G))) =
      U.index • c + d1 G M (fun γ => ∑ u : G ⧸ U, (c (t u, lWord U t u γ) - c (γ, t u))) := by
  ext ⟨γ, η⟩
  simp only [cochainsCor2_apply, Pi.add_apply, Pi.smul_apply, d1_apply]
  rw [Finset.sum_congr rfl fun u _ => cochainsCor2_res_summand G M U t hc γ η u]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub,
    Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← U.index_eq_card,
    sum_translate G U (fun v : G ⧸ U => c (t v, lWord U t v η)) γ⁻¹,
    sum_translate G U (fun v : G ⧸ U => c (η, t (η⁻¹ • v))) γ⁻¹,
    sum_translate G U (fun v : G ⧸ U => c (η, t v)) η⁻¹,
    sum_translate G U (fun v : G ⧸ U => c (γ * η, t v)) (γ * η)⁻¹,
    sum_translate G U (fun v : G ⧸ U => c (γ, t v)) γ⁻¹]
  abel

end DegreeTwoCochain

section DegreeTwo

/-! ### Corestriction on $`H^2`

Openness of $`U` makes every degree-two corestriction cochain continuous — through
{name}`TauCeti.continuous_lWord` and {name}`TauCeti.continuous_lWord_inv_smul`, one for each of the
two transversal words — so the cochain layer above descends to $`H^2 = Z^2/B^2`.

The cochain and cocycle maps need only separately continuous multiplication on $`G` and continuity
of each fixed scalar action on $`M`. Passing to $`H^2` additionally needs jointly continuous
multiplication on $`G` and a jointly continuous action, so that coboundaries are continuous.
Continuity of inversion is unnecessary. -/

section Continuity

variable [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul G M]
  (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
  (hU : IsOpen (U : Set G))

include hU

/-- The degree-two corestriction of a continuous cochain along an _open_ subgroup is continuous.
As in degree one, no continuity is required of the transversal {lean}`t`. -/
theorem continuous_cochainsCor2 {f : U × U → M} (hf : Continuous f) :
    Continuous (cochainsCor2 G M U t ht f) := by
  -- Put the cochain in the pointwise-sum form `continuous_finsetSum` expects.
  have h : cochainsCor2 G M U t ht f = fun q : G × G =>
      ∑ u : G ⧸ U, t u • f (⟨lWord U t u q.1, lWord_mem U t ht u q.1⟩,
        ⟨lWord U t (q.1⁻¹ • u) q.2, lWord_mem U t ht (q.1⁻¹ • u) q.2⟩) :=
    funext fun q => cochainsCor2_apply G M U t ht f q.1 q.2
  rw [h]
  refine continuous_finsetSum _ fun u _ => Continuous.const_smul ?_ (t u)
  exact hf.comp ((((continuous_lWord U t hU u).comp continuous_fst).subtype_mk _).prodMk
    ((continuous_lWord_inv_smul U t hU u).subtype_mk _))

end Continuity

section Cocycles

variable [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul G M]
  (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
  (hU : IsOpen (U : Set G))

include hU

/-- The degree-two corestriction cochain preserves continuous $`2`-cocycles. -/
theorem cochainsCor2_mem_Z2 {f : U × U → M} (hf : f ∈ Z2 U M) :
    cochainsCor2 G M U t ht f ∈ Z2 G M :=
  mem_Z2_iff.2 ⟨continuous_cochainsCor2 G M U t ht hU (mem_Z2_iff.1 hf).1,
    cochainsCor2_isCocycle₂ G M U t ht (mem_Z2_iff.1 hf).2⟩

/-- The degree-two corestriction cochain preserves $`2`-coboundaries: by
{name}`TauCeti.ContCohomology.cochainsCor2_d1` it sends $`d^1 c` to $`d^1` of the degree-one
corestriction of $`c`, which is continuous because {lean}`U` is open. -/
theorem cochainsCor2_mem_B2 {f : U × U → M} (hf : f ∈ B2 U M) :
    cochainsCor2 G M U t ht f ∈ B2 G M := by
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hf
  rw [cochainsCor2_d1]
  exact mem_B2_iff.2 ⟨_, continuous_cochainsCor1 G M U t ht hU hc, rfl⟩

/-- *Corestriction in degree two for a variable transversal, on continuous cocycles.* -/
noncomputable def cocyclesCor2 : Z2 U M →+ Z2 G M :=
  AddMonoidHom.codRestrict ((cochainsCor2 G M U t ht).domRestrict (Z2 U M)) (Z2 G M)
    fun f => cochainsCor2_mem_Z2 G M U t ht hU f.property

/-- The underlying cochain of the corestriction of a continuous $`2`-cocycle. -/
@[simp]
theorem coe_cocyclesCor2 (f : Z2 U M) :
    (cocyclesCor2 G M U t ht hU f : G × G → M) = cochainsCor2 G M U t ht f := (rfl)

end Cocycles

variable [TopologicalSpace G] [ContinuousMul G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
  (hU : IsOpen (U : Set G))

include hU

/-- *Corestriction in degree two for a variable transversal.* -/
noncomputable def explicitCor2Transversal : H2 U M →+ H2 G M :=
  QuotientAddGroup.map ((B2 U M).addSubgroupOf (Z2 U M)) ((B2 G M).addSubgroupOf (Z2 G M))
    (cocyclesCor2 G M U t ht hU) fun _ hc => cochainsCor2_mem_B2 G M U t ht hU hc

/-- Degree-two corestriction sends the class of a continuous $`2`-cocycle to the class of its
corestriction cochain. -/
@[simp]
theorem explicitCor2Transversal_mk (f : Z2 U M) :
    explicitCor2Transversal G M U t ht hU (f : H2 U M) =
      (cocyclesCor2 G M U t ht hU f : H2 G M) :=
  QuotientAddGroup.map_mk _ _ _ _ f

/-- *Independence of the transversal in degree two.* Two transversals give the same map on
$`H^2(U, M)`, because by {name}`TauCeti.ContCohomology.cochainsCor2_changeTransversal` their
corestriction cochains differ by a $`2`-coboundary. -/
theorem explicitCor2_changeTransversal (t' : G ⧸ U → G)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) :
    explicitCor2Transversal G M U t ht hU = explicitCor2Transversal G M U t' ht' hU := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [explicitCor2Transversal_mk, explicitCor2Transversal_mk, H2pi_eq_iff,
      coe_cocyclesCor2, coe_cocyclesCor2,
      cochainsCor2_changeTransversal G M U t ht t' ht' (mem_Z2_iff.1 f.property).2,
      sub_add_eq_sub_sub, sub_self, zero_sub]
    have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
    refine neg_mem (mem_B2_iff.2 ⟨_, ?_, rfl⟩)
    refine continuous_finsetSum _ fun u _ => Continuous.const_smul ?_ (t u)
    have hdiff : Continuous fun γ : G => transversalDiff U t t' (γ⁻¹ • u) :=
      continuous_of_discreteTopology.comp (U.continuous_inv_smul_const u)
    exact ((mem_Z2_iff.1 f.property).1.comp
        (continuous_const.prodMk ((continuous_lWord U t' hU u).subtype_mk _))).sub
      ((mem_Z2_iff.1 f.property).1.comp
        (((continuous_lWord U t hU u).subtype_mk _).prodMk (hdiff.subtype_mk _)))

/-- *Corestriction in degree two*, at the canonical transversal {name}`Quotient.out`. -/
noncomputable def explicitCor2 : H2 U M →+ H2 G M :=
  explicitCor2Transversal G M U Quotient.out Quotient.out_eq hU

/-- The canonical degree-two corestriction can be computed using any transversal. -/
theorem explicitCor2_eq_transversal :
    explicitCor2 G M U hU = explicitCor2Transversal G M U t ht hU :=
  explicitCor2_changeTransversal G M U Quotient.out Quotient.out_eq hU t ht

/-- Canonical degree-two corestriction sends the class of a continuous $`2`-cocycle to the class of
its corestriction cochain over {name}`Quotient.out`. -/
@[simp]
theorem explicitCor2_mk (f : Z2 U M) :
    explicitCor2 G M U hU (f : H2 U M) =
      (cocyclesCor2 G M U Quotient.out Quotient.out_eq hU f : H2 G M) :=
  explicitCor2Transversal_mk G M U Quotient.out Quotient.out_eq hU f

/-- *$`\operatorname{cor}^2_t \circ \operatorname{res}^2 = (G : U) \cdot \operatorname{id}`* on
$`H^2(G, M)`, for a variable transversal. On cochains the two sides differ by the coboundary
recorded in {name}`TauCeti.ContCohomology.cochainsCor2_res`. -/
theorem explicitCor2Transversal_comp_res2 (x : H2 G M) :
    explicitCor2Transversal G M U t ht hU (explicitRes2 G M U x) = U.index • x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hns : ((U.index • c : Z2 G M) : H2 G M) = U.index • (c : H2 G M) :=
      map_nsmul (H2pi G M) U.index c
    -- Restriction is evaluation of the cochain at the inclusion, by `cocyclesMap2_apply`; the
    -- identity coefficient map and the inclusion contribute nothing.
    have hres : ((cocyclesMap2 G M U M (ContinuousMonoidHom.subgroupSubtype U)
        (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) c : Z2 U M) : U × U → M) =
          fun q : U × U => (c : G × G → M) ((q.1 : G), (q.2 : G)) :=
      funext fun q => cocyclesMap2_apply G M U M (ContinuousMonoidHom.subgroupSubtype U)
        (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) c q.1 q.2
    rw [explicitRes2_mk, explicitCor2Transversal_mk, ← hns, H2pi_eq_iff,
      coe_cocyclesCor2, hres, cochainsCor2_res G M U t ht (mem_Z2_iff.1 c.property).2]
    have hcoe : ((U.index • c : Z2 G M) : G × G → M) = U.index • (c : G × G → M) := by
      simp
    rw [hcoe, add_sub_cancel_left]
    refine mem_B2_iff.2 ⟨_, ?_, rfl⟩
    refine continuous_finsetSum _ fun u _ => ?_
    exact ((mem_Z2_iff.1 c.property).1.comp
        (continuous_const.prodMk (continuous_lWord U t hU u))).sub
      ((mem_Z2_iff.1 c.property).1.comp (continuous_id.prodMk continuous_const))

/-- *$`\operatorname{cor}^2 \circ \operatorname{res}^2 = (G : U) \cdot \operatorname{id}`* on
$`H^2(G, M)`. -/
theorem explicitCor2_comp_res2 (x : H2 G M) :
    explicitCor2 G M U hU (explicitRes2 G M U x) = U.index • x :=
  explicitCor2Transversal_comp_res2 G M U Quotient.out Quotient.out_eq hU x

end DegreeTwo

end TauCeti.ContCohomology
