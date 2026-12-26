/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Heisenberg cochains: continuous primitives of a cup product

Let $`G` be a topological group, let $`M`, $`A` and $`P` be topological $`G`-modules with an
equivariant pairing $`\mu`, an additive map from $`M` to the additive maps from $`A` to $`P`, and
let $`a` and $`b` be continuous $`1`-cocycles with values in $`M` and $`A`. A *Heisenberg cochain*
for $`(a, b)` is a continuous $`h : G \to P` with

```
h (g * g') = h g + g • h g' + μ (a g) (g • b g'),
```

that is, a continuous $`1`-cochain whose coboundary is $`-(a \smile b)`, for the explicit $`(1,1)`
cup product $`(a \smile b)(g, g') = \mu(a(g), g \cdot b(g'))`. For trivial actions and $`\mu` the
multiplication of $`\mathbb{F}_p`, the triple $`(a, b, h)` is a homomorphism from $`G` to the
Heisenberg group of unipotent upper triangular $`3 \times 3` matrices over $`\mathbb{F}_p`, with
$`a` and $`b` on the superdiagonal and $`h` in the corner, which is where the name comes from. Such
a cochain exists exactly when the cup product $`a \smile b` vanishes in $`H^2(G, P)`
({forward}`TauCeti.ContCohomology.explicitCup11_eq_zero_iff`), in particular whenever
$`H^2(G, P) = 0`, for instance for a free pro-$`p` group and $`\mathbb{F}_p`-coefficients.

The values of $`h` on commutators and on powers are recorded for trivial actions,
$`h([g, g']) = \mu(a(g), b(g')) - \mu(a(g'), b(g))` and
$`h(g^n) = n \cdot h(g) + \binom{n}{2} \cdot \mu(a(g), b(g))`. Together with the transgression
formula of
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Transgression`, these
are what evaluates the cup product on a relator of a minimal presentation written as a product of
$`p`-th powers and commutators of the generators, as in Labute's Proposition 3.

## Main definitions

* {forward}`TauCeti.ContCohomology.IsHeisenbergCochain`: $`h` is a Heisenberg cochain for $`(a, b)`
  and $`\mu`.

## Main results

* {forward}`TauCeti.ContCohomology.explicitCup11_eq_zero_iff`: the $`(1,1)` cup product of two
  cocycles vanishes exactly when they admit a Heisenberg cochain
  ({forward}`TauCeti.ContCohomology.IsHeisenbergCochain.of_d1_eq` and
  {forward}`TauCeti.ContCohomology.IsHeisenbergCochain.d1_neg` are the two directions on cochains),
  and {forward}`TauCeti.ContCohomology.exists_isHeisenbergCochain_of_subsingleton_H2`: it exists
  when $`H^2(G, P) = 0`.
* {forward}`TauCeti.ContCohomology.IsHeisenbergCochain.apply_conj`: the conjugation formula
  $`g \cdot h(g^{-1} \cdot n \cdot g) = h(n) + n \cdot h(g) - h(g)` for $`n` in a normal subgroup on
  which $`a` and $`b` vanish.
* {forward}`TauCeti.ContCohomology.IsHeisenbergCochain.apply_commutatorElement_of_smul_eq_self`,
  {forward}`TauCeti.ContCohomology.IsHeisenbergCochain.apply_pow_of_smul_eq_self`: the values of a
  Heisenberg cochain on commutators and on powers, for trivial actions.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §1.4
  and Proposition 3.
* W. G. Dwyer, _Homology, Massey products and maps between groups_, J. Pure Appl. Algebra 6
  (1975), 177–190, for the lifting of a pair of characters with vanishing cup product to the
  Heisenberg group.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter III,
  §9.
-/

public section

namespace TauCeti.ContCohomology

open scoped commutatorElement

universe uG uM uA uP

section Cochain

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [DistribMulAction G P]
  (μ : M →+ A →+ P)

/-- A *Heisenberg cochain* for the continuous $`1`-cocycles $`a : G \to M` and $`b : G \to A` and
the pairing {lean}`μ : M →+ A →+ P`: a continuous $`h : G \to P` with
$`h(g \cdot g') = h(g) + g \cdot h(g') + \mu(a(g), g \cdot b(g'))`. Equivalently, the coboundary of
$`-h` is the explicit $`(1,1)` cup product $`(a \smile b)(g, g') = \mu(a(g), g \cdot b(g'))`
({forward}`TauCeti.ContCohomology.IsHeisenbergCochain.d1_neg`); for trivial actions, $`(a, b, h)` is
a homomorphism to the Heisenberg group with {lean}`a` and {lean}`b` on the superdiagonal and
{lean}`h` in the corner.
-/
structure IsHeisenbergCochain (a : Z1 G M) (b : Z1 G A) (h : G → P) : Prop where
  /-- the cochain {lean}`h` is continuous -/
  continuous : Continuous h
  /-- the Heisenberg multiplication law
  $`h(g \cdot g') = h(g) + g \cdot h(g') + \mu(a(g), g \cdot b(g'))` -/
  apply_mul : ∀ g g' : G, h (g * g') = h g + g • h g' + μ ((a : G → M) g) (g • (b : G → A) g')

namespace IsHeisenbergCochain

variable {μ} {a : Z1 G M} {b : Z1 G A}

/-- *A continuous primitive of the cup cochain gives a Heisenberg cochain*: if {lean}`f` is
continuous with $`d^1 f = ((g, g') \mapsto \mu(a(g), g \cdot b(g')))`, then $`-f` is a Heisenberg
cochain for $`(a, b)`. -/
theorem of_d1_eq [IsTopologicalAddGroup P] {f : G → P} (hf : Continuous f)
    (hd : d1 G P f = fun q : G × G => μ ((a : G → M) q.1) (q.1 • (b : G → A) q.2)) :
    IsHeisenbergCochain μ a b fun g => -f g where
  continuous := hf.neg
  apply_mul g g' := by
    have e : d1 G P f (g, g') = μ ((a : G → M) g) (g • (b : G → A) g') := congrFun hd (g, g')
    rw [d1_apply] at e
    rw [← e, smul_neg]
    abel

variable {h : G → P} (hh : IsHeisenbergCochain μ a b h)
include hh

/-- The coboundary of $`-h` is the $`(1,1)` cup cochain $`(g, g') \mapsto \mu(a(g), g \cdot b(g'))`.
-/
theorem d1_neg :
    d1 G P (fun g => -h g) = fun q : G × G => μ ((a : G → M) q.1) (q.1 • (b : G → A) q.2) := by
  funext ⟨g, g'⟩
  dsimp only
  rw [d1_apply, hh.apply_mul, smul_neg]
  abel

/-- A Heisenberg cochain vanishes at $`1`. -/
theorem apply_one : h 1 = 0 := by
  have e := hh.apply_mul 1 1
  rwa [mul_one, one_smul, one_smul, groupCohomology.map_one_of_isCocycle₁
      (mem_Z1_iff.1 b.property).2,
    map_zero, add_zero, left_eq_add] at e

variable {N : Subgroup G} [N.Normal]

/-- *Conjugation formula.* If {lean}`a` and {lean}`b` vanish on the normal subgroup {lean}`N`, then
for $`n \in N` {lean}`g • h (g⁻¹ * n * g) = h n + n • h g - h g`. -/
theorem apply_conj (haN : ∀ n : N, (a : G → M) n = 0) (hbN : ∀ n : N, (b : G → A) n = 0)
    (g : G) (n : N) : g • h (g⁻¹ * n * g) = h n + (n : G) • h g - h g := by
  have hb1 := (mem_Z1_iff.1 b.property).2
  have hmem : g⁻¹ * n * g ∈ N := by
    simpa only [inv_inv] using ‹N.Normal›.conj_mem n n.property g⁻¹
  -- `b` is constant on the coset `N * g`: writing `n * g = g * (g⁻¹ * n * g)` puts the `N`-factor
  -- second, where the cocycle law and `hbN` kill it.
  have hng : (n : G) * g = g * (g⁻¹ * n * g) := by group
  have hbng : (b : G → A) (n * g) = (b : G → A) g := by
    rw [hng, hb1, hbN ⟨_, hmem⟩, smul_zero, zero_add]
  have e1 := hh.apply_mul g⁻¹ (n * g)
  have e2 := hh.apply_mul n g
  have e3 := hh.apply_mul g⁻¹ g
  rw [inv_mul_cancel, hh.apply_one] at e3
  rw [haN n, map_zero, AddMonoidHom.zero_apply, add_zero] at e2
  rw [hbng, ← mul_assoc, e2, smul_add] at e1
  -- The cup term of `e1` is `μ (a g⁻¹) (g⁻¹ • b g)`; `h 1 = 0` (that is, `e3`) expresses it through
  -- `h g⁻¹` and `g⁻¹ • h g`.
  have e4 : μ ((a : G → M) g⁻¹) (g⁻¹ • (b : G → A) g) = -(g⁻¹ • h g) - h g⁻¹ := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
    calc μ ((a : G → M) g⁻¹) (g⁻¹ • (b : G → A) g) + h g⁻¹ + g⁻¹ • h g
        = h g⁻¹ + g⁻¹ • h g + μ ((a : G → M) g⁻¹) (g⁻¹ • (b : G → A) g) := by abel
      _ = 0 := e3.symm
  rw [e1, e4]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_inv_cancel, mul_inv_cancel_left, one_smul]
  abel

end IsHeisenbergCochain

end Cochain

section Existence

variable {G : Type uG} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P]
  {μ : M →+ A →+ P} (hμ : Continuous fun p : M × A => μ p.1 p.2)
  (hequiv : ∀ (g : G) (m : M) (x : A), μ (g • m) (g • x) = g • μ m x)
include hμ hequiv

/-- *A Heisenberg cochain exists exactly when the cup product vanishes*: the explicit $`(1,1)` cup
product of the classes of {lean}`a` and {lean}`b` is zero in $`H^2(G, P)` if and only if $`(a, b)`
admits a Heisenberg cochain. -/
theorem explicitCup11_eq_zero_iff (a : Z1 G M) (b : Z1 G A) :
    explicitCup11 G M A P μ hμ hequiv (a : H1 G M) (b : H1 G A) = 0 ↔
      ∃ h : G → P, IsHeisenbergCochain μ a b h := by
  rw [explicitCup11_mk, H2pi_eq_zero_iff, mem_B2_iff]
  constructor
  · rintro ⟨f, hf, hd⟩
    exact ⟨fun g => -f g, IsHeisenbergCochain.of_d1_eq hf hd⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun g => -h g, hh.continuous.neg, hh.d1_neg⟩

/-- *Heisenberg cochains exist when $`H^2(G, P)` vanishes*, for instance on a free pro-$`p` group
with $`\mathbb{F}_p`-coefficients. -/
theorem exists_isHeisenbergCochain_of_subsingleton_H2 [Subsingleton (H2 G P)] (a : Z1 G M)
    (b : Z1 G A) : ∃ h : G → P, IsHeisenbergCochain μ a b h :=
  (explicitCup11_eq_zero_iff hμ hequiv a b).1 (Subsingleton.elim _ _)

end Existence

section TrivialAction

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [DistribMulAction G P]
  {μ : M →+ A →+ P} {a : Z1 G M} {b : Z1 G A} {h : G → P} (hh : IsHeisenbergCochain μ a b h)
  (htrivM : ∀ (g : G) (m : M), g • m = m) (htrivA : ∀ (g : G) (x : A), g • x = x)
  (htrivP : ∀ (g : G) (x : P), g • x = x)

namespace IsHeisenbergCochain

include hh htrivA htrivP in
/-- For trivial actions the Heisenberg law reads $`h(g \cdot g') = h(g) + h(g') + \mu(a(g), b(g'))`.
-/
theorem apply_mul_of_smul_eq_self (g g' : G) :
    h (g * g') = h g + h g' + μ ((a : G → M) g) ((b : G → A) g') := by
  rw [hh.apply_mul, htrivP, htrivA]

include hh htrivA htrivP in
/-- For trivial actions, $`h(g^{-1}) = -h(g) + \mu(a(g), b(g))`. -/
theorem apply_inv_of_smul_eq_self (g : G) :
    h g⁻¹ = -h g + μ ((a : G → M) g) ((b : G → A) g) := by
  have e := hh.apply_mul_of_smul_eq_self htrivA htrivP g g⁻¹
  have hb : (b : G → A) g⁻¹ = -(b : G → A) g := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_mul_of_smul_eq_self_of_mem_Z1 b.property (htrivA g),
      mul_inv_cancel, groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 b.property).2]
  rw [mul_inv_cancel, hh.apply_one, hb, map_neg] at e
  rw [eq_neg_add_iff_add_eq, ← sub_eq_zero, sub_eq_add_neg]
  exact e.symm

include hh htrivM htrivA htrivP in
/-- *The value of a Heisenberg cochain on a commutator*, for trivial actions:
$`h([g, g']) = \mu(a(g), b(g')) - \mu(a(g'), b(g))`. This is the antisymmetric part of the cup
pairing, read on the commutator $`g \cdot g' \cdot g^{-1} \cdot g'^{-1}`. -/
theorem apply_commutatorElement_of_smul_eq_self (g g' : G) :
    h ⁅g, g'⁆ = μ ((a : G → M) g) ((b : G → A) g') - μ ((a : G → M) g') ((b : G → A) g) := by
  have ha_mul (x y : G) : (a : G → M) (x * y) = (a : G → M) x + (a : G → M) y :=
    map_mul_of_smul_eq_self_of_mem_Z1 a.property (htrivM x) y
  have hb_mul (x y : G) : (b : G → A) (x * y) = (b : G → A) x + (b : G → A) y :=
    map_mul_of_smul_eq_self_of_mem_Z1 b.property (htrivA x) y
  have ha_inv : ∀ x : G, (a : G → M) x⁻¹ = -(a : G → M) x := fun x => by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← ha_mul, mul_inv_cancel,
      groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 a.property).2]
  have hb_inv : ∀ x : G, (b : G → A) x⁻¹ = -(b : G → A) x := fun x => by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hb_mul, mul_inv_cancel,
      groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 b.property).2]
  simp only [commutatorElement_def, hh.apply_mul_of_smul_eq_self htrivA htrivP,
    hh.apply_inv_of_smul_eq_self htrivA htrivP, ha_mul, ha_inv, hb_inv, map_add, map_neg,
    AddMonoidHom.add_apply, AddMonoidHom.neg_apply]
  abel

include hh htrivA htrivP in
/-- *The value of a Heisenberg cochain on a power*, for trivial actions on {lean}`A` and {lean}`P`:
$`h(g^n) = n \cdot h(g) + \binom{n}{2} \cdot \mu(a(g), b(g))`. Besides the linear term
{lean}`n • h g`, the {lean}`n`-th power picks up the diagonal value $`\mu(a(g), b(g))` of the cup
pairing, once for each of the {lean}`n.choose 2` pairs of factors. -/
theorem apply_pow_of_smul_eq_self (g : G) (n : ℕ) :
    h (g ^ n) = n • h g + (n.choose 2) • μ ((a : G → M) g) ((b : G → A) g) := by
  have hb_pow (n : ℕ) : (b : G → A) (g ^ n) = n • (b : G → A) g :=
    map_pow_of_smul_eq_self_of_mem_Z1 b.property (htrivA g) n
  induction n with
  | zero =>
    rw [pow_zero, hh.apply_one, zero_smul, Nat.choose_zero_succ, zero_smul, add_zero]
  | succ n ih =>
    rw [pow_succ', hh.apply_mul_of_smul_eq_self htrivA htrivP, ih, hb_pow, map_nsmul,
      Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [add_nsmul, one_nsmul]
    abel

end IsHeisenbergCochain

end TrivialAction

end TauCeti.ContCohomology
