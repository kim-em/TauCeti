/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
import TauCeti.Algebra.BigOperators.Finprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Delta forms and their class sums

Let $`G` be a group with subgroups $`\Gamma` and $`K`. Let $`\Gamma` act on an additive monoid $`W`,
and let $`\chi`, a monoid homomorphism from $`K` to $`M`, be a character with values in a monoid
$`M` that acts on $`W`. A form of level $`(K, \chi)` is a function $`f : G \to W` with
$`f(\gamma g k) = \chi(k) \cdot \gamma \cdot f(g)` for $`\gamma \in \Gamma`, $`k \in K`. The *delta
form* at $`x : G` made from $`v : W` is

$`\delta_{x,v}(y) = \sum_{\gamma \in \Gamma, x^{-1} \gamma y \in K} \chi(x^{-1} \gamma y) \cdot \gamma^{-1} \cdot v`
({forward}`TauCeti.deltaForm`).

It is supported on the double coset $`\Gamma x K` ({forward}`TauCeti.deltaForm_eq_zero_of_mk_ne`).
When $`\Gamma` acts by additive maps and the actions of $`\Gamma` and $`M` commute, it is left
$`\Gamma`-equivariant ({forward}`TauCeti.deltaForm_mul_left`); when $`M` acts by additive maps and
the values of $`\chi` commute with each other (for instance when $`M` is commutative), it transforms
by $`\chi` on the right ({forward}`TauCeti.deltaForm_mul_right`). Under both sets of hypotheses it
is a form of level $`(K, \chi)`. In the application $`G` is the group of finite adelic points of a
unitary group compact at infinity, $`\Gamma` its rational points acting on a Weyl module $`W`, $`K`
a level and $`M = \mathbb{C}^x`; the stabiliser $`\Gamma_x = \Gamma \cap x K x^{-1}`
({forward_lean}`TauCeti.mackeySubgroup x K Γ`) is the group of rational points
stabilising the coset $`x K`.

The terms of $`\delta_{x,v}(y)` are indexed by $`\{\gamma \in \Gamma \mid x^{-1} \gamma y \in K\}`.
Off $`\Gamma x K` this index set is empty ({name}`DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne`); on
$`\Gamma x K` it is equinumerous with $`\Gamma_x`, so the two have the same {name}`Nat.card`
({name}`TauCeti.natCard_inv_mul_mul_mem`), and both are $`0` when they are infinite. Below,
$`\#\Gamma_x` denotes this {name}`Nat.card`; a class whose stabiliser is infinite therefore gets the
weight $`\#\Gamma_x^{-1} = 0^{-1} = 0`.

## Main results

* {forward}`TauCeti.doubleCosetClassSum_deltaForm`: for additive maps $`L(g) : W \to W'` to a
  $`\mathbb{Q}`-vector space with $`L(\gamma x k)(\chi(k) \cdot \gamma \cdot v) = L(x)(v)` for
  $`\gamma \in \Gamma`, $`k \in K`, the class sum of $`g \mapsto L g (\delta_{x,v}(g))`, in which
  the class of $`g` is weighted by $`\#\Gamma_g^{-1}` ($`0` when $`\Gamma_g` is infinite), is
  $`L(x)(v)`, provided $`\Gamma_x` is finite. Only this compatibility at the base point $`x` and the
  vector $`v` is assumed, and no action axioms or commutation of the two actions.
* {forward}`TauCeti.doubleCosetClassSum_pairing_deltaForm`: testing a form $`f` of character $`\chi`
  against delta forms of probes $`v` in their own space, through a pairing $`P` semilinear in the
  probe and $`\Gamma`-invariant on the tested pair $`(v, f(x))`: with the inverse character $`\chi'`
  ($`\sigma(\chi'(k)) \cdot \chi(k) = 1`) the class sum of $`P (\delta_{x,v}) f` is $`P(v)(f(x))`.
* {forward}`TauCeti.deltaForm_mul_mul_smul_smul`: changing the base point to $`\gamma x k` and the
  vector to $`\chi(k) \cdot \gamma \cdot v` does not change the delta form, when $`\chi(k)` commutes
  with the values of $`\chi` and the actions commute.
* {forward}`TauCeti.finsum_inv_natCard_smul_deltaForm`: pointwise reconstruction. For $`f : G \to W`
  with values in a $`\mathbb{Q}`-vector space and
  $`f(\gamma g k) = \chi(k) \cdot \gamma \cdot f(g)`, representatives $`c(q)` of the double cosets,
  and a point $`y` with $`\Gamma_y` finite,
  $`f(y) = \sum_q \#\Gamma_{c(q)}^{-1} \cdot \delta_{c(q), f(c(q))}(y)`, where classes with infinite
  stabiliser get the weight $`0`.
* {forward}`TauCeti.deltaForm_eq_natCard_smul_of_mk_eq`: one summand of the reconstruction: for such
  $`f`, $`\delta_{x, f(x)} = \#\Gamma_x \cdot f` on the double coset $`\Gamma x K` (and $`0` off
  it).
* {forward}`TauCeti.eq_finsum_deltaForm`: reconstruction as functions. If there are finitely many
  double cosets and every $`\Gamma_g` is finite,
  $`f = \sum_q \#\Gamma_{c(q)}^{-1} \cdot \delta_{c(q), f(c(q))}`, a finite sum. When the hypotheses
  of the two transformation laws hold, every summand is a form of level $`(K, \chi)`, so delta forms
  span the forms of level $`(K, \chi)`.
* {forward}`TauCeti.deltaForm_self`, {forward}`TauCeti.deltaForm_self_of_eq_bot`: at its base point,
  $`\delta_{x,v}(x) = \#\Gamma_x \cdot v` when every term
  $`\chi(x^{-1} \gamma x) \cdot \gamma^{-1} \cdot v` is $`v`, and $`\delta_{x,v}(x) = v` when
  $`\Gamma_x` is trivial and $`M` and $`\Gamma` act by monoid actions (so that $`1` acts as the
  identity).
* {forward}`TauCeti.deltaForm_apply_mul_mul_of_eq_bot`: when $`\Gamma_x` is trivial,
  $`\delta_{x,v}(\gamma x k) = \chi(k) \cdot \gamma \cdot v`, for bare scalar operations of $`M` and
  $`\Gamma`.
* {forward}`TauCeti.deltaForm_zero`, {forward}`TauCeti.deltaForm_add`,
  {forward}`TauCeti.deltaForm_smul`: for actions by additive maps the delta form is additive in the
  vector it is made from, and commutes with scalars acting by additive maps that commute with the
  actions of $`M` and $`\Gamma`.
* {forward}`TauCeti.deltaForm_eq_zero_of_infinite`: for actions by additive maps, the delta form at
  $`x` is $`0` when $`\Gamma_x` is infinite (its sums then take the junk value $`0` of
  {name}`finsum`).

## References

* B. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93.

The statements follow the route of the folder grh of https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, file
[Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean][HeckeEigenforms] (the source's lemma on the class
sum of a delta form). {forward}`TauCeti.deltaForm_apply_mul_mul_of_eq_bot` is adapted from Tau Ceti
PR #50373 by sqrt-of-2.

[HeckeEigenforms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean
-/

public section

namespace TauCeti

variable {G M W W' : Type*} [Group G] (Γ : Subgroup G) {K : Subgroup G}

/-! ### Two sums over the index sets -/

section Counting

variable {Γ}

/-- The point at which a law at {lean}`x` sees the term of index {lean}`γ` at {lean}`y`:
{lean}`((γ⁻¹ : Γ) : G) * x * (x⁻¹ * γ * y) = y`. -/
private theorem coe_inv_mul_mul_inv_mul_mul (γ : Γ) (x y : G) :
    ((γ⁻¹ : Γ) : G) * x * (x⁻¹ * γ * y) = y := by
  simp [mul_assoc]

/-- On $`\Gamma x K`, a sum of terms all equal to {lean}`c` over the $`\gamma \in \Gamma` with
$`x^{-1} \gamma y \in K` is $`\#\Gamma_x \cdot c`. No finiteness is needed: if $`\Gamma_x` is
infinite, both sides are $`0`. -/
private theorem finsum_const_eq_natCard_smul [AddCommMonoid W'] {x y : G}
    (h : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y)
    {f : {γ : Γ // x⁻¹ * γ * y ∈ K} → W'} {c : W'} (hf : ∀ γ, f γ = c) :
    ∑ᶠ γ, f γ = Nat.card (mackeySubgroup x K Γ) • c := by
  rw [finsum_congr hf, finsum_const, natCard_inv_mul_mul_mem h]

/-- On $`\Gamma x K`, a sum of terms all equal to {lean}`c` over the $`\gamma \in \Gamma` with
$`x^{-1} \gamma y \in K`, weighted by $`\#\Gamma_x^{-1}`, is {lean}`c`. -/
private theorem inv_natCard_smul_finsum_eq [AddCommMonoid W'] [Module ℚ W'] {x y : G}
    (h : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y) [Finite (mackeySubgroup x K Γ)]
    {f : {γ : Γ // x⁻¹ * γ * y ∈ K} → W'} {c : W'} (hf : ∀ γ, f γ = c) :
    (Nat.card (mackeySubgroup x K Γ) : ℚ)⁻¹ • ∑ᶠ γ, f γ = c := by
  have := finite_inv_mul_mul_mem (s := x) (H := K) (K := Γ) y
  have : Nonempty {γ : Γ // x⁻¹ * γ * y ∈ K} := DoubleCoset.nonempty_inv_mul_mul_mem_iff.2 h.symm
  rw [finsum_congr hf, ← natCard_inv_mul_mul_mem h]
  exact inv_natCard_smul_finsum_const c

end Counting

/-! ### The delta form -/

section Definition

variable [AddCommMonoid W] [Monoid M] [SMul M W] [SMul Γ W]

/-- *The delta form* at {lean}`x` made from {lean}`v`, for a character {lean}`χ` of {lean}`K`:
$`\delta_{x,v}(y) = \sum \chi(x^{-1} \gamma y) \cdot \gamma^{-1} \cdot v`, the sum over the
$`\gamma \in \Gamma` with $`x^{-1} \gamma y \in K`. It is supported on $`\Gamma x K`. It is a form
of level $`(K, \chi)` when {lean}`Γ` and {lean}`M` act by additive maps, the two actions commute and
the values of {lean}`χ` commute ({forward}`TauCeti.deltaForm_mul_left`,
{forward}`TauCeti.deltaForm_mul_right`). The sum is a {name}`finsum`, so it is $`0` when it has
infinitely many nonzero terms; it is a finite sum when $`\Gamma \cap x K x^{-1}` is finite. To work
with the individual summands, expand it with {forward}`TauCeti.deltaForm_def`. -/
noncomputable def deltaForm (χ : K →* M) (x : G) (v : W) (y : G) : W :=
  ∑ᶠ γ : {γ : Γ // x⁻¹ * γ * y ∈ K}, χ ⟨_, γ.property⟩ • ((γ : Γ)⁻¹ • v)

/-- The rewrite lemma that expands {name}`TauCeti.deltaForm` into its defining {name}`finsum` over
the $`\gamma \in \Gamma` with $`x^{-1} \gamma y \in K`; the module system hides the body of the
definition from importers. -/
theorem deltaForm_def (χ : K →* M) (x : G) (v : W) (y : G) :
    deltaForm Γ χ x v y = ∑ᶠ γ : {γ : Γ // x⁻¹ * γ * y ∈ K}, χ ⟨_, γ.property⟩ • ((γ : Γ)⁻¹ • v) :=
  (rfl)

variable {Γ}

/-- The delta form at {lean}`x` vanishes off the double coset $`\Gamma x K`. -/
@[simp]
theorem deltaForm_eq_zero_of_mk_ne (χ : K →* M) {x y : G} (v : W)
    (h : DoubleCoset.mk Γ K y ≠ DoubleCoset.mk Γ K x) : deltaForm Γ χ x v y = 0 := by
  have := DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne h
  rw [deltaForm_def]
  exact finsum_of_isEmpty _

/-- *The delta form at its base point.* If every term of $`\delta_{x,v}(x)` is {lean}`v`, that is
$`\chi(x^{-1} \gamma x) \cdot \gamma^{-1} \cdot v = v` for the
$`\gamma \in \Gamma_x = \Gamma \cap x K x^{-1}`, then $`\delta_{x,v}(x) = \#\Gamma_x \cdot v`. Here
$`\#\Gamma_x` is {name}`Nat.card`: when $`\Gamma_x` is infinite both sides are $`0`. -/
theorem deltaForm_self (χ : K →* M) {x : G} {v : W}
    (hv : ∀ (γ : Γ) (hγ : x⁻¹ * γ * x ∈ K), χ ⟨_, hγ⟩ • γ⁻¹ • v = v) :
    deltaForm Γ χ x v x = Nat.card (mackeySubgroup x K Γ) • v := by
  rw [deltaForm_def]
  exact finsum_const_eq_natCard_smul rfl fun γ ↦ hv γ γ.property

/-- *One summand of the reconstruction.* Let {lean}`f` satisfy
$`f(\gamma g k) = \chi(k) \cdot \gamma \cdot f(g)`. On the double coset $`\Gamma x K`, the delta
form at {lean}`x` made from $`f(x)` is $`\#\Gamma_x \cdot f`; off it, it is $`0`
({name}`TauCeti.deltaForm_eq_zero_of_mk_ne`). Here $`\#\Gamma_x` is {name}`Nat.card`, $`0` when
$`\Gamma_x` is infinite. -/
theorem deltaForm_eq_natCard_smul_of_mk_eq (χ : K →* M) {f : G → W}
    (hf : ∀ g (γ : Γ) (k : K), f (γ * g * k) = χ k • γ • f g) {x y : G}
    (h : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y) :
    deltaForm Γ χ x (f x) y = Nat.card (mackeySubgroup x K Γ) • f y := by
  rw [deltaForm_def]
  -- Each term is `f(y)`, as `y = γ⁻¹ x (x⁻¹ γ y)`.
  refine finsum_const_eq_natCard_smul h fun γ ↦ ?_
  have := hf x (γ : Γ)⁻¹ ⟨_, γ.property⟩
  rw [coe_inv_mul_mul_inv_mul_mul] at this
  exact this.symm

end Definition

section Laws

variable {Γ} [AddCommMonoid W]

/-- *The delta form is left equivariant* under {lean}`Γ`:
$`\delta_{x,v}(\gamma_0 y) = \gamma_0 \cdot \delta_{x,v}(y)`, when {lean}`Γ` acts by additive maps
and its action commutes with the action of {lean}`M`. -/
theorem deltaForm_mul_left [Monoid M] [SMul M W] [DistribMulAction Γ W] [SMulCommClass M Γ W]
    (χ : K →* M) (x : G) (v : W) (γ₀ : Γ) (y : G) :
    deltaForm Γ χ x v (γ₀ * y) = γ₀ • deltaForm Γ χ x v y := by
  -- Reindex the sum at `y` by `γ ↦ γ γ₀`.
  let e := DoubleCoset.invMulMulMemEquivOfEq x γ₀ (1 : K) (y := y) (y' := γ₀ * y) (by simp)
  rw [deltaForm_def, deltaForm_def, (Group.isUnit γ₀).smul_finsum,
    ← finsum_comp_equiv e]
  refine finsum_congr fun γ ↦ ?_
  have hχ : χ ⟨_, (e γ).property⟩ = χ ⟨_, γ.property⟩ :=
    congrArg χ (Subtype.ext (by simp [e, mul_assoc]))
  have he : ((e γ : Γ))⁻¹ = γ₀⁻¹ * (γ : Γ)⁻¹ := by simp [e]
  rw [hχ, he, ← smul_comm _ γ₀, mul_smul, smul_inv_smul]

/-- *The delta form transforms by {lean}`χ` on the right*:
$`\delta_{x,v}(y k) = \chi(k) \cdot \delta_{x,v}(y)`, when {lean}`M` acts by additive maps and
$`\chi(k)` commutes with the values of {lean}`χ` (for instance when {lean}`M` is commutative). -/
theorem deltaForm_mul_right [Monoid M] [DistribMulAction M W] [SMul Γ W] (χ : K →* M)
    (x : G) (v : W) (y : G) (k : K) (hk : ∀ k', Commute (χ k) (χ k')) :
    deltaForm Γ χ x v (y * k) = χ k • deltaForm Γ χ x v y := by
  -- The index sets at `y k` and at `y` are the same: reindex by `γ ↦ γ * 1`.
  let e := DoubleCoset.invMulMulMemEquivOfEq x (1 : Γ) k (y := y) (y' := y * k) (by simp)
  have he (γ) : (e γ : Γ) = γ := by simp [e]
  -- `χ k` is a unit, so acting by it commutes with the `finsum`.
  rw [deltaForm_def, deltaForm_def, ((Group.isUnit k).map χ).smul_finsum,
    ← finsum_comp_equiv e]
  refine finsum_congr fun γ ↦ ?_
  have hχ : χ ⟨_, γ.property⟩ = χ k * χ ⟨_, (e γ).property⟩ := by
    rw [(hk _).eq, ← map_mul]
    exact congrArg χ (Subtype.ext (by simp [he, mul_assoc]))
  rw [hχ, mul_smul]
  simp only [he]

/-- *The delta form on a free double coset*: if $`\Gamma \cap x K x^{-1} = \bot`, the delta form at
{lean}`x` made from {lean}`v`, evaluated at $`\gamma x k`, is $`\chi(k) \cdot \gamma \cdot v`. Only
the single term of the sum is used, so the scalar operations of {lean}`M` and {lean}`Γ` need not be
actions or commute. -/
theorem deltaForm_apply_mul_mul_of_eq_bot [Monoid M] [SMul M W] [SMul Γ W] (χ : K →* M)
    {x : G} (v : W) (hx : mackeySubgroup x K Γ = ⊥) (γ : Γ) (k : K) :
    deltaForm Γ χ x v ((γ : G) * x * k) = χ k • γ • v := by
  let y := (γ : G) * x * k
  have hy : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y :=
    DoubleCoset.eq.mpr ⟨γ, γ.property, k, k.property, rfl⟩
  have hcard : Nat.card {δ : Γ // x⁻¹ * δ * y ∈ K} = 1 := by
    rw [natCard_inv_mul_mul_mem hy, hx, Subgroup.card_bot]
  have := (Nat.card_eq_one_iff_unique.mp hcard).1
  have hval : x⁻¹ * (↑(γ⁻¹) : G) * y = k := by simp [y, mul_assoc]
  let δ : {δ : Γ // x⁻¹ * δ * y ∈ K} := ⟨γ⁻¹, hval ▸ k.property⟩
  rw [deltaForm_def, finsum_eq_single _ δ (fun i hi ↦ (hi (Subsingleton.elim i δ)).elim)]
  have hk : (⟨_, δ.property⟩ : K) = k := Subtype.ext hval
  rw [hk]
  simp [δ]

/-- *The delta form at its base point, for a trivial stabiliser*: if
$`\Gamma \cap x K x^{-1} = \bot` and {lean}`M` and {lean}`Γ` act by monoid actions (so that $`1`
acts as the identity), then $`\delta_{x,v}(x) = v`. -/
@[simp]
theorem deltaForm_self_of_eq_bot [Monoid M] [MulAction M W] [MulAction Γ W] (χ : K →* M) {x : G}
    (v : W) (h : mackeySubgroup x K Γ = ⊥) : deltaForm Γ χ x v x = v := by
  -- The case `γ = 1`, `k = 1` of `deltaForm_apply_mul_mul_of_eq_bot`.
  simpa using deltaForm_apply_mul_mul_of_eq_bot χ v h 1 1

/-- *Changing the base point.* Moving the base point from {lean}`x` to $`\gamma_0 x k_0` and the
vector from {lean}`v` to $`\chi(k_0) \cdot \gamma_0 \cdot v` does not change the delta form, when
$`\chi(k_0)` commutes with the values of {lean}`χ` (for instance when {lean}`M` is commutative) and
the actions of {lean}`M` and {lean}`Γ` commute:
$`\delta_{\gamma_0 x k_0, \chi(k_0) \cdot \gamma_0 \cdot v} = \delta_{x,v}`. -/
theorem deltaForm_mul_mul_smul_smul [Monoid M] [MulAction M W] [MulAction Γ W]
    [SMulCommClass M Γ W] (χ : K →* M) (x : G) (v : W) (γ₀ : Γ) (k₀ : K)
    (hk₀ : ∀ k', Commute (χ k₀) (χ k')) :
    deltaForm Γ χ (γ₀ * x * k₀) (χ k₀ • γ₀ • v) = deltaForm Γ χ x v := by
  funext y
  -- Reindex the sum at the base point `γ₀ x k₀` by `γ ↦ γ₀⁻¹ γ`.
  let e := DoubleCoset.invMulMulMemEquivOfBaseEq (x := x) (x' := γ₀ * x * k₀) y γ₀ k₀ rfl
  rw [deltaForm_def, deltaForm_def, ← finsum_comp_equiv e]
  refine finsum_congr fun γ ↦ ?_
  have he : (e γ : Γ) = γ₀⁻¹ * γ := by simp [e]
  have hχ : χ ⟨_, (e γ).property⟩ = χ ⟨_, γ.property⟩ * χ k₀ := by
    rw [← (hk₀ _).eq, ← map_mul]
    exact congrArg χ (Subtype.ext (by simp [he, mul_assoc]))
  have he' : ((e γ : Γ))⁻¹ = (γ : Γ)⁻¹ * γ₀ := by rw [he, mul_inv_rev, inv_inv]
  rw [hχ, he', mul_smul, mul_smul, ← smul_comm (χ k₀) (γ : Γ)⁻¹]

end Laws

/-! ### Additivity in the vector -/

section Additive

variable {Γ} [AddCommMonoid W] [Monoid M]

/-- The delta form made from $`0` is $`0`, when both scalar operations preserve zero. -/
@[simp]
theorem deltaForm_zero [SMulZeroClass M W] [SMulZeroClass Γ W] (χ : K →* M) (x : G) :
    deltaForm Γ χ x (0 : W) = 0 := by
  funext y
  simp [deltaForm_def]

/-- With infinitely many terms the delta form is the junk value $`0` of {name}`finsum`: for actions
by additive maps, every term made from $`v \ne 0` is nonzero, as {lean}`χ` takes unit values. -/
private theorem deltaForm_eq_zero_of_infinite_index [DistribMulAction M W]
    [DistribMulAction Γ W] (χ : K →* M) {x y : G} (v : W)
    (h : Infinite {γ : Γ // x⁻¹ * γ * y ∈ K}) : deltaForm Γ χ x v y = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [deltaForm_def]
  refine finsum_of_infinite_support ?_
  rw [Set.eq_univ_of_forall fun γ ↦ Function.mem_support.2 fun h ↦
    hv ((smul_eq_zero_iff_eq _).1 (((Group.isUnit _).map χ).smul_eq_zero.1 h))]
  exact Set.infinite_univ

/-- If $`\Gamma_x = \Gamma \cap x K x^{-1}` is infinite, the delta form at {lean}`x` is $`0`, for
actions by additive maps: on $`\Gamma x K` its sums have infinitely many nonzero terms (or are made
from $`v = 0`), so they take the junk value $`0` of {name}`finsum`, and off $`\Gamma x K` they are
empty. -/
@[simp]
theorem deltaForm_eq_zero_of_infinite [DistribMulAction M W] [DistribMulAction Γ W]
    (χ : K →* M) {x : G} [Infinite (mackeySubgroup x K Γ)] (v : W) : deltaForm Γ χ x v = 0 := by
  funext y
  by_cases h : DoubleCoset.mk Γ K y = DoubleCoset.mk Γ K x
  · -- On `Γ x K` the index set at `y` is equivalent to `Γ_x`.
    let e := (nonempty_equiv_mackeySubgroup_of_mk_eq h.symm).some
    exact deltaForm_eq_zero_of_infinite_index χ v (Infinite.of_injective _ e.symm.injective)
  · exact deltaForm_eq_zero_of_mk_ne χ v h

/-- The delta form is additive in the vector it is made from:
$`\delta_{x,v+w} = \delta_{x,v} + \delta_{x,w}`. No finiteness is needed: with infinitely many terms
all three delta forms are $`0`. -/
theorem deltaForm_add [DistribMulAction M W] [DistribMulAction Γ W] (χ : K →* M) (x : G)
    (v w : W) : deltaForm Γ χ x (v + w) = deltaForm Γ χ x v + deltaForm Γ χ x w := by
  funext y
  rcases finite_or_infinite {γ : Γ // x⁻¹ * γ * y ∈ K} with h | h
  · simp only [Pi.add_apply, deltaForm_def, smul_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  · simp only [Pi.add_apply, deltaForm_eq_zero_of_infinite_index χ _ h, add_zero]

/-- The delta form commutes with scalars {lean}`r` whose additive action commutes with those of
{lean}`M` and {lean}`Γ`: $`\delta_{x, r \cdot v} = r \cdot \delta_{x,v}`. No finiteness is needed:
with infinitely many terms both delta forms are $`0`. -/
theorem deltaForm_smul {R : Type*} [DistribMulAction M W] [DistribMulAction Γ W]
    [DistribSMul R W] [SMulCommClass R M W] [SMulCommClass R Γ W] (χ : K →* M) (x : G) (r : R)
    (v : W) : deltaForm Γ χ x (r • v) = r • deltaForm Γ χ x v := by
  funext y
  rcases finite_or_infinite {γ : Γ // x⁻¹ * γ * y ∈ K} with h | h
  · simp only [Pi.smul_apply, deltaForm_def, smul_finsum' r (Set.toFinite _)]
    exact finsum_congr fun γ ↦ by rw [← smul_comm r, ← smul_comm r]
  · simp only [Pi.smul_apply, deltaForm_eq_zero_of_infinite_index χ _ h, smul_zero]

end Additive

/-! ### The class sum of a delta form -/

section ClassSum

variable {Γ} [AddCommMonoid W] [Monoid M] [SMul M W] [SMul Γ W] {χ : K →* M}

/-- *The class sum of a delta form.* Let $`L(g)` from $`W` to $`W'` be additive maps to a
$`\mathbb{Q}`-vector space with $`L(\gamma x k)(\chi(k) \cdot \gamma \cdot v) = L(x)(v)` for
$`\gamma \in \Gamma` and $`k \in K`. If $`\Gamma_x = \Gamma \cap x K x^{-1}` is finite, the weighted
class sum $`\sum_{\Gamma g K} \#\Gamma_g^{-1} \cdot L(g)(\delta_{x,v}(g))` is {lean}`L x v`. Here
$`\#\Gamma_g` is {name}`Nat.card`, so a class with infinite stabiliser $`\Gamma_g` has the weight
$`0`. -/
theorem doubleCosetClassSum_deltaForm [AddCommGroup W'] [Module ℚ W'] (x : G) (v : W)
    [Finite (mackeySubgroup x K Γ)]
    (L : G → W →+ W') (hL : ∀ (γ : Γ) (k : K), L (γ * x * k) (χ k • γ • v) = L x v) :
    doubleCosetClassSum Γ K (fun g ↦ L g (deltaForm Γ χ x v g)) = L x v := by
  -- Only the class of `x` contributes; let `y` be its chosen representative.
  rw [doubleCosetClassSum_def, finsum_eq_single _ (DoubleCoset.mk Γ K x) fun q hq ↦ by
    rw [deltaForm_eq_zero_of_mk_ne χ v fun h ↦ hq ((DoubleCoset.out_eq' q).symm.trans h),
      map_zero, smul_zero]]
  set y := (DoubleCoset.mk Γ K x).out
  have hy : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y := (DoubleCoset.out_eq' _).symm
  -- `Γ_y` is conjugate to `Γ_x`, so it has the same cardinality.
  have hcard : Nat.card (mackeySubgroup y K Γ) = Nat.card (mackeySubgroup x K Γ) :=
    (Nat.card_congr (nonempty_mulEquiv_mackeySubgroup_of_mk_eq hy).some.toEquiv).symm
  -- Each of the `#Γ_x` terms of `δ_{x,v}(y)` is sent to `L x v` by `L y`.
  have hterm (γ : {γ : Γ // x⁻¹ * γ * y ∈ K}) :
      L y (χ ⟨_, γ.property⟩ • (γ : Γ)⁻¹ • v) = L x v := by
    have := hL (γ : Γ)⁻¹ ⟨_, γ.property⟩
    rwa [coe_inv_mul_mul_inv_mul_mul] at this
  have := finite_inv_mul_mul_mem (s := x) (H := K) (K := Γ) y
  rw [deltaForm_def, (L y).map_finsum (Set.toFinite _), hcard,
    inv_natCard_smul_finsum_eq hy hterm]

end ClassSum

/-! ### Testing forms with delta forms through a pairing -/

section Pairing

variable {Γ} {R V M' : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W] [AddCommMonoid V]
  [Module R V] [AddCommGroup M'] [Module R M'] [Module ℚ M'] [SMul Γ W] [SMul Γ V]
  {χ χ' : K →* R} {x : G} {f : G → V}

/-- *Testing with a pairing.* Let {lean}`P` be a pairing of probes {lean}`W` with values {lean}`V`,
{lean}`σ`-semilinear in the probe, and {lean}`f` a form of character {lean}`χ` at {lean}`x`. If
{lean}`P` is {lean}`Γ`-invariant on the tested pair {lean}`(v, f x)`, the weighted class sum of
{lean}`P` applied to the delta form of the probe {lean}`v` with the inverse character {lean}`χ'`
($`\sigma(\chi'(k)) \cdot \chi(k) = 1`) and to {lean}`f` is {lean}`P v (f x)`. The probes carry
their own {lean}`Γ`-action. -/
theorem doubleCosetClassSum_pairing_deltaForm [Finite (mackeySubgroup x K Γ)] {σ : R →+* R}
    (P : W →ₛₗ[σ] V →ₗ[R] M') (v : W) (hP : ∀ γ : Γ, P (γ • v) (γ • f x) = P v (f x))
    (hχ : ∀ k, σ (χ' k) * χ k = 1) (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x) :
    doubleCosetClassSum Γ K (fun g ↦ P (deltaForm Γ χ' x v g) (f g)) = P v (f x) := by
  refine doubleCosetClassSum_deltaForm x v
    (fun g ↦ AddMonoidHom.mk' (fun w ↦ P w (f g)) fun a b ↦ by simp) fun γ k ↦ ?_
  simp only [AddMonoidHom.mk'_apply, hf, map_smulₛₗ, LinearMap.smul_apply, hP, smul_smul,
    RingHom.id_apply, mul_comm (χ k), hχ, one_smul]

end Pairing

/-! ### Reconstruction from delta forms -/

section Reconstruction

variable {Γ} [AddCommMonoid W] [Module ℚ W] [Monoid M] [SMul M W] [SMul Γ W] {χ : K →* M}

/-- *Reconstruction from delta forms*, pointwise. Let {lean}`f` satisfy
$`f(\gamma g k) = \chi(k) \cdot \gamma \cdot f(g)` and take values in a $`\mathbb{Q}`-vector space,
let $`c(q)` be representatives of the double cosets, and let $`\Gamma_y` be finite. Then
$`f(y) = \sum_q \#\Gamma_{c(q)}^{-1} \cdot \delta_{c(q), f(c(q))}(y)`. Here $`\#\Gamma_{c(q)}` is
{name}`Nat.card`, so a class with infinite stabiliser has the weight $`0`; only the class of
{lean}`y` contributes, and its stabiliser is finite. -/
theorem finsum_inv_natCard_smul_deltaForm {f : G → W}
    (hf : ∀ g (γ : Γ) (k : K), f (γ * g * k) = χ k • γ • f g)
    (c : DoubleCoset.Quotient (Γ : Set G) K → G) (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q) (y : G)
    [Finite (mackeySubgroup y K Γ)] :
    ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : ℚ)⁻¹ • deltaForm Γ χ (c q) (f (c q)) y =
      f y := by
  rw [finsum_eq_single _ (DoubleCoset.mk Γ K y) fun q hq ↦ by
    rw [deltaForm_eq_zero_of_mk_ne χ _ fun h ↦ hq ((hc q).symm.trans h.symm), smul_zero]]
  set x := c (DoubleCoset.mk Γ K y)
  have hx : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y := hc _
  -- `Γ_x` is conjugate to the finite `Γ_y`.
  have : Finite (mackeySubgroup x K Γ) :=
    Finite.of_equiv _ (nonempty_mulEquiv_mackeySubgroup_of_mk_eq hx).some.symm.toEquiv
  -- Each term of `δ_{x, f(x)}(y)` is `f(y)`, since `y = γ⁻¹ x (x⁻¹ γ y)`.
  rw [deltaForm_eq_natCard_smul_of_mk_eq χ hf hx, ← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') _

/-- *Reconstruction from delta forms.* If there are finitely many classes $`\Gamma \backslash G / K`
and every $`\Gamma_g` is finite, a function {lean}`f` with
$`f(\gamma g k) = \chi(k) \cdot \gamma \cdot f(g)` and values in a $`\mathbb{Q}`-vector space is the
finite combination $`f = \sum_q \#\Gamma_{c(q)}^{-1} \cdot \delta_{c(q), f(c(q))}` of delta forms at
representatives $`c(q)` of the double cosets. Under the hypotheses of
{name}`TauCeti.deltaForm_mul_left` and {name}`TauCeti.deltaForm_mul_right` each summand is a form of
level $`(K, \chi)`, so delta forms span the forms of level $`(K, \chi)`. -/
theorem eq_finsum_deltaForm [Finite (DoubleCoset.Quotient (Γ : Set G) K)] {f : G → W}
    (hf : ∀ g (γ : Γ) (k : K), f (γ * g * k) = χ k • γ • f g)
    (c : DoubleCoset.Quotient (Γ : Set G) K → G) (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hfin : ∀ g, Finite (mackeySubgroup g K Γ)) :
    f = ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : ℚ)⁻¹ • deltaForm Γ χ (c q) (f (c q)) := by
  funext y
  have := hfin y
  rw [finsum_apply (Set.toFinite _), ← finsum_inv_natCard_smul_deltaForm hf c hc y]
  simp only [Pi.smul_apply]

end Reconstruction

end TauCeti
