/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded deviation of an endomorphism congruent to the identity

Let $`G` be a topological group with lower $`p`-series $`\lambda_k` given by
{name}`TauCeti.pLowerCentralSeries` applied to $`p`, $`G`, $`k`, and let $`\theta`, a monoid
endomorphism of $`G`, be a continuous endomorphism that is *congruent to the identity modulo
$`\lambda_m`*: $`g^{-1} \theta(g) \in \lambda_m` for every $`g`. Then
$`g^{-1} \theta(g) \in \lambda_{m+k}` for $`g \in \lambda_k`, and the assignment
$`g \mapsto g^{-1} \theta(g)` induces additive maps

  $`D_k`, an additive map from $`gr_k(G)` to $`gr_{m+k}(G)`,

on the graded pieces $`gr_k(G) = \lambda_k / \lambda_{k+1}`, the *graded deviation* of $`\theta`.
The map $`g \mapsto g^{-1} \theta(g)` is a crossed homomorphism,
$`(gh)^{-1} \theta(gh) = (h^{-1} (g^{-1} \theta(g)) h)(h^{-1} \theta(h))`, and the conjugation acts
trivially on the relevant graded piece; this is what makes $`D_k` well defined and additive.

For $`m \ge 1` the deviation is a derivation of the graded structure: it satisfies the Leibniz rule
$`D[x, y] = [D(x), y] + [x, D(y)]` against the bracket, and it commutes with the $`p`-power operator
$`\pi` in every degree $`k \ge 1`. In degree zero the exact relation is
$`D(\pi(x)) = \pi(D(x)) + \binom{p}{2} \cdot [D(x), x]`, the binomial formula of nilpotency class
two, so $`D` commutes with $`\pi` in degree zero for odd $`p`, while for $`p = 2` the defect is the
bracket $`[D(x), x]`. This dyadic defect is not a degree-zero accident of the operator $`\pi` alone:
the deviation carries it into the degree $`m + 1` for every $`m`, and it is the reason the
basis-modification maps of the theory of Demushkin groups acquire an extra bracket term at $`p = 2`.

At $`m = 0` the congruence hypothesis is empty, so every continuous endomorphism $`\theta` has a
graded deviation, which is then the difference $`\theta_* - \operatorname{id}` between the induced
graded map and the identity. It is still additive, but it is no longer a derivation: in degree zero
the Leibniz rule picks up the quadratic correction
$`D[x, y] = [D(x), y] - [D(y), x] + [D(x), D(y)]`, because $`[x + D(x), y + D(y)]` expands
bilinearly. This is the level at which the basis modifications of a free pro-$`p` group are
arbitrary endomorphisms, and the correction is what makes the basis-modification map in degree one
quadratic rather than linear.

The motivating case is a free pro-$`p` group $`F` on generators $`x_i` and the endomorphism
$`x_i \mapsto x_i \cdot w_i` with $`w_i \in \lambda_m(F)`, which moves a relator
$`r \in \lambda_1(F)` inside its coset by an element of $`\lambda_{m+1}(F)` whose class is
$`D_1 \rho`, for $`\rho \in gr_1(F)` the class of $`r`. That case is developed in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.Basic`.

## Main definitions

* {forward}`TauCeti.gradedDeviation`: the additive map $`D_k : gr_k(G) \to gr_{m+k}(G)`
  induced by $`g \mapsto g^{-1} \theta(g)`.

## Main results

* {forward}`TauCeti.inv_mul_apply_mem_pLowerCentralSeries`: $`g^{-1} \theta(g) \in \lambda_{m+k}`
  for $`g \in \lambda_k`.
* {forward}`TauCeti.gradedMap_eq_id_of_one_le`: for $`m \ge 1`, $`\theta` induces the identity on
  every graded piece.
* {forward}`TauCeti.gradedDeviation_gradedBracket`,
  {forward}`TauCeti.gradedDeviation_gradedBracket_zero`: the Leibniz rule, for $`m \ge 1`.
* {forward}`TauCeti.gradedDeviation_gradedPow_of_one_le`,
  {forward}`TauCeti.gradedDeviation_gradedPow_zero`,
  {forward}`TauCeti.gradedDeviation_gradedPow_zero_of_odd`,
  {forward}`TauCeti.gradedDeviation_gradedPow_zero_of_two`: compatibility with $`\pi`, exact in
  every degree.
* {forward}`TauCeti.gradedCast_gradedDeviation_eq_gradedMap_sub`,
  {forward}`TauCeti.gradedDeviation_gradedBracket_zero_zero`: at $`m = 0`, where $`\theta` is an
  arbitrary continuous endomorphism, $`D_k = \theta_* - \operatorname{id}`, and the Leibniz rule in
  degree zero acquires the quadratic correction $`[D(x), D(y)]`.

## References

* J. Labute, _Classification of Demushkin groups_, Canadian J. Math. 19 (1967), §1 and
  Proposition 5.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### The deviation of an endomorphism congruent to the identity -/

section Deviation

variable (θ : G →* G) (hθc : Continuous θ) {m : ℕ}
  (hθ : ∀ g, g⁻¹ * θ g ∈ pLowerCentralSeries p G m)

include hθc hθ in
/-- *An endomorphism congruent to the identity modulo $`\lambda_m` is congruent to the identity
modulo $`\lambda_{m+k}` on $`\lambda_k`.* -/
theorem inv_mul_apply_mem_pLowerCentralSeries {k : ℕ} {g : G} (hg : g ∈ pLowerCentralSeries p G k) :
    g⁻¹ * θ g ∈ pLowerCentralSeries p G (m + k) := by
  induction k generalizing g with
  | zero => exact hθ g
  | succ k ih =>
    -- The elements on which `θ` agrees with the identity modulo `N = λ_{m+k+1}` form a closed
    -- subgroup `K`, which contains the `p`-th powers and the commutators generating `λ_{k+1}` by
    -- the induction hypothesis on `λ_k`.
    set N := pLowerCentralSeries p G (m + k + 1)
    set K : Subgroup G := (QuotientGroup.mk' N).eqLocus ((QuotientGroup.mk' N).comp θ)
    have hmem : ∀ x, x ∈ K ↔ ((x : G) : G ⧸ N) = θ x := fun x ↦ Iff.rfl
    have hKc : IsClosed (K : Set G) :=
      isClosed_eq QuotientGroup.continuous_mk (QuotientGroup.continuous_mk.comp hθc)
    suffices h : pLowerCentralSeries p G (k + 1) ≤ K from
      QuotientGroup.eq.mp ((hmem g).mp (h hg))
    rw [pLowerCentralSeries_succ, pLowerCentralStep_le_iff hKc]
    refine ⟨fun x hx ↦ ?_, Subgroup.commutator_le.mpr fun x hx y _ ↦ ?_⟩
    · -- `θ (x ^ p) = (x * u) ^ p` with `u ∈ λ_{m+k}` central modulo `N`, and `u ^ p ∈ N`.
      have hu := ih hx
      set u := x⁻¹ * θ x
      have hθx : θ x = x * u := (mul_inv_cancel_left x (θ x)).symm
      rw [hmem, map_pow, hθx, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
        (commute_mk_of_mem_pLowerCentralSeries hu x).mul_pow, ← QuotientGroup.mk_pow _ u,
        mk_eq_one_of_mem_pLowerCentralSeries_of_le (m + k + 1) (pow_mem_pLowerCentralSeries hu)
          le_rfl, mul_one]
    · -- `θ ⁅x, y⁆ = ⁅x * u, y * v⁆` with `⁅u, y * v⁆ ∈ N` and `⁅x, v⁆ ∈ N`.
      have hu := ih hx
      have hv := hθ y
      set u := x⁻¹ * θ x
      set v := y⁻¹ * θ y
      have hθx : θ x = x * u := (mul_inv_cancel_left x (θ x)).symm
      have hθy : θ y = y * v := (mul_inv_cancel_left y (θ y)).symm
      rw [hmem, map_commutatorElement, hθx, hθy,
        mk_eq_mk_mul_mk_of_pLowerCentralSeries_of_le (m + k + 1) (by omega)
          (mk_commutatorElement_mul_left hu (mem_pLowerCentralSeries_zero p (y * v)) x),
        mk_eq_one_of_mem_pLowerCentralSeries_of_le (m + k + 1)
          (commutator_mem_pLowerCentralSeries_succ hu (y * v)) le_rfl, mul_one,
        mk_eq_mk_mul_mk_of_pLowerCentralSeries_of_le (m + k + 1) (by omega)
          (mk_commutatorElement_mul_right hx hv y),
        mk_eq_one_of_mem_pLowerCentralSeries_of_le (m + k + 1)
          (commutator_mem_pLowerCentralSeries hx hv) (by omega), mul_one]

/-- The deviation $`x \mapsto x^{-1} \theta(x)` on $`\lambda_k`, with values in
$`\lambda_{m+k} / \lambda_{m+k+1}`, before passing to the quotient by $`\lambda_{k+1}`. -/
private def deviationAux (k : ℕ) :
    pLowerCentralSeries p G k →*
      (pLowerCentralSeries p G (m + k) ⧸
        (pLowerCentralSeries p G (m + k + 1)).subgroupOf (pLowerCentralSeries p G (m + k))) where
  toFun x := QuotientGroup.mk ⟨(x : G)⁻¹ * θ x, inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ
      x.property⟩
  map_one' := by
    rw [← QuotientGroup.mk_one]
    congr 1
    ext
    simp
  map_mul' x y := by
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_subgroupOf]
    simp only [coe_mul]
    have hu : (x : G)⁻¹ * θ x ∈ pLowerCentralSeries p G (m + k) :=
      inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ x.property
    have h : ((x : G) * y)⁻¹ * θ ((x : G) * y) =
        ((y : G)⁻¹ * ((x : G)⁻¹ * θ x) * (y : G)⁻¹⁻¹) * ((y : G)⁻¹ * θ y) := by
      rw [map_mul]; group
    rw [h, QuotientGroup.mk_mul _ ((y : G)⁻¹ * ((x : G)⁻¹ * θ x) * (y : G)⁻¹⁻¹),
      QuotientGroup.mk_mul _ ((x : G)⁻¹ * θ x), mk_conj_of_mem_pLowerCentralSeries hu]

private theorem deviationAux_apply (k : ℕ) (x : pLowerCentralSeries p G k) :
    deviationAux θ hθc hθ k x = QuotientGroup.mk ⟨(x : G)⁻¹ * θ x,
      inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ x.property⟩ :=
  rfl

private theorem subgroupOf_le_ker_deviationAux (k : ℕ) :
    (pLowerCentralSeries p G (k + 1)).subgroupOf (pLowerCentralSeries p G k) ≤
      (deviationAux θ hθc hθ k).ker := by
  intro x hx
  rw [MonoidHom.mem_ker, deviationAux_apply, QuotientGroup.eq_one_iff, mem_subgroupOf, coe_mk]
  exact inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ (mem_subgroupOf.mp hx)

/-- *The graded deviation* $`D_k`, an additive map from $`gr_k(G)` to $`gr_{m+k}(G)`, of an
endomorphism {lean}`θ` congruent to the identity modulo $`\lambda_m`: the map induced by
$`g \mapsto g^{-1} \theta(g)`. Its defining equation is {forward}`TauCeti.gradedDeviation_gradedMk`.
For $`m \ge 1` it is a derivation of the graded structure
({forward}`TauCeti.gradedDeviation_gradedBracket`), compatible with $`\pi` away from degree zero
({forward}`TauCeti.gradedDeviation_gradedPow_of_one_le`) and with the binomial defect
$`\binom{p}{2} \cdot [D(x), x]` in degree zero ({forward}`TauCeti.gradedDeviation_gradedPow_zero`).
-/
def gradedDeviation (k : ℕ) : gradedPiece p G k →+ gradedPiece p G (m + k) :=
  MonoidHom.toAdditive
    (QuotientGroup.lift _ (deviationAux θ hθc hθ k) (subgroupOf_le_ker_deviationAux θ hθc hθ k))

/-- *The graded deviation on classes*: the defining equation of {name}`TauCeti.gradedDeviation`. -/
@[simp]
theorem gradedDeviation_gradedMk {k : ℕ} (x : pLowerCentralSeries p G k) :
    gradedDeviation θ hθc hθ k (gradedMk p G k x) =
      gradedMk p G (m + k)
        ⟨(x : G)⁻¹ * θ x, inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ x.property⟩ := by
  rw [gradedDeviation, gradedMk_def k x, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    QuotientGroup.lift_mk, deviationAux_apply, gradedMk_def (m + k)]

/-- *The graded deviation in degree zero*: the class of {lean}`g` goes to the class of
{lean}`g⁻¹ * θ g` in $`gr_m(G)`. -/
@[simp]
theorem gradedDeviation_gradedMkZero (g : G) :
    gradedDeviation θ hθc hθ 0 (gradedMkZero p G g) = gradedMk p G m ⟨g⁻¹ * θ g, hθ g⟩ := by
  rw [← gradedMk_zero ⟨g, mem_pLowerCentralSeries_zero p g⟩]
  exact gradedDeviation_gradedMk θ hθc hθ _

include hθc hθ in
/-- *An endomorphism congruent to the identity modulo $`\lambda_m` with $`m \ge 1` induces the
identity on every graded piece*: its deviation on $`\lambda_k` lies in
$`\lambda_{m+k} \le \lambda_{k+1}`. -/
theorem gradedMap_eq_id_of_one_le (hm : 1 ≤ m) (k : ℕ) :
    gradedMap p θ hθc k = AddMonoidHom.id (gradedPiece p G k) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := gradedMk_surjective k x
  rw [gradedMap_gradedMk, AddMonoidHom.id_apply, gradedMk_eq_gradedMk_iff, coe_mk, eq_comm,
    QuotientGroup.eq]
  exact pLowerCentralSeries_antitone (by omega)
    (inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ x.property)

/-- *The Leibniz rule.* For $`m \ge 1` the graded deviation is a derivation of the bracket:
$`D[x, y] = [D(x), y] + [x, D(y)]`, with the two terms transported to the degree $`m + (j + k + 1)`.
The cross term $`[x^{-1} \theta(x), y^{-1} \theta(y)]` has degree $`2m + j + k + 1`, which is above
$`m + j + k + 1` exactly when $`m \ge 1`. -/
theorem gradedDeviation_gradedBracket (hm : 1 ≤ m) {j k : ℕ} (x : gradedPiece p G j)
    (y : gradedPiece p G k) :
    gradedDeviation θ hθc hθ (j + k + 1) (gradedBracket p G j k x y) =
      gradedCast p G (by omega)
          (gradedBracket p G (m + j) k (gradedDeviation θ hθc hθ j x) y) +
        gradedCast p G (by omega)
          (gradedBracket p G j (m + k) x (gradedDeviation θ hθc hθ k y)) := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective j x
  obtain ⟨y, rfl⟩ := gradedMk_surjective k y
  have hu : (x : G)⁻¹ * θ x ∈ pLowerCentralSeries p G (m + j) :=
    inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ x.property
  have hv : (y : G)⁻¹ * θ y ∈ pLowerCentralSeries p G (m + k) :=
    inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ y.property
  rw [gradedBracket_gradedMk, gradedDeviation_gradedMk, gradedDeviation_gradedMk,
    gradedDeviation_gradedMk, gradedBracket_gradedMk, gradedBracket_gradedMk, gradedCast_gradedMk,
    gradedCast_gradedMk, ← gradedMk_mul, gradedMk_eq_gradedMk_iff]
  simp only [coe_mul]
  set u := (x : G)⁻¹ * θ x
  set v := (y : G)⁻¹ * θ y
  have hθx : θ x = x * u := (mul_inv_cancel_left (x : G) (θ x)).symm
  have hθy : θ y = y * v := (mul_inv_cancel_left (y : G) (θ y)).symm
  -- `⁅x * u, y * v⁆ ≡ ⁅x, y⁆ * ⁅x, v⁆ * ⁅u, y⁆` modulo `λ_{m+j+k+2}`, by bimultiplicativity of the
  -- commutator, since `⁅u, v⁆ ∈ λ_{2m+j+k+1}`.
  have h : ((⁅(x : G) * u, (y : G) * v⁆ : G) : G ⧸ pLowerCentralSeries p G (m + (j + k + 1) + 1)) =
      ((⁅(x : G), (y : G)⁆ : G) : G ⧸ _) * ((⁅(x : G), v⁆ : G) : G ⧸ _) *
        ((⁅u, (y : G)⁆ : G) : G ⧸ _) := by
    rw [mk_eq_mk_mul_mk_of_pLowerCentralSeries_of_le _ (by omega)
        (mk_commutatorElement_mul_left hu
          (mul_mem y.property (pLowerCentralSeries_antitone (Nat.le_add_left k m) hv)) x),
      mk_eq_mk_mul_mk_of_pLowerCentralSeries_of_le _ (by omega)
        (mk_commutatorElement_mul_right x.property hv y),
      mk_eq_mk_mul_mk_of_pLowerCentralSeries_of_le _ (by omega)
        (mk_commutatorElement_mul_right hu hv y),
      mk_eq_one_of_mem_pLowerCentralSeries_of_le _ (commutator_mem_pLowerCentralSeries hu hv)
        (by omega), mul_one]
  rw [map_commutatorElement, hθx, hθy, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h,
    QuotientGroup.mk_mul, mul_assoc, inv_mul_cancel_left,
    (commute_mk_of_mem_pLowerCentralSeries_of_le _ (commutator_mem_pLowerCentralSeries x.property
        hv)
      (by omega) _).eq]

/-- *The Leibniz rule in degree zero*, in the cast-free form $`D[x, y] = [D(x), y] - [D(y), x]` for
$`x, y \in gr_0(G)` and $`m \ge 1`, using skew-symmetry of the bracket to put both terms in
$`gr_{m+1}(G)`. -/
@[simp]
theorem gradedDeviation_gradedBracket_zero (hm : 1 ≤ m) (x y : gradedPiece p G 0) :
    gradedDeviation θ hθc hθ 1 (gradedBracket p G 0 0 x y) =
      gradedBracket p G m 0 (gradedDeviation θ hθc hθ 0 x) y -
        gradedBracket p G m 0 (gradedDeviation θ hθc hθ 0 y) x := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective 0 x
  obtain ⟨y, rfl⟩ := gradedMk_surjective 0 y
  have hu : (x : G)⁻¹ * θ x ∈ pLowerCentralSeries p G m := hθ x
  have hv : (y : G)⁻¹ * θ y ∈ pLowerCentralSeries p G m := hθ y
  -- The general Leibniz rule at `j = k = 0`, with the casts pushed through the classes and the
  -- degrees `m + (0 + 0 + 1)`, `m + 0 + 0 + 1` and `0 + (m + 0) + 1` all read as `m + 1`.
  have h : gradedMk p G (m + 1) ⟨⁅(x : G), (y : G)⁆⁻¹ * θ ⁅(x : G), (y : G)⁆,
        inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ
          (commutator_mem_pLowerCentralSeries x.property y.property)⟩ =
      gradedMk p G (m + 1) ⟨⁅(x : G)⁻¹ * θ x, (y : G)⁆,
          commutator_mem_pLowerCentralSeries_succ hu y⟩ +
        gradedMk p G (m + 1) ⟨⁅(x : G), (y : G)⁻¹ * θ y⁆,
          commutatorElement_inv ((y : G)⁻¹ * θ y) x ▸
            inv_mem (commutator_mem_pLowerCentralSeries_succ hv x)⟩ := by
    simpa only [gradedDeviation_gradedMk, gradedBracket_gradedMk, gradedCast_gradedMk] using
      gradedDeviation_gradedBracket θ hθc hθ hm (gradedMk p G 0 x) (gradedMk p G 0 y)
  -- The degree-zero deviations live in `gr_{m+0} = gr_m`, the brackets in `gr_{m+0+1} = gr_{m+1}`.
  have ex : gradedDeviation θ hθc hθ 0 (gradedMk p G 0 x) = gradedMk p G m ⟨(x : G)⁻¹ * θ x, hu⟩ :=
    gradedDeviation_gradedMk θ hθc hθ x
  have ey : gradedDeviation θ hθc hθ 0 (gradedMk p G 0 y) = gradedMk p G m ⟨(y : G)⁻¹ * θ y, hv⟩ :=
    gradedDeviation_gradedMk θ hθc hθ y
  have hbx : gradedBracket p G m 0 (gradedMk p G m ⟨(x : G)⁻¹ * θ x, hu⟩) (gradedMk p G 0 y) =
      gradedMk p G (m + 1) ⟨⁅(x : G)⁻¹ * θ x, (y : G)⁆,
        commutator_mem_pLowerCentralSeries_succ hu y⟩ :=
    gradedBracket_gradedMk _ _
  have hby : gradedBracket p G m 0 (gradedMk p G m ⟨(y : G)⁻¹ * θ y, hv⟩) (gradedMk p G 0 x) =
      gradedMk p G (m + 1) ⟨⁅(y : G)⁻¹ * θ y, (x : G)⁆,
        commutator_mem_pLowerCentralSeries_succ hv x⟩ :=
    gradedBracket_gradedMk _ _
  rw [gradedBracket_gradedMk, gradedDeviation_gradedMk, h, ex, ey, hbx, hby, sub_eq_add_neg,
    ← gradedMk_inv, add_right_inj, gradedMk_eq_gradedMk_iff, coe_inv, coe_mk, coe_mk,
    commutatorElement_inv]

/-- *The graded deviation commutes with $`\pi` above degree zero*, for every {lean}`m`: for
$`k \ge 1`, $`D(\pi(x)) = \pi(D(x))`, because $`[x, x^{-1} \theta(x)]` has degree
$`m + 2k + 1 \ge m + k + 2`. -/
@[simp]
theorem gradedDeviation_gradedPow_of_one_le {k : ℕ} (hk : 1 ≤ k) (x : gradedPiece p G k) :
    gradedDeviation θ hθc hθ (k + 1) (gradedPow p G k x) =
      gradedPow p G (m + k) (gradedDeviation θ hθc hθ k x) := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective k x
  have hu : (x : G)⁻¹ * θ x ∈ pLowerCentralSeries p G (m + k) :=
    inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ x.property
  -- The two sides live in `gr_{m+(k+1)}` and `gr_{m+k+1}`, which agree definitionally.
  have e : gradedDeviation θ hθc hθ (k + 1)
      (gradedMk p G (k + 1) ⟨(x : G) ^ p, pow_mem_pLowerCentralSeries x.property⟩) =
        gradedMk p G (m + k + 1) ⟨((x : G) ^ p)⁻¹ * θ ((x : G) ^ p),
          inv_mul_apply_mem_pLowerCentralSeries θ hθc hθ (pow_mem_pLowerCentralSeries x.property)⟩
              :=
    gradedDeviation_gradedMk θ hθc hθ _
  rw [gradedPow_gradedMk, e, gradedDeviation_gradedMk, gradedPow_gradedMk, gradedMk_eq_gradedMk_iff]
  dsimp only
  set u := (x : G)⁻¹ * θ x
  have hθx : θ x = x * u := (mul_inv_cancel_left (x : G) (θ x)).symm
  rw [map_pow, hθx, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
    QuotientGroup.mk_pow, QuotientGroup.mk_mul _ (x : G) u,
    (QuotientGroup.commute_mk_iff.mpr (pLowerCentralSeries_antitone (by omega)
      (commutator_mem_pLowerCentralSeries x.property hu))).mul_pow, inv_mul_cancel_left,
    QuotientGroup.mk_pow]

/-- *The graded deviation against $`\pi` in degree zero*:
$`D(\pi(x)) = \pi(D(x)) + \binom{p}{2} \cdot [D(x), x]` in $`gr_{m+1}(G)`. This is the binomial
formula $`(x u)^p = x^p u^p [u, x]^{\binom{p}{2}}` of nilpotency class two, read modulo
$`\lambda_{m+2}`, where the class of $`[u, x] \in \lambda_{m+1}` is central. -/
theorem gradedDeviation_gradedPow_zero (x : gradedPiece p G 0) :
    gradedDeviation θ hθc hθ 1 (gradedPow p G 0 x) =
      gradedPow p G m (gradedDeviation θ hθc hθ 0 x) +
        p.choose 2 • gradedBracket p G m 0 (gradedDeviation θ hθc hθ 0 x) x := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective 0 x
  have hu : (x : G)⁻¹ * θ x ∈ pLowerCentralSeries p G m := hθ x
  -- The degree-zero deviation lives in `gr_{m+0} = gr_m`, the bracket in `gr_{m+0+1} = gr_{m+1}`.
  have e : gradedDeviation θ hθc hθ 0 (gradedMk p G 0 x) = gradedMk p G m ⟨(x : G)⁻¹ * θ x, hu⟩ :=
    gradedDeviation_gradedMk θ hθc hθ x
  have hb : gradedBracket p G m 0 (gradedMk p G m ⟨(x : G)⁻¹ * θ x, hu⟩) (gradedMk p G 0 x) =
      gradedMk p G (m + 1) ⟨⁅(x : G)⁻¹ * θ x, (x : G)⁆,
        commutator_mem_pLowerCentralSeries_succ hu x⟩ :=
    gradedBracket_gradedMk _ _
  rw [gradedPow_gradedMk, gradedDeviation_gradedMk, e, gradedPow_gradedMk, hb, ← gradedMk_pow,
    ← gradedMk_mul, gradedMk_eq_gradedMk_iff]
  simp only [coe_mul, coe_pow]
  set u := (x : G)⁻¹ * θ x
  have hθx : θ x = x * u := (mul_inv_cancel_left (x : G) (θ x)).symm
  set N := pLowerCentralSeries p G (m + 1 + 1)
  have hcomm : (⁅(u : G ⧸ N), ((x : G) : G ⧸ N)⁆ : G ⧸ N) = ((⁅u, (x : G)⁆ : G) : G ⧸ N) :=
    (map_commutatorElement (QuotientGroup.mk' N) u x).symm
  have hc := commute_mk_of_mem_pLowerCentralSeries_of_le (m + 1 + 1)
    (commutator_mem_pLowerCentralSeries_succ hu x) le_rfl
  rw [map_pow, hθx, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
    QuotientGroup.mk_pow, QuotientGroup.mk_mul _ (x : G) u,
    Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
      (by rw [hcomm]; exact hc x) (by rw [hcomm]; exact hc u),
    mul_assoc, inv_mul_cancel_left, hcomm, QuotientGroup.mk_mul _ (u ^ p),
    QuotientGroup.mk_pow _ u, QuotientGroup.mk_pow _ ⁅u, (x : G)⁆]

/-- *The graded deviation commutes with $`\pi` in degree zero for odd {lean}`p`*: the defect
$`\binom{p}{2} \cdot [D(x), x]` is a multiple of $`p \cdot [D x, x] = 0`. -/
@[simp]
theorem gradedDeviation_gradedPow_zero_of_odd (hp : Odd p) (x : gradedPiece p G 0) :
    gradedDeviation θ hθc hθ 1 (gradedPow p G 0 x) =
      gradedPow p G m (gradedDeviation θ hθc hθ 0 x) := by
  rw [gradedDeviation_gradedPow_zero, choose_two_nsmul_gradedPiece_eq_zero_of_odd hp, add_zero]

/-- *The dyadic defect of the graded deviation against $`\pi` in degree zero.* For $`p = 2`,
$`D(\pi(x)) = \pi(D(x)) + [D(x), x]` in $`gr_{m+1}(G)`: the square of $`x \cdot u` is
$`x^2 u^2 [u, x]` up to $`\lambda_{m+2}`, and the commutator does not vanish in $`gr_{m+1}(G)` in
general. -/
@[simp]
theorem gradedDeviation_gradedPow_zero_of_two (hp : p = 2) (x : gradedPiece p G 0) :
    gradedDeviation θ hθc hθ 1 (gradedPow p G 0 x) =
      gradedPow p G m (gradedDeviation θ hθc hθ 0 x) +
        gradedBracket p G m 0 (gradedDeviation θ hθc hθ 0 x) x := by
  subst hp
  rw [gradedDeviation_gradedPow_zero, Nat.choose_self, one_nsmul]

end Deviation

/-! ### The deviation of an arbitrary continuous endomorphism -/

section DeviationZero

variable (θ : G →* G) (hθc : Continuous θ) (hθ : ∀ g, g⁻¹ * θ g ∈ pLowerCentralSeries p G 0)

/-- *The graded deviation of an arbitrary endomorphism is the graded map minus the identity.* Every
continuous endomorphism {lean}`θ` is congruent to the identity modulo $`\lambda_0 = G`, and its
deviation in degree {lean}`k` is $`D_k(x) = \theta_*(x) - x`, with the degrees $`0 + k` and
{lean}`k` identified. -/
theorem gradedCast_gradedDeviation_eq_gradedMap_sub (k : ℕ) (x : gradedPiece p G k) :
    gradedCast p G (zero_add k) (gradedDeviation θ hθc hθ k x) = gradedMap p θ hθc k x - x := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective k x
  rw [gradedDeviation_gradedMk, gradedCast_gradedMk, gradedMap_gradedMk, sub_eq_neg_add,
    ← gradedMk_inv, ← gradedMk_mul]
  rfl

/-- *The graded deviation of an arbitrary endomorphism in degree zero*: $`D_0(x) = \theta_*(x) - x`.
-/
theorem gradedDeviation_zero_eq_gradedMap_sub (x : gradedPiece p G 0) :
    gradedDeviation θ hθc hθ 0 x = gradedMap p θ hθc 0 x - x := by
  have h := gradedCast_gradedDeviation_eq_gradedMap_sub θ hθc hθ 0 x
  rwa [gradedCast_rfl] at h

/-- *The graded deviation of an arbitrary endomorphism in degree one*: $`D_1(x) = \theta_*(x) - x`.
-/
theorem gradedDeviation_one_eq_gradedMap_sub (x : gradedPiece p G 1) :
    gradedDeviation θ hθc hθ 1 x = gradedMap p θ hθc 1 x - x := by
  have h := gradedCast_gradedDeviation_eq_gradedMap_sub θ hθc hθ 1 x
  rwa [gradedCast_rfl] at h

/-- *The Leibniz rule in degree zero for an arbitrary endomorphism*, with its quadratic correction:
$`D[x, y] = [D(x), y] - [D(y), x] + [D(x), D(y)]` for $`x, y \in gr_0(G)`. The correction
$`[D(x), D(y)]` is the bilinear expansion of $`[x + D(x), y + D(y)] - [x, y]`; for an endomorphism
congruent to the identity modulo $`\lambda_1` it vanishes, and the rule is
{name}`TauCeti.gradedDeviation_gradedBracket_zero`. -/
theorem gradedDeviation_gradedBracket_zero_zero (x y : gradedPiece p G 0) :
    gradedDeviation θ hθc hθ 1 (gradedBracket p G 0 0 x y) =
      gradedBracket p G 0 0 (gradedDeviation θ hθc hθ 0 x) y -
        gradedBracket p G 0 0 (gradedDeviation θ hθc hθ 0 y) x +
        gradedBracket p G 0 0 (gradedDeviation θ hθc hθ 0 x) (gradedDeviation θ hθc hθ 0 y) := by
  -- Skew-symmetry in degree zero, with both sides in `gr_1(G)`.
  have hswap : gradedBracket p G 0 0 x (gradedDeviation θ hθc hθ 0 y) =
      -gradedBracket p G 0 0 (gradedDeviation θ hθc hθ 0 y) x := by
    have h := gradedCast_gradedBracket_swap (gradedDeviation θ hθc hθ 0 y) x
    rwa [gradedCast_rfl] at h
  have hx : gradedMap p θ hθc 0 x = x + gradedDeviation θ hθc hθ 0 x := by
    rw [gradedDeviation_zero_eq_gradedMap_sub, add_sub_cancel]
  have hy : gradedMap p θ hθc 0 y = y + gradedDeviation θ hθc hθ 0 y := by
    rw [gradedDeviation_zero_eq_gradedMap_sub, add_sub_cancel]
  rw [gradedDeviation_one_eq_gradedMap_sub, gradedMap_gradedBracket_zero_zero, hx, hy]
  simp only [map_add, AddMonoidHom.add_apply]
  rw [hswap]
  abel

end DeviationZero

end TauCeti
