/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.CompactOpen
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p` pullback representation of a measure-preserving group action

Let a group $`G` act on a measurable space $`X`, preserving a measure $`\mu`:
$`h_\mu : \forall g, \operatorname{MeasurePreserving}(g \cdot \cdot, \mu, \mu)`. For $`1 \le p` and
a normed space $`E`, the *$`L^p` pullback (Koopman) representation*
$`\operatorname{lpKoopman}(\Bbbk, E, p, \mu, h_\mu) : \operatorname{ContRepresentation}(\Bbbk, G, \operatorname{Lp}(E, p, \mu))`
sends $`g` to the pullback along $`x \mapsto g^{-1} \cdot x`, so that
$`(\pi(g) f)(x) = f (g^{-1} \cdot x)` almost everywhere ({forward}`TauCeti.coeFn_lpKoopman`). It is
the restriction of the monoid pullback representation {name}`TauCeti.lpPullback` of $`G^{mop}` along
$`g \mapsto op g^{-1}`, so $`\pi(g) = C_{g^{-1}}`
({forward}`TauCeti.lpKoopman_apply_eq_lpPullback`). The inverse makes $`g \mapsto \pi(g)` a
homomorphism, $`\pi(g h) = \pi(g) \circ \pi(h)`, and each $`\pi(g)` is an isometry
({forward}`TauCeti.norm_lpKoopman_apply`), so the representation on $`L^2` is unitary
({forward}`TauCeti.isUnitary_lpKoopman`, {forward}`TauCeti.star_lpKoopman`). These need no topology
on $`G` or $`X` and no finiteness of $`\mu`. The scalar representation on
{forward_lean (ns := TauCeti)}`MeasureTheory.Lp ℂ p μ` is
$`\operatorname{lpKoopman}(\mathbb{C}, \mathbb{C}, p, \mu, h_\mu)`, and the left regular
representation
{name (scope := "TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic")}`MeasureTheory.Measure.leftRegular`
is the case of a group acting on itself by left multiplication.

For a continuous action of a group with continuous inversion on an R₁ space with its Borel
σ-algebra, a measure $`\mu` inner regular for compact sets on sets of finite measure and locally
finite, and $`p \ne \infty`, the orbit maps $`g \mapsto \pi(g) f` are continuous
({forward}`TauCeti.continuous_lpKoopman_apply`), by Mathlib's
{name (full := MeasureTheory.Lp.compMeasurePreserving_continuous)}`Lp.compMeasurePreserving_continuous`.

## Main definitions

* $`\operatorname{lpKoopman}(\Bbbk, E, p, \mu, h_\mu)`: the representation
  $`g \mapsto (f \mapsto f \circ (g^{-1} \cdot \cdot))` on $`\operatorname{Lp}(E, p, \mu)`.

## Main results

* {forward}`TauCeti.lpKoopman_eq_one_of_forall_smul_eq`: if $`g` fixes every point then $`\pi(g)` is
  the identity; in particular, for a trivial action every $`\pi(g)` is the identity.
* {forward}`TauCeti.mem_invariants_lpKoopman_iff`: the invariant vectors are the classes $`f` with
  $`f (g \cdot x) = f x` almost everywhere, for every $`g`.
* {forward}`TauCeti.lpKoopman_apply_eq_lpPullback`: $`\pi(g) = C_{g^{-1}}`.
-/

public section

namespace TauCeti

open MeasureTheory MulOpposite
open scoped ENNReal

variable {G X 𝕜 E : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)

variable (𝕜 E) in
/-- The $`L^p` pullback representation of a measure-preserving group action:
$`\pi(g) f = f \circ (g^{-1} \cdot \cdot)`. -/
noncomputable def lpKoopman : ContRepresentation 𝕜 G (Lp E p μ) :=
  (lpPullback 𝕜 E p μ hμ).restrict (MulEquiv.inv' G).toMonoidHom

variable {p μ hμ}

/-- $`\pi(g) = C_{g^{-1}}`: the group representation is the monoid pullback representation of
$`G^{mop}` restricted along $`g \mapsto op g^{-1}`. -/
theorem lpKoopman_apply_eq_lpPullback (g : G) :
    lpKoopman 𝕜 E p μ hμ g = lpPullback 𝕜 E p μ hμ (op g⁻¹) :=
  ContRepresentation.restrict_apply _ _ g

/-- $`\pi(g)` is the pullback along $`x \mapsto g^{-1} \cdot x`. -/
theorem lpKoopman_apply (g : G) (f : Lp E p μ) :
    lpKoopman 𝕜 E p μ hμ g f = Lp.compMeasurePreserving (g⁻¹ • ·) (hμ g⁻¹) f := by
  rw [lpKoopman_apply_eq_lpPullback, lpPullback_apply, unop_op]

/-- $`(\pi(g) f)(x) = f (g^{-1} \cdot x)` for almost every $`x`. -/
theorem coeFn_lpKoopman (g : G) (f : Lp E p μ) :
    lpKoopman 𝕜 E p μ hμ g f =ᵐ[μ] fun x ↦ f (g⁻¹ • x) := by
  simpa only [lpKoopman_apply_eq_lpPullback, unop_op] using coeFn_lpPullback (op g⁻¹) f

/-- *The invariants of the pullback representation.* A class $`f \in L^p` is fixed by every
$`\pi(g)` exactly when $`f (g \cdot x) = f x` for almost every $`x`, for every $`g`. -/
theorem mem_invariants_lpKoopman_iff {f : Lp E p μ} :
    f ∈ (lpKoopman 𝕜 E p μ hμ).invariants ↔ ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f := by
  rw [← mem_invariants_lpPullback_iff (𝕜 := 𝕜) (hμ := hμ), ContRepresentation.mem_invariants,
    ContRepresentation.mem_invariants]
  simp only [lpKoopman_apply_eq_lpPullback]
  exact ⟨fun h m ↦ by simpa only [inv_inv, op_unop] using h m.unop⁻¹, fun h g ↦ h _⟩

/-- Each $`\pi(g)` is an isometry. -/
@[simp]
theorem norm_lpKoopman_apply (g : G) (f : Lp E p μ) : ‖lpKoopman 𝕜 E p μ hμ g f‖ = ‖f‖ := by
  rw [lpKoopman_apply_eq_lpPullback, norm_lpPullback_apply]

/-- $`\pi(g^{-1})` moves {lean}`f` as far as $`\pi(g)` does:
$`\|\pi(g^{-1}) f - f\| = \|\pi(g) f - f\|`. -/
theorem norm_lpKoopman_inv_apply_sub (g : G) (f : Lp E p μ) :
    ‖lpKoopman 𝕜 E p μ hμ g⁻¹ f - f‖ = ‖lpKoopman 𝕜 E p μ hμ g f - f‖ := by
  rw [← norm_lpKoopman_apply (𝕜 := 𝕜) (hμ := hμ) g, map_sub, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self, norm_sub_rev]

/-- If {lean}`g` fixes every point, then $`\pi(g)` is the identity. -/
theorem lpKoopman_eq_one_of_forall_smul_eq {g : G} (h : ∀ x : X, g • x = x) :
    lpKoopman 𝕜 E p μ hμ g = 1 := by
  ext f : 1
  refine Lp.ext ((coeFn_lpKoopman g f).trans (.of_forall fun x ↦ ?_))
  simp [inv_smul_eq_iff.2 (h x).symm]

/-- The $`L^2` pullback representation of a measure-preserving action is unitary. -/
theorem isUnitary_lpKoopman {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : (lpKoopman 𝕜 E 2 μ hμ).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  exact norm_lpKoopman_apply

/-- On a Hilbert space {lean}`E`, the operator {name}`star` of the $`L^2` pullback by {lean}`g` is
the pullback by $`g^{-1}`. -/
@[simp]
theorem star_lpKoopman {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (g : G) : star (lpKoopman 𝕜 E 2 μ hμ g) = lpKoopman 𝕜 E 2 μ hμ g⁻¹ :=
  isUnitary_lpKoopman.star_eq_inv g

/-- For a continuous action of a group with continuous inversion on an R₁ space, with a measure that
is inner regular for compact sets on sets of finite measure and locally finite, and $`p \ne \infty`,
the orbit map $`g \mapsto \pi(g) f` is continuous. -/
theorem continuous_lpKoopman_apply [TopologicalSpace G] [ContinuousInv G]
    [TopologicalSpace X] [BorelSpace X] [R1Space X] [ContinuousSMul G X]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (f : Lp E p μ) :
    Continuous fun g : G ↦ lpKoopman 𝕜 E p μ hμ g f := by
  let φ : C(G × X, X) := ⟨fun q ↦ q.1⁻¹ • q.2, by fun_prop⟩
  have hcurry (g : G) : ⇑(φ.curry g) = (g⁻¹ • ·) := by
    ext x
    simp [φ]
  have h := (continuous_const (y := f)).compMeasurePreservingLp φ.curry.continuous
    (fun g ↦ hcurry g ▸ hμ g⁻¹) hp
  simp only [hcurry] at h
  simpa only [lpKoopman_apply] using h

end TauCeti
