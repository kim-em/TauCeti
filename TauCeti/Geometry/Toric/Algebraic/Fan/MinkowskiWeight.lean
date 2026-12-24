/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.LatticeNormal
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Minkowski weights of a fan

A _Minkowski weight_ of codimension $`j` on a fan $`\Phi` is an integer function $`c` on the cones
of codimension $`j` that is balanced at every cone $`\tau` of codimension $`j + 1`: for every
integral character $`u` vanishing on $`\tau`,

  $`\sum_{\sigma \supset \tau} c(\sigma) \langle u, n_{\sigma,\tau}\rangle = 0`,

the sum running over the cones of codimension $`j` containing $`\tau`, where $`n_{\sigma,\tau}` is a
lattice normal of $`\sigma` along its facet $`\tau` ({name}`TauCeti.Toric.IsLatticeNormal`). For a
complete fan, Fulton and Sturmfels identify the Minkowski weights of codimension $`j` with the
operational Chow group $`A^j` of the toric variety, by evaluating a class on the orbit closures of
the cones of codimension $`j`. Weights depend only on the fan, never on a coefficient field.

The Minkowski weights of codimension $`j` are the joint kernel of the integer linear functionals
{forward_lean (ns := TauCeti.Toric.Fan)}`balancing Φ j τ u`, over all cones $`\tau` of codimension
$`j + 1` and all characters $`u` vanishing on $`N_{\tau}`, so they form a $`\mathbb{Z}`-submodule
of the integer functions on the cones of codimension $`j`.

## Main declarations

* {forward}`TauCeti.Toric.Fan.ConeOfCodim`: the cones of a fan of a given codimension.
* {forward}`TauCeti.Toric.Fan.balancing`: the integer linear functional
  $`c \mapsto \sum_{\sigma \supset \tau} c(\sigma) \langle u, n_{\sigma,\tau}\rangle` attached to a
  cone $`\tau` and a character $`u`.
* {forward}`TauCeti.Toric.Fan.balancing_apply_of_isLatticeNormal`: at a cone of codimension $`j + 1`
  and a character vanishing on it, the balancing functional may be computed with any lattice
  normals.
* {forward}`TauCeti.Toric.Fan.minkowskiWeights`: the $`\mathbb{Z}`-submodule of Minkowski weights of
  codimension $`j`, with membership {forward}`TauCeti.Toric.Fan.mem_minkowskiWeights` and
  extensionality {forward}`TauCeti.Toric.Fan.minkowskiWeights_ext`.

## References

* W. Fulton and B. Sturmfels, _Intersection theory on toric varieties_, Topology 36 (1997),
  §1 and §2, in particular Proposition 1.4 and Theorem 2.1.
-/

public section

open Module

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

/-- A cone of codimension {lean}`j` of a fan: a cone of the fan whose real span has codimension
{lean}`j` in the ambient real vector space. -/
abbrev ConeOfCodim (j : ℕ) : Type _ :=
  {σ : Φ.cones // finrank ℝ (Submodule.span ℝ (σ.val : Set V)) + j = finrank ℝ V}

/-- The _balancing functional_ of a cone {lean}`τ` and an integral character {lean}`u`: the integer
linear functional
$`c \mapsto \sum_{\sigma \supset \tau} c(\sigma) \langle u, n_{\sigma,\tau}\rangle` on integer
functions on the cones of codimension {lean}`j`, the sum running over the cones of codimension
{lean}`j` containing {lean}`τ`. -/
noncomputable def balancing (j : ℕ) (τ : PointedCone ℝ V) (u : N →+ ℤ) :
    (Φ.ConeOfCodim j → ℤ) →ₗ[ℤ] ℤ :=
  letI := Fintype.ofFinite (Φ.ConeOfCodim j)
  open Classical in
  ∑ σ : Φ.ConeOfCodim j with τ ≤ σ.val.val, u (latticeNormal i τ σ.val.val) • LinearMap.proj σ

variable {Φ} {j : ℕ}

/-- The balancing functional evaluated on a weight, for any enumeration of the cones of
codimension {lean}`j`. -/
theorem balancing_apply [Fintype (Φ.ConeOfCodim j)] (τ : PointedCone ℝ V) (u : N →+ ℤ)
    [DecidablePred fun σ : Φ.ConeOfCodim j ↦ τ ≤ σ.val.val] (c : Φ.ConeOfCodim j → ℤ) :
    Φ.balancing j τ u c = ∑ σ with τ ≤ σ.val.val, c σ * u (latticeNormal i τ σ.val.val) := by
  classical
  rw [balancing, LinearMap.sum_apply]
  exact Finset.sum_congr (by ext; simp) fun σ _ ↦ by simp [mul_comm]

/-- At a cone {lean}`τ` of codimension $`j + 1` and a character {lean}`u` vanishing on {lean}`τ`,
the balancing functional may be computed with any lattice normals $`n \sigma` of the cones
$`\sigma \supset \tau` along {lean}`τ`: the value does not depend on the choice made by
{name}`TauCeti.Toric.latticeNormal`. -/
theorem balancing_apply_of_isLatticeNormal [Fintype (Φ.ConeOfCodim j)]
    (τ : Φ.ConeOfCodim (j + 1)) {u : N →+ ℤ} (hu : coneSublattice i τ.val.val ≤ u.ker)
    (n : Φ.ConeOfCodim j → N) (hn : ∀ σ : Φ.ConeOfCodim j, τ.val.val ≤ σ.val.val →
      IsLatticeNormal i τ.val.val σ.val.val (n σ))
    [DecidablePred fun σ : Φ.ConeOfCodim j ↦ τ.val.val ≤ σ.val.val] (c : Φ.ConeOfCodim j → ℤ) :
    Φ.balancing j τ.val.val u c = ∑ σ with τ.val.val ≤ σ.val.val, c σ * u (n σ) := by
  rw [balancing_apply]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hτσ := (Finset.mem_filter.1 hσ).2
  have hσr := (Φ.isToricCone σ.val.property).rational
  have hτr := (Φ.isToricCone τ.val.property).rational
  have hdim : finrank ℝ (Submodule.span ℝ (τ.val.val : Set V)) + 1 =
      finrank ℝ (Submodule.span ℝ (σ.val.val : Set V)) := by
    have := τ.property
    have := σ.property
    omega
  rw [(isLatticeNormal_latticeNormal Φ.lattice hσr hτr hτσ hdim).apply_eq
    (Φ.isFaceOf_of_le σ.val.property τ.val.property hτσ) (hn σ hτσ) hu]

variable (Φ j) in
/-- The _Minkowski weights_ of codimension {lean}`j` of a fan: the integer functions on the cones of
codimension {lean}`j` annihilated by the balancing functional of every cone $`\tau` of codimension
$`j + 1` and every integral character vanishing on $`\tau`. -/
noncomputable def minkowskiWeights : Submodule ℤ (Φ.ConeOfCodim j → ℤ) :=
  ⨅ τ : Φ.ConeOfCodim (j + 1), ⨅ u : {u : N →+ ℤ // coneSublattice i τ.val.val ≤ u.ker},
    LinearMap.ker (Φ.balancing j τ.val.val u)

/-- An integer function on the cones of codimension {lean}`j` is a Minkowski weight exactly when
every balancing sum vanishes. -/
theorem mem_minkowskiWeights {c : Φ.ConeOfCodim j → ℤ} :
    c ∈ Φ.minkowskiWeights j ↔ ∀ τ : Φ.ConeOfCodim (j + 1), ∀ u : N →+ ℤ,
      coneSublattice i τ.val.val ≤ u.ker → Φ.balancing j τ.val.val u c = 0 := by
  simp [minkowskiWeights]

/-- Two Minkowski weights are equal if their values on all cones of codimension {lean}`j` agree. -/
theorem minkowskiWeights_ext {c d : Φ.minkowskiWeights j}
    (h : ∀ σ : Φ.ConeOfCodim j, (c : Φ.ConeOfCodim j → ℤ) σ = (d : Φ.ConeOfCodim j → ℤ) σ) :
    c = d :=
  Subtype.ext (funext h)

end TauCeti.Toric.Fan
