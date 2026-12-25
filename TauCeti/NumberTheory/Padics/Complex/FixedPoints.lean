/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction

import TauCeti.FieldTheory.Galois.AxSen
import TauCeti.NumberTheory.Padics.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ax–Sen–Tate theorem

Let $`L` be a field between $`\mathbb{Q}_p` and its algebraic closure {name}`PadicAlgCl` $`p`, and
let $`G_L = \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` act on $`\mathbb{C}_p` =
{forward_lean}`PadicComplex p` by the continuous extensions of its elements
({module}`TauCeti.NumberTheory.Padics.Complex.GaloisAction`). The *Ax–Sen–Tate theorem* computes the
fixed points: the elements of $`\mathbb{C}_p` fixed by $`G_L` are the closure of $`L` in
$`\mathbb{C}_p`, that is the completion of $`L`.

The closure cannot be dropped: for the field $`\mathbb{Q}_p(\mu_{p^{\infty}})` the fixed points form
its completion, which is strictly larger. When $`L` is finite over $`\mathbb{Q}_p` it is complete,
hence closed in $`\mathbb{C}_p`, and the fixed points are exactly $`L`; in particular the elements
of $`\mathbb{C}_p` fixed by $`G_{\mathbb{Q}_p}` are $`\mathbb{Q}_p`, so that $`\mathbb{C}_p` has no
transcendental Galois invariants.

By infinite Galois theory the closure of a subgroup $`H` of $`G_{\mathbb{Q}_p}` is the group $`G_L`,
with $`L` the fixed field of $`H`, and $`H` has the same fixed points as its closure, so the theorem
also computes the fixed points of every subgroup.

Every neighbourhood of $`1` in $`G_{\mathbb{Q}_p}` contains $`G_K` for some finite extension $`K` of
$`\mathbb{Q}_p`, and every element of {name}`PadicAlgCl` $`p` has an open stabilizer, so the
elements of $`\mathbb{C}_p` fixed by all $`\sigma` near $`1` are exactly those of
{forward_lean}`PadicAlgCl p`.

These are the specializations to $`E` = {forward_lean}`PadicAlgCl p`, whose completion is
$`\mathbb{C}_p`, of the general Ax–Sen–Tate theorems
{name}`TauCeti.fixedPoints_algEquiv_completion_eq_closure`,
{name}`TauCeti.fixedPoints_completion_eq_closure_fixedField` and
{name}`TauCeti.fixedPoints_algEquiv_completion_eq_range`
({module}`TauCeti.FieldTheory.Galois.AxSen`), which deduce them from the Ax–Sen lemma: a fixed point
is approximated by algebraic elements whose conjugates are close to them, hence by elements of $`L`.

## Main results

* {forward}`PadicComplex.fixedPoints_algEquiv_eq_closure`: the fixed points of $`G_L` in
  $`\mathbb{C}_p` are the closure of $`L`.
* {forward}`PadicComplex.fixedPoints_eq_closure_fixedField`: the fixed points of a subgroup $`H` of
  $`G_{\mathbb{Q}_p}` are the closure of the fixed field of $`H`.
* {forward}`PadicComplex.fixedPoints_algEquiv_eq_range`: for $`K` finite over $`\mathbb{Q}_p`, the
  fixed points of $`G_K` in $`\mathbb{C}_p` are $`K`.
* {forward}`PadicComplex.mem_range_coe_iff_eventually_smul_eq`: an element of $`\mathbb{C}_p` lies
  in {forward_lean}`PadicAlgCl p` exactly when it is fixed by all $`\sigma` near $`1`.
* {forward}`PadicComplex.eventually_smul_comm`: every algebraic scalar $`a` of
  {forward_lean}`PadicAlgCl p` eventually commutes with the Galois action on $`\mathbb{C}_p`
  near $`1`.
* {forward}`PadicComplex.exists_mem_fixedField_of_forall_smul_eq`: every element of $`\mathbb{C}_p`
  fixed by an open subgroup $`H \le \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`
  lies in {name}`IntermediateField.fixedField` of $`H`.
* {forward}`PadicComplex.eventually_smul_algHom_apply`,
  {forward}`PadicComplex.eventually_comap_smul_algHom_apply`: for any $`\mathbb{Q}_p`-algebra
  homomorphism $`\gamma` from $`R` to $`\mathbb{C}_p`, the image $`\gamma r` of an element algebraic
  over $`\mathbb{Q}_p` is fixed by
  $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` near $`1` (and for an algebraic
  $`\mathbb{Q}_p`-algebra, every $`\gamma r` is fixed along any
  $`\operatorname{comap}(j, \mathcal{N}(1))`).

## References

* J. Ax, _Zeros of polynomials over local fields — the Galois action_, J. Algebra 15 (1970),
  417–428.
* J. Tate, _p-divisible groups_, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.
* J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, §4.1.2, Proposition
  4.9.
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_ (2009), §2.1,
  Proposition 2.1.2.

## Provenance

{forward}`PadicComplex.exists_mem_fixedField_of_forall_smul_eq` is adapted from
the source's corresponding lemma (the file src/Lib/PadicHodge/TateSen.lean) in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open UniformSpace.Completion Topology

namespace PadicComplex

variable {p : ℕ} [hp : Fact p.Prime]

/-- *The Ax–Sen–Tate theorem.* For every field {lean}`L` between $`\mathbb{Q}_p` and
{lean}`PadicAlgCl p`, the elements of $`\mathbb{C}_p` fixed by {lean}`Gal(PadicAlgCl p / L)` are the
closure of {lean}`L` in $`\mathbb{C}_p`. -/
theorem fixedPoints_algEquiv_eq_closure (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    MulAction.fixedPoints (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) ℂ_[p] =
      closure (Set.range fun a : L ↦ ((a : PadicAlgCl p) : ℂ_[p])) :=
  TauCeti.fixedPoints_algEquiv_completion_eq_closure hp.out (PadicAlgCl.norm_p_lt_one p)

/-- *The Ax–Sen–Tate theorem for subgroups.* For a subgroup {lean}`H` of
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`, the elements of $`\mathbb{C}_p`
fixed by {lean}`H` are the closure in $`\mathbb{C}_p` of the fixed field of {lean}`H`. -/
theorem fixedPoints_eq_closure_fixedField (H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    MulAction.fixedPoints H ℂ_[p] =
      closure (Set.range fun a : IntermediateField.fixedField H ↦
        ((a : PadicAlgCl p) : ℂ_[p])) :=
  TauCeti.fixedPoints_completion_eq_closure_fixedField hp.out (PadicAlgCl.norm_p_lt_one p) H

/-- *The Ax–Sen–Tate theorem for finite extensions.* For a finite extension {lean}`K` of
$`\mathbb{Q}_p` inside {lean}`PadicAlgCl p`, the elements of $`\mathbb{C}_p` fixed by
{lean}`Gal(PadicAlgCl p / K)` are the elements of {lean}`K`. -/
theorem fixedPoints_algEquiv_eq_range (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] :
    MulAction.fixedPoints (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p] =
      Set.range fun a : K ↦ ((a : PadicAlgCl p) : ℂ_[p]) :=
  TauCeti.fixedPoints_algEquiv_completion_eq_range ℚ_[p] hp.out (PadicAlgCl.norm_p_lt_one p)

/-- *The elements of $`\mathbb{C}_p` fixed near $`1` are the algebraic ones.* An element of
$`\mathbb{C}_p` lies in {lean}`PadicAlgCl p` exactly when it is fixed by every $`\sigma` in some
neighbourhood of $`1` in $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`, that
is, by some open subgroup. -/
theorem mem_range_coe_iff_eventually_smul_eq {x : ℂ_[p]} :
    x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ↔
      ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • x = x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    filter_upwards [(stabilizer_isOpen_of_isIntegral y).mem_nhds (one_mem _)] with σ hσ
    rw [algEquiv_smul_coe, ← AlgEquiv.smul_def, MulAction.mem_stabilizer_iff.mp hσ]
  · -- Some finite extension `E` of `ℚ_p` has all of `Gal(PadicAlgCl p / E)` fixing `x`.
    obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp hx
    have hxE : x ∈ MulAction.fixedPoints (PadicAlgCl p ≃ₐ[E] PadicAlgCl p) ℂ_[p] := fun σ ↦ by
      rw [← algEquiv_restrictScalars_smul (R := ℚ_[p])]
      exact hE ((E.mem_fixingSubgroup_iff _).2 fun a ha ↦ σ.commutes ⟨a, ha⟩)
    obtain ⟨a, rfl⟩ := (fixedPoints_algEquiv_eq_range E).subset hxE
    exact ⟨a, rfl⟩

/-- Every algebraic scalar {lean}`a : PadicAlgCl p` eventually commutes with the Galois action on
$`\mathbb{C}_p` near $`1`. -/
theorem eventually_smul_comm (a : PadicAlgCl p) (c : ℂ_[p]) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • (a • c) = a • (σ • c) := by
  filter_upwards [mem_range_coe_iff_eventually_smul_eq.1 ⟨a, rfl⟩] with σ ha
  simp only [Algebra.smul_def, algEquiv_smul_mul, ← coe_eq, ha]

/-- If $`H \le \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` is an open subgroup
({forward_lean}`(H : Set _) ∈ 𝓝 1`), then every $`x \in \mathbb{C}_p` fixed by {lean}`H` lies in
{lean}`IntermediateField.fixedField H`. -/
theorem exists_mem_fixedField_of_forall_smul_eq
    (H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hH : (H : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ∈ 𝓝 1)
    {x : ℂ_[p]} (hx : ∀ σ ∈ H, σ • x = x) :
    ∃ a ∈ IntermediateField.fixedField H, ((a : PadicAlgCl p) : ℂ_[p]) = x := by
  obtain ⟨a, rfl⟩ := mem_range_coe_iff_eventually_smul_eq.mpr
    (Filter.mem_of_superset hH fun σ hσ ↦ hx σ hσ)
  refine ⟨a, (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦
    UniformSpace.Completion.coe_injective (α := PadicAlgCl p) ?_, rfl⟩
  calc ((σ a : PadicAlgCl p) : ℂ_[p])
      = σ • ((a : PadicAlgCl p) : ℂ_[p]) :=
        (UniformSpace.Completion.algEquiv_smul_coe σ a).symm
    _ = ((a : PadicAlgCl p) : ℂ_[p]) := hx σ hσ

/-- For any $`\mathbb{Q}_p`-algebra homomorphism $`\gamma` from $`R` to $`\mathbb{C}_p`, the image
{lean}`γ r` of an element {lean}`r` algebraic over $`\mathbb{Q}_p` is fixed by all elements of
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` near $`1`. -/
theorem eventually_smul_algHom_apply {R : Type*} [Ring R] [Algebra ℚ_[p] R]
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) {r : R} (hr : IsAlgebraic ℚ_[p] r) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • γ r = γ r :=
  mem_range_coe_iff_eventually_smul_eq.mp (mem_range_coe_algHom γ hr)

/-- Pullback of {name}`eventually_smul_algHom_apply` along a map
$`j \colon \Gamma \to \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`: for an
algebraic $`\mathbb{Q}_p`-algebra {lean}`R` and $`\gamma` from $`R` to $`\mathbb{C}_p`, every
{lean}`γ r` is fixed by $`j(g)` eventually along $`\operatorname{comap}(j, \mathcal{N}(1))`. -/
theorem eventually_comap_smul_algHom_apply {Γ R : Type*} [Ring R] [Algebra ℚ_[p] R]
    [Algebra.IsAlgebraic ℚ_[p] R] (j : Γ → (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) (r : R) :
    ∀ᶠ g in Filter.comap j (𝓝 1), j g • γ r = γ r :=
  (eventually_smul_algHom_apply γ (Algebra.IsAlgebraic.isAlgebraic r)).comap j

end PadicComplex
