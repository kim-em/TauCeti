/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.RestrictScalars
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces of Hodge–Tate maps under restriction of scalars

For a commutative $`R_0`-algebra $`R` with $`\operatorname{PadicAlgCl}(p) \otimes_{R_0} R` totally
split over {name}`PadicAlgCl` $`p` and an $`R`-linear representation $`\rho` of a monoid $`\Gamma`
on $`T`, this file decomposes the eigenspace of $`\zeta \in R` with eigenvalue $`w \in \mathbb{C}_p`
inside the weight-$`u` Hodge–Tate space
$`\operatorname{hodgeTateMaps}(j, \operatorname{restrictScalars}(\rho, R_0), \gamma_0, u)` (for a
ring homomorphism $`\gamma_0` from $`R_0` to $`\mathbb{C}_p` compatible with the structure map
$`\operatorname{algebraMap} : R_0 \to \operatorname{PadicAlgCl}(p)`), and derives
$`\mathbb{C}_p`-span dimension bounds and exact dimension formulas for weight-$`u`
$`\zeta`-eigenforms.

## Main definitions and results

* {forward}`PadicComplex.hodgeTateMaps.smulEigenspace`,
  {forward}`PadicComplex.hodgeTateMaps.mem_smulEigenspace_iff`: the {name}`PadicAlgCl`
  $`p`-submodule of
  $`\operatorname{hodgeTateMaps}(j, \operatorname{restrictScalars}(\rho, R_0), \gamma_0, u)`
  consisting of maps $`f` satisfying $`f(\zeta \cdot t) = w \cdot f(t)` for all $`t : T`, and its
  membership characterization.
* {forward}`PadicComplex.hodgeTateMaps.forall_apply_smul_eq_iff`: a weight-$`u` Hodge–Tate map
  satisfies $`f(\zeta \cdot t) = w \cdot f(t)` for all $`t` if and only if its
  {name (full := PadicComplex.hodgeTateMaps.restrictScalarsEquiv)}`restrictScalarsEquiv` component
  vanishes at every $`\varphi`, an $`R_0`-algebra homomorphism from $`R` to {name}`PadicAlgCl` $`p`,
  with $`(\varphi \zeta : \mathbb{C}_p) \ne w`.
* {forward}`PadicComplex.hodgeTateMaps.smulEigenspaceEquiv`,
  {forward}`PadicComplex.hodgeTateMaps.smulEigenspaceEquiv_apply`,
  {forward}`PadicComplex.hodgeTateMaps.restrictScalarsEquiv_smulEigenspaceEquiv_symm`,
  {forward}`PadicComplex.hodgeTateMaps.smulEigenspaceEquiv_symm_apply`: {name}`PadicAlgCl`
  $`p`-linear equivalence identifying $`\operatorname{smulEigenspace}(u, \zeta, w)` with the product
  of the weight-$`u` Hodge–Tate spaces at embeddings $`\varphi` with
  $`(\varphi \zeta : \mathbb{C}_p) = w`, together with evaluation lemmas in both directions.
* {forward}`PadicComplex.hodgeTateMaps.finite_smulEigenspace`,
  {forward}`PadicComplex.hodgeTateMaps.finrank_smulEigenspace`: finite-dimensionality and exact
  {name}`PadicAlgCl` $`p`-dimension of $`\operatorname{smulEigenspace}(u, \zeta, w)` as the sum of
  {name}`PadicComplex.hodgeTateJump` over $`\{\varphi \mid (\varphi \zeta : \mathbb{C}_p) = w\}`,
  assuming finite-dimensionality at those embeddings.
* {forward}`PadicComplex.finrank_span_le_sum_hodgeTateJump_of_apply_smul_eq`: any set of weight-$`u`
  Hodge–Tate maps satisfying $`f(\zeta \cdot t) = w \cdot f(t)` spans over $`\mathbb{C}_p` a space
  of dimension at most
  $`\sum_{\varphi : (\varphi \zeta : \mathbb{C}_p) = w} \operatorname{hodgeTateJump}(j, \rho, \operatorname{algebraMap} \circ \varphi, u)`,
  assuming finite-dimensionality at those embeddings.
* {forward}`PadicComplex.finrank_span_smulEigenspace`: when the range of $`j` is a neighbourhood of
  $`1` and assuming finite-dimensionality at those embeddings, the $`\mathbb{C}_p`-span of the full
  eigenspace attains this bound with equality.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque 223 (1994), Exp. III.
* O. Brinon, B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009).

## Provenance

Adapted and generalized from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean][HodgeTateJumps]
(the source's lemma summing Hodge–Tate jumps over embeddings).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HodgeTateJumps]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean
-/

public section

open Topology Filter Module
open scoped TensorProduct

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R₀ R T : Type*} [Monoid Γ] [CommRing R₀] [CommRing R]
  [Algebra R₀ R] [AddCommMonoid T] [Module R₀ T] [Module R T] [IsScalarTower R₀ R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ₀ : R₀ →+* ℂ_[p]}

/-- The {lean}`PadicAlgCl p`-submodule of weight-{lean}`u` Hodge–Tate maps for
{lean}`ρ.restrictScalars R₀` on which scalar multiplication by $`\zeta : R` acts as multiplication
by $`w : \mathbb{C}_p`. -/
def hodgeTateMaps.smulEigenspace (u : ℤ) (ζ : R) (w : ℂ_[p]) :
    Submodule (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) where
  carrier := {f | ∀ t : T, f.val (ζ • t) = w * f.val t}
  add_mem' hf hg t := by simp [hf t, hg t, mul_add]
  zero_mem' t := by simp
  smul_mem' c f hf t := by
    simp only [Submodule.coe_smul_of_tower, LinearMap.smul_apply, Algebra.smul_def, hf t]
    ring

/-- Membership in
{lean}`hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w`. -/
@[simp]
theorem hodgeTateMaps.mem_smulEigenspace_iff (u : ℤ) (ζ : R) (w : ℂ_[p])
    {f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u} :
    f ∈ hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w ↔
      ∀ t : T, f.val (ζ • t) = w * f.val t :=
  Iff.rfl

section Split

variable [Algebra R₀ (PadicAlgCl p)]
  [RingHomCompTriple (algebraMap R₀ (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p]) γ₀]
  [Fintype (R →ₐ[R₀] PadicAlgCl p)]
  [Algebra.IsFiniteSplit (PadicAlgCl p) (PadicAlgCl p ⊗[R₀] R)]

/-- Under restriction of scalars for a totally split algebra {lean}`PadicAlgCl p ⊗[R₀] R`, a
weight-{lean}`u` Hodge–Tate map satisfies $`f(\zeta \cdot t) = w \cdot f(t)` for all $`t` if and
only if its {name (full := PadicComplex.hodgeTateMaps.restrictScalarsEquiv)}`restrictScalarsEquiv`
component vanishes at every embedding $`\varphi`, an $`R_0`-algebra homomorphism from $`R` to
{name}`PadicAlgCl` $`p`, with $`(\varphi \zeta : \mathbb{C}_p) \ne w`. -/
theorem hodgeTateMaps.forall_apply_smul_eq_iff (u : ℤ) (ζ : R) (w : ℂ_[p])
    (f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :
    (∀ t : T, f.val (ζ • t) = w * f.val t) ↔
      ∀ φ : R →ₐ[R₀] PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) ≠ w →
        hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f φ = 0 := by
  set g := hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f
  have hsum (t : T) : f.val t = ∑ φ : R →ₐ[R₀] PadicAlgCl p, (g φ).val t := by
    simpa [g] using hodgeTateMaps.restrictScalarsEquiv_symm_apply (R₀ := R₀) (j := j) (ρ := ρ)
      (γ₀ := γ₀) u g t
  refine ⟨fun hf φ hφ ↦ ?_, fun hg t ↦ ?_⟩
  · ext t
    have hmul : (algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) - w) * (g φ).val t = 0 := by
      refine Fintype.linearIndependent_iff.mp
        (TauCeti.linearIndependent_algebraMap_comp_algHom (R₀ := R₀) (R := R) (K := PadicAlgCl p)
          (L := ℂ_[p]))
        (fun ψ ↦ (algebraMap (PadicAlgCl p) ℂ_[p] (ψ ζ) - w) * (g ψ).val t) ?_ φ
      ext r
      rw [Pi.zero_apply, ← sub_eq_zero.mpr (hf (r • t)), Finset.sum_apply, hsum, hsum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [(g ψ).val.map_smulₛₗ ζ (r • t), (g ψ).val.map_smulₛₗ r t]
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, RingHom.comp_apply,
        RingHom.coe_coe]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hφ)
  · rw [hsum (ζ • t), hsum t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
    · rw [(g φ).val.map_smulₛₗ ζ t]; simp [hφ]
    · simp [hg φ hφ]

open Classical in
/-- {lean}`PadicAlgCl p`-linear equivalence identifying the {lean}`ζ`-eigenspace of weight-{lean}`u`
Hodge–Tate maps for {lean}`ρ.restrictScalars R₀` with the product of the weight-{lean}`u` Hodge–Tate
spaces over all embeddings $`\varphi`, an $`R_0`-algebra homomorphism from $`R` to
{name}`PadicAlgCl` $`p`, satisfying $`(\varphi \zeta : \mathbb{C}_p) = w`. -/
noncomputable def hodgeTateMaps.smulEigenspaceEquiv (u : ℤ) (ζ : R) (w : ℂ_[p]) :
    hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w ≃ₗ[PadicAlgCl p]
      ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
        hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u :=
  ((hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u).ofSubmodules
      (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w)
      (⨅ φ ∈ ({φ : R →ₐ[R₀] PadicAlgCl p | algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}ᶜ : Set _),
        LinearMap.ker (LinearMap.proj (R := PadicAlgCl p) φ)) <| by
      ext g
      simp only [Submodule.mem_map_equiv, hodgeTateMaps.mem_smulEigenspace_iff,
        hodgeTateMaps.forall_apply_smul_eq_iff, LinearEquiv.apply_symm_apply, Submodule.mem_iInf,
        Set.mem_compl_iff, Set.mem_ofPred_eq, LinearMap.mem_ker, LinearMap.proj_apply]).trans
    (LinearMap.iInfKerProjEquiv (PadicAlgCl p) _
      (I := {φ : R →ₐ[R₀] PadicAlgCl p | algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w})
      (J := {φ : R →ₐ[R₀] PadicAlgCl p | algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}ᶜ)
      disjoint_compl_right (by simp))

/-- The forward map of {name}`hodgeTateMaps.smulEigenspaceEquiv` restricts
{name (full := PadicComplex.hodgeTateMaps.restrictScalarsEquiv)}`restrictScalarsEquiv` to embeddings
{lean}`φ` with $`(\varphi \zeta : \mathbb{C}_p) = w`. -/
@[simp]
theorem hodgeTateMaps.smulEigenspaceEquiv_apply (u : ℤ) (ζ : R) (w : ℂ_[p])
    (f : hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w)
    (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :
    hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w f φ =
      hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f.val φ.val := by
  rfl

/-- The {name (full := PadicComplex.hodgeTateMaps.restrictScalarsEquiv)}`restrictScalarsEquiv`
components of
{lean}`(hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w).symm g`
agree with {lean}`g` at embeddings {lean}`φ` with {lean}`(φ ζ : ℂ_[p]) = w` and vanish elsewhere. -/
@[simp]
theorem hodgeTateMaps.restrictScalarsEquiv_smulEigenspaceEquiv_symm (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    (g : ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      hodgeTateMaps j ρ
        ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)
    (φ : R →ₐ[R₀] PadicAlgCl p) :
    hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u
        ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
          u ζ w).symm g).val φ =
      if h : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then g ⟨φ, h⟩ else 0 := by
  by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
  · simpa [hφ] using congrFun
      ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
        u ζ w).apply_symm_apply g) ⟨φ, hφ⟩
  · simp [hφ, (hodgeTateMaps.forall_apply_smul_eq_iff u ζ w _).mp
      ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
        u ζ w).symm g).property φ hφ]

/-- The inverse of {name}`hodgeTateMaps.smulEigenspaceEquiv` sums the component Hodge–Tate maps over
all embeddings $`\varphi` with $`(\varphi \zeta : \mathbb{C}_p) = w`. -/
@[simp]
theorem hodgeTateMaps.smulEigenspaceEquiv_symm_apply (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    (g : ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      hodgeTateMaps j ρ
        ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)
    (t : T) :
    ((((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w).symm g :
        hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w) :
        hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) : T →ₛₗ[γ₀] ℂ_[p]) t =
      ∑ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
        (g φ).val t := by
  rw [← (hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).symm_apply_apply
      ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
        u ζ w).symm g).val,
    hodgeTateMaps.restrictScalarsEquiv_symm_apply]
  have hterm :
      (fun φ : R →ₐ[R₀] PadicAlgCl p ↦
        (hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u
          ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
            u ζ w).symm g).val φ).val t) =
      fun φ ↦ if algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then
        if h : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then (g ⟨φ, h⟩).val t else 0
      else 0 := by
    ext φ
    rw [hodgeTateMaps.restrictScalarsEquiv_smulEigenspaceEquiv_symm]
    split_ifs <;> simp
  rw [hterm, ← Finset.sum_filter,
    Finset.sum_subtype (p := fun φ ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w)
      (Finset.univ.filter _) (by simp)]
  exact Finset.sum_congr rfl fun φ _ ↦ dite_eq_left φ.property

omit [Fintype (R →ₐ[R₀] PadicAlgCl p)] in
/-- The {lean}`ζ`-eigenspace
{lean}`hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w` is
finite-dimensional over {lean}`PadicAlgCl p`, assuming the Hodge–Tate spaces at embeddings with
$`(\varphi \zeta : \mathbb{C}_p) = w` are finite-dimensional over {lean}`PadicAlgCl p`. -/
theorem hodgeTateMaps.finite_smulEigenspace (u : ℤ) (ζ : R) (w : ℂ_[p])
    [Finite (R →ₐ[R₀] PadicAlgCl p)]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)] :
    Module.Finite (PadicAlgCl p)
      (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w) := by
  classical
  have := Fintype.ofFinite (R →ₐ[R₀] PadicAlgCl p)
  exact Module.Finite.equiv (hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).symm

/-- The {lean}`PadicAlgCl p`-dimension of the {lean}`ζ`-eigenspace
{lean}`hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w` equals the sum of
{name}`hodgeTateJump` over all embeddings $`\varphi`, an $`R_0`-algebra homomorphism from $`R` to
{name}`PadicAlgCl` $`p`, with $`(\varphi \zeta : \mathbb{C}_p) = w`, assuming the Hodge–Tate spaces
at embeddings with $`(\varphi \zeta : \mathbb{C}_p) = w` are finite-dimensional over
{lean}`PadicAlgCl p`. -/
theorem hodgeTateMaps.finrank_smulEigenspace (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)] :
    Module.finrank (PadicAlgCl p)
        (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w) =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  have (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :=
    Module.Free.of_divisionRing (PadicAlgCl p)
      (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)
  rw [(hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).finrank_eq, Module.finrank_pi_fintype]
  simp only [← hodgeTateJump_def]
  exact (Finset.sum_subtype (Finset.univ.filter _) (by simp)
    (fun φ : R →ₐ[R₀] PadicAlgCl p ↦
      hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)).symm

/-- Any set of weight-{lean}`u` Hodge–Tate maps for {lean}`ρ.restrictScalars R₀` satisfying
$`f(\zeta \cdot t) = w \cdot f(t)` spans over $`\mathbb{C}_p` a space of dimension at most the sum
of {name}`hodgeTateJump` over all embeddings $`\varphi`, an $`R_0`-algebra homomorphism from $`R` to
{name}`PadicAlgCl` $`p`, with $`(\varphi \zeta : \mathbb{C}_p) = w`, assuming the Hodge–Tate spaces
at embeddings with $`(\varphi \zeta : \mathbb{C}_p) = w` are finite-dimensional over
{lean}`PadicAlgCl p`. -/
theorem finrank_span_le_sum_hodgeTateJump_of_apply_smul_eq (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)]
    (F : Set (T →ₛₗ[γ₀] ℂ_[p]))
    (hF : ∀ f ∈ F, f ∈ hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ∧
      ∀ t : T, f (ζ • t) = w * f t) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] F) ≤
      ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  have := hodgeTateMaps.finite_smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  let E := hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  let M := E.map (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u).subtype
  have hfg : M.FG := (Module.Finite.iff_fg.mp inferInstance).map _
  have hfin : Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (M : Set (T →ₛₗ[γ₀] ℂ_[p]))) :=
    Module.Finite.of_fg (hfg.span (A := ℂ_[p]))
  have hle : Submodule.span ℂ_[p] F ≤ Submodule.span ℂ_[p] (M : Set (T →ₛₗ[γ₀] ℂ_[p])) :=
    Submodule.span_mono fun f hf ↦ ⟨⟨f, (hF f hf).left⟩, (hF f hf).right, rfl⟩
  calc Module.finrank ℂ_[p] (Submodule.span ℂ_[p] F)
      ≤ Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (M : Set (T →ₛₗ[γ₀] ℂ_[p]))) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank (PadicAlgCl p) M := Submodule.finrank_span_le_finrank M hfg
    _ = Module.finrank (PadicAlgCl p) E :=
        (Submodule.equivMapOfInjective _ Subtype.val_injective E).finrank_eq.symm
    _ = ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
          hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u :=
        hodgeTateMaps.finrank_smulEigenspace u ζ w

/-- When {lean}`Set.range j ∈ 𝓝 1` and the Hodge–Tate spaces at embeddings with
$`(\varphi \zeta : \mathbb{C}_p) = w` are finite-dimensional over {lean}`PadicAlgCl p`, the
$`\mathbb{C}_p`-span of the full {lean}`ζ`-eigenspace
{lean}`hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w` has dimension
equal to the sum of {name}`hodgeTateJump` over all embeddings $`\varphi`, an $`R_0`-algebra
homomorphism from $`R` to {name}`PadicAlgCl` $`p`, with $`(\varphi \zeta : \mathbb{C}_p) = w`. -/
theorem finrank_span_smulEigenspace (hj : Set.range j ∈ 𝓝 1) (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)] :
    Module.finrank ℂ_[p]
        (Submodule.span ℂ_[p]
          ((fun f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ f.val) ''
            (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w :
              Set _))) =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  let E := hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  let M := E.map (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u).subtype
  have hcoe : ((fun f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ f.val) '' (E : Set _)) =
      (M : Set (T →ₛₗ[γ₀] ℂ_[p])) :=
    (Submodule.map_coe (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u).subtype E).symm
  rw [hcoe,
    Submodule.finrank_span_eq_finrank_of_linearIndepOn (K := ℂ_[p]) M fun s hs hli ↦
      linearIndependent_of_hodgeTateMaps (ρ := ρ.restrictScalars R₀) (u := u) hj (fun x ↦ by
        rcases hs x.property with ⟨f, _, hf⟩
        simpa only [← hf, Submodule.coe_subtype, id_eq] using f.property) hli,
    ← (Submodule.equivMapOfInjective _ Subtype.val_injective E).finrank_eq,
    hodgeTateMaps.finrank_smulEigenspace]

end Split

end PadicComplex
