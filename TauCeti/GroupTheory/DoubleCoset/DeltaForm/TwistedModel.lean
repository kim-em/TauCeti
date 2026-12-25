/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.Topology.UniformSpace.UniformConvergence.LinearMap

import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted models of equivariant forms and density of weights

Let $`G` be a group with subgroups $`\Gamma` and $`K`, and let $`\rho_1` from $`G` to
$`\operatorname{GL}(\iota_1, k)` and $`\rho_2` from $`G` to $`\operatorname{GL}(\iota_2, k)` be
matrix representations over a field $`k`. For a $`\Gamma`-equivariant function
$`f : G \to \iota_1 \times \iota_2 \to k` of the Kronecker product $`\rho_1 \otimes_k \rho_2` and a
coordinate matrix $`M`, its *twisted model* is
$`\operatorname{twistedModel}(\rho_1, \rho_2, M, f)(g, i) = \left(M \cdot \left((\rho_1(g^{-1}) \otimes_k \rho_2(g^{-1})) \cdot f(g)\right)\right)_i`.

Fix a character $`\theta` of $`K` with values in $`k`, a double coset representative $`c : G`, and a
coordinate $`y : \iota_1 \times \iota_2`. The *transporter operator*
$`\operatorname{transporterLinearMap}(\Gamma, \theta, \rho_2, c, y)` sends a function
$`\psi : K \to k` to the sum over $`\gamma \in \Gamma` with
$`k_{\gamma} = c^{-1} \cdot \gamma \cdot g \in K` of the off-factor twist
$`\theta(k_{\gamma}) \cdot (1 \otimes_k \rho_2((c \cdot k_{\gamma})^{-1}))_{i, y}` times
$`\psi k_{\gamma}`. When $`\Gamma \backslash G / K` is finite and every Mackey stabilizer
$`\operatorname{mackeySubgroup}(c(q), K, \Gamma)` is finite with order invertible in $`k`, summing
over double coset representatives expresses $`\operatorname{twistedModel}(\rho_1, \rho_2, 1, f)` as
a finite stabilizer-weighted linear combination of values of
{forward (full := Subgroup.transporterLinearMap)}`transporterLinearMap` for $`\Gamma` on the
first-factor transforms
$`u \mapsto \left((\rho_1((c(q) \cdot u)^{-1}) \otimes_k 1) \cdot (\theta(u^{-1}) \cdot f(c(q) \cdot u))\right)_y`.
When $`k` is ultrametric and the off-factor twist is bounded on $`K`, the operator is bounded for
the uniform norm with no stabilizer-order factor, and it carries matrix coefficients pulled back
along $`u \mapsto (c \cdot u)^{-1}` of any representation $`\sigma` from $`G` to
$`\operatorname{GL}(\iota', k)` to twisted models of delta forms of level $`(K, \theta)` and weight
$`\sigma \otimes_k \rho_2`. Consequently, if $`D` is any set of functions
$`G \times (\iota_1 \times \iota_2) \to k` whose linear span contains the twisted models of all
$`(K, \theta)`-forms of weight $`\sigma(a) \otimes_k \rho_2` through coordinate maps intertwining
$`\rho_1 \otimes_k \rho_2` and $`\sigma(a) \otimes_k \rho_2` on
$`\{g \mid \rho_1(g) = 1 \land \sigma(a)(g) = 1\}`, and on each double coset representative $`c(q)`
the off-factor twist is uniformly bounded on $`K` and each coordinate of the first-factor transform
of $`\theta(u^{-1}) \cdot f(c(q) \cdot u)` lies in the uniform closure of the span of matrix
coefficients of the $`\sigma a` pulled back along $`u \mapsto (c(q) \cdot u)^{-1}`, then
$`\operatorname{twistedModel}(\rho_1, \rho_2, 1, f)` lies in the uniform closure of the linear span
of $`D`.

## Main definitions

* {forward}`MonoidHom.twistedModel`: the twisted model
  $`(g, i) \mapsto \left(M \cdot \left((\sigma(g^{-1}) \otimes_k \rho_2(g^{-1})) \cdot f(g)\right)\right)_i`.
* {forward}`Subgroup.transporterLinearMap`: the linear operator sending $`\psi : K \to k` to
  $`(g, i) \mapsto \sum_{\gamma} \theta(k_{\gamma}) \cdot (1 \otimes_k \rho_2((c \cdot k_{\gamma})^{-1}))_{i, y} \cdot \psi(k_{\gamma})`
  along the double-coset transporter
  $`\{\gamma \in \Gamma \mid c^{-1} \cdot \gamma \cdot g \in K\}`, where
  $`k_{\gamma} = c^{-1} \cdot \gamma \cdot g`.

## Main results

* {forward}`MonoidHom.twistedModel_mul_left`: left $`\Gamma`-invariance of
  {forward (full := MonoidHom.twistedModel)}`twistedModel` on $`\Gamma`-equivariant inputs.
* {forward}`Subgroup.transporterLinearMap_apply_eq_sum`: finite-sum evaluation of
  {forward (full := Subgroup.transporterLinearMap)}`transporterLinearMap` given a {name}`Fintype`
  instance on $`\{\gamma \in \Gamma \mid c^{-1} \cdot \gamma \cdot g \in K\}`.
* {forward}`Subgroup.twistedModel_eq_finsum_transporterLinearMap`: expresses
  $`\operatorname{twistedModel}(\rho_1, \rho_2, 1, f)` as a stabilizer-weighted sum over finite
  double cosets and coordinates of
  {forward (full := Subgroup.transporterLinearMap)}`transporterLinearMap`.
* {forward}`Subgroup.norm_transporterLinearMap_apply_le`: ultrametric uniform-norm bound on
  {forward (full := Subgroup.transporterLinearMap)}`transporterLinearMap`.
* {forward}`Subgroup.twistedModel_deltaForm_eq_transporterLinearMap`:
  {forward (full := Subgroup.transporterLinearMap)}`transporterLinearMap` sends a matrix coefficient
  pulled back along $`u \mapsto (c \cdot u)^{-1}` to the twisted model of a
  {name (full := TauCeti.deltaForm)}`deltaForm` of level $`(K, \theta)` and weight
  $`\sigma \otimes_k \rho_2` through the coordinate map
  $`\operatorname{vecMulVec}(\operatorname{Pi.single}(y_1, 1), \beta) \otimes_k 1`.
* {forward}`Subgroup.ofFun_twistedModel_mem_closure_span`: for a $`\Gamma`-equivariant $`f` over an
  ultrametric field $`k` with finite $`\Gamma \backslash G / K` and Mackey stabilizers of order
  invertible in $`k`, membership of $`\operatorname{twistedModel}(\rho_1, \rho_2, 1, f)` in the
  uniform closure of the linear span of $`D` when $`D` contains the twisted models of
  $`(K, \theta)`-forms of weights $`\sigma(a) \otimes_k \rho_2` through intertwining coordinate maps
  and the first-factor transforms of $`\theta(u^{-1}) \cdot f(c(q) \cdot u)` lie in the uniform
  closure of the span of matrix coefficients pulled back along $`u \mapsto (c(q) \cdot u)^{-1}`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), the source's transporter linear map, its decomposition of the p-adic model as a sum of
transporter images, its lemma writing p-adic models as transporter images of Weyl-representation
coefficients, and its uniform-closure membership lemma for p-adic models in
[src/Lib/GaloisRep/WeightCongruence.lean][WeightCongruence].

The density method follows M. Emerton and V. Paškūnas, *On the density of supercuspidal points of
fixed regular weight* (2020), and J. Fintzen and S. W. Shin, *Congruences of algebraic automorphic
forms and supercuspidal representations* (2021).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[WeightCongruence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/WeightCongruence.lean
-/

public section

open Matrix Finset TauCeti
open scoped Kronecker

namespace MonoidHom

variable {G k ι₁ ι₂ ι' : Type*} [Group G] [CommSemiring k] [Fintype ι₂] [DecidableEq ι₂]

/-- The twisted model of a function $`f : G \to \iota' \times \iota_2 \to k` for a Kronecker-product
representation $`\sigma \otimes_k \rho_2` and a coordinate matrix
{lean}`M : Matrix (ι₁ × ι₂) (ι' × ι₂) k`. -/
def twistedModel [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k) :
    G × (ι₁ × ι₂) → k :=
  fun p ↦ (M *ᵥ (((σ p.fst⁻¹).val ⊗ₖ (ρ₂ p.fst⁻¹).val) *ᵥ f p.fst)) p.snd

@[simp]
theorem twistedModel_apply [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k) (g : G) (i : ι₁ × ι₂) :
    σ.twistedModel ρ₂ M f (g, i) =
      (M *ᵥ (((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) *ᵥ f g)) i := by
  simp only [twistedModel]

/-- For a {lean}`Γ`-equivariant function {lean}`f` of weight $`\sigma \otimes_k \rho_2` and any
coordinate matrix {lean}`M`, the twisted model {lean}`σ.twistedModel ρ₂ M f` is left-invariant under
{lean}`Γ`. -/
theorem twistedModel_mul_left [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k)
    (ρ₂ : G →* GL ι₂ k) (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k)
    {Γ : Subgroup G}
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((σ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g)
    (γ : Γ) (g : G) (i : ι₁ × ι₂) :
    σ.twistedModel ρ₂ M f ((γ : G) * g, i) = σ.twistedModel ρ₂ M f (g, i) := by
  simp only [twistedModel_apply, hf, mulVec_mulVec, ← mul_kronecker_mul, ← Units.val_mul,
    ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

end MonoidHom

namespace Subgroup

/-- The double-coset transporter {lean}`{γ : Γ // c⁻¹ * γ * g ∈ K}` is finite when the Mackey
subgroup is. -/
local instance {G : Type*} [Group G] {Γ K : Subgroup G} {c g : G}
    [Finite (mackeySubgroup c K Γ)] : Finite {γ : Γ // c⁻¹ * γ * g ∈ K} :=
  finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) g

/-- The {name}`Fintype` structure on the double-coset transporter
{lean}`{γ : Γ // c⁻¹ * γ * g ∈ K}`, used to sum over it. -/
noncomputable local instance {G : Type*} [Group G] {Γ K : Subgroup G} {c g : G}
    [Finite (mackeySubgroup c K Γ)] : Fintype {γ : Γ // c⁻¹ * γ * g ∈ K} :=
  Fintype.ofFinite _

section Algebra

variable {G k ι₁ ι₂ ι' : Type*} [Group G] [CommSemiring k] [Fintype ι₂] [DecidableEq ι₂]

/-- The linear operator sending $`\psi : K \to k` to
$`(g, i) \mapsto \sum_{\gamma} \theta(k_{\gamma}) \cdot (1 \otimes_k \rho_2((c \cdot k_{\gamma})^{-1}))_{i, y} \cdot \psi(k_{\gamma})`,
summed over the double-coset transporter
$`\{\gamma \in \Gamma \mid c^{-1} \cdot \gamma \cdot g \in K\}`, where
$`k_{\gamma} = c^{-1} \cdot \gamma \cdot g`. -/
noncomputable def transporterLinearMap [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂) :
    (K → k) →ₗ[k] (G × (ι₁ × ι₂) → k) :=
  LinearMap.pi fun p ↦
    ∑ γ : {γ : Γ // c⁻¹ * γ * p.fst ∈ K},
      (if p.snd.fst = y.fst then
        θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * p.fst))⁻¹).val p.snd.snd y.snd
      else 0) • LinearMap.proj (R := k) (φ := fun _ : K ↦ k) ⟨_, γ.property⟩

@[simp]
theorem transporterLinearMap_apply [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    (ψ : K → k) (g : G) (i : ι₁ × ι₂) :
    Γ.transporterLinearMap θ ρ₂ c y ψ (g, i) =
      ∑ᶠ γ : {γ : Γ // c⁻¹ * γ * g ∈ K},
        (if i.fst = y.fst then
          θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd
        else 0) * ψ ⟨_, γ.property⟩ := by
  rw [transporterLinearMap, LinearMap.pi_apply, LinearMap.sum_apply, finsum_eq_sum_of_fintype]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- Finite-sum evaluation of {name}`transporterLinearMap` given a {name}`Fintype` instance on the
double-coset transporter {lean}`{γ : Γ // c⁻¹ * γ * g ∈ K}`. -/
theorem transporterLinearMap_apply_eq_sum [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    (ψ : K → k) (g : G) (i : ι₁ × ι₂) [Fintype {γ : Γ // c⁻¹ * γ * g ∈ K}] :
    Γ.transporterLinearMap θ ρ₂ c y ψ (g, i) =
      ∑ γ : {γ : Γ // c⁻¹ * γ * g ∈ K},
        (if i.fst = y.fst then
          θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd
        else 0) * ψ ⟨_, γ.property⟩ := by
  rw [transporterLinearMap_apply, finsum_eq_sum_of_fintype]

/-- *Transporter image of a matrix coefficient.* Applying {name}`transporterLinearMap` to a matrix
coefficient pulled back along $`u \mapsto (c \cdot u)^{-1}` produces the twisted model of a
{name}`deltaForm` of level $`(K, \theta)` and weight $`\sigma \otimes_k \rho_2` through the
coordinate map {lean}`vecMulVec (Pi.single y.fst 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k)`. -/
theorem twistedModel_deltaForm_eq_transporterLinearMap [DecidableEq ι₁] [Fintype ι']
    [DecidableEq ι'] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂) (β ξ : ι' → k) :
    letI := Matrix.GeneralLinearGroup.kroneckerDistribMulAction (σ.comp Γ.subtype)
      (ρ₂.comp Γ.subtype)
    σ.twistedModel ρ₂ (vecMulVec (Pi.single y.fst 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k))
        (deltaForm Γ θ c (fun p ↦ ξ p.fst * Pi.single (M := fun _ : ι₂ ↦ k) y.snd 1 p.snd)) =
      Γ.transporterLinearMap θ ρ₂ c y
        (fun u ↦ β ⬝ᵥ ((σ (c * u)⁻¹).val *ᵥ ξ)) := by
  let := Matrix.GeneralLinearGroup.kroneckerDistribMulAction (σ.comp Γ.subtype)
    (ρ₂.comp Γ.subtype)
  funext ⟨g, i⟩
  simp only [MonoidHom.twistedModel_apply, transporterLinearMap_apply_eq_sum, deltaForm_def,
    finsum_eq_sum_of_fintype, mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcg : c * (c⁻¹ * (γ : G) * g) = (γ : G) * g := by group
  simp only [hcg, Matrix.GeneralLinearGroup.kroneckerDistribMulAction_smul, mulVec_smul,
    Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_inv]
  rw [mulVec_mulVec (M := (σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val)]
  simp only [← mul_kronecker_mul, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev,
    Matrix.kronecker_mulVec_mul, vecMulVec_mulVec, mulVec_single_one, Matrix.one_mulVec]
  by_cases hi : i.fst = y.fst
  · simp [hi]; ac_rfl
  · simp [hi]

end Algebra

section Reconstruction

variable {G k ι₁ ι₂ : Type*} [Group G] [Field k]
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

private lemma sum_transporter_term_eq_twistedModel {Γ K : Subgroup G}
    (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g)
    (c g : G) (i : ι₁ × ι₂) (γ : {γ : Γ // c⁻¹ * γ * g ∈ K}) :
    ∑ y : ι₁ × ι₂,
      (if i.fst = y.fst then
        θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd else 0) *
      (((ρ₁ (c * (c⁻¹ * γ * g))⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
        (θ ⟨_, γ.property⟩⁻¹ • f (c * (c⁻¹ * γ * g)))) y =
    ρ₁.twistedModel ρ₂ 1 f (g, i) := by
  have hxg : c * (c⁻¹ * (γ : G) * g) = (γ : G) * g := by group
  have hθ (a : k) : θ ⟨_, γ.property⟩ * a * θ ⟨_, γ.property⟩⁻¹ = a := by
    rw [mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, hxg, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hθ]
  rw [← Matrix.one_kronecker_mulVec_apply]
  simp [MonoidHom.twistedModel_apply, hf γ g, mulVec_mulVec, ← mul_kronecker_mul,
    ← Units.val_mul, ← map_mul]

/-- *Double-coset decomposition of a twisted model.* Suppose $`\Gamma \backslash G / K` is finite
and every Mackey stabilizer $`\operatorname{mackeySubgroup}(c(q), K, \Gamma)` is finite with order
invertible in {lean}`k`. For a {lean}`Γ`-equivariant function {lean}`f` of weight
$`\rho_1 \otimes_k \rho_2`, its twisted model $`\operatorname{twistedModel}(\rho_1, \rho_2, 1, f)`
is the stabilizer-weighted sum over double cosets $`\Gamma \backslash G / K` and coordinates $`y` of
{name (full := Subgroup.transporterLinearMap)}`transporterLinearMap` for {lean}`Γ` applied to the
first-factor transforms of $`\theta(u^{-1}) \cdot f(c(q) \cdot u)`. -/
theorem twistedModel_eq_finsum_transporterLinearMap (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    [∀ q, Finite (mackeySubgroup (c q) K Γ)]
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hcard : ∀ q, (Nat.card (mackeySubgroup (c q) K Γ) : k) ≠ 0)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g) :
    ρ₁.twistedModel ρ₂ 1 f =
      ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : k)⁻¹ •
        ∑ y : ι₁ × ι₂,
          Γ.transporterLinearMap θ ρ₂ (c q) y
            (fun u ↦ (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
              (θ u⁻¹ • f (c q * u))) y) := by
  funext ⟨g, i⟩
  rw [finsum_apply (Set.toFinite _), finsum_eq_single _ (DoubleCoset.mk Γ K g) fun q hq ↦ by
    have : IsEmpty {γ : Γ // (c q)⁻¹ * γ * g ∈ K} :=
      DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne fun h ↦ hq ((hc q).symm.trans h.symm)
    simp [finsum_of_isEmpty]]
  set q₀ := DoubleCoset.mk Γ K g
  have hx : DoubleCoset.mk Γ K (c q₀) = q₀ := hc q₀
  simp only [Pi.smul_apply, Finset.sum_apply, transporterLinearMap_apply_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [sum_transporter_term_eq_twistedModel θ ρ₁ ρ₂ f hf (c q₀) g i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, natCard_inv_mul_mul_mem hx]
  rw [inv_mul_cancel_left₀ (hcard q₀)]

end Reconstruction

section UltrametricDensity

variable {G k ι₁ ι₂ : Type*} [Group G] [NormedField k] [IsUltrametricDist k]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- *Ultrametric bound on {name}`transporterLinearMap`.* If every entry
$`\theta(u) \cdot (\rho_2((c \cdot u)^{-1}))_{i_2, y_2}` in column {lean}`y.snd` of the off-factor
twist has norm at most {lean}`B` for $`u \in K`, then {name}`transporterLinearMap` multiplies
uniform bounds by at most {lean}`B`, with no stabilizer-order factor. -/
theorem norm_transporterLinearMap_apply_le (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    {B : ℝ} (hbound : ∀ (u : K) (i₂ : ι₂), ‖θ u * (ρ₂ (c * u)⁻¹).val i₂ y.snd‖ ≤ B)
    {ψ : K → k} {δ : ℝ} (hψ : ∀ u : K, ‖ψ u‖ ≤ δ) (p : G × (ι₁ × ι₂)) :
    ‖Γ.transporterLinearMap θ ρ₂ c y ψ p‖ ≤ B * δ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbound 1 y.snd)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hψ 1)
  rw [transporterLinearMap_apply_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB hδ) fun γ _ ↦ ?_
  rw [norm_mul]
  by_cases hi : p.snd.fst = y.fst
  · simp only [hi, ↓reduceIte]
    exact mul_le_mul (hbound ⟨_, γ.property⟩ p.snd.snd) (hψ _) (norm_nonneg _) hB
  · simp only [hi, ↓reduceIte, norm_zero, zero_mul]
    exact mul_nonneg hB hδ

/-- *Ultrametric density of twisted models of character-level forms.* Let {lean}`k` be an
ultrametric normed field, suppose $`\Gamma \backslash G / K` is finite and each Mackey stabilizer
$`\operatorname{mackeySubgroup}(c(q), K, \Gamma)` has order invertible in {lean}`k` (hence is
finite), and let {lean}`f` be a {lean}`Γ`-equivariant function of weight $`\rho_1 \otimes_k \rho_2`.
Let {lean}`D` be a set whose linear span contains the twisted models of all $`(K, \theta)`-forms of
weight $`\sigma(a) \otimes_k \rho_2` through a coordinate map intertwining
$`\rho_1 \otimes_k \rho_2` and $`\sigma(a) \otimes_k \rho_2` on
$`\{g \mid \rho_1(g) = 1 \land \sigma(a)(g) = 1\}`. If on each double coset representative $`c(q)`,
the off-factor twist is uniformly bounded on {lean}`K` and each coordinate of the first-factor
transform of $`\theta(u^{-1}) \cdot f(c(q) \cdot u)` lies in the uniform closure of the linear span
of matrix coefficients of the $`\sigma a` pulled back along $`u \mapsto (c(q) \cdot u)^{-1}`, then
$`\operatorname{twistedModel}(\rho_1, \rho_2, 1, f)` lies in the uniform closure of the linear span
of {lean}`D`. -/
theorem ofFun_twistedModel_mem_closure_span [Fintype ι₁] (Γ : Subgroup G)
    {K : Subgroup G} (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hcard : ∀ q, (Nat.card (mackeySubgroup (c q) K Γ) : k) ≠ 0)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g)
    {α : Type*} {ι' : α → Type*} [∀ a, Fintype (ι' a)] [∀ a, DecidableEq (ι' a)]
    (σ : ∀ a, G →* GL (ι' a) k)
    {D : Set (G × (ι₁ × ι₂) → k)}
    (hD : ∀ (a : α) (φ : G → ι' a × ι₂ → k),
      (∀ (γ : Γ) (g : G) (u : K),
        φ ((γ : G) * g * u) = θ u • (((σ a γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ φ g)) →
      ∀ M : Matrix (ι₁ × ι₂) (ι' a × ι₂) k,
        (∀ g : G, ρ₁ g = 1 → σ a g = 1 →
          ((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * M * ((σ a g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) = M) →
        (σ a).twistedModel ρ₂ M φ ∈ Submodule.span k D)
    (hbound : ∀ q, ∃ B : ℝ,
      ∀ (u : K) (i₂ y₂ : ι₂), ‖θ u * (ρ₂ (c q * u)⁻¹).val i₂ y₂‖ ≤ B)
    (happrox : ∀ q (y : ι₁ × ι₂),
      UniformFun.ofFun (fun u : K ↦
        (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ (θ u⁻¹ • f (c q * u))) y) ∈
        _root_.closure (UniformFun.ofFun '' (Submodule.span k
          {ψ : K → k | ∃ (a : α) (β ξ : ι' a → k),
            ψ = fun u : K ↦ β ⬝ᵥ ((σ a (c q * u)⁻¹).val *ᵥ ξ)} : Set (K → k)))) :
    UniformFun.ofFun (ρ₁.twistedModel ρ₂ 1 f) ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span k D : Set (G × (ι₁ × ι₂) → k))) := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  have : ∀ q, Finite (mackeySubgroup (c q) K Γ) :=
    fun q ↦ Nat.finite_of_card_ne_zero fun h ↦ hcard q (by rw [h, Nat.cast_zero])
  let e : (G × (ι₁ × ι₂) → k) →ₗ[k] UniformFun (G × (ι₁ × ι₂)) k :=
    { toFun := UniformFun.ofFun
      map_add' := UniformFun.ofFun_add
      map_smul' := UniformFun.ofFun_smul }
  have he : ⇑e = UniformFun.ofFun := rfl
  let C : Submodule k (UniformFun (G × (ι₁ × ι₂)) k) :=
    ((Submodule.span k D).map e).topologicalClosure
  have hC : (C : Set (UniformFun (G × (ι₁ × ι₂)) k)) =
      _root_.closure (UniformFun.ofFun '' (Submodule.span k D : Set (G × (ι₁ × ι₂) → k))) := by
    simp [C, he, Submodule.map_coe, Submodule.topologicalClosure_coe]
  rw [← hC, SetLike.mem_coe,
    Γ.twistedModel_eq_finsum_transporterLinearMap θ ρ₁ ρ₂ c hc hcard f hf,
    finsum_eq_sum_of_fintype, ← he, map_sum]
  refine Submodule.sum_mem C fun q _ ↦ ?_
  obtain ⟨B, hBq⟩ := hbound q
  rw [map_smul, map_sum]
  refine Submodule.smul_mem C _ (Submodule.sum_mem C fun y _ ↦ ?_)
  rw [← SetLike.mem_coe, hC]
  refine LinearMap.ofFun_mem_closure_span_of_bound (Γ.transporterLinearMap θ ρ₂ (c q) y) (C := B)
    (fun ψ δ _ hψ z ↦ Γ.norm_transporterLinearMap_apply_le θ ρ₂ (c q) y
      (fun u i₂ ↦ hBq u i₂ y.snd) hψ z) ?_ (happrox q y)
  rintro _ ⟨a, β, ξ, rfl⟩
  let := Matrix.GeneralLinearGroup.kroneckerDistribMulAction ((σ a).comp Γ.subtype)
    (ρ₂.comp Γ.subtype)
  have := Matrix.GeneralLinearGroup.kroneckerDistribMulAction_smulCommClass ((σ a).comp Γ.subtype)
    (ρ₂.comp Γ.subtype)
  rw [← Γ.twistedModel_deltaForm_eq_transporterLinearMap θ (σ a) ρ₂ (c q) y β ξ]
  refine hD a _ (fun γ g u ↦ ?_) _ (fun g h₁ hσ ↦ by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp [h₁, hσ])
  rw [deltaForm_mul_right (hk := fun _ ↦ Commute.all _ _), deltaForm_mul_left,
    Matrix.GeneralLinearGroup.kroneckerDistribMulAction_smul]
  simp

end UltrametricDensity

end Subgroup
