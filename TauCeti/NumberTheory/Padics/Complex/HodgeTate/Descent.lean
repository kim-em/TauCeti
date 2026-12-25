/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois descent for Hodge–Tate maps and Hodge–Tate jumps

Let $`L` be a field between $`\mathbb{Q}_p` and $`\operatorname{PadicAlgCl}(p)`, and write $`j_L`
for {name}`AlgEquiv.restrictScalarsHom` over $`\mathbb{Q}_p`, the monoid homomorphism from
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` to
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`. Given an $`R`-linear
representation $`\rho` of $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` on an $`R`-module
$`T`, a ring homomorphism $`\gamma` from $`R` to $`\mathbb{C}_p` whose image is fixed pointwise by
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`, and an integer $`u : \mathbb{Z}`, we define
the $`L`-vector space $`\operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)`
({forward}`PadicComplex.hodgeTateInvariants`) of global weight-$`u` Hodge–Tate maps: the
$`\gamma`-semilinear maps $`f` from $`T` to $`\mathbb{C}_p` satisfying

$`f (\rho g x) = \chi(j_L g)^{-u} \cdot (j_L g) (f x)`

for all $`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` and $`x : T`. Under the
identification of $`\gamma`-semilinear maps from $`T` to $`\mathbb{C}_p` with
$`(\mathbb{C}_p \otimes_{R, \gamma} T)^\vee`, this is the space of
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`-invariants of the twisted dual
$`W_\gamma^\vee(-u)`.

Every element of $`\operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)` lies in
$`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)`
({forward}`PadicComplex.hodgeTateInvariants.toHodgeTateMaps`), giving a canonical
$`\operatorname{PadicAlgCl}(p)`-linear scalar-extension map

from
$`\operatorname{PadicAlgCl}(p) \otimes_L \operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)` to
$`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)`.

When $`T` is finitely generated over $`R` (an instance of {name}`Module.Finite` $`R` $`T`) and
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` fixes $`\gamma(R)` pointwise, the twisted
contragredient action
{forward (full := PadicComplex.hodgeTateMaps.twistedAction)}`hodgeTateMaps.twistedAction` of
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` on
$`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)` is semilinear over
$`\operatorname{PadicAlgCl}(p)` and smooth for the Krull topology, with invariant space
$`\operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)`. Smooth semilinear Galois descent
({name}`TauCeti.GaloisDescent.bijective_of_smooth_semilinear`) therefore shows that the
scalar-extension map is a $`\operatorname{PadicAlgCl}(p)`-linear equivalence
({forward}`PadicComplex.hodgeTateMaps.descentEquiv`), and taking {name}`Module.finrank` yields
$`\operatorname{hodgeTateJump}(j_L, \rho, \gamma, u) =
\operatorname{finrank}_L(\operatorname{hodgeTateInvariants}(L, \rho, \gamma, u))`
({forward}`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants`).

Finally, for a finite extension $`L / K` inside $`\operatorname{PadicAlgCl}(p)`, restricting a
representation $`\rho` of $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)` to
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` preserves {name}`PadicComplex.hodgeTateMaps`
and {name}`PadicComplex.hodgeTateJump`
({forward}`PadicComplex.hodgeTateMaps_comp_restrictScalarsHom`,
{forward}`PadicComplex.hodgeTateJump_comp_restrictScalarsHom`), giving the Galois-descent
equivalence and jump identity for $`\rho` itself
({forward}`PadicComplex.hodgeTateMaps.descentEquivOfFinite`,
{forward}`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants_of_finite`).

## Main definitions

* {forward}`PadicComplex.hodgeTateInvariants`: the $`L`-subspace of $`\gamma`-semilinear maps from
  $`T` to $`\mathbb{C}_p` (with scalars restricted from $`\operatorname{PadicAlgCl}(p)` to $`L`) of
  global weight-$`u` Hodge–Tate maps for $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`.
* {forward}`PadicComplex.hodgeTateInvariants.toHodgeTateMaps`: the additive inclusion from
  $`\operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)` into
  $`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateMaps.twistedMap`: the twisted contragredient translate
  $`x \mapsto \chi(j_L(g))^{-u} \cdot (j_L(g))(f(\rho(g^{-1})(x)))` of a $`\gamma`-semilinear map
  $`f`.
* {forward}`PadicComplex.hodgeTateMaps.twistedAction`: the twisted contragredient $`g`-semilinear
  action of $`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` on
  $`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateMaps.descentMap`: the canonical
  $`\operatorname{PadicAlgCl}(p)`-linear map from
  $`\operatorname{PadicAlgCl}(p) \otimes_L \operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)`
  to $`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateMaps.descentEquiv`: the $`\operatorname{PadicAlgCl}(p)`-linear
  Galois-descent equivalence between
  $`\operatorname{PadicAlgCl}(p) \otimes_L \operatorname{hodgeTateInvariants}(L, \rho, \gamma, u)`
  and $`\operatorname{hodgeTateMaps}(j_L, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateMaps.descentEquivOfFinite`: the
  $`\operatorname{PadicAlgCl}(p)`-linear Galois-descent equivalence for a
  $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)`-representation after passing to a finite
  extension $`L / K` inside $`\operatorname{PadicAlgCl}(p)`.

## Main results

* {forward}`PadicComplex.mem_hodgeTateInvariants`,
  {forward}`PadicComplex.hodgeTateInvariants.mem_hodgeTateMaps`,
  {forward}`PadicComplex.hodgeTateInvariants.toHodgeTateMaps_val`,
  {forward}`PadicComplex.hodgeTateInvariants.toHodgeTateMaps_smul`: membership in
  {forward (full := PadicComplex.hodgeTateInvariants)}`hodgeTateInvariants` and inclusion into
  {name}`PadicComplex.hodgeTateMaps`.
* {forward}`PadicComplex.hodgeTateMaps.twistedMap_apply`,
  {forward}`PadicComplex.hodgeTateMaps.twistedMap_mem_hodgeTateMaps`,
  {forward}`PadicComplex.hodgeTateMaps.twistedAction_apply`,
  {forward}`PadicComplex.hodgeTateMaps.twistedAction_one`,
  {forward}`PadicComplex.hodgeTateMaps.twistedAction_mul`,
  {forward}`PadicComplex.hodgeTateMaps.eventually_twistedAction_eq`,
  {forward}`PadicComplex.hodgeTateMaps.forall_twistedAction_eq_iff`: well-definedness, group-action,
  Krull-smoothness, and invariants properties of
  {forward (full := PadicComplex.hodgeTateMaps.twistedAction)}`twistedAction`.
* {forward}`PadicComplex.hodgeTateMaps.descentMap_tmul`,
  {forward}`PadicComplex.hodgeTateMaps.descentMap_bijective`,
  {forward}`PadicComplex.hodgeTateMaps.descentEquiv_tmul`,
  {forward}`PadicComplex.hodgeTateMaps.descentEquivOfFinite_tmul`: action and bijectivity of Galois
  descent on Hodge–Tate maps.
* {forward}`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants`: equality
  $`\operatorname{hodgeTateJump}(j_L, \rho, \gamma, u) =
  \operatorname{finrank}_L(\operatorname{hodgeTateInvariants}(L, \rho, \gamma, u))`.
* {forward}`PadicComplex.hodgeTateMaps_comp_restrictScalarsHom`,
  {forward}`PadicComplex.hodgeTateJump_comp_restrictScalarsHom`,
  {forward}`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants_of_finite`: invariance of
  {name}`PadicComplex.hodgeTateMaps` and {name}`PadicComplex.hodgeTateJump` under finite extension
  $`L / K` and the resulting $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)` jump identity.

## References

* A. Speiser, _Zahlentheoretische Sätze aus der Gruppentheorie_, Mathematische Zeitschrift 5
  (1919), 1–6.
* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque 223 (1994).
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_ (2009), §2.
-/

public section

open Topology Filter Module
open scoped TensorProduct

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [Algebra L (PadicAlgCl p)] [IsScalarTower ℚ_[p] L (PadicAlgCl p)]
  {R T : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]

/-- The {lean}`L`-vector space of global weight-{lean}`u` Hodge–Tate maps for
{lean}`Gal(PadicAlgCl p / L)`: the {lean}`γ`-semilinear maps $`f` from $`T` to $`\mathbb{C}_p`
(viewed in {lean}`RestrictScalars L (PadicAlgCl p)`) satisfying
$`f (\rho g x) = \chi(j_L g)^{-u} \cdot (j_L g) (f x)` for all
$`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` and $`x : T`. -/
noncomputable def hodgeTateInvariants
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    Submodule L (RestrictScalars L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])) where
  carrier := {f | ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
    (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) (ρ g x) =
      twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
        (AlgEquiv.restrictScalarsHom ℚ_[p] g) •
          (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) x}
  zero_mem' _ _ := by simp
  add_mem' hf hf' g x := by
    simp only [map_add, LinearMap.add_apply, hf g x, hf' g x, algEquiv_smul_add, mul_add]
  smul_mem' c f hf g x := by
    have hc : (AlgEquiv.restrictScalarsHom ℚ_[p] g) •
        (algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap L (PadicAlgCl p) c)) =
        algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap L (PadicAlgCl p) c) := by
      rw [← coe_eq, AlgEquiv.restrictScalarsHom_apply, UniformSpace.Completion.algEquiv_smul_coe]
      congr 1
      exact g.commutes c
    simp only [RestrictScalars.addEquiv_map_smul, LinearMap.smul_apply, Algebra.smul_def, hf g x,
      algEquiv_smul_mul, hc]
    ring

variable {L} in
/-- Characterization of membership in {name}`hodgeTateInvariants`. -/
@[simp]
theorem mem_hodgeTateInvariants
    {ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T} {γ : R →+* ℂ_[p]} {u : ℤ}
    {f : RestrictScalars L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])} :
    f ∈ hodgeTateInvariants L ρ γ u ↔
      ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
        (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) (ρ g x) =
          twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
            (AlgEquiv.restrictScalarsHom ℚ_[p] g) •
              (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) x :=
  Iff.rfl

variable {L} in
/-- Every global weight-{lean}`u` Hodge–Tate map lies in {name}`hodgeTateMaps`. -/
theorem hodgeTateInvariants.mem_hodgeTateMaps
    {ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T} {γ : R →+* ℂ_[p]} {u : ℤ}
    {f : RestrictScalars L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])}
    (hf : f ∈ hodgeTateInvariants L ρ γ u) :
    RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f ∈
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  PadicComplex.mem_hodgeTateMaps.mpr fun x ↦ Eventually.of_forall fun g ↦ hf g x

/-- The canonical additive inclusion from {lean}`hodgeTateInvariants L ρ γ u` into
{lean}`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u`. -/
noncomputable def hodgeTateInvariants.toHodgeTateMaps
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    hodgeTateInvariants L ρ γ u →+
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u where
  toFun f :=
    ⟨RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f.val,
      hodgeTateInvariants.mem_hodgeTateMaps f.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Underlying semilinear map of {name}`hodgeTateInvariants.toHodgeTateMaps`. -/
@[simp]
theorem hodgeTateInvariants.toHodgeTateMaps_val
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ)
    (f : hodgeTateInvariants L ρ γ u) :
    (hodgeTateInvariants.toHodgeTateMaps L ρ γ u f).val =
      RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f.val := by
  rfl

/-- {name}`hodgeTateInvariants.toHodgeTateMaps` is {lean}`L`-linear with respect to scalar
multiplication via {lean}`algebraMap L (PadicAlgCl p)`. -/
@[simp]
theorem hodgeTateInvariants.toHodgeTateMaps_smul
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ)
    (c : L) (f : hodgeTateInvariants L ρ γ u) :
    hodgeTateInvariants.toHodgeTateMaps L ρ γ u (c • f) =
      algebraMap L (PadicAlgCl p) c • hodgeTateInvariants.toHodgeTateMaps L ρ γ u f := by
  apply Subtype.ext
  rw [hodgeTateInvariants.toHodgeTateMaps_val, SetLike.val_smul, SetLike.val_smul,
    hodgeTateInvariants.toHodgeTateMaps_val, RestrictScalars.addEquiv_map_smul]

namespace hodgeTateMaps

/-- The twisted contragredient translate
$`x \mapsto \chi(j_L(g))^{-u} \cdot (j_L(g))(f(\rho(g^{-1})(x)))` of a {lean}`γ`-semilinear map $`f`
from $`T` to $`\mathbb{C}_p`. -/
noncomputable def twistedMap
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (f : T →ₛₗ[γ] ℂ_[p]) : T →ₛₗ[γ] ℂ_[p] where
  toFun x := twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
    (AlgEquiv.restrictScalarsHom ℚ_[p] g) • f (ρ g⁻¹ x)
  map_add' x y := by simp only [map_add, algEquiv_smul_add, mul_add]
  map_smul' r x := by
    simp only [map_smul, map_smulₛₗ, smul_eq_mul, algEquiv_smul_mul, hγ g r]
    ring

/-- Evaluation formula for {name}`twistedMap`. -/
@[simp]
theorem twistedMap_apply
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (f : T →ₛₗ[γ] ℂ_[p]) (x : T) :
    twistedMap L ρ γ hγ u g f x =
      twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
        (AlgEquiv.restrictScalarsHom ℚ_[p] g) • f (ρ g⁻¹ x) := by
  rfl

/-- The twisted contragredient translate of a weight-{lean}`u` Hodge–Tate map again lies in
{name}`hodgeTateMaps`. -/
theorem twistedMap_mem_hodgeTateMaps
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) {f : T →ₛₗ[γ] ℂ_[p]}
    (hf : f ∈ hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    twistedMap L ρ γ hγ u g f ∈ hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u := by
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  refine PadicComplex.mem_hodgeTateMaps.mpr fun x ↦ ?_
  have hconj : Tendsto (fun h : PadicAlgCl p ≃ₐ[L] PadicAlgCl p ↦ g⁻¹ * h * g)
      (comap jL (𝓝 1)) (comap jL (𝓝 1)) := by
    rw [tendsto_comap_iff]
    have hc : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        (jL g)⁻¹ * τ * jL g) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h1 : (jL g)⁻¹ * (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) * jL g = 1 := by simp
    exact ((h1 ▸ hc.continuousAt.tendsto).comp tendsto_comap).congr fun h ↦ by
      simp [map_mul, map_inv]
  filter_upwards [hconj.eventually ((PadicComplex.mem_hodgeTateMaps.mp hf) (ρ g⁻¹ x))] with h hh
  have hmul : ρ g⁻¹ (ρ h x) = ρ (g⁻¹ * h * g) (ρ g⁻¹ x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    simp [mul_assoc]
  rw [twistedMap_apply, twistedMap_apply, hmul, hh]
  have htw : twist (-u) (jL (g⁻¹ * h * g)).toRingEquiv = twist (-u) (jL h).toRingEquiv := by
    simp only [map_mul, map_inv, twist_algEquiv_mul, twist_algEquiv_inv, neg_neg, mul_assoc]
    rw [mul_left_comm (twist u _), twist_mul_twist_neg, mul_one]
  have hsm : jL g • (jL (g⁻¹ * h * g) • f (ρ g⁻¹ x)) = jL h • (jL g • f (ρ g⁻¹ x)) := by
    rw [← algEquiv_mul_smul, ← algEquiv_mul_smul, ← map_mul, ← map_mul]
    simp [mul_assoc]
  simp only [algEquiv_smul_mul, smul_twist]
  dsimp only [jL] at htw hsm ⊢
  rw [htw, hsm]
  ring

/-- The twisted contragredient {lean}`g`-semilinear action of {lean}`g : Gal(PadicAlgCl p / L)` on
{lean}`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u`, sending $`f` to
$`x \mapsto \chi(j_L(g))^{-u} \cdot (j_L(g))(f(\rho(g^{-1})(x)))`. -/
noncomputable def twistedAction
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
    hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u →ₛₗ[g.toRingHom]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u where
  toFun f := ⟨twistedMap L ρ γ hγ u g f.val, twistedMap_mem_hodgeTateMaps L ρ γ hγ u g f.property⟩
  map_add' f₁ f₂ := by
    ext x
    simp only [twistedMap_apply, Submodule.coe_add, LinearMap.add_apply, algEquiv_smul_add, mul_add]
  map_smul' a f := by
    ext x
    -- `g.toRingHom` is `g.toRingEquiv.toRingHom`, which agrees with `g` on elements.
    have hga : g.toRingEquiv.toRingHom a = g a := rfl
    simp only [twistedMap_apply, SetLike.val_smul, LinearMap.smul_apply, Algebra.smul_def,
      algEquiv_smul_mul, ← coe_eq, AlgEquiv.restrictScalarsHom_apply,
      UniformSpace.Completion.algEquiv_smul_coe, AlgEquiv.coe_restrictScalars, hga]
    ring

/-- Evaluation formula for {name}`twistedAction`. -/
@[simp]
theorem twistedAction_apply
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) (x : T) :
    (twistedAction L ρ γ hγ u g f).val x =
      twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
        (AlgEquiv.restrictScalarsHom ℚ_[p] g) • f.val (ρ g⁻¹ x) := by
  rfl

/-- {name}`twistedAction` at $`1` is the identity. -/
@[simp]
theorem twistedAction_one
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    twistedAction L ρ γ hγ u 1 f = f := by
  ext x
  rw [twistedAction_apply]
  simp only [map_one, inv_one, algEquiv_one_smul, twist_algEquiv_one, one_mul,
    one_apply_eq_self]

/-- {name}`twistedAction` is a left group action. -/
theorem twistedAction_mul
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g₁ g₂ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    twistedAction L ρ γ hγ u (g₁ * g₂) f =
      twistedAction L ρ γ hγ u g₁ (twistedAction L ρ γ hγ u g₂ f) := by
  ext x
  simp only [twistedAction_apply, mul_inv_rev, map_mul, mul_apply_eq_comp,
    twist_algEquiv_mul, algEquiv_smul_mul, smul_twist, algEquiv_mul_smul]
  ring

/-- When {lean}`T` is finitely generated over {lean}`R`, every $`f` in
{name}`PadicComplex.hodgeTateMaps` is fixed by {name}`twistedAction` $`g` for $`g` in a Krull
neighbourhood of $`1`. -/
theorem eventually_twistedAction_eq [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    ∀ᶠ g in 𝓝 (1 : PadicAlgCl p ≃ₐ[L] PadicAlgCl p), twistedAction L ρ γ hγ u g f = f := by
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := T)
  have hfin : ∀ᶠ g in comap jL (𝓝 1),
      ∀ i, f.val (ρ g (s i)) = twist (-u) (jL g).toRingEquiv * jL g • f.val (s i) :=
    eventually_all.mpr fun i ↦ (PadicComplex.mem_hodgeTateMaps.mp f.property) (s i)
  have hcont : Continuous jL :=
    AlgEquiv.continuous_restrictScalarsHom ℚ_[p] L (PadicAlgCl p)
  have ht : Tendsto (fun g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p ↦ g⁻¹) (𝓝 1) (comap jL (𝓝 1)) := by
    rw [tendsto_comap_iff]
    have h1 : jL ((1 : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)⁻¹) = 1 := by simp
    exact h1 ▸ (hcont.comp continuous_inv).continuousAt.tendsto
  filter_upwards [ht.eventually hfin] with g hg
  refine Subtype.ext (LinearMap.ext_on_range hs fun i ↦ ?_)
  rw [twistedAction_apply, hg i, map_inv]
  exact twist_mul_smul_twist_inv_mul_inv_smul (-u) (jL g) (f.val (s i))

/-- A Hodge–Tate map is fixed by all {name}`twistedAction` $`g` if and only if it lies in
{lean}`hodgeTateInvariants L ρ γ u`. -/
theorem forall_twistedAction_eq_iff
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    (∀ g, twistedAction L ρ γ hγ u g f = f) ↔
      (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])).symm f.val ∈
        hodgeTateInvariants L ρ γ u := by
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  rw [mem_hodgeTateInvariants]
  simp only [AddEquiv.apply_symm_apply]
  constructor
  · intro hf g x
    have hinv := congrArg (fun k : hodgeTateMaps jL ρ γ u ↦ k.val x) (hf g⁻¹)
    rw [twistedAction_apply, inv_inv, map_inv] at hinv
    have hact := congrArg (fun y : ℂ_[p] ↦ twist (-u) (jL g).toRingEquiv * jL g • y) hinv
    rw [twist_mul_smul_twist_inv_mul_inv_smul] at hact
    exact hact
  · intro hf g
    ext x
    rw [twistedAction_apply, hf g⁻¹ x, map_inv]
    exact twist_mul_smul_twist_inv_mul_inv_smul (-u) (jL g) (f.val x)

/-- The canonical {lean}`PadicAlgCl p`-linear map from
{lean}`PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u` to
{lean}`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u` sending $`a \otimes f` to
$`a \cdot \operatorname{toHodgeTateMaps}(L, \rho, \gamma, u, f)`. -/
noncomputable def descentMap
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u →ₗ[PadicAlgCl p]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  let V := hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u
  letI : Module L V := Module.compHom V (algebraMap L (PadicAlgCl p))
  -- Under `Module.compHom`, `c • v` is definitionally `algebraMap L (PadicAlgCl p) c • v`.
  haveI : IsScalarTower L (PadicAlgCl p) V :=
    ⟨fun c a v ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let incl : hodgeTateInvariants L ρ γ u →ₗ[L] V :=
    { toFun := hodgeTateInvariants.toHodgeTateMaps L ρ γ u
      map_add' := map_add (hodgeTateInvariants.toHodgeTateMaps L ρ γ u)
      map_smul' := hodgeTateInvariants.toHodgeTateMaps_smul L ρ γ u }
  incl.liftBaseChange (PadicAlgCl p)

/-- Action of {name}`descentMap` on a pure tensor $`a \otimes f`. -/
@[simp]
theorem descentMap_tmul
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ)
    (a : PadicAlgCl p) (f : hodgeTateInvariants L ρ γ u) :
    descentMap L ρ γ u (a ⊗ₜ[L] f) =
      a • hodgeTateInvariants.toHodgeTateMaps L ρ γ u f := by
  simp only [descentMap, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk]

/-- *Smooth semilinear Galois descent for Hodge–Tate maps.* When {lean}`T` is finitely generated
over {lean}`R` and {lean}`Gal(PadicAlgCl p / L)` fixes $`\gamma(R)` pointwise,
{lean}`descentMap L ρ γ u` is bijective. -/
theorem descentMap_bijective [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    Function.Bijective (descentMap L ρ γ u) := by
  have : IsGalois L (PadicAlgCl p) := IsGalois.tower_top_of_isGalois ℚ_[p] L (PadicAlgCl p)
  let : AddCommGroup (hodgeTateInvariants L ρ γ u) := Submodule.addCommGroup _
  let : AddCommGroup (hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :=
    Submodule.addCommGroup _
  refine TauCeti.GaloisDescent.bijective_of_smooth_semilinear
    (twistedAction L ρ γ hγ u) (twistedAction_one L ρ γ hγ u)
    (twistedAction_mul L ρ γ hγ u) (eventually_twistedAction_eq L ρ γ hγ u)
    (hodgeTateInvariants.toHodgeTateMaps L ρ γ u)
    (fun f₁ f₂ h ↦ Subtype.ext <| (RestrictScalars.addEquiv L (PadicAlgCl p) _).injective <| by
      simpa only [hodgeTateInvariants.toHodgeTateMaps_val] using
        congrArg (fun k : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u ↦ k.val) h)
    (hodgeTateInvariants.toHodgeTateMaps_smul L ρ γ u)
    (fun f ↦ (forall_twistedAction_eq_iff L ρ γ hγ u f).trans
      ⟨fun hf ↦ ⟨⟨_, hf⟩, Subtype.ext (by
          rw [hodgeTateInvariants.toHodgeTateMaps_val, AddEquiv.apply_symm_apply])⟩,
       by
         rintro ⟨w, rfl⟩
         rw [hodgeTateInvariants.toHodgeTateMaps_val, AddEquiv.symm_apply_apply]
         exact w.property⟩)
    (descentMap L ρ γ u) (descentMap_tmul L ρ γ u)

/-- *Galois descent equivalence for Hodge–Tate maps.* When {lean}`T` is finitely generated over
{lean}`R` and {lean}`Gal(PadicAlgCl p / L)` fixes $`\gamma(R)` pointwise, scalar extension
identifies {lean}`PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u` with
{lean}`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u`. -/
noncomputable def descentEquiv [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u ≃ₗ[PadicAlgCl p]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  LinearEquiv.ofBijective (descentMap L ρ γ u) (descentMap_bijective L ρ γ hγ u)

/-- Action of {name}`descentEquiv` on a pure tensor $`a \otimes f`. -/
@[simp]
theorem descentEquiv_tmul [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (a : PadicAlgCl p) (f : hodgeTateInvariants L ρ γ u) :
    descentEquiv L ρ γ hγ u (a ⊗ₜ[L] f) =
      a • hodgeTateInvariants.toHodgeTateMaps L ρ γ u f :=
  descentMap_tmul L ρ γ u a f

end hodgeTateMaps

/-- *Hodge–Tate jumps equal invariant {name}`finrank`.* When {lean}`T` is finitely generated over
{lean}`R` and {lean}`Gal(PadicAlgCl p / L)` fixes $`\gamma(R)` pointwise,
$`\operatorname{hodgeTateJump}(j_L, \rho, \gamma, u)` equals
{lean}`Module.finrank L (hodgeTateInvariants L ρ γ u)`. Both sides follow Mathlib's
{name}`Module.finrank` convention of returning $`0` in infinite dimension, and agree with the
ordinary vector-space dimension whenever the space is finite-dimensional. -/
theorem hodgeTateJump_eq_finrank_hodgeTateInvariants [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u =
      Module.finrank L (hodgeTateInvariants L ρ γ u) := by
  let : AddCommGroup (hodgeTateInvariants L ρ γ u) := Submodule.addCommGroup _
  have : Module.Free L (hodgeTateInvariants L ρ γ u) :=
    Module.Free.of_divisionRing L (hodgeTateInvariants L ρ γ u)
  rw [hodgeTateJump_def, ← (hodgeTateMaps.descentEquiv L ρ γ hγ u).finrank_eq,
    Module.finrank_baseChange]

section FiniteExtension

variable (K : Type*) [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)] [Algebra K L] [IsScalarTower K L (PadicAlgCl p)]

/-- *Restricting a {lean}`Gal(PadicAlgCl p / K)`-representation to a finite extension $`L / K`
preserves {name}`hodgeTateMaps`.* For a finite extension $`L / K` inside {lean}`PadicAlgCl p`, the
space {name}`hodgeTateMaps` of
{lean}`ρ.comp (AlgEquiv.restrictScalarsHom K : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))`
over {lean}`Gal(PadicAlgCl p / L)` equals {name}`hodgeTateMaps` of {lean}`ρ` over
{lean}`Gal(PadicAlgCl p / K)`, with no finiteness or invariance hypothesis on {lean}`T` or
{lean}`γ`. -/
theorem hodgeTateMaps_comp_restrictScalarsHom [FiniteDimensional K L]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p])
        (ρ.comp (AlgEquiv.restrictScalarsHom K :
          (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) γ u =
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u := by
  let jK : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  let rKL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom K
  have hj : jK.comp rKL = jL := by
    ext g x
    simp only [MonoidHom.comp_apply, jK, jL, rKL, AlgEquiv.restrictScalarsHom_apply,
      AlgEquiv.coe_restrictScalars]
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := ℚ_[p]) (K := K) (F := L)
    (E := PadicAlgCl p) fun _ ↦ Algebra.IsIntegral.isIntegral _
  ext f
  rw [mem_hodgeTateMaps, mem_hodgeTateMaps]
  refine forall_congr' fun x ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [eventually_comap] at hf ⊢
    filter_upwards [hf, hev] with σ hσ hfix g hg
    have hfixL : ∀ c : L, g (algebraMap L (PadicAlgCl p) c) = algebraMap L (PadicAlgCl p) c :=
      hfix g fun y ↦ by
        rw [← hg, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars]
    let gL : PadicAlgCl p ≃ₐ[L] PadicAlgCl p :=
      { g.toRingEquiv with
        map_smul' := fun c y ↦ by simp [Algebra.smul_def, hfixL c] }
    have hrg : rKL gL = g := by
      ext y
      simp only [rKL, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars, gL,
        AlgEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    exact hrg ▸ hσ gL (by rw [← DFunLike.congr_fun hj gL, MonoidHom.comp_apply, hrg, hg])
  · rw [eventually_comap] at hf ⊢
    filter_upwards [hf] with σ hσ g hg
    exact hσ (rKL g) (by rw [← MonoidHom.comp_apply, hj, hg])

/-- *Restricting a {lean}`Gal(PadicAlgCl p / K)`-representation to a finite extension $`L / K`
preserves {name}`hodgeTateJump`.* -/
theorem hodgeTateJump_comp_restrictScalarsHom [FiniteDimensional K L]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p])
        (ρ.comp (AlgEquiv.restrictScalarsHom K :
          (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) γ u =
      hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def, hodgeTateMaps_comp_restrictScalarsHom L K ρ γ u]

/-- *Galois descent equivalence for a {lean}`Gal(PadicAlgCl p / K)`-representation over a finite
extension $`L / K`.* When $`L / K` is finite, {lean}`T` is finitely generated over {lean}`R`, and
{lean}`Gal(PadicAlgCl p / L)` fixes $`\gamma(R)` pointwise, scalar extension identifies
{lean}`PadicAlgCl p ⊗[L] hodgeTateInvariants L (ρ.comp (AlgEquiv.restrictScalarsHom K)) γ u` with
{lean}`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u`. -/
noncomputable def hodgeTateMaps.descentEquivOfFinite [FiniteDimensional K L] [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    PadicAlgCl p ⊗[L]
        hodgeTateInvariants L
          (ρ.comp (AlgEquiv.restrictScalarsHom K :
            (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) γ u ≃ₗ[
        PadicAlgCl p]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  (hodgeTateMaps.descentEquiv L
      (ρ.comp (AlgEquiv.restrictScalarsHom K :
        (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) γ hγ u).trans
    (LinearEquiv.ofEq _ _ (hodgeTateMaps_comp_restrictScalarsHom L K ρ γ u))

/-- Action of {name (full := PadicComplex.hodgeTateMaps.descentEquivOfFinite)}`descentEquivOfFinite`
on a pure tensor $`a \otimes f`. -/
@[simp]
theorem hodgeTateMaps.descentEquivOfFinite_tmul [FiniteDimensional K L] [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (a : PadicAlgCl p)
    (f : hodgeTateInvariants L
      (ρ.comp (AlgEquiv.restrictScalarsHom K :
        (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) γ u) :
    (hodgeTateMaps.descentEquivOfFinite L K ρ γ hγ u (a ⊗ₜ[L] f)).val =
      a • (hodgeTateInvariants.toHodgeTateMaps L _ γ u f).val := by
  simp only [hodgeTateMaps.descentEquivOfFinite, LinearEquiv.trans_apply,
    hodgeTateMaps.descentEquiv_tmul, LinearEquiv.coe_ofEq_apply, SetLike.val_smul]

/-- *Hodge–Tate jumps of a {lean}`Gal(PadicAlgCl p / K)`-representation equal invariant
{name}`finrank` over a finite extension $`L / K`.* Both sides follow Mathlib's
{name}`Module.finrank` convention of returning $`0` in infinite dimension, and agree with the
ordinary vector-space dimension whenever the space is finite-dimensional. -/
theorem hodgeTateJump_eq_finrank_hodgeTateInvariants_of_finite [FiniteDimensional K L]
    [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u =
      Module.finrank L
        (hodgeTateInvariants L
          (ρ.comp (AlgEquiv.restrictScalarsHom K :
            (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) γ u) := by
  rw [← hodgeTateJump_comp_restrictScalarsHom L K ρ γ u]
  exact hodgeTateJump_eq_finrank_hodgeTateInvariants L _ γ hγ u

end FiniteExtension

end PadicComplex
