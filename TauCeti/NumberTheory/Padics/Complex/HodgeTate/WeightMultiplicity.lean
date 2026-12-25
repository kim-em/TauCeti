/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.FieldTheory.KrullTopology
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Hodge–Tate weight multiplicities and Hodge–Tate jumps

Let $`L` be a finite extension of $`\mathbb{Q}_p` inside {name}`PadicAlgCl` $`p`, and let $`W` be a
$`\mathbb{C}_p`-vector space equipped with a $`\mathbb{C}_p`-semilinear action $`\mathrm{act}` of
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`. For each $`u : \mathbb{Z}`, the twisted
invariant space {forward}`PadicComplex.hodgeTateTwistInvariants` applied to $`L`, $`\mathrm{act}`,
$`\mathrm{hsmul}` and $`u` (classically $`W\{u\} := W(u)^{G_L}`) is the $`L`-subspace of $`W` (with
scalars restricted from {name}`PadicAlgCl` $`p` to $`L`) consisting of vectors $`w` satisfying
$`\chi(g)^u \cdot \mathrm{act}(g, w) = w` for all
$`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`. An equivariant $`\mathbb{C}_p`-linear
map $`f` from $`W` to $`W'` induces an $`L`-linear map
{forward}`PadicComplex.hodgeTateTwistInvariantsMap` between twisted invariant spaces.

When $`W` admits a finite $`\mathbb{C}_p`-basis $`(e(i))_{i \in \iota}` of twisted eigenvectors
$`\mathrm{act}(g, e(i)) = \chi(g)^{-k(i)} \cdot e(i)` (so
$`W \simeq \bigoplus i, \mathbb{C}_p(-k i)` is Hodge–Tate with weights $`-k(i)`), Tate's theorem
({name}`PadicComplex.eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq`) kills every coordinate
with $`k i \ne u` and the Ax–Sen–Tate theorem ({name}`PadicComplex.fixedPoints_algEquiv_eq_range`)
identifies each coordinate with $`k(i) = u` as an element of $`L`. This yields an $`L`-linear
equivalence {forward}`PadicComplex.hodgeTateTwistInvariantsEquivPi` between $`W\{u\}` and
$`\{i \mid k(i) = u\} \to L`, so $`\operatorname{finrank}_L(W\{u\}) = \#\{i \mid k(i) = u\}`.

When $`W` models the base change $`\mathbb{C}_p \otimes_{R, \gamma} T` of an $`R`-linear
representation $`\rho` of $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)` via an equivariant
$`\gamma`-semilinear map $`\iota T` from $`T` to $`W` whose dual pullback precomposition with ιT,
{name}`LinearMap.lcompₛₗ` over {name}`RingHom.id` of $`\mathbb{C}_p` is bijective (for the canonical
base change $`\mathbb{C}_p \otimes_{R} T` with
$`\gamma = \operatorname{algebraMap}(R, \mathbb{C}_p)`, this bijectivity is proved in
{name (scope := "TauCeti.LinearAlgebra.TensorProduct.ScalarExtension")}`TensorProduct.bijective_lcompₛₗ_mkSemilinear`
in {module}`TauCeti.LinearAlgebra.TensorProduct.ScalarExtension`), pulling back
{name}`Module.Basis.dualBasis` of $`e` produces a $`\mathbb{C}_p`-basis of the space of
$`\gamma`-semilinear maps from $`T` to $`\mathbb{C}_p` consisting of Hodge–Tate maps of weights
$`k(i)`. Consequently the multiset of Hodge–Tate jumps is
$`\operatorname{map}(k, \operatorname{univ})`
({forward}`PadicComplex.hasHodgeTateJumps_of_hodgeTateBasis`), and
$`\operatorname{hodgeTateJump}(j_L, \rho, \gamma, u) = \operatorname{finrank}_L(W\{u\})`
({forward}`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`).

## Main definitions

* {forward}`PadicComplex.hodgeTateTwistInvariants`: the $`L`-subspace $`W\{u\} = W(u)^{G_L}` of a
  $`\mathbb{C}_p`-semilinear $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`-space $`W`.
* {forward}`PadicComplex.hodgeTateTwistInvariantsMap`: the $`L`-linear map on twisted invariants
  induced by an equivariant $`\mathbb{C}_p`-linear map.
* {forward}`PadicComplex.hodgeTateTwistInvariantsEquivPi`: for a finite $`\mathbb{C}_p`-basis $`e`
  of twisted eigenvectors of weights $`-k(i)`, the $`L`-linear equivalence
  $`\operatorname{hodgeTateTwistInvariants}(L, \mathrm{act}, \mathrm{hsmul}, u) \simeq_{L} (\{i \mid k(i) = u\} \to L)`.

## Main results

* {forward}`PadicComplex.act_smul_intermediateField`: a $`\mathbb{C}_p`-semilinear
  $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`-action is linear over $`L` inside
  $`\mathbb{C}_p`.
* {forward}`PadicComplex.repr_act`: for a Hodge–Tate basis $`e`,
  $`\operatorname{repr}_e(\mathrm{act}(g, w))_i = \chi(g)^{-k(i)} \cdot (g \bullet \operatorname{repr}_e(w)_i)`.
* {forward}`PadicComplex.addEquiv_map_smul_coe`: scalar-tower conversion for $`L`-scalar
  multiplication on {name}`RestrictScalars` of $`L`, {name}`PadicAlgCl` $`p` and $`W`.
* {forward}`PadicComplex.mem_hodgeTateTwistInvariants`,
  {forward}`PadicComplex.hodgeTateTwistInvariants.ext`: membership characterization and
  extensionality for
  {forward (full := PadicComplex.hodgeTateTwistInvariants)}`hodgeTateTwistInvariants`.
* {forward}`PadicComplex.hodgeTateTwistInvariantsMap_apply`,
  {forward}`PadicComplex.hodgeTateTwistInvariantsMap_id`,
  {forward}`PadicComplex.hodgeTateTwistInvariantsMap_comp`: evaluation, identity, and composition
  formulas for
  {forward (full := PadicComplex.hodgeTateTwistInvariantsMap)}`hodgeTateTwistInvariantsMap`.
* {forward}`PadicComplex.twist_sub_mul_smul_repr_eq`: the coordinate equivariance identity for a
  vector in {forward (full := PadicComplex.hodgeTateTwistInvariants)}`hodgeTateTwistInvariants` with
  respect to a Hodge–Tate basis.
* {forward}`PadicComplex.repr_eq_zero_of_mem_hodgeTateTwistInvariants`: coordinates with
  $`k i \ne u` vanish.
* {forward}`PadicComplex.exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants`: coordinates with
  $`k(i) = u` lie in $`L`.
* {forward}`PadicComplex.sum_repr_smul_eq_of_mem_hodgeTateTwistInvariants`: a vector in $`W\{u\}`
  equals the sum of its weight-$`u` basis terms.
* {forward}`PadicComplex.sum_smul_mem_hodgeTateTwistInvariants`: any $`L`-linear combination of
  basis vectors of weight $`-u` lies in
  {forward (full := PadicComplex.hodgeTateTwistInvariants)}`hodgeTateTwistInvariants`.
* {forward}`PadicComplex.hodgeTateTwistInvariantsEquivPi_symm_apply`,
  {forward}`PadicComplex.hodgeTateTwistInvariantsEquivPi_apply`: inverse and forward coordinate
  formulas for
  {forward (full := PadicComplex.hodgeTateTwistInvariantsEquivPi)}`hodgeTateTwistInvariantsEquivPi`.
* {forward}`PadicComplex.finrank_hodgeTateTwistInvariants_eq_card`:
  $`\operatorname{finrank}_L(\operatorname{hodgeTateTwistInvariants}(L, \mathrm{act}, \mathrm{hsmul}, u)) = \#\{i \in \operatorname{univ} \mid k(i) = u\}`.
* {forward}`PadicComplex.coord_comp_mem_hodgeTateMaps`,
  {forward}`PadicComplex.dualBasis_map_lcompₛₗ_mem_hodgeTateMaps`: pulling back
  {name}`Module.Basis.coord` of $`e` at $`i` (or {name}`Module.Basis.dualBasis` of $`e` at $`i`)
  along an equivariant $`\gamma`-semilinear map $`\iota T` from $`T` to $`W` produces a
  weight-$`k(i)` Hodge–Tate map.
* {forward}`PadicComplex.hasHodgeTateJumps_of_hodgeTateBasis`: the multiset of Hodge–Tate jumps is
  $`\operatorname{map}(k, \operatorname{univ})`.
* {forward}`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`: equality
  $`\operatorname{hodgeTateJump}(j_L, \rho, \gamma, u) = \operatorname{finrank}_L(\operatorname{hodgeTateTwistInvariants}(L, \mathrm{act}, \mathrm{hsmul}, u))`.

## References

* J. Tate, _p-divisible groups_, Local Fields (Driebergen, 1966), Springer, 1967, §3.
* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque 223 (1994).
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_ (2009), §2.
-/

public section

open Topology Filter Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))

section SemilinearBasis

variable {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
  (act : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W →+ W)
  (hsmul : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W),
    act g (c • w) = (g • c) • act g w)

include hsmul in
/-- A $`\mathbb{C}_p`-semilinear action of {lean}`Gal(PadicAlgCl p / L)` is linear over scalars in
{lean}`L` inside $`\mathbb{C}_p`. -/
theorem act_smul_intermediateField (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (a : L) (w : W) :
    act g (((a : PadicAlgCl p) : ℂ_[p]) • w) = ((a : PadicAlgCl p) : ℂ_[p]) • act g w := by
  rw [hsmul, algEquiv_smul_coe_intermediateField]

include hsmul in
/-- For a $`\mathbb{C}_p`-basis {lean}`e` of twisted eigenvectors
$`\mathrm{act}(g, e(j)) = \chi(g)^{-k(j)} \cdot e(j)`, the {lean}`i`-th coordinate of
{lean}`act g w` is $`\chi(g)^{-k(i)} \cdot (g \bullet \operatorname{repr}_e(w)_i)`. -/
theorem repr_act {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (w : W) (i : ι) :
    e.repr (act g w) i = twist (-k i) g.toRingEquiv * g • e.repr w i := by
  have hact : act g w =
      ∑ j ∈ (e.repr w).support, (twist (-k j) g.toRingEquiv * g • e.repr w j) • e j := by
    conv_lhs => rw [← e.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, hsmul, he, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [hact]
  exact e.repr_finsetSum_smul_self_apply (e.repr w).support
    (fun j ↦ twist (-k j) g.toRingEquiv * g • e.repr w j)
    fun hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]

section TwistInvariants

variable [Module (PadicAlgCl p) W] [IsScalarTower (PadicAlgCl p) ℂ_[p] W]

/-- Scalar-tower conversion for {lean}`L`-scalar multiplication on
{lean}`RestrictScalars L (PadicAlgCl p) W` viewed in the $`\mathbb{C}_p`-module {lean}`W`. -/
theorem addEquiv_map_smul_coe (c : L) (w : RestrictScalars L (PadicAlgCl p) W) :
    RestrictScalars.addEquiv L (PadicAlgCl p) W (c • w) =
      ((c : PadicAlgCl p) : ℂ_[p]) • RestrictScalars.addEquiv L (PadicAlgCl p) W w := by
  rw [RestrictScalars.addEquiv_map_smul, IntermediateField.algebraMap_apply,
    ← algebraMap_smul (R := PadicAlgCl p) ℂ_[p] (c : PadicAlgCl p), ← coe_eq]

/-- The {lean}`L`-vector space $`W\{u\} = W(u)^{G_L}` of twisted
{lean}`Gal(PadicAlgCl p / L)`-invariants of {lean}`W`: vectors $`w : W` (viewed in
{lean}`RestrictScalars L (PadicAlgCl p) W`) satisfying $`\chi(g)^u \cdot \mathrm{act}(g, w) = w` for
all $`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / L)`. -/
noncomputable def hodgeTateTwistInvariants (u : ℤ) :
    Submodule L (RestrictScalars L (PadicAlgCl p) W) where
  carrier := {w | ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p,
    twist u g.toRingEquiv • act g (RestrictScalars.addEquiv L (PadicAlgCl p) W w) =
      RestrictScalars.addEquiv L (PadicAlgCl p) W w}
  zero_mem' g := by simp
  add_mem' hw hw' g := by
    simp only [map_add, smul_add, hw g, hw' g]
  smul_mem' c w hw g := by
    rw [addEquiv_map_smul_coe, act_smul_intermediateField L act hsmul,
      smul_comm (twist u g.toRingEquiv), hw g]

variable {L act hsmul} in
/-- Characterization of membership in {name}`hodgeTateTwistInvariants`. -/
@[simp]
theorem mem_hodgeTateTwistInvariants {u : ℤ} {w : RestrictScalars L (PadicAlgCl p) W} :
    w ∈ hodgeTateTwistInvariants L act hsmul u ↔
      ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p,
        twist u g.toRingEquiv • act g (RestrictScalars.addEquiv L (PadicAlgCl p) W w) =
          RestrictScalars.addEquiv L (PadicAlgCl p) W w :=
  Iff.rfl

variable {L act hsmul} in
/-- Two elements of {lean}`hodgeTateTwistInvariants L act hsmul u` are equal iff their underlying
vectors in {lean}`W` agree. -/
@[ext]
theorem hodgeTateTwistInvariants.ext {u : ℤ} {w w' : hodgeTateTwistInvariants L act hsmul u}
    (h : RestrictScalars.addEquiv L (PadicAlgCl p) W w.val =
      RestrictScalars.addEquiv L (PadicAlgCl p) W w'.val) : w = w' :=
  Subtype.ext ((RestrictScalars.addEquiv L (PadicAlgCl p) W).injective h)

/-- An equivariant $`\mathbb{C}_p`-linear map $`f` from $`W` to $`W'` induces an {lean}`L`-linear
map from $`W\{u\}` to $`W'\{u\}` on twisted invariants. -/
noncomputable def hodgeTateTwistInvariantsMap {W' : Type*} [AddCommGroup W'] [Module ℂ_[p] W']
    [Module (PadicAlgCl p) W'] [IsScalarTower (PadicAlgCl p) ℂ_[p] W']
    (act' : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W' →+ W')
    (hsmul' : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W'),
      act' g (c • w) = (g • c) • act' g w)
    (f : W →ₗ[ℂ_[p]] W') (hf : ∀ g w, act' g (f w) = f (act g w)) (u : ℤ) :
    hodgeTateTwistInvariants L act hsmul u →ₗ[L] hodgeTateTwistInvariants L act' hsmul' u where
  toFun w :=
    ⟨(RestrictScalars.addEquiv L (PadicAlgCl p) W').symm
        (f (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val)),
      mem_hodgeTateTwistInvariants.mpr fun g ↦ by
        rw [AddEquiv.apply_symm_apply, hf, ← f.map_smul,
          mem_hodgeTateTwistInvariants.mp w.property g]⟩
  map_add' w₁ w₂ := by
    apply hodgeTateTwistInvariants.ext
    simp
  map_smul' c w := by
    apply hodgeTateTwistInvariants.ext
    simp

/-- Evaluation formula for {name}`hodgeTateTwistInvariantsMap`. -/
@[simp]
theorem hodgeTateTwistInvariantsMap_apply {W' : Type*} [AddCommGroup W'] [Module ℂ_[p] W']
    [Module (PadicAlgCl p) W'] [IsScalarTower (PadicAlgCl p) ℂ_[p] W']
    (act' : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W' →+ W')
    (hsmul' : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W'),
      act' g (c • w) = (g • c) • act' g w)
    (f : W →ₗ[ℂ_[p]] W') (hf : ∀ g w, act' g (f w) = f (act g w)) (u : ℤ)
    (w : hodgeTateTwistInvariants L act hsmul u) :
    RestrictScalars.addEquiv L (PadicAlgCl p) W'
        (hodgeTateTwistInvariantsMap L act hsmul act' hsmul' f hf u w).val =
      f (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) :=
  AddEquiv.apply_symm_apply _ _

/-- {name}`hodgeTateTwistInvariantsMap` preserves the identity map. -/
@[simp]
theorem hodgeTateTwistInvariantsMap_id (u : ℤ) :
    hodgeTateTwistInvariantsMap L act hsmul act hsmul LinearMap.id (fun _ _ ↦ rfl) u =
      LinearMap.id := by
  ext w
  simp

/-- {name}`hodgeTateTwistInvariantsMap` preserves composition of equivariant $`\mathbb{C}_p`-linear
maps. -/
@[simp]
theorem hodgeTateTwistInvariantsMap_comp
    {W' W'' : Type*} [AddCommGroup W'] [Module ℂ_[p] W'] [Module (PadicAlgCl p) W']
    [IsScalarTower (PadicAlgCl p) ℂ_[p] W']
    [AddCommGroup W''] [Module ℂ_[p] W''] [Module (PadicAlgCl p) W'']
    [IsScalarTower (PadicAlgCl p) ℂ_[p] W'']
    (act' : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W' →+ W')
    (hsmul' : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W'),
      act' g (c • w) = (g • c) • act' g w)
    (act'' : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W'' →+ W'')
    (hsmul'' : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W''),
      act'' g (c • w) = (g • c) • act'' g w)
    (g : W' →ₗ[ℂ_[p]] W'') (hg : ∀ σ w, act'' σ (g w) = g (act' σ w))
    (f : W →ₗ[ℂ_[p]] W') (hf : ∀ σ w, act' σ (f w) = f (act σ w)) (u : ℤ) :
    (hodgeTateTwistInvariantsMap L act' hsmul' act'' hsmul'' g hg u).comp
        (hodgeTateTwistInvariantsMap L act hsmul act' hsmul' f hf u) =
      hodgeTateTwistInvariantsMap L act hsmul act'' hsmul'' (g.comp f)
        (fun σ w ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hf]) u := by
  ext w
  simp

/-- Coordinate equivariance for a twisted invariant vector in a Hodge–Tate basis: if $`w \in W\{u\}`
and $`\mathrm{act}(g, e(j)) = \chi(g)^{-k(j)} \cdot e(j)`, then each coordinate satisfies
$`\chi(g)^{u - k(i)} \cdot (g \bullet \operatorname{repr}_e(w)_i) = \operatorname{repr}_e(w)_i`. -/
theorem twist_sub_mul_smul_repr_eq {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u)
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι) :
    twist (u - k i) g.toRingEquiv *
        g • e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i := by
  simpa [Basis.coord_apply, repr_act L act hsmul e he, ← mul_assoc, ← twist_add,
    ← sub_eq_add_neg] using congrArg (e.coord i) (mem_hodgeTateTwistInvariants.mp hw g)

/-- By Tate's theorem, every coordinate of a vector in $`W\{u\}` at a basis index {lean}`i` with
{lean}`k i ≠ u` vanishes. -/
theorem repr_eq_zero_of_mem_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u)
    {i : ι} (hi : k i ≠ u) :
    e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i = 0 := by
  refine eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := L)
    (sub_ne_zero.mpr hi.symm) fun g ↦ ?_
  simpa only [← twist_def] using twist_sub_mul_smul_repr_eq L act hsmul e he hw g i

/-- By the Ax–Sen–Tate theorem, every coordinate of a vector in $`W\{u\}` at a basis index {lean}`i`
with {lean}`k i = u` lies in {lean}`L`. -/
theorem exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u)
    {i : ι} (hi : k i = u) :
    ∃ a : L, ((a : PadicAlgCl p) : ℂ_[p]) =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i := by
  have hfix : e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i ∈
      MulAction.fixedPoints (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) ℂ_[p] :=
    MulAction.mem_fixedPoints.mpr fun g ↦ by
      have h := twist_sub_mul_smul_repr_eq L act hsmul e he hw g i
      rw [hi, sub_self, twist_zero, one_mul] at h
      exact h
  exact Set.mem_range.mp ((fixedPoints_algEquiv_eq_range L).subset hfix)

/-- Every vector $`w \in W\{u\}` expands in a finite Hodge–Tate basis {lean}`e` using only the basis
vectors of weight $`-u`. -/
theorem sum_repr_smul_eq_of_mem_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u) :
    ∑ i : {i : ι // k i = u},
        e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i.val • e i.val =
      RestrictScalars.addEquiv L (PadicAlgCl p) W w := by
  conv_rhs => rw [← e.sum_repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ k i = u)]
  have h0 : ∑ i : {i : ι // ¬k i = u},
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i.val • e i.val = 0 :=
    Fintype.sum_eq_zero _ fun i ↦ by
      rw [repr_eq_zero_of_mem_hodgeTateTwistInvariants L act hsmul e he hw i.property, zero_smul]
  rw [h0, add_zero]

/-- Any {lean}`L`-linear combination of basis vectors of weight $`-u` lies in
{lean}`hodgeTateTwistInvariants L act hsmul u`. -/
theorem sum_smul_mem_hodgeTateTwistInvariants {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W)
    {k : ι → ℤ} (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    (c : {i : ι // k i = u} → L) :
    (RestrictScalars.addEquiv L (PadicAlgCl p) W).symm
        (∑ i : {i : ι // k i = u}, (((c i : L) : PadicAlgCl p) : ℂ_[p]) • e i.val) ∈
      hodgeTateTwistInvariants L act hsmul u := by
  rw [mem_hodgeTateTwistInvariants]
  intro g
  rw [AddEquiv.apply_symm_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [act_smul_intermediateField L act hsmul, he, smul_comm (twist u g.toRingEquiv)]
  simp [smul_smul, ← twist_add, i.property]

private noncomputable def hodgeTateTwistInvariantsFromPi {ι : Type*} [Fintype ι]
    (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    ({i : ι // k i = u} → L) →ₗ[L] hodgeTateTwistInvariants L act hsmul u where
  toFun c := ⟨_, sum_smul_mem_hodgeTateTwistInvariants L act hsmul e he c⟩
  map_add' c₁ c₂ := by
    apply hodgeTateTwistInvariants.ext
    simp [UniformSpace.Completion.coe_add, ← Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    apply hodgeTateTwistInvariants.ext
    rw [SetLike.val_smul, addEquiv_map_smul_coe]
    simp [UniformSpace.Completion.coe_mul, Finset.smul_sum, smul_smul]

private theorem hodgeTateTwistInvariantsFromPi_apply {ι : Type*} [Fintype ι]
    (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (c : {i : ι // k i = u} → L) :
    RestrictScalars.addEquiv L (PadicAlgCl p) W
        (hodgeTateTwistInvariantsFromPi L act hsmul e he u c).val =
      ∑ i : {i : ι // k i = u}, (((c i : L) : PadicAlgCl p) : ℂ_[p]) • e i.val :=
  AddEquiv.apply_symm_apply _ _

private theorem repr_hodgeTateTwistInvariantsFromPi {ι : Type*} [Fintype ι]
    (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (c : {i : ι // k i = u} → L) (i : {i : ι // k i = u}) :
    e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W
        (hodgeTateTwistInvariantsFromPi L act hsmul e he u c).val) i.val =
      (((c i : L) : PadicAlgCl p) : ℂ_[p]) := by
  classical
  have hEq : e.coord i.val (RestrictScalars.addEquiv L (PadicAlgCl p) W
      (hodgeTateTwistInvariantsFromPi L act hsmul e he u c).val) =
      (((c i : L) : PadicAlgCl p) : ℂ_[p]) := by
    rw [hodgeTateTwistInvariantsFromPi_apply, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [LinearMap.map_smul, Basis.coord_apply, Basis.repr_self_apply]
      simp [Subtype.val_injective.ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simpa only [Basis.coord_apply] using hEq

private theorem hodgeTateTwistInvariantsFromPi_bijective [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    Function.Bijective (hodgeTateTwistInvariantsFromPi L act hsmul e he u) := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun w ↦ ?_⟩
  · ext i
    apply UniformSpace.Completion.coe_injective
    rw [← repr_hodgeTateTwistInvariantsFromPi L act hsmul e he u c₁ i,
      ← repr_hodgeTateTwistInvariantsFromPi L act hsmul e he u c₂ i, h]
  · choose a ha using fun i : {i : ι // k i = u} ↦
      exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants L act hsmul e he w.property i.property
    refine ⟨a, ?_⟩
    apply hodgeTateTwistInvariants.ext
    rw [hodgeTateTwistInvariantsFromPi_apply]
    simpa only [ha] using
      sum_repr_smul_eq_of_mem_hodgeTateTwistInvariants L act hsmul e he w.property

/-- For a finite $`\mathbb{C}_p`-basis {lean}`e` of twisted eigenvectors
$`\mathrm{act}(g, e(i)) = \chi(g)^{-k(i)} \cdot e(i)` over a finite extension $`L / \mathbb{Q}_p`,
the {lean}`e`-coordinates at {lean}`{i // k i = u}` identify
{lean}`hodgeTateTwistInvariants L act hsmul u` {lean}`L`-linearly with {lean}`{i // k i = u} → L`.
-/
noncomputable def hodgeTateTwistInvariantsEquivPi [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    hodgeTateTwistInvariants L act hsmul u ≃ₗ[L] ({i : ι // k i = u} → L) :=
  (LinearEquiv.ofBijective (hodgeTateTwistInvariantsFromPi L act hsmul e he u)
    (hodgeTateTwistInvariantsFromPi_bijective L act hsmul e he u)).symm

/-- Inverse formula for {name}`hodgeTateTwistInvariantsEquivPi`. -/
@[simp]
theorem hodgeTateTwistInvariantsEquivPi_symm_apply [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (c : {i : ι // k i = u} → L) :
    RestrictScalars.addEquiv L (PadicAlgCl p) W
        ((hodgeTateTwistInvariantsEquivPi L act hsmul e he u).symm c).val =
      ∑ i : {i : ι // k i = u}, (((c i : L) : PadicAlgCl p) : ℂ_[p]) • e i.val := by
  rw [hodgeTateTwistInvariantsEquivPi, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    hodgeTateTwistInvariantsFromPi_apply]

/-- Forward coordinate formula for {name}`hodgeTateTwistInvariantsEquivPi`. -/
@[simp]
theorem hodgeTateTwistInvariantsEquivPi_apply [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (w : hodgeTateTwistInvariants L act hsmul u) (i : {i : ι // k i = u}) :
    ((hodgeTateTwistInvariantsEquivPi L act hsmul e he u w i : PadicAlgCl p) : ℂ_[p]) =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i.val := by
  rw [← repr_hodgeTateTwistInvariantsFromPi L act hsmul e he u
      (hodgeTateTwistInvariantsEquivPi L act hsmul e he u w) i,
    hodgeTateTwistInvariantsEquivPi, LinearEquiv.apply_ofBijective_symm_apply]

/-- The {lean}`L`-dimension of {lean}`hodgeTateTwistInvariants L act hsmul u` equals the number of
basis elements of weight $`-u`. -/
theorem finrank_hodgeTateTwistInvariants_eq_card [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    Module.finrank L (hodgeTateTwistInvariants L act hsmul u) =
      (Finset.univ.filter fun i ↦ k i = u).card := by
  rw [(hodgeTateTwistInvariantsEquivPi L act hsmul e he u).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype]

end TwistInvariants

section RepresentationComparison

variable {R T : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]
  {ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T} {γ : R →+* ℂ_[p]}

include hsmul in
/-- Pulling back the {lean}`i`-th coordinate functional {lean}`e.coord i` along an equivariant
{lean}`γ`-semilinear map {lean}`ιT : T →ₛₗ[γ] W` produces a Hodge–Tate map of weight {lean}`k i`. -/
theorem coord_comp_mem_hodgeTateMaps {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x)) (i : ι) :
    (e.coord i).comp ιT ∈
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (k i) := by
  refine mem_hodgeTateMaps.mpr fun x ↦ Eventually.of_forall fun g ↦ ?_
  simpa [Basis.coord_apply, hι g x, AlgEquiv.restrictScalarsHom_apply,
    UniformSpace.Completion.algEquiv_restrictScalars_smul (R := ℚ_[p]),
    AlgEquiv.toRingEquiv_restrictScalars] using repr_act L act hsmul e he g (ιT x) i

include hsmul in
/-- If {lean}`e` is a Hodge–Tate basis of weights {lean}`-k i` and {lean}`ιT : T →ₛₗ[γ] W` is
equivariant with bijective dual pullback precomposition with ιT, {name}`LinearMap.lcompₛₗ` over
{name}`RingHom.id` of $`\mathbb{C}_p`, then each pulled-back dual basis element is a Hodge–Tate map
of weight {lean}`k i`. -/
theorem dualBasis_map_lcompₛₗ_mem_hodgeTateMaps {ι : Type*} [Finite ι] [DecidableEq ι]
    (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (LinearMap.lcompₛₗ ℂ_[p] ℂ_[p] (RingHom.id ℂ_[p]) ιT))
    (i : ι) :
    e.dualBasis.map (LinearEquiv.ofBijective
        (LinearMap.lcompₛₗ ℂ_[p] ℂ_[p] (RingHom.id ℂ_[p]) ιT) hdual) i ∈
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (k i) := by
  rw [Basis.map_apply, LinearEquiv.ofBijective_apply, congrFun e.coe_dualBasis i]
  have hcomp : LinearMap.lcompₛₗ ℂ_[p] ℂ_[p] (RingHom.id ℂ_[p]) ιT (e.coord i) =
      (e.coord i).comp ιT :=
    LinearMap.ext fun x ↦ LinearMap.lcompₛₗ_apply ιT (e.coord i) x
  rw [hcomp]
  exact coord_comp_mem_hodgeTateMaps L act hsmul e he ιT hι i

include hsmul in
/-- *Multiset of Hodge–Tate jumps from a Hodge–Tate basis of {lean}`W`.* If {lean}`W` has a finite
$`\mathbb{C}_p`-basis {lean}`e` of twisted eigenvectors
$`\mathrm{act}(g, e(i)) = \chi(g)^{-k(i)} \cdot e(i)` and an equivariant {lean}`γ`-semilinear map
{lean}`ιT : T →ₛₗ[γ] W` whose dual pullback is bijective, then the multiset of Hodge–Tate jumps is
{lean}`Finset.univ.val.map k`. -/
theorem hasHodgeTateJumps_of_hodgeTateBasis [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (LinearMap.lcompₛₗ ℂ_[p] ℂ_[p] (RingHom.id ℂ_[p]) ιT)) :
    HasHodgeTateJumps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (Finset.univ.val.map k) := by
  classical
  exact hasHodgeTateJumps_of_basis L.range_restrictScalarsHom_mem_nhds_one
    (e.dualBasis.map (LinearEquiv.ofBijective _ hdual))
    (dualBasis_map_lcompₛₗ_mem_hodgeTateMaps L act hsmul e he ιT hι hdual)

variable [Module (PadicAlgCl p) W] [IsScalarTower (PadicAlgCl p) ℂ_[p] W]

/-- *Hodge–Tate jumps equal twisted-invariant multiplicities.* If {lean}`W` has a finite
$`\mathbb{C}_p`-basis {lean}`e` of twisted eigenvectors
$`\mathrm{act}(g, e(i)) = \chi(g)^{-k(i)} \cdot e(i)` and an equivariant {lean}`γ`-semilinear map
{lean}`ιT : T →ₛₗ[γ] W` identifying the $`\mathbb{C}_p`-linear dual of $`W` with the space of
$`\gamma`-semilinear maps from $`T` to $`\mathbb{C}_p` by precomposition, then
$`\operatorname{hodgeTateJump}(j_L, \rho, \gamma, u) = \operatorname{finrank}_L(\operatorname{hodgeTateTwistInvariants}(L, \mathrm{act}, \mathrm{hsmul}, u))`.
-/
theorem hodgeTateJump_eq_finrank_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Finite ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (LinearMap.lcompₛₗ ℂ_[p] ℂ_[p] (RingHom.id ℂ_[p]) ιT)) (u : ℤ) :
    hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u =
      Module.finrank L (hodgeTateTwistInvariants L act hsmul u) := by
  classical
  have := Fintype.ofFinite ι
  rw [hodgeTateJump_eq_card_of_basis L.range_restrictScalarsHom_mem_nhds_one
      (e.dualBasis.map (LinearEquiv.ofBijective _ hdual))
      (dualBasis_map_lcompₛₗ_mem_hodgeTateMaps L act hsmul e he ιT hι hdual) u,
    finrank_hodgeTateTwistInvariants_eq_card L act hsmul e he u]

end RepresentationComparison

end SemilinearBasis

end PadicComplex
