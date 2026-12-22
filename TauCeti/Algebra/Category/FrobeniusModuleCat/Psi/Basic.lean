/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The operator $`\psi` of a linearized Frobenius module

Let $`S` be a commutative ring with an endomorphism $`\sigma`, and let $`r : S \to S` be a _scalar
$`\psi`_: an additive map with $`r(\sigma(a) \cdot s) = a \cdot r(s)`, that is, an $`S`-linear map
from the restriction of scalars of $`S` along $`\sigma` to $`S`. For the Frobenius $`\varphi` of a
ring of periods, $`r` is the usual operator $`\psi` with
$`\psi(\varphi(a) \cdot s) = a \cdot \psi(s)`.

A linearized Frobenius module $`M` over $`(S, \sigma)`, with linearization
$`L : S \otimes_{S,\sigma} M \cong M` and Frobenius $`F m = L (1 \otimes m)`, then carries the
operator $`\psi`, given by {name}`TauCeti.FrobeniusModuleCat.psi` applied to $`M` and $`r`, a map
$`M \to M`, the tensor contraction $`s \otimes m \mapsto r s \cdot m` composed with $`L^{-1}`. Since
$`L (s \otimes m) = s \cdot F m`, it is the unique additive map with

$`\psi(s \cdot F(m)) = r(s) \cdot m`,

which is linear in the twisted sense $`\psi(\sigma(a) \cdot x) = a \cdot \psi(x)` but not
$`S`-linear. When $`r(1) = 1` it is a left inverse of the Frobenius, $`\psi(F(m)) = m`. Morphisms of
linearized Frobenius modules commute with $`\psi`, and on the unit module $`S`, whose Frobenius is
$`\sigma`, the operator $`\psi` is $`r` itself.

If $`F e = a \cdot e` for a unit $`a`, for instance for a basis vector of a module free of rank one,
then $`\psi(f \cdot e) = r(a^{-1} \cdot f) \cdot e`. The unit $`a^{-1}` cannot be moved outside
$`r`, which is not $`S`-linear: on $`S = \mathbb{Q} \times \mathbb{Q}` with $`\sigma = r` the
coordinate swap and $`a = (2, 3)`, one has $`r a^{-1} = (1/3, 1/2)` while
$`a^{-1} \cdot r(1) = (1/2, 1/3)`. Replacing $`e` by $`b \cdot e` for a unit $`b` replaces $`a` by
$`\sigma(b) \cdot a \cdot b^{-1}`, compatibly with this formula.

## Main definitions

* {forward}`TauCeti.FrobeniusModuleCat.psi`: the operator $`\psi` of a linearized Frobenius module.

## Main results

* {forward}`TauCeti.FrobeniusModuleCat.psi_eq_linearizationPsi`: $`\psi` is the operator $`\psi` of
  the linearization.
* {forward}`TauCeti.FrobeniusModuleCat.psi_smul_frobenius` and
  {forward}`TauCeti.FrobeniusModuleCat.eq_psi_iff`: $`\psi(s \cdot F(m)) = r(s) \cdot m`, and this
  characterizes $`\psi`.
* {forward}`TauCeti.FrobeniusModuleCat.leftInverse_psi_frobenius`: if $`r(1) = 1`, then
  $`\psi \circ F = id`.
* {forward}`TauCeti.FrobeniusModuleCat.psi_smul`: $`\psi(\sigma(a) \cdot x) = a \cdot \psi(x)`.
* {forward}`TauCeti.FrobeniusModuleCat.map_psi`: morphisms commute with $`\psi`.
* {forward}`TauCeti.FrobeniusModuleCat.tensorUnit_psi_apply`: on the unit module, $`\psi` is $`r`.
* {forward}`TauCeti.FrobeniusModuleCat.psi_smul_of_frobenius_eq_smul`: the rank-one formula: if
  $`F e = a \cdot e` for a unit $`a`, then $`\psi(f \cdot e) = r(a^{-1} \cdot f) \cdot e`.
* {forward}`TauCeti.FrobeniusModuleCat.psi_sum_smul_of_frobenius_eq_smul`: the same formula on a
  family of vectors on which the Frobenius is diagonal.
* {forward}`TauCeti.FrobeniusModuleCat.frobenius_units_smul_of_frobenius_eq_smul` and
  {forward}`LinearMap.map_inv_mul_inv_mul_eq_inv_mul_map_inv_mul`: under $`e \mapsto b \cdot e` the
  coefficient $`a` becomes $`a' = \sigma(b) \cdot a \cdot b^{-1}`, and
  $`r(a'^{-1} \cdot (b^{-1} \cdot f)) = b^{-1} \cdot r(a^{-1} \cdot f)`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  §9.5.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}
  (r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S)

/-- The operator $`\psi` of a linearized Frobenius module {lean}`M` along a scalar $`\psi`
{lean}`r`: the additive map $`M \to M`, linear over {lean}`S` acting through {lean}`σ` on the
source, given by the tensor contraction $`s \otimes m \mapsto r s \cdot m` after the inverse of the
linearization. It sends $`s \cdot F m` to $`r s \cdot m`. -/
noncomputable def psi (M : FrobeniusModuleCat σ) :
    (ModuleCat.restrictScalars σ).obj M.carrier ⟶ M.carrier :=
  ModuleCat.linearizationPsi r M.linearization

variable (M : FrobeniusModuleCat σ)

/-- $`\psi` is the operator $`\psi` of the linearization of {lean}`M`, so the general results on
{name}`ModuleCat.linearizationPsi` apply to it. -/
theorem psi_eq_linearizationPsi : M.psi r = ModuleCat.linearizationPsi r M.linearization :=
  (rfl)

/-- $`\psi(s \cdot F(m)) = r(s) \cdot m`. -/
@[simp]
theorem psi_smul_frobenius (s : S) (m : M.carrier) : M.psi r (s • M.frobenius m) = r s • m :=
  -- `L (s ⊗ m) = s • F m`; `s ⊗ m` uses the module `S` over itself rather than its restriction of
  -- scalars along `σ`, so the two steps are chained with `trans` rather than rewritten.
  (congrArg _ (M.linearization_hom_tmul s m).symm).trans
    (ModuleCat.linearizationPsi_hom_tmul r M.linearization s m)

/-- $`\psi(F(m)) = r(1) \cdot m`. -/
@[simp]
theorem psi_frobenius (m : M.carrier) : M.psi r (M.frobenius m) = r (1 : S) • m := by
  simpa using M.psi_smul_frobenius r 1 m

/-- If $`r(1) = 1`, then $`\psi` is a left inverse of the Frobenius. -/
theorem leftInverse_psi_frobenius (h : r (1 : S) = 1) :
    Function.LeftInverse (M.psi r) M.frobenius := fun m ↦ by
  rw [psi_frobenius, h, one_smul]

/-- $`\psi` is the unique map, linear over {lean}`S` acting through {lean}`σ` on the source, with
$`\psi(s \cdot F(m)) = r(s) \cdot m`. -/
theorem eq_psi_iff (g : (ModuleCat.restrictScalars σ).obj M.carrier ⟶ M.carrier) :
    g = M.psi r ↔ ∀ (s : S) (m : M.carrier), g (s • M.frobenius m) = r s • m := by
  rw [psi, ModuleCat.eq_linearizationPsi_iff]
  -- `L (s ⊗ m) = s • F m`, with `s ⊗ m` in the module `S` over itself as in `psi_smul_frobenius`.
  exact forall₂_congr fun s m ↦ by rw [← M.linearization_hom_tmul s m]; rfl

/-- $`\psi(\sigma(a) \cdot x) = a \cdot \psi(x)`. -/
@[simp]
theorem psi_smul (a : S) (x : M.carrier) : M.psi r (σ a • x) = a • M.psi r x :=
  ModuleCat.linearizationPsi_smul r M.linearization a x

/-- A morphism of linearized Frobenius modules commutes with $`\psi`. -/
@[simp]
theorem map_psi {M N : FrobeniusModuleCat σ} (f : M ⟶ N) (x : M.carrier) :
    f.hom.f (M.psi r x) = N.psi r (f.hom.f x) :=
  (congrArg (fun g ↦ g x) (ModuleCat.restrictScalars_map_comp_linearizationPsi r
    M.linearization N.linearization f.hom.f f.hom.f
    (map_hom_f_comp_linearization_hom f))).symm

/-- On the unit module {lean}`S`, whose Frobenius is {lean}`σ`, the operator $`\psi` is the scalar
$`\psi` {lean}`r`. -/
@[simp]
theorem tensorUnit_psi_apply (x : S) : (𝟙_ (FrobeniusModuleCat σ)).psi r x = r x := by
  have h := (𝟙_ (FrobeniusModuleCat σ)).psi_smul_frobenius r x (1 : S)
  rw [tensorUnit_frobenius_apply, map_one] at h
  -- The carrier of the unit is `S` acting on itself, so `x • 1` is `x * 1`; the scalar action is
  -- stated on the carrier rather than on `S`, so `mul_one` is applied through `congrArg`.
  exact (congrArg _ (mul_one x).symm).trans (h.trans (mul_one (r x)))

section RankOne

/-! ### The rank-one formula

If $`F e = a \cdot e` for a unit $`a`, then $`f \cdot e = (a^{-1} \cdot f) \cdot F(e)`, so
$`\psi(f \cdot e) = r(a^{-1} \cdot f) \cdot e`. On a module free of rank one on $`e` this computes
$`\psi` completely, and on a module with a basis on which the Frobenius is diagonal it computes
$`\psi` coordinatewise. The unit $`a^{-1}` stays inside $`r`: $`r` is not $`S`-linear, so
$`r(a^{-1} \cdot f)` differs from $`a^{-1} \cdot r(f)` in general. Changing $`e` to $`b \cdot e` for
a unit $`b` changes $`a` to $`\sigma(b) \cdot a \cdot b^{-1}` and the coordinate $`f` to
$`b^{-1} \cdot f`, and the formula transforms accordingly. -/

variable {M} {e : M.carrier} {a : Sˣ}

/-- *The rank-one formula for $`\psi`.* If $`F e = a \cdot e` for a unit {lean}`a`, then
$`\psi(f \cdot e) = r(a^{-1} \cdot f) \cdot e`. -/
theorem psi_smul_of_frobenius_eq_smul (he : M.frobenius e = (a : S) • e) (f : S) :
    M.psi r (f • e) = r ((↑a⁻¹ : S) * f) • e := by
  have h : f • e = ((↑a⁻¹ : S) * f) • M.frobenius e := by
    rw [he, smul_smul, mul_right_comm, Units.inv_mul, one_mul]
  -- `f • e` lies in `M` rather than in its restriction of scalars along `σ`, the source of `ψ`;
  -- the two carry the same additive structure only up to unfolding, so the steps are chained with
  -- `trans` as in `psi_smul_frobenius`.
  exact (congrArg (M.psi r) h).trans (psi_smul_frobenius r M _ e)

/-- *The formula for $`\psi` on a diagonal frame.* If $`F(e(i)) = a(i) \cdot e(i)` for units
$`a(i)`, then
$`\psi\left(\sum_{i \in s} f(i) \cdot e(i)\right) = \sum_{i \in s} r(a(i)^{-1} \cdot f(i)) \cdot e(i)`.
-/
theorem psi_sum_smul_of_frobenius_eq_smul {ι : Type*} (s : Finset ι) {e : ι → M.carrier}
    {a : ι → Sˣ} (he : ∀ i, M.frobenius (e i) = (a i : S) • e i) (f : ι → S) :
    M.psi r (∑ i ∈ s, f i • e i) = ∑ i ∈ s, r ((↑(a i)⁻¹ : S) * f i) • e i :=
  (map_sum (M.psi r).hom _ s).trans
    (Finset.sum_congr rfl fun i _ ↦ psi_smul_of_frobenius_eq_smul r (he i) (f i))

/-- If $`F e = a \cdot e`, then replacing {lean}`e` by $`b \cdot e` for a unit {lean}`b` replaces
the Frobenius coefficient {lean}`a` by {lean}`σ b * a * b⁻¹`. -/
theorem frobenius_units_smul_of_frobenius_eq_smul (he : M.frobenius e = (a : S) • e) (b : Sˣ) :
    M.frobenius ((b : S) • e) = (σ b * a * (↑b⁻¹ : S)) • ((b : S) • e) := by
  rw [M.frobenius.map_smulₛₗ, he]
  simp [smul_smul, mul_assoc]

end RankOne

end TauCeti.FrobeniusModuleCat

namespace LinearMap

variable {S : Type u} [CommRing S] {σ : S →+* S}
  (r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S)

/-- *Change of basis in the rank-one formula.* Replacing $`e` by $`b \cdot e` for a unit {lean}`b`
replaces the Frobenius coefficient {lean}`a` by {lean}`a' = σ b * a * b⁻¹`
({name}`TauCeti.FrobeniusModuleCat.frobenius_units_smul_of_frobenius_eq_smul`) and the coordinate
{lean}`f` of $`f \cdot e` by $`b^{-1} \cdot f`. The rank-one formula transforms accordingly:
$`r(a'^{-1} \cdot (b^{-1} \cdot f)) = b^{-1} \cdot r(a^{-1} \cdot f)`. -/
theorem map_inv_mul_inv_mul_eq_inv_mul_map_inv_mul {a a' : Sˣ} (b : Sˣ)
    (ha' : (a' : S) = σ b * a * ↑b⁻¹) (f : S) :
    r ((↑a'⁻¹ : S) * ((↑b⁻¹ : S) * f)) = (↑b⁻¹ : S) * r ((↑a⁻¹ : S) * f) := by
  have h : (↑a'⁻¹ : S) * ((↑b⁻¹ : S) * f) = σ (↑b⁻¹ : S) * ((↑a⁻¹ : S) * f) := by
    rw [Units.inv_mul_eq_iff_eq_mul, ha']
    calc (↑b⁻¹ : S) * f = (↑b⁻¹ : S) * f * (σ (↑b * ↑b⁻¹ : S) * (↑a * ↑a⁻¹ : S)) := by simp
      _ = σ b * a * ↑b⁻¹ * (σ (↑b⁻¹ : S) * ((↑a⁻¹ : S) * f)) := by rw [map_mul]; ring
  rw [h]
  -- `σ c * x` is, by definition, the action of `c` on the restriction of scalars of `S` along `σ`.
  exact r.map_smul (↑b⁻¹ : S) ((↑a⁻¹ : S) * f)

end LinearMap
