/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RepresentationTheory.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling coefficients of a monoid algebra back along a map

For an injective map $`f : M \to N`, Mathlib's {name}`MonoidAlgebra.comapDomain`, applied to $`f`
and its injectivity proof $`hf`, a map $`R[N] \to R[M]`, keeps the coefficients of an element of
$`R[N]` at the points of the range of $`f` and drops the others. This file adds its interaction with
the module structure and with {name}`MonoidAlgebra.mapDomain`, and, for an injective group
homomorphism $`\varphi` from $`K` to $`G`, its interaction with multiplication.

Along $`\varphi`, $`\operatorname{comapDomain}(\varphi)` is the _restriction to the subgroup_
{forward_lean}`Set.range φ`: it is a retraction of $`\operatorname{mapDomain}(\varphi)`, and it is
linear for the two-sided action of $`R[K]` on $`R[G]` through $`\operatorname{mapDomain}(\varphi)`.
Together with the monomials at a transversal of {forward_lean}`Set.range φ` it decomposes every
element of $`R[G]`: for a family $`t` of representatives of the right cosets
$`\operatorname{range}(\varphi) \cdot t(i)`,
$`y = \sum_i \operatorname{mapDomain}(\varphi, \operatorname{comapDomain}(\varphi, y \cdot \operatorname{single}((t(i))^{-1}, 1))) \cdot \operatorname{single}(t(i), 1)`,
and symmetrically for the left cosets. These identities are what show that $`R[G]` is free over
$`R[K]` on the coset representatives with explicit coordinates, and they are the levelwise input for
the same statement about completed group algebras.

When $`M` is finite, coefficients can be pulled back along an arbitrary map $`f : M \to N`,
injective or not: {forward}`MonoidAlgebra.comapDomainOfFinite`, applied to $`R` and $`f`, a map
$`R[N] \to R[M]`, sends $`x` to $`m \mapsto x(f m)`. It sends $`\operatorname{single}(n, r)` to
$`\sum_{f(m) = n} \operatorname{single}(m, r)`, and for an equivariant $`f` it intertwines the
permutation representations {name}`Representation.ofMulAction`.

## Main results

* {forward}`MonoidAlgebra.comapDomain_smul`: {name (full := MonoidAlgebra.comapDomain)}`comapDomain`
  commutes with scalar multiplication.
* {forward}`MonoidAlgebra.comapDomainLinearMap`: along an injective monoid homomorphism,
  {name (full := MonoidAlgebra.comapDomain)}`comapDomain` as an $`R`-linear map, with its
  coefficients, {forward}`MonoidAlgebra.comapDomainLinearMap_id`,
  {forward}`MonoidAlgebra.comapDomainLinearMap_comp` and
  {forward}`MonoidAlgebra.comapDomainLinearMap_one`, and its commutation with a change of
  coefficients, {forward}`MonoidAlgebra.comapDomainLinearMap_mapRingHom`.
* {forward}`MonoidAlgebra.comapDomain_mapDomain`: $`\operatorname{comapDomain}(f)` is a retraction
  of $`\operatorname{mapDomain}(f)`.
* {forward}`MonoidAlgebra.comapDomainOfFinite`: for finite $`M`, pulling coefficients back along any
  map $`f : M \to N`, as an $`R`-linear map, with its coefficients and its equivariance
  {forward}`MonoidAlgebra.comapDomainOfFinite_ofMulAction`.
* {forward}`MonoidAlgebra.mapDomain_comapDomain_eq_comapDomain_mapDomain`:
  {name (full := MonoidAlgebra.comapDomain)}`comapDomain` commutes with
  {name (full := MonoidAlgebra.mapDomain)}`mapDomain` along a commutative square in which every
  point mapped into the range of one injection already lies in the range of the other.
* {forward}`MonoidAlgebra.comapDomain_mapDomain_mul`,
  {forward}`MonoidAlgebra.comapDomain_mul_mapDomain`: along an injective group homomorphism
  $`\varphi`, $`\operatorname{comapDomain}(\varphi)` is linear for the left and right actions of the
  source group algebra through $`\operatorname{mapDomain}(\varphi)`. The left version only needs a
  monoid as target, and has the additive form {forward}`AddMonoidAlgebra.comapDomain_mapDomain_mul`.
* {forward}`MonoidAlgebra.sum_mapDomain_comapDomain_mul_single`,
  {forward}`MonoidAlgebra.sum_single_mul_mapDomain_comapDomain`: the decomposition of an element of
  $`R[G]` along representatives of the right, respectively left, cosets of
  {forward_lean}`Set.range φ`.
-/

public section

namespace MonoidAlgebra

variable {R : Type*} [Semiring R]

section Map

variable {M N : Type*}

/-- {name}`comapDomain` commutes with scalar multiplication. -/
@[simp]
theorem comapDomain_smul {S : Type*} [SMulZeroClass S R] (f : M → N) (hf : f.Injective) (s : S)
    (x : MonoidAlgebra R N) : comapDomain f hf (s • x) = s • comapDomain f hf x :=
  ext <| by simp [Finsupp.comapDomain_smul_of_injective hf]

/-- Pulling back along an injective map the coefficients pushed forward along it recovers the
original element. -/
@[simp]
theorem comapDomain_mapDomain (f : M → N) (hf : f.Injective) (x : MonoidAlgebra R M) :
    comapDomain f hf (mapDomain f x) = x :=
  ext <| by rw [coeff_comapDomain, coeff_mapDomain, Finsupp.comapDomain_mapDomain _ hf]

/-- A monomial pulled back and pushed forward along an injective map survives exactly when its
index lies in the range of the map. -/
theorem mapDomain_comapDomain_single (f : M → N) (hf : f.Injective) (n : N) (r : R)
    [Decidable (n ∈ Set.range f)] :
    mapDomain f (comapDomain f hf (single n r)) = if n ∈ Set.range f then single n r else 0 := by
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [comapDomain_single_map, mapDomain_single]
  · rw [comapDomain_single_of_notMem_range hn, mapDomain_zero]

/-- {name}`comapDomain` commutes with {name}`mapDomain` along a commutative square
$`b \circ f_1 = f_2 \circ a` of maps with {lean}`f₁`, {lean}`f₂` injective, provided that every
point which {lean}`b` maps into the range of {lean}`f₂` lies in the range of {lean}`f₁`. -/
theorem mapDomain_comapDomain_eq_comapDomain_mapDomain {M₂ N₂ : Type*} {f₁ : M → N}
    (hf₁ : f₁.Injective) {f₂ : M₂ → N₂} (hf₂ : f₂.Injective) {a : M → M₂} {b : N → N₂}
    (hcomm : ∀ m, b (f₁ m) = f₂ (a m)) (hrange : ∀ n, b n ∈ Set.range f₂ → n ∈ Set.range f₁)
    (x : MonoidAlgebra R N) :
    mapDomain a (comapDomain f₁ hf₁ x) = comapDomain f₂ hf₂ (mapDomain b x) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [comapDomain_add, mapDomain_add, hx, hy, mapDomain_add, comapDomain_add]
  | single n r =>
    by_cases hn : n ∈ Set.range f₁
    · obtain ⟨m, rfl⟩ := hn
      rw [comapDomain_single_map, mapDomain_single, mapDomain_single, hcomm,
        comapDomain_single_map]
    · rw [comapDomain_single_of_notMem_range hn, mapDomain_zero, mapDomain_single,
        comapDomain_single_of_notMem_range (mt (hrange n) hn)]

end Map

section Finite

variable {M N : Type*} [Finite M]

variable (R) in
/-- *Pulling coefficients back along a map out of a finite type.* For a map $`f : M \to N` with
{lean}`M` finite, the {lean}`R`-linear map $`R[N] \to R[M]` sending $`x` to $`m \mapsto x(f m)`
({forward}`MonoidAlgebra.coeff_comapDomainOfFinite`). Unlike {name}`MonoidAlgebra.comapDomain`,
{lean}`f` need not be injective: the monomial $`\operatorname{single}(n, r)` goes to
$`\sum_{f(m) = n} \operatorname{single}(m, r)`. -/
noncomputable def comapDomainOfFinite (f : M → N) : MonoidAlgebra R N →ₗ[R] MonoidAlgebra R M :=
  (coeffFunLinearEquiv R).symm.toLinearMap ∘ₗ
    LinearMap.funLeft R R f ∘ₗ Finsupp.lcoeFun ∘ₗ (coeffLinearEquiv R).toLinearMap

/-- The coefficient of {lean}`comapDomainOfFinite R f x` at {lean}`m` is the coefficient of
{lean}`x` at {lean}`f m`. -/
@[simp]
theorem coeff_comapDomainOfFinite (f : M → N) (x : MonoidAlgebra R N) (m : M) :
    (comapDomainOfFinite R f x).coeff m = x.coeff (f m) := by
  simp [comapDomainOfFinite, LinearMap.funLeft_apply]

/-- Pulling coefficients back along a map {lean}`f` that commutes with the actions of a group
{lean}`G` intertwines the permutation representations of {lean}`G` on $`R[N]` and $`R[M]`. -/
theorem comapDomainOfFinite_ofMulAction {G : Type*} [Group G] [MulAction G M] [MulAction G N]
    (f : M → N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (g : G) (x : MonoidAlgebra R N) :
    comapDomainOfFinite R f (Representation.ofMulAction R G N g x) =
      Representation.ofMulAction R G M g (comapDomainOfFinite R f x) := by
  ext m
  simp only [coeff_comapDomainOfFinite, Representation.coeff_ofMulAction, hf]

end Finite

section LinearMap

variable {G H : Type*} [Monoid G] [Monoid H]

/-- The *restriction of coefficients* $`R[G] \to R[H]` along an injective homomorphism
{lean}`f : H →* G`, as an {lean}`R`-linear map: the coefficient of
$`\operatorname{comapDomainLinearMap}(f, hf, x)` at $`h` is that of $`x` at $`f(h)`. For a subgroup
$`H \le G` it sends $`z` to $`z_H`, which keeps the coefficients on {lean}`H`. -/
noncomputable def comapDomainLinearMap (f : H →* G) (hf : Function.Injective f) :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R H where
  toFun := comapDomain f hf
  map_add' := comapDomain_add _ _
  map_smul' := comapDomain_smul f hf

/-- The coefficient of {lean}`comapDomainLinearMap f hf x` at {lean}`h` is the coefficient of
{lean}`x` at {lean}`f h`. -/
@[simp]
theorem coeff_comapDomainLinearMap (f : H →* G) (hf : Function.Injective f) (x : MonoidAlgebra R G)
    (h : H) : (comapDomainLinearMap f hf x).coeff h = x.coeff (f h) := by
  simp [comapDomainLinearMap]

/-- Restriction of coefficients along the identity is the identity. -/
@[simp]
theorem comapDomainLinearMap_id (x : MonoidAlgebra R G) :
    comapDomainLinearMap (MonoidHom.id G) Function.injective_id x = x := by
  ext
  simp

/-- Restriction of coefficients along a composite is the composite of the restrictions. -/
theorem comapDomainLinearMap_comp {K : Type*} [Monoid K] (f₂ : H →* G) (hf₂ : Function.Injective f₂)
    (f₁ : K →* H) (hf₁ : Function.Injective f₁) (x : MonoidAlgebra R G) :
    comapDomainLinearMap (f₂.comp f₁) (hf₂.comp hf₁) x =
      comapDomainLinearMap f₁ hf₁ (comapDomainLinearMap f₂ hf₂ x) := by
  ext
  simp

/-- The restriction of $`1` is $`1`. -/
@[simp]
theorem comapDomainLinearMap_one (f : H →* G) (hf : Function.Injective f) :
    comapDomainLinearMap f hf (1 : MonoidAlgebra R G) = 1 := by
  ext h
  simpa [one_def] using Finsupp.single_apply_left hf (1 : H) h (1 : R)

/-- Restriction of coefficients commutes with applying a ring homomorphism to the coefficients. -/
@[simp]
theorem comapDomainLinearMap_mapRingHom {S : Type*} [Semiring S] (f : R →+* S) (ι : H →* G)
    (hι : Function.Injective ι) (x : MonoidAlgebra R G) :
    comapDomainLinearMap ι hι (mapRingHom G f x) =
      mapRingHom H f (comapDomainLinearMap ι hι x) := by
  ext h
  simp

end LinearMap

section Group

variable {K G : Type*} [Group K]

/-- Along an injective monoid homomorphism {lean}`φ : K →* G` out of a group, pulling coefficients
back is linear for the left action of $`R[K]` on $`R[G]` through
$`\operatorname{mapDomain}(\varphi)`. -/
@[to_additive (dont_translate := R)
/-- Along an injective additive monoid homomorphism `φ : K →+ G` out of an additive group, pulling
coefficients back is linear for the left action of `R[K]` on `R[G]` through `mapDomain φ`. -/]
theorem comapDomain_mapDomain_mul [Monoid G] (φ : K →* G) (hφ : Function.Injective φ)
    (a : MonoidAlgebra R K) (y : MonoidAlgebra R G) :
    comapDomain φ hφ (mapDomain φ a * y) = a * comapDomain φ hφ y := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, add_mul, comapDomain_add, ha, hb, add_mul]
  | single k r =>
    induction y using induction_linear with
    | zero => simp
    | add y z hy hz => rw [mul_add, comapDomain_add, hy, hz, comapDomain_add, mul_add]
    | single g s =>
      rw [mapDomain_single, single_mul_single]
      by_cases hg : g ∈ Set.range φ
      · obtain ⟨k', rfl⟩ := hg
        rw [← map_mul, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · have hkg : φ k * g ∉ Set.range φ := fun ⟨k', hk'⟩ ↦
          hg ⟨k⁻¹ * k', by rw [map_mul, hk', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
            one_mul]⟩
        rw [comapDomain_single_of_notMem_range hkg, comapDomain_single_of_notMem_range hg,
          mul_zero]

variable [Group G] (φ : K →* G) (hφ : Function.Injective φ)

/-- Along an injective group homomorphism {lean}`φ : K →* G`, pulling coefficients back is linear
for the right action of $`R[K]` on $`R[G]` through $`\operatorname{mapDomain}(\varphi)`. -/
theorem comapDomain_mul_mapDomain (y : MonoidAlgebra R G) (a : MonoidAlgebra R K) :
    comapDomain φ hφ (y * mapDomain φ a) = comapDomain φ hφ y * a := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, mul_add, comapDomain_add, ha, hb, mul_add]
  | single k r =>
    induction y using induction_linear with
    | zero => simp
    | add y z hy hz => rw [add_mul, comapDomain_add, hy, hz, comapDomain_add, add_mul]
    | single g s =>
      rw [mapDomain_single, single_mul_single]
      by_cases hg : g ∈ Set.range φ
      · obtain ⟨k', rfl⟩ := hg
        rw [← map_mul, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · have hgk : g * φ k ∉ Set.range φ := fun ⟨k', hk'⟩ ↦
          hg ⟨k' * k⁻¹, by rw [map_mul, hk', map_inv, mul_inv_cancel_right]⟩
        rw [comapDomain_single_of_notMem_range hgk, comapDomain_single_of_notMem_range hg,
          zero_mul]

/-- *Decomposition along right cosets.* If {lean}`t` is a family of representatives of the right
cosets of {lean}`φ.range` (every $`g` lies in $`\operatorname{range}(\varphi) \cdot t(i)` for
exactly one $`i`), every element {lean}`y` of $`R[G]` is the sum over $`i` of the part of
$`y \cdot (t(i))^{-1}` supported on {lean}`φ.range`, multiplied on the right by $`t(i)`. -/
theorem sum_mapDomain_comapDomain_mul_single {ι : Type*} [Fintype ι] (t : ι → G)
    (ht : ∀ g, ∃! i, g * (t i)⁻¹ ∈ Set.range φ) (y : MonoidAlgebra R G) :
    ∑ i, mapDomain φ (comapDomain φ hφ (y * single (t i)⁻¹ 1)) * single (t i) 1 = y := by
  classical
  induction y using induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [add_mul, comapDomain_add, mapDomain_add, Finset.sum_add_distrib, hy, hz]
  | single g r =>
    obtain ⟨i, hi, hi'⟩ := ht g
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · rw [single_mul_single, mul_one, mapDomain_comapDomain_single, ite_eq_left hi,
        single_mul_single, inv_mul_cancel_right, mul_one]
    · rw [single_mul_single, mul_one, mapDomain_comapDomain_single,
        ite_eq_right fun h ↦ hj (hi' j h), zero_mul]

/-- *Decomposition along left cosets.* If {lean}`s` is a family of representatives of the left
cosets of {lean}`φ.range` (every $`g` lies in $`s(i) \cdot \operatorname{range}(\varphi)` for
exactly one $`i`), every element {lean}`y` of $`R[G]` is the sum over $`i` of $`s(i)` multiplied on
the right by the part of $`(s(i))^{-1} \cdot y` supported on {lean}`φ.range`. -/
theorem sum_single_mul_mapDomain_comapDomain {ι : Type*} [Fintype ι] (s : ι → G)
    (hs : ∀ g, ∃! i, (s i)⁻¹ * g ∈ Set.range φ) (y : MonoidAlgebra R G) :
    ∑ i, single (s i) 1 * mapDomain φ (comapDomain φ hφ (single (s i)⁻¹ 1 * y)) = y := by
  classical
  induction y using induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [mul_add, comapDomain_add, mapDomain_add, Finset.sum_add_distrib, hy, hz]
  | single g r =>
    obtain ⟨i, hi, hi'⟩ := hs g
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · rw [single_mul_single, one_mul, mapDomain_comapDomain_single, ite_eq_left hi,
        single_mul_single, mul_inv_cancel_left, one_mul]
    · rw [single_mul_single, one_mul, mapDomain_comapDomain_single,
        ite_eq_right fun h ↦ hj (hi' j h), mul_zero]

end Group

end MonoidAlgebra
