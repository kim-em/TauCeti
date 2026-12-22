/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.CharP.Frobenius.Bialgebra
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.RingTheory.FiniteType.AlgHom
import TauCeti.Algebra.WithConv
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`q`-Frobenius on the points of a group scheme over $`\mathbb{F}_q`

Let $`K` be a finite field with $`q` elements and let $`H` be a Hopf algebra over $`K`, the
coordinate algebra of an affine group scheme $`G_0` over $`K`. No splitting, $`\mathbb{Z}`-model or
reductivity is assumed: $`H` is an arbitrary $`K`-form. For a commutative $`K`-algebra $`A`, the
$`q^n`-Frobenius acts on the convolution group of $`A`-valued points
$`\operatorname{WithConv}(\operatorname{Hom}_{K\text{-alg}}(H, A))` by post-composition with the
$`K`-algebra endomorphism $`x \mapsto x^{q^n}` of $`A`
({forward}`TauCeti.FiniteField.frobeniusPoints`).

When $`H` is commutative, the $`q`-power map on the functions of $`G_0` is the bialgebra
endomorphism {name}`TauCeti.frobeniusBialgHom` (applied to $`K` and $`H`), the Frobenius
endomorphism of $`G_0` defined by its $`\mathbb{F}_q`-structure, and the $`q`-Frobenius on points is
pre-composition with it. For $`A = k` an algebraic closure of $`\mathbb{F}_q`, reading the
$`k`-points of $`G = G_0 \times_{\mathbb{F}_q} k` as the $`k`-valued points of $`H`, this is the
geometric Frobenius $`F` of $`G`. On the coordinate algebra $`k \otimes_{K} H` of the base change it
is the scalar extension $`\operatorname{id} \otimes \operatorname{Frob}` of the $`q`-power map
({forward}`TauCeti.FiniteField.geometricFrobeniusBialgHom`), which is not the $`q`-power map of
$`k \otimes_{K} H` since that is not $`k`-linear; under $`G(R) \simeq \operatorname{Hom}_K(H, R)` it
becomes the $`q`-Frobenius on points.

The fixed points of the Frobenius are the points valued in the Frobenius-fixed subalgebra of $`A`
({forward}`TauCeti.FiniteField.frobeniusFixedPointsMulEquiv`). When $`A` is a domain, for instance a
field extension of $`K`, the points fixed by the $`q`-Frobenius are exactly the $`K`-rational
points: $`G^F \simeq G_0(K)` ({forward}`TauCeti.FiniteField.rationalPointsMulEquiv`). If moreover
$`H` is of finite type, the points fixed by every positive iterate $`F^n` form a finite group
({forward}`TauCeti.FiniteField.finite_fixedSubgroup_frobeniusPoints`). All of this is natural in the
coordinate algebra, so it applies to every morphism of group schemes over $`K` and in particular to
the inclusion of a closed subgroup scheme, whose coordinate algebra is again of finite type.

## Main definitions

* {forward}`TauCeti.FiniteField.frobeniusPoints`: the $`q^n`-Frobenius on $`A`-valued points.
* {forward}`TauCeti.FiniteField.frobeniusFixedPointsMulEquiv`: the Frobenius-fixed points are the
  points valued in the Frobenius-fixed subalgebra.
* {forward}`TauCeti.FiniteField.rationalPointsMulEquiv`: over a domain, the $`q`-Frobenius-fixed
  points are the $`K`-points.
* {forward}`TauCeti.FiniteField.geometricFrobeniusBialgHom`: the geometric Frobenius
  $`\operatorname{id} \otimes \operatorname{Frob}` of a base change $`k \otimes_{K} H`.
* {forward}`TauCeti.FiniteField.rationalPointsMulEquivFixedSubgroupGeometricFrobenius`:
  $`G_0(K) \simeq G^F` for the geometric Frobenius of the base change to a domain.

## Main results

* {forward}`TauCeti.FiniteField.frobeniusPoints_apply_apply`: the Frobenius raises every value of a
  point to the $`q^n`-th power.
* {forward}`TauCeti.FiniteField.coe_frobeniusPoints_iterate`: the $`n`-th iterate of the
  $`q^m`-Frobenius is the $`q^{m \cdot n}`-Frobenius.
* {forward}`TauCeti.FiniteField.exists_frobeniusPoints_eq_self`: for $`H` of finite type and $`A`
  reduced and algebraic over $`K`, every point is fixed by a positive iterate of the Frobenius.
* {forward}`TauCeti.FiniteField.mapDomain_frobeniusBialgHom`: for commutative $`H`, the
  $`q`-Frobenius on points is pre-composition with the Frobenius endomorphism
  {name}`TauCeti.frobeniusBialgHom` (applied to $`K` and $`H`).
* {forward}`TauCeti.FiniteField.mapDomain_comp_frobeniusPoints`: the Frobenius on points commutes
  with every morphism of group schemes over $`K`.
* {forward}`TauCeti.FiniteField.coe_rationalPointsMulEquiv_mapDomain`: the identification of the
  fixed points with the $`K`-points is natural in the group scheme.
* {forward}`TauCeti.FiniteField.finite_fixedSubgroup_frobeniusPoints`: for $`H` of finite type and
  $`A` a domain, the points fixed by a positive iterate of the Frobenius form a finite group.
* {forward}`TauCeti.FiniteField.baseChangePointsMulEquiv_symm_comp_mapDomain_geometricFrobeniusBialgHom`:
  base change identifies the geometric Frobenius with the $`q`-Frobenius on points.
* {forward}`BialgHom.map_fixedSubgroup_frobeniusPoints_of_surjective`: the fixed points of a closed
  subgroup scheme are its points that are fixed in the ambient group.
* {forward}`TauCeti.FiniteField.quotientPointsSubgroup_inf_fixedSubgroup_frobeniusPoints` and
  {forward}`TauCeti.FiniteField.quotientPointsSubgroup_inf_fixedSubgroup_frobeniusPoints_one`: the
  Frobenius-fixed points of the closed subgroup cut out by a Hopf ideal are its points over the
  Frobenius-fixed subalgebra, and over a domain those fixed by the $`q`-Frobenius are its
  $`K`-rational points.
* {forward}`BialgHom.tensorProductMap_comp_geometricFrobeniusBialgHom`: the geometric Frobenius
  commutes with the base change of every morphism of monoid schemes over $`K`.
* {forward}`BialgHom.map_fixedSubgroup_mapDomain_geometricFrobeniusBialgHom_of_surjective`: the same
  description of the fixed points of a closed subgroup scheme for the geometric Frobenius.
* {forward}`TauCeti.FiniteField.finite_fixedSubgroup_mapDomain_geometricFrobeniusBialgHom`: $`G^F`
  is finite for $`H` of finite type.
* {forward}`TauCeti.FiniteField.baseChangePointsMulEquiv_symm_frobeniusPoints`: for a model over
  $`\mathbb{Z}` and $`q = p^n`, the $`q^m`-Frobenius is the iterated prime-power Frobenius
  {name}`TauCeti.Bialgebra.iterateFrobeniusPoints` applied to $`p` and $`n \cdot m`.

## References

R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_, §1.17;
O. Dudas and J. Michel, _Lectures on finite reductive groups and their representations_, §7.
-/

public section

open WithConv TensorProduct

namespace TauCeti.FiniteField

variable (K : Type*) [Field K] [Fintype K]

section Bialgebra

variable {H : Type*} [Semiring H] [_root_.Bialgebra K H]
variable {A : Type*} [CommRing A] [Algebra K A]

/-- The $`q^n`-Frobenius on the convolution monoid of {lean}`A`-valued points of a bialgebra
{lean}`H` over a finite field {lean}`K` with $`q` elements. It post-composes a point with the
{lean}`K`-algebra endomorphism $`x \mapsto x^{q^n}` of {lean}`A`. -/
noncomputable def frobeniusPoints (n : ℕ) : WithConv (H →ₐ[K] A) →* WithConv (H →ₐ[K] A) :=
  AlgHom.mapValue (_root_.FiniteField.frobeniusAlgHom K A ^ n)

/-- The $`q^n`-Frobenius on points is change of value algebra along the {lean}`n`-th iterate of the
Frobenius endomorphism of {lean}`A`. -/
theorem frobeniusPoints_eq_mapValue (n : ℕ) :
    frobeniusPoints K n (H := H) (A := A) =
      AlgHom.mapValue (_root_.FiniteField.frobeniusAlgHom K A ^ n) :=
  (rfl)

variable {K}

/-- The $`q^n`-Frobenius raises every value of a point to the $`q^n`-th power. -/
@[simp]
theorem frobeniusPoints_apply_apply (n : ℕ) (f : WithConv (H →ₐ[K] A)) (h : H) :
    (frobeniusPoints K n f).ofConv h = f.ofConv h ^ Nat.card K ^ n := by
  rw [frobeniusPoints, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    frobeniusAlgHom_pow_apply]

/-- A point is fixed by the $`q^n`-Frobenius exactly when each of its values is. -/
@[simp]
theorem frobeniusPoints_eq_self_iff {n : ℕ} {f : WithConv (H →ₐ[K] A)} :
    frobeniusPoints K n f = f ↔ ∀ h : H, f.ofConv h ^ Nat.card K ^ n = f.ofConv h := by
  refine ⟨fun hf h => by rw [← frobeniusPoints_apply_apply, hf], fun hf => ?_⟩
  exact ofConv_injective (AlgHom.ext fun h => by rw [frobeniusPoints_apply_apply, hf h])

variable (K) in
/-- The zeroth iterate of the Frobenius is the identity on points. -/
@[simp]
theorem frobeniusPoints_zero : frobeniusPoints K 0 (H := H) (A := A) = MonoidHom.id _ :=
  MonoidHom.ext fun f => ofConv_injective (AlgHom.ext fun h => by simp)

variable (K) in
/-- Iterates of the Frobenius on points compose by adding exponents. -/
theorem frobeniusPoints_add (m n : ℕ) :
    frobeniusPoints K (m + n) (H := H) (A := A) =
      (frobeniusPoints K m).comp (frobeniusPoints K n) :=
  MonoidHom.ext fun f => ofConv_injective (AlgHom.ext fun h => by
    simp only [frobeniusPoints_apply_apply, MonoidHom.comp_apply, ← pow_mul, ← pow_add,
      add_comm m n])

variable (K) in
/-- The {lean}`n`-th iterate of the $`q^m`-Frobenius on points is the $`q^{m \cdot n}`-Frobenius. -/
theorem coe_frobeniusPoints_iterate (m n : ℕ) :
    (⇑(frobeniusPoints K m (H := H) (A := A)))^[n] = ⇑(frobeniusPoints K (m * n)) := by
  induction n with
  | zero => rw [Function.iterate_zero, mul_zero, frobeniusPoints_zero, MonoidHom.coe_id]
  | succ n ih =>
    rw [Function.iterate_succ', ih, Nat.mul_succ, add_comm, frobeniusPoints_add,
      MonoidHom.coe_comp]

/-- The Frobenius on points is natural in the coordinate bialgebra: it commutes with the map on
points induced by any bialgebra morphism, that is, with every morphism of group schemes over
{lean}`K`. -/
theorem mapDomain_comp_frobeniusPoints {H₁ : Type*} [Semiring H₁] [_root_.Bialgebra K H₁]
    (φ : H₁ →ₐc[K] H) (n : ℕ) :
    (BialgHom.mapDomain φ).comp (frobeniusPoints K n (H := H) (A := A)) =
      (frobeniusPoints K n).comp (BialgHom.mapDomain φ) :=
  BialgHom.mapValue_mapDomain φ _

/-- The Frobenius on points is natural in the value algebra. -/
theorem mapValue_comp_frobeniusPoints {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (n : ℕ) :
    (AlgHom.mapValue (H := H) φ).comp (frobeniusPoints K n) =
      (frobeniusPoints K n).comp (AlgHom.mapValue φ) :=
  MonoidHom.ext fun f => ofConv_injective (AlgHom.ext fun h => by
    simp only [MonoidHom.comp_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      frobeniusPoints_apply_apply, map_pow])

/-- *Every point over a reduced algebraic {lean}`K`-algebra is fixed by a positive iterate of the
Frobenius.* For a bialgebra {lean}`H` of finite type over {lean}`K`, the values of a point on
finitely many generators of {lean}`H` are algebraic over {lean}`K`, so one $`q^n`-power map with
$`n \ne 0` fixes them all. In particular every point of a group scheme of finite type over
$`\mathbb{F}_q` with values in an algebraic closure of $`\mathbb{F}_q` is defined over a finite
subfield. -/
theorem exists_frobeniusPoints_eq_self [Algebra.FiniteType K H] [IsReduced A]
    [Algebra.IsAlgebraic K A] (f : WithConv (H →ₐ[K] A)) : ∃ n ≠ 0, frobeniusPoints K n f = f := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra K H).FG)
  obtain ⟨n, hn, h⟩ := exists_ne_zero_forall_pow_natCard_pow_eq_self (K := K)
    (s := s.image f.ofConv) fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a
  have hle : Algebra.adjoin K (s : Set H) ≤ (frobeniusFixedSubalgebra K A n).comap f.ofConv :=
    Algebra.adjoin_le fun a ha ↦ by
      simpa using h _ (Finset.mem_image_of_mem _ ha)
  exact ⟨n, hn, frobeniusPoints_eq_self_iff.mpr fun a ↦ by
    simpa using hle (hs ▸ Algebra.mem_top)⟩

end Bialgebra

/-! ### The Frobenius endomorphism of a commutative bialgebra -/

section Commutative

variable {K}
variable {H : Type*} [CommSemiring H] [_root_.Bialgebra K H]

/-- *The Frobenius on points is the map induced by the Frobenius endomorphism*: for a commutative
bialgebra {lean}`H` over {lean}`K`, raising the values of a point to the $`q`-th power is the same
as pre-composing it with the $`q`-power map {lean}`TauCeti.frobeniusBialgHom K H` of {lean}`H`, the
Frobenius endomorphism of $`\operatorname{Spec} H` defined by its {lean}`K`-structure. -/
theorem mapDomain_frobeniusBialgHom {A : Type*} [CommRing A] [Algebra K A] :
    BialgHom.mapDomain (A := A) (frobeniusBialgHom K H) = frobeniusPoints K 1 :=
  MonoidHom.ext fun f => ofConv_injective (AlgHom.ext fun h => by
    rw [BialgHom.mapDomain_apply_apply, frobeniusBialgHom_apply, frobeniusPoints_apply_apply,
      map_pow, pow_one, Nat.card_eq_fintype_card])

end Commutative

/-! ### Frobenius-fixed points -/

section HopfAlgebra

variable {K}
variable {H : Type*} [Semiring H] [_root_.HopfAlgebra K H]
variable {A : Type*} [CommRing A] [Algebra K A]

variable (K H A) in
/-- The points valued in the Frobenius-fixed subalgebra of {lean}`A` are exactly the Frobenius-fixed
points. -/
theorem range_mapValue_val_frobeniusFixedSubalgebra (n : ℕ) :
    (AlgHom.mapValue (H := H) (frobeniusFixedSubalgebra K A n).val).range =
      fixedSubgroup (frobeniusPoints K n) := by
  ext f
  rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff Subtype.val_injective, mem_fixedSubgroup,
    frobeniusPoints_eq_self_iff, Subalgebra.range_val]
  exact forall_congr' fun h => mem_frobeniusFixedSubalgebra

variable (K H A) in
/-- *The Frobenius-fixed points are the points over the Frobenius-fixed subalgebra.* For {lean}`A`
an algebraic closure of $`\mathbb{F}_q` and $`0 < n` the subalgebra is $`\mathbb{F}_{q^n}`, so the
points fixed by $`F^n` are the $`\mathbb{F}_{q^n}`-points. -/
noncomputable def frobeniusFixedPointsMulEquiv (n : ℕ) :
    WithConv (H →ₐ[K] frobeniusFixedSubalgebra K A n) ≃*
      fixedSubgroup (frobeniusPoints K n (H := H) (A := A)) :=
  (MonoidHom.ofInjective (AlgHom.mapValue_injective Subtype.val_injective)).trans
    (MulEquiv.subgroupCongr (range_mapValue_val_frobeniusFixedSubalgebra K H A n))

/-- The isomorphism onto the Frobenius-fixed points reads a point over the fixed subalgebra as an
{lean}`A`-valued point. -/
@[simp]
theorem coe_frobeniusFixedPointsMulEquiv {n : ℕ}
    (f : WithConv (H →ₐ[K] frobeniusFixedSubalgebra K A n)) :
    (frobeniusFixedPointsMulEquiv K H A n f : WithConv (H →ₐ[K] A)) =
      AlgHom.mapValue (frobeniusFixedSubalgebra K A n).val f := by
  rw [frobeniusFixedPointsMulEquiv, MulEquiv.coe_trans, Function.comp_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

/-- The inverse isomorphism keeps the values of a Frobenius-fixed point. -/
@[simp]
theorem coe_frobeniusFixedPointsMulEquiv_symm_apply_apply {n : ℕ}
    (g : fixedSubgroup (frobeniusPoints K n (H := H) (A := A))) (h : H) :
    (((frobeniusFixedPointsMulEquiv K H A n).symm g).ofConv h : A) =
      (g : WithConv (H →ₐ[K] A)).ofConv h := by
  conv_rhs => rw [← (frobeniusFixedPointsMulEquiv K H A n).apply_symm_apply g]
  rw [coe_frobeniusFixedPointsMulEquiv, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Subalgebra.coe_val]

section Domain

variable (L : Type*) [CommRing L] [IsDomain L] [Algebra K L]

variable (K H) in
/-- Over a domain, the points fixed by the $`q`-Frobenius are exactly those coming from
{lean}`K`-points. -/
theorem range_mapValue_ofId :
    (AlgHom.mapValue (H := H) (Algebra.ofId K L)).range = fixedSubgroup (frobeniusPoints K 1) := by
  ext f
  rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff (algebraMap K L).injective, mem_fixedSubgroup,
    frobeniusPoints_eq_self_iff]
  simp only [pow_one, pow_natCard_eq_self_iff_mem_range_algebraMap, AlgHom.mem_range,
    Algebra.ofId_apply, Set.mem_range]

variable (K H) in
/-- *The $`q`-Frobenius-fixed points are the {lean}`K`-rational points.* For a Hopf algebra
{lean}`H` over the finite field $`K = \mathbb{F}_q`, the coordinate algebra of an arbitrary
$`\mathbb{F}_q`-form $`G_0`, and a domain {lean}`L` over {lean}`K` such as an algebraic closure of
$`\mathbb{F}_q`, the points fixed by the Frobenius $`F` are the image of the {lean}`K`-points:
$`G^F \simeq G_0(\mathbb{F}_q)`. -/
noncomputable def rationalPointsMulEquiv :
    WithConv (H →ₐ[K] K) ≃* fixedSubgroup (frobeniusPoints K 1 (H := H) (A := L)) :=
  (MonoidHom.ofInjective (AlgHom.mapValue_injective (algebraMap K L).injective)).trans
    (MulEquiv.subgroupCongr (range_mapValue_ofId K H L))

/-- The identification of the {lean}`K`-points with the Frobenius-fixed points composes a
{lean}`K`-point with the structure map $`K \to L`. -/
@[simp]
theorem coe_rationalPointsMulEquiv (f : WithConv (H →ₐ[K] K)) :
    (rationalPointsMulEquiv K H L f : WithConv (H →ₐ[K] L)) =
      AlgHom.mapValue (Algebra.ofId K L) f := by
  rw [rationalPointsMulEquiv, MulEquiv.coe_trans, Function.comp_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

/-- The inverse identification sends a Frobenius-fixed point to the {lean}`K`-point whose values map
to its values under the structure map $`K \to L`. -/
@[simp]
theorem algebraMap_rationalPointsMulEquiv_symm_apply_apply
    (g : fixedSubgroup (frobeniusPoints K 1 (H := H) (A := L))) (h : H) :
    algebraMap K L (((rationalPointsMulEquiv K H L).symm g).ofConv h) =
      (g : WithConv (H →ₐ[K] L)).ofConv h := by
  conv_rhs => rw [← (rationalPointsMulEquiv K H L).apply_symm_apply g]
  rw [coe_rationalPointsMulEquiv, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Algebra.ofId_apply]

/-- *The identification of the Frobenius-fixed points with the {lean}`K`-points is natural in the
group scheme*: a morphism {lean}`φ` of group schemes over {lean}`K` acts compatibly on
{lean}`K`-points and on Frobenius-fixed {lean}`L`-points. -/
theorem coe_rationalPointsMulEquiv_mapDomain {H₁ : Type*} [Semiring H₁] [_root_.HopfAlgebra K H₁]
    (φ : H₁ →ₐc[K] H) (f : WithConv (H →ₐ[K] K)) :
    (rationalPointsMulEquiv K H₁ L (BialgHom.mapDomain φ f) : WithConv (H₁ →ₐ[K] L)) =
      BialgHom.mapDomain φ (rationalPointsMulEquiv K H L f : WithConv (H →ₐ[K] L)) := by
  rw [coe_rationalPointsMulEquiv, coe_rationalPointsMulEquiv]
  exact DFunLike.congr_fun (BialgHom.mapValue_mapDomain φ (Algebra.ofId K L)).symm f

end Domain

/-- *A morphism of group schemes over {lean}`K` carries Frobenius-fixed points to Frobenius-fixed
points.* -/
theorem map_fixedSubgroup_frobeniusPoints_le {H₁ : Type*} [Semiring H₁] [_root_.HopfAlgebra K H₁]
    (φ : H₁ →ₐc[K] H) (n : ℕ) :
    (fixedSubgroup (frobeniusPoints K n (H := H) (A := A))).map (BialgHom.mapDomain φ) ≤
      fixedSubgroup (frobeniusPoints K n) :=
  map_fixedSubgroup_le _ (mapDomain_comp_frobeniusPoints φ n)

/-- *Finiteness of the Frobenius-fixed points.* For a Hopf algebra {lean}`H` of finite type over
{lean}`K` and a domain {lean}`A` over {lean}`K`, the points fixed by a positive iterate of the
Frobenius form a finite group: they are the points over the finite Frobenius-fixed subalgebra. In
particular $`G^F` is finite for every affine group scheme $`G_0` of finite type over
$`\mathbb{F}_q`, and so is the group of rational points of each of its closed subgroup schemes. -/
theorem finite_fixedSubgroup_frobeniusPoints [Algebra.FiniteType K H] [IsDomain A] {n : ℕ}
    (hn : n ≠ 0) : Finite (fixedSubgroup (frobeniusPoints K n (H := H) (A := A))) := by
  have := finite_frobeniusFixedSubalgebra (K := K) (A := A) hn
  exact Finite.of_equiv _ (frobeniusFixedPointsMulEquiv K H A n).toEquiv

/-- *Frobenius-fixed points of a closed subgroup scheme.* For a surjective bialgebra morphism
$`\psi : H \to H_1`, cutting out a closed subgroup scheme of $`\operatorname{Spec} H`, the points of
that subgroup fixed by its own Frobenius are exactly its points that are fixed in the ambient group.
-/
theorem _root_.BialgHom.map_fixedSubgroup_frobeniusPoints_of_surjective {H₁ : Type*}
    [Semiring H₁] [_root_.HopfAlgebra K H₁] (ψ : H →ₐc[K] H₁) (hψ : Function.Surjective ψ) (n : ℕ) :
    (fixedSubgroup (frobeniusPoints K n (H := H₁) (A := A))).map (BialgHom.mapDomain ψ) =
      (BialgHom.mapDomain (A := A) ψ).range ⊓ fixedSubgroup (frobeniusPoints K n) :=
  (BialgHom.mapDomain ψ).map_fixedSubgroup_of_injective (mapDomain_comp_frobeniusPoints ψ n)
    (BialgHom.mapDomain_injective_of_surjective ψ hψ)

end HopfAlgebra

/-! ### Frobenius-fixed points of the closed subgroup cut out by a Hopf ideal -/

section HopfIdeal

universe v

variable {K}
variable (H : _root_.CommHopfAlgCat.{v} K) (I : HopfIdeal K H)

/-- *The Frobenius-fixed points of a closed subgroup are its points over the Frobenius-fixed
subalgebra.* For the closed subgroup of $`\operatorname{Spec} H` cut out by a Hopf ideal {lean}`I`,
the {lean}`A`-points fixed by the $`q^n`-Frobenius are the images of its points valued in the
Frobenius-fixed subalgebra of {lean}`A`. -/
theorem quotientPointsSubgroup_inf_fixedSubgroup_frobeniusPoints (A : Type*) [CommRing A]
    [Algebra K A] (n : ℕ) :
    CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of K A) ⊓
        fixedSubgroup (frobeniusPoints K n) =
      (CommHopfAlgCat.quotientPointsSubgroup H I
        (CommAlgCat.of K (frobeniusFixedSubalgebra K A n))).map
        (AlgHom.mapValue (R := K) (H := H) (frobeniusFixedSubalgebra K A n).val) := by
  rw [H.map_mapValue_quotientPointsSubgroup I Subtype.val_injective,
    range_mapValue_val_frobeniusFixedSubalgebra]

/-- *Over a domain, the points of a closed subgroup fixed by the $`q`-Frobenius are its
{lean}`K`-rational points.* For the closed subgroup of $`\operatorname{Spec} H` cut out by a Hopf
ideal {lean}`I` and a domain {lean}`L` over {lean}`K`, the {lean}`L`-points fixed by the
$`q`-Frobenius are the images of its {lean}`K`-points. -/
theorem quotientPointsSubgroup_inf_fixedSubgroup_frobeniusPoints_one (L : Type*) [CommRing L]
    [IsDomain L] [Algebra K L] :
    CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of K L) ⊓
        fixedSubgroup (frobeniusPoints K 1) =
      (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of K K)).map
        (AlgHom.mapValue (R := K) (H := H) (Algebra.ofId K L)) := by
  rw [H.map_mapValue_quotientPointsSubgroup I (χ := Algebra.ofId K L)
    (algebraMap K L).injective, range_mapValue_ofId]

end HopfIdeal

/-! ### The geometric Frobenius of a base change -/

section Geometric

variable (k : Type*) [CommSemiring k] [Algebra K k]
variable (H : Type*) [CommSemiring H] [_root_.Bialgebra K H]

/-- The geometric Frobenius of the base change $`\operatorname{Spec} (k \otimes_{K} H)` of an affine
monoid scheme over a finite field {lean}`K`: the scalar extension
$`\operatorname{id} \otimes \operatorname{Frob}` of the $`q`-power bialgebra endomorphism of
{lean}`H`. -/
noncomputable def geometricFrobeniusBialgHom : k ⊗[K] H →ₐc[k] k ⊗[K] H :=
  _root_.Bialgebra.TensorProduct.map (BialgHom.id k k) (frobeniusBialgHom K H)

/-- On pure tensors, the geometric Frobenius raises the second factor to its $`q`-th power. -/
@[simp]
theorem geometricFrobeniusBialgHom_tmul (s : k) (h : H) :
    geometricFrobeniusBialgHom K k H (s ⊗ₜ h) = s ⊗ₜ (h ^ Fintype.card K) := by
  simp [geometricFrobeniusBialgHom]

variable {K k H}
variable {R : Type*} [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower K k R]

/-- *Base change identifies the geometric Frobenius with the $`q`-Frobenius on points.* Under
$`G(R) \simeq \operatorname{Hom}_K(H, R)`, the map on points induced by the geometric Frobenius of
$`k \otimes_{K} H` is {lean}`(frobeniusPoints K 1 : WithConv (H →ₐ[K] R) →* WithConv (H →ₐ[K] R))`.
-/
theorem baseChangePointsMulEquiv_symm_comp_mapDomain_geometricFrobeniusBialgHom :
    ((AlgHom.baseChangePointsMulEquiv (k := K) (K := k) (A := H) (R := R)).symm :
        WithConv (k ⊗[K] H →ₐ[k] R) →* WithConv (H →ₐ[K] R)).comp
      (BialgHom.mapDomain (A := R) (geometricFrobeniusBialgHom K k H)) =
    (frobeniusPoints K 1).comp
      ((AlgHom.baseChangePointsMulEquiv (k := K) (K := k) (A := H) (R := R)).symm :
        WithConv (k ⊗[K] H →ₐ[k] R) →* WithConv (H →ₐ[K] R)) := by
  ext f : 1
  exact (BialgHom.baseChangePointsMulEquiv_symm_mapDomain (frobeniusBialgHom K H) f).trans
    (DFunLike.congr_fun mapDomain_frobeniusBialgHom _)

end Geometric

/-! ### Naturality of the geometric Frobenius -/

section GeometricNaturality

variable {K} (k : Type*) [CommSemiring k] [Algebra K k]
variable {H H₁ : Type*} [CommSemiring H] [CommSemiring H₁]
variable {R : Type*} [CommSemiring R] [Algebra k R]

section Bialgebra

variable [_root_.Bialgebra K H] [_root_.Bialgebra K H₁]

/-- *The geometric Frobenius is natural*: it commutes with the scalar extension
$`id \otimes \psi : k \otimes_{K} H \to k \otimes_{K} H_1` of every bialgebra morphism {lean}`ψ`
over {lean}`K`, that is, with the base change of every morphism of monoid schemes over {lean}`K`. -/
theorem _root_.BialgHom.tensorProductMap_comp_geometricFrobeniusBialgHom (ψ : H →ₐc[K] H₁) :
    (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ).comp
        (geometricFrobeniusBialgHom K k H) =
      (geometricFrobeniusBialgHom K k H₁).comp
        (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ) := by
  apply BialgHom.coe_toAlgHom_injective
  ext h
  simp

/-- The map on points induced by the base change of a bialgebra morphism {lean}`ψ` over {lean}`K`
commutes with the maps on points induced by the geometric Frobenius. -/
theorem _root_.BialgHom.mapDomain_tensorProductMap_comp_mapDomain_geometricFrobeniusBialgHom
    (ψ : H →ₐc[K] H₁) :
    (BialgHom.mapDomain (A := R) (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)).comp
        (BialgHom.mapDomain (geometricFrobeniusBialgHom K k H₁)) =
      (BialgHom.mapDomain (geometricFrobeniusBialgHom K k H)).comp
        (BialgHom.mapDomain (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)) := by
  rw [← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp,
    ψ.tensorProductMap_comp_geometricFrobeniusBialgHom k]

end Bialgebra

section HopfAlgebra

variable [_root_.HopfAlgebra K H] [_root_.HopfAlgebra K H₁]

/-- *The base change of a morphism of group schemes over {lean}`K` carries points fixed by the
geometric Frobenius to points fixed by the geometric Frobenius.* -/
theorem _root_.BialgHom.map_fixedSubgroup_mapDomain_geometricFrobeniusBialgHom_le
    (ψ : H →ₐc[K] H₁) :
    (fixedSubgroup (BialgHom.mapDomain (A := R) (geometricFrobeniusBialgHom K k H₁))).map
        (BialgHom.mapDomain (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)) ≤
      fixedSubgroup (BialgHom.mapDomain (geometricFrobeniusBialgHom K k H)) :=
  map_fixedSubgroup_le _ (ψ.mapDomain_tensorProductMap_comp_mapDomain_geometricFrobeniusBialgHom k)

/-- *Geometric-Frobenius-fixed points of a closed subgroup scheme.* For a surjective bialgebra
morphism $`\psi : H \to H_1`, cutting out a closed subgroup scheme of $`\operatorname{Spec} H` over
{lean}`K`, the points of its base change fixed by its own geometric Frobenius are exactly its points
that are fixed by the geometric Frobenius of the ambient group. -/
theorem _root_.BialgHom.map_fixedSubgroup_mapDomain_geometricFrobeniusBialgHom_of_surjective
    (ψ : H →ₐc[K] H₁) (hψ : Function.Surjective ψ) :
    (fixedSubgroup (BialgHom.mapDomain (A := R) (geometricFrobeniusBialgHom K k H₁))).map
        (BialgHom.mapDomain (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)) =
      (BialgHom.mapDomain (A := R) (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)).range ⊓
        fixedSubgroup (BialgHom.mapDomain (geometricFrobeniusBialgHom K k H)) :=
  (BialgHom.mapDomain (A := R)
    (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)).map_fixedSubgroup_of_injective
    (ψ.mapDomain_tensorProductMap_comp_mapDomain_geometricFrobeniusBialgHom k)
    (BialgHom.mapDomain_injective_of_surjective _
      (LinearMap.lTensor_surjective k (g := (ψ : H →ₗ[K] H₁)) hψ))

end HopfAlgebra

end GeometricNaturality

section GeometricFixed

variable (k : Type*) [CommRing k] [IsDomain k] [Algebra K k]
variable (H : Type*) [CommSemiring H] [_root_.HopfAlgebra K H]

/-- *$`G_0(K) \simeq G^F`.* The {lean}`K`-rational points of {lean}`H` are isomorphic to the points
of the base change $`k \otimes_{K} H` over a domain {lean}`k` fixed by the geometric Frobenius. The
isomorphism sends a rational point $`g` to $`s \otimes h \mapsto s \cdot g(h)`. -/
noncomputable def rationalPointsMulEquivFixedSubgroupGeometricFrobenius :
    WithConv (H →ₐ[K] K) ≃*
      fixedSubgroup (BialgHom.mapDomain (A := k) (geometricFrobeniusBialgHom K k H)) :=
  (rationalPointsMulEquiv K H k).trans
    (fixedSubgroupCongr (AlgHom.baseChangePointsMulEquiv (k := K) (K := k) (A := H) (R := k)).symm
      baseChangePointsMulEquiv_symm_comp_mapDomain_geometricFrobeniusBialgHom).symm

/-- The isomorphism {name}`rationalPointsMulEquivFixedSubgroupGeometricFrobenius` is the base change
of rational points. -/
@[simp]
theorem coe_rationalPointsMulEquivFixedSubgroupGeometricFrobenius_apply
    (g : WithConv (H →ₐ[K] K)) :
    (rationalPointsMulEquivFixedSubgroupGeometricFrobenius K k H g :
        WithConv (k ⊗[K] H →ₐ[k] k)) = AlgHom.pointsBaseChange k g := by
  apply ofConv_injective
  ext h
  simp [rationalPointsMulEquivFixedSubgroupGeometricFrobenius]

/-- The inverse isomorphism $`G^F \simeq G_0(K)` sends a fixed point {lean}`g` to the rational point
whose value at {lean}`h` maps to $`g (1 \otimes h)` under the structure map $`K \to k`. -/
@[simp]
theorem algebraMap_rationalPointsMulEquivFixedSubgroupGeometricFrobenius_symm_apply_apply
    (g : fixedSubgroup (BialgHom.mapDomain (A := k) (geometricFrobeniusBialgHom K k H))) (h : H) :
    algebraMap K k (((rationalPointsMulEquivFixedSubgroupGeometricFrobenius K k H).symm g).ofConv
        h) = (g : WithConv (k ⊗[K] H →ₐ[k] k)).ofConv (1 ⊗ₜ h) := by
  conv_rhs =>
    rw [← (rationalPointsMulEquivFixedSubgroupGeometricFrobenius K k H).apply_symm_apply g]
  rw [coe_rationalPointsMulEquivFixedSubgroupGeometricFrobenius_apply,
    AlgHom.pointsBaseChange_apply_tmul, one_mul]

variable {H} {H₁ : Type*} [CommSemiring H₁] [_root_.HopfAlgebra K H₁] in
/-- The isomorphism $`G_0(K) \simeq G^F` is natural in the coordinate Hopf algebra: for a morphism
$`\psi : H \to H_1`, the induced map on rational points corresponds to the map on Frobenius-fixed
points induced by the scalar extension of {lean}`ψ`. -/
theorem mapDomain_rationalPointsMulEquivFixedSubgroupGeometricFrobenius (ψ : H →ₐc[K] H₁)
    (g : WithConv (H₁ →ₐ[K] K)) :
    BialgHom.mapDomain (A := k) (_root_.Bialgebra.TensorProduct.map (BialgHom.id k k) ψ)
        (rationalPointsMulEquivFixedSubgroupGeometricFrobenius K k H₁ g) =
      rationalPointsMulEquivFixedSubgroupGeometricFrobenius K k H (BialgHom.mapDomain ψ g) := by
  rw [coe_rationalPointsMulEquivFixedSubgroupGeometricFrobenius_apply,
    coe_rationalPointsMulEquivFixedSubgroupGeometricFrobenius_apply,
    BialgHom.mapDomain_pointsBaseChange]

/-- *The fixed points of the geometric Frobenius form a finite group* when the coordinate algebra
is of finite type. -/
theorem finite_fixedSubgroup_mapDomain_geometricFrobeniusBialgHom [Algebra.FiniteType K H] :
    Finite (fixedSubgroup (BialgHom.mapDomain (A := k) (geometricFrobeniusBialgHom K k H))) :=
  .of_equiv _ (rationalPointsMulEquivFixedSubgroupGeometricFrobenius K k H).toEquiv

end GeometricFixed

/-! ### Comparison with a model over $`\mathbb{Z}` -/

section Integral

variable {K} {p n : ℕ}
variable {H : Type*} [Semiring H] [_root_.Bialgebra ℤ H]
variable {A : Type*} [CommRing A] [Algebra K A] [ExpChar A p]

/-- *For a model over $`\mathbb{Z}`, the $`q`-Frobenius is the iterated prime-power Frobenius.* If
$`q = p^n`, then under $`(K \otimes H)(A) \simeq \operatorname{Hom}_{\mathbb{Z}}(H, A)` the
$`q^m`-Frobenius of the base change $`K \otimes_{\mathbb{Z}} H` is
$`\operatorname{iterateFrobeniusPoints}(p, n \cdot m)`. -/
theorem baseChangePointsMulEquiv_symm_frobeniusPoints (hq : Nat.card K = p ^ n) (m : ℕ)
    (f : WithConv (K ⊗[ℤ] H →ₐ[K] A)) :
    (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := K) (A := H) (R := A)).symm
        (frobeniusPoints K m f) =
      Bialgebra.iterateFrobeniusPoints p (n * m)
        ((AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := K) (A := H) (R := A)).symm f) := by
  rw [Nat.card_eq_fintype_card] at hq
  ext h
  simp [hq, pow_mul]

end Integral

end TauCeti.FiniteField
