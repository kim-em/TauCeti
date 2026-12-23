/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
public import TauCeti.FieldTheory.KrullTopology
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
import TauCeti.GroupTheory.OrderOfElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathcal{l}`-adic Galois representation of an elliptic curve

Let $`W` be a Weierstrass curve over a field $`F`, let $`K` be an extension of $`F`, and let
$`\mathcal{l}` be a prime. An $`F`-automorphism $`\sigma` of $`K` acts on the points of $`W` over
$`K` coordinatewise, by group automorphisms, so it permutes each torsion level $`E[\mathcal{l}^n]`
compatibly with the transition maps. It therefore acts $`\mathbb{Z}_{\mathcal{l}}`-linearly on the
Tate module $`T_{\mathcal{l}} E = \lim E[\mathcal{l}^n]`, and this file packages that action as a
representation of $`\operatorname{Gal}(K/F)` on $`T_{\mathcal{l}} E` (Silverman III.7).

For an elliptic curve the representation is *continuous* for the Krull topology on
$`\operatorname{Gal}(K/F)` and the inverse-limit topology on $`T_{\mathcal{l}} E`, with no
hypothesis on $`K / F`. The coordinates of a torsion point are integral over $`F` — the abscissa is
a root of a division polynomial and the ordinate then solves the Weierstrass equation — so an
automorphism near $`\sigma` moves each torsion point as $`\sigma` does. When $`K` is a separable
closure of $`F` and $`\mathcal{l}` is invertible in $`F`, the Tate module is free of rank two
({name}`WeierstrassCurve.finrank_tateModule`), so this is the classical two-dimensional
$`\mathcal{l}`-adic representation; its matrices in $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})`
depend on a choice of basis, so it is stated basis-free, on $`T_{\mathcal{l}} E` itself.

## Main definitions

* {forward}`WeierstrassCurve.tateModuleGaloisRepresentation`: the representation of
  $`K \simeq_{\mathrm{alg}[F]} K` on $`T_{\mathcal{l}} E`.

## Main results

* {forward}`WeierstrassCurve.coe_proj_tateModuleGaloisRepresentation`: on the level
  $`E[\mathcal{l}^n]` the representation is the coordinatewise action on points.
* {forward}`WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff`: over a separably closed
  field in which $`\mathcal{l}` is invertible, an automorphism acts trivially on
  $`T_{\mathcal{l}} E` exactly when it fixes every point of every level $`E[\mathcal{l}^k]`.
* {forward}`WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_of_isOfFinOrder`: an automorphism
  fixing $`E[\mathcal{l}^k]` pointwise, with $`\mathcal{l}^k \ge 3`, and acting on
  $`T_{\mathcal{l}} E` with finite order acts trivially on $`T_{\mathcal{l}} E` (Serre's lemma).
* {forward}`WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_of_finite_image`: the same for a
  subgroup with finite image in the automorphisms of $`T_{\mathcal{l}} E`, such as an inertia group
  at a place of potential good reduction.
* {forward}`WeierstrassCurve.isLocallyConstant_map_of_zsmul_eq_zero`: the orbit map of a torsion
  point of an elliptic curve is locally constant for the Krull topology.
* {forward}`WeierstrassCurve.continuous_tateModuleGaloisRepresentation_apply`: for an elliptic
  curve, the action $`(\sigma, x) \mapsto \sigma x` on $`T_{\mathcal{l}} E` is jointly continuous.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.7.
-/

public section

noncomputable section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F)

/-! ### The representation -/

section Representation

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- *The {lean}`ℓ`-adic Galois representation* of {lean}`W`: an {lean}`F`-automorphism $`\sigma` of
{lean}`K` acts on the Tate module $`T_{\mathcal{l}} E` of {lean}`W` over {lean}`K` by applying
$`\sigma` to the coordinates of every point of every level $`E[\mathcal{l}^n]`. -/
def tateModuleGaloisRepresentation :
    Representation ℤ_[ℓ] (K ≃ₐ[F] K) (TateModule ℓ (W⁄K).toAffine.Point) where
  toFun σ := TateModule.mapLinearMap (Affine.Point.map (W' := W) σ.toAlgHom)
  map_one' := LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    simp only [one_apply_eq_self, TateModule.mapLinearMap_apply, TateModule.proj_map,
      TateModule.levelMap_apply]
    exact Affine.Point.map_id _
  map_mul' σ τ := LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    simp only [mul_apply_eq_comp, TateModule.mapLinearMap_apply, TateModule.proj_map,
      TateModule.levelMap_apply]
    exact (Affine.Point.map_map τ.toAlgHom σ.toAlgHom _).symm

variable {W ℓ}

/-- The representation applies the induced map of Tate modules of the coordinatewise action on
points. -/
@[simp]
theorem tateModuleGaloisRepresentation_apply (σ : K ≃ₐ[F] K)
    (x : TateModule ℓ (W⁄K).toAffine.Point) :
    W.tateModuleGaloisRepresentation ℓ σ x = TateModule.map (Affine.Point.map σ.toAlgHom) x :=
  TateModule.mapLinearMap_apply _ x

/-- *The representation on the level $`E[\mathcal{l}^n]`*: the {lean}`n`-th component of $`\sigma x`
is {lean}`σ` applied to the coordinates of the {lean}`n`-th component of {lean}`x`. -/
theorem coe_proj_tateModuleGaloisRepresentation (σ : K ≃ₐ[F] K)
    (x : TateModule ℓ (W⁄K).toAffine.Point) (n : ℕ) :
    (TateModule.proj n (W.tateModuleGaloisRepresentation ℓ σ x) : (W⁄K).toAffine.Point) =
      Affine.Point.map σ.toAlgHom (TateModule.proj n x : (W⁄K).toAffine.Point) := by
  rw [tateModuleGaloisRepresentation_apply, TateModule.proj_map, TateModule.levelMap_apply]

/-- If an automorphism has square-zero displacement on every {lean}`ℓ`-power torsion level,
then it has square-zero displacement on the {lean}`ℓ`-adic Tate module. -/
theorem tateModuleGaloisRepresentation_sub_one_sq_eq_zero (W : WeierstrassCurve F)
    (σ : K ≃ₐ[F] K) (h : ∀ n : ℕ,
      (torsionByMap ((ℓ ^ n : ℕ) : ℤ) (Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap -
        LinearMap.id) ^ 2 = 0) :
    (W.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ ?_
  have hproj (y : TateModule ℓ (W⁄K).toAffine.Point) :
      TateModule.proj n ((W.tateModuleGaloisRepresentation ℓ σ - 1) y) =
        (torsionByMap ((ℓ ^ n : ℕ) : ℤ) (Affine.Point.map σ.toAlgHom).toIntLinearMap -
          LinearMap.id : _ →ₗ[ℤ] _) (TateModule.proj n y) := by
    apply Subtype.ext
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, LinearMap.sub_apply, LinearMap.id_apply,
      AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, coe_proj_tateModuleGaloisRepresentation,
      coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap]
  simpa only [pow_two, mul_apply_eq_comp, hproj, LinearMap.zero_apply, map_zero] using
    LinearMap.congr_fun (h n) (TateModule.proj n x)

/-- *Serre's lemma for the {lean}`ℓ`-adic representation.* An automorphism {lean}`σ` fixing every
point of $`E[\mathcal{l}^k]`, with $`\mathcal{l}^k \ge 3`, and acting on $`T_{\mathcal{l}} E` with
finite order, acts trivially on $`T_{\mathcal{l}} E`. -/
theorem tateModuleGaloisRepresentation_eq_one_of_isOfFinOrder {σ : K ≃ₐ[F] K}
    (hσ : IsOfFinOrder (W.tateModuleGaloisRepresentation ℓ σ)) {k : ℕ} (hk : 3 ≤ ℓ ^ k)
    (hfix : ∀ P : (W⁄K).toAffine.Point, ℓ ^ k • P = 0 → Affine.Point.map σ.toAlgHom P = P) :
    W.tateModuleGaloisRepresentation ℓ σ = 1 :=
  TateModule.eq_one_of_isOfFinOrder_of_forall_proj_eq hσ hk fun t ↦ Subtype.ext <| by
    rw [coe_proj_tateModuleGaloisRepresentation,
      hfix _ (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k t).property)]

/-- *A subgroup acting on $`T_{\mathcal{l}} E` through a finite quotient and trivially on
$`E[\mathcal{l}^k]`, with $`\mathcal{l}^k \ge 3`, acts trivially on $`T_{\mathcal{l}} E`.* For an
inertia group at a place of potential good reduction, the image is finite, and this passes from
unramified torsion $`E[\mathcal{l}^k]` to an unramified Tate module. -/
theorem tateModuleGaloisRepresentation_eq_one_of_finite_image {H : Subgroup (K ≃ₐ[F] K)}
    (hH : (W.tateModuleGaloisRepresentation ℓ '' (H : Set (K ≃ₐ[F] K))).Finite) {k : ℕ}
    (hk : 3 ≤ ℓ ^ k) (hfix : ∀ σ ∈ H, ∀ P : (W⁄K).toAffine.Point, ℓ ^ k • P = 0 →
      Affine.Point.map σ.toAlgHom P = P) {σ : K ≃ₐ[F] K} (hσ : σ ∈ H) :
    W.tateModuleGaloisRepresentation ℓ σ = 1 := by
  refine W.tateModuleGaloisRepresentation_eq_one_of_isOfFinOrder ?_ hk (hfix σ hσ)
  exact ((W.tateModuleGaloisRepresentation ℓ).comp H.subtype).isOfFinOrder_of_finite_range
    (by rwa [MonoidHom.coe_comp, Set.range_comp, Subgroup.coe_subtype, Subtype.range_coe])
    ⟨σ, hσ⟩

/-- *The automorphisms acting trivially on $`T_{\mathcal{l}} E` are those fixing the {lean}`ℓ`-power
torsion.* Over a separably closed field {lean}`K` in which {lean}`ℓ` is invertible, an automorphism
{lean}`σ` acts trivially on the Tate module of an elliptic curve exactly when it fixes every point
of every level $`E[\mathcal{l}^k]`. -/
theorem tateModuleGaloisRepresentation_eq_one_iff [IsSepClosed K] [W.IsElliptic]
    (hℓ : (ℓ : K) ≠ 0) {σ : K ≃ₐ[F] K} :
    W.tateModuleGaloisRepresentation ℓ σ = 1 ↔
      ∀ k, ∀ P : (W⁄K).toAffine.Point, ℓ ^ k • P = 0 → Affine.Point.map σ.toAlgHom P = P := by
  refine ⟨fun hσ k P hP ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ TateModule.ext fun k ↦ Subtype.ext ?_⟩
  · -- The count of `E[ℓ ^ n]` is stated with the classical decidable equality on `K`.
    have hcard (n : ℕ) :
        Nat.card (TateModuleLevel ℓ (W⁄K).toAffine.Point n) = (ℓ ^ n) ^ 2 := by
      convert (W⁄K).natCard_tateModuleLevel hℓ n
    -- Every point of `E[ℓ ^ k]` is the `k`-th component of a point of `T_ℓ E`.
    obtain ⟨x, hx⟩ := TateModule.proj_surjective
      (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : ℓ.Prime).ne_zero hcard) k
      ⟨P, AddSubgroup.torsionBy.nsmul_iff.2 hP⟩
    have h := W.coe_proj_tateModuleGaloisRepresentation σ x k
    rw [hσ, one_apply_eq_self, hx] at h
    exact h.symm
  · rw [coe_proj_tateModuleGaloisRepresentation, one_apply_eq_self,
      h k _ (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k x).property)]

end Representation

/-! ### Continuity -/

variable [W.IsElliptic]

open WeierstrassCurve.Affine in
/-- *Torsion points move locally constantly under the Galois group.* For a point {lean}`P` of an
elliptic curve over {lean}`K` killed by a nonzero integer, $`\sigma \mapsto \sigma P` is locally
constant for the Krull topology on {lean}`K ≃ₐ[F] K`: the coordinates of {lean}`P` are integral over
{lean}`F`, so they are fixed by an open subgroup. No hypothesis on $`K / F` is needed. -/
theorem isLocallyConstant_map_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0) {P : (W⁄K).toAffine.Point}
    (hP : n • P = 0) : IsLocallyConstant fun σ : K ≃ₐ[F] K ↦ Point.map σ.toAlgHom P := by
  rcases P with _ | ⟨x, y, hns⟩
  · exact IsLocallyConstant.const 0
  have hJac : n • Jacobian.Point.fromAffine (Point.some _ _ hns) = 0 :=
    zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr hP
  have hx := W.isIntegral_x_of_zsmul_eq_zero hn hns hJac
  have hy := W.isIntegral_y_of_equation_of_isIntegral_x hns.left hx
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  filter_upwards
    [(IsLocallyConstant.iff_eventually_eq _).1 (hx.isLocallyConstant_apply) σ₀,
      (IsLocallyConstant.iff_eventually_eq _).1 (hy.isLocallyConstant_apply) σ₀]
    with σ hσx hσy
  simp only [Point.map_some, Point.some.injEq]
  exact ⟨hσx, hσy⟩

/-- *The {lean}`ℓ`-adic Galois representation of an elliptic curve is continuous*: the action
$`(\sigma, x) \mapsto \sigma x` of {lean}`K ≃ₐ[F] K` with its Krull topology on $`T_{\mathcal{l}} E`
with its inverse-limit topology is jointly continuous. -/
theorem continuous_tateModuleGaloisRepresentation_apply (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous fun q : (K ≃ₐ[F] K) × TateModule ℓ (W⁄K).toAffine.Point ↦
      W.tateModuleGaloisRepresentation ℓ q.1 q.2 :=
  (TateModule.continuous_map_apply fun n x ↦
    W.isLocallyConstant_map_of_zsmul_eq_zero (n := ((ℓ ^ n : ℕ) : ℤ))
      (Int.natCast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero))
      ((Submodule.mem_torsionBy_iff _ _).mp x.property)).congr
    fun q ↦ (tateModuleGaloisRepresentation_apply q.1 q.2).symm

end WeierstrassCurve

end
