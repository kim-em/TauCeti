/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
-- Proof-only: separability of an isogeny survives base change to `Kˢ`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
-- Proof-only: a separable isogeny is onto on points over a separably closed field.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kummer sequence of an isogeny and the $`\varphi`-descent sequence

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`K`, $`K^s` a separable
closure and $`G_K` its Galois group. The isogeny acts on the points over $`K^s`, and this action
commutes with $`G_K` because $`\varphi` is defined over $`K`
({forward}`TauCeti.Isogeny.Hom.pointCoeffMap`). Its kernel $`E_1(K^s)[\varphi]` is therefore a
discrete $`G_K`-module ({forward}`TauCeti.Isogeny.Hom.KerCoeff`). When $`\varphi` is separable it is
onto on points over $`K^s`, and the *Kummer sequence of $`\varphi`*

```
0 ⟶ E₁(Kˢ)[φ] ⟶ E₁(Kˢ) ⟶ E₂(Kˢ) ⟶ 0
```

is a short exact sequence of discrete $`G_K`-modules ({forward}`TauCeti.Isogeny.kummerShortExact`).
Its degree-zero connecting map, read on $`E_2(K)` through
{name}`WeierstrassCurve.basePointEquivInvariants`, is the *Kummer map*
$`E_2(K) \to H^1(G_K, E_1[\varphi])`, and the long exact sequence of continuous cohomology gives the
*$`\varphi`-descent sequence* (Silverman X.4)

```
0 ⟶ E₂(K) ⧸ φ(E₁(K)) ⟶ H¹(G_K, E₁[φ]) ⟶ H¹(G_K, E₁)[φ] ⟶ 0,
```

where $`H^1(G_K, E_1)[\varphi]` is the kernel of the map $`H^1(G_K, E_1) \to H^1(G_K, E_2)` induced
by $`\varphi`. The Kummer class of $`P` is represented by $`\sigma \mapsto \sigma Q - Q` for any
$`Q \in E_1(K^s)` with $`\varphi Q = P`.

This is the descent sequence of {name}`WeierstrassCurve.kummerMap` with multiplication by $`m`
replaced by an arbitrary separable isogeny. Separability is what makes $`\varphi` onto on points
over $`K^s`; for $`[m]` it is the invertibility of $`m` in $`K`. Selmer groups attached to
$`\varphi` and to its dual are cut out of the middle term by local conditions, as in
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic")}`WeierstrassCurve.selmerGroup`.

## Main definitions

* {forward}`TauCeti.Isogeny.Hom.pointCoeffMap`: the $`G_K`-equivariant action
  $`E_1(K^s) \to E_2(K^s)` of a morphism $`f : W_1 \to W_2` over $`K`.
* {forward}`TauCeti.Isogeny.Hom.KerCoeff`: its kernel $`E_1(K^s)[f]`, a discrete $`G_K`-module.
* {forward}`TauCeti.Isogeny.Hom.kerPointMapEquivInvariants`: rational kernel points as the Galois
  invariants of $`E_1(K^s)[f]`.
* {forward}`TauCeti.Isogeny.Hom.kummerCocycle`: the cocycle $`\sigma \mapsto \sigma Q - Q` attached
  to a point $`Q` over $`K^s` whose image is rational.
* {forward}`TauCeti.Isogeny.kummerShortExact`: the Kummer sequence of a separable isogeny.
* {forward}`TauCeti.Isogeny.kummerMap`: the Kummer map $`E_2(K) \to H^1(G_K, E_1[\varphi])`.
* {forward}`TauCeti.Isogeny.localKummerCondition`: the kernel of the coefficient inclusion on
  $`H^1`, equal to the Kummer image for a separable isogeny.
* {forward}`TauCeti.Isogeny.kummerClassMap`: the induced map on $`E_2(K) / \varphi(E_1(K))`.
* {forward}`TauCeti.Isogeny.quotientRangeEquivRangeKummerMap`: the identification of
  $`E_2(K) / \varphi(E_1(K))` with the image of the Kummer map.
* {forward}`TauCeti.Isogeny.kerCoeffInclH1`: the map
  $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi]`.

## Main results

* {forward}`TauCeti.Isogeny.Hom.pointCoeffMap_basePointCoeff`: the action over $`K^s` extends the
  action on $`E_1(K)`.
* {forward}`TauCeti.Isogeny.kummerMap_eq_H1pi`: the Kummer class of $`P` is the class of
  $`\sigma \mapsto \sigma Q - Q`.
* {forward}`TauCeti.Isogeny.ker_kummerMap`: the kernel of the Kummer map is $`\varphi(E_1(K))`.
* {forward}`TauCeti.Isogeny.natCard_range_kummerMap`: the image of the Kummer map has order
  $`[E_2(K) : \varphi(E_1(K))]`; it is trivial over a separably closed field
  ({forward}`TauCeti.Isogeny.natCard_range_kummerMap_of_isSepClosed`).
* {forward}`TauCeti.Isogeny.kummerClassMap_injective`,
  {forward}`TauCeti.Isogeny.exact_kummerClassMap_kerCoeffInclH1` and
  {forward}`TauCeti.Isogeny.kerCoeffInclH1_surjective`: the $`\varphi`-descent sequence.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
-/

public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.ContCohomology

namespace TauCeti.Isogeny.Hom

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-! ### The action on the points over a separable closure -/

/-- The base change of a morphism $`f : W_1 \to W_2` to a separable closure $`K^s` of {lean}`K`,
typed between the base changes $`W_1/K^s` and $`W_2/K^s` whose points are the Galois coefficient
modules.
-/
abbrev mapSeparableClosure (f : Hom W₁.toAffine W₂.toAffine) :
    Hom (W₁⁄(SeparableClosure K)).toAffine (W₂⁄(SeparableClosure K)).toAffine :=
  f.map (algebraMap K (SeparableClosure K))

open scoped Classical in
/-- The point map of a separable isogeny over $`K^s` agrees with its base-changed point
homomorphism. -/
theorem pointMap_mapSeparableClosure_ofIsogeny_eq_toPointHom
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (P : (W₁⁄(SeparableClosure K)).toAffine.Point) :
    (ofIsogeny φ).mapSeparableClosure.pointMap P =
      (φ.baseChange (SeparableClosure K)).toPointHom P := by
  have := isSeparable_map φ (algebraMap K (SeparableClosure K))
  exact (congrArg (fun f ↦ f.pointMap P) (ofIsogeny_map φ _)).trans
    (pointMap_ofIsogeny_eq_toPointHom (φ.map (algebraMap K (SeparableClosure K))) P)

open scoped Classical in
/-- *The action of a morphism over {lean}`K` on the points over $`K^s`*, as a $`G_K`-equivariant
homomorphism $`E_1(K^s) \to E_2(K^s)`. Equivariance holds because the morphism is defined over
{lean}`K` ({name}`TauCeti.Isogeny.Hom.pointMap_map_algebraMap_map`). -/
def pointCoeffMap (f : Hom W₁.toAffine W₂.toAffine) :
    W₁.PointCoeff →+[AbsoluteGaloisGroup K] W₂.PointCoeff where
  toFun P := W₂.pointCoeffEquiv (f.mapSeparableClosure.pointMap (W₁.pointCoeffEquiv.symm P))
  map_smul' σ P := by
    rw [MonoidHom.id_apply, smul_pointCoeffEquiv]
    exact congrArg W₂.pointCoeffEquiv ((congrArg _ (W₁.pointCoeffEquiv_symm_smul σ P)).trans
      (pointMap_map_algebraMap_map f σ.toAlgHom _))
  map_zero' := by rw [map_zero, pointMap_zero, map_zero]
  map_add' P Q := by rw [_root_.map_add, pointMap_add, _root_.map_add]

open scoped Classical in
/-- The action on $`E_1(K^s)`, read on the points of $`W_1/K^s`, is the base change of {lean}`f` to
$`K^s`. -/
@[simp]
theorem pointCoeffEquiv_symm_pointCoeffMap (f : Hom W₁.toAffine W₂.toAffine)
    (P : W₁.PointCoeff) :
    W₂.pointCoeffEquiv.symm (f.pointCoeffMap P) =
      f.mapSeparableClosure.pointMap (W₁.pointCoeffEquiv.symm P) :=
  W₂.pointCoeffEquiv.symm_apply_apply _

open scoped Classical in
/-- The action on a point of $`W_1/K^s`, read in {lean}`W₁.PointCoeff`. -/
@[simp]
theorem pointCoeffMap_pointCoeffEquiv (f : Hom W₁.toAffine W₂.toAffine)
    (P : (W₁⁄(SeparableClosure K)).toAffine.Point) :
    f.pointCoeffMap (W₁.pointCoeffEquiv P) =
      W₂.pointCoeffEquiv (f.mapSeparableClosure.pointMap P) := by
  rw [← W₂.pointCoeffEquiv.apply_symm_apply (f.pointCoeffMap _),
    pointCoeffEquiv_symm_pointCoeffMap, AddEquiv.symm_apply_apply]

/-- *The action over $`K^s` extends the action on rational points*: a morphism over {lean}`K` sends
the image in $`E_1(K^s)` of a point of $`E_1(K)` to the image of its value in $`E_2(K)`. -/
@[simp]
theorem pointCoeffMap_basePointCoeff [DecidableEq K] (f : Hom W₁.toAffine W₂.toAffine)
    (P : W₁.toAffine.Point) :
    f.pointCoeffMap (W₁.basePointCoeff P) = W₂.basePointCoeff (f.pointMap P) := by
  classical
  rw [basePointCoeff_eq_pointCoeffEquiv_mapAlong, basePointCoeff_eq_pointCoeffEquiv_mapAlong]
  exact (pointCoeffMap_pointCoeffEquiv f _).trans (congrArg W₂.pointCoeffEquiv (pointMap_map f _ P))

/-! ### The kernel -/

/-- *The kernel $`E_1(K^s)[f]`* of the action of a morphism $`f : W_1 \to W_2` over {lean}`K` on the
points over $`K^s`, as a coefficient module of the Galois cohomology of {lean}`W₁`. Its topology is
the subspace topology, which is discrete. -/
abbrev KerCoeff (f : Hom W₁.toAffine W₂.toAffine) : Type _ :=
  (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker

variable {f : Hom W₁.toAffine W₂.toAffine}

/-- The Galois action commutes with {lean}`f`, so it preserves $`E_1(K^s)[f]`. -/
theorem smul_mem_kerCoeff (σ : AbsoluteGaloisGroup K) {P : W₁.PointCoeff}
    (hP : P ∈ (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker) :
    σ • P ∈ (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass] at hP ⊢
  rw [map_smul, hP, smul_zero]

instance : DistribMulAction (AbsoluteGaloisGroup K) f.KerCoeff :=
  (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.restrictDistribMulAction
    fun σ _ ↦ smul_mem_kerCoeff σ

/-- The Galois action on $`E_1(K^s)[f]` is the action on $`E_1(K^s)`. -/
@[simp]
theorem coe_smul_kerCoeff (σ : AbsoluteGaloisGroup K) (P : f.KerCoeff) :
    ((σ • P : f.KerCoeff) : W₁.PointCoeff) = σ • (P : W₁.PointCoeff) :=
  AddSubgroup.restrictDistribMulAction_coe_smul _ (fun σ _ ↦ smul_mem_kerCoeff σ) σ P

/-- *$`E_1(K^s)[f]` is a discrete $`G_K`-module*: the restriction of the continuous action on
$`E_1(K^s)` to a stable subgroup is continuous. -/
instance KerCoeff.instContinuousSMul : ContinuousSMul (AbsoluteGaloisGroup K) f.KerCoeff :=
  AddSubgroup.restrictDistribMulAction_continuousSMul _ fun σ _ ↦ smul_mem_kerCoeff σ

/-- Rational kernel points are exactly the Galois invariants of the separable-closure kernel
$`E_1(K^s)[f]`. -/
def kerPointMapEquivInvariants [DecidableEq K] (f : Hom W₁.toAffine W₂.toAffine) :
    f.pointMapHom.ker ≃+ H0 (AbsoluteGaloisGroup K) f.KerCoeff := by
  classical
  let ι : f.pointMapHom.ker →+ H0 (AbsoluteGaloisGroup K) f.KerCoeff :=
    { toFun P := ⟨⟨W₁.basePointCoeff P, by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass,
          pointCoeffMap_basePointCoeff, (Hom.mem_ker_pointMapHom_iff _ _).1 P.property, map_zero]⟩,
        (FixedPoints.mem_addSubgroup _ _ _).2 fun σ ↦ Subtype.ext (W₁.smul_basePointCoeff σ P)⟩
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }
  apply AddEquiv.ofBijective ι
  refine ⟨fun P Q h ↦ Subtype.ext (W₁.basePointEquivInvariants.injective
    (Subtype.ext (by
      simp only [coe_basePointEquivInvariants]
      exact congrArg (fun x : H0 (AbsoluteGaloisGroup K) f.KerCoeff ↦ x.val.val) h))), ?_⟩
  intro P
  obtain ⟨Q, hQ⟩ := W₁.basePointEquivInvariants.surjective
    ⟨P.val.val, (FixedPoints.mem_addSubgroup _ _ _).2
      fun σ ↦ congrArg Subtype.val ((FixedPoints.mem_addSubgroup _ _ _).1 P.property σ)⟩
  have hQ : W₁.basePointCoeff Q = P.val.val := by
    simpa only [coe_basePointEquivInvariants] using congrArg Subtype.val hQ
  have hker : Q ∈ f.pointMapHom.ker := by
    apply (Hom.mem_ker_pointMapHom_iff _ _).2
    apply W₂.basePointCoeff_injective
    rw [map_zero, ← pointCoeffMap_basePointCoeff, hQ]
    exact P.val.property
  exact ⟨⟨Q, hker⟩, Subtype.ext (Subtype.ext hQ)⟩

/-- The kernel-invariant equivalence is the usual inclusion of rational points into $`E(K^s)`. -/
@[simp]
theorem coe_kerPointMapEquivInvariants [DecidableEq K] (f : Hom W₁.toAffine W₂.toAffine)
    (P : f.pointMapHom.ker) :
    ((f.kerPointMapEquivInvariants P).val : W₁.PointCoeff) = W₁.basePointCoeff P := (rfl)

variable (f) in
/-- The inclusion $`E_1(K^s)[f] \to E_1(K^s)`, as a $`G_K`-equivariant homomorphism. -/
def kerCoeffIncl : f.KerCoeff →+[AbsoluteGaloisGroup K] W₁.PointCoeff where
  toFun := Subtype.val
  map_smul' _ _ := (rfl)
  map_zero' := (rfl)
  map_add' _ _ := (rfl)

/-- The inclusion $`E_1(K^s)[f] \to E_1(K^s)` forgets membership in the kernel. -/
@[simp]
theorem kerCoeffIncl_apply (P : f.KerCoeff) : f.kerCoeffIncl P = (P : W₁.PointCoeff) :=
  (rfl)

/-! ### The Kummer cocycle -/

variable [DecidableEq K]

/-- *The Kummer difference lies in the kernel*: if {lean}`f.pointCoeffMap Q` is the image of a point
of $`E_2(K)`, then $`\sigma Q - Q` is killed by {lean}`f`, because $`G_K` fixes
{lean}`f.pointCoeffMap Q`. -/
theorem smul_sub_mem_kerCoeff {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : f.pointCoeffMap Q = W₂.basePointCoeff P) (σ : AbsoluteGaloisGroup K) :
    σ • Q - Q ∈ (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, _root_.map_sub, map_smul, hQ,
    smul_basePointCoeff, sub_self]

/-- *The Kummer cocycle* $`\sigma \mapsto \sigma Q - Q` attached to a point {lean}`Q` of $`E_1(K^s)`
with {lean}`f.pointCoeffMap Q` in $`E_2(K)`. -/
def kummerCocycle {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : f.pointCoeffMap Q = W₂.basePointCoeff P) : AbsoluteGaloisGroup K → f.KerCoeff :=
  fun σ ↦ ⟨σ • Q - Q, smul_sub_mem_kerCoeff hQ σ⟩

/-- The Kummer cocycle takes the value $`\sigma Q - Q` at {lean}`σ`. -/
@[simp]
theorem coe_kummerCocycle {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : f.pointCoeffMap Q = W₂.basePointCoeff P) (σ : AbsoluteGaloisGroup K) :
    (kummerCocycle hQ σ : W₁.PointCoeff) = σ • Q - Q :=
  (rfl)

/-- *The Kummer cocycle is a continuous $`1`-cocycle*: its image in $`E_1(K^s)` is the coboundary
of {lean}`Q`. -/
theorem kummerCocycle_mem_Z1 {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : f.pointCoeffMap Q = W₂.basePointCoeff P) :
    kummerCocycle hQ ∈ Z1 (AbsoluteGaloisGroup K) f.KerCoeff :=
  mem_Z1_of_injective_comp_eq_d0
    (φ := (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.subtype)
    Subtype.val_injective (fun _ _ ↦ rfl) fun σ ↦ by
      rw [AddSubgroup.coe_subtype, coe_kummerCocycle]

end TauCeti.Isogeny.Hom

namespace TauCeti.Isogeny

open Hom

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- The local Kummer condition is the kernel of $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)` induced
by coefficient inclusion. For a separable isogeny it is the image of the Kummer map. -/
def localKummerCondition : AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology).ker

/-- The local Kummer condition is computed using the inclusion of the isogeny kernel. -/
theorem localKummerCondition_def :
    φ.localKummerCondition =
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology).ker := by
  simp only [localKummerCondition]

/-- A kernel cohomology class satisfies the local Kummer condition exactly when its image
under coefficient inclusion vanishes. -/
@[simp]
theorem mem_localKummerCondition_iff
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    c ∈ φ.localKummerCondition ↔
      explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c = 0 := by
  simp [localKummerCondition_def]

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]

/-! ### The Kummer sequence of a separable isogeny -/

open scoped Classical in
/-- *A separable isogeny is onto on points over $`K^s`*: it stays separable after base change, and
a separable isogeny over a separably closed field is surjective on points. -/
theorem pointCoeffMap_ofIsogeny_surjective : Function.Surjective (ofIsogeny φ).pointCoeffMap := by
  intro P
  have := isSeparable_map φ (algebraMap K (SeparableClosure K))
  obtain ⟨Q, hQ⟩ := (φ.map (algebraMap K (SeparableClosure K))).toPointHom_surjective
    (W₂.pointCoeffEquiv.symm P)
  refine ⟨W₁.pointCoeffEquiv Q, (pointCoeffMap_pointCoeffEquiv _ _).trans ?_⟩
  rw [← W₂.pointCoeffEquiv.apply_symm_apply P, ← hQ]
  exact congrArg W₂.pointCoeffEquiv ((congrArg (fun g ↦ g.pointMap Q) (ofIsogeny_map φ _)).trans
    (pointMap_ofIsogeny_eq_toPointHom _ Q))

/-- *The Kummer sequence* $`0 \to E_1(K^s)[\varphi] \to E_1(K^s) \to E_2(K^s) \to 0` of a separable
isogeny {lean}`φ`. Exactness on the right is the surjectivity of {lean}`φ` on points over $`K^s`. -/
def kummerShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff W₁.PointCoeff
      W₂.PointCoeff where
  incl := ((ofIsogeny φ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.subtype
  proj := (ofIsogeny φ).pointCoeffMap
  incl_equivariant _ _ := (rfl)
  proj_equivariant σ P := map_smul (ofIsogeny φ).pointCoeffMap σ P
  incl_injective := Subtype.val_injective
  proj_surjective := pointCoeffMap_ofIsogeny_surjective φ
  exact := by rw [AddMonoidHom.exact_iff, AddSubgroup.range_subtype]

/-- The inclusion of the Kummer sequence is the inclusion of the kernel of {lean}`φ`. -/
@[simp]
theorem kummerShortExact_incl :
    φ.kummerShortExact.incl =
      ((ofIsogeny φ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.subtype :=
  (rfl)

/-- The projection of the Kummer sequence is the action of {lean}`φ` on $`E_1(K^s)`. -/
@[simp]
theorem kummerShortExact_proj :
    φ.kummerShortExact.proj = ((ofIsogeny φ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff) :=
  (rfl)

/-- The equivariant inclusion of the Kummer sequence is {name}`TauCeti.Isogeny.Hom.kerCoeffIncl`. -/
@[simp]
theorem kummerShortExact_inclDistribMulActionHom :
    φ.kummerShortExact.inclDistribMulActionHom = (ofIsogeny φ).kerCoeffIncl := by
  ext P
  rw [DiscreteShortExact.inclDistribMulActionHom_apply, Isogeny.kummerShortExact_incl,
    kerCoeffIncl_apply, AddSubgroup.coe_subtype]

/-- The equivariant projection of the Kummer sequence is {name}`TauCeti.Isogeny.Hom.pointCoeffMap`.
-/
@[simp]
theorem kummerShortExact_projDistribMulActionHom :
    φ.kummerShortExact.projDistribMulActionHom = (ofIsogeny φ).pointCoeffMap := by
  ext P
  rw [DiscreteShortExact.projDistribMulActionHom_apply, Isogeny.kummerShortExact_proj,
    AddMonoidHom.coe_ofClass]

/-! ### The Kummer map -/

variable [DecidableEq K]

/-- *The Kummer map* $`E_2(K) \to H^1(G_K, E_1[\varphi])` of a separable isogeny
$`\varphi : W_1 \to W_2`: the degree-zero connecting homomorphism of its Kummer sequence, read on
$`E_2(K)` through the identification of $`E_2(K)` with the invariants of $`E_2(K^s)`. -/
def kummerMap : W₂.toAffine.Point →+ H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff :=
  φ.kummerShortExact.explicitDelta0.comp W₂.basePointEquivInvariants.toAddMonoidHom

/-- *The Kummer map is the degree-zero connecting homomorphism* of the Kummer sequence, read on
{lean}`P` through the identification of $`E_2(K)` with the invariants of $`E_2(K^s)`. -/
@[simp]
theorem kummerMap_apply (P : W₂.toAffine.Point) :
    φ.kummerMap P = φ.kummerShortExact.explicitDelta0 (W₂.basePointEquivInvariants P) :=
  (rfl)

variable {φ} in
/-- *The Kummer class of {lean}`P` is represented by $`\sigma \mapsto \sigma Q - Q`*, for any
$`Q \in E_1(K^s)` with $`\varphi Q = P` (Silverman X.4). Such a {lean}`Q` exists because {lean}`φ`
is onto on points over $`K^s`. -/
theorem kummerMap_eq_H1pi {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : (ofIsogeny φ).pointCoeffMap Q = W₂.basePointCoeff P) :
    φ.kummerMap P =
      H1pi (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff
        ⟨kummerCocycle hQ, kummerCocycle_mem_Z1 hQ⟩ :=
  (φ.kummerMap_apply P).trans <| φ.kummerShortExact.explicitDelta0_apply _ (b := Q)
    (by rw [Isogeny.kummerShortExact_proj, AddMonoidHom.coe_ofClass,
      coe_basePointEquivInvariants, hQ])
    fun σ ↦ by
      rw [Isogeny.kummerShortExact_incl, AddSubgroup.coe_subtype, Hom.coe_kummerCocycle]

/-- *{lean}`φ` on the invariants of $`E_1(K^s)` is {lean}`φ` on $`E_1(K)`.* This is the commuting
square that turns exactness of the long exact sequence at $`H^0(G_K, E_2(K^s))` into the computation
of the kernel of the Kummer map. -/
theorem explicitCoeff0_basePointEquivInvariants (P : W₁.toAffine.Point) :
    explicitCoeff0 (AbsoluteGaloisGroup K) W₁.PointCoeff
        φ.kummerShortExact.projDistribMulActionHom (W₁.basePointEquivInvariants P) =
      W₂.basePointEquivInvariants ((ofIsogeny φ).pointMap P) :=
  Subtype.ext <| by
    rw [coe_explicitCoeff0, Isogeny.kummerShortExact_projDistribMulActionHom,
      coe_basePointEquivInvariants, coe_basePointEquivInvariants, pointCoeffMap_basePointCoeff]

/-- *The kernel of the Kummer map is $`\varphi(E_1(K))`.* -/
theorem ker_kummerMap : φ.kummerMap.ker = (ofIsogeny φ).pointMapHom.range :=
  φ.kummerShortExact.ker_explicitDelta0_comp (eY := W₁.basePointEquivInvariants)
    W₂.basePointEquivInvariants.injective W₁.basePointEquivInvariants.surjective
    fun P ↦ by rw [pointMapHom_apply]; exact φ.explicitCoeff0_basePointEquivInvariants P

variable {φ} in
/-- *A point has trivial Kummer class exactly when it lies in $`\varphi(E_1(K))`.* -/
theorem kummerMap_eq_zero_iff {P : W₂.toAffine.Point} :
    φ.kummerMap P = 0 ↔ ∃ Q : W₁.toAffine.Point, (ofIsogeny φ).pointMap Q = P := by
  simp only [← AddMonoidHom.mem_ker, ker_kummerMap, AddMonoidHom.mem_range, pointMapHom_apply]

/-! ### The $`\varphi`-descent sequence -/

/-- *The Kummer map on $`E_2(K) / \varphi(E_1(K))`*, the first map of the {lean}`φ`-descent
sequence. It is injective ({forward}`TauCeti.Isogeny.kummerClassMap_injective`). -/
def kummerClassMap :
    W₂.toAffine.Point ⧸ (ofIsogeny φ).pointMapHom.range →+
      H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff :=
  QuotientAddGroup.lift _ φ.kummerMap φ.ker_kummerMap.ge

/-- The quotient Kummer map agrees with {name}`TauCeti.Isogeny.kummerMap` on representatives. -/
@[simp]
theorem kummerClassMap_mk (P : W₂.toAffine.Point) :
    φ.kummerClassMap (QuotientAddGroup.mk P) = φ.kummerMap P :=
  (rfl)

/-- *$`E_2(K) / \varphi(E_1(K))` injects into $`H^1(G_K, E_1[\varphi])`*, the kernel of the Kummer
map being exactly $`\varphi(E_1(K))`. -/
theorem kummerClassMap_injective : Function.Injective φ.kummerClassMap :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 φ.ker_kummerMap.symm

/-- *The Kummer image is a copy of the cokernel*: the Kummer map of a separable isogeny induces an
isomorphism of $`E_2(K) / \varphi(E_1(K))` onto its image in $`H^1(G_K, E_1[\varphi])`, its kernel
being $`\varphi(E_1(K))` ({name}`TauCeti.Isogeny.ker_kummerMap`). -/
def quotientRangeEquivRangeKummerMap :
    W₂.toAffine.Point ⧸ (ofIsogeny φ).pointMapHom.range ≃+ φ.kummerMap.range :=
  (QuotientAddGroup.quotientAddEquivOfEq φ.ker_kummerMap.symm).trans
    (QuotientAddGroup.quotientKerEquivRange φ.kummerMap)

/-- {name}`quotientRangeEquivRangeKummerMap` sends the class of {lean}`P` to its Kummer class. -/
@[simp]
theorem coe_quotientRangeEquivRangeKummerMap_mk (P : W₂.toAffine.Point) :
    (φ.quotientRangeEquivRangeKummerMap (QuotientAddGroup.mk P) :
        H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) = φ.kummerMap P :=
  (rfl)

/-- *The Kummer image has order the Kummer-cokernel index* $`[E_2(K) : \varphi(E_1(K))]`. As a
{name}`Nat.card` identity it holds without finiteness hypotheses, both sides being $`0` when the
cokernel is infinite. -/
theorem natCard_range_kummerMap :
    Nat.card φ.kummerMap.range = (ofIsogeny φ).pointMapHom.range.index := by
  rw [← AddSubgroup.index_ker, φ.ker_kummerMap]

variable {φ} in
/-- The Kummer image is finite exactly when the image of $`E_1(K)` has finite index in $`E_2(K)`. -/
theorem finite_range_kummerMap_iff :
    Finite φ.kummerMap.range ↔ (ofIsogeny φ).pointMapHom.range.FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff_finite_quotient]
  exact (Equiv.finite_iff φ.quotientRangeEquivRangeKummerMap.toEquiv).symm

/-- *Over a separably closed field the Kummer image is trivial*, a separable isogeny being
onto on points there. At a complex place this is the numerator of the local factor
$`\#H^1_\varphi(K_v) / \#E_1(K_v)[\varphi]`, which is therefore $`1 / \deg \varphi`. -/
theorem natCard_range_kummerMap_of_isSepClosed [IsSepClosed K] :
    Nat.card φ.kummerMap.range = 1 := by
  rw [natCard_range_kummerMap, AddSubgroup.index_eq_one, AddMonoidHom.range_eq_top]
  intro Q
  obtain ⟨P, rfl⟩ := φ.toPointHom_surjective Q
  exact ⟨P, by rw [Hom.pointMapHom_apply, Hom.pointMap_ofIsogeny_eq_toPointHom]⟩

/-- The image of the Kummer map is the local Kummer condition. -/
theorem range_kummerMap : φ.kummerMap.range = φ.localKummerCondition := by
  rw [localKummerCondition_def, ← Isogeny.kummerShortExact_inclDistribMulActionHom φ]
  exact φ.kummerShortExact.range_explicitDelta0_comp W₂.basePointEquivInvariants.surjective

omit [DecidableEq K] in
/-- *The image of $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)` is the kernel of the map
$`H^1(G_K, E_1) \to H^1(G_K, E_2)` induced by {lean}`φ`*, the last exactness statement of the
{lean}`φ`-descent sequence. -/
theorem range_explicitCoeff1_kerCoeffIncl :
    (explicitCoeff1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff (ofIsogeny φ).kerCoeffIncl
        continuous_of_discreteTopology).range =
      (explicitCoeff1 (AbsoluteGaloisGroup K) W₁.PointCoeff (ofIsogeny φ).pointCoeffMap
        continuous_of_discreteTopology).ker := by
  have := φ.kummerShortExact.explicitLongExact_H1B
  rwa [Isogeny.kummerShortExact_inclDistribMulActionHom,
    Isogeny.kummerShortExact_projDistribMulActionHom] at this

omit [DecidableEq K] in
/-- *The map $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi]`*, the last map of the
{lean}`φ`-descent sequence: the map induced by the inclusion $`E_1(K^s)[\varphi] \to E_1(K^s)`, with
values in the kernel $`H^1(G_K, E_1)[\varphi]` of the map induced by {lean}`φ`. It is surjective
({forward}`TauCeti.Isogeny.kerCoeffInclH1_surjective`), with kernel the image of the Kummer map
({forward}`TauCeti.Isogeny.exact_kummerClassMap_kerCoeffInclH1`). -/
def kerCoeffInclH1 :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff →+
      (explicitCoeff1 (AbsoluteGaloisGroup K) W₁.PointCoeff (ofIsogeny φ).pointCoeffMap
        continuous_of_discreteTopology).ker :=
  (explicitCoeff1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff (ofIsogeny φ).kerCoeffIncl
      continuous_of_discreteTopology).codRestrict _ fun c ↦ by
    rw [← range_explicitCoeff1_kerCoeffIncl φ]
    exact ⟨c, rfl⟩

omit [DecidableEq K] in
/-- $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi]` is the map induced by the inclusion
$`E_1(K^s)[\varphi] \to E_1(K^s)`. -/
@[simp]
theorem coe_kerCoeffInclH1 (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    (φ.kerCoeffInclH1 c : H1 (AbsoluteGaloisGroup K) W₁.PointCoeff) =
      explicitCoeff1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff (ofIsogeny φ).kerCoeffIncl
        continuous_of_discreteTopology c :=
  (rfl)

omit [DecidableEq K] in
/-- *$`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi]` is surjective*, the right end of the
{lean}`φ`-descent sequence. -/
theorem kerCoeffInclH1_surjective : Function.Surjective φ.kerCoeffInclH1 :=
  fun ⟨_, hc⟩ ↦ by
    obtain ⟨d, rfl⟩ := (range_explicitCoeff1_kerCoeffIncl φ).ge hc
    exact ⟨d, rfl⟩

/-- *The {lean}`φ`-descent sequence is exact at $`H^1(G_K, E_1[\varphi])`*: the kernel of
$`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi]` is the image of $`E_2(K) / \varphi(E_1(K))`
under the Kummer map. Together with {name}`TauCeti.Isogeny.kummerClassMap_injective` and
{name}`TauCeti.Isogeny.kerCoeffInclH1_surjective` this is the short exact sequence
$`0 \to E_2(K) / \varphi(E_1(K)) \to H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi] \to 0`. -/
theorem exact_kummerClassMap_kerCoeffInclH1 :
    Function.Exact φ.kummerClassMap φ.kerCoeffInclH1 := by
  rw [AddMonoidHom.exact_iff, kerCoeffInclH1, AddMonoidHom.ker_codRestrict,
    ← AddMonoidHom.exact_iff]
  have := φ.kummerShortExact.exact_lift_explicitDelta0_comp
    W₂.basePointEquivInvariants.surjective φ.ker_kummerMap.ge
  rwa [Isogeny.kummerShortExact_inclDistribMulActionHom] at this

end TauCeti.Isogeny
