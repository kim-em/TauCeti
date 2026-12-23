/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kummer map of an elliptic curve and the $`m`-descent sequence

Let $`W` be an elliptic curve over a field $`K`, $`K^s` a separable closure, $`G_K` its Galois
group, and $`m` a natural number invertible in $`K`. The Kummer sequence

```
0 ⟶ E(Kˢ)[m] ⟶ E(Kˢ) ⟶ E(Kˢ) ⟶ 0
```

of discrete $`G_K`-modules is {name}`WeierstrassCurve.kummerShortExact`. Its degree-zero connecting
map, read through the identification {name}`WeierstrassCurve.basePointEquivInvariants` of
$`H^0(G_K, E(K^s))` with $`E(K)`, is the *Kummer map* $`E(K) \to H^1(G_K, E[m])`. This file
constructs it, computes it on cocycles, and proves the *$`m`-descent exact sequence* (Silverman
VIII.2, X.4)

```
0 ⟶ E(K) ⧸ m E(K) ⟶ H¹(G_K, E[m]) ⟶ H¹(G_K, E)[m] ⟶ 0.
```

The computation is the classical one. Choose $`Q \in E(K^s)` with $`m \cdot Q = P`; then
$`\sigma \mapsto \sigma Q - Q` takes values in $`E[m]`, since $`P` is fixed by $`G_K`, and it is a
continuous $`1`-cocycle, its image in $`E(K^s)` being the coboundary of $`Q`. Its class is the
Kummer class of $`P`.

The three exactness statements are read off the long exact sequence of continuous cohomology. At
$`E(K) / m E(K)` it is exactness at $`H^0(G_K, E(K^s))`,
{name (full := TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0C)}`explicitLongExact_H0C`,
together with the commuting square
{forward}`WeierstrassCurve.explicitCoeff0_basePointEquivInvariants`: multiplication by $`m` on the
invariants is multiplication by $`m` on $`E(K)`. At $`H^1(G_K, E[m])` it is exactness at the node
where $`\delta^0` lands,
{name (full := TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1A)}`explicitLongExact_H1A`.
At $`H^1(G_K, E)` it is exactness at the middle node,
{name (full := TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1B)}`explicitLongExact_H1B`,
together with the fact that multiplication by $`m` on coefficients induces multiplication by $`m` on
$`H^1`.

The construction follows that of the Kummer map of the multiplicative group,
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.kummerMap`. That map
is surjective by Hilbert 90; here the cokernel $`H^1(G_K, E)[m]` is the $`m`-torsion of the
Weil–Châtelet group $`H^1(G_K, E)`, which is not zero in general. Over a number field, local
conditions cut the $`m`-Selmer group out of the middle term $`H^1(G_K, E[m])` and the $`m`-torsion
of the Shafarevich–Tate group out of the right-hand term $`H^1(G_K, E)[m]`.

## Main definitions

* {forward}`WeierstrassCurve.kummerCocycle`: the cocycle $`\sigma \mapsto \sigma Q - Q` attached to
  an $`m`th division point.
* {forward}`WeierstrassCurve.kummerMap`: the Kummer map $`E(K) \to H^1(G_K, E[m])`.
* {forward}`WeierstrassCurve.kummerClassMap`: the induced map on $`E(K) / m E(K)`.
* {forward}`WeierstrassCurve.torsionCoeffInclH1`: the map $`H^1(G_K, E[m]) \to H^1(G_K, E)[m]`.

## Main results

* {forward}`WeierstrassCurve.kummerMap_eq_H1pi`: the Kummer class of $`P` is the class of
  $`\sigma \mapsto \sigma Q - Q`, for any $`Q` with $`m \cdot Q = P`.
* {forward}`WeierstrassCurve.ker_kummerMap`: the kernel of the Kummer map is $`m E(K)`, with
  {forward}`WeierstrassCurve.kummerMap_eq_zero_iff` the pointwise form.
* {forward}`WeierstrassCurve.kummerClassMap_injective`: $`E(K) / m E(K)` injects into
  $`H^1(G_K, E[m])`.
* {forward}`WeierstrassCurve.range_kummerMap`: the image of the Kummer map is the kernel of
  $`H^1(G_K, E[m]) \to H^1(G_K, E)`.
* {forward}`WeierstrassCurve.range_explicitCoeff1_torsionCoeffIncl`: the image of
  $`H^1(G_K, E[m]) \to H^1(G_K, E)` is the $`m`-torsion of $`H^1(G_K, E)`.
* {forward}`WeierstrassCurve.exact_kummerClassMap_torsionCoeffInclH1`,
  {forward}`WeierstrassCurve.torsionCoeffInclH1_surjective`: the $`m`-descent sequence, with
  {forward}`WeierstrassCurve.kummerClassMap_injective`, as exactness of
  $`E(K) / m E(K) \to H^1(G_K, E[m]) \to H^1(G_K, E)[m]` and surjectivity on the right.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VIII.2 and X.4.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology

variable {K : Type*} [Field K]

/-! ### The map $`H^1(G_K, E[m]) \to H^1(G_K, E)[m]` -/

section TorsionCoeffInclH1

variable (W : WeierstrassCurve K) (m : ℕ)

/-- *The map $`H^1(G_K, E[m]) \to H^1(G_K, E)[m]`*, the last map of the {lean}`m`-descent sequence:
the map induced by the inclusion $`E(K^s)[m] \to E(K^s)`, which lands in the {lean}`m`-torsion
because {lean}`m` kills $`E(K^s)[m]`. It is surjective
({forward}`WeierstrassCurve.torsionCoeffInclH1_surjective`), with kernel the image of the Kummer map
({forward}`WeierstrassCurve.exact_kummerClassMap_torsionCoeffInclH1`). -/
def torsionCoeffInclH1 :
    H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) →+
      AddSubgroup.torsionBy (H1 (AbsoluteGaloisGroup K) W.PointCoeff) m :=
  (explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (W.torsionCoeffIncl m)
      continuous_of_discreteTopology).codRestrict _ fun c => by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
      nsmul_H1_eq_zero (fun P => AddSubgroup.torsionBy.nsmul P) c, map_zero]

@[simp]
theorem coe_torsionCoeffInclH1 (c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    (W.torsionCoeffInclH1 m c : H1 (AbsoluteGaloisGroup K) W.PointCoeff) =
      explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (W.torsionCoeffIncl m)
        continuous_of_discreteTopology c :=
  (rfl)

variable [W.IsElliptic] (hm : IsUnit (m : K))
include hm

/-- *The image of $`H^1(G_K, E[m]) \to H^1(G_K, E)` is the {lean}`m`-torsion of $`H^1(G_K, E)`*, the
last exactness statement of the {lean}`m`-descent sequence. -/
theorem range_explicitCoeff1_torsionCoeffIncl :
    (explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (W.torsionCoeffIncl m)
        continuous_of_discreteTopology).range =
      AddSubgroup.torsionBy (H1 (AbsoluteGaloisGroup K) W.PointCoeff) m := by
  rw [← kummerShortExact_inclDistribMulActionHom W m hm,
    (W.kummerShortExact m hm).explicitLongExact_H1B]
  ext c
  rw [AddMonoidHom.mem_ker, AddSubgroup.torsionBy.nsmul_iff,
    explicitCoeff1_eq_nsmul _ _ _ _ fun P => by
      rw [DiscreteShortExact.projDistribMulActionHom_apply, kummerShortExact_proj,
        nsmulAddMonoidHom_apply]]

/-- *$`H^1(G_K, E[m]) \to H^1(G_K, E)[m]` is surjective*, the right end of the {lean}`m`-descent
sequence. -/
theorem torsionCoeffInclH1_surjective : Function.Surjective (W.torsionCoeffInclH1 m) :=
  fun ⟨_, hc⟩ => by
    obtain ⟨d, rfl⟩ := (range_explicitCoeff1_torsionCoeffIncl W m hm).ge hc
    exact ⟨d, rfl⟩

end TorsionCoeffInclH1

section Kummer

variable [DecidableEq K]

/-! ### The Kummer cocycle -/

section KummerCocycle

variable {W : WeierstrassCurve K} {m : ℕ}

/-- *The Kummer difference is {lean}`m`-torsion*: if $`m \cdot Q` is the image of a point of
$`E(K)`, then $`\sigma Q - Q` is killed by {lean}`m`, because $`G_K` fixes $`m \cdot Q`. -/
theorem smul_sub_mem_torsionCoeff {P : W.toAffine.Point} {Q : W.PointCoeff}
    (hQ : m • Q = W.basePointCoeff P) (σ : AbsoluteGaloisGroup K) :
    σ • Q - Q ∈ AddSubgroup.torsionBy W.PointCoeff m := by
  rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, smul_comm, hQ, smul_basePointCoeff, sub_self]

/-- *The Kummer cocycle* $`\sigma \mapsto \sigma Q - Q` attached to a point {lean}`Q` of $`E(K^s)`
with $`m \cdot Q` in $`E(K)`. -/
def kummerCocycle {P : W.toAffine.Point} {Q : W.PointCoeff} (hQ : m • Q = W.basePointCoeff P) :
    AbsoluteGaloisGroup K → W.TorsionCoeff m :=
  fun σ => ⟨σ • Q - Q, smul_sub_mem_torsionCoeff hQ σ⟩

@[simp]
theorem coe_kummerCocycle {P : W.toAffine.Point} {Q : W.PointCoeff}
    (hQ : m • Q = W.basePointCoeff P) (σ : AbsoluteGaloisGroup K) :
    (kummerCocycle hQ σ : W.PointCoeff) = σ • Q - Q :=
  (rfl)

/-- *The Kummer cocycle is a continuous $`1`-cocycle*: its image in $`E(K^s)` is the coboundary
of {lean}`Q`. -/
theorem kummerCocycle_mem_Z1 {P : W.toAffine.Point} {Q : W.PointCoeff}
    (hQ : m • Q = W.basePointCoeff P) :
    kummerCocycle hQ ∈ Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  mem_Z1_of_injective_comp_eq_d0 (φ := (AddSubgroup.torsionBy W.PointCoeff m).subtype)
    Subtype.val_injective (fun _ _ ↦ rfl) fun σ => by
    rw [AddSubgroup.coe_subtype, coe_kummerCocycle]

end KummerCocycle

variable (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K))

/-! ### The Kummer map -/

/-- *The Kummer map* $`E(K) \to H^1(G_K, E[m])`: the degree-zero connecting homomorphism of the
Kummer sequence of {lean}`W`, read on $`E(K)` through its identification with the invariants of
$`E(K^s)`. -/
def kummerMap : W.toAffine.Point →+ H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  (W.kummerShortExact m hm).explicitDelta0.comp (W.basePointEquivInvariants).toAddMonoidHom

/-- *The Kummer map is the degree-zero connecting homomorphism* of the Kummer sequence, read on
{lean}`P` through the identification of $`E(K)` with the invariants of $`E(K^s)`. -/
@[simp]
theorem kummerMap_apply (P : W.toAffine.Point) :
    W.kummerMap m hm P = (W.kummerShortExact m hm).explicitDelta0 (W.basePointEquivInvariants P) :=
  (rfl)

/-- *Multiplication by {lean}`m` on the invariants of $`E(K^s)` is multiplication by {lean}`m` on
$`E(K)`.* This is the commuting square that turns exactness of the long exact sequence at
$`H^0(G_K, E(K^s))` into the computation of the kernel of the Kummer map. -/
theorem explicitCoeff0_basePointEquivInvariants (P : W.toAffine.Point) :
    explicitCoeff0 (AbsoluteGaloisGroup K) W.PointCoeff
        (W.kummerShortExact m hm).projDistribMulActionHom (W.basePointEquivInvariants P) =
      W.basePointEquivInvariants (m • P) :=
  Subtype.ext <| by
    rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply, kummerShortExact_proj,
      nsmulAddMonoidHom_apply, coe_basePointEquivInvariants, coe_basePointEquivInvariants,
      map_nsmul]

/-- *The kernel of the Kummer map is $`m E(K)`.* -/
theorem ker_kummerMap : (W.kummerMap m hm).ker = (nsmulAddMonoidHom m).range :=
  (W.kummerShortExact m hm).ker_explicitDelta0_comp (eY := W.basePointEquivInvariants)
    (W.basePointEquivInvariants).injective (W.basePointEquivInvariants).surjective
    (W.explicitCoeff0_basePointEquivInvariants m hm)

section Implicit

variable {W m}

/-- *The Kummer class of {lean}`P` is represented by $`\sigma \mapsto \sigma Q - Q`*, for any
$`Q \in E(K^s)` with $`m \cdot Q = P` (Silverman X.4). Such a {lean}`Q` exists because $`E(K^s)` is
divisible by {lean}`m`. -/
theorem kummerMap_eq_H1pi {P : W.toAffine.Point} {Q : W.PointCoeff}
    (hQ : m • Q = W.basePointCoeff P) :
    W.kummerMap m hm P =
      H1pi (AbsoluteGaloisGroup K) (W.TorsionCoeff m)
        ⟨kummerCocycle hQ, kummerCocycle_mem_Z1 hQ⟩ :=
  (W.kummerMap_apply m hm P).trans <| (W.kummerShortExact m hm).explicitDelta0_apply _ (b := Q)
    (by rw [kummerShortExact_proj, nsmulAddMonoidHom_apply, coe_basePointEquivInvariants, hQ])
    fun σ => by rw [kummerShortExact_incl, AddSubgroup.coe_subtype, coe_kummerCocycle]

/-- *A point has trivial Kummer class exactly when it is divisible by {lean}`m` in $`E(K)`.* -/
theorem kummerMap_eq_zero_iff {P : W.toAffine.Point} :
    W.kummerMap m hm P = 0 ↔ ∃ Q : W.toAffine.Point, m • Q = P := by
  rw [← AddMonoidHom.mem_ker, ker_kummerMap, AddMonoidHom.mem_range]
  rfl

end Implicit

/-! ### The Kummer map on $`E(K) / m E(K)` -/

/-- *The Kummer map on $`E(K) / m E(K)`*, the first map of the {lean}`m`-descent sequence. It is
injective ({forward}`WeierstrassCurve.kummerClassMap_injective`). -/
def kummerClassMap :
    W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range →+
      H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  QuotientAddGroup.lift _ (W.kummerMap m hm) (W.ker_kummerMap m hm).ge

/-- The quotient Kummer map agrees with {name}`kummerMap` on representatives. -/
@[simp]
theorem kummerClassMap_mk (P : W.toAffine.Point) :
    W.kummerClassMap m hm (QuotientAddGroup.mk P) = W.kummerMap m hm P :=
  (rfl)

/-- *$`E(K) / m E(K)` injects into $`H^1(G_K, E[m])`*, the kernel of the Kummer map being exactly
$`m E(K)`. -/
theorem kummerClassMap_injective : Function.Injective (W.kummerClassMap m hm) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 (W.ker_kummerMap m hm).symm

/-! ### Exactness at $`H^1(G_K, E[m])` -/

/-- *The image of the Kummer map is the kernel of $`H^1(G_K, E[m]) \to H^1(G_K, E)`.* -/
theorem range_kummerMap :
    (W.kummerMap m hm).range =
      (explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (W.torsionCoeffIncl m)
        continuous_of_discreteTopology).ker := by
  rw [← kummerShortExact_inclDistribMulActionHom W m hm]
  exact (W.kummerShortExact m hm).range_explicitDelta0_comp (W.basePointEquivInvariants).surjective

/-- *The {lean}`m`-descent sequence is exact at $`H^1(G_K, E[m])`*: the kernel of
$`H^1(G_K, E[m]) \to H^1(G_K, E)[m]` is the image of $`E(K) / m E(K)` under the Kummer map. Together
with {name}`WeierstrassCurve.kummerClassMap_injective` and
{name}`WeierstrassCurve.torsionCoeffInclH1_surjective` this is the short exact sequence
$`0 \to E(K) / m E(K) \to H^1(G_K, E[m]) \to H^1(G_K, E)[m] \to 0`. -/
theorem exact_kummerClassMap_torsionCoeffInclH1 :
    Function.Exact (W.kummerClassMap m hm) (W.torsionCoeffInclH1 m) := by
  rw [AddMonoidHom.exact_iff, torsionCoeffInclH1, AddMonoidHom.ker_codRestrict,
    ← AddMonoidHom.exact_iff]
  have := (W.kummerShortExact m hm).exact_lift_explicitDelta0_comp
    (W.basePointEquivInvariants).surjective (W.ker_kummerMap m hm).ge
  rwa [kummerShortExact_inclDistribMulActionHom] at this

end Kummer

end WeierstrassCurve
