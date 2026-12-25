/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.NumberTheory.ClassFieldTheory.FiniteQuotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Tensor
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant Kummer theory on a finite Galois quotient of $`G_F`

Let $`F` be a field, $`n` a natural number invertible in $`F`, $`G_F` =
{name}`Field.absoluteGaloisGroup` of $`F`, and $`V` an open normal subgroup of $`G_F`. Let $`L/F` be
a finite normal extension embedded in the separable closure by an $`F`-algebra map $`\sigma` from
$`L` to $`F^{\mathrm{s}}` so that the image of $`G_L` in $`G_F` along $`\sigma` is $`V`
($`\operatorname{range}(\operatorname{absoluteGaloisGroupExtend}(F, L, \sigma)) = V`), and suppose
that $`V` acts trivially on $`\mu_n`, which is then the inflation of a representation $`M` of
$`G = G_F / V`
({name (full := TauCeti.ClassFieldTheory.exists_fdGalRepOfQuotient_iso_muNRep)}`exists_fdGalRepOfQuotient_iso_muNRep`).
This file proves equivariant Kummer theory in the form in which the local Euler characteristic
computes with it:

```
kummerH1ConjRepresentationEquiv σ hn hV e : H¹(V, ℤ/n) ≅ M^∨ ⊗ Lˣ ⧸ (Lˣ)ⁿ
```

as {forward_lean}`ZMod n`-representations of $`G`. Here $`G` acts on $`H^1(V, \mathbb{Z}/n)` by
conjugation, which is the representation
{name (full := TauCeti.h1ConjRepresentation)}`h1ConjRepresentation` of the $`H^1`-tensor comparison,
on $`M^\vee = \operatorname{Hom}(M, \mathbb{Z}/n)` dually, and on the power classes of $`L` through
$`G \simeq_{*} \operatorname{Gal}(L/F)` ({name}`TauCeti.absoluteGaloisGroupExtendQuotientEquiv`).
The representation $`M` is the same datum as in the computation of $`H^2` by duality
({name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.DegreeTwo")}`TauCeti.ClassFieldTheory.finrank_continuousCohomology_two_fdGalRepOfQuotient`),
so $`H^1(V, \mathbb{Z}/n) \cong \mu_n^{-1} \otimes L^x / (L^x)^n` as representations of $`G`,
natural in the $`F`-automorphisms of $`L`.

The equivariant Kummer isomorphism
{name (full := TauCeti.kummerH1FiniteRepresentationEquiv)}`kummerH1FiniteRepresentationEquiv` is
stated on Tau Ceti's separable-closure model $`\operatorname{AbsoluteGaloisGroup}(F)` of the
absolute Galois group, for the subgroup fixing $`\sigma(L)`. The restriction isomorphism
{forward_lean (ns := TauCeti.ClassFieldTheory)}`absoluteGaloisGroupRestrictEquiv` carries $`V` onto
that subgroup ({name}`TauCeti.absoluteGaloisGroupRestrictSubgroupEquiv`) and identifies the two
first cohomology groups compatibly with conjugation
({forward (full := TauCeti.ClassFieldTheory.restrictSubgroupH1Equiv)}`restrictSubgroupH1Equiv`,
{forward (full := TauCeti.ClassFieldTheory.restrictSubgroupH1Equiv_smul)}`restrictSubgroupH1Equiv_smul`).
Along this identification the cyclotomic twist of the Kummer isomorphism with trivial coefficients
({name (full := TauCeti.nsmul_smul_fixingSubgroupKummerEquivOfTrivial)}`nsmul_smul_fixingSubgroupKummerEquivOfTrivial`)
is the character of $`G` on $`M`, and the rank-one twist removal
{name}`Representation.rankOneTwistEquiv` gives the equivalence.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.restrictSubgroupH1Equiv`: the induced identification of $`H^1`
  with $`\mathbb{Z}/n` coefficients.
* {forward}`TauCeti.ClassFieldTheory.kummerH1ConjRepresentationEquiv`: equivariant Kummer theory,
  $`H^1(V, \mathbb{Z}/n) \cong M^\vee \otimes L^\times / (L^\times)^n` as representations of
  $`G_F / V`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.restrictSubgroupH1Equiv_smul`: the identification of $`H^1`
  intertwines the two conjugation actions.
* {forward}`TauCeti.ClassFieldTheory.smul_kummerCoeff_eq_self_of_mem_fixingSubgroup`: if $`M`
  inflates to $`\mu_n`, the subgroup fixing $`\sigma(L)` acts trivially on $`\mu_n`.
* {forward}`TauCeti.ClassFieldTheory.dualTensorHom_kummerH1ConjRepresentationEquiv`: the Kummer
  class of $`x` corresponds to $`m \mapsto \log(m) \cdot x`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., proof of (7.3.1).
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, proof of Theorem 2.8.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

attribute [local instance] trivialZModAction

/-- {lean}`ZMod n`, with the discrete topology and the trivial action, is a continuous module. -/
local instance {n : ℕ} {H : Type*} [Monoid H] [TopologicalSpace H] :
    ContinuousSMul H (ZMod n) := ⟨continuous_snd⟩

variable {F : Type} [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
  (σ : L →ₐ[F] SeparableClosure F) {V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)}

/-! ### $`H^1(G_L, \mathbb{Z}/n)` in the two models of $`G_F` -/

variable (n : ℕ)

/-- *$`H^1(G_L, \mathbb{Z}/n)` in the two models of $`G_F`*: pullback along
{name}`absoluteGaloisGroupRestrictSubgroupEquiv` identifies the first cohomology, with trivial
coefficients $`\mathbb{Z}/n`, of the subgroup of $`\operatorname{Gal}(F^s/F)` fixing $`\sigma(L)`
with that of {lean}`V`. -/
def restrictSubgroupH1Equiv (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup) :
    H1 σ.fieldRange.fixingSubgroup (ZMod n) ≃+ H1 V.toSubgroup (ZMod n) :=
  explicitMap1Equiv _ _ _ _ (absoluteGaloisGroupRestrictSubgroupEquiv F L σ hV) (AddEquiv.refl _)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ ↦ rfl

/-- {name}`restrictSubgroupH1Equiv` is the pullback along
{name}`absoluteGaloisGroupRestrictSubgroupEquiv`. -/
theorem restrictSubgroupH1Equiv_apply
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    (x : H1 σ.fieldRange.fixingSubgroup (ZMod n)) :
    restrictSubgroupH1Equiv σ n hV x =
      explicitMap1 _ _ _ _ (absoluteGaloisGroupRestrictSubgroupEquiv F L σ hV).toContinuousMonoidHom
        (AddMonoidHom.id (ZMod n)) continuous_id (fun _ _ ↦ rfl) x :=
  explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ x

variable [Normal F L]

/-- *The identification of $`H^1` is Galois equivariant*: it intertwines conjugation by the image of
$`g \in G_F` in $`\operatorname{Gal}(F^s/F)` on the cohomology of the subgroup fixing $`\sigma(L)`
with conjugation by {lean}`g` on the cohomology of {lean}`V`. -/
theorem restrictSubgroupH1Equiv_smul
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    (g : Field.absoluteGaloisGroup F) (x : H1 σ.fieldRange.fixingSubgroup (ZMod n)) :
    restrictSubgroupH1Equiv σ n hV (absoluteGaloisGroupRestrictEquiv F g • x) =
      g • restrictSubgroupH1Equiv σ n hV x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    -- Write both conjugations as pullbacks (`smul_mk`), so each side is a composite of two
    -- `explicitMap1`s applied to the class of `c`.
    rw [restrictSubgroupH1Equiv_apply, restrictSubgroupH1Equiv_apply, explicitMap1_mk, smul_mk,
      smul_mk, ← explicitMap1_mk, ← explicitMap1_mk, ← explicitMap1_mk]
    -- The composites of the group homomorphisms agree because the restriction isomorphism is a
    -- homomorphism; those of the coefficient maps because the action on `ℤ/n` is trivial
    -- (`trivialZModAction`).
    exact explicitMap1_explicitMap1_of_comp_eq
      (hφ := ContinuousMonoidHom.ext fun _ ↦ Subtype.ext (by simp))
      (hqf := AddMonoidHom.ext fun _ ↦ rfl) ..

/-! ### The roots of unity as a representation of the quotient -/

variable {n}

/-- The isomorphism {lean}`e` read on {name}`galRepOfQuotient`, whose underlying module is that of
{lean}`M`. -/
private def inflationIso {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) :
    (galRepOfQuotient n F V).obj ((forget₂ (FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸
      V.toSubgroup)) (Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))).obj M) ≅
        muNRep n F :=
  eqToIso (fdGalRepOfQuotient_obj n F V M).symm ≪≫ e

/-- The coordinate $`M \simeq \mu_n \simeq \mathbb{Z}/n` on a representation {lean}`M` inflating to
$`\mu_n`, through the chosen identification {name}`kummerCoeffAddEquivZMod`. -/
private def coordinate (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) : M ≃ₗ[ZMod n] ZMod n :=
  (({ toFun := fun x ↦ (inflationIso e).hom.hom x
      invFun := fun x ↦ (inflationIso e).inv.hom x
      left_inv := (inflationIso e).hom_inv_id_apply
      right_inv := (inflationIso e).inv_hom_id_apply
      map_add' := map_add (inflationIso e).hom.hom } : M ≃+ (muNRep n F).V).trans
    ((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm.trans
      (kummerCoeffAddEquivZMod hn))).toLinearEquiv
    (ZMod.map_smul _)

/-- {name}`coordinate` is {lean}`e` followed by the coefficient dictionary and
{name}`kummerCoeffAddEquivZMod`. -/
private theorem coordinate_apply (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (m : M) :
    coordinate hn e m =
      kummerCoeffAddEquivZMod hn
        ((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm
          ((inflationIso e).hom.hom m)) :=
  (rfl)

/-- The inverse of {name}`coordinate`. -/
private theorem coordinate_symm_apply (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (z : ZMod n) :
    (coordinate hn e).symm z =
      (inflationIso e).inv.hom
        (galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)
          ((kummerCoeffAddEquivZMod hn).symm z)) :=
  (rfl)

/-- If {lean}`M` inflates to $`\mu_n`, then the image of {lean}`g` in $`\operatorname{Gal}(F^s/F)`
acts on $`\mu_n` as the class of {lean}`g` acts on {lean}`M`, read through {name}`coordinate`. -/
private theorem smul_kummerCoeff_eq (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (g : Field.absoluteGaloisGroup F)
    (ξ : KummerCoeff F n) :
    absoluteGaloisGroupRestrictEquiv F g • ξ =
      (kummerCoeffAddEquivZMod hn).symm (coordinate hn e
        (M.ρ (g : Field.absoluteGaloisGroup F ⧸ V.toSubgroup)
          ((coordinate hn e).symm (kummerCoeffAddEquivZMod hn ξ)))) := by
  apply (galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).injective
  simp only [galRepOfModuleEquiv_smul, coordinate_apply, coordinate_symm_apply,
    AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  conv_lhs =>
    rw [← (inflationIso e).inv_hom_id_apply
      (galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n) ξ)]
  rw [← TopRep.hom_comm_apply]
  -- The inflated action is that of the class of `g` on the underlying representation of `M`.
  exact congrArg (inflationIso e).hom.hom ((galRepOfQuotient_ρ_apply n F V _ g _).trans
    (LinearMap.congr_fun (DFunLike.congr_fun (FDRep.forget₂_ρ M) _) _))

omit [Normal F L] in
/-- If {lean}`M` inflates to $`\mu_n`, the subgroup of $`\operatorname{Gal}(F^s/F)` fixing
$`\sigma(L)` acts trivially on $`\mu_n`. -/
theorem smul_kummerCoeff_eq_self_of_mem_fixingSubgroup (hn : IsUnit (n : F))
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (h : AbsoluteGaloisGroup F)
    (hh : h ∈ σ.fieldRange.fixingSubgroup) (ξ : KummerCoeff F n) : h • ξ = ξ := by
  rw [← map_range_absoluteGaloisGroupExtend F L σ, hV, Subgroup.mem_map] at hh
  obtain ⟨g, hg, rfl⟩ := hh
  rw [MonoidHom.coe_ofClass, smul_kummerCoeff_eq hn e, (QuotientGroup.eq_one_iff g).2 hg, map_one,
    one_apply_eq_self, LinearEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

/-! ### Equivariant Kummer theory -/

/-- *Equivariant Kummer theory on a finite Galois quotient of $`G_F`.* Let {lean}`n` be invertible
in {lean}`F`, let the image of $`G_L` in $`G_F` along {lean}`σ` be the open normal subgroup
{lean}`V`, and let {lean}`M` be a representation of $`G = G_F / V` inflating to $`\mu_n`
({lean}`e`). Then $`H^1(V, \mathbb{Z}/n)` is isomorphic to $`M^\vee \otimes L^\times / (L^\times)^n`
as a {lean}`ZMod n`-representation of $`G`, where $`G` acts on $`H^1(V, \mathbb{Z}/n)` by
conjugation ({name}`h1ConjRepresentation`) and on the power classes of {lean}`L` through
{lean}`absoluteGaloisGroupExtendQuotientEquiv F L σ hV`, an isomorphism
$`G \simeq_{*} \operatorname{Gal}(L/F)`. That is,
$`H^1(L, \mathbb{Z}/n) \cong \mu_n^{-1} \otimes L^x / (L^x)^n`, naturally in the
{lean}`F`-automorphisms of {lean}`L`.

It sends the Kummer class of $`x` to $`m \mapsto \log(m) \cdot x`
({forward}`dualTensorHom_kummerH1ConjRepresentationEquiv`). -/
def kummerH1ConjRepresentationEquiv (hn : IsUnit (n : F))
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) :
    (h1ConjRepresentation (k := ZMod n) (M := ZMod n) (G := Field.absoluteGaloisGroup F)
      (N := V.toSubgroup)).Equiv
      ((Representation.dual M.ρ).tprod ((powerClassRepresentation (K := F) (L := L) n).comp
        (absoluteGaloisGroupExtendQuotientEquiv F L σ hV).toMonoidHom)) :=
  Representation.rankOneTwistEquiv M.ρ _ _ (coordinate hn e)
    (((fixingSubgroupKummerEquivOfTrivial σ hn (kummerCoeffAddEquivZMod hn) (fun _ _ ↦ rfl)
      (smul_kummerCoeff_eq_self_of_mem_fixingSubgroup σ hn hV e)).trans
        (restrictSubgroupH1Equiv σ n hV)).toLinearEquiv (ZMod.map_smul _))
    fun q x ↦ by
      have : NeZero n := ⟨by rintro rfl; simp at hn⟩
      induction q using QuotientGroup.induction_on with | H g => ?_
      -- `g` acts on `μₙ` as the `c`th power map, for `c` the character of `M` at `g`.
      generalize hc : Representation.rankOneCharacter M.ρ (coordinate hn e)
        (g : Field.absoluteGaloisGroup F ⧸ V.toSubgroup) = c
      have hk (ξ : KummerCoeff F n) : absoluteGaloisGroupRestrictEquiv F g • ξ = c.val • ξ := by
        rw [smul_kummerCoeff_eq hn e, Representation.rankOneCharacter_smul M.ρ (coordinate hn e),
          hc, map_smul, LinearEquiv.apply_symm_apply, ZMod.map_smul, AddEquiv.symm_apply_apply,
          ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]
      rw [h1ConjRepresentation_quotient_mk_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        absoluteGaloisGroupExtendQuotientEquiv_mk, powerClassRepresentation_apply,
        AddEquiv.coe_toLinearEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
        explicitConj1_apply_eq_smul]
      -- The twisted equivariance reads the automorphism of `L` through `L →ₐ[F] L`.
      have hmap : ((σ.restrictNormalHom (absoluteGaloisGroupRestrictEquiv F g) : L →ₐ[F] L) :
          L →* L) = σ.restrictNormalHom (absoluteGaloisGroupRestrictEquiv F g) :=
        MonoidHom.ext fun _ ↦ rfl
      rw [← hmap, ← nsmul_smul_fixingSubgroupKummerEquivOfTrivial σ hn _ _ _
        (absoluteGaloisGroupRestrictEquiv F g) _
        (σ.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv F g)) c.val hk x,
        map_nsmul, restrictSubgroupH1Equiv_smul, ← Nat.cast_smul_eq_nsmul (ZMod n),
        ZMod.natCast_zmod_val]

/-- *The equivariant Kummer isomorphism on Kummer classes.* Under
{name}`kummerH1ConjRepresentationEquiv`, the Kummer class of a power class {lean}`x`, read on
{lean}`V` through {name}`restrictSubgroupH1Equiv`, corresponds to the homomorphism
$`M \to L^x / (L^x)^n` sending {lean}`m` to $`\log(m) \cdot x`, where
$`\log : M \simeq \mu_n \simeq \mathbb{Z}/n` is {lean}`e` followed by
{name}`kummerCoeffAddEquivZMod`. -/
@[simp]
theorem dualTensorHom_kummerH1ConjRepresentationEquiv (hn : IsUnit (n : F))
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F)
    (x : Additive (powerClassQuotient Lˣ n)) (m : M) :
    dualTensorHom (ZMod n) M (Additive (powerClassQuotient Lˣ n))
        (kummerH1ConjRepresentationEquiv σ hn hV e (restrictSubgroupH1Equiv σ n hV
          (fixingSubgroupKummerEquivOfTrivial σ hn (kummerCoeffAddEquivZMod hn) (fun _ _ ↦ rfl)
            (smul_kummerCoeff_eq_self_of_mem_fixingSubgroup σ hn hV e) x))) m =
      kummerCoeffAddEquivZMod hn ((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm
        ((eqToIso (fdGalRepOfQuotient_obj n F V M).symm ≪≫ e).hom.hom m)) • x := by
  rw [kummerH1ConjRepresentationEquiv, Representation.dualTensorHom_rankOneTwistEquiv,
    LinearEquiv.rankOneHomEquiv_apply_apply]
  simp [coordinate_apply, inflationIso]

end TauCeti.ClassFieldTheory
