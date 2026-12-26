/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Henselization.ValuationRing
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Local
import scripts.DocRoles

set_option doc.verso true

/-!
# The henselization of a valued field

For a valuation subring $`V` of a field $`K`, let $`V^h` be the henselization of the local ring
$`V`, that is, {name}`TauCeti.Henselization.algebra` of the maximal ideal of $`V`. It is a valuation
ring ({name}`TauCeti.Henselization.valuationRing_algebra`), and the _henselization of the valued
field_ $`(K, V)` is its fraction field $`K^h = \operatorname{Frac} V^h`, with $`V^h` as valuation
subring. No second henselization is constructed: the ring of integers of $`K^h` is the henselization
of the local ring $`V`.

The field $`K` is the fraction field of $`V`, so the injective map $`V \to V^h \to K^h` extends to
$`K`. Since $`V \to V^h` is a local homomorphism
({name}`TauCeti.Henselization.isLocalHom_algebraMap`), the valuation subring $`V^h` of $`K^h` lies
over $`V`. Henselization of a local ring does not change the order of any quotient
({name}`TauCeti.Henselization.natCard_quotient_map`), so $`V / aV` and $`V^h / aV^h` have the same
order. Since $`V^h` is ind-étale over $`V`, the field $`K^h` is algebraic over $`K`.

An _extension of valued fields_ $`(K, V) \to (M, W)` is a field map $`f : K \to M` with
{name}`ValuationSubring.comap` of $`W` along $`f` equal to $`V`. When $`W` is henselian, every such
extension extends uniquely to an extension of valued fields $`(K^h, V^h) \to (M, W)`. This is the
universal property of $`K^h` among henselian valued fields, deduced from that of $`V^h` among
henselian local rings ({name}`TauCeti.Henselization.existsUnique_isLocalHom`): a map out of $`V^h`
into the domain $`W` is injective because $`V^h` is algebraic over $`V`, so it extends to the
fraction field $`K^h`. It makes the henselization functorial in extensions of valued fields, and
shows that $`V` is henselian exactly when $`K \to K^h` is an isomorphism.

## Main definitions and results

* {forward}`ValuationSubring.HenselizationField` of $`V`: the henselization
  $`K^h = \operatorname{Frac} V^h` of $`(K, V)`, with its $`K`-algebra structure.
* {forward}`ValuationSubring.henselization` of $`V`: the valuation subring $`V^h` of $`K^h`, a
  henselian local ring.
* {forward}`ValuationSubring.henselizationEquiv` of $`V`: the isomorphism of $`V^h` with this
  valuation subring.
* {forward}`ValuationSubring.comap_henselization`: $`V^h` lies over $`V`.
* {forward}`ValuationSubring.natCard_quotient_span_henselizationEquiv`: for $`a \in V`, the
  quotients $`V / aV` and $`V^h / aV^h` have the same order (both infinite, or both finite of equal
  size).
* {forward}`ValuationSubring.natCard_quotient_span_natCast_henselization`: the same for $`a` a
  natural number.
* {forward}`ValuationSubring.isAlgebraic_henselizationField`: $`K^h` is algebraic over $`K`.
* {forward}`ValuationSubring.henselizationLift`,
  {forward}`ValuationSubring.existsUnique_henselizationLift`: the universal property of $`K^h` among
  henselian valued fields.
* {forward}`ValuationSubring.henselizationMap`: the extension of valued fields $`K^h \to L^h`
  induced by an extension $`(K, V) \to (L, W)`, compatible with identities and composition.
* {forward}`ValuationSubring.henselianLocalRing_iff_bijective_algebraMap`: $`V` is henselian exactly
  when $`K \to K^h` is bijective.

## References

* [Stacks Project, Lemma 15.125.6](https://stacks.math.columbia.edu/tag/0ASK)
* [Stacks Project, Lemma 15.12.3](https://stacks.math.columbia.edu/tag/0A03), the universal
  property of the henselization of a local ring.
* A. J. Engler and A. Prestel, _Valued Fields_, Springer Monographs in Mathematics, 2005, §5.2,
  the henselization of a valued field and its universal property.
* M. Temkin, _Tame distillation and desingularization by p-alterations_, Annals of Mathematics
  186 (2017), 97–126, §2.2.2.
-/

public section

open IsLocalRing

universe u

namespace ValuationSubring

variable {K : Type u} [Field K] (V : ValuationSubring K)

/-- The henselization $`K^h` of the valued field $`(K, V)`: the fraction field of the henselization
$`V^h` of the local ring {lean}`V`. -/
abbrev HenselizationField : Type u :=
  FractionRing (TauCeti.Henselization.algebra (maximalIdeal V))

/-- The structure map $`V \to K^h` is injective. -/
theorem algebraMap_henselizationField_injective :
    Function.Injective (algebraMap V V.HenselizationField) := by
  rw [IsScalarTower.algebraMap_eq V (TauCeti.Henselization.algebra (maximalIdeal V)),
    RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp (FaithfulSMul.algebraMap_injective _ _)

/-- The field {lean}`K` embeds into its henselization $`K^h`, extending $`V \to K^h` from the
fraction field {lean}`K` of {lean}`V`. -/
noncomputable instance : Algebra K V.HenselizationField :=
  (IsFractionRing.lift (K := K) V.algebraMap_henselizationField_injective).toAlgebra

instance : IsScalarTower V K V.HenselizationField :=
  .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap (K := K)
    V.algebraMap_henselizationField_injective x).symm

/-- The henselization $`V^h` of {lean}`V`, as a valuation subring of the henselization $`K^h` of
$`(K, V)`. -/
noncomputable def henselization : ValuationSubring V.HenselizationField :=
  (ValuationRing.valuation (TauCeti.Henselization.algebra (maximalIdeal V))
    V.HenselizationField).valuationSubring

variable {V} in
/-- The elements of {lean}`henselization V` are the images of the elements of $`V^h`. -/
theorem mem_henselization_iff {x : V.HenselizationField} :
    x ∈ V.henselization ↔
      ∃ a : TauCeti.Henselization.algebra (maximalIdeal V), algebraMap _ _ a = x :=
  ValuationRing.mem_integer_iff _ _ x

@[simp]
theorem algebraMap_mem_henselization (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    algebraMap _ V.HenselizationField a ∈ V.henselization :=
  mem_henselization_iff.mpr ⟨a, rfl⟩

/-- The henselization $`V^h` of the local ring {lean}`V` is isomorphic to the valuation subring
{lean}`henselization V` of $`K^h`, through the structure map $`V^h \to K^h`. -/
noncomputable def henselizationEquiv :
    TauCeti.Henselization.algebra (maximalIdeal V) ≃+* V.henselization :=
  ValuationRing.equivInteger _ V.HenselizationField

@[simp]
theorem coe_henselizationEquiv (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    (V.henselizationEquiv a : V.HenselizationField) = algebraMap _ _ a :=
  ValuationRing.coe_equivInteger_apply _ _ a

/-- The henselization $`V^h` lies over {lean}`V`: its preimage in {lean}`K` is {lean}`V`. -/
theorem comap_henselization :
    V.henselization.comap (algebraMap K V.HenselizationField) = V := by
  refine comap_eq_of_map_maximalIdeal_le
    (algebraMap V (TauCeti.Henselization.algebra (maximalIdeal V)))
    (algebraMap _ V.HenselizationField) (Q := maximalIdeal _)
    (Ideal.map_le_iff_le_comap.mpr (map_nonunit _)) (algebraMap_mem_henselization V)
    (fun a ha ↦ ?_) _ fun x ↦ ?_
  · rw [← coe_henselizationEquiv, coe_mem_nonunits_iff]
    exact map_nonunit (V.henselizationEquiv : _ →+* V.henselization) a ha
  · exact (IsScalarTower.algebraMap_apply V K _ x).symm.trans
      (IsScalarTower.algebraMap_apply V _ _ x)

/-- Henselization does not change the order of a principal quotient: $`V^h / aV^h` and $`V / aV`
have the same cardinality for every $`a \in V`, with the junk value $`0` of {name}`Nat.card` on both
sides when they are infinite. -/
theorem natCard_quotient_span_henselizationEquiv (a : V) :
    Nat.card (V.henselization ⧸
        Ideal.span {V.henselizationEquiv (algebraMap V (TauCeti.Henselization.algebra
          (maximalIdeal V)) a)}) =
      Nat.card (V ⧸ Ideal.span {a}) := by
  let A := TauCeti.Henselization.algebra (maximalIdeal V)
  have hW : ((Ideal.span {a}).map (algebraMap V A)).map
      (V.henselizationEquiv : A →+* V.henselization) =
        Ideal.span {V.henselizationEquiv (algebraMap V A a)} := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    rfl
  rw [← Nat.card_congr (Ideal.quotientEquiv _ _ V.henselizationEquiv hW.symm).toEquiv,
    TauCeti.Henselization.natCard_quotient_map]

/-- Henselization does not change the order of the quotient by a natural number {lean}`n`. -/
theorem natCard_quotient_span_natCast_henselization (n : ℕ) :
    Nat.card (V.henselization ⧸ Ideal.span {(n : V.henselization)}) =
      Nat.card (V ⧸ Ideal.span {(n : V)}) := by
  simpa using V.natCard_quotient_span_henselizationEquiv n

/-- The henselization $`V^h`, as a valuation subring of $`K^h`, is a henselian local ring. -/
instance henselianLocalRing_henselization : HenselianLocalRing V.henselization :=
  V.henselizationEquiv.henselianLocalRing

/-- The henselization $`K^h` of $`(K, V)` is algebraic over {lean}`K`. -/
instance isAlgebraic_henselizationField : Algebra.IsAlgebraic K V.HenselizationField :=
  (IsFractionRing.comap_isAlgebraic_iff (A := V) (K := K)).mp <|
    (IsFractionRing.isAlgebraic_iff' V (TauCeti.Henselization.algebra (maximalIdeal V)) _).mp
      inferInstance

section Lift

variable {V} {M : Type*} [Field M] {W : ValuationSubring M} [HenselianLocalRing W]
  (f : K →+* M) (hf : W.comap f = V)

/-- The restriction $`V \to W` of a field map $`f : K \to M` with {lean}`W.comap f = V`. -/
private noncomputable abbrev restrictComap : V →+* W :=
  f.restrict V W fun _ hx ↦ mem_comap.mp (hf.symm ▸ hx)

/-- The local homomorphism $`V^h \to W` extending $`V \to W`, given by the universal property of the
henselization of the local ring {lean}`V`. -/
private noncomputable def liftInt : TauCeti.Henselization.algebra (maximalIdeal V) →+* W :=
  have := isLocalHom_restrict W f hf.symm
  letI := (restrictComap f hf).toAlgebra
  (TauCeti.Henselization.lift (J := maximalIdeal W) (map_maximalIdeal_le _)).toRingHom

/-- {lean}`liftInt f hf` is the universal map {name}`TauCeti.Henselization.lift` out of $`V^h`, as a
ring map. The proofs about {name}`liftInt` rewrite with this to use the API of {tactic}`lift`. -/
private theorem liftInt_eq :
    haveI := isLocalHom_restrict W f hf.symm
    letI := (restrictComap f hf).toAlgebra
    liftInt f hf =
      (TauCeti.Henselization.lift (J := maximalIdeal W) (map_maximalIdeal_le _)).toRingHom :=
  rfl

private theorem liftInt_algebraMap (v : V) :
    liftInt f hf (algebraMap V _ v) = restrictComap f hf v := by
  let := (restrictComap f hf).toAlgebra
  rw [liftInt_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    RingHom.algebraMap_toAlgebra]

private theorem coe_liftInt_algebraMap (v : V) :
    (liftInt f hf (algebraMap V _ v) : M) = f v := by
  rw [liftInt_algebraMap, RingHom.coe_restrict_apply]

private theorem liftInt_injective : Function.Injective (W.subtype.comp (liftInt f hf)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hx0
  refine Ideal.under_ne_bot_of_algebraic_mem hx0 (RingHom.mem_ker.mpr hx)
    (Algebra.IsAlgebraic.isAlgebraic (R := V) x) (eq_bot_iff.mpr fun v hv ↦ ?_)
  have hv : f v = 0 := by
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, W.coe_subtype,
      coe_liftInt_algebraMap] at hv
    exact hv
  rw [map_eq_zero] at hv
  exact (Submodule.mem_bot V).mpr (Subtype.ext hv)

/-- *The universal property of the henselization of a valued field.* An extension of valued fields
$`f : (K, V) \to (M, W)` into a henselian valued field extends to $`K^h`: this is the map
$`K^h \to M` ({forward}`ValuationSubring.henselizationLift_algebraMap`), with
{name}`ValuationSubring.comap` of $`W` equal to $`V^h`
({forward}`ValuationSubring.comap_henselizationLift`). It is the unique such map
({forward}`ValuationSubring.eq_henselizationLift`). -/
noncomputable def henselizationLift : V.HenselizationField →+* M :=
  IsFractionRing.lift (liftInt_injective f hf)

/-- {lean}`henselizationLift f hf` extends {lean}`f`. -/
@[simp]
theorem henselizationLift_algebraMap (x : K) :
    henselizationLift f hf (algebraMap K V.HenselizationField x) = f x := by
  have h : (henselizationLift f hf).comp (algebraMap K V.HenselizationField) = f :=
    IsLocalization.ringHom_ext (nonZeroDivisors V) <| RingHom.ext fun v ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply V (TauCeti.Henselization.algebra (maximalIdeal V))]
      simp [henselizationLift, IsFractionRing.lift_algebraMap, coe_liftInt_algebraMap]
  exact DFunLike.congr_fun h x

/-- {lean}`henselizationLift f hf` extends {lean}`f`, as an equality of ring maps. -/
@[simp]
theorem henselizationLift_comp_algebraMap :
    (henselizationLift f hf).comp (algebraMap K V.HenselizationField) = f :=
  RingHom.ext (henselizationLift_algebraMap f hf)

/-- {lean}`henselizationLift f hf` restricts to {lean}`liftInt f hf` on $`V^h`. -/
private theorem henselizationLift_algebraMap_algebra
    (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    henselizationLift f hf (algebraMap _ V.HenselizationField a) = liftInt f hf a :=
  IsFractionRing.lift_algebraMap (liftInt_injective f hf) a

/-- {lean}`liftInt f hf` carries the maximal ideal of $`V^h` into that of {lean}`W`. -/
private theorem map_maximalIdeal_liftInt_le :
    (maximalIdeal (TauCeti.Henselization.algebra (maximalIdeal V))).map (liftInt f hf) ≤
      maximalIdeal W := by
  have := isLocalHom_restrict W f hf.symm
  let := (restrictComap f hf).toAlgebra
  rw [TauCeti.Henselization.maximalIdeal_eq_extended, liftInt_eq]
  exact (TauCeti.Henselization.map_extended _ _).trans_le (map_maximalIdeal_le _)

/-- {lean}`henselizationLift f hf` pulls {lean}`W` back to $`V^h`: it is an extension of valued
fields from $`(K^h, V^h)` to $`(M, W)`. -/
theorem comap_henselizationLift : W.comap (henselizationLift f hf) = V.henselization :=
  comap_eq_of_map_maximalIdeal_le (V.henselizationEquiv.symm : V.henselization →+* _)
    (W.subtype.comp (liftInt f hf)) (map_maximalIdeal_le _) (fun a ↦ (liftInt f hf a).prop)
    (fun a ha ↦ coe_mem_nonunits_iff.mpr <|
      map_maximalIdeal_liftInt_le f hf (Ideal.mem_map_of_mem _ ha))
    _ fun x ↦ by
      conv_lhs => rw [← V.henselizationEquiv.apply_symm_apply x, coe_henselizationEquiv]
      exact henselizationLift_algebraMap_algebra f hf _

/-- *Uniqueness in the universal property of the henselization of a valued field.* A field map
$`K^h \to M` extending {lean}`f` and carrying $`V^h` into {lean}`W` is
{lean}`henselizationLift f hf`. -/
theorem eq_henselizationLift (g : V.HenselizationField →+* M)
    (hg : g.comp (algebraMap K V.HenselizationField) = f) (hgW : V.henselization ≤ W.comap g) :
    g = henselizationLift f hf := by
  have := isLocalHom_restrict W f hf.symm
  let g' := (g.comp (algebraMap (TauCeti.Henselization.algebra (maximalIdeal V))
    V.HenselizationField)).codRestrict W fun a ↦
      mem_comap.mp (hgW (algebraMap_mem_henselization V a))
  have hg' : g'.comp (algebraMap V _) = restrictComap f hf := RingHom.ext fun v ↦ Subtype.ext <| by
    simp only [g', RingHom.comp_apply, RingHom.codRestrict_apply]
    rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply V K V.HenselizationField]
    exact DFunLike.congr_fun hg _
  have he : g' = liftInt f hf :=
    TauCeti.Henselization.ringHom_ext_of_map_le_jacobson
      (hg'.trans (RingHom.ext (liftInt_algebraMap f hf)).symm)
      (hg' ▸ (map_maximalIdeal_le _).trans (IsLocalRing.ringJacobson_eq_maximalIdeal W).ge)
  refine IsLocalization.ringHom_ext
    (nonZeroDivisors (TauCeti.Henselization.algebra (maximalIdeal V))) <| RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, henselizationLift_algebraMap_algebra, ← he]
  simp only [g', RingHom.codRestrict_apply, RingHom.comp_apply]

include hf in
/-- *The universal property of the henselization of a valued field.* Every extension of valued
fields from $`(K, V)` into a henselian valued field $`(M, W)` extends uniquely to an extension of
valued fields from $`(K^h, V^h)`. -/
theorem existsUnique_henselizationLift :
    ∃! g : V.HenselizationField →+* M,
      g.comp (algebraMap K V.HenselizationField) = f ∧ W.comap g = V.henselization :=
  ⟨henselizationLift f hf, ⟨henselizationLift_comp_algebraMap f hf,
    comap_henselizationLift f hf⟩, fun g ⟨hg, hgW⟩ ↦ eq_henselizationLift f hf g hg hgW.ge⟩

end Lift

section Map

variable {V} {L : Type*} [Field L] {W : ValuationSubring L} (f : K →+* L)

/-- *Functoriality of the henselization of a valued field.* An extension of valued fields
$`f : (K, V) \to (L, W)` induces the extension of valued fields $`K^h \to L^h` given by the
universal property of $`K^h`. -/
noncomputable def henselizationMap (hf : W.comap f = V) :
    V.HenselizationField →+* W.HenselizationField :=
  henselizationLift ((algebraMap L W.HenselizationField).comp f) <| by
    rw [← comap_comap, comap_henselization, hf]

/-- The map of henselizations extends the extension of valued fields {lean}`f`. -/
@[simp]
theorem henselizationMap_algebraMap (hf : W.comap f = V) (x : K) :
    henselizationMap f hf (algebraMap K V.HenselizationField x) =
      algebraMap L W.HenselizationField (f x) :=
  henselizationLift_algebraMap _ _ x

/-- The map of henselizations is an extension of valued fields: it pulls $`W^h` back to $`V^h`. -/
theorem comap_henselizationMap (hf : W.comap f = V) :
    W.henselization.comap (henselizationMap f hf) = V.henselization :=
  comap_henselizationLift _ _

/-- The identity of $`(K, V)` induces the identity of $`K^h`. -/
@[simp]
theorem henselizationMap_id :
    henselizationMap (RingHom.id K) (comap_id V) = RingHom.id V.HenselizationField :=
  (eq_henselizationLift _ _ _ (RingHom.id_comp _) (comap_id _).ge).symm

/-- The map of henselizations induced by a composite of extensions of valued fields is the
composite of the induced maps. -/
theorem henselizationMap_comp (hf : W.comap f = V) {N : Type*} [Field N]
    {U : ValuationSubring N} (g : L →+* N) (hg : U.comap g = W) :
    henselizationMap (g.comp f) (by rw [← comap_comap, hg, hf]) =
      (henselizationMap g hg).comp (henselizationMap f hf) := by
  refine (eq_henselizationLift _ _ _ (RingHom.ext fun x ↦ ?_) ?_).symm
  · simp
  · rw [← comap_comap, comap_henselizationMap, comap_henselizationMap]

end Map

/-- *Henselian valued fields are their own henselizations.* The valuation subring {lean}`V` of
{lean}`K` is henselian exactly when the structure map $`K \to K^h` is bijective. -/
theorem henselianLocalRing_iff_bijective_algebraMap :
    HenselianLocalRing V ↔ Function.Bijective (algebraMap K V.HenselizationField) := by
  refine ⟨fun _ ↦ ⟨(algebraMap K _).injective, fun x ↦ ?_⟩, fun h ↦ ?_⟩
  · -- The universal property of `Kʰ` applied to `(K, V)` itself gives a retraction `r` of the
    -- structure map `ι : K → Kʰ`; by uniqueness of the extensions of `ι`, `ι ∘ r` is the identity.
    let r := henselizationLift (RingHom.id K) (comap_id V)
    have hr : (algebraMap K V.HenselizationField).comp r = RingHom.id _ :=
      (eq_henselizationLift _ V.comap_henselization _ (by
        rw [RingHom.comp_assoc, henselizationLift_comp_algebraMap, RingHom.comp_id])
        (by rw [← comap_comap, comap_henselization, comap_henselizationLift])).trans
      (eq_henselizationLift _ V.comap_henselization _ (RingHom.id_comp _) (comap_id _).ge).symm
    exact ⟨r x, DFunLike.congr_fun hr x⟩
  · let e := RingEquiv.ofBijective (algebraMap K V.HenselizationField) h
    let e' := (e.valuationSubringComap V.henselization).symm
    have := e'.henselianLocalRing
    rwa [show (e : K →+* V.HenselizationField) = algebraMap K _ from
      RingHom.ext (RingEquiv.ofBijective_apply _ h), comap_henselization] at this

end ValuationSubring
