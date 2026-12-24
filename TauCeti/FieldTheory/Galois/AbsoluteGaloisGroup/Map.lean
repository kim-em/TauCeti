/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The map of absolute Galois groups induced by a field extension

Let $`L/K` be an arbitrary field extension, not necessarily algebraic, and let
$`\tau \colon K^s \to L^s` be a $`K`-embedding of separable closures; one always exists, since
$`L^s` is separably closed and $`K^s/K` is separable algebraic. Every automorphism $`g` of $`L^s`
over $`L` maps $`\tau(K^s)` to itself, because $`K^s/K` is normal, and so restricts along $`\tau` to
an automorphism of $`K^s` over $`K`. This gives a continuous homomorphism

```
absoluteGaloisGroupMap τ : G_L →ₜ* G_K,   τ (absoluteGaloisGroupMap τ g x) = g (τ x).
```

For a completion $`K_v` of a global field $`K` it is the inclusion of the decomposition group, and
it is the group-theoretic input of the localization maps of Galois cohomology. It is the analogue,
at the separable closures on which {name}`TauCeti.AbsoluteGaloisGroup` is built, of Mathlib's
{name}`Field.absoluteGaloisGroup.mapOfAlgebra` for algebraic closures (María Inés de
Frutos-Fernández), whose continuity proof is followed here.

The embedding $`\tau` is a choice: two embeddings differ by an automorphism $`h` of $`K^s` over $`K`
({name}`AlgHom.exists_comp_eq_of_normal`), and then the two maps differ by conjugation by $`h`
({forward (full := TauCeti.absoluteGaloisGroupMap_comp)}`absoluteGaloisGroupMap_comp`), which is
invisible in cohomology.

The last section concerns Mathlib's map {name}`Field.absoluteGaloisGroup.mapOfAlgebra` for $`K` and
$`L` itself, along a $`K`-embedding of algebraic closures. When $`L/K` is purely inseparable, that
embedding is onto, because $`L^{alg}` is algebraic over $`K` and $`K^{alg}` is algebraically closed,
and every automorphism of $`L^{alg}` over $`K` fixes $`L`, because $`L` has a single $`K`-embedding
into $`L^{alg}`. So the map of absolute Galois groups is bijective, and it is an isomorphism of
topological groups $`G_L \simeq_{t*} G_K`: a purely inseparable extension does not change the
absolute Galois group. In particular an isomorphism of fields $`e \colon K \simeq_{+*} L` induces an
isomorphism $`G_L \simeq_{t*} G_K`, through which statements about absolute Galois groups transport
between isomorphic fields.

## Main definitions

* {forward}`TauCeti.absoluteGaloisGroupMap` of τ: the continuous homomorphism from $`G_L` to $`G_K`
  along $`\tau`.
* {forward}`TauCeti.compSeparableClosure` of τ and τ': the composite $`K^s \to L^s \to M^s` of
  embeddings of separable closures in a tower $`K \to L \to M`.
* {forward}`TauCeti.absoluteGaloisGroupMapOfAlgebraEquiv` of K and L: for a purely inseparable
  extension $`L/K`, Mathlib's map {name}`Field.absoluteGaloisGroup.mapOfAlgebra` for $`K` and $`L`
  as an isomorphism $`G_L \simeq_{t*} G_K`.
* {forward}`TauCeti.absoluteGaloisGroupMapEquiv` of e: for an isomorphism of fields
  $`e \colon K \simeq_{+*} L`, Mathlib's map {name}`Field.absoluteGaloisGroup.map` of e as an
  isomorphism $`G_L \simeq_{t*} G_K`.

## Main results

* {forward}`TauCeti.absoluteGaloisGroupMap_commutes`:
  $`\tau(\operatorname{absoluteGaloisGroupMap}(\tau, g, x)) = g(\tau(x))`.
* {forward}`IntermediateField.fixingSubgroup_le_comap_absoluteGaloisGroupMap`: if $`\tau` maps $`E`
  into $`F`, automorphisms fixing $`F` pull back to automorphisms fixing $`E`.
* {forward}`TauCeti.absoluteGaloisGroupMap_comp`: changing $`\tau` by an automorphism $`h` of $`K^s`
  conjugates the map by $`h`, so a character of $`G_K` takes the same values along every $`\tau`
  ({forward}`AddMonoidHom.map_ofMul_absoluteGaloisGroupMap_eq`).
* {forward}`TauCeti.absoluteGaloisGroupMap_absoluteGaloisGroupMap`: the maps are compatible with
  composition of extensions, and {forward}`TauCeti.absoluteGaloisGroupMap_compSeparableClosure` for
  the composite embedding.
* {forward}`TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes`: Mathlib's map
  {name}`Field.absoluteGaloisGroup.mapOfAlgebra` for K and L, applied to g, is intertwined with $`g`
  by the embedding of algebraic closures.
* {forward}`TauCeti.algebraMap_algebraicClosure_bijective`: that embedding is bijective when $`L` is
  algebraic over $`K`.
* {forward}`TauCeti.bijective_absoluteGaloisGroup_mapOfAlgebra`: the map is bijective along a purely
  inseparable extension, and {forward}`TauCeti.bijective_absoluteGaloisGroup_map` along an
  isomorphism of fields.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- *The map of absolute Galois groups along an extension $`L/K`*, given a {lean}`K`-embedding
$`\tau \colon K^s \to L^s` of separable closures: an automorphism $`g` of $`L^s` over {lean}`L` is
in particular an automorphism over {lean}`K`, and it restricts along {lean}`τ` to the automorphism
of the normal extension $`K^s/K` intertwined with $`g` by {lean}`τ`
({forward}`absoluteGaloisGroupMap_commutes`). It is continuous for the Krull topologies: an
automorphism of $`L^s` fixing the finite extension of {lean}`L` generated by the image of a finite
subextension $`F` of $`K^s/K` is sent to one fixing $`F`. -/
def absoluteGaloisGroupMap (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K where
  toMonoidHom := τ.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)
  continuous_toFun := by
    classical
    refine continuous_of_continuousAt_one (τ.restrictNormalHom.comp
      (AlgEquiv.restrictScalarsHom K)) ?_
    rw [ContinuousAt, map_one]
    refine ((galGroupBasis L (SeparableClosure L)).nhds_one_hasBasis.tendsto_iff
      (galGroupBasis K (SeparableClosure K)).nhds_one_hasBasis).mpr ?_
    rintro _ ⟨_, ⟨F, hF : FiniteDimensional _ _, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨adjoin L (F.map τ), ?_, rfl⟩, rfl⟩, fun g hg x ↦ ?_⟩
    · -- The image of a finitely generated extension generates a finite extension of `L`.
      suffices Algebra.EssFiniteType L (adjoin L (F.map τ : Set (SeparableClosure L))) from
        Algebra.finite_of_essFiniteType_of_isAlgebraic
      replace hF : Algebra.EssFiniteType K F := inferInstance
      rw [essFiniteType_iff] at hF ⊢
      obtain ⟨s, rfl⟩ := hF
      refine ⟨s.image τ, ?_⟩
      rw [adjoin_map, adjoin_adjoin_right, Finset.coe_image]
    · exact τ.injective <| (τ.restrictNormalHom_commutes _ x).trans <|
        hg ⟨τ x, subset_adjoin _ _ ⟨_, x.property, rfl⟩⟩

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- {lean}`absoluteGaloisGroupMap τ g` is intertwined with {lean}`g` by {lean}`τ`. -/
@[simp]
theorem absoluteGaloisGroupMap_commutes (g : AbsoluteGaloisGroup L) (x : SeparableClosure K) :
    τ (absoluteGaloisGroupMap τ g x) = g (τ x) :=
  τ.restrictNormalHom_commutes _ x

/-- If an embedding of separable closures maps {lean}`E` into {lean}`F`, then fixing {lean}`F`
implies fixing {lean}`E` after pullback along the induced map of absolute Galois groups. -/
theorem _root_.IntermediateField.fixingSubgroup_le_comap_absoluteGaloisGroupMap
    (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField L (SeparableClosure L))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (hτ : Set.MapsTo τ E F) :
    F.fixingSubgroup ≤ E.fixingSubgroup.comap
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K) := by
  intro g hg
  rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact τ.injective <| (absoluteGaloisGroupMap_commutes τ g x).trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (hτ hx))

/-- {lean}`absoluteGaloisGroupMap τ g` is the unique automorphism of $`K^s` intertwined with
{lean}`g` by {lean}`τ`. -/
theorem absoluteGaloisGroupMap_eq_iff {g : AbsoluteGaloisGroup L} {h : AbsoluteGaloisGroup K} :
    absoluteGaloisGroupMap τ g = h ↔ ∀ x, g (τ x) = τ (h x) :=
  τ.restrictNormalHom_eq_iff

/-- *Changing the embedding conjugates the map*: precomposing {lean}`τ` with an automorphism
{lean}`h` of $`K^s` over {lean}`K` replaces {lean}`absoluteGaloisGroupMap τ g` by its conjugate
{lean}`h⁻¹ * _ * h`. -/
theorem absoluteGaloisGroupMap_comp (h : AbsoluteGaloisGroup K) (g : AbsoluteGaloisGroup L) :
    absoluteGaloisGroupMap (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) g =
      h⁻¹ * absoluteGaloisGroupMap τ g * h :=
  τ.restrictNormalHom_comp h _

/-- *A character does not see the choice of embedding*: a homomorphism from $`G_K` to a
commutative group, written additively, takes the same value on the images of $`g \in G_L` along any
two embeddings $`\tau, \tau' \colon K^s \to L^s`, because the two maps differ by conjugation. -/
theorem _root_.AddMonoidHom.map_ofMul_absoluteGaloisGroupMap_eq {A : Type*} [AddCommGroup A]
    (f : Additive (AbsoluteGaloisGroup K) →+ A) (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L)
    (g : AbsoluteGaloisGroup L) :
    f (.ofMul (absoluteGaloisGroupMap τ' g)) = f (.ofMul (absoluteGaloisGroupMap τ g)) := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  simp only [absoluteGaloisGroupMap_comp, ofMul_mul, ofMul_inv, map_add, map_neg]
  abel

/-- *The maps are compatible with composition of extensions* $`K \to L \to M`: if
$`\tau'' : K^s \to M^s` is the composite of $`\tau : K^s \to L^s` and $`\tau' : L^s \to M^s`, the
map $`G_M \to G_K` along {lean}`τ''` is the composite of the maps $`G_M \to G_L \to G_K`. -/
theorem absoluteGaloisGroupMap_absoluteGaloisGroupMap {M : Type*} [Field M] [Algebra K M]
    [Algebra L M] (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)
    (τ'' : SeparableClosure K →ₐ[K] SeparableClosure M) (hτ : ∀ x, τ'' x = τ' (τ x))
    (g : AbsoluteGaloisGroup M) :
    absoluteGaloisGroupMap τ (absoluteGaloisGroupMap τ' g) = absoluteGaloisGroupMap τ'' g := by
  refine ((absoluteGaloisGroupMap_eq_iff τ'').2 fun x ↦ ?_).symm
  rw [hτ, hτ, absoluteGaloisGroupMap_commutes, absoluteGaloisGroupMap_commutes]

section Tower

variable {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)

/-- *The composite embedding $`K^s \to L^s \to M^s`* of separable closures in a tower
$`K \to L \to M`: $`\tau' \colon L^s \to M^s`, an $`L`-algebra map, is in particular
{lean}`K`-linear, so it composes with $`\tau \colon K^s \to L^s`. -/
def compSeparableClosure : SeparableClosure K →ₐ[K] SeparableClosure M :=
  have : IsScalarTower K L (SeparableClosure M) := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K M (SeparableClosure M),
      IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply L M]
  (τ'.restrictScalars K).comp τ

/-- {lean}`compSeparableClosure τ τ'` applies {lean}`τ` and then {lean}`τ'`. -/
@[simp]
theorem compSeparableClosure_apply (x : SeparableClosure K) :
    compSeparableClosure τ τ' x = τ' (τ x) := by
  rfl

/-- The map $`G_M \to G_K` along {lean}`compSeparableClosure τ τ'` is the composite of the maps
$`G_M \to G_L \to G_K` along {lean}`τ'` and {lean}`τ`. -/
theorem absoluteGaloisGroupMap_compSeparableClosure (g : AbsoluteGaloisGroup M) :
    absoluteGaloisGroupMap (compSeparableClosure τ τ') g =
      absoluteGaloisGroupMap τ (absoluteGaloisGroupMap τ' g) :=
  (absoluteGaloisGroupMap_absoluteGaloisGroupMap τ τ' _ (compSeparableClosure_apply τ τ') g).symm

end Tower

/-! ### Mathlib's map along algebraic closures -/

section MapOfAlgebra

variable (K L) [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- {lean}`Field.absoluteGaloisGroup.mapOfAlgebra K L g` is intertwined with {lean}`g` by the
embedding of algebraic closures $`K^{alg} \to L^{alg}`.

The coercions to functions carry their type arguments explicitly because
{name}`Field.absoluteGaloisGroup` is a plain definition. -/
theorem absoluteGaloisGroup_mapOfAlgebra_commutes (g : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
        (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
          (Field.absoluteGaloisGroup.mapOfAlgebra K L g) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x) :=
  AlgEquiv.restrictNormal_commutes _ _ x

/-- *The embedding $`K^{alg} \to L^{alg}` is bijective when {lean}`L` is algebraic over {lean}`K`*:
then $`L^{alg}` is algebraic over {lean}`K`, hence over the algebraically closed field $`K^{alg}`.
-/
theorem algebraMap_algebraicClosure_bijective [Algebra.IsAlgebraic K L] :
    Function.Bijective (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)) := by
  have : Algebra.IsIntegral K (AlgebraicClosure L) := Algebra.IsIntegral.trans L
  have : Algebra.IsIntegral (AlgebraicClosure K) (AlgebraicClosure L) :=
    Algebra.IsIntegral.tower_top K
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- *Along a purely inseparable extension the map of absolute Galois groups is bijective*: for
$`L/K` purely inseparable, {lean}`Field.absoluteGaloisGroup.mapOfAlgebra K L`, from $`G_L` to
$`G_K`, is a bijection, so a purely inseparable extension does not change the absolute Galois group.
-/
theorem bijective_absoluteGaloisGroup_mapOfAlgebra [IsPurelyInseparable K L] :
    Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra K L) := by
  let φ := algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
  have hφ : Function.Bijective φ := algebraMap_algebraicClosure_bijective K L
  refine ⟨fun g₁ g₂ hg ↦ AlgEquiv.ext fun y ↦ ?_, fun τ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hφ.2 y
    rw [← absoluteGaloisGroup_mapOfAlgebra_commutes, ← absoluteGaloisGroup_mapOfAlgebra_commutes,
      hg]
  · -- `φ` is an isomorphism over `K`, and conjugating `τ` by it gives the preimage of `τ`.
    let E : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
      AlgEquiv.ofBijective (IsScalarTower.toAlgHom K _ _) hφ
    let e : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L :=
      E.symm.trans ((τ : Gal(AlgebraicClosure K/K)).trans E)
    -- `e` is `L`-linear: composed with `L → Lᵃˡᵍ` it is a `K`-algebra map from the purely
    -- inseparable `L` to `Lᵃˡᵍ`, and there is only one.
    have he : (e : AlgebraicClosure L →ₐ[K] AlgebraicClosure L).comp
        (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) =
        IsScalarTower.toAlgHom K L (AlgebraicClosure L) :=
      Subsingleton.elim _ _
    let g : Field.absoluteGaloisGroup L :=
      AlgEquiv.ofCommutes (e := e) fun l ↦ DFunLike.congr_fun he l
    refine ⟨g, AlgEquiv.ext fun x ↦ hφ.1 ?_⟩
    rw [absoluteGaloisGroup_mapOfAlgebra_commutes]
    -- By construction `g (φ x)` is `E (τ (E.symm (E x)))`, and `E` is `φ`.
    exact congrArg E ((τ : Gal(AlgebraicClosure K/K)).congr_arg (E.symm_apply_apply x))

/-- *A purely inseparable extension does not change the absolute Galois group*: for $`L/K` purely
inseparable, Mathlib's continuous map {lean}`Field.absoluteGaloisGroup.mapOfAlgebra K L`, from
$`G_L` to $`G_K`, is bijective ({name}`bijective_absoluteGaloisGroup_mapOfAlgebra`), hence a
homeomorphism, as $`G_L` is compact and $`G_K` is Hausdorff. -/
def absoluteGaloisGroupMapOfAlgebraEquiv [IsPurelyInseparable K L] :
    Field.absoluteGaloisGroup L ≃ₜ* Field.absoluteGaloisGroup K where
  toMulEquiv := MulEquiv.ofBijective (Field.absoluteGaloisGroup.mapOfAlgebra K L)
    (bijective_absoluteGaloisGroup_mapOfAlgebra K L)
  continuous_toFun := (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (MulEquiv.ofBijective (Field.absoluteGaloisGroup.mapOfAlgebra K L)
      (bijective_absoluteGaloisGroup_mapOfAlgebra K L)).toEquiv)
    (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous

/-- {lean}`absoluteGaloisGroupMapOfAlgebraEquiv K L` is Mathlib's map
{lean}`Field.absoluteGaloisGroup.mapOfAlgebra K L`. -/
@[simp]
theorem absoluteGaloisGroupMapOfAlgebraEquiv_apply [IsPurelyInseparable K L]
    (g : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupMapOfAlgebraEquiv K L g = Field.absoluteGaloisGroup.mapOfAlgebra K L g :=
  (rfl)

end MapOfAlgebra

omit [Algebra K L] in
/-- *Along a bijective ring homomorphism the map of absolute Galois groups is bijective*, for any
choice of embedding of algebraic closures made by {name}`Field.absoluteGaloisGroup.map`: a bijective
{lean}`f` makes {lean}`L` a purely inseparable extension of {lean}`K`. -/
theorem bijective_absoluteGaloisGroup_map {f : K →+* L} (hf : Function.Bijective f) :
    Function.Bijective (Field.absoluteGaloisGroup.map f) :=
  letI := f.toAlgebra
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  haveI : IsPurelyInseparable K L :=
    (AlgEquiv.ofBijective (Algebra.ofId K L) hf).isPurelyInseparable
  bijective_absoluteGaloisGroup_mapOfAlgebra K L

omit [Algebra K L] in
/-- *The isomorphism of absolute Galois groups induced by an isomorphism of fields*
{lean}`e : K ≃+* L`: Mathlib's continuous map {name}`Field.absoluteGaloisGroup.map` of e, from
$`G_L` to $`G_K`,, which is bijective ({name}`bijective_absoluteGaloisGroup_map`) and hence a
homeomorphism, as $`G_L` is compact and $`G_K` is Hausdorff. It is
{name}`absoluteGaloisGroupMapOfAlgebraEquiv` for the purely inseparable extension $`L/K` defined by
{lean}`e`. Like {name}`Field.absoluteGaloisGroup.map`, it goes from $`G_L` to $`G_K`, and it depends
on the embedding of algebraic closures over {lean}`e` chosen by
{name}`Field.absoluteGaloisGroup.map`. -/
def absoluteGaloisGroupMapEquiv (e : K ≃+* L) :
    Field.absoluteGaloisGroup L ≃ₜ* Field.absoluteGaloisGroup K :=
  letI := e.toRingHom.toAlgebra
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  haveI : IsPurelyInseparable K L :=
    (AlgEquiv.ofBijective (Algebra.ofId K L) e.bijective).isPurelyInseparable
  absoluteGaloisGroupMapOfAlgebraEquiv K L

omit [Algebra K L] in
/-- {lean}`absoluteGaloisGroupMapEquiv e` is Mathlib's map {name}`Field.absoluteGaloisGroup.map` of
e. -/
@[simp]
theorem absoluteGaloisGroupMapEquiv_apply (e : K ≃+* L) (g : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupMapEquiv e g = Field.absoluteGaloisGroup.map e.toRingHom g :=
  (rfl)

end TauCeti
