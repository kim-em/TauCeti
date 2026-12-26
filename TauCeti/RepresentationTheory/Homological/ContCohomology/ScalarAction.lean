/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.EqToHom
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar actions on the continuous cohomology of a discrete module

For a topological group $`G` and a discrete $`G`-module $`M`, the cohomology $`H^n(G, M)` is
Mathlib's
$`\operatorname{continuousCohomology}(n, \operatorname{ofDiscreteModule}(\mathbb{Z}, G, M))`, an
object built from the abelian group $`M` alone. When $`M` is moreover a module over a semiring $`R`
and the action of $`G` commutes with the scalars, each $`r : R` gives a $`G`-equivariant
endomorphism $`r \cdot \cdot` of $`M`, and $`r` acts on $`H^n(G, M)` through the coefficient map of
that endomorphism. Additivity and functoriality of coefficient maps
({name}`TauCeti.ContinuousCohomology.continuousCohomologyFunctor_additive`) make this a module
structure, installed here as an instance on the $`\mathbb{Z}`-object itself. The map induced by a
compatible pair whose coefficient map commutes with the scalars is $`R`-linear for it, and so are
coefficient maps and restriction to a subgroup. At $`R = \mathbb{Z}` the action is the
$`\mathbb{Z}`-module structure of the cohomology object.

For a discrete $`X : \operatorname{TopRep}(R, G)` over a commutative ring $`R`, the cohomology
$`\operatorname{continuousCohomology}(n, X)` carries its own $`R`-module structure, and
{name}`TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntEquiv` identifies it additively with
the cohomology of the carrier {name}`TopRep.V` of $`X` as a discrete $`\mathbb{Z}`-module. That
identification is $`R`-linear for the instance of this file
({forward}`TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntLinearEquiv`), so this
identification carries one $`R`-module structure to the other.

## Main definitions

* {forward}`TauCeti.ContinuousCohomology.smulRingHom`: the action of $`R` on $`H^n(G, M)` as a ring
  homomorphism into the additive endomorphisms.
* {forward}`TauCeti.ContinuousCohomology.instModuleOfDiscreteModule`: the $`R`-module structure on
  $`\operatorname{continuousCohomology}(n, \operatorname{ofDiscreteModule}(\mathbb{Z}, G, M))`.
* {forward}`TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntLinearEquiv`: the $`R`-linear
  form of
  {name (full := TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntEquiv)}`ofDiscreteModuleRestrictScalarsIntEquiv`.

## Main results

* {forward}`TauCeti.ContinuousCohomology.smul_def`: a scalar acts as the coefficient map of
  $`r \cdot \cdot`.
* {forward}`TauCeti.ContinuousCohomology.coeffMap_smul`: the coefficient map of an $`R`-linear
  equivariant map of discrete modules is $`R`-linear.
* {forward}`TauCeti.ContinuousCohomology.coeffMap_ofDiscreteModuleSMulMap_int_apply`: at
  $`R = \mathbb{Z}`, the action is the $`\mathbb{Z}`-module structure of the cohomology object.
* {forward}`TauCeti.ContinuousCohomology.map_smul_of_hom_smul` and
  {forward}`TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_smul`: the map
  $`H^n(G, M) \longrightarrow H^n(H, N)` of a compatible pair whose coefficient map commutes with
  the scalars is $`R`-linear.
* {forward}`TauCeti.ContinuousCohomology.res_smul`: restriction to a subgroup is $`R`-linear.

## Implementation notes

The instance needs no topology on $`R`: the endomorphism $`r \cdot \cdot` of a discrete module is
continuous whatever $`R` is. A $`\operatorname{TopRep}(R, G)` structure on $`M`, which would need
{name}`ContinuousSMul` for $`R` acting on $`M`, is only used to compare with Mathlib's $`R`-linear
cohomology.

At $`R = \mathbb{Z}` the instance differs from the $`\mathbb{Z}`-module structure of the
{lean}`TopModuleCat ℤ` object
$`\operatorname{continuousCohomology}(n, \operatorname{ofDiscreteModule}(\mathbb{Z}, G, M))`: the
two agree only propositionally, by Mathlib's {name}`int_smul_eq_zsmul` or
{name}`AddCommGroup.uniqueIntModule`. The instance therefore has low priority, so that
$`\mathbb{Z}`-scalar multiplication keeps resolving to the structure of the object.
## References

The design, in which the cohomology is defined once for abelian groups and the $`R`-module structure
is supplied by instances where it exists, follows David Loeffler's advice in [#Riemann-Hypothesis >
Library design discrepancies between
RH/Mathlib/TauCeti](https://leanprover.zulipchat.com/#narrow/channel/658556-Riemann-Hypothesis/topic/Library.20design.20discrepancies.20between.20RH.2FMathlib.2FTauCeti/near/643780293).
It builds on the existing Tau Ceti files
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Additive` (additivity of
coefficient maps) and
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars` (the additive
identification
{name (full := TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntEquiv)}`ofDiscreteModuleRestrictScalarsIntEquiv`).
-/

public section

open CategoryTheory

namespace TauCeti

universe v

namespace ContinuousCohomology

open _root_.ContinuousCohomology

universe w

section Module

variable {R : Type w} [Semiring R] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [SMulCommClass G R M]

variable (R G M) in
/-- The action of the scalars on $`H^n(G, M)`: the scalar $`r` acts by the coefficient map of
$`r \cdot \cdot`, as a ring homomorphism into the additive endomorphisms. -/
noncomputable def smulRingHom (n : ℕ) :
    R →+* AddMonoid.End (continuousCohomology n (ofDiscreteModule ℤ G M)) where
  toFun r := AddMonoidHom.ofClass (coeffMap (ofDiscreteModuleSMulMap G M r) n).hom
  -- Each field reduces to a statement about a morphism of `TopModuleCat`, then closes pointwise
  -- with `AddMonoidHom.ext` and the matching evaluation lemma (`id_apply`, `comp_apply`,
  -- `hom_zero_apply`, `hom_add`). These are applied with `exact` rather than `rw`/`simp`: the
  -- goal mixes the carrier of `continuousCohomology n _` with that of its `toModuleCat`, so a
  -- rewrite produces a goal that is not type-correct at reducible transparency.
  map_one' := by
    have h : ofDiscreteModuleSMulMap G M (1 : R) = 𝟙 _ :=
      TopRep.hom_ext (DFunLike.ext _ _ fun m ↦
        (ofDiscreteModuleSMulMap_hom_apply (G := G) (M := M) 1 m).trans (one_smul R (m : M)))
    rw [h, coeffMap_id]
    exact AddMonoidHom.ext fun x ↦ ConcreteCategory.id_apply x
  map_mul' r s := by
    have h : ofDiscreteModuleSMulMap G M (r * s) =
        ofDiscreteModuleSMulMap G M s ≫ ofDiscreteModuleSMulMap G M r :=
      TopRep.hom_ext (DFunLike.ext _ _ fun m ↦ by
        have hA (t : R) (x : M) := ofDiscreteModuleSMulMap_hom_apply (G := G) (M := M) t x
        exact (hA (r * s) m).trans ((mul_smul r s (show M from m)).trans
          ((congrArg (fun x : M ↦ r • x) (hA s m).symm).trans (hA r _).symm)))
    rw [h, coeffMap_comp]
    exact AddMonoidHom.ext fun x ↦ ConcreteCategory.comp_apply
      (coeffMap (ofDiscreteModuleSMulMap G M s) n) (coeffMap (ofDiscreteModuleSMulMap G M r) n) x
  map_zero' := by
    have h : ofDiscreteModuleSMulMap G M (0 : R) = 0 :=
      TopRep.hom_ext (DFunLike.ext _ _ fun m ↦
        (ofDiscreteModuleSMulMap_hom_apply (G := G) (M := M) 0 m).trans (zero_smul R (m : M)))
    rw [h, ← continuousCohomologyFunctor_map, Functor.map_zero]
    exact AddMonoidHom.ext fun x ↦ TopModuleCat.hom_zero_apply (m := x)
  map_add' r s := by
    have h : ofDiscreteModuleSMulMap G M (r + s) =
        ofDiscreteModuleSMulMap G M r + ofDiscreteModuleSMulMap G M s :=
      TopRep.hom_ext (DFunLike.ext _ _ fun m ↦ by
        have hA (t : R) (x : M) := ofDiscreteModuleSMulMap_hom_apply (G := G) (M := M) t x
        exact (hA (r + s) m).trans ((add_smul r s (show M from m)).trans
          (congrArg₂ (· + ·) (hA r m).symm (hA s m).symm)))
    rw [h, ← continuousCohomologyFunctor_map, Functor.map_add]
    exact AddMonoidHom.ext fun x ↦ (DFunLike.congr_fun (TopModuleCat.hom_add
      (φ₁ := (continuousCohomologyFunctor ℤ G n).map (ofDiscreteModuleSMulMap G M r))
      (φ₂ := (continuousCohomologyFunctor ℤ G n).map (ofDiscreteModuleSMulMap G M s))) x).trans
      (add_apply _ _ x)

/-- *$`H^n(G, M)` is an {lean}`R`-module* when the discrete coefficient module {lean}`M` is one and
the action of {lean}`G` commutes with the scalars: $`r` acts by the coefficient map of
$`r \cdot \cdot`. -/
noncomputable instance (priority := 100) instModuleOfDiscreteModule (n : ℕ) :
    Module R (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
  Module.compHom _ (smulRingHom R G M n)

/-- A scalar acts on $`H^n(G, M)` as the coefficient map of $`r \cdot \cdot`. -/
theorem smul_def (n : ℕ) (r : R) (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    r • x = coeffMap (ofDiscreteModuleSMulMap G M r) n x :=
  (rfl)

end Module

section Int

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type v}
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- At $`R = \mathbb{Z}` the action of {name}`instModuleOfDiscreteModule` is the
$`\mathbb{Z}`-module structure of the cohomology object: the coefficient map of multiplication by an
integer {lean}`k` on {lean}`M` is multiplication by {lean}`k` on $`H^n(G, M)`. -/
@[simp]
theorem coeffMap_ofDiscreteModuleSMulMap_int_apply (k : ℤ) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    coeffMap (ofDiscreteModuleSMulMap G M k) n x = k • x :=
  -- `smulRingHom ℤ G M n` is a ring homomorphism out of `ℤ`, hence the cast.
  (DFunLike.congr_fun (eq_intCast (smulRingHom ℤ G M n) k) x).trans
    (AddMonoid.End.intCast_apply k x)

end Int

section Map

variable {R : Type w} [Semiring R] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [SMulCommClass G R M]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : Type v} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N] [SMulCommClass H R N]

/-- *Maps of compatible pairs are {lean}`R`-linear.* For a continuous homomorphism
{lean}`φ : H →ₜ* G` and a compatible coefficient morphism {lean}`f` from {lean}`M` to {lean}`N` that
commutes with the scalars of {lean}`R`, the induced map $`H^n(G, M) \longrightarrow H^n(H, N)`
commutes with the actions of {lean}`R`. -/
theorem map_smul_of_hom_smul (φ : H →ₜ* G)
    (f : TopRep.res (φ : H →* G) (ofDiscreteModule ℤ G M) ⟶ ofDiscreteModule ℤ H N)
    -- `show N`: the value `f.hom m` lies in the carrier of `ofDiscreteModule ℤ H N`, which is `N`
    -- by definition but on which instance search finds no action of `R`.
    (hf : ∀ (r : R) (m : M), f.hom (r • m) = r • (show N from f.hom m)) (n : ℕ) (r : R)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    resMap φ f n (r • x) = r • resMap φ f n x := by
  -- The scalars act by coefficient maps, and `resMap φ f n` is natural in the coefficients.
  rw [smul_def, smul_def, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    map_comp_coeffMap φ f f (ofDiscreteModuleSMulMap G M r) (ofDiscreteModuleSMulMap H N r)
      (TopRep.hom_ext (DFunLike.ext _ _ fun m ↦
        (congrArg f.hom (ofDiscreteModuleSMulMap_hom_apply (G := G) r (show M from m))).trans
          ((hf r m).trans (ofDiscreteModuleSMulMap_hom_apply (G := H) r _).symm))) n]

/-- The map of the compatible pair $`\operatorname{ofDiscreteModulePair}(\varphi, f, hf)` of an
{lean}`R`-linear {lean}`f : M →ₗ[R] N` is {lean}`R`-linear. -/
theorem map_ofDiscreteModulePair_smul (φ : H →ₜ* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (n : ℕ) (r : R)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    resMap φ (ofDiscreteModulePair (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf) n (r • x) =
      r • resMap φ (ofDiscreteModulePair (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf) n x :=
  map_smul_of_hom_smul φ _ (fun r m ↦
    (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf (r • m)).trans
      ((f.map_smul r m).trans (congrArg (r • ·)
        (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf m).symm)))
    n r x

/-- *Coefficient maps are {lean}`R`-linear.* The coefficient map of a {lean}`G`-equivariant
{lean}`R`-linear map of discrete modules commutes with the scalars. -/
theorem coeffMap_smul {N : Type v} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [SMulCommClass G R N] (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (n : ℕ) (r : R)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap hf) n (r • x) =
      r • coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap hf) n x := by
  -- The coefficient map is the map of the compatible pair of `𝟙 G` and `f`.
  have hpair : ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G)
      f.toAddMonoidHom.toIntLinearMap hf = ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap hf :=
    ofDiscreteModulePair_id _ hf
  rw [coeffMap_def, ← hpair]
  exact map_ofDiscreteModulePair_smul (ContinuousMonoidHom.id G) f hf n r x

/-- *Restriction is {lean}`R`-linear.* Restriction $`H^n(G, M) \longrightarrow H^n(S, M)` to a
subgroup {lean}`S` commutes with the actions of {lean}`R`; its target is $`H^n(S, M)` by
{name}`TauCeti.res_ofDiscreteModule`. -/
theorem res_smul (S : Subgroup G) (n : ℕ) (r : R)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    res S (ofDiscreteModule ℤ G M) n (r • x) =
      -- `show`: the target of `res` is the cohomology of `TopRep.res S.subtype _`, which is
      -- that of `ofDiscreteModule ℤ S M` by definition (`res_ofDiscreteModule`); only the
      -- latter carries the action of `R` by instance search.
      r • (show continuousCohomology n (ofDiscreteModule ℤ S M) from
        res S (ofDiscreteModule ℤ G M) n x) := by
  -- Restriction is the map of the compatible pair of `S ↪ G` and the identity of `M`.
  have hpair : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype S : S →* G)
      (LinearMap.id : M →ₗ[R] M).toAddMonoidHom.toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res (S.subtype : S →* G) (ofDiscreteModule ℤ G M)) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [res_def, ← hpair]
  exact map_ofDiscreteModulePair_smul (ContinuousMonoidHom.subgroupSubtype S) LinearMap.id
    (fun _ _ ↦ rfl) n r x

end Map

end ContinuousCohomology

namespace ContCohomology

universe w

open TopRep _root_.ContinuousCohomology TauCeti.ContinuousCohomology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {R : Type w} [CommRing R] [TopologicalSpace R] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep.{v} R G) [DiscreteTopology X.V] (n : ℕ)

/-- *The comparison of a discrete representation with its carrier is {lean}`R`-linear.* For a
discrete {lean}`X : TopRep R G` over a commutative ring,
{name}`ofDiscreteModuleRestrictScalarsIntEquiv` carries the action of {lean}`R` on the cohomology of
the carrier ({name}`instModuleOfDiscreteModule`) to the action of {lean}`R` on
{lean}`continuousCohomology n X`. -/
theorem ofDiscreteModuleRestrictScalarsIntEquiv_smul (r : R)
    (a : continuousCohomology n (ofDiscreteModule ℤ G X.V)) :
    ofDiscreteModuleRestrictScalarsIntEquiv X n (r • a) =
      r • ofDiscreteModuleRestrictScalarsIntEquiv X n a := by
  -- Transport along an equality of coefficient objects carries the coefficient map of an
  -- endomorphism to that of the transported endomorphism.
  have hsq : ∀ {B : TopRep ℤ G} (h : ofDiscreteModule ℤ G X.V = B) (f : B ⟶ B),
      ofDiscreteModuleSMulMap G X.V r ≫ eqToHom h = eqToHom h ≫ f →
      eqToHom (congrArg (continuousCohomology n) h)
          (coeffMap (ofDiscreteModuleSMulMap G X.V r) n a) =
        coeffMap f n (eqToHom (congrArg (continuousCohomology n) h) a) := by
    rintro B rfl f hf
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
    rw [hf]
    simp only [eqToHom_refl, ConcreteCategory.id_apply]
  -- The transported endomorphism of `r • ·` is the underlying additive map of `r • 𝟙 X`.
  have hX := ofDiscreteModule_eq_restrictScalarsInt_obj X
  have hf : ofDiscreteModuleSMulMap G X.V r ≫ eqToHom hX =
      eqToHom hX ≫ restrictScalarsInt.map (r • 𝟙 X) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopRep.eqToHom_hom_apply,
      TopRep.eqToHom_hom_apply]
    refine (cast_eq _ _).trans
      ((ofDiscreteModuleSMulMap_hom_apply (G := G) (M := X.V) r x).trans ?_)
    refine Eq.symm ((restrictScalarsInt_map_hom_apply (r • 𝟙 X) _).trans ?_)
    refine (DFunLike.congr_fun (TopRep.hom_smul r (𝟙 X)) _).trans
      ((smul_apply (𝟙 X : X ⟶ X).hom r _).trans
        (congrArg (r • ·) ((TopRep.id_apply X _).trans (cast_eq _ _))))
  rw [ofDiscreteModuleRestrictScalarsIntEquiv_apply,
    ofDiscreteModuleRestrictScalarsIntEquiv_apply, smul_def, hsq _ _ hf,
    restrictScalarsIntEquiv_apply, restrictScalarsIntEquiv_apply,
    ← ConcreteCategory.comp_apply, coeffMap_comp_restrictScalarsIntIso_hom,
    ConcreteCategory.comp_apply]
  rw [coeffMap_smul_id]
  -- the two sides live in the carriers of `restrictScalarsInt.obj (continuousCohomology n X)` and
  -- `continuousCohomology n X`, which agree only up to unfolding, so `rw` cannot see through
  exact (TopModuleCat.restrictScalarsInt_map_apply (r • 𝟙 (continuousCohomology n X)) _).trans
    ((DFunLike.congr_fun (TopModuleCat.hom_smul r (𝟙 _)) _).trans
      ((smul_apply (TopModuleCat.Hom.hom (𝟙 (continuousCohomology n X))) r _).trans
        (congrArg (r • ·) (ConcreteCategory.id_apply _))))

/-- {name}`ofDiscreteModuleRestrictScalarsIntEquiv` as an {lean}`R`-linear equivalence, for the
action {name}`instModuleOfDiscreteModule` of {lean}`R` on the cohomology of the carrier. -/
noncomputable def ofDiscreteModuleRestrictScalarsIntLinearEquiv :
    continuousCohomology n (ofDiscreteModule ℤ G X.V) ≃ₗ[R] continuousCohomology n X :=
  { ofDiscreteModuleRestrictScalarsIntEquiv X n with
    map_smul' := ofDiscreteModuleRestrictScalarsIntEquiv_smul X n }

/-- {name}`ofDiscreteModuleRestrictScalarsIntLinearEquiv` acts as
{name}`ofDiscreteModuleRestrictScalarsIntEquiv`. -/
@[simp]
theorem ofDiscreteModuleRestrictScalarsIntLinearEquiv_apply
    (a : continuousCohomology n (ofDiscreteModule ℤ G X.V)) :
    ofDiscreteModuleRestrictScalarsIntLinearEquiv X n a =
      ofDiscreteModuleRestrictScalarsIntEquiv X n a :=
  (rfl)

/-- The underlying additive equivalence of {name}`ofDiscreteModuleRestrictScalarsIntLinearEquiv` is
{name}`ofDiscreteModuleRestrictScalarsIntEquiv`. -/
@[simp]
theorem ofDiscreteModuleRestrictScalarsIntLinearEquiv_toAddEquiv :
    (ofDiscreteModuleRestrictScalarsIntLinearEquiv X n).toAddEquiv =
      ofDiscreteModuleRestrictScalarsIntEquiv X n :=
  (rfl)

end ContCohomology

end TauCeti
