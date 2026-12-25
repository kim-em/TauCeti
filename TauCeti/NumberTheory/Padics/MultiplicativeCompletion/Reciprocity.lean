/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ClassModule
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.ProfiniteCompletion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.RepresentationTheory.Rep.Iso
import scripts.DocRoles

set_option doc.verso true

/-!
# Local reciprocity for the multiplicative p-adic completion

Let $`L/K` be a finite extension, $`L` a nonarchimedean local field of characteristic zero, and let
$`V \le G_K` be the open subgroup fixing the copy $`\iota(L)` of $`L` in a separable closure of
$`K`. Local reciprocity identifies the multiplicative $`p`-adic completion
$`A(L) = \lim_m L^x/(L^x)^{p^m}` with $`V^{\mathrm{ab}}(p)`, the maximal pro-$`p` quotient of the
topological abelianization of $`V \simeq G_L`. The construction identifies $`A(L)` with the maximal
pro-$`p` quotient of the profinite completion of $`L^x`, applies the profinite-completion form of
local reciprocity
{name (full := TauCeti.ClassFieldTheory.profiniteCompletionArtinEquiv)}`ClassFieldTheory.profiniteCompletionArtinEquiv`,
and transports the result along $`G_L \simeq V`.

When $`L/K` is normal, $`G_K / V \simeq \operatorname{Gal}(L/K)` acts on both sides, and the
identification is equivariant. This is what lets statements about the class module
$`V^{\mathrm{ab}}(p)` of the pair $`V \trianglelefteq G_K` be read as statements about the
$`\operatorname{Gal}(L/K)`-module $`A(L)`. Equivariance reduces, by density of $`L^x` in $`A(L)`, to
the naturality of the Artin map under the field automorphisms of $`L`
({name (full := TauCeti.ClassFieldTheory.artinMap_congr)}`ClassFieldTheory.artinMap_congr`).

Second cohomology with this conjugation action is identified with second cohomology of the
completed-units representation by
{forward (full := TauCeti.explicitH2EquivPadicCompletionUnits)}`explicitH2EquivPadicCompletionUnits`;
its cocycle formula retains the reciprocity coordinates when comparing coefficient maps.

## Main declarations

* {forward}`TauCeti.padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP`: the isomorphism
  $`A(L) \simeq_{\mathrm{t}*} G_L^{\mathrm{ab}}(p)` of topological groups, for Mathlib's absolute
  Galois group of $`L`.
* {forward}`TauCeti.padicCompletionUnitsEquivAbelianizationProP`: the isomorphism
  $`A(L) \simeq_{\mathrm{t}*} V^{\mathrm{ab}}(p)` of topological groups.
* {forward}`TauCeti.padicCompletionUnitsEquivAbelianizationProP_smul`: for normal $`L/K`, it is
  equivariant for $`\operatorname{Gal}(L/K) \simeq G_K / V`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., proof of
  (7.4.1).
-/

public section

noncomputable section

namespace TauCeti

open ClassFieldTheory

variable (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L] [Algebra K L]

/-! ### Conjugating by an element of $`G_K` -/

section Conj

variable [CharZero L]

/-- The automorphism $`s^{-1} \circ g \circ s` of $`L^s`, where $`s : L^s \simeq K^s` is the
identification of separable closures attached to {lean}`ι` and $`g \in G_K`, read on
{lean}`AlgebraicClosure L`, which is $`L^s` in characteristic zero. When $`L/K` is normal, it
extends the restriction {name}`AlgHom.restrictNormalHom` of {lean}`g` along {lean}`ι`
({forward}`TauCeti.conjAlgebraicClosure_algebraMap`). -/
private def conjAlgebraicClosure (ι : L →ₐ[K] SeparableClosure K) (g : AbsoluteGaloisGroup K) :
    AlgebraicClosure L ≃+* AlgebraicClosure L :=
  let a : SeparableClosure L ≃+* AlgebraicClosure L :=
    .ofBijective (algebraMap (SeparableClosure L) (AlgebraicClosure L))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  let s := separableClosureRingEquiv K L ι
  (a.symm.trans ((s.trans g.toRingEquiv).trans s.symm)).trans a

private theorem conjAlgebraicClosure_coe (ι : L →ₐ[K] SeparableClosure K)
    (g : AbsoluteGaloisGroup K) (w : SeparableClosure L) :
    conjAlgebraicClosure K L ι g w =
      ((separableClosureRingEquiv K L ι).symm (g (separableClosureRingEquiv K L ι w)) :
        AlgebraicClosure L) := by
  have ha (v : SeparableClosure L) : RingEquiv.ofBijective
      (algebraMap (SeparableClosure L) (AlgebraicClosure L))
      IsAlgClosed.algebraMap_bijective_of_isIntegral v = v := (rfl)
  simp only [conjAlgebraicClosure, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
  rw [← ha w, RingEquiv.symm_apply_apply, ha]

variable [Normal K L]

private theorem conjAlgebraicClosure_algebraMap (ι : L →ₐ[K] SeparableClosure K)
    (g : AbsoluteGaloisGroup K) (c : L) :
    conjAlgebraicClosure K L ι g (algebraMap L (AlgebraicClosure L) c) =
      algebraMap L (AlgebraicClosure L) (ι.restrictNormalHom g c) := by
  have hc (c : L) : algebraMap L (AlgebraicClosure L) c =
      (algebraMap L (SeparableClosure L) c : AlgebraicClosure L) :=
    IsScalarTower.algebraMap_apply L (SeparableClosure L) (AlgebraicClosure L) c
  rw [hc, conjAlgebraicClosure_coe, separableClosureRingEquiv_algebraMap,
    ← AlgHom.restrictNormalHom_commutes, separableClosureRingEquiv_symm_apply_eq_algebraMap, hc]

variable [FiniteDimensional K L] in
/-- If $`\sigma' \in G_L` is the conjugate of $`\sigma \in G_L` by
{lean}`conjAlgebraicClosure K L ι g`, then their images in
$`V = \operatorname{galoisSubgroup}(K, L, \iota)` are conjugate by {lean}`g`. -/
private theorem galoisSubgroupEquiv_eq_conjNormal (ι : L →ₐ[K] SeparableClosure K)
    (g : AbsoluteGaloisGroup K) (σ σ' : Field.absoluteGaloisGroup L)
    (h : ∀ y, conjAlgebraicClosure K L ι g (σ.toRingEquiv y) =
      σ'.toRingEquiv (conjAlgebraicClosure K L ι g y)) :
    galoisSubgroupEquiv K L ι (absoluteGaloisGroupRestrictEquiv L σ') =
      MulAut.conjNormal g (galoisSubgroupEquiv K L ι (absoluteGaloisGroupRestrictEquiv L σ)) := by
  set s := separableClosureRingEquiv K L ι
  -- On `Lˢ`, the restriction of `σ'` is `s⁻¹ ∘ g ∘ s ∘ σ ∘ s⁻¹ ∘ g⁻¹ ∘ s`.
  have hσ' (w : SeparableClosure L) : absoluteGaloisGroupRestrictEquiv L σ' (s.symm (g (s w))) =
      s.symm (g (s (absoluteGaloisGroupRestrictEquiv L σ w))) := by
    refine Subtype.ext ((coe_absoluteGaloisGroupRestrictEquiv_apply L σ' _).trans ?_)
    rw [← conjAlgebraicClosure_coe, ← conjAlgebraicClosure_coe]
    exact (h w).symm.trans (congrArg _ (coe_absoluteGaloisGroupRestrictEquiv_apply L σ w).symm)
  refine Subtype.ext <| AlgEquiv.ext fun y ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, g (s w) = y := ⟨s.symm (g⁻¹ y), by simp⟩
  rw [← s.apply_symm_apply (g (s w)), galoisSubgroupEquiv_apply_separableClosureRingEquiv, hσ',
    s.apply_symm_apply, s.apply_symm_apply, ← galoisSubgroupEquiv_apply_separableClosureRingEquiv]
  simp [s, MulAut.conjNormal_apply]

end Conj

/-! ### The reciprocity isomorphism -/

variable [FiniteDimensional K L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L]

/-- *Local reciprocity for $`A(L)`, absolute form.* The multiplicative {lean}`p`-adic completion
$`A(L)` is the maximal pro-{lean}`p` quotient of the abelianized absolute Galois group
$`G_L^{\mathrm{ab}}` of {lean}`L`: it is the maximal pro-{lean}`p` quotient of the profinite
completion of $`L^x`, which local reciprocity identifies with $`G_L^{\mathrm{ab}}`
({name}`ClassFieldTheory.profiniteCompletionArtinEquiv`).
-/
def padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP :
    ↑(padicCompletionUnits p L) ≃ₜ*
      maximalProPQuotient p (Field.absoluteGaloisGroupAbelianization L) :=
  (maximalProPQuotientProfiniteCompletionEquivPadicCompletionUnits p L).symm.trans
    (maximalProPQuotient.congr (profiniteCompletionArtinEquiv L))

/-- The absolute form of local reciprocity for $`A(L)` sends the class of a unit to the class of
its absolute Artin symbol. -/
@[simp]
theorem padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP_of (x : Lˣ) :
    padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP p L
        (padicCompletionUnitsOf p L x) =
      (artinMap L x : maximalProPQuotient p (Field.absoluteGaloisGroupAbelianization L)) := by
  simp [padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP]

/-- The identification $`G_L^{\mathrm{ab}} \simeq_{\mathrm{t}*} V^{\mathrm{ab}}` of topological
abelianizations, where $`V \le G_K` is the subgroup fixing $`\iota(L)`, induced by
{lean}`absoluteGaloisGroupRestrictEquiv L` and {lean}`galoisSubgroupEquiv K L ι`. -/
private def absoluteGaloisGroupAbelianizationEquiv (ι : L →ₐ[K] SeparableClosure K) :
    Field.absoluteGaloisGroupAbelianization L ≃ₜ*
      TopologicalAbelianization (galoisSubgroup K L ι).toSubgroup :=
  ((absoluteGaloisGroupRestrictEquiv L).trans
    (galoisSubgroupEquiv K L ι)).topologicalAbelianizationCongr

/-- *Local reciprocity for $`A(L)`.* If $`V \le G_K` is the subgroup fixing the image of a finite
extension $`L/K` under $`\iota`, a $`K`-algebra map from $`L` to $`K^s`, then the multiplicative
{lean}`p`-adic completion $`A(L)` of $`L^x` is canonically isomorphic to $`V^{\mathrm{ab}}(p)`, the
maximal pro-{lean}`p` quotient of the topological abelianization of $`V`. -/
def padicCompletionUnitsEquivAbelianizationProP (ι : L →ₐ[K] SeparableClosure K) :
    ↑(padicCompletionUnits p L) ≃ₜ*
      abelianizationProP p (AbsoluteGaloisGroup K) (galoisSubgroup K L ι).toSubgroup :=
  (padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP p L).trans
    (maximalProPQuotient.congr (absoluteGaloisGroupAbelianizationEquiv K L ι))

/-- On the dense image of $`L^x`, local reciprocity for $`A(L)` sends the class of a unit {lean}`x`
to the class of $`\sigma_V`, where $`\sigma \in G_L` represents the absolute Artin symbol of
{lean}`x` and $`\sigma_V \in V` is its image under $`G_L \simeq V`. -/
theorem padicCompletionUnitsEquivAbelianizationProP_of (ι : L →ₐ[K] SeparableClosure K)
    (x : Lˣ) (σ : Field.absoluteGaloisGroup L)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization L) = artinMap L x) :
    padicCompletionUnitsEquivAbelianizationProP p K L ι (padicCompletionUnitsOf p L x) =
      abelianizationProPMk p (AbsoluteGaloisGroup K) (galoisSubgroup K L ι).toSubgroup
        (galoisSubgroupEquiv K L ι (absoluteGaloisGroupRestrictEquiv L σ)) := by
  rw [padicCompletionUnitsEquivAbelianizationProP, ContinuousMulEquiv.trans_apply,
    padicCompletionUnitsEquivAbsoluteGaloisGroupAbelianizationProP_of, ← hσ]
  simp [absoluteGaloisGroupAbelianizationEquiv, abelianizationProPMk_apply]

/-! ### Equivariance -/

variable [Normal K L]

private theorem padicCompletionUnitsEquivAbelianizationProP_of_smul
    (ι : L →ₐ[K] SeparableClosure K) (g : AbsoluteGaloisGroup K) (x : Lˣ)
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    padicCompletionUnitsEquivAbelianizationProP p K L ι
        (padicCompletionUnitsAut p L K (ι.restrictNormalHom g)
          (padicCompletionUnitsOf p L x)) =
      (g : AbsoluteGaloisGroup K ⧸ (galoisSubgroup K L ι).toSubgroup) •
        padicCompletionUnitsEquivAbelianizationProP p K L ι
          (padicCompletionUnitsOf p L x) := by
  have : Nontrivial ℚ_[p] := (Padic.normedField p).toField.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  set τ := ι.restrictNormalHom g
  set e := conjAlgebraicClosure K L ι g
  have he_symm (c : L) : e.symm (algebraMap L (AlgebraicClosure L) c) =
      algebraMap L (AlgebraicClosure L) (τ.symm c) := by
    rw [RingEquiv.symm_apply_eq, conjAlgebraicClosure_algebraMap, τ.apply_symm_apply]
  -- Conjugating a representative `σ` of the Artin symbol of `x` by `e` gives a representative
  -- `σ'` of the Artin symbol of `τ x`, by naturality of the Artin map.
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap L x)
  let σ' : Field.absoluteGaloisGroup L :=
    AlgEquiv.ofCommutes (e := (e.symm.trans σ.toRingEquiv).trans e) fun c ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, he_symm]
      exact (congrArg e (AlgEquiv.commutes (R := L) σ _)).trans
        ((conjAlgebraicClosure_algebraMap K L ι g _).trans (congrArg _ (τ.apply_symm_apply c)))
  have hσσ' (y : AlgebraicClosure L) : e (σ.toRingEquiv y) = σ'.toRingEquiv (e y) := by
    simp [σ']
  have hArtin := artinMap_congr τ.toRingEquiv
    (τ.restrictScalars ℚ_[p]).continuous_of_valuativeExtension e
    (conjAlgebraicClosure_algebraMap K L ι g) x σ σ' hσσ' hσ
  rw [padicCompletionUnitsAut_of,
    padicCompletionUnitsEquivAbelianizationProP_of p K L ι _ σ' hArtin,
    padicCompletionUnitsEquivAbelianizationProP_of p K L ι x σ hσ, abelianizationProPMk_conj,
    galoisSubgroupEquiv_eq_conjNormal K L ι g σ σ' hσσ']

/-- *Equivariance of local reciprocity for $`A(L)`.* Let $`L/K` be a finite normal extension of
{lean}`p`-adic fields and $`V \le G_K` the subgroup fixing $`\iota(L)`. For $`g \in G_K`, the action
of its restriction {lean}`ι.restrictNormalHom g` $`\in \operatorname{Gal}(L/K)` on $`A(L)`
corresponds to the conjugation action of the class of {lean}`g` in $`G_K / V` on
$`V^{\mathrm{ab}}(p)`. As {lean}`quotientFixingSubgroupFieldRangeEquiv K L ι` sends the class of
{lean}`g` to {lean}`ι.restrictNormalHom g`, this is equivariance for
$`\operatorname{Gal}(L/K) \simeq G_K / V`.
-/
theorem padicCompletionUnitsEquivAbelianizationProP_smul
    (ι : L →ₐ[K] SeparableClosure K) (g : AbsoluteGaloisGroup K)
    (z : ↑(padicCompletionUnits p L))
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    padicCompletionUnitsEquivAbelianizationProP p K L ι
        (padicCompletionUnitsAut p L K (ι.restrictNormalHom g) z) =
      (g : AbsoluteGaloisGroup K ⧸ (galoisSubgroup K L ι).toSubgroup) •
        padicCompletionUnitsEquivAbelianizationProP p K L ι z := by
  let e := padicCompletionUnitsEquivAbelianizationProP p K L ι
  let q : AbsoluteGaloisGroup K ⧸ (galoisSubgroup K L ι).toSubgroup := g
  let _ : T2Space (abelianizationProP p (AbsoluteGaloisGroup K)
      (galoisSubgroup K L ι).toSubgroup) := e.symm.toHomeomorph.isEmbedding.t2Space
  have hleft : Continuous fun y ↦
      e (padicCompletionUnitsAut p L K (ι.restrictNormalHom g) y) :=
    e.continuous.comp (continuous_padicCompletionUnitsAut p L K (ι.restrictNormalHom g))
  have hright : Continuous fun y ↦ q • e y :=
    (continuous_const_smul q).comp e.continuous
  have heq := (denseRange_padicCompletionUnitsOf p L).equalizer hleft hright
    (funext fun x ↦ padicCompletionUnitsEquivAbelianizationProP_of_smul p K L ι g x)
  exact congrFun heq z

/-- Reciprocity intertwines the finite Galois group's action on the completed units with
its transported conjugation action on the arithmetic pro-{lean}`p` class module. -/
theorem padicCompletionUnitsEquivAbelianizationProP_galois_smul
    (j : L →ₐ[K] SeparableClosure K) (t : L ≃ₐ[K] L) (z : ↑(padicCompletionUnits p L))
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    let := galoisClassModuleAction p K L j
    padicCompletionUnitsEquivAbelianizationProP p K L j
        (padicCompletionUnitsAut p L K t z) =
      t • padicCompletionUnitsEquivAbelianizationProP p K L j z := by
  dsimp only
  let := galoisClassModuleAction p K L j
  obtain ⟨q, rfl⟩ := (quotientGaloisSubgroupEquiv K L j).surjective t
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
  rw [quotientGaloisSubgroupEquiv_mk, galoisClassModuleAction_restrict_smul]
  exact padicCompletionUnitsEquivAbelianizationProP_smul p K L j s z

/-- Inverse reciprocity carries the arithmetic class-module action to the action on units. -/
theorem padicCompletionUnitsEquivAbelianizationProP_symm_galois_smul
    (j : L →ₐ[K] SeparableClosure K) (t : L ≃ₐ[K] L)
    (x : abelianizationProP p (AbsoluteGaloisGroup K) (galoisSubgroup K L j).toSubgroup)
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    let := galoisClassModuleAction p K L j
    (padicCompletionUnitsEquivAbelianizationProP p K L j).symm (t • x) =
      padicCompletionUnitsAut p L K t
        ((padicCompletionUnitsEquivAbelianizationProP p K L j).symm x) := by
  dsimp only
  let := galoisClassModuleAction p K L j
  let e := padicCompletionUnitsEquivAbelianizationProP p K L j
  have h := padicCompletionUnitsEquivAbelianizationProP_galois_smul p K L j t (e.symm x)
  rw [e.apply_symm_apply] at h
  exact e.injective ((e.apply_symm_apply _).trans h.symm)

/-- Inverse reciprocity intertwines the Galois action on the pro-{lean}`p` class module with the
group-algebra action on the completed units, after reading the latter additively. -/
theorem ofMul_padicCompletionUnitsEquivAbelianizationProP_symm_galois_smul
    (j : L →ₐ[K] SeparableClosure K) (t : L ≃ₐ[K] L)
    (x : Additive (abelianizationProP p (AbsoluteGaloisGroup K)
      (galoisSubgroup K L j).toSubgroup))
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    letI := galoisClassModuleAction p K L j
    letI := continuousSMul_galoisClassModuleAction p K L j
    Additive.ofMul ((padicCompletionUnitsEquivAbelianizationProP p K L j).symm (t • x.toMul)) =
      MonoidAlgebra.single t (1 : ℤ_[p]) •
        Additive.ofMul ((padicCompletionUnitsEquivAbelianizationProP p K L j).symm x.toMul) := by
  let := galoisClassModuleAction p K L j
  let := continuousSMul_galoisClassModuleAction p K L j
  rw [padicCompletionUnits_single_smul, one_smul]
  exact congrArg Additive.ofMul
    (padicCompletionUnitsEquivAbelianizationProP_symm_galois_smul p K L j t x.toMul)

open CategoryTheory ContCohomology _root_.Rep in
/-- Explicit second cohomology of the arithmetic pro-{lean}`p` class module, with the finite
Galois group's conjugation action, is second cohomology of the completed-units representation.
The comparison reads coefficient values through the inverse of local reciprocity. -/
def explicitH2EquivPadicCompletionUnits
    (j : L →ₐ[K] SeparableClosure K)
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    letI := galoisClassModuleAction p K L j
    letI := continuousSMul_galoisClassModuleAction p K L j
    H2 (L ≃ₐ[K] L)
        (Additive (abelianizationProP p (AbsoluteGaloisGroup K)
          (galoisSubgroup K L j).toSubgroup)) ≃+
      _root_.groupCohomology
        (ofModuleMonoidAlgebra.obj (ModuleCat.of (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L))
          (Additive ↑(padicCompletionUnits p L)))) 2 := by
  letI := galoisClassModuleAction p K L j
  letI := continuousSMul_galoisClassModuleAction p K L j
  let e := padicCompletionUnitsEquivAbelianizationProP p K L j
  exact explicitH2AddEquivGroupCohomology (.refl (L ≃ₐ[K] L))
    (e.symm.toMulEquiv.toAdditive.trans
      (RestrictScalars.addEquiv ℤ_[p] (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L))
        (Additive ↑(padicCompletionUnits p L))).symm)
    (fun t x ↦ by
      -- The group-algebra representation acts by `single t 1`; the scalar-restriction
      -- equivalence leaves the additive carrier unchanged.
      change Additive.ofMul (e.symm (t • x.toMul)) =
        MonoidAlgebra.single t (1 : ℤ_[p]) • Additive.ofMul (e.symm x.toMul)
      exact ofMul_padicCompletionUnitsEquivAbelianizationProP_symm_galois_smul p K L j t x)

open Additive CategoryTheory ContCohomology _root_.Rep in
/-- The arithmetic comparison is the generic comparison in any equal inverse-reciprocity
coordinates. This characterization keeps its construction opaque to consumers. -/
theorem explicitH2EquivPadicCompletionUnits_eq_explicitH2AddEquivGroupCohomology
    (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] (j : L →ₐ[K] SeparableClosure K) :
    letI := galoisClassModuleAction p K L j
    letI := continuousSMul_galoisClassModuleAction p K L j
    let C : Rep ℤ_[p] (L ≃ₐ[K] L) := ofModuleMonoidAlgebra.obj
      (ModuleCat.of (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L)) (Additive ↑(padicCompletionUnits p L)))
    ∀ (χ : Additive (abelianizationProP p (AbsoluteGaloisGroup K)
        (galoisSubgroup K L j).toSubgroup) ≃+ C)
      (hχ : ∀ t x, χ (t • x) = C.ρ t (χ x)),
      χ = (padicCompletionUnitsEquivAbelianizationProP p K L j).symm.toMulEquiv.toAdditive.trans
        (RestrictScalars.addEquiv ℤ_[p] (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L))
          (Additive ↑(padicCompletionUnits p L))).symm →
      explicitH2EquivPadicCompletionUnits p K L j =
        explicitH2AddEquivGroupCohomology (.refl (L ≃ₐ[K] L)) χ hχ := by
  let := galoisClassModuleAction p K L j
  let := continuousSMul_galoisClassModuleAction p K L j
  dsimp only
  intro χ hχ heq
  subst χ
  dsimp only [explicitH2EquivPadicCompletionUnits]
  rfl

open CategoryTheory ContCohomology _root_.Rep in
/-- The arithmetic second-cohomology comparison sends a cocycle class to the cocycle
obtained by reading its values through inverse local reciprocity. -/
theorem explicitH2EquivPadicCompletionUnits_mk
    (j : L →ₐ[K] SeparableClosure K)
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    letI := galoisClassModuleAction p K L j
    letI := continuousSMul_galoisClassModuleAction p K L j
    ∀ (z : Z2 (L ≃ₐ[K] L)
        (Additive (abelianizationProP p (AbsoluteGaloisGroup K)
          (galoisSubgroup K L j).toSubgroup)))
      (c : _root_.groupCohomology.cocycles₂
        (ofModuleMonoidAlgebra.obj (ModuleCat.of (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L))
          (Additive ↑(padicCompletionUnits p L))))),
      (∀ t, c t = Additive.ofMul ((padicCompletionUnitsEquivAbelianizationProP p K L j).symm
        ((z : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
          Additive (abelianizationProP p (AbsoluteGaloisGroup K)
            (galoisSubgroup K L j).toSubgroup)) t).toMul)) →
      explicitH2EquivPadicCompletionUnits p K L j (z : H2 (L ≃ₐ[K] L) _) =
        _root_.groupCohomology.H2π _ c := by
  let := galoisClassModuleAction p K L j
  let := continuousSMul_galoisClassModuleAction p K L j
  intros z c hc
  apply explicitH2AddEquivGroupCohomology_mk
  exact hc

end TauCeti
