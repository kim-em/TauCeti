/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.Algebra.GroupAction.AlgHom
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Inclusion
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Normal.Embeddings
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting automorphisms along an embedding of a normal extension

Mathlib's {name}`AlgEquiv.restrictNormalHom` restricts automorphisms of $`K/F` to a normal
subextension $`M/F` given by a scalar tower $`F \to M \to K`. This file restricts along an arbitrary
embedding $`f`, an $`F`-algebra homomorphism from $`M` to $`K`, instead, which is convenient when
$`M` is an intermediate field sitting inside $`K` through a map other than the algebra map (for
example an {name}`IntermediateField.inclusion`).

In an abstract scalar tower with a normal intermediate field, restriction to the intermediate field
is the identity precisely when the automorphism fixes it pointwise; its kernel is the image of
restriction of scalars. For any scalar tower $`M/L/K`, {forward}`TauCeti.embeddingSubgroup` (applied
to $`K`, $`L` and $`M`) packages the subgroup of $`\operatorname{Gal}(M/K)` fixing the image of
$`L`, together with its Galois-correspondence, restriction, and conjugation transport properties.

## Main definitions and results

* {forward}`AlgHom.restrictNormalHom`: restriction (a monoid homomorphism from
  $`\operatorname{Gal}(K/F)` to $`\operatorname{Gal}(M/F)`) along $`f`, an $`F`-algebra homomorphism
  from $`M` to $`K`,.
* {forward}`AlgHom.restrictNormalHom_eq_iff`: the image of $`\sigma` under
  {forward}`AlgHom.restrictNormalHom` of $`f` is the unique automorphism of $`M` intertwined with
  $`\sigma` by $`f`.
* {forward}`AlgHom.restrictNormalHom_toAlgHom`: for the algebra map of a scalar tower this is
  {name}`AlgEquiv.restrictNormalHom`.
* {forward}`IntermediateField.restrictNormalHom_val`: for the inclusion of an intermediate field
  this is {name}`AlgEquiv.restrictNormalHom`.
* {forward}`IntermediateField.restrictRestrictAlgEquivMapHom_eq_restrictNormal`: Mathlib's
  restriction (a monoid homomorphism from $`\operatorname{Gal}(L/K)` to $`\operatorname{Gal}(H/F)`)
  is {name}`AlgEquiv.restrictNormal` applied after restricting scalars to $`F`.
* {forward}`IntermediateField.units_map_val_restrictNormalHom`: the inclusion of units of a normal
  intermediate field intertwines restriction with the action on units.
* {forward}`AlgHom.restrictNormalHom_comp`: precomposing the embedding with an automorphism
  conjugates restriction.
* {forward}`AlgHom.restrictNormalHom_restrictNormalHom`: restriction along a composite of embeddings
  is the composite of the restrictions.
* {forward}`IntermediateField.restrictNormalHom_inclusion`: restricting through a larger normal
  intermediate field agrees with direct restriction.
* {forward}`IntermediateField.restrictNormalHom_inclusion_restrictNormalHom_inclusion`: restriction
  along inclusions of intermediate fields is transitive.
* {forward}`IntermediateField.normalClosure_eq_fieldRange` and
  {forward}`AlgHom.exists_comp_eq_of_normal`: the embeddings of a normal extension all have the same
  image and differ by automorphisms.
* {forward}`AlgHom.restrictNormalHom_surjective` and {forward}`AlgHom.ker_restrictNormalHom`: for a
  normal $`K/F` restriction is surjective, and its kernel is the subgroup fixing the image of $`f`.
* {forward}`IntermediateField.fixingSubgroup_normal`: the fixing subgroup of a normal intermediate
  field is a normal subgroup.
* {forward}`IntermediateField.exists_restrictScalars_eq_conj`: hence for a normal intermediate field
  $`L`, conjugation by $`\operatorname{Gal}(K/F)` preserves $`\operatorname{Gal}(K/L)`.
* {forward}`AlgHom.normal_fieldRange`: the image of a normal extension is normal.
* {forward}`AlgHom.restrictNormalHomOfLE`: in the other direction, the restriction group
  homomorphism $`\operatorname{Gal}(M/F) \to \operatorname{Gal}(N/F)` to a normal intermediate
  field $`N` of $`K` lying in the image of $`f`, with
  {forward}`AlgHom.coe_restrictNormalHomOfLE_apply` and
  {forward}`AlgHom.restrictNormalHomOfLE_surjective`.
* {forward}`TauCeti.embeddingSubgroup`: the subgroup
  $`\operatorname{Gal}(M/L) \le \operatorname{Gal}(M/K)` fixing the image of $`L` in $`M`, with
  {forward}`TauCeti.stabilizer_toAlgHom_eq_embeddingSubgroup`,
  {forward}`TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`,
  {forward}`TauCeti.embeddingSubgroup_normal`, {forward}`TauCeti.isClosed_embeddingSubgroup`,
  {forward}`TauCeti.algEquivEquivEmbeddingSubgroup`,
  {forward}`TauCeti.equivFixedFieldEmbeddingSubgroup`,
  {forward}`TauCeti.coe_equivFixedFieldEmbeddingSubgroup_apply`,
  {forward}`TauCeti.autCongr_equivFixedFieldEmbeddingSubgroup_comp_restrictNormalHom`,
  {forward}`TauCeti.embeddingSubgroup_intermediateField`,
  {forward}`TauCeti.fixedField_embeddingSubgroup`, {forward}`TauCeti.natCard_embeddingSubgroup`,
  {forward}`TauCeti.index_embeddingSubgroup`,
  {forward}`TauCeti.comap_restrictNormalHom_embeddingSubgroup`, and
  {forward}`TauCeti.map_autCongr_embeddingSubgroup`.
* {forward}`InfiniteGalois.normalAutEquivQuotient_eq_isGalois`: for any closed normal subgroup of a
  finite Galois group, the infinite Galois quotient equivalence agrees with
  {name}`IsGalois.normalAutEquivQuotient`.
* {forward}`AlgEquiv.restrictNormal_eq_one_iff_algebraMap`: restriction is trivial precisely when
  the automorphism fixes the intermediate field pointwise.
* {forward}`AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one` and
  {forward}`AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom`: the restriction kernel is
  the image of restriction of scalars.
* {forward}`AlgEquiv.index_range_restrictScalarsHom`: in a tower $`K \subseteq L \subseteq M` with
  $`M/K` normal and $`L/K` separable, {name}`Subgroup.index` of the image of
  $`\operatorname{Gal}(M/L)` in $`\operatorname{Gal}(M/K)` equals {name}`Module.finrank` of $`L`
  over $`K` (both return $`0` when $`L/K` is infinite).
* {forward}`MonoidHom.kerEquivOfRestrictNormalHom`: if a monoid homomorphism $`f` from $`G` to $`G'`
  corresponds to restriction (a monoid homomorphism from $`\operatorname{Gal}(M/K)` to
  $`\operatorname{Gal}(L/K)`) under a multiplicative isomorphism
  $`e : G \simeq_{*} \operatorname{Gal}(M/K)` and an injective monoid homomorphism $`e'` from $`G'`
  to $`\operatorname{Gal}(L/K)`, then $`e` identifies the kernel ({name}`MonoidHom.ker`) of $`f`
  with $`\operatorname{Gal}(M/L)`. When $`M / L` is Galois, {name}`Module.finrank` of $`M` over $`L`
  equals the cardinality ({name}`Nat.card`) of the kernel of $`f` (both zero for infinite
  extensions) by {forward}`MonoidHom.finrank_eq_natCard_ker_of_restrictNormalHom`.
* {forward}`AlgEquiv.restrictNormal_mul_restrictScalars`: multiplying by an automorphism of the top
  field over the intermediate one does not change the restriction.
* {forward}`AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom`: for a normal intermediate
  extension, an automorphism comes from the relative Galois group exactly when it fixes the image of
  any embedding of the intermediate field, whatever the scalar tower.
* {forward}`AlgHom.restrictNormalHomOfNormal`: restriction (a monoid homomorphism from
  $`\operatorname{Gal}(F/Q)` to $`\operatorname{Gal}(M/Q)`) along a $`K`-embedding from $`M` to
  $`F`, for normal $`Q/K` and $`M/K` and arbitrary $`Q`-algebra structures on $`M` and $`F`.
* {forward}`AlgEquiv.restrictNormalHom_of_compatible`: a compatible pair of maps between normal
  subextensions of $`\Omega/K` carries restriction to the larger field to restriction to the smaller
  field.
* {forward}`AlgEquiv.restrictNormalHom_adjoin_eq_one_iff`: restriction to a normal subextension
  generated by $`S` is trivial precisely when the automorphism fixes $`S` pointwise.
* {forward}`IntermediateField.subsingleton_algEquiv_of_eq_bot`: an intermediate field equal to the
  base field has only the trivial automorphism.
-/

public section

section RestrictAlong

variable {F K M : Type*} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M]

/-- The image of a normal extension $`M/F` under an {lean}`F`-embedding is normal over {lean}`F`. -/
instance AlgHom.normal_fieldRange (f : M →ₐ[F] K) [Normal F M] : Normal F f.fieldRange :=
  Normal.of_algEquiv f.equivFieldRange

/-- Restriction of automorphisms along an embedding {lean}`f : M →ₐ[F] K` of a normal extension
$`M/F`. Every $`\sigma : \operatorname{Gal}(K/F)` maps the image of {lean}`f` to itself, and the
image of $`\sigma` under {forward}`AlgHom.restrictNormalHom` of $`f` is the automorphism of
{lean}`M` it induces, so that
{lean}`∀ (σ : Gal(K/F)) (x : M), f (f.restrictNormalHom σ x) = σ (f x)`
({forward}`AlgHom.restrictNormalHom_commutes`). For the algebra map of a scalar tower this is
{name}`AlgEquiv.restrictNormalHom` ({forward}`AlgHom.restrictNormalHom_toAlgHom`). -/
noncomputable def AlgHom.restrictNormalHom (f : M →ₐ[F] K) [Normal F M] :
    Gal(K/F) →* Gal(M/F) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormalHom M

@[simp]
theorem AlgHom.restrictNormalHom_commutes (f : M →ₐ[F] K) [Normal F M] (σ : Gal(K/F))
    (x : M) : f (f.restrictNormalHom σ x) = σ (f x) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormal_commutes σ M x

/-- {lean}`f.restrictNormalHom σ` is the unique automorphism of {lean}`M` intertwined with {lean}`σ`
by {lean}`f`. -/
theorem AlgHom.restrictNormalHom_eq_iff (f : M →ₐ[F] K) [Normal F M] {σ : Gal(K/F)}
    {τ : Gal(M/F)} : f.restrictNormalHom σ = τ ↔ ∀ x, σ (f x) = f (τ x) := by
  refine ⟨fun h x ↦ by rw [← h, AlgHom.restrictNormalHom_commutes], fun h ↦ ?_⟩
  ext x
  exact f.injective ((f.restrictNormalHom_commutes σ x).trans (h x))

/-- For the algebra map of a scalar tower, restriction along it is Mathlib's
{name}`AlgEquiv.restrictNormalHom`. -/
@[simp]
theorem AlgHom.restrictNormalHom_toAlgHom [Algebra M K] [IsScalarTower F M K]
    [Normal F M] :
    (IsScalarTower.toAlgHom F M K).restrictNormalHom = AlgEquiv.restrictNormalHom M :=
  MonoidHom.ext fun σ ↦ (IsScalarTower.toAlgHom F M K).restrictNormalHom_eq_iff.2
    fun y ↦ (AlgEquiv.restrictNormal_commutes σ M y).symm

/-- For a normal $`K/F`, every automorphism of $`M/F` is the restriction of one of $`K/F`. -/
theorem AlgHom.restrictNormalHom_surjective (f : M →ₐ[F] K) [Normal F M] [Normal F K] :
    Function.Surjective f.restrictNormalHom :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormalHom_surjective K

/-- The kernel of restriction along {lean}`f` is the subgroup fixing the image of {lean}`f`
pointwise. -/
theorem AlgHom.ker_restrictNormalHom (f : M →ₐ[F] K) [Normal F M] :
    f.restrictNormalHom.ker = f.fieldRange.fixingSubgroup := by
  ext σ
  simp [f.restrictNormalHom_eq_iff]

/-- *The fixing subgroup of a normal intermediate field is normal*, being the kernel of
restriction. Neither separability nor normality of the ambient extension $`K/F` is used. -/
instance IntermediateField.fixingSubgroup_normal (L : IntermediateField F K) [Normal F L] :
    L.fixingSubgroup.Normal :=
  L.restrictNormalHom_ker (K := F) (L := K) ▸ (AlgEquiv.restrictNormalHom L).normal_ker

/-- For a normal intermediate field {lean}`L` of $`K / F`, the conjugate $`\sigma \tau \sigma^{-1}`
of an automorphism {lean}`τ` of $`K / L` by $`\sigma \in \operatorname{Gal}(K/F)` is again an
automorphism of $`K / L`. -/
theorem IntermediateField.exists_restrictScalars_eq_conj (L : IntermediateField F K)
    [Normal F L] (σ : Gal(K/F)) (τ : Gal(K/L)) :
    ∃ τ' : Gal(K/L), τ'.restrictScalars F = σ * τ.restrictScalars F * σ⁻¹ :=
  have hn := L.fixingSubgroup_normal.conj_mem _ (L.restrictScalars_mem_fixingSubgroup τ) σ
  ⟨L.fixingSubgroupEquiv ⟨_, hn⟩, L.restrictScalars_fixingSubgroupEquiv ⟨_, hn⟩⟩

/-- Restriction along the inclusion of an intermediate field is Mathlib's
{name}`AlgEquiv.restrictNormalHom`. -/
@[simp]
theorem IntermediateField.restrictNormalHom_val (L : IntermediateField F K) [Normal F L] :
    L.val.restrictNormalHom = AlgEquiv.restrictNormalHom L :=
  MonoidHom.ext fun σ ↦ L.val.restrictNormalHom_eq_iff.2 fun x ↦
    (AlgEquiv.restrictNormal_commutes σ L x).symm

/-- Including the units of a normal intermediate field {lean}`L` into $`K^x` intertwines the action
of $`\operatorname{Gal}(L/F)` on $`L^x`, through restriction, with the action of
$`\operatorname{Gal}(K/F)` on $`K^x`. -/
theorem IntermediateField.units_map_val_restrictNormalHom (L : IntermediateField F K)
    [Normal F L] (σ : Gal(K/F)) (u : Lˣ) :
    Units.map L.val.toRingHom.toMonoidHom (Units.map (AlgEquiv.restrictNormalHom L σ) u) =
      σ • Units.map L.val.toRingHom.toMonoidHom u := by
  rw [AlgEquiv.smul_units_def]
  exact Units.ext (AlgEquiv.restrictNormal_commutes σ L u)

/-- *Restriction along a twisted embedding is conjugate*: precomposing {lean}`f` with an
automorphism {lean}`τ` of $`M/F` conjugates restriction along {lean}`f` by {lean}`τ`. -/
theorem AlgHom.restrictNormalHom_comp (f : M →ₐ[F] K) [Normal F M] (τ : Gal(M/F))
    (σ : Gal(K/F)) :
    (f.comp (τ : M →ₐ[F] M)).restrictNormalHom σ = τ⁻¹ * f.restrictNormalHom σ * τ := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  simp [AlgEquiv.aut_inv]

/-- *Restriction is transitive along composed embeddings*: restricting {lean}`σ` along
$`f : M \to K` and then along $`h : N \to M` is restricting {lean}`σ` along $`f \circ h`. -/
@[simp]
theorem AlgHom.restrictNormalHom_restrictNormalHom {N : Type*} [Field N] [Algebra F N]
    (f : M →ₐ[F] K) (h : N →ₐ[F] M) [Normal F M] [Normal F N] (σ : Gal(K/F)) :
    h.restrictNormalHom (f.restrictNormalHom σ) = (f.comp h).restrictNormalHom σ :=
  ((f.comp h).restrictNormalHom_eq_iff.2 fun x ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h.restrictNormalHom_commutes,
      f.restrictNormalHom_commutes]).symm

/-- Restricting first to a normal intermediate field and then along an inclusion is the same
as restricting directly to the smaller field. -/
@[simp]
theorem IntermediateField.restrictNormalHom_inclusion
    {M N : IntermediateField F K} [Normal F M] [Normal F N] (h : M ≤ N) (σ : Gal(K/F)) :
    (IntermediateField.inclusion h).restrictNormalHom (AlgEquiv.restrictNormalHom N σ) =
      AlgEquiv.restrictNormalHom M σ := by
  have hcomp : N.val.comp (IntermediateField.inclusion h) = M.val :=
    Subalgebra.val_comp_inclusion (S := M.toSubalgebra) (T := N.toSubalgebra) h
  rw [← IntermediateField.restrictNormalHom_val N,
    AlgHom.restrictNormalHom_restrictNormalHom, hcomp, IntermediateField.restrictNormalHom_val]

/-- *Restriction along inclusions is transitive*: for normal intermediate fields
$`E_1 \le E_2 \le E_3` of $`K / F`, restricting from {lean}`E₃` to {lean}`E₂` and then to {lean}`E₁`
is restricting from {lean}`E₃` to {lean}`E₁`. -/
theorem IntermediateField.restrictNormalHom_inclusion_restrictNormalHom_inclusion
    {E₁ E₂ E₃ : IntermediateField F K} [Normal F E₁] [Normal F E₂] (h₁₂ : E₁ ≤ E₂) (h₂₃ : E₂ ≤ E₃)
    (σ : Gal(E₃/F)) :
    (IntermediateField.inclusion h₁₂).restrictNormalHom
        ((IntermediateField.inclusion h₂₃).restrictNormalHom σ) =
      (IntermediateField.inclusion (h₁₂.trans h₂₃)).restrictNormalHom σ := by
  rw [AlgHom.restrictNormalHom_restrictNormalHom, IntermediateField.inclusion_comp_inclusion]

/-- *The normal closure of a normal extension is its image*: every {lean}`F`-embedding of a normal
extension $`M/F` into {lean}`K` has image the normal closure of {lean}`M` in {lean}`K`, so all of
them have the same image. -/
theorem IntermediateField.normalClosure_eq_fieldRange (f : M →ₐ[F] K)
    [Normal F M] : IntermediateField.normalClosure F M K = f.fieldRange := by
  refine le_antisymm (iSup_le fun g y hy ↦ ?_) f.fieldRange_le_normalClosure
  -- `g` factors through the image of `f`, whose `F`-embeddings into `K` all have that image.
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  rw [← (g.comp f.equivFieldRange.symm.toAlgHom).fieldRange_of_normal]
  exact ⟨f.equivFieldRange x, by simp⟩

/-- *Two embeddings of a normal extension differ by an automorphism*: for {lean}`F`-embeddings
$`f, g \colon M \to K` of a normal extension $`M/F`, there is $`\tau \in \operatorname{Gal}(M/F)`
with $`g = f \circ \tau`. -/
theorem AlgHom.exists_comp_eq_of_normal (f g : M →ₐ[F] K) [Normal F M] :
    ∃ τ : Gal(M/F), f.comp (τ : M →ₐ[F] M) = g := by
  have h : g.fieldRange = f.fieldRange :=
    (IntermediateField.normalClosure_eq_fieldRange g).symm.trans
      (IntermediateField.normalClosure_eq_fieldRange f)
  refine ⟨g.equivFieldRange.trans
    ((IntermediateField.equivOfEq h).trans f.equivFieldRange.symm), ?_⟩
  ext x
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    ← AlgHom.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply,
    IntermediateField.equivOfEq_apply, AlgHom.equivFieldRange_apply_coe]

/-- Restriction of automorphisms of $`M/F` to a normal intermediate field {lean}`N` of {lean}`K`
lying in the image of an embedding {lean}`f : M →ₐ[F] K`. Through {lean}`f`, the field {lean}`N` is
a subextension of {lean}`M`, and the image of $`\sigma` under {lean}`f.restrictNormalHomOfLE h` is
the automorphism of {lean}`N` induced by $`\sigma`: it sends $`f(x)` to $`f(\sigma(x))`
({forward}`AlgHom.coe_restrictNormalHomOfLE_apply`). -/
noncomputable def AlgHom.restrictNormalHomOfLE (f : M →ₐ[F] K)
    {N : IntermediateField F K} [Normal F N] (h : N ≤ f.fieldRange) : Gal(M/F) →* Gal(N/F) :=
  ((f.equivFieldRange.symm : f.fieldRange →ₐ[F] M).comp
    (IntermediateField.inclusion h)).restrictNormalHom

/-- {lean}`f.restrictNormalHomOfLE h σ` sends {lean}`f x` to {lean}`f (σ x)`. -/
theorem AlgHom.coe_restrictNormalHomOfLE_apply (f : M →ₐ[F] K)
    {N : IntermediateField F K} [Normal F N] (h : N ≤ f.fieldRange) (σ : Gal(M/F)) {x : M}
    {y : N} (hxy : f x = y) : (f.restrictNormalHomOfLE h σ y : K) = f (σ x) := by
  set g := (f.equivFieldRange.symm : f.fieldRange →ₐ[F] M).comp (IntermediateField.inclusion h)
  -- `g` is the inverse of `f` on `N`.
  have hg (z : N) : f (g z) = z := by
    simpa [g] using (AlgHom.equivFieldRange_apply_coe f
      (f.equivFieldRange.symm (IntermediateField.inclusion h z))).symm
  have hgy : g y = x := f.injective ((hg y).trans hxy.symm)
  rw [← hg, AlgHom.restrictNormalHomOfLE, AlgHom.restrictNormalHom_commutes, hgy]

/-- Restriction to a normal intermediate field in the image of {lean}`f` is surjective. -/
theorem AlgHom.restrictNormalHomOfLE_surjective (f : M →ₐ[F] K) [Normal F M]
    {N : IntermediateField F K} [Normal F N] (h : N ≤ f.fieldRange) :
    Function.Surjective (f.restrictNormalHomOfLE h) :=
  AlgHom.restrictNormalHom_surjective _

end RestrictAlong

section RestrictNormalApply

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K L]

/-- Restriction as a group homomorphism agrees with restriction of an automorphism. -/
theorem AlgEquiv.restrictNormalHom_apply_eq_restrictNormal (σ : M ≃ₐ[K] M) :
    (AlgEquiv.restrictNormalHom L) σ = σ.restrictNormal L :=
  rfl

end RestrictNormalApply

section RestrictRestrict

variable {F K H L : Type*} [Field F] [Field K] [Field H] [Field L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [Normal F H]

/-- *Restriction to {lean}`H` is restriction to a normal subextension.* For
$`\sigma \in \operatorname{Gal}(L/K)`, the restriction $`\sigma|_H \in \operatorname{Gal}(H/F)` is
the restriction to {lean}`H` of {lean}`σ` viewed in $`\operatorname{Gal}(L/F)`, so the
{name}`AlgEquiv.restrictNormal` API applies to it. -/
theorem IntermediateField.restrictRestrictAlgEquivMapHom_eq_restrictNormal (σ : L ≃ₐ[K] L) :
    IntermediateField.restrictRestrictAlgEquivMapHom F H K L σ =
      (σ.restrictScalars F).restrictNormal H :=
  AlgEquiv.ext fun x ↦ (algebraMap H L).injective <| by
    simp [IntermediateField.restrictRestrictAlgEquivMapHom, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.smul_def]

end RestrictRestrict

/-! ### The fixing subgroup of an intermediate extension -/

namespace TauCeti

section EmbeddingSubgroup

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- The subgroup $`H = \operatorname{Gal}(M/L)` of $`G = \operatorname{Gal}(M/K)` fixing the image
of {lean}`L` inside {lean}`M`. -/
noncomputable def embeddingSubgroup : Subgroup (M ≃ₐ[K] M) :=
  (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup

/-- Defining formula for {name}`embeddingSubgroup` as the fixing subgroup of the image of {lean}`L`
in {lean}`M`. -/
theorem embeddingSubgroup_def :
    embeddingSubgroup K L M = (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup := (rfl)

/-- The stabilizer of the inclusion of {lean}`L` in {lean}`M` under postcomposition is
$`\operatorname{Gal}(M/L)` as a subgroup of $`\operatorname{Gal}(M/K)`. -/
@[simp]
theorem stabilizer_toAlgHom_eq_embeddingSubgroup :
    MulAction.stabilizer (M ≃ₐ[K] M) (IsScalarTower.toAlgHom K L M) = embeddingSubgroup K L M := by
  rw [FieldTheory.stabilizer_algHom_eq_fixingSubgroup, embeddingSubgroup_def]

variable {K L M} in
/-- An automorphism {lean}`σ : M ≃ₐ[K] M` belongs to {lean}`embeddingSubgroup K L M` iff it fixes
every element in the image of {lean}`L`. -/
@[simp]
theorem mem_embeddingSubgroup_iff {σ : M ≃ₐ[K] M} :
    σ ∈ embeddingSubgroup K L M ↔ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
  rw [embeddingSubgroup_def, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x ↦ h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x⟩

/-- {lean}`embeddingSubgroup K L M` is the image of
{lean}`AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)`. No normality or finiteness is needed.
-/
theorem range_restrictScalarsHom_eq_embeddingSubgroup :
    (AlgEquiv.restrictScalarsHom (S := L) K : (M ≃ₐ[L] M) →* (M ≃ₐ[K] M)).range =
      embeddingSubgroup K L M := by
  ext σ; rw [MonoidHom.mem_range, mem_embeddingSubgroup_iff]
  exact ⟨fun ⟨τ, h⟩ x ↦ h ▸ τ.commutes x, fun h ↦ ⟨.ofCommutes σ.toRingEquiv h, rfl⟩⟩

/-- For $`L = M`, the fixing subgroup of {lean}`M` in $`\operatorname{Gal}(M/K)` is trivial. -/
@[simp]
theorem embeddingSubgroup_self : embeddingSubgroup K M M = ⊥ := by ext; simp [AlgEquiv.ext_iff]

/-- For $`L = K`, every {lean}`K`-automorphism of {lean}`M` fixes the image of {lean}`K`. -/
@[simp]
theorem embeddingSubgroup_base : embeddingSubgroup K K M = ⊤ := by ext; simp

/-- For an intermediate field {lean}`E : IntermediateField K M`, {lean}`embeddingSubgroup K E M` is
{lean}`E.fixingSubgroup`. -/
@[simp]
theorem embeddingSubgroup_intermediateField (E : IntermediateField K M) :
    embeddingSubgroup K E M = E.fixingSubgroup := by
  ext σ; rw [mem_embeddingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.val x.property⟩

/-- In a tower $`M/L/K` with $`M/L` Galois, the fixed field of {lean}`embeddingSubgroup K L M` is
the image of {lean}`L` in {lean}`M`. -/
@[simp]
theorem fixedField_embeddingSubgroup [IsGalois L M] :
    IntermediateField.fixedField (embeddingSubgroup K L M) =
      (IsScalarTower.toAlgHom K L M).fieldRange := by
  ext x
  simpa [← range_restrictScalarsHom_eq_embeddingSubgroup] using
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) x).symm

/-- In a tower $`M / L / E / K`, the fixing subgroup of {lean}`L` is contained in that of {lean}`E`.
-/
theorem embeddingSubgroup_antitone (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [Algebra E M] [IsScalarTower K E M] [IsScalarTower E L M] :
    embeddingSubgroup K L M ≤ embeddingSubgroup K E M := fun _ hσ ↦
  mem_embeddingSubgroup_iff.2 fun x ↦ by
    rw [IsScalarTower.algebraMap_apply E L M]; exact mem_embeddingSubgroup_iff.1 hσ _

/-- In a tower $`M/L/K` with $`M/L` Galois, {lean}`Nat.card (embeddingSubgroup K L M)` equals
{lean}`Module.finrank L M`; both return $`0` when $`M/L` is infinite. -/
theorem natCard_embeddingSubgroup [IsGalois L M] :
    Nat.card (embeddingSubgroup K L M) = Module.finrank L M := by
  rw [← range_restrictScalarsHom_eq_embeddingSubgroup K L M, ← Subgroup.map_top,
    Subgroup.card_map_of_injective (AlgEquiv.restrictScalarsHom_injective K),
    ← Subgroup.finrank_fixedField_eq_card (⊤ : Subgroup (M ≃ₐ[L] M)),
    InfiniteGalois.fixedField_bot, IntermediateField.finrank_bot']

/-- In a tower $`M/L/K` with $`M/K` normal and $`L/K` separable,
{lean}`Subgroup.index (embeddingSubgroup K L M)` equals {lean}`Module.finrank K L`; both return $`0`
when $`L/K` is infinite. -/
@[simp]
theorem index_embeddingSubgroup [Normal K M] [Algebra.IsSeparable K L] :
    (embeddingSubgroup K L M).index = Module.finrank K L := by
  have : Algebra.IsSeparable K (IsScalarTower.toAlgHom K L M).fieldRange :=
    AlgEquiv.Algebra.isSeparable (IsScalarTower.toAlgHom K L M).equivFieldRange
  rw [embeddingSubgroup_def, ← IntermediateField.finrank_eq_fixingSubgroup_index_of_normal,
    ← (IsScalarTower.toAlgHom K L M).equivFieldRange.toLinearEquiv.finrank_eq]

/-- In a tower $`M' / M / L / K` with $`M/K` normal, pulling {lean}`embeddingSubgroup K L M` back
along restriction {lean}`Gal(M'/K) →* Gal(M/K)` recovers {lean}`embeddingSubgroup K L M'`. -/
theorem comap_restrictNormalHom_embeddingSubgroup (M' : Type*) [Field M']
    [Algebra K M'] [Algebra L M'] [Algebra M M']
    [IsScalarTower K M M'] [IsScalarTower L M M'] [IsScalarTower K L M'] [Normal K M] :
    (embeddingSubgroup K L M).comap
        (AlgEquiv.restrictNormalHom M : (M' ≃ₐ[K] M') →* (M ≃ₐ[K] M)) =
      embeddingSubgroup K L M' := by
  rw [embeddingSubgroup_def, embeddingSubgroup_def, ← IntermediateField.map_fixingSubgroup M',
    AlgHom.map_fieldRange]
  congr 2
  exact AlgHom.ext fun x ↦ (IsScalarTower.algebraMap_apply L M M' x).symm

/-- Transport of {name}`embeddingSubgroup` along an {lean}`L`-algebra equivalence
{lean}`e : M ≃ₐ[L] M'`. -/
theorem map_autCongr_embeddingSubgroup {M' : Type*} [Field M'] [Algebra K M'] [Algebra L M']
    [IsScalarTower K L M'] (e : M ≃ₐ[L] M') :
    (embeddingSubgroup K L M).map ((e.restrictScalars K).autCongr :
        (M ≃ₐ[K] M) →* (M' ≃ₐ[K] M')) = embeddingSubgroup K L M' := by
  have hcomp : ((e.restrictScalars K : M ≃ₐ[K] M').toAlgHom).comp (IsScalarTower.toAlgHom K L M) =
      IsScalarTower.toAlgHom K L M' := AlgHom.ext fun x ↦ e.commutes x
  ext σ'
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, embeddingSubgroup_def,
    embeddingSubgroup_def, AlgEquiv.autCongr_symm, AlgEquiv.autCongr_mem_fixingSubgroup_iff,
    AlgEquiv.symm_symm, AlgHom.map_fieldRange, hcomp]

/-- For a normal subextension $`L / K` inside $`M / K`, {lean}`embeddingSubgroup K L M` is normal.
-/
instance embeddingSubgroup_normal [Normal K L] : (embeddingSubgroup K L M).Normal :=
  (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup_normal

/-- For an algebraic subextension $`L / K` inside $`M / K`, {lean}`embeddingSubgroup K L M` is
closed in the Krull topology on $`\operatorname{Gal}(M/K)`. -/
theorem isClosed_embeddingSubgroup [Algebra.IsAlgebraic K L] :
    IsClosed (embeddingSubgroup K L M : Set (M ≃ₐ[K] M)) :=
  have := (IsScalarTower.toAlgHom K L M).equivFieldRange.isAlgebraic
  IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic _

/-- Restriction of scalars identifies $`\operatorname{Gal}(M/L)` with
{lean}`embeddingSubgroup K L M`. -/
noncomputable def algEquivEquivEmbeddingSubgroup : (M ≃ₐ[L] M) ≃* embeddingSubgroup K L M :=
  (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)).trans
    (MulEquiv.subgroupCongr (range_restrictScalarsHom_eq_embeddingSubgroup K L M))

/-- {name}`algEquivEquivEmbeddingSubgroup` acts on {lean}`M` as {name}`AlgEquiv.restrictScalars`. -/
@[simp]
theorem coe_algEquivEquivEmbeddingSubgroup_apply (σ : M ≃ₐ[L] M) :
    ((algEquivEquivEmbeddingSubgroup K L M σ : M ≃ₐ[K] M)) = σ.restrictScalars K := by
  simp [algEquivEquivEmbeddingSubgroup, MonoidHom.ofInjective_apply]

/-- In a tower $`M/L/K` with $`M/L` Galois, {lean}`L` is {lean}`K`-isomorphic to the fixed field of
{lean}`embeddingSubgroup K L M`. -/
noncomputable def equivFixedFieldEmbeddingSubgroup [IsGalois L M] :
    L ≃ₐ[K] IntermediateField.fixedField (embeddingSubgroup K L M) :=
  (IsScalarTower.toAlgHom K L M).equivFieldRange.trans
    (IntermediateField.equivOfEq (fixedField_embeddingSubgroup K L M).symm)

/-- The equivalence {lean}`equivFixedFieldEmbeddingSubgroup K L M` preserves coercion into
{lean}`M`. -/
@[simp]
theorem coe_equivFixedFieldEmbeddingSubgroup_apply [IsGalois L M] (x : L) :
    ((equivFixedFieldEmbeddingSubgroup K L M x :
      IntermediateField.fixedField (embeddingSubgroup K L M)) : M) = algebraMap L M x := by
  simp [equivFixedFieldEmbeddingSubgroup]

/-- Coercing {lean}`(equivFixedFieldEmbeddingSubgroup K L M).symm y` into {lean}`M` recovers
$`(y : M)`. -/
@[simp]
theorem algebraMap_equivFixedFieldEmbeddingSubgroup_symm_apply [IsGalois L M]
    (y : IntermediateField.fixedField (embeddingSubgroup K L M)) :
    algebraMap L M ((equivFixedFieldEmbeddingSubgroup K L M).symm y) = y := by
  rw [← coe_equivFixedFieldEmbeddingSubgroup_apply K L M,
    (equivFixedFieldEmbeddingSubgroup K L M).apply_symm_apply]

/-- Restricting $`\operatorname{Gal}(M/K)` to a normal intermediate field {lean}`L` and conjugating
along {name}`TauCeti.equivFixedFieldEmbeddingSubgroup` (applied to {lean}`K`, {lean}`L` and
{lean}`M`) equals quotienting by {lean}`embeddingSubgroup K L M` followed by
{name}`InfiniteGalois.normalAutEquivQuotient`. -/
theorem autCongr_equivFixedFieldEmbeddingSubgroup_comp_restrictNormalHom
    [Normal K L] [IsGalois K M] :
    have := IsGalois.tower_top_of_isGalois K L M
    MonoidHom.comp (MonoidHom.ofClass (equivFixedFieldEmbeddingSubgroup K L M).autCongr)
        (AlgEquiv.restrictNormalHom L) =
      MonoidHom.comp (MonoidHom.ofClass (InfiniteGalois.normalAutEquivQuotient
          ⟨embeddingSubgroup K L M, isClosed_embeddingSubgroup K L M⟩))
        (QuotientGroup.mk' (embeddingSubgroup K L M)) := by
  refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun y ↦ Subtype.ext ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgEquiv.autCongr_apply,
    AlgEquiv.trans_apply, coe_equivFixedFieldEmbeddingSubgroup_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
    algebraMap_equivFixedFieldEmbeddingSubgroup_symm_apply, QuotientGroup.coe_mk']
  rw [InfiniteGalois.normalAutEquivQuotient_apply
    ⟨embeddingSubgroup K L M, isClosed_embeddingSubgroup K L M⟩ σ,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
  exact (σ.restrictNormal_commutes (IntermediateField.fixedField (embeddingSubgroup K L M)) y).symm

end EmbeddingSubgroup

end TauCeti

/-- In a finite Galois extension $`E/F`, {name}`InfiniteGalois.normalAutEquivQuotient` on a closed
normal subgroup agrees with {name}`IsGalois.normalAutEquivQuotient` on its underlying subgroup. -/
theorem InfiniteGalois.normalAutEquivQuotient_eq_isGalois {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [FiniteDimensional F E]
    (H : ClosedSubgroup Gal(E/F)) [H.Normal] :
    InfiniteGalois.normalAutEquivQuotient H = IsGalois.normalAutEquivQuotient H.toSubgroup :=
  MulEquiv.toMonoidHom_injective <| QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun σ ↦ by
    simp [InfiniteGalois.normalAutEquivQuotient_apply, IsGalois.normalAutEquivQuotient_apply]

/-! ### Restriction along compatible normal subextensions -/

/-- Along a pair of maps {lean}`(pi, iota)` between normal subextensions {lean}`E` and {lean}`M` of
$`\Omega/K`, where {lean}`iota` is compatible with the algebra maps into {lean}`Ω` and intertwined
with {lean}`pi` at the restriction of {lean}`g` to {lean}`M`, {lean}`pi` carries restriction to
{lean}`M` to restriction to {lean}`E`. Only the underlying functions are used: a monoid hom
{lean}`pi` and an algebra hom {lean}`iota` apply through their coercions. -/
theorem AlgEquiv.restrictNormalHom_of_compatible {K Ω E M : Type*} [Field K] [Field Ω] [Field E]
    [Field M] [Algebra K Ω] [Algebra K E] [Algebra E Ω] [IsScalarTower K E Ω]
    [Algebra K M] [Algebra M Ω] [IsScalarTower K M Ω] [Normal K E] [Normal K M]
    (pi : (M ≃ₐ[K] M) → (E ≃ₐ[K] E)) (iota : E → M) (g : Ω ≃ₐ[K] Ω)
    (hpiiota : ∀ x, iota (pi (AlgEquiv.restrictNormalHom M g) x) =
      AlgEquiv.restrictNormalHom M g (iota x))
    (hiota : ∀ x, algebraMap M Ω (iota x) = algebraMap E Ω x) :
    pi (AlgEquiv.restrictNormalHom M g) = AlgEquiv.restrictNormalHom E g := by
  ext x
  apply (algebraMap E Ω).injective
  rw [← hiota, hpiiota]
  simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
    hiota]

/-! ### Restriction to an intermediate field in a tower -/

section Tower

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- In a tower $`K \subseteq L \subseteq M` with $`M/K` normal and $`L/K` separable,
{name}`Subgroup.index` of the image of $`\operatorname{Gal}(M/L)` in $`\operatorname{Gal}(M/K)`
under restriction of scalars equals {lean}`Module.finrank K L`; both return $`0` when $`L/K` is
infinite. -/
@[simp]
theorem AlgEquiv.index_range_restrictScalarsHom [Normal K M] [Algebra.IsSeparable K L] :
    (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range.index =
      Module.finrank K L := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.index_embeddingSubgroup]

variable [Normal K L]

/-- *{lean}`σ` restricts to the identity on {lean}`L` exactly when it fixes {lean}`L` pointwise.*
Mathlib's {name}`AlgEquiv.restrictNormal_eq_one_iff` says this for an {name}`IntermediateField`,
while {name}`AlgEquiv.restrictNormal` itself is already stated for an abstract algebra {lean}`L`, so
only the characterisation needs transporting to a tower $`K \subseteq L \subseteq M`. -/
theorem AlgEquiv.restrictNormal_eq_one_iff_algebraMap (σ : M ≃ₐ[K] M) :
    σ.restrictNormal L = 1 ↔ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ L x, h, AlgEquiv.one_apply]
  · intro h
    ext x
    have hx := AlgEquiv.restrictNormal_commutes σ L x
    rw [h x] at hx
    exact (algebraMap L M).injective hx

/-- An automorphism of $`M/K` comes from an automorphism of $`M/L` exactly when its restriction to
{lean}`L` is the identity. -/
theorem AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one
    (σ : M ≃ₐ[K] M) :
    σ ∈ (AlgEquiv.restrictScalarsHom (S := L) K).range ↔ σ.restrictNormal L = 1 := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff,
    AlgEquiv.restrictNormal_eq_one_iff_algebraMap]

/-- The image of $`\operatorname{Gal}(M/L)` in $`\operatorname{Gal}(M/K)` under restriction of
scalars is the kernel of restriction to {lean}`L`. -/
theorem AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom :
    (AlgEquiv.restrictScalarsHom (S := L) K).range =
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).ker := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.embeddingSubgroup_def,
    AlgEquiv.ker_restrictNormalHom]

/-- Multiplying by an automorphism of $`M/L` does not change the restriction to {lean}`L`. -/
@[simp]
theorem AlgEquiv.restrictNormal_mul_restrictScalars (σ : M ≃ₐ[K] M) (τ : M ≃ₐ[L] M) :
    (σ * τ.restrictScalars K).restrictNormal L = σ.restrictNormal L := by
  ext x
  exact (algebraMap L M).injective (by simp)

/-- *Automorphisms over a normal subextension do not depend on the tower.* For $`L/K` normal, an
automorphism of $`M/K` comes from one of $`M/L` exactly when it fixes the image of {lean}`L` under
some, or equivalently any, {lean}`K`-embedding {lean}`j : L →ₐ[K] M`: all such embeddings have the
same image. -/
theorem AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom (j : L →ₐ[K] M) (σ : M ≃ₐ[K] M) :
    σ ∈ (AlgEquiv.restrictScalarsHom (S := L) K).range ↔ ∀ x, σ (j x) = j x := by
  obtain ⟨τ, rfl⟩ := (IsScalarTower.toAlgHom K L M).exists_comp_eq_of_normal j
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff]
  exact ⟨fun h x ↦ h (τ x), fun h x ↦ by simpa using h (τ.symm x)⟩

end Tower

/-! ### Restriction over a normal base -/

section NormalBase

variable {K Q M F : Type*} [Field K] [Field Q] [Field M] [Field F] [Algebra K Q] [Algebra K M]
  [Algebra K F] [Algebra Q M] [IsScalarTower K Q M] [Algebra Q F] [IsScalarTower K Q F]
  [Normal K Q] [Normal K M]

variable (Q) in
/-- Restriction {lean}`Gal(F/Q) →* Gal(M/Q)` along a {lean}`K`-embedding {lean}`f : M →ₐ[K] F` of a
normal extension $`M/K`, over a normal extension $`Q/K`. The {lean}`Q`-algebra structures of
{lean}`M` and {lean}`F` need not be compatible with {lean}`f`: since $`Q/K` is normal, an
automorphism of $`F/Q` fixes every {lean}`K`-embedded copy of {lean}`Q` in {lean}`F`, in particular
the one inside the image of {lean}`f`. -/
noncomputable def AlgHom.restrictNormalHomOfNormal (f : M →ₐ[K] F) : Gal(F/Q) →* Gal(M/Q) :=
  (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K (S := Q) (A := M))).symm
      |>.toMonoidHom.comp <|
    (f.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)).codRestrict _ fun σ ↦ by
      rw [AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom K Q M
        (IsScalarTower.toAlgHom K Q M)]
      exact fun x ↦ f.toRingHom.injective <| (f.restrictNormalHom_commutes _ _).trans <|
        (AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom K Q F
          (f.comp (IsScalarTower.toAlgHom K Q M)) _).1 ⟨σ, rfl⟩ x

/-- Over {lean}`K`, {lean}`f.restrictNormalHomOfNormal Q σ` is the restriction of {lean}`σ` along
{lean}`f`. -/
@[simp]
theorem AlgHom.restrictScalars_restrictNormalHomOfNormal (f : M →ₐ[K] F) (σ : Gal(F/Q)) :
    (f.restrictNormalHomOfNormal Q σ).restrictScalars K =
      f.restrictNormalHom (σ.restrictScalars K) :=
  -- The defining property of `MonoidHom.ofInjective`, applied to the `codRestrict` value.
  congrArg Subtype.val <| MulEquiv.apply_symm_apply
    (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K (S := Q) (A := M))) _

/-- {lean}`f.restrictNormalHomOfNormal Q σ` is intertwined with {lean}`σ` by {lean}`f`. -/
@[simp]
theorem AlgHom.restrictNormalHomOfNormal_commutes (f : M →ₐ[K] F) (σ : Gal(F/Q)) (x : M) :
    f (f.restrictNormalHomOfNormal Q σ x) = σ (f x) := by
  rw [← AlgEquiv.restrictScalars_apply K, AlgHom.restrictScalars_restrictNormalHomOfNormal,
    AlgHom.restrictNormalHom_commutes, AlgEquiv.restrictScalars_apply]

end NormalBase

/-! ### Relative Galois groups from a restriction square -/

section KerEquiv

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] [Normal K L] {G G' : Type*} [Group G] [Group G']
  (f : G →* G') (e : G ≃* Gal(M/K)) (e' : G' →* Gal(L/K)) (he' : Function.Injective e')
  (hf : ∀ x, AlgEquiv.restrictNormalHom L (e x) = e' (f x))
include he' hf

/-- Under {lean}`e`, the kernel of {lean}`f` maps onto the subgroup
{lean}`TauCeti.embeddingSubgroup K L M` of $`\operatorname{Gal}(M/K)` fixing {lean}`L`. -/
private theorem MonoidHom.map_ker_eq_embeddingSubgroup :
    f.ker.map (e : G →* Gal(M/K)) = TauCeti.embeddingSubgroup K L M := by
  rw [← TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
    AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M]
  ext σ
  obtain ⟨x, rfl⟩ := e.surjective σ
  rw [Subgroup.mem_map, MonoidHom.mem_ker, hf]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, ?_, rfl⟩⟩
  · obtain rfl := e.injective hyx
    simp [MonoidHom.mem_ker.mp hy]
  · exact MonoidHom.mem_ker.mpr (he' (hx.trans e'.map_one.symm))

/-- *The relative Galois group of a restriction square.* Let $`M / L / K` be a tower with $`L / K`
normal, let {lean}`e : G ≃* Gal(M/K)` and let {lean}`e' : G' →* Gal(L/K)` be injective. If a hom
{lean}`f : G →* G'` corresponds under {lean}`e` and {lean}`e'` to restriction
{lean}`Gal(M/K) →* Gal(L/K)`, then {lean}`e` identifies the kernel of {lean}`f` with
$`\operatorname{Gal}(M/L)`. -/
noncomputable def MonoidHom.kerEquivOfRestrictNormalHom : f.ker ≃* Gal(M/L) :=
  ((e.subgroupMap f.ker).trans
    (MulEquiv.subgroupCongr (f.map_ker_eq_embeddingSubgroup e e' he' hf))).trans
    (TauCeti.algEquivEquivEmbeddingSubgroup K L M).symm

/-- Restricting scalars of {lean}`f.kerEquivOfRestrictNormalHom e e' he' hf x` to {lean}`K` recovers
{lean}`e x`. -/
@[simp]
theorem MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom (x : f.ker) :
    (f.kerEquivOfRestrictNormalHom e e' he' hf x).restrictScalars K = e x := by
  rw [← TauCeti.coe_algEquivEquivEmbeddingSubgroup_apply K L M]
  simp [MonoidHom.kerEquivOfRestrictNormalHom]

/-- Pointwise evaluation of {lean}`f.kerEquivOfRestrictNormalHom e e' he' hf` agrees with {lean}`e`.
-/
@[simp]
theorem MonoidHom.kerEquivOfRestrictNormalHom_apply (x : f.ker) (y : M) :
    f.kerEquivOfRestrictNormalHom e e' he' hf x y = e x y := by
  rw [← AlgEquiv.restrictScalars_apply K, f.restrictScalars_kerEquivOfRestrictNormalHom]

/-- *The relative degree of a restriction square.* In the situation of
{name}`MonoidHom.kerEquivOfRestrictNormalHom`, if $`M / L` is Galois then {lean}`Module.finrank L M`
equals {lean}`Nat.card f.ker`. Both return $`0` when $`M / L` is infinite. -/
theorem MonoidHom.finrank_eq_natCard_ker_of_restrictNormalHom [IsGalois L M] :
    Module.finrank L M = Nat.card f.ker := by
  rw [← TauCeti.natCard_embeddingSubgroup K L M,
    ← f.map_ker_eq_embeddingSubgroup e e' he' hf, Subgroup.card_map_of_injective e.injective]

end KerEquiv

/-! ### Restriction to a generated normal subextension -/

section Adjoin

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- *{lean}`σ` restricts to the identity on {lean}`adjoin F S` exactly when it fixes {lean}`S`
pointwise*, for a normal subextension {lean}`adjoin F S` of $`E/F`. -/
theorem AlgEquiv.restrictNormalHom_adjoin_eq_one_iff {S : Set E} [Normal F (adjoin F S)]
    (σ : Gal(E/F)) : AlgEquiv.restrictNormalHom (adjoin F S) σ = 1 ↔ ∀ x ∈ S, σ x = x := by
  rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_eq_one_iff]
  simpa only [AlgEquiv.smul_def] using
    IntermediateField.forall_mem_adjoin_smul_eq_self_iff F (S := S) σ

end Adjoin

/-! ### Automorphisms of the trivial subextension -/

section Bot

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- An intermediate field equal to the base field has only the trivial automorphism, so every
restriction to it is trivial. -/
theorem IntermediateField.subsingleton_algEquiv_of_eq_bot {L : IntermediateField F E}
    (hL : L = ⊥) : Subsingleton Gal(L/F) := by
  refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (hL.le x.property)
  obtain rfl : algebraMap F L c = x := Subtype.ext hc
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

end Bot
