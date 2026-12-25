/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.Topology.Algebra.PointTopology.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational points as Frobenius fixed points over $`\operatorname{Breve}(E)`

Let $`E` be a nonarchimedean local field, $`\operatorname{Breve}(E)` the completion of its maximal
unramified extension and $`\sigma = {}`{name}`TauCeti.MaxUnramifiedCompletion.frobenius` $`E` its
arithmetic Frobenius. For an affine $`E`-scheme $`X = \operatorname{Spec} A`, the Frobenius acts on
$`X(\operatorname{Breve}(E)) = \operatorname{Hom}_E(A, \operatorname{Breve}(E))` by
$`x \mapsto \sigma \circ x`. Since the fixed field of $`\sigma` is $`E`
({name}`TauCeti.MaxUnramifiedCompletion.fixedPoints_frobenius`), a point is fixed by this action
exactly when all its values lie in $`E`, that is, exactly when it comes from $`X(E)`:
$`X(E) = X(\operatorname{Breve}(E))^{\sigma}`. The same holds integrally: for an
$`\mathcal{O}[E]`-algebra $`A`, the $`\mathcal{O}[\operatorname{Breve}(E)]`-valued points fixed by
$`\sigma` are the $`\mathcal{O}[E]`-valued points, because the fixed ring of $`\sigma` on
$`\mathcal{O}[\operatorname{Breve}(E)]` is $`\mathcal{O}[E]`
({name}`TauCeti.MaxUnramifiedCompletion.fixedPoints_integerFrobenius`).

For an affine group $`G = \operatorname{Spec} H`, the action of $`\sigma` is the group endomorphism
{name}`AlgHom.mapValue` σ of $`G(\operatorname{Breve}(E))`, continuous for the point topology
({name}`AlgHom.continuous_mapValue` with
{name}`TauCeti.MaxUnramifiedCompletion.continuous_frobenius`). Its fixed subgroup is the image of
$`G(E)`. Since $`E` is a closed subfield of
{forward_lean (ns := TauCeti.MaxUnramifiedCompletion)}`Breve E`
({name}`TauCeti.MaxUnramifiedCompletion.isClosedEmbedding_algebraMap`), the inclusion
$`G(E) \to G(\operatorname{Breve}(E))` is a closed embedding
({name}`AlgHom.isClosedEmbedding_mapValue`), so $`G(E)` is isomorphic to that fixed subgroup as a
topological group. In the same way the integral points $`\mathcal{G}(\mathcal{O}[E])` of an affine
group over $`\mathcal{O}[E]` are the $`\sigma`-fixed points of
$`\mathcal{G}(\mathcal{O}[\operatorname{Breve}(E)])`. This is how rational and integral points of a
group over a local field are recovered from its points over
{forward_lean (ns := TauCeti.MaxUnramifiedCompletion)}`Breve E`, the setting of the Iwahori–Weyl
group and the Kottwitz homomorphism.

## Main results

* {forward}`TauCeti.MaxUnramifiedCompletion.range_ofId_comp`,
  {forward}`TauCeti.MaxUnramifiedCompletion.range_ofId_comp_integer`: the points of an affine scheme
  with values in $`E` (respectively $`\mathcal{O}[E]`) are the points with values in
  {forward_lean (ns := TauCeti.MaxUnramifiedCompletion)}`Breve E` (respectively
  $`\mathcal{O}[\operatorname{Breve}(E)]`) fixed by $`\sigma`.
* {forward}`TauCeti.MaxUnramifiedCompletion.range_mapValue_ofId`,
  {forward}`TauCeti.MaxUnramifiedCompletion.range_mapValue_ofId_integer`: for an affine group, the
  image of $`G(E)` in $`G(\operatorname{Breve}(E))` (respectively of $`\mathcal{G}(\mathcal{O}[E])`
  in $`\mathcal{G}(\mathcal{O}[\operatorname{Breve}(E)])`) is the subgroup fixed by $`\sigma`.
* {forward}`TauCeti.MaxUnramifiedCompletion.rationalPointsContinuousMulEquiv`:
  $`G(E) \simeq G(\operatorname{Breve}(E))^{\sigma}` as topological groups, with
  {forward (full := TauCeti.MaxUnramifiedCompletion.coe_rationalPointsContinuousMulEquiv)}`coe_rationalPointsContinuousMulEquiv`
  and
  {forward (full := TauCeti.MaxUnramifiedCompletion.algebraMap_rationalPointsContinuousMulEquiv_symm_apply_apply)}`algebraMap_rationalPointsContinuousMulEquiv_symm_apply_apply`
  describing it and its inverse.

## References

* X. He, _Cocenters of p-adic groups, I: Newton decomposition_, Forum Math. Pi 6 (2018), e2,
  §4.3.
* R. E. Kottwitz, _Isocrystals with additional structure. II_, Compositio Math. 109 (1997), §1.1.
-/

public section

open ValuativeRel AlgHom

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! # Points of affine schemes -/

/-- *Rational points are the Frobenius-fixed points.* For an affine {lean}`E`-scheme
$`X = \operatorname{Spec} A`, a point with values in {lean}`Breve E` comes from a point with values
in {lean}`E` exactly when it is fixed by the arithmetic Frobenius $`\sigma`:
$`X(E) = X(\operatorname{Breve}(E))^{\sigma}`.
-/
theorem range_ofId_comp (A : Type*) [Semiring A] [Algebra E A] :
    Set.range (fun x : A →ₐ[E] E ↦ (Algebra.ofId E (Breve E)).comp x) =
      {x : A →ₐ[E] Breve E | (frobenius E : Breve E →ₐ[E] Breve E).comp x = x} :=
  AlgHom.range_comp_left_eq_fixedPoints _ (algebraMap E (Breve E)).injective
    (fixedPoints_frobenius E)

-- The integral statements use `(integerFrobenius E).toAlgHom`: elaborating the coercion of
-- `integerFrobenius E` to `𝒪[Breve E] →ₐ[𝒪[E]] 𝒪[Breve E]` exceeds the default instance-search
-- budget.
/-- *Integral points are the Frobenius-fixed integral points.* For an affine
$`\mathcal{O}[E]`-scheme $`\mathcal{X} = \operatorname{Spec} A`, a point with values in
{lean}`𝒪[Breve E]` comes from a point with values in $`\mathcal{O}[E]` exactly when it is fixed by
the arithmetic Frobenius $`\sigma`:
$`\mathcal{X}(\mathcal{O}[E]) = \mathcal{X}(\mathcal{O}[\operatorname{Breve}(E)])^{\sigma}`. -/
theorem range_ofId_comp_integer (A : Type*) [Semiring A] [Algebra 𝒪[E] A] :
    Set.range (fun x : A →ₐ[𝒪[E]] 𝒪[E] ↦ (Algebra.ofId 𝒪[E] 𝒪[Breve E]).comp x) =
      {x : A →ₐ[𝒪[E]] 𝒪[Breve E] | (integerFrobenius E).toAlgHom.comp x = x} :=
  AlgHom.range_comp_left_eq_fixedPoints _ Valuation.HasExtension.algebraMap_injective
    (fixedPoints_integerFrobenius E)

/-! # Points of affine groups -/

/-- *Rational points of a group are the Frobenius-fixed points.* For an affine group
$`G = \operatorname{Spec} H` over {lean}`E`, the image of $`G(E)` in $`G(\operatorname{Breve}(E))`
is the subgroup fixed by the arithmetic Frobenius $`\operatorname{mapValue}(\sigma)`. -/
theorem range_mapValue_ofId (H : Type*) [Semiring H] [HopfAlgebra E H] :
    (mapValue (H := H) (Algebra.ofId E (Breve E))).range =
      fixedSubgroup (G := WithConv (H →ₐ[E] Breve E))
        (mapValue (frobenius E : Breve E →ₐ[E] Breve E)) :=
  SetLike.ext fun _ ↦
    mem_mrange_mapValue_iff_mapValue_eq (algebraMap E (Breve E)).injective
      (fixedPoints_frobenius E)

/-- *Integral points of a group are the Frobenius-fixed integral points.* For an affine group
$`\mathcal{G} = \operatorname{Spec} H` over $`\mathcal{O}[E]`, the image of
$`\mathcal{G}(\mathcal{O}[E])` in $`\mathcal{G}(\mathcal{O}[\operatorname{Breve}(E)])` is the
subgroup fixed by the arithmetic Frobenius.
-/
theorem range_mapValue_ofId_integer (H : Type*) [Semiring H] [HopfAlgebra 𝒪[E] H] :
    (mapValue (H := H) (Algebra.ofId 𝒪[E] 𝒪[Breve E])).range =
      fixedSubgroup (G := WithConv (H →ₐ[𝒪[E]] 𝒪[Breve E]))
        (mapValue (integerFrobenius E).toAlgHom) :=
  SetLike.ext fun _ ↦
    mem_mrange_mapValue_iff_mapValue_eq Valuation.HasExtension.algebraMap_injective
      (fixedPoints_integerFrobenius E)

variable (H : Type*) [Semiring H] [HopfAlgebra E H]

/-- *$`G(E) = G(\operatorname{Breve}(E))^{\sigma}` as topological groups.* For an affine group
$`G = \operatorname{Spec} H` over {lean}`E`, the inclusion $`G(E) \to G(\operatorname{Breve}(E))` is
an isomorphism of topological groups onto the subgroup fixed by the arithmetic Frobenius, for the
point topologies. -/
noncomputable def rationalPointsContinuousMulEquiv :
    WithConv (H →ₐ[E] E) ≃ₜ*
      fixedSubgroup (G := WithConv (H →ₐ[E] Breve E))
        (mapValue (frobenius E : Breve E →ₐ[E] Breve E)) :=
  let e := (MonoidHom.ofInjective (mapValue_injective (algebraMap E (Breve E)).injective)).trans
    (MulEquiv.subgroupCongr (range_mapValue_ofId E H))
  ContinuousMulEquiv.mk'
    (e.toEquiv.toHomeomorphOfIsInducing
      ((isEmbedding_mapValue (H₁ := H) (ψ := Algebra.ofId E (Breve E))
        (isClosedEmbedding_algebraMap E).isEmbedding).isInducing.codRestrict
        fun x ↦ (range_mapValue_ofId E H) ▸ ⟨x, rfl⟩))
    e.map_mul

/-- The isomorphism {name}`rationalPointsContinuousMulEquiv` is the inclusion of $`G(E)` into
$`G(\operatorname{Breve}(E))`. -/
@[simp]
theorem coe_rationalPointsContinuousMulEquiv (x : WithConv (H →ₐ[E] E)) :
    (rationalPointsContinuousMulEquiv E H x : WithConv (H →ₐ[E] Breve E)) =
      mapValue (Algebra.ofId E (Breve E)) x := by
  simp only [rationalPointsContinuousMulEquiv, ContinuousMulEquiv.coe_mk',
    Equiv.toHomeomorphOfIsInducing_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulEquiv.coe_trans, Function.comp_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- The inverse of {name}`rationalPointsContinuousMulEquiv` sends a Frobenius-fixed point of
$`G(\operatorname{Breve}(E))` to the point of $`G(E)` whose values map to its values in
{lean}`Breve E`. -/
@[simp]
theorem algebraMap_rationalPointsContinuousMulEquiv_symm_apply_apply
    (y : fixedSubgroup (G := WithConv (H →ₐ[E] Breve E))
      (mapValue (frobenius E : Breve E →ₐ[E] Breve E))) (h : H) :
    algebraMap E (Breve E) (((rationalPointsContinuousMulEquiv E H).symm y).ofConv h) =
      (y : WithConv (H →ₐ[E] Breve E)).ofConv h := by
  conv_rhs => rw [← (rationalPointsContinuousMulEquiv E H).apply_symm_apply y]
  rw [coe_rationalPointsContinuousMulEquiv, mapValue_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply, Algebra.ofId_apply]

end TauCeti.MaxUnramifiedCompletion
