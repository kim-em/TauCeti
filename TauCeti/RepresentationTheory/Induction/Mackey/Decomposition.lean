/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
public import TauCeti.RepresentationTheory.Induction.Transitivity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mackey decomposition as an isomorphism of representations

Let $`H` and $`K` be subgroups of a group $`G` and let $`A` be a representation of $`H` over a
commutative ring $`k`. Restricting the induced representation $`\operatorname{Ind}_H^G A` to $`K`
splits it as a direct sum over the double cosets $`K \backslash G / H`:

$`\operatorname{Res}_K(\operatorname{Ind}_H^G A) \cong \bigoplus_{KsH \in K \backslash G / H} \operatorname{Ind}_{K \sqcap sHs^{-1}}^K(\operatorname{Res}({}^s A))`,

where $`s` is the chosen representative {name}`Quotient.out` of each double coset. This file proves
that decomposition as a natural isomorphism in $`\operatorname{Rep}(k, K)`, refining the character
form {name}`TauCeti.character_resFDRep_indFDRep_mackey`. No finiteness is assumed: Mathlib's induced
representation is compactly supported, so the decomposition holds for arbitrary $`G`, $`H` and $`K`.

The summands are {forward}`Rep.mackeySummand`, which are Mathlib's {name}`Rep.ind` of the
restriction of $`A` along {name}`TauCeti.mackeyToH`, the map $`K \sqcap sHs^{-1} \to H`,
$`y \mapsto s^{-1} y s`; as for the
finite-dimensional {name}`TauCeti.mackeySummand`, this is the restriction of the conjugate
representation $`{}^s A` to the Mackey subgroup ({forward}`Rep.mackeySummand_eq_ind_res_conjRep`).

In Mathlib's convention $`\operatorname{Ind}_H^G A` is the space of coinvariants
$`(k[G] \otimes A)_H`, with $`[\![ h g \otimes h a ]\!] = [\![ g \otimes a ]\!]` for $`h \in H`, and
$`x \in G` acts by $`[\![ g \otimes a ]\!] \mapsto [\![ g x^{-1} \otimes a ]\!]`. The summand of the
representative $`s` is included through {forward}`Rep.mackeyInclusion`.

## Main definitions

* {forward}`Rep.mackeySummand`: the summand
  $`\operatorname{Ind}_{K \sqcap sHs^{-1}}^K(\operatorname{Res}({}^s A))` in
  $`\operatorname{Rep}(k, K)`.
* {forward}`Rep.mackeyInclusion`: its embedding into
  $`\operatorname{Res}_K(\operatorname{Ind}_H^G A)`.
* {forward}`Rep.mackeyDirectSum`: the direct sum of the summands over $`K \backslash G / H`, and
  {forward}`Rep.mackeySummandFunctor`, {forward}`Rep.mackeyDirectSumFunctor`, the same
  constructions as functors of $`A`.
* {forward}`Rep.mackeyDecomposition`: *the Mackey decomposition*
  $`\operatorname{Res}_K(\operatorname{Ind}_H^G A) \cong \bigoplus_{KsH} \operatorname{Ind}_{K \sqcap sHs^{-1}}^K(\operatorname{Res}({}^s A))`.
* {forward}`Rep.mackeyDecompositionNatIso`: the decomposition as a natural isomorphism of functors
  $`\operatorname{Rep}(k, H) \to \operatorname{Rep}(k, K)`.

## Main statements

* {forward}`Rep.mackeySummand_eq_ind_res_conjRep`: the summand is induced from the restriction of
  the conjugate representation $`{}^s A`.
* {forward}`Rep.mackeyDecomposition_hom_hom_apply_mk` and
  {forward}`Rep.mackeyDecomposition_inv_hom_apply_lof`: the two directions of the decomposition on
  generators.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Section 7.3.
* C. W. Curtis, I. Reiner, _Methods of Representation Theory, Vol. I_, Section 10.
-/

public section

open CategoryTheory DirectSum Representation
open scoped Pointwise

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] {H K : Subgroup G}

/-- The classical decidable equality on $`K \backslash G / H`, used throughout this file: a double
coset quotient carries no canonical one, and {name}`DirectSum.lof` and
{name}`DirectSum.linearMap_ext` need it. -/
noncomputable local instance decidableEqDoubleCosetQuotient :
    DecidableEq (DoubleCoset.Quotient (K : Set G) (H : Set G)) :=
  Classical.decEq _

section Summand

variable (H K) in
/-- *The Mackey summand* attached to $`s : G`, as a representation of {lean}`K`: the representation
{lean}`A` of {lean}`H`, pulled back to the Mackey subgroup $`K \sqcap sHs^{-1}` along
$`y \mapsto s^{-1} y s`, and induced up to {lean}`K`. This is
$`\operatorname{Ind}_{K \sqcap sHs^{-1}}^K(\operatorname{Res}({}^s A))`
({forward}`Rep.mackeySummand_eq_ind_res_conjRep`); {name}`TauCeti.mackeySummand` is its
finite-dimensional counterpart. -/
noncomputable abbrev mackeySummand (s : G) (A : Rep.{u} k H) : Rep.{u} k K :=
  ind ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype
    (res (TauCeti.mackeyToH s H K) A)

/-- The Mackey summand is the conjugate representation $`{}^s A`, restricted along the inclusion of
the Mackey subgroup into $`sHs^{-1}` and induced up to {lean}`K`. The remaining restriction is along
the identification of $`K \sqcap sHs^{-1}` with its copy inside {lean}`K`. -/
theorem mackeySummand_eq_ind_res_conjRep (s : G) (A : Rep.{u} k H) :
    mackeySummand H K s A =
      ind ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype
        (res (Subgroup.subgroupOfEquivOfLe
            (TauCeti.mackeySubgroup_le_right (s := s) (H := H) (K := K))).toMonoidHom
          (res (TauCeti.mackeyToConjH s H K) (TauCeti.conjRep s A))) := by
  have e : TauCeti.mackeyToH s H K =
      ((TauCeti.conjSubgroupEquiv s H).toMonoidHom.comp (TauCeti.mackeyToConjH s H K)).comp
        (Subgroup.subgroupOfEquivOfLe TauCeti.mackeySubgroup_le_right).toMonoidHom :=
    MonoidHom.ext fun y ↦ Subtype.ext (by simp)
  rw [← TauCeti.res_obj_eq_conjRep, mackeySummand, e]
  rfl

variable (K) in
/-- The embedding of the Mackey summand at {lean}`s` into
$`\operatorname{Res}_K(\operatorname{Ind}_H^G A)`,
$`[\![ u \otimes a ]\!] \mapsto [\![ s^{-1} u \otimes a ]\!]`
({forward}`Rep.mackeyInclusion_hom_apply_mk`). It is the morphism corresponding under the
induction--restriction adjunction to $`a \mapsto [\![ s^{-1} \otimes a ]\!]`. -/
noncomputable def mackeyInclusion (s : G) (A : Rep.{u} k H) :
    mackeySummand H K s A ⟶ res K.subtype (ind H.subtype A) :=
  (indResHomEquiv _ _ _).symm <| ofHom
    ⟨IndV.mk H.subtype A.ρ s⁻¹, fun m ↦ LinearMap.ext fun a ↦ by
      -- The two sides are the restricted actions on `mackeySummand` and on `Rep.res K.subtype`,
      -- both of which are `Representation.ind` by definition of `Rep.res` and `Rep.ind`; `rw`
      -- cannot reach inside those sealed wrappers, so the goal is restated definitionally.
      change IndV.mk H.subtype A.ρ s⁻¹ (A.ρ (TauCeti.mackeyToH s H K m) a) =
        Representation.ind H.subtype A.ρ ((m : K) : G) (IndV.mk H.subtype A.ρ s⁻¹ a)
      rw [Representation.indV_mk_apply_eq_ind, Subgroup.coe_subtype, TauCeti.coe_mackeyToH_apply]
      simp [mul_assoc]⟩

-- The public generator-evaluation lemmas in this file deliberately are not simp lemmas: their
-- `IndV.mk` arguments unfold under simp, so `@[simp]` would violate the `simpNF` linter.
/-- The embedding of the Mackey summand on generators:
$`[\![ u \otimes a ]\!] \mapsto [\![ s^{-1} u \otimes a ]\!]`. -/
theorem mackeyInclusion_hom_apply_mk (s : G) (A : Rep.{u} k H) (u : K) (a : A) :
    (mackeyInclusion K s A).hom (IndV.mk _ _ u a) = IndV.mk H.subtype A.ρ (s⁻¹ * u) a := by
  simp [mackeyInclusion]

variable (H K) in
/-- The direct sum of the Mackey summands over the double cosets $`K \backslash G / H`, each built
from the chosen representative {name}`Quotient.out`. -/
noncomputable abbrev mackeyDirectSum (A : Rep.{u} k H) : Rep.{u} k K :=
  of (directSum fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
    (mackeySummand H K D.out A).ρ)

variable (H K) in
/-- The Mackey summand at {lean}`s` as a functor of the representation of {lean}`H`: restriction
along {name}`TauCeti.mackeyToH` followed by induction up to {lean}`K`. -/
noncomputable abbrev mackeySummandFunctor (s : G) : Rep.{u} k H ⥤ Rep.{u} k K :=
  resFunctor (TauCeti.mackeyToH s H K) ⋙
    indFunctor k ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype

variable (H K) in
/-- The direct sum of the Mackey summands, as a functor of the representation of {lean}`H`: it sends
$`A` to {name}`Rep.mackeyDirectSum` of $`H`, $`K` and $`A`
({forward}`Rep.mackeyDirectSumFunctor_obj`) and on morphisms it
applies {name}`Rep.mackeySummandFunctor` in each summand
({forward}`Rep.mackeyDirectSumFunctor_map_hom_lof`). -/
-- The body must be exposed because `(mackeyDirectSumFunctor H K).obj A` is otherwise opaque, so
-- even the exported object-characterization lemma below cannot be stated and proved.
@[expose]
noncomputable def mackeyDirectSumFunctor : Rep.{u} k H ⥤ Rep.{u} k K where
  obj A := mackeyDirectSum H K A
  map f := ofHom ⟨DirectSum.lmap fun D ↦
      ((mackeySummandFunctor H K D.out).map f).hom.toLinearMap,
    fun x ↦ by
      refine DirectSum.linearMap_ext k fun D ↦ LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, directSum_apply, DirectSum.lmap_lof]
      exact congrArg (DirectSum.lof k _ _ D) (hom_comm_apply _ x y)⟩
  map_id A := by
    -- `h` is stated for an arbitrary `s : G` rather than directly for `D.out`, whose summand
    -- types are too costly to elaborate; `simp only` instantiates it at `D.out` below.
    have h (s : G) :
        ((mackeySummandFunctor H K s).map (𝟙 A)).hom.toLinearMap = LinearMap.id := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    refine hom_ext (IntertwiningMap.ext ?_)
    -- The `map` field above is being defined, so no `_map` lemma exists yet; strip the `Rep.ofHom`
    -- wrapper around it to expose the `DirectSum.lmap`.  (A `change` to that form works too, but
    -- unifying its placeholder through the wrappers is several times slower.)
    dsimp only [hom_ofHom]
    simp only [h, DirectSum.lmap_id]
    rfl
  map_comp {A B C} f g := by
    have h (s : G) :
        ((mackeySummandFunctor H K s).map (f ≫ g)).hom.toLinearMap =
          ((mackeySummandFunctor H K s).map g).hom.toLinearMap ∘ₗ
            ((mackeySummandFunctor H K s).map f).hom.toLinearMap := by
      rw [CategoryTheory.Functor.map_comp]
      rfl
    refine hom_ext (IntertwiningMap.ext ?_)
    -- As for `map_id`: the `map` field is under definition, so the `Rep.ofHom` and
    -- `IntertwiningMap` wrappers are stripped by their `dsimp` lemmas.
    dsimp only [hom_comp, hom_ofHom, IntertwiningMap.comp_toLinearMap]
    simp only [h, DirectSum.lmap_comp]

/-- The direct sum functor sends a representation of {lean}`H` to the direct sum of its Mackey
summands. -/
@[simp]
theorem mackeyDirectSumFunctor_obj (A : Rep.{u} k H) :
    (mackeyDirectSumFunctor H K).obj A = mackeyDirectSum H K A :=
  rfl

/-- The direct sum of the Mackey summands acts summandwise on morphisms: on the generator
$`[\![ u \otimes a ]\!]` of the summand of {lean}`D` it is $`[\![ u \otimes f(a) ]\!]` in the
summand of {lean}`D`. -/
theorem mackeyDirectSumFunctor_map_hom_lof {A B : Rep.{u} k H} (f : A ⟶ B)
    (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) (u : K) (a : A) :
    ((mackeyDirectSumFunctor H K).map f).hom
        (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type u)) D
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a)) =
      DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
        (fun D ↦ (mackeySummand H K D.out B : Type u)) D
        (IndV.mk _ (B.ρ.comp (TauCeti.mackeyToH D.out H K)) u (f.hom a)) := by
  exact (DirectSum.lmap_lof _ _ _).trans rfl

end Summand

section Decomposition

/- The inverse is assembled from the summand inclusions, which send `⟦u ⊗ₜ a⟧` to
`⟦s⁻¹ u ⊗ₜ a⟧`.  The forward map sends `⟦h s⁻¹ u ⊗ₜ a⟧` to `⟦u ⊗ₜ h⁻¹ a⟧` in the
summand of `KsH`.  Its construction below factors each `g` as `h s⁻¹ u` and proves that the
result is independent of the factorization. -/

/-- Every $`g : G` factors as $`h s^{-1} u` with $`h \in H`, $`u \in K`, and $`s` the chosen
representative of the double coset $`K g^{-1} H`. -/
private theorem exists_eq_mul_out_inv_mul (g : G) :
    ∃ h : H, ∃ u : K, g = h * ((DoubleCoset.mk K H g⁻¹).out)⁻¹ * u := by
  obtain ⟨u, hu, h, hh, e⟩ :=
    DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk K H g⁻¹))
  refine ⟨⟨h, hh⟩⁻¹, ⟨u, hu⟩⁻¹, ?_⟩
  generalize (DoubleCoset.mk K H g⁻¹).out = s at e ⊢
  rw [← inv_inv g, e]
  simp only [InvMemClass.coe_inv]
  group

variable (A : Rep.{u} k H)

/-- The component in the summand of {lean}`D` of an element $`g = h s^{-1} u` (with $`s` =
{lean}`D.out`), as a linear map $`a \mapsto [\![ u \otimes h^{-1} a ]\!]`, computed from a chosen
factorization. -/
private noncomputable def mackeyComponent (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (g : G) (hg : ∃ h : H, ∃ u : K, g = h * D.out⁻¹ * u) :
    A →ₗ[k] mackeySummand H K D.out A :=
  IndV.mk _ _ hg.choose_spec.choose ∘ₗ A.ρ hg.choose⁻¹

/-- The component does not depend on the chosen factorization $`g = h s^{-1} u`: two factorizations
differ by an element of the Mackey subgroup, which the coinvariants relation absorbs. -/
private theorem mackeyComponent_eq (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (g : G) (hg : ∃ h : H, ∃ u : K, g = h * D.out⁻¹ * u) (h : H) (u : K)
    (e : g = h * D.out⁻¹ * u) (a : A) :
    mackeyComponent A D g hg a =
      IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u (A.ρ h⁻¹ a) := by
  set h' := hg.choose
  set u' := hg.choose_spec.choose
  have e' : g = h' * D.out⁻¹ * u' := hg.choose_spec.choose_spec
  have hconj : (h' : G)⁻¹ * h = D.out⁻¹ * ((u' : G) * (u : G)⁻¹) * D.out := by
    have e'' : (h : G) * D.out⁻¹ * u = h' * D.out⁻¹ * u' := e.symm.trans e'
    calc (h' : G)⁻¹ * h = (h' : G)⁻¹ * (h * D.out⁻¹ * u) * (u : G)⁻¹ * D.out := by group
      _ = (h' : G)⁻¹ * (h' * D.out⁻¹ * u') * (u : G)⁻¹ * D.out := by rw [e'']
      _ = _ := by group
  have hm : u' * u⁻¹ ∈ (TauCeti.mackeySubgroup D.out H K).subgroupOf K := by
    rw [Subgroup.mem_subgroupOf, TauCeti.mem_mackeySubgroup_iff, Subgroup.coe_mul,
      InvMemClass.coe_inv]
    exact ⟨K.mul_mem u'.property (K.inv_mem u.property), hconj ▸ H.mul_mem
        (H.inv_mem h'.property) h.property⟩
  have key := TauCeti.indV_mk_apply_inv
    ((TauCeti.mackeySubgroup D.out H K).subgroupOf K).subtype
    (A.ρ.comp (TauCeti.mackeyToH D.out H K)) ⟨_, hm⟩ u (A.ρ h'⁻¹ a)
  have hu : ((TauCeti.mackeySubgroup D.out H K).subgroupOf K).subtype ⟨_, hm⟩ * u = u' := by
    simp
  have hH : TauCeti.mackeyToH D.out H K ⟨_, hm⟩⁻¹ * h'⁻¹ = h⁻¹ := by
    ext
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_inv, TauCeti.coe_mackeyToH_apply]
    rw [← hconj]
    group
  rw [hu] at key
  simp only [MonoidHom.coe_comp, Function.comp_apply, ← mul_apply_eq_comp, ← map_mul,
    hH] at key
  rw [key]
  rfl

/-- The forward map of the Mackey decomposition on the generators $`[\![ g \otimes a ]\!]`, as a
family of linear maps indexed by {lean}`g`. -/
private noncomputable def mackeyDecompAux (g : G) :
    A →ₗ[k] mackeyDirectSum H K A :=
  (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
    (fun D ↦ (mackeySummand H K D.out A : Type u)) (DoubleCoset.mk K H g⁻¹)).comp
    (mackeyComponent A (DoubleCoset.mk K H g⁻¹) g (exists_eq_mul_out_inv_mul g))

private theorem mackeyDecompAux_eq (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (h : H) (u : K) (a : A) :
    mackeyDecompAux A ((h : G) * D.out⁻¹ * u) a =
      DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
        (fun D ↦ (mackeySummand H K D.out A : Type u)) D
        (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u (A.ρ h⁻¹ a)) := by
  have hD : DoubleCoset.mk K H ((h : G) * D.out⁻¹ * u)⁻¹ = D :=
    ((DoubleCoset.eq.mpr ⟨(u : G)⁻¹, K.inv_mem u.property, (h : G)⁻¹, H.inv_mem h.property,
        by group⟩).symm).trans
      (DoubleCoset.out_eq' D)
  -- Generalize the double coset of `g⁻¹` so that it can be identified with `D`.
  have key : ∀ (D' : DoubleCoset.Quotient (K : Set G) (H : Set G)) (_ : D' = D)
      (hg : ∃ h' : H, ∃ u' : K, (h : G) * D.out⁻¹ * u = h' * D'.out⁻¹ * u'),
      DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type u)) D'
          (mackeyComponent A D' _ hg a) =
        DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type u)) D
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u (A.ρ h⁻¹ a)) := by
    rintro _ rfl hg
    rw [mackeyComponent_eq A _ _ hg h u rfl]
  exact key _ hD _

private theorem mackeyDecompAux_mul (h₀ : H) (g : G) (a : A) :
    mackeyDecompAux (K := K) A (h₀ * g) (A.ρ h₀ a) = mackeyDecompAux (K := K) A g a := by
  obtain ⟨h, u, e⟩ := exists_eq_mul_out_inv_mul (H := H) (K := K) g
  generalize DoubleCoset.mk K H g⁻¹ = D at e
  subst e
  rw [← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, mackeyDecompAux_eq, mackeyDecompAux_eq,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

/-- Evaluating the linear map out of $`k[G] \otimes A` assembled from a family
{lean}`f : G → (A →ₗ[k] W)`. The codomain is generic, so that rewriting does not have to see through
{name}`DoubleCoset.Quotient`. -/
private theorem lift_single_tmul {W : Type*} [AddCommGroup W] [Module k W] (f : G → A →ₗ[k] W)
    (g : G) (a : A) :
    TensorProduct.lift ((Finsupp.lift _ k G f) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
      (MonoidAlgebra.single g 1 ⊗ₜ a) = f g a := by
  simp

/-- The forward map of the Mackey decomposition, as a linear map. -/
private noncomputable def indToMackeySum :
    IndV H.subtype A.ρ →ₗ[k] mackeyDirectSum H K A :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k G fun g ↦ mackeyDecompAux A g) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun h₀ ↦ by
    refine TensorProduct.ext (MonoidAlgebra.lhom_ext' fun g ↦
      LinearMap.ext_ring (LinearMap.ext fun a ↦ ?_))
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
      MonoidAlgebra.lsingle_apply, tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
      ofMulAction_single]
    rw [lift_single_tmul, lift_single_tmul]
    exact mackeyDecompAux_mul A h₀ g a

private theorem indToMackeySum_mk (g : G) (a : A) :
    indToMackeySum (K := K) A (IndV.mk _ _ g a) = mackeyDecompAux A g a :=
  lift_single_tmul A _ g a

/-- The inverse map of the Mackey decomposition, as a linear map. -/
private noncomputable def mackeySumToInd : mackeyDirectSum H K A →ₗ[k] IndV H.subtype A.ρ :=
  DirectSum.toModule k _ _ fun D ↦ (mackeyInclusion K D.out A).hom.toLinearMap

private theorem mackeySumToInd_lof (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) (u : K)
    (a : A) :
    mackeySumToInd A (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
        (fun D ↦ (mackeySummand H K D.out A : Type u)) D
        (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a)) =
      IndV.mk H.subtype A.ρ (D.out⁻¹ * u) a := by
  rw [mackeySumToInd, DirectSum.toModule_lof]
  exact mackeyInclusion_hom_apply_mk _ _ _ _

private theorem mackeySumToInd_comp_ρ (x : K) :
    mackeySumToInd A ∘ₗ (mackeyDirectSum H K A).ρ x =
      (res K.subtype (ind H.subtype A)).ρ x ∘ₗ mackeySumToInd A := by
  refine DirectSum.linearMap_ext k fun D ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, directSum_apply,
    DirectSum.lmap_lof, mackeySumToInd, DirectSum.toModule_lof]
  exact hom_comm_apply (mackeyInclusion K D.out A) x y

private theorem indToMackeySum_comp_mackeySumToInd :
    indToMackeySum (K := K) A ∘ₗ mackeySumToInd A = LinearMap.id := by
  refine DirectSum.linearMap_ext k fun D ↦ IndV.hom_ext _ _ fun u ↦ LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
  have e : (D.out⁻¹ * u : G) = ((1 : H) : G) * D.out⁻¹ * u := by simp
  -- `rw` cannot abstract terms whose type mentions `D.out`, so the steps are chained by hand.
  exact (congrArg (indToMackeySum A) ((mackeySumToInd_lof A D u a).trans
    (congrArg (fun x ↦ IndV.mk H.subtype A.ρ x a) e))).trans
    ((indToMackeySum_mk A _ a).trans ((mackeyDecompAux_eq A D 1 u a).trans
      (by rw [inv_one, map_one, one_apply_eq_self]; rfl)))

private theorem mackeySumToInd_comp_indToMackeySum :
    mackeySumToInd A ∘ₗ indToMackeySum (K := K) A = LinearMap.id := by
  refine IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun a ↦ ?_
  obtain ⟨h, u, e⟩ := exists_eq_mul_out_inv_mul (H := H) (K := K) g
  generalize DoubleCoset.mk K H g⁻¹ = D at e
  subst e
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
  -- `rw` cannot abstract terms whose type mentions `D.out`, so the steps are chained by hand.
  exact (congrArg (mackeySumToInd A)
    ((indToMackeySum_mk A _ a).trans (mackeyDecompAux_eq A D h u a))).trans
    ((mackeySumToInd_lof A D u _).trans ((TauCeti.indV_mk_apply_inv H.subtype A.ρ h _ a).trans
      (congrArg (fun x ↦ IndV.mk H.subtype A.ρ x a) (mul_assoc _ _ _).symm)))

/-- *The Mackey decomposition formula.* For subgroups {lean}`H` and {lean}`K` of {lean}`G` and a
representation {lean}`A` of {lean}`H`, restricting the induced representation
$`\operatorname{Ind}_H^G A` to {lean}`K` gives the direct sum, over the double cosets
$`K \backslash G / H`, of the Mackey summands
$`\operatorname{Ind}_{K \sqcap sHs^{-1}}^K(\operatorname{Res}({}^s A))` at the chosen
representatives $`s`.

On generators, $`[\![ h s^{-1} u \otimes a ]\!] \mapsto [\![ u \otimes h^{-1} a ]\!]` in the summand
of $`KsH` ({forward}`Rep.mackeyDecomposition_hom_hom_apply_mk`), and backwards
$`[\![ u \otimes a ]\!] \mapsto [\![ s^{-1} u \otimes a ]\!]`
({forward}`Rep.mackeyDecomposition_inv_hom_apply_lof`). It is natural in {lean}`A`
({forward}`Rep.mackeyDecompositionNatIso`). -/
noncomputable def mackeyDecomposition :
    res K.subtype (ind H.subtype A) ≅ mackeyDirectSum H K A :=
  (mkIso (Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (mackeySumToInd A) (indToMackeySum A)
      (mackeySumToInd_comp_indToMackeySum A) (indToMackeySum_comp_mackeySumToInd A))
    (mackeySumToInd_comp_ρ A))).symm

/-- The Mackey decomposition on generators:
$`[\![ h s^{-1} u \otimes a ]\!] \mapsto [\![ u \otimes h^{-1} a ]\!]` in the summand of the double
coset {lean}`D`, where $`s` = {lean}`D.out`, $`h \in H` and $`u \in K`. Every element of {lean}`G`
can be written in this form for a unique {lean}`D`. -/
theorem mackeyDecomposition_hom_hom_apply_mk (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (h : H) (u : K) (a : A) :
    (mackeyDecomposition A).hom.hom (IndV.mk H.subtype A.ρ (h * D.out⁻¹ * u) a) =
      DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
        (fun D ↦ (mackeySummand H K D.out A : Type u)) D
        (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u (A.ρ h⁻¹ a)) :=
  (indToMackeySum_mk A _ a).trans (mackeyDecompAux_eq A D h u a)

/-- The inverse of the Mackey decomposition on generators:
$`[\![ u \otimes a ]\!] \mapsto [\![ s^{-1} u \otimes a ]\!]` from the summand of the double coset
{lean}`D`, where $`s` = {lean}`D.out`. It is {name}`Rep.mackeyInclusion` on each summand. -/
theorem mackeyDecomposition_inv_hom_apply_lof
    (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) (u : K) (a : A) :
    (mackeyDecomposition A).inv.hom
        (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type u)) D
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a)) =
      IndV.mk H.subtype A.ρ (D.out⁻¹ * u) a :=
  mackeySumToInd_lof A D u a

variable (H K) in
/-- *The Mackey decomposition, naturally in the representation*: the functor
$`A \mapsto \operatorname{Res}_K(\operatorname{Ind}_H^G A)` is naturally isomorphic to the direct
sum of the Mackey summands. -/
noncomputable def mackeyDecompositionNatIso :
    indFunctor k H.subtype ⋙ resFunctor K.subtype ≅
      mackeyDirectSumFunctor H K :=
  (NatIso.ofComponents (fun A ↦ (mackeyDecomposition A).symm) fun {A B} f ↦ by
    refine hom_ext (IntertwiningMap.ext (DirectSum.linearMap_ext k fun D ↦
      IndV.hom_ext _ _ fun u ↦ LinearMap.ext fun a ↦ ?_))
    -- Both composites are `LinearMap.comp`s of the `IntertwiningMap` underlying a morphism of
    -- `Rep k K`; since `Rep.comp`, `Rep.res` and `Iso.symm` are sealed, no rewrite strips those
    -- wrappers, so the goal is restated definitionally as an equation between the maps applied to
    -- the generator `⟦u ⊗ₜ a⟧` of the summand of `D`.
    change (mackeyDecomposition B).inv.hom (((mackeyDirectSumFunctor H K).map f).hom
        (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type u)) D
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a))) =
      ((indFunctor k H.subtype ⋙ resFunctor K.subtype).map f).hom
        ((mackeyDecomposition A).inv.hom
          (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
            (fun D ↦ (mackeySummand H K D.out A : Type u)) D
            (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a)))
    rw [mackeyDecomposition_inv_hom_apply_lof, mackeyDirectSumFunctor_map_hom_lof,
      mackeyDecomposition_inv_hom_apply_lof]
    rfl).symm

/-- The components of {name}`Rep.mackeyDecompositionNatIso` are the Mackey decompositions. -/
@[simp]
theorem mackeyDecompositionNatIso_app (A : Rep.{u} k H) :
    (mackeyDecompositionNatIso H K).app A = mackeyDecomposition A :=
  (rfl)

end Decomposition

end Rep
