/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Inflation
import TauCeti.RepresentationTheory.Induction.Transitivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Harish-Chandra induction and restriction

Let $`P` be a subgroup of a group $`G` and let $`\pi`, a group homomorphism from $`P` to $`L`, be a
surjective homomorphism with kernel $`U`. The motivating case is a parabolic subgroup
$`P = L \ltimes U` of a finite reductive group, with $`\pi` the projection onto its Levi factor
$`L`. For any commutative coefficient ring $`k`:

* *Harish-Chandra induction* $`R^G_{L\subset P}` inflates a representation of $`L` to $`P` along
  $`\pi` and induces it to $`G`:
  $`R^G_{L\subset P}(M) = \operatorname{Ind}_P^G(\operatorname{Inf}_L^P(M))`;
* *Harish-Chandra restriction* $`\cdot R^G_{L\subset P}` restricts a representation of $`G` to $`P`
  and takes $`U`-invariants, on which $`L \simeq_{*} P / U` acts:
  $`\cdot R^G_{L\subset P}(N) = N^U`.

Inflation is restriction along $`\pi`, Mathlib's {name}`Rep.resFunctor` applied to π, and induction
is Mathlib's {name}`Rep.indFunctor`, so $`R^G_{L\subset P}(M)` is the module
$`k[G] \otimes_{k[P]} M`. This file proves that the two functors are adjoint on both sides:

* $`R^G_{L\subset P} \dashv {}^*R^G_{L\subset P}` for every subgroup $`P` and every coefficient
  ring, composing Frobenius reciprocity $`\operatorname{Ind} \dashv \operatorname{Res}` with the
  adjunction between inflation and invariants;
* $`{}^*R^G_{L\subset P} \dashv R^G_{L\subset P}` when $`P` has finite index and $`U` is finite of
  order invertible in $`k`, composing $`\operatorname{Res} \dashv \operatorname{Ind}` for finite
  index with the averaging adjunction between invariants and inflation.

Harish-Chandra induction is always exact; Harish-Chandra restriction is left exact, and it is
exact when $`U` is finite of order invertible in $`k`. Harish-Chandra induction preserves all
colimits and all finite limits, for every subgroup $`P` and every coefficient ring: inflation is
exact, and induction from a subgroup is exact because $`k[G]` is free over $`k[P]`. Harish-Chandra
restriction preserves all limits, and it preserves all colimits when $`U` is finite of order
invertible in $`k`, by the averaging projection onto $`U`-invariants.

For a finite reductive group in characteristic $`p`, the unipotent radical $`U` is a $`p`-group, so
the second adjunction and the exactness of restriction apply whenever $`p` is invertible in $`k`.

## Main definitions

* {forward}`Rep.harishChandraInd` (with arguments k, P, π): Harish-Chandra induction
  $`\operatorname{Rep}(k, L) \to \operatorname{Rep}(k, G)`.
* {forward}`Rep.harishChandraRes` (with arguments k, P, π, hπ): Harish-Chandra restriction
  $`\operatorname{Rep}(k, G) \to \operatorname{Rep}(k, L)`.
* {forward}`Rep.harishChandraIndResAdjunction` (with arguments k, P, π, hπ):
  $`R^G_{L\subset P} \dashv {}^*R^G_{L\subset P}`.
* {forward}`Rep.harishChandraResIndAdjunction` (with arguments k, P, π, hπ):
  $`{}^*R^G_{L\subset P} \dashv R^G_{L\subset P}`, for $`P` of finite index and $`\ker \pi` finite
  of invertible order.

## Main statements

* {forward}`Rep.isLeftAdjoint_harishChandraRes`, {forward}`Rep.isRightAdjoint_harishChandraInd`: for
  $`P` of finite index and $`\ker \pi` finite of order a unit in $`k`, Harish-Chandra restriction is
  a left adjoint and Harish-Chandra induction is a right adjoint.
* {forward}`Rep.harishChandraInd_preservesColimits`,
  {forward}`Rep.harishChandraInd_preservesFiniteLimits`: Harish-Chandra induction is exact.
* {forward}`Rep.harishChandraRes_preservesLimits`,
  {forward}`Rep.harishChandraRes_preservesColimits`: Harish-Chandra restriction preserves limits,
  and it is exact when $`\ker \pi` is finite of invertible order.

## References

* O. Dudas and J. Michel, _Lectures on finite reductive groups and their representations_
  (2015), §7.
* R. B. Howlett and G. I. Lehrer, *On Harish-Chandra induction and restriction for modules of
  Levi subgroups*, J. Algebra *165* (1994), 172–183.
* F. Digne and J. Michel, _Representations of Finite Groups of Lie Type_, 2nd ed. (2020).
-/

public section

open CategoryTheory Limits

universe w u v v'

namespace Rep

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (P : Subgroup G)
  {L : Type v'} [Group L] (π : P →* L) (hπ : Function.Surjective π)

/-- *Harish-Chandra induction* $`R^G_{L\subset P}`: a representation of {lean}`L` is inflated to
{lean}`P` along {lean}`π : P →* L` and induced from {lean}`P` to {lean}`G`.

The body is exposed so that $`R^G_{L\subset P}(M)` unfolds to the induced
representation $`\operatorname{Ind}_P^G(\operatorname{Res}_\pi(M))`. -/
@[expose]
noncomputable def harishChandraInd : Rep.{max w u v} k L ⥤ Rep.{max w u v} k G :=
  resFunctor π ⋙ indFunctor k P.subtype

/-- *Harish-Chandra restriction* $`\cdot R^G_{L\subset P}`: a representation of {lean}`G` is
restricted to {lean}`P`, and {lean}`L` acts on its $`\ker \pi`-invariants through
{lean}`P ⧸ π.ker ≃* L`.

The body is exposed so that $`{}^*R^G_{L\subset P}(N)` unfolds to the submodule
$`N^{\ker \pi}` of $`N`. -/
@[expose]
noncomputable def harishChandraRes : Rep.{max w u v} k G ⥤ Rep.{max w u v} k L :=
  resFunctor P.subtype ⋙ kerInvariantsFunctor k π hπ

@[simp]
theorem harishChandraInd_obj (M : Rep.{max w u v} k L) :
    (harishChandraInd k P π).obj M = ind P.subtype (res π M) :=
  (rfl)

@[simp]
theorem harishChandraInd_map {M M' : Rep.{max w u v} k L} (f : M ⟶ M') :
    (harishChandraInd k P π).map f = indMap P.subtype ((resFunctor π).map f) :=
  (rfl)

@[simp]
theorem harishChandraRes_obj (N : Rep.{max w u v} k G) :
    (harishChandraRes k P π hπ).obj N = kerInvariants π hπ (res P.subtype N) :=
  (rfl)

@[simp]
theorem coe_harishChandraRes_map_hom_apply {N N' : Rep.{max w u v} k G} (f : N ⟶ N')
    (v : Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)) :
    Subtype.val (((harishChandraRes k P π hπ).map f).hom v) = f.hom v :=
  (rfl)

/-- *Harish-Chandra induction is left adjoint to Harish-Chandra restriction*, for every subgroup
{lean}`P` and every commutative coefficient ring. -/
noncomputable def harishChandraIndResAdjunction :
    harishChandraInd.{w} k P π ⊣ harishChandraRes k P π hπ :=
  (resKerInvariantsAdjunction k π hπ).comp (indResAdjunction k P.subtype)

/-- The hom-set bijection of {name}`Rep.harishChandraIndResAdjunction` is that of
{name}`Rep.indResAdjunction` followed by that of {name}`Rep.resKerInvariantsAdjunction`. It is not a
{tactic}`simp` lemma, since {tactic}`simp` would rewrite the left-hand sides of the elementwise
lemmas below by it. -/
theorem harishChandraIndResAdjunction_homEquiv (M : Rep.{max w u v} k L)
    (N : Rep.{max w u v} k G) :
    (harishChandraIndResAdjunction.{w} k P π hπ).homEquiv M N =
      ((indResAdjunction.{w} k P.subtype).homEquiv (res π M) N).trans
        ((resKerInvariantsAdjunction k π hπ).homEquiv M (res P.subtype N)) :=
  congrFun (congrFun (Adjunction.comp_homEquiv _ _) M) N

/-- A morphism $`R^G_{L\subset P}(M) \longrightarrow N` corresponds under
{name}`Rep.harishChandraIndResAdjunction` to the map $`M \to N^{\ker \pi}` sending {lean}`m` to the
image of $`1 \otimes m`. -/
@[simp]
theorem coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply {M : Rep.{max w u v} k L}
    {N : Rep.{max w u v} k G} (f : (harishChandraInd k P π).obj M ⟶ N) (m : M) :
    Subtype.val (((harishChandraIndResAdjunction k P π hπ).homEquiv M N f).hom m) =
      f.hom (Representation.IndV.mk P.subtype (res π M).ρ 1 m) := by
  rw [harishChandraIndResAdjunction_homEquiv]
  exact coe_resKerInvariantsAdjunction_homEquiv_apply_hom_apply π hπ _ m

/-- A morphism $`M \longrightarrow N^{\ker \pi}` corresponds under
{name}`Rep.harishChandraIndResAdjunction` to the morphism $`R^G_{L\subset P}(M) \longrightarrow N`
induced from the corresponding morphism out of the inflation of {lean}`M`. -/
@[simp]
theorem harishChandraIndResAdjunction_homEquiv_symm_apply {M : Rep.{max w u v} k L}
    {N : Rep.{max w u v} k G} (f : M ⟶ (harishChandraRes k P π hπ).obj N) :
    ((harishChandraIndResAdjunction k P π hπ).homEquiv M N).symm f =
      (indResHomEquiv P.subtype (res π M) N).symm
        ((resKerInvariantsHomEquiv π hπ M (res P.subtype N)).symm f) := by
  rw [harishChandraIndResAdjunction_homEquiv, resKerInvariantsAdjunction_homEquiv]
  simp only [indResAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact Equiv.symm_trans_apply _ _ f

/-- The unit of {name}`Rep.harishChandraIndResAdjunction` sends $`m : M` to $`1 \otimes m`, which is
fixed by $`\ker \pi`. It is not a {tactic}`simp` lemma, since {tactic}`simp` rewrites the functor
objects in the type of its left-hand side. -/
theorem coe_harishChandraIndResAdjunction_unit_app_hom_apply (M : Rep.{max w u v} k L) (m : M) :
    Subtype.val (((harishChandraIndResAdjunction k P π hπ).unit.app M).hom m) =
      Representation.IndV.mk P.subtype (res π M).ρ 1 m := by
  rw [← Adjunction.homEquiv_id]
  exact coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply k P π hπ _ m

/-- The counit of {name}`Rep.harishChandraIndResAdjunction` is the induction of the counit of
{name}`Rep.resKerInvariantsAdjunction`, followed by the counit of {name}`Rep.indResAdjunction`. -/
@[simp]
theorem harishChandraIndResAdjunction_counit_app (N : Rep.{max w u v} k G) :
    (harishChandraIndResAdjunction k P π hπ).counit.app N =
      (indFunctor k P.subtype).map
          ((resKerInvariantsAdjunction k π hπ).counit.app (res P.subtype N)) ≫
        (indResAdjunction.{w} k P.subtype).counit.app N :=
  Adjunction.comp_counit_app _ _ N

/-- The counit of {name}`Rep.harishChandraIndResAdjunction` sends $`\left[ g \otimes v \right]`, for
a $`\ker \pi`-invariant vector {lean}`v` of {lean}`N`, to $`g^{-1} \cdot v`. -/
theorem harishChandraIndResAdjunction_counit_app_hom_apply_mk (N : Rep.{max w u v} k G) (g : G)
    (v : Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)) :
    ((harishChandraIndResAdjunction k P π hπ).counit.app N).hom
        (Representation.IndV.mk P.subtype (res π (kerInvariants π hπ (res P.subtype N))).ρ g v) =
      N.ρ g⁻¹ v := by
  have h := coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply k P π hπ
    ((harishChandraIndResAdjunction k P π hπ).counit.app N) v
  rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components, hom_id] at h
  refine (TauCeti.Rep.ind_hom_apply_mk P.subtype
    (B := res π (kerInvariants π hπ (res P.subtype N))) _ g v).trans (congrArg (N.ρ g⁻¹) ?_)
  -- The left side of `h` is the identity intertwining map applied to `v`. Rewriting by
  -- `Representation.IntertwiningMap.id_apply` fails, since `v` is typed as an invariant vector and
  -- not as an element of `(harishChandraRes k P π hπ).obj N`.
  exact h.symm

section Finite

variable [P.FiniteIndex] [DecidableRel (QuotientGroup.rightRel P)] [Fintype π.ker]
  [Invertible (Fintype.card π.ker : k)]

/-- *Harish-Chandra restriction is left adjoint to Harish-Chandra induction* when {lean}`P` has
finite index in {lean}`G` and the kernel of {lean}`π` is finite of order invertible in {lean}`k`. -/
noncomputable def harishChandraResIndAdjunction :
    harishChandraRes.{w} k P π hπ ⊣ harishChandraInd k P π :=
  (resIndAdjunction k P).comp (kerInvariantsResAdjunction k π hπ)

/-- The hom-set bijection of {name}`Rep.harishChandraResIndAdjunction` is that of
{name}`Rep.kerInvariantsResAdjunction` followed by that of {name}`Rep.resIndAdjunction`. It is not a
{tactic}`simp` lemma, since {tactic}`simp` would rewrite the left-hand sides of the elementwise
lemmas below by it. -/
theorem harishChandraResIndAdjunction_homEquiv (N : Rep.{max w u v} k G)
    (M : Rep.{max w u v} k L) :
    (harishChandraResIndAdjunction.{w} k P π hπ).homEquiv N M =
      ((kerInvariantsResAdjunction k π hπ).homEquiv (res P.subtype N) M).trans
        ((resIndAdjunction.{w} k P).homEquiv N (res π M)) :=
  congrFun (congrFun (Adjunction.comp_homEquiv _ _) N) M

/-- A morphism $`N^{\ker \pi} \longrightarrow M` corresponds under
{name}`Rep.harishChandraResIndAdjunction` to the morphism $`N \longrightarrow R^G_{L\subset P}(M)`
corresponding under {name}`Rep.resIndAdjunction` to its precomposition with the averaging projection
{name}`Rep.kerAverage`. -/
@[simp]
theorem harishChandraResIndAdjunction_homEquiv_apply {N : Rep.{max w u v} k G}
    {M : Rep.{max w u v} k L} (f : (harishChandraRes k P π hπ).obj N ⟶ M) :
    (harishChandraResIndAdjunction k P π hπ).homEquiv N M f =
      (resIndAdjunction.{w} k P).homEquiv N (res π M)
        (kerAverage π hπ (res P.subtype N) ≫ (resFunctor π).map f) := by
  rw [harishChandraResIndAdjunction_homEquiv, kerInvariantsResAdjunction_homEquiv]
  exact congrArg ((resIndAdjunction.{w} k P).homEquiv N (res π M))
    (kerInvariantsResHomEquiv_apply π hπ f)

/-- A morphism $`N \longrightarrow R^G_{L\subset P}(M)` corresponds under
{name}`Rep.harishChandraResIndAdjunction` to the restriction to $`N^{\ker \pi}` of the morphism
corresponding to it under {name}`Rep.resIndAdjunction`. -/
@[simp]
theorem harishChandraResIndAdjunction_homEquiv_symm_apply {N : Rep.{max w u v} k G}
    {M : Rep.{max w u v} k L} (f : N ⟶ (harishChandraInd k P π).obj M) :
    ((harishChandraResIndAdjunction k P π hπ).homEquiv N M).symm f =
      (kerInvariantsResHomEquiv π hπ (res P.subtype N) M).symm
        (((resIndAdjunction.{w} k P).homEquiv N (res π M)).symm f) := by
  rw [harishChandraResIndAdjunction_homEquiv, kerInvariantsResAdjunction_homEquiv]
  exact Equiv.symm_trans_apply _ _ f

/-- The unit of {name}`Rep.harishChandraResIndAdjunction` is the unit of
{name}`Rep.resIndAdjunction`, followed by the induction of the averaging projection
{name}`Rep.kerAverage`. -/
@[simp]
theorem harishChandraResIndAdjunction_unit_app (N : Rep.{max w u v} k G) :
    (harishChandraResIndAdjunction k P π hπ).unit.app N =
      (resIndAdjunction.{w} k P).unit.app N ≫
        (indFunctor k P.subtype).map (kerAverage π hπ (res P.subtype N)) := by
  rw [harishChandraResIndAdjunction, Adjunction.comp_unit_app, kerInvariantsResAdjunction_unit_app]
  -- The two sides differ only in `(resFunctor P.subtype).obj N`, which the abbreviation
  -- `Rep.res P.subtype N` unfolds to.
  rfl

/-- The counit of {name}`Rep.harishChandraResIndAdjunction` is the counit of
{name}`Rep.resIndAdjunction`, restricted to the $`\ker \pi`-invariants. It is not a {tactic}`simp`
lemma, since {tactic}`simp` rewrites the functor objects in the type of its left-hand side. -/
theorem harishChandraResIndAdjunction_counit_app_hom_apply (M : Rep.{max w u v} k L)
    (v : Representation.invariants
      ((res P.subtype (ind P.subtype (res π M))).ρ.comp π.ker.subtype)) :
    ((harishChandraResIndAdjunction k P π hπ).counit.app M).hom v =
      ((resIndAdjunction.{w} k P).counit.app (res π M)).hom (v : ind P.subtype (res π M)) := by
  have h := Adjunction.comp_counit_app (resIndAdjunction.{w} k P)
    (kerInvariantsResAdjunction k π hπ) M
  exact (congrArg (fun φ => φ.hom v) h).trans
    ((kerInvariantsResAdjunction_counit_app_hom_apply π hπ M _).trans
      (coe_kerInvariantsFunctor_map_hom_apply π hπ _ v))

end Finite

section IsUnit

variable [P.FiniteIndex] [Finite π.ker]

/-- *Harish-Chandra restriction is a left adjoint* when {lean}`P` has finite index in {lean}`G` and
the kernel of {lean}`π` is finite of order a unit in {lean}`k`. Its right adjoint is Harish-Chandra
induction, by {name}`Rep.harishChandraResIndAdjunction`; this form asks for no {name}`Fintype`,
{name}`DecidableRel` or {name}`Invertible` data. For a finite $`p`-group kernel and $`p` a unit in
{lean}`k`, the hypothesis is
{name (scope := "TauCeti.GroupTheory.PGroup.Basic")}`IsPGroup.isUnit_natCard`. -/
theorem isLeftAdjoint_harishChandraRes (h : IsUnit (Nat.card π.ker : k)) :
    (harishChandraRes.{w} k P π hπ).IsLeftAdjoint := by
  classical
  let _ : Fintype π.ker := Fintype.ofFinite _
  let _ : Invertible (Fintype.card π.ker : k) :=
    (Nat.card_eq_fintype_card (α := π.ker) ▸ h).invertible
  exact (harishChandraResIndAdjunction.{w} k P π hπ).isLeftAdjoint

include hπ in
/-- *Harish-Chandra induction is a right adjoint* when {lean}`P` has finite index in {lean}`G` and
the surjection {lean}`π` has finite kernel of order a unit in {lean}`k`. Its left adjoint is
Harish-Chandra restriction, by {name}`Rep.harishChandraResIndAdjunction`; this form asks for no
{name}`Fintype`, {name}`DecidableRel` or {name}`Invertible` data. Harish-Chandra induction is a left
adjoint with no hypothesis on {lean}`P` or {lean}`k`, by {name}`Rep.harishChandraIndResAdjunction`.
-/
theorem isRightAdjoint_harishChandraInd (h : IsUnit (Nat.card π.ker : k)) :
    (harishChandraInd.{w} k P π).IsRightAdjoint := by
  classical
  let _ : Fintype π.ker := Fintype.ofFinite _
  let _ : Invertible (Fintype.card π.ker : k) :=
    (Nat.card_eq_fintype_card (α := π.ker) ▸ h).invertible
  exact (harishChandraResIndAdjunction.{w} k P π hπ).isRightAdjoint

end IsUnit

/-! ### Exactness -/

/-- Harish-Chandra induction is an additive functor. -/
instance harishChandraInd_additive : (harishChandraInd.{w} k P π).Additive :=
  inferInstanceAs (resFunctor π ⋙ indFunctor k P.subtype).Additive

/-- Harish-Chandra induction preserves colimits, for every subgroup {lean}`P` and every commutative
coefficient ring. -/
instance harishChandraInd_preservesColimits : PreservesColimits (harishChandraInd.{w} k P π) :=
  have : PreservesColimits (indFunctor.{max w u v} k P.subtype) :=
    (indResAdjunction.{w} k P.subtype).leftAdjoint_preservesColimits
  inferInstanceAs (PreservesColimits (resFunctor π ⋙ indFunctor.{max w u v} k P.subtype))

/-- *Harish-Chandra induction is exact*, for every subgroup {lean}`P` and every commutative
coefficient ring: it preserves finite limits, and colimits by
{name}`Rep.harishChandraInd_preservesColimits`, so it preserves short exact sequences. No assumption
is made on the index of {lean}`P`. -/
instance harishChandraInd_preservesFiniteLimits :
    PreservesFiniteLimits (harishChandraInd.{w} k P π) :=
  have : PreservesFiniteLimits (indFunctor.{max w u v} k P.subtype) :=
    indFunctor_preservesFiniteLimits P
  inferInstanceAs (PreservesFiniteLimits (resFunctor π ⋙ indFunctor.{max w u v} k P.subtype))

/-- Harish-Chandra restriction is an additive functor. -/
instance harishChandraRes_additive : (harishChandraRes.{w} k P π hπ).Additive :=
  inferInstanceAs (resFunctor P.subtype ⋙ kerInvariantsFunctor k π hπ).Additive

/-- Harish-Chandra restriction preserves limits, for every subgroup {lean}`P` and every commutative
coefficient ring. -/
instance harishChandraRes_preservesLimits : PreservesLimits (harishChandraRes.{w} k P π hπ) :=
  inferInstanceAs (PreservesLimits (resFunctor P.subtype ⋙ kerInvariantsFunctor k π hπ))

/-- *Harish-Chandra restriction is exact* when the kernel of {lean}`π` is finite of order invertible
in {lean}`k`: it preserves colimits, and limits by {name}`Rep.harishChandraRes_preservesLimits`, so
it preserves short exact sequences. No assumption is made on the index of {lean}`P`. -/
instance harishChandraRes_preservesColimits [Fintype π.ker]
    [Invertible (Fintype.card π.ker : k)] :
    PreservesColimits (harishChandraRes.{w} k P π hπ) :=
  inferInstanceAs (PreservesColimits (resFunctor P.subtype ⋙ kerInvariantsFunctor k π hπ))

end Rep
