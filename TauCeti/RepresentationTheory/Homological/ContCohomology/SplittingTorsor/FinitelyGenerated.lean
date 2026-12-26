/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.ConnectingMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The splitting class of a finitely generated quotient is a discrete class

Let $`0 \to A \to B \to C \to 0` be a short exact sequence of discrete $`G`-modules that splits
additively. Its splitting class $`[\gamma]` lives in
$`H^1(G, \operatorname{Hom}_{\mathrm{pt}}(C, A))`, the cohomology of the additive maps $`C \to A`
with the topology of pointwise convergence
({name}`TauCeti.ContCohomology.DiscreteShortExact.splittingClass`), and the connecting map of the
sequence is the cup product with it
({name}`TauCeti.ContCohomology.DiscreteShortExact.delta_eq_cup_splittingClass`).

When $`C` is finitely generated, the pointwise topology is discrete, and
$`\operatorname{Hom}_{\mathrm{pt}}(C, A)` is the discrete $`G`-module {name}`TauCeti.InternalHom`
$`G`, $`C`, $`A` of additive maps with the conjugation action
({name}`TauCeti.PointwiseHom.topRepIsoInternalHom`). This file transports the splitting class along
that isomorphism to a class $`[\gamma]` in the continuous cohomology
$`H^1(G, \operatorname{Hom}(C, A))` of a discrete module, and proves that, over a compact group, the
connecting map $`\delta : H^m(G, C) \to H^{m+1}(G, A)` is the cup product with it formed with the
discrete evaluation pairing {name}`TauCeti.InternalHom.evalPairing`:

```
δ x = [γ] ⌣ x.
```

This is the formula in the form stated by Harpaz–Wittenberg, with the discrete $`\operatorname{Hom}`
and the cup product of discrete modules; it covers every finite $`C`.

## Main definitions

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.discreteSplittingCochain`: the homogeneous
  splitting cochain $`(g_0, g_1) \mapsto g_1 \cdot s -_v g_0 \cdot s` of an additive section, with
  values in the discrete module {name}`TauCeti.InternalHom` $`G`, $`C`, $`A`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.discreteSplittingClass`: the splitting class
  in $`H^1(G, \operatorname{Hom}(C, A))`.

## Main statements

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.coeffMap_inv_discreteSplittingClass`: the
  class is carried back to the pointwise splitting class.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.discreteSplittingClass_eq`: the class is that
  of the discrete splitting cochain of any additive section.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.discreteSplittingClass_eq_zero_iff`: the class
  vanishes exactly when there is an equivariant additive section.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta_eq_cup_discreteSplittingClass`:
  $`\delta(x) = [\gamma] \smile x` in every degree over a compact group, for the discrete evaluation
  pairing.

## References

* Y. Harpaz, O. Wittenberg, _The Massey vanishing conjecture for number fields_, §5, Lemma 5.5.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace ContCohomology.DiscreteShortExact

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [AddMonoid.FG C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

/-- The homogeneous splitting cochain $`(g_0, g_1) \mapsto g_1 \cdot s -_v g_0 \cdot s` of an
additive section {lean}`s`, with values in the discrete module {lean}`InternalHom G C A`: the image
of {name}`TauCeti.ContCohomology.DiscreteShortExact.splittingCochain` under
{name}`TauCeti.PointwiseHom.topRepIsoInternalHom`. -/
noncomputable def discreteSplittingCochain (s : S.AddSection) :
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G (InternalHom G C A))).X 1 :=
  (cochainsResMap (ContinuousMonoidHom.id G) (PointwiseHom.topRepIsoInternalHom G C A).hom).f 1
    (S.splittingCochain s)

/-- The discrete splitting cochain takes the value {lean}`g₁ • s -ᵥ g₀ • s`, read in
{lean}`InternalHom G C A`, at $`(g_0, g_1)`. -/
@[simp]
theorem discreteSplittingCochain_apply (s : S.AddSection) (g₀ g₁ : G) :
    (S.discreteSplittingCochain s).val g₀ g₁ =
      PointwiseHom.toInternalHom (g₁ • s -ᵥ g₀ • s : PointwiseHom G C A) := by
  refine (cochainsMap_f_one_apply _ _ (S.splittingCochain s) g₀ g₁).trans ?_
  -- `ContinuousMonoidHom.id G` evaluates to its argument
  exact (PointwiseHom.topRepIsoInternalHom_hom_apply _).trans
    (congrArg _ (S.splittingCochain_apply s g₀ g₁))

/-- The discrete splitting cochain is a cocycle. -/
theorem d_discreteSplittingCochain (s : S.AddSection) :
    ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G (InternalHom G C A))).d 1 (1 + 1)).hom
      (S.discreteSplittingCochain s) = 0 := by
  rw [discreteSplittingCochain, ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm,
    ConcreteCategory.comp_apply, S.d_splittingCochain, _root_.map_zero]

/-- *The splitting class in the cohomology of the discrete $`\operatorname{Hom}`*
$`[\gamma] \in H^1(G, \operatorname{Hom}(C, A))`, for finitely generated {lean}`C`: the image of the
splitting class {name}`TauCeti.ContCohomology.DiscreteShortExact.splittingClass` under the
isomorphism $`\operatorname{Hom}_{\mathrm{pt}}(C, A) \cong \operatorname{Hom}(C, A)` of
{name}`TauCeti.PointwiseHom.topRepIsoInternalHom`. It is the class of the discrete splitting cochain
of any additive section
({forward}`TauCeti.ContCohomology.DiscreteShortExact.discreteSplittingClass_eq`). -/
noncomputable def discreteSplittingClass [Nonempty S.AddSection] :
    continuousCohomology 1 (ofDiscreteModule ℤ G (InternalHom G C A)) :=
  coeffMap (PointwiseHom.topRepIsoInternalHom G C A).hom 1 S.splittingClass

/-- The discrete splitting class is the image of the pointwise splitting class under the
coefficient map of {name}`TauCeti.PointwiseHom.topRepIsoInternalHom`. -/
theorem discreteSplittingClass_def [Nonempty S.AddSection] :
    S.discreteSplittingClass =
      coeffMap (PointwiseHom.topRepIsoInternalHom G C A).hom 1 S.splittingClass := by
  rw [discreteSplittingClass]

/-- The inverse of {name}`TauCeti.PointwiseHom.topRepIsoInternalHom` carries the discrete splitting
class back to the pointwise splitting class. -/
@[simp]
theorem coeffMap_inv_discreteSplittingClass [Nonempty S.AddSection] :
    coeffMap (PointwiseHom.topRepIsoInternalHom G C A).inv 1 S.discreteSplittingClass =
      S.splittingClass := by
  rw [discreteSplittingClass_def, ← ConcreteCategory.comp_apply, ← coeffMap_comp, Iso.hom_inv_id,
    coeffMap_id, ConcreteCategory.id_apply]

/-- The discrete splitting class is the class of the discrete splitting cochain of any additive
section. -/
theorem discreteSplittingClass_eq [Nonempty S.AddSection] (s : S.AddSection) :
    S.discreteSplittingClass = (ofDiscreteModule ℤ G (InternalHom G C A)).cochainClass 1
      (S.discreteSplittingCochain s) (S.d_discreteSplittingCochain s) := by
  rw [discreteSplittingClass_def, S.splittingClass_eq s, coeffMap_def]
  exact map_cochainClass (ContinuousMonoidHom.id G) _ _ _

/-- *The discrete splitting class vanishes exactly when the sequence has an equivariant additive
section.* -/
theorem discreteSplittingClass_eq_zero_iff [Nonempty S.AddSection] :
    S.discreteSplittingClass = 0 ↔ ∃ s : S.AddSection, ∀ (g : G) (c : C), s (g • c) = g • s c := by
  rw [← S.splittingClass_eq_zero_iff]
  constructor
  · intro h
    rw [← S.coeffMap_inv_discreteSplittingClass, h, _root_.map_zero]
  · intro h
    rw [discreteSplittingClass_def, h, _root_.map_zero]

variable [CompactSpace G]

/-- *The connecting map is the cup product with the discrete splitting class* (Harpaz–Wittenberg,
Lemma 5.5): for a compact group {lean}`G` and a short exact sequence $`0 \to A \to B \to C \to 0` of
discrete {lean}`G`-modules that splits additively, with {lean}`C` finitely generated, the connecting
map $`\delta : H^m(G, C) \to H^{m+1}(G, A)` is $`x \mapsto [\gamma] \smile x`, for the splitting
class $`[\gamma] \in H^1(G, \operatorname{Hom}(C, A))` of the discrete module
$`\operatorname{Hom}(C, A)` and the cup product formed with the discrete evaluation pairing
$`\operatorname{Hom}(C, A) \times C \to A`, transported from degree $`1 + m` to $`m + 1`. -/
theorem delta_eq_cup_discreteSplittingClass [Nonempty S.AddSection] (m : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G C)) :
    (S.delta m).hom x = (degreeCast (ofDiscreteModule ℤ G A) (Nat.add_comm 1 m)).hom
      ((ofDiscreteModulePairing (InternalHom.evalPairing G)
        (InternalHom.evalPairing_equivariant (G := G))).cup 1 m S.discreteSplittingClass x) := by
  rw [S.delta_eq_cup_splittingClass]
  congr 1
  -- the cup product is natural along `Hom_pt(C, A) ≅ Hom(C, A)`, which matches the pairings
  have h := (PointwiseHom.evalTopPairing G C A).cup_coeffMap
    (ofDiscreteModulePairing (InternalHom.evalPairing G)
      (InternalHom.evalPairing_equivariant (G := G)))
    (PointwiseHom.topRepIsoInternalHom G C A).hom (𝟙 _) (𝟙 _) (fun φ c => by
      rw [TopRep.id_apply, TopRep.id_apply]
      exact (PointwiseHom.ofDiscreteModulePairing_bil_topRepIsoInternalHom_hom
        φ c).symm) 1 m S.splittingClass x
  rwa [coeffMap_id, coeffMap_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h

end ContCohomology.DiscreteShortExact

end TauCeti
