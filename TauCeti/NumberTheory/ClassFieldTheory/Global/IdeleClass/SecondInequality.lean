/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FirstInequality
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The second fundamental inequality

Let $`K` be a number field. The *second fundamental inequality* for the idele-class formation
$`\operatorname{globalFormation}(K)` says that $`\#H^2(U/V, C_L) \mid [U : V]` on every finite
normal layer $`V \trianglelefteq U`, and it comes together with the vanishing of $`H^1(U/V, C_L)`
(Milne, _Class Field Theory_, VII, Theorem 5.1). Classically both are reduced, by Sylow and tower
arguments, to cyclic extensions of prime degree $`p`, and then, by adjoining the $`p`-th roots of
unity, to the *Kummer case*: for a cyclic extension $`L/F` of number fields of prime degree $`p`
whose ground field $`F` contains the $`p`-th roots of unity,

```
[C_F : N_{L/F}(C_L)] ≤ p.
```

This file assembles that reduction for the idele-class formation. The Kummer index computation
({name (full := TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_le_of_finrank_prime)}`index_range_ideleClassNormMap_le_of_finrank_prime`)
shows that the Kummer case holds for all number fields. It therefore gives $`H^1 = 0` and
$`\#H^2 \mid [U : V]` for every layer of $`\operatorname{globalFormation}(K)`
({forward (full := TauCeti.ClassFieldTheory.subsingleton_h1_globalFormation)}`subsingleton_h1_globalFormation`,
{forward (full := TauCeti.ClassFieldTheory.natCard_H2_globalFormation_dvd_degree)}`natCard_H2_globalFormation_dvd_degree`).

The steps are the following.

* A layer $`V \trianglelefteq U` whose ground field $`F`, the fixed field of $`U`, contains the
  $`p`-th roots of unity of $`K^s` and whose degree is $`p` is read on number fields: with $`L` the
  fixed field of $`V`, the extension $`L/F` is Galois of degree $`p`
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.galEquivOfFixedField)}`NormalLayer.galEquivOfFixedField`),
  $`F` contains a primitive $`p`-th root of unity, and the norm quotient of the layer is
  $`C_F / N_{L/F}(C_L)`
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.ideleClassNormQuotientEquiv)}`NormalLayer.ideleClassNormQuotientEquiv`).
  The Kummer case bounds its order by $`p`.
* With the first inequality
  ({name (full := TauCeti.ClassFieldTheory.degree_le_natCard_normQuotient_of_isCyclic)}`degree_le_natCard_normQuotient_of_isCyclic`),
  the norm quotient of every such layer has exactly $`p` elements, and adjoining the $`p`-th roots
  of unity, a step of degree prime to $`p`, carries the divisibility
  $`\#(C_F / N_{L/F}(C_L)) \mid p` to every layer of prime degree $`p`
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.natCard_normQuotient_dvd_prime_of_adjoin_nth_roots)}`NormalLayer.natCard_normQuotient_dvd_prime_of_adjoin_nth_roots`).
  So every layer of prime degree has norm quotient of order its degree
  ({forward (full := TauCeti.ClassFieldTheory.natCard_normQuotient_globalFormation_eq_degree_of_prime)}`natCard_normQuotient_globalFormation_eq_degree_of_prime`).
* A layer of prime degree is cyclic, so its Herbrand quotient is its degree
  ({name (full := TauCeti.ClassFieldTheory.herbrandQuotient_rep_globalFormation_eq_degree)}`herbrandQuotient_rep_globalFormation_eq_degree`).
  The reduction to layers of prime degree
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.subsingleton_h1_of_herbrandQuotient_of_prime_degree)}`NormalLayer.subsingleton_h1_of_herbrandQuotient_of_prime_degree`,
  {name (full := TauCeti.ClassFieldTheory.NormalLayer.natCard_H2_dvd_degree_of_herbrandQuotient_of_prime_degree)}`NormalLayer.natCard_H2_dvd_degree_of_herbrandQuotient_of_prime_degree`)
  then gives the two statements for every layer.

## Main results

* {forward}`TauCeti.ClassFieldTheory.natCard_normQuotient_globalFormation_eq_degree_of_prime`: a
  layer of prime degree has norm quotient of order its degree.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_h1_globalFormation`: $`H^1` of every layer of the
  idele-class formation vanishes.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_ideleClassRep`:
  $`H^1(\operatorname{Gal}(L/K), C_L)` vanishes for every finite Galois extension $`L/K` of number
  fields.
* {forward}`TauCeti.ClassFieldTheory.natCard_H2_globalFormation_dvd_degree`: the second fundamental
  inequality for every layer of the idele-class formation.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, §5 (Theorem 5.1 and its reduction to the
  Kummer case) and §6.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §4.
-/

public section

noncomputable section

open IntermediateField NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- *A layer of degree {lean}`p` over the {lean}`p`-th roots of unity, read on number fields.* If a
layer $`V \trianglelefteq U` of {lean}`globalFormation K` has prime degree {lean}`p` and its ground
subgroup fixes the {lean}`p`-th roots of unity of $`K^s`, then, with $`F` and $`L` the fixed fields
of $`U` and $`V`, the extension $`L/F` is Galois of degree {lean}`p`, $`F` has enough {lean}`p`-th
roots of unity, and the norm quotient of the layer has the order of $`C_F / N_{L/F}(C_L)`. So the
Kummer case of the second inequality bounds the order of the norm quotient by {lean}`p`. -/
private theorem natCard_normQuotient_le_of_le_fixingSubgroup
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {p : ℕ} [Fact p.Prime] (hdeg : Lay.degree = p)
    (hμ : Lay.ground.toSubgroup ≤
      (adjoin K {x : SeparableClosure K | x ^ p = 1}).fixingSubgroup) :
    Nat.card (Lay.NormQuotient (globalFormation K)) ≤ p := by
  have hle : fixedField Lay.ground.toSubgroup ≤ fixedField Lay.top.toSubgroup :=
    fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground)
  have : NumberField (fixedField Lay.ground.toSubgroup) := .of_module_finite K _
  have : NumberField (fixedField Lay.top.toSubgroup) := .of_module_finite K _
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup)
      (SeparableClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  have := Lay.isGalois_of_fixedField rfl rfl
  -- The ground field contains the `p`-th roots of unity of `Kˢ`, among them a primitive one.
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) p
  have hζF : ζ ∈ fixedField Lay.ground.toSubgroup :=
    (le_fixedField_iff_le_fixingSubgroup _ _).2 hμ (subset_adjoin K _ hζ.pow_eq_one)
  have : HasEnoughRootsOfUnity (fixedField Lay.ground.toSubgroup) p :=
    ⟨⟨⟨ζ, hζF⟩, hζ.of_map_of_injective (f := (fixedField Lay.ground.toSubgroup).val)
      (fixedField Lay.ground.toSubgroup).val.injective⟩, inferInstance⟩
  have hfin : Module.finrank (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) =
      p := by
    rw [← IsGalois.card_aut_eq_finrank, ← hdeg, NormalLayer.degree_eq_natCard_gal,
      Nat.card_congr (Lay.galEquivOfFixedField rfl rfl).toEquiv]
  -- The norm quotient of the layer is `C_F / N_{L/F}(C_L)`, written additively.
  calc Nat.card (Lay.NormQuotient (globalFormation K))
      = (GlobalNumberFields.ideleClassNormMap (fixedField Lay.ground.toSubgroup)
          (fixedField Lay.top.toSubgroup)).range.index := by
        rw [Subgroup.index_eq_card]
        exact (Nat.card_congr (Lay.ideleClassNormQuotientEquiv rfl rfl).toEquiv).symm.trans
          (Nat.card_congr Additive.ofMul.symm)
    _ ≤ p := index_range_ideleClassNormMap_le_of_finrank_prime _ _ p hfin

/-- *The norm quotient on a layer of prime degree has order its degree.* -/
theorem natCard_normQuotient_globalFormation_eq_degree_of_prime
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (hp : Lay.degree.Prime) :
    Nat.card (Lay.NormQuotient (globalFormation K)) = Lay.degree := by
  have := NormalLayer.isCyclic_gal_of_prime_degree hp
  have : Fact Lay.degree.Prime := ⟨hp⟩
  -- Over the `p`-th roots of unity, the Kummer case and the first inequality give `= p`, and
  -- adjoining them carries the divisibility by `p` down to `Lay`.
  refine le_antisymm (Nat.le_of_dvd hp.pos ?_) (degree_le_natCard_normQuotient_of_isCyclic Lay)
  refine NormalLayer.natCard_normQuotient_dvd_prime_of_adjoin_nth_roots _ hp
    (fun L' hL' hμ ↦ ?_) Lay rfl
  have := NormalLayer.isCyclic_gal_of_prime_degree (hL' ▸ hp)
  refine (le_antisymm (natCard_normQuotient_le_of_le_fixingSubgroup L' hL' hμ) ?_).dvd
  exact hL' ▸ degree_le_natCard_normQuotient_of_isCyclic L'

/-- *$`H^1` of the global idele-class formation vanishes.* For every finite normal layer
$`V \trianglelefteq U` of $`G_K`, the group $`H^1(U/V, C_L)` is trivial. -/
theorem subsingleton_h1_globalFormation
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Subsingleton (Lay.H (globalFormation K) 1) :=
  Lay.subsingleton_h1_of_herbrandQuotient_of_prime_degree _ fun L' _ _ hp ↦
    have := NormalLayer.isCyclic_gal_of_prime_degree hp
    ⟨herbrandQuotient_rep_globalFormation_eq_degree L',
      (natCard_normQuotient_globalFormation_eq_degree_of_prime L' hp).dvd⟩

variable (K) in
/-- *$`H^1` of the idele classes of a finite Galois extension vanishes.* For every finite Galois
extension $`L/K` of number fields, $`H^1(\operatorname{Gal}(L/K), C_L)` is trivial. -/
theorem subsingleton_groupCohomology_one_ideleClassRep (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] :
    Subsingleton (groupCohomology (ideleClassRep K L) 1) :=
  (subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H 1).2
    (subsingleton_h1_globalFormation _)

/-- *The second fundamental inequality for the global idele-class formation.* For every finite
normal layer $`V \trianglelefteq U` of $`G_K`, the order of $`H^2(U/V, C_L)` divides $`[U : V]`. -/
theorem natCard_H2_globalFormation_dvd_degree
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Nat.card (Lay.H (globalFormation K) 2) ∣ Lay.degree :=
  Lay.natCard_H2_dvd_degree_of_herbrandQuotient_of_prime_degree _ fun L' _ _ hp ↦
    have := NormalLayer.isCyclic_gal_of_prime_degree hp
    ⟨herbrandQuotient_rep_globalFormation_eq_degree L',
      (natCard_normQuotient_globalFormation_eq_degree_of_prime L' hp).dvd⟩

end TauCeti.ClassFieldTheory
