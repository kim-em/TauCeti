/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.PDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.Topology.LocallyFinsupp.Indicator
public import TauCeti.Topology.LocallyFinsupp.LocallyFiniteSum
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Intersection of a $`P`-divisor with cycles

Let $`D = (U', x)` be a $`P`-divisor on an integral locally Noetherian scheme $`M`, with support
$`|D| = M \setminus U'` ({name}`TauCeti.AlgebraicGeometry.PDivisor`). Following Kresch, $`D` acts on
cycles by intersection: for an integral closed subscheme $`V \subseteq M`,

* if $`V \subseteq |D|`, then $`D \cdot [V] := 0`;
* otherwise $`D \cdot [V] := [D|_V]` is the Weil divisor on $`V` of the Cartier divisor $`D|_V`,
  given by $`x|_V` on $`U \cap V` and by $`1` on $`U' \cap V`, pushed forward to $`M`.

In the second case the generic point of $`V` lies in $`U'`. If it also lies in an open $`U` as in
the definition of $`D`, where $`x` is a unit, then $`x|_V \in k(V)^x` is the image of the germ of
$`x`, and $`[D|_V]` is the part of the principal cycle $`\operatorname{div}(x|_V)` lying off $`U'`.
If it does not, $`V` misses $`U` and so lies in $`U'`, where $`D` is trivial, and
$`D \cdot [V] = 0`. So $`D \cdot [V]` depends only on $`D` and not on the choice of $`U`: it is the
part off $`U'` of $`\operatorname{div}(x|_V)` when $`x` is a unit at the generic point of $`V`, and
$`0` otherwise.

Cycles are locally finite sums of points, and $`D \cdot -` extends linearly
({name}`Function.locallyFinsupp.linearCombination`) because
$`D \cdot [\operatorname{closure}(\{v\})]` is supported in $`\operatorname{closure}(\{v\})`. The
result is supported in $`|D|`, and over a field it lowers dimension by one: it maps $`Z_{j+1}(M)` to
the $`j`-cycles supported in $`|D|`.

The operation is defined for every integral closed subscheme $`i : V \longrightarrow M`; on cycles
it is applied to the closure of each point $`v`, with its reduced induced structure
$`\operatorname{subscheme}(\operatorname{vanishingIdeal}(\operatorname{closure}(\{v\})))`, the
integral closed subscheme with generic point $`v`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithSubscheme` applied to $`D` and $`i`:
  Kresch's $`D \cdot [V]` for an integral closed subscheme $`i : V \longrightarrow M`.
* {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithClosure` applied to $`D` and $`v`:
  $`D \cdot [\operatorname{closure}(\{v\})]`.
* {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersection` applied to $`D`: the intersection
  $`D \cdot -` on cycles, as an additive map
  $`\operatorname{AlgebraicCycle}(M, \mathbb{Z}) \to \operatorname{AlgebraicCycle}(M, \mathbb{Z})`.
* {forward}`TauCeti.AlgebraicGeometry.PDivisor.cyclesIntersection` applied to $`D`, $`k` and $`j`:
  over a field $`k`, the intersection $`Z_{j+1}(M) \to Z_j(M)` (an additive map).

## Main results

* {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithSubscheme_eq` and
  {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithSubscheme_apply`: the formula for
  $`D \cdot [V]` from any unit germ of $`x` at the generic point of $`V`, and its coefficients,
  orders of $`x|_V`.
* {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithClosure_genericPoint`: $`D \cdot [M]`
  is the Weil divisor of $`D`, the part of $`\operatorname{div}(x)` lying off $`U'`.
* {forward}`TauCeti.AlgebraicGeometry.PDivisor.support_intersection_subset`: $`D \cdot \alpha` is
  supported in $`|D|`.
* {forward}`TauCeti.AlgebraicGeometry.PDivisor.intersection_mem_cyclesOfDimension`: over a field,
  $`D \cdot -` maps $`(j + 1)`-cycles to $`j`-cycles.

## References

* A. Kresch, _Canonical rational equivalence of intersections of divisors_, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011: Definition 1.5 (arXiv v2, p. 4).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.PDivisor

variable {M : Scheme.{u}} [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization] (D : PDivisor M)

section Subscheme

variable {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] (i : V ⟶ M) [IsClosedImmersion i]

open Classical in
/-- *Intersection of a $`P`-divisor with an integral closed subscheme* $`i : V \longrightarrow M`
(Kresch, Definition 1.5). If the generic point of {lean}`V` lies in {name}`U'` and the defining
function $`x` of {lean}`D` is a unit $`a` in the local ring there, then $`D \cdot [V]` is the part
off {name}`U'` of the pushforward to {lean}`M` of the principal cycle of the image $`x|_V` of $`a`
in the function field of {lean}`V`: the Weil divisor of the restriction of {lean}`D` to {lean}`V`.
Otherwise $`D \cdot [V] = 0`: then {lean}`V` lies in the support of {lean}`D`, or misses every open
on which {lean}`D` is cut out by $`x`. -/
noncomputable def intersectionWithSubscheme : AlgebraicCycle M ℤ :=
  if h : i (genericPoint V) ∈ D.U' ∧ ∃ a : M.presheaf.stalk (i (genericPoint V)),
      IsUnit a ∧ algebraMap _ M.functionField a = D.definingFunction then
    (AlgebraicCycle.map i height height (AlgebraicCycle.div
      (Units.map (i.stalkMap _).hom.toMonoidHom h.2.choose_spec.1.unit))).indicator (D.U' : Set M)ᶜ
  else 0

/-- $`D \cdot [V] = 0` when {lean}`V` lies in the support of {lean}`D`, that is, when its generic
point lies off {name}`U'`. -/
theorem intersectionWithSubscheme_eq_zero_of_notMem (h : i (genericPoint V) ∉ D.U') :
    D.intersectionWithSubscheme i = 0 :=
  dite_eq_right fun h' ↦ h h'.1

/-- $`D \cdot [V] = 0` when the defining function of {lean}`D` is not a unit at the generic point of
{lean}`V`. -/
theorem intersectionWithSubscheme_eq_zero_of_not_isUnit
    (h : ∀ a : M.presheaf.stalk (i (genericPoint V)),
      algebraMap _ M.functionField a = D.definingFunction → ¬IsUnit a) :
    D.intersectionWithSubscheme i = 0 :=
  dite_eq_right fun ⟨_, a, ha, hax⟩ ↦ h a hax ha

/-- *The formula for $`D \cdot [V]`.* If the generic point of {lean}`V` lies in {name}`U'` and
{lean}`a` is a unit germ there of the defining function of {lean}`D`, then $`D \cdot [V]` is the
part off {name}`U'` of the pushforward of the principal cycle of the image of {lean}`a` in the
function field of {lean}`V`. The germ is unique, since {lean}`M` is integral. -/
theorem intersectionWithSubscheme_eq (hV : i (genericPoint V) ∈ D.U')
    {a : M.presheaf.stalk (i (genericPoint V))} (ha : IsUnit a)
    (hax : algebraMap _ M.functionField a = D.definingFunction) :
    D.intersectionWithSubscheme i = (AlgebraicCycle.map i height height (AlgebraicCycle.div
      (Units.map (i.stalkMap _).hom.toMonoidHom ha.unit))).indicator (D.U' : Set M)ᶜ := by
  have h : i (genericPoint V) ∈ D.U' ∧ ∃ a : M.presheaf.stalk (i (genericPoint V)),
      IsUnit a ∧ algebraMap _ M.functionField a = D.definingFunction := ⟨hV, a, ha, hax⟩
  rw [intersectionWithSubscheme, dite_eq_left h]
  -- The chosen germ is `a`, since germs of rational functions on an integral scheme are
  -- determined by their images in the function field.
  obtain rfl : h.2.choose = a := FaithfulSMul.algebraMap_injective _ M.functionField
    (h.2.choose_spec.2.trans hax.symm)
  -- The units `h.2.choose_spec.1.unit` and `ha.unit` now agree by proof irrelevance.
  rfl

/-- The coefficients of $`D \cdot [V]`: at the image of a point {lean}`w` of {lean}`V` lying in the
support of {lean}`D`, it is the order at {lean}`w` of the restriction to {lean}`V` of the defining
function. -/
theorem intersectionWithSubscheme_apply (hV : i (genericPoint V) ∈ D.U')
    {a : M.presheaf.stalk (i (genericPoint V))} (ha : IsUnit a)
    (hax : algebraMap _ M.functionField a = D.definingFunction) {w : V} (hw : i w ∉ D.U') :
    D.intersectionWithSubscheme i (i w) = V.ord (i.stalkMap _ a) w := by
  rw [D.intersectionWithSubscheme_eq i hV ha hax, Function.locallyFinsupp.indicator_apply,
    Set.indicator_of_mem hw, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    AlgebraicCycle.div_apply, Units.coe_map, IsUnit.unit_spec]
  -- The two sides apply the same ring map, through `CommRingCat.Hom.hom` and through
  -- `ConcreteCategory.hom`.
  rfl

/-- $`D \cdot [V]` is supported on the part of {lean}`V` lying in the support of {lean}`D`. -/
theorem support_intersectionWithSubscheme_subset :
    (D.intersectionWithSubscheme i).support ⊆ Set.range i ∩ D.support := by
  rw [intersectionWithSubscheme]
  split_ifs
  · rw [Function.locallyFinsupp.support_indicator, Set.inter_comm]
    refine Set.inter_subset_inter (AlgebraicCycle.support_map_subset_range _ _ _ _) fun m hm ↦ ?_
    rwa [mem_support_iff]
  · simp

/-- *$`D \cdot [M]` is the Weil divisor of {lean}`D`.* For an isomorphism
$`i : V \longrightarrow M`, $`D \cdot [V]` is the part off {name}`U'` of the principal cycle of the
defining function. -/
theorem intersectionWithSubscheme_of_isIso [IsLocallyNoetherian M] [IsIso i] :
    D.intersectionWithSubscheme i =
      (AlgebraicCycle.div D.definingFunction).indicator (D.U' : Set M)ᶜ := by
  -- `i` maps the generic point of `V` to that of `M`, which lies in the nonempty open `U'`.
  have hp : i (genericPoint V) = genericPoint M := i.genericPoint_eq_of_isDominant
  have hU' : i (genericPoint V) ∈ D.U' := hp ▸
    ((genericPoint_spec M).mem_open_set_iff D.U'.isOpen).mpr (by simpa using D.nonempty_U')
  -- The germ of the defining function at `i (genericPoint V)`, the generic point of `M`.
  set a := (M.presheaf.stalkSpecializes (specializes_of_eq hp)).hom
    (D.definingFunction : M.functionField)
  have hax : algebraMap _ M.functionField a = D.definingFunction := by
    simp only [a, RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply,
      TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl,
      CommRingCat.id_apply]
  have ha : IsUnit a := D.definingFunction.isUnit.map _
  -- Transport the principal cycle along `i`; it remains to identify the transported unit with the
  -- defining function.
  rw [D.intersectionWithSubscheme_eq i hU' ha hax, AlgebraicCycle.map_height_div_of_isIso]
  congr 2
  ext
  rw [Units.coe_map, Units.coe_map, IsUnit.unit_spec]
  -- `i.stalkMap _ a` is the pullback of `x` to the function field of `V`, the local ring of `V` at
  -- its generic point.
  have hia : (i.stalkMap (genericPoint V)).hom a = i.functionFieldMap.hom D.definingFunction := by
    rw [← hax, Scheme.Hom.functionFieldMap_algebraMap_stalk]
    simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl,
      CommRingCat.id_apply]
  -- Pulling back along `i` and then along `inv i` is pulling back along the identity of `M`.
  rw [RingHom.coe_toMonoidHom, RingHom.coe_toMonoidHom, hia, ← CommRingCat.comp_apply,
    ← Scheme.Hom.functionFieldMap_comp]
  simp only [IsIso.inv_hom_id, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]

/-- Over a field, $`D \cdot [V]` is a cycle of dimension one less than {lean}`V`: its points are
images of codimension-one points of {lean}`V`, which by the dimension formula have dimension one
less. -/
theorem intersectionWithSubscheme_mem_cyclesOfDimension [IsLocallyNoetherian M] (k : Type u)
    [Field k] [M.Over (Spec (.of k))] [LocallyOfFiniteType (M ↘ Spec (.of k))] {j : ℤ}
    (hV : genericPoint V ∈ Chow.pointsOfDimension V (j + 1)) :
    D.intersectionWithSubscheme i ∈ Chow.cyclesOfDimension M j := by
  rw [intersectionWithSubscheme]
  split_ifs with h
  · -- `i_* div(x|_V)` is the cycle of the rational equivalence with the single member `(V, x|_V)`,
    -- which is a `j`-cycle by the dimension formula.
    rw [Chow.mem_cyclesOfDimension_iff, Function.locallyFinsupp.support_indicator,
      ← Chow.RatEquivFamily.cycle_single i hV]
    exact Set.inter_subset_right.trans
      (Chow.mem_cyclesOfDimension_iff.mp (Chow.RatEquivFamily.cycle_mem_cyclesOfDimension k _))
  · exact zero_mem _

end Subscheme

variable [IsLocallyNoetherian M]

/-- Kresch's $`D \cdot [\operatorname{closure}(\{v\})]`: the intersection of {lean}`D` with the
closure of the point {lean}`v`, with its reduced induced structure as an integral closed subscheme.
-/
noncomputable def intersectionWithClosure (v : M) : AlgebraicCycle M ℤ :=
  D.intersectionWithSubscheme (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι

/-- $`D \cdot [\operatorname{closure}(\{v\})]` is $`D \cdot [V]` for the reduced closure $`V` of
{lean}`v`, so {name}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithSubscheme_eq` and
{name}`TauCeti.AlgebraicGeometry.PDivisor.intersectionWithSubscheme_apply` compute it. -/
theorem intersectionWithClosure_def (v : M) :
    D.intersectionWithClosure v =
      D.intersectionWithSubscheme (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι :=
  (rfl)

/-- $`D \cdot [\operatorname{closure}(\{v\})]` is supported on the part of {lean}`closure {v}` lying
in the support of {lean}`D`. -/
theorem support_intersectionWithClosure_subset (v : M) :
    (D.intersectionWithClosure v).support ⊆ closure {v} ∩ D.support := by
  have h := D.support_intersectionWithSubscheme_subset
    (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  rwa [range_subschemeι, coe_support_vanishingIdeal] at h

/-- $`D \cdot [\operatorname{closure}(\{v\})] = 0` when {lean}`v` lies in the support of {lean}`D`.
-/
theorem intersectionWithClosure_eq_zero_of_notMem {v : M} (hv : v ∉ D.U') :
    D.intersectionWithClosure v = 0 :=
  D.intersectionWithSubscheme_eq_zero_of_notMem _ <| by
    rwa [subschemeι_genericPoint_vanishingIdeal_closure_singleton]

/-- *$`D \cdot [M]` is the Weil divisor of {lean}`D`*: the intersection with the closure of the
generic point is the part off {name}`U'` of the principal cycle of the defining function. -/
theorem intersectionWithClosure_genericPoint :
    D.intersectionWithClosure (genericPoint M) =
      (AlgebraicCycle.div D.definingFunction).indicator (D.U' : Set M)ᶜ := by
  -- The closure of the generic point is `⊤`, whose vanishing ideal is the nilradical, which is
  -- `⊥` on the reduced scheme `M`.
  have hclosure : (⟨closure {genericPoint M}, isClosed_closure⟩ : Closeds M) = ⊤ :=
    Closeds.ext (genericPoint_closure M)
  have : IsIso (vanishingIdeal ⟨closure {genericPoint M}, isClosed_closure⟩).subschemeι := by
    rw [hclosure, Scheme.isIso_subschemeι_iff_eq_bot, vanishingIdeal_top,
      Scheme.nilradical_eq_bot]
  exact D.intersectionWithSubscheme_of_isIso _

/-- Over a field, $`D \cdot [\operatorname{closure}(\{v\})]` is a {lean}`j`-cycle when {lean}`v` is
a point of dimension $`j + 1`. -/
theorem intersectionWithClosure_mem_cyclesOfDimension (k : Type u) [Field k]
    [M.Over (Spec (.of k))] [LocallyOfFiniteType (M ↘ Spec (.of k))] {j : ℤ} {v : M}
    (hv : v ∈ Chow.pointsOfDimension M (j + 1)) :
    D.intersectionWithClosure v ∈ Chow.cyclesOfDimension M j := by
  refine D.intersectionWithSubscheme_mem_cyclesOfDimension _ k ?_
  obtain ⟨n, hn, hnj⟩ := Chow.mem_pointsOfDimension.mp hv
  refine Chow.mem_pointsOfDimension.mpr ⟨n, ?_, hnj⟩
  rw [← (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.height_apply_eq_height,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton, hn]

/-- *Intersection of a $`P`-divisor with cycles* (Kresch, Definition 1.5): the additive map
$`\alpha \mapsto D \cdot \alpha` on cycles of {lean}`M`, the linear extension of
$`[\operatorname{closure}(\{v\})] \mapsto D \cdot [\operatorname{closure}(\{v\})]`. -/
noncomputable def intersection : AlgebraicCycle M ℤ →+ AlgebraicCycle M ℤ :=
  Function.locallyFinsupp.linearCombination D.intersectionWithClosure fun v ↦
    (D.support_intersectionWithClosure_subset v).trans Set.inter_subset_left

/-- The coefficients of $`D \cdot \alpha`. -/
theorem intersection_apply (α : AlgebraicCycle M ℤ) (m : M) :
    D.intersection α m = ∑ᶠ v, α v • D.intersectionWithClosure v m :=
  Function.locallyFinsupp.linearCombination_apply _ _ α m

/--
$`D \cdot (n [\operatorname{closure}(\{v\})]) = n \bullet D \cdot [\operatorname{closure}(\{v\})]`.
-/
@[simp]
theorem intersection_single [DecidableEq M] (v : M) (n : ℤ) :
    D.intersection (Function.locallyFinsuppWithin.single v n) = n • D.intersectionWithClosure v :=
  Function.locallyFinsupp.linearCombination_single _ _ v n

/-- $`D \cdot \alpha` is supported in the support of {lean}`D`. -/
theorem support_intersection_subset (α : AlgebraicCycle M ℤ) :
    (D.intersection α).support ⊆ D.support :=
  (Function.locallyFinsupp.support_linearCombination_subset _ _ α).trans <|
    Set.iUnion₂_subset fun v _ ↦
      (D.support_intersectionWithClosure_subset v).trans Set.inter_subset_right

/-- Over a field, $`D \cdot -` maps $`(j + 1)`-cycles to {lean}`j`-cycles. -/
theorem intersection_mem_cyclesOfDimension (k : Type u) [Field k]
    [M.Over (Spec (.of k))] [LocallyOfFiniteType (M ↘ Spec (.of k))] {j : ℤ}
    {α : AlgebraicCycle M ℤ} (hα : α ∈ Chow.cyclesOfDimension M (j + 1)) :
    D.intersection α ∈ Chow.cyclesOfDimension M j :=
  Chow.mem_cyclesOfDimension_iff.mpr <|
    (Function.locallyFinsupp.support_linearCombination_subset _ _ α).trans <|
      Set.iUnion₂_subset fun _ hv ↦ Chow.mem_cyclesOfDimension_iff.mp <|
        D.intersectionWithClosure_mem_cyclesOfDimension k (Chow.mem_cyclesOfDimension_iff.mp hα hv)

/-- Over a field, the intersection $`Z_{j+1}(M) \to Z_j(M)` (an additive map) of {lean}`D` with
$`(j + 1)`-cycles. Its values are supported in the support of {lean}`D`
({name}`TauCeti.AlgebraicGeometry.PDivisor.support_intersection_subset`). -/
noncomputable def cyclesIntersection (k : Type u) [Field k] [M.Over (Spec (.of k))]
    [LocallyOfFiniteType (M ↘ Spec (.of k))] (j : ℤ) :
    Chow.cyclesOfDimension M (j + 1) →+ Chow.cyclesOfDimension M j :=
  (D.intersection.comp (Chow.cyclesOfDimension M (j + 1)).subtype).codRestrict _
    fun α ↦ D.intersection_mem_cyclesOfDimension k α.property

/-- The underlying cycle of $`D \cdot \alpha` for a $`(j + 1)`-cycle {lean}`α`. -/
@[simp]
theorem coe_cyclesIntersection (k : Type u) [Field k] [M.Over (Spec (.of k))]
    [LocallyOfFiniteType (M ↘ Spec (.of k))] (j : ℤ) (α : Chow.cyclesOfDimension M (j + 1)) :
    (D.cyclesIntersection k j α : AlgebraicCycle M ℤ) = D.intersection α :=
  (rfl)

end TauCeti.AlgebraicGeometry.PDivisor
