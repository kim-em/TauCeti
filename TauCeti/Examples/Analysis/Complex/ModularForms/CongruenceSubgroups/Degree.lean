/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Compactified
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FreeFiber
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the function field of $`X_1(13)`: degree $`84` over $`\mathbb{C}(j)` and the fibre over
$`1728`

The field of meromorphic functions on $`X_1(N)` is an extension of $`\mathbb{C}(j)` of degree
$`d = [\operatorname{PSL}(2, \mathbb{Z}) : \pm\Gamma_1(N)]`, the degree of the map
$`X_1(N) \to X(1)`
({name}`Subgroup.finrank_upperHalfPlaneModularFunctionField_eq_degree_compactifiedQuotientMap`). At
level one $`d = 1` and the field is $`\mathbb{C}(j)`
({name (scope := "TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField")}`TauCeti.ModularGroup.jRatFuncEquiv`).
These checks evaluate the degree at level one and at $`N = 13`, where $`d = 84`, and the fibre of
$`X_1(13) \to X(1)` over the point where $`j = 1728`.

## Main results

* {forward (full := TauCeti.Examples.GammaOneThirteen.finrank_upperHalfPlaneModularFunctionField_top)}`finrank_upperHalfPlaneModularFunctionField_top`:
  at level one the degree over $`\mathbb{C}(j)` is $`1`.
* {forward (full := TauCeti.Examples.GammaOneThirteen.degree_compactifiedQuotientMap_Gamma1_thirteen)}`degree_compactifiedQuotientMap_Gamma1_thirteen`:
  $`X_1(13) \to X(1)` has degree $`84`, half of
  $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(13)] = 168`, since $`-I \notin \Gamma_1(13)`.
* {forward (full := TauCeti.Examples.GammaOneThirteen.finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen)}`finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen`
  and
  {forward (full := TauCeti.Examples.GammaOneThirteen.natDegree_minpoly_le_eighty_four)}`natDegree_minpoly_le_eighty_four`:
  the meromorphic function field of $`X_1(13)` is an extension of $`\mathbb{C}(j)` of degree $`84`,
  so no meromorphic function on $`X_1(13)` has a minimal polynomial of degree $`85` over
  $`\mathbb{C}(j)`.
* {forward (full := TauCeti.Examples.GammaOneThirteen.localMultiplicity_eq_two_of_mem_fiber_I)}`localMultiplicity_eq_two_of_mem_fiber_I`,
  {forward (full := TauCeti.Examples.GammaOneThirteen.ncard_fiber_I)}`ncard_fiber_I` and
  {forward (full := TauCeti.Examples.GammaOneThirteen.mem_branchValues_I)}`mem_branchValues_I`: the
  point of $`X(1)` where $`j = 1728` is the orbit of $`i`
  ({name}`TauCeti.ModularGroup.jBiholomorph_I`), and over it $`X_1(13) \to X(1)` has $`42` points,
  each of multiplicity $`2`. The stabilizer of $`i` in $`\operatorname{PSL}(2, \mathbb{Z})` has
  order $`2`, while $`\Gamma_1(13)` has no elliptic points. So $`1728` is a branch value, and an
  argument which needs $`84` distinct points in a fibre cannot use this one.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §3.1.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup TauCeti TauCeti.RiemannSurface
  Subgroup.CompactifiedQuotient

open scoped MatrixGroups IntermediateField

namespace TauCeti.Examples.GammaOneThirteen

/-- *At level one the degree is $`1`*: the meromorphic functions on $`X(1)` are the rational
functions of $`j`
({name (scope := "TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField")}`TauCeti.ModularGroup.jRatFuncEquiv`),
and $`[\operatorname{PSL}(2, \mathbb{Z}) : \pm\operatorname{SL}(2, \mathbb{Z})] = 1`. -/
theorem finrank_upperHalfPlaneModularFunctionField_top :
    Module.finrank ℂ⟮ModularForm.meromorphicJ⟯
      (⊤ : Subgroup SL(2, ℤ)).upperHalfPlaneModularFunctionField = 1 := by
  rw [Subgroup.finrank_upperHalfPlaneModularFunctionField_eq_degree_compactifiedQuotientMap,
    Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R]
  simp [top_le_iff.mp (Subgroup.le_withCenter ⊤)]

/-- *$`X_1(13) \to X(1)` has degree $`84`*:
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(13)] = 12 \cdot 14 = 168`
({name}`CongruenceSubgroup.Gamma1_prime_index`), and $`-I \notin \Gamma_1(13)` halves it
({name}`CongruenceSubgroup.two_mul_degree_compactifiedQuotientMap_Gamma1`). -/
theorem degree_compactifiedQuotientMap_Gamma1_thirteen :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R) = 84 := by
  have hindex : (Gamma1 13).index = 168 := Gamma1_prime_index 13 (by decide)
  have h := two_mul_degree_compactifiedQuotientMap_Gamma1 (N := 13) (by norm_num)
  omega

/-- *The meromorphic function field of $`X_1(13)` has degree $`84` over $`\mathbb{C}(j)`*: the
degree of $`X_1(13) \to X(1)`. -/
theorem finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen :
    Module.finrank ℂ⟮ModularForm.meromorphicJ⟯
      (Gamma1 13).upperHalfPlaneModularFunctionField = 84 := by
  rw [Subgroup.finrank_upperHalfPlaneModularFunctionField_eq_degree_compactifiedQuotientMap,
    degree_compactifiedQuotientMap_Gamma1_thirteen]

/-- *No meromorphic function on $`X_1(13)` has degree $`85` over $`\mathbb{C}(j)`.* Seen on the
upper half-plane, every meromorphic function on $`X_1(13)` has a minimal polynomial over
$`\mathbb{C}(j)` of degree at most $`84`, the degree of the field extension. -/
theorem natDegree_minpoly_le_eighty_four
    (G : MeromorphicFunction ((Gamma1 13).map sl2zToPSL2R).CompactifiedQuotient) :
    (minpoly ℂ⟮ModularForm.meromorphicJ⟯
      (Subgroup.compactifiedQuotientUpperHalfPlaneComap _ G)).natDegree ≤ 84 := by
  have h := minpoly.natDegree_le (A := ℂ⟮ModularForm.meromorphicJ⟯)
    (⟨_, (Subgroup.mem_upperHalfPlaneModularFunctionField_iff _ _).2 ⟨G, rfl⟩⟩ :
      (Gamma1 13).upperHalfPlaneModularFunctionField)
  rwa [IntermediateField.minpoly_eq,
    finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen] at h

/-- *Over $`j = 1728`, every point of $`X_1(13)` has multiplicity $`2`.* The point of $`X(1)` where
$`j = 1728` is the orbit of $`i` ({name}`TauCeti.ModularGroup.jBiholomorph_I`). At a point $`w` in
that orbit, the multiplicity of $`X_1(13) \to X(1)` is the index of the stabilizer of $`w` in the
image of $`\Gamma_1(13)`, which is trivial, in its stabilizer in
$`\operatorname{PSL}(2, \mathbb{Z})`, which has order $`2`. -/
theorem localMultiplicity_eq_two_of_mem_fiber_I
    {x : ((Gamma1 13).map sl2zToPSL2R).CompactifiedQuotient}
    (hx : Subgroup.compactifiedQuotientMap (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R x =
      ofQuotient (Quotient.mk'' UpperHalfPlane.I)) :
    localMultiplicity (Subgroup.compactifiedQuotientMap
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R) x = 2 := by
  exact
    (Subgroup.localMultiplicity_compactifiedQuotientMap_eq_card_stabilizer_of_stabilizer_eq_bot
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R UpperHalfPlane.I
      (fun w _ ↦ stabilizer_Gamma1_map_eq_bot (by norm_num) w) hx).trans
      ModularGroup.card_stabilizer_psl2zToPSL2RRange_I

/-- *Over $`j = 1728`, $`X_1(13)` has $`42` points*: their multiplicities $`2` add up to the degree
$`84` of $`X_1(13) \to X(1)`. -/
theorem ncard_fiber_I :
    (Subgroup.compactifiedQuotientMap (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R ⁻¹'
      {ofQuotient (Quotient.mk'' UpperHalfPlane.I)}).ncard = 42 := by
  have h := Subgroup.ncard_fiber_compactifiedQuotientMap_mul_card_stabilizer_eq_degree
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R UpperHalfPlane.I
      (fun w _ ↦ stabilizer_Gamma1_map_eq_bot (by norm_num) w)
  rw [ModularGroup.card_stabilizer_psl2zToPSL2RRange_I,
    degree_compactifiedQuotientMap_Gamma1_thirteen] at h
  omega

/-- *$`1728` is a branch value of $`X_1(13) \to X(1)`*: the points over it have multiplicity $`2`.
-/
theorem mem_branchValues_I :
    ofQuotient (Quotient.mk'' UpperHalfPlane.I) ∈ (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R).branchValues := by
  obtain ⟨x, hx⟩ := (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
    (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R).surjective
      (ofQuotient (Quotient.mk'' UpperHalfPlane.I))
  refine (FiniteHolomorphicMap.mem_branchValues_iff _ _).2 ⟨x, hx, ?_⟩
  rw [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] at hx ⊢
  rw [localMultiplicity_eq_two_of_mem_fiber_I hx]
  norm_num

end TauCeti.Examples.GammaOneThirteen
