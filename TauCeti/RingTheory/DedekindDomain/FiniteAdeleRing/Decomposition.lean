/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite adele ring split along a finite set of places

Let $`R` be a Dedekind domain with fraction field $`K` and let $`S` be a set of height one primes of
$`R`. The finite adele ring away from $`S`, $`\mathbb{A}_{K,f}^S`, is the restricted product of the
completions $`K_v` with respect to the local integers $`\mathcal{O}_v` over the primes
$`v \notin S`. It is a topological $`K`-algebra, and forgetting the coordinates at $`S` is a
continuous $`K`-algebra map $`\mathbb{A}_{K,f} \to \mathbb{A}_{K,f}^S`.

For a finite set $`S`, the finite adele ring is the product of the completions at $`S` and the
finite adele ring away from $`S`:
$`\mathbb{A}_{K,f} \simeq (\prod_{v \in S} K_v) \times \mathbb{A}_{K,f}^S`, an isomorphism of
topological $`K`-algebras that is coordinatewise the identity. It is the additive away decomposition
{name}`TauCeti.addAwayDecomposition` of the restricted product, which is multiplicative and
$`K`-linear because it does not change any coordinate, and whose inverse is continuous because the
local integers are open.

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.Away` of $`R`, $`K` and $`S`: the finite adele ring
  away from $`S`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.restrictAway` of $`K` and $`S`: the continuous
  $`K`-algebra map $`\mathbb{A}_{K,f} \to \mathbb{A}_{K,f}^S` forgetting the coordinates at $`S`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.Away.integers`: the open subring integral at every
  place outside $`S`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.awayEquiv` of $`R`, $`K` and the finiteness hypothesis
  $`hS`: the isomorphism of topological $`K`-algebras
  $`\mathbb{A}_{K,f} \simeq (\prod_{v \in S} K_v) \times \mathbb{A}_{K,f}^S` for a finite set $`S`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.extendByZero` of the finiteness hypothesis $`hS`:
  extension by zero $`\mathbb{A}_{K,f}^S \to \mathbb{A}_{K,f}`, the additive section
  $`y \mapsto \operatorname{awayEquiv}(R, K, hS)^{-1}(0, y)` of
  {forward}`IsDedekindDomain.FiniteAdeleRing.restrictAway` of $`K` and $`S`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.piIntegers` of $`K` and $`S`: the integers
  $`\prod_{v \in S} \mathcal{O}_v` of $`\prod_{v \in S} K_v`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.restrictAt` of $`K` and $`S`: the restriction
  $`\mathbb{A}_{K,f} \to \prod_{v \in S} K_v`, for any set $`S`, and
  {forward}`IsDedekindDomain.FiniteAdeleRing.extendByZeroAt` of the finiteness hypothesis $`hS` its
  additive section $`y \mapsto \operatorname{awayEquiv}(R, K, hS)^{-1}(y, 0)` for finite $`S`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.extendByOneUnits` of the finiteness hypothesis $`hS`:
  the finite idele with given components at the places of a finite set $`S` and $`1` elsewhere.

## References

{forward (full := IsDedekindDomain.FiniteAdeleRing.piIntegers)}`piIntegers`,
{forward (full := IsDedekindDomain.FiniteAdeleRing.restrictAt)}`restrictAt` and
{forward (full := IsDedekindDomain.FiniteAdeleRing.extendByZeroAt)}`extendByZeroAt` play the roles
of the source's evaluation-at-places map and the source's map building an adele from local
components behind the source's lemma on reading off a split tame character at a place in
[src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean][SplitTameCharacters] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean); here they come from the decomposition
{forward (full := IsDedekindDomain.FiniteAdeleRing.awayEquiv)}`awayEquiv`.

* A. Borel, _Some finiteness properties of adele groups over number fields_, Publ. Math. IHÉS 16
  (1963), §1.2, p. 7.

[SplitTameCharacters]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum Filter
open scoped RestrictedProduct

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- The finite adele ring away from a set {lean}`S` of finite places, $`\mathbb{A}_{K,f}^S`: the
restricted product of the completions $`K_v` with respect to the local integers $`\mathcal{O}_v`
over the height one primes $`v \notin S`. No finiteness of {lean}`S` is needed to form it. -/
@[expose] def Away : Type _ :=
  Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
    [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

namespace Away

instance instCommRing : CommRing (Away R K S) := inferInstanceAs <| CommRing <|
  Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
    [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

instance instTopologicalSpace : TopologicalSpace (Away R K S) := inferInstanceAs <|
  TopologicalSpace <|
    Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
      [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

instance instIsTopologicalRing : IsTopologicalRing (Away R K S) :=
  haveI : Fact (∀ v : {v : HeightOneSpectrum R // v ∉ S},
      IsOpen (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  RestrictedProduct.isTopologicalRing fun v : {v : HeightOneSpectrum R // v ∉ S} ↦
    v.val.adicCompletion K

instance instDFunLike :
    DFunLike (Away R K S) {v : HeightOneSpectrum R // v ∉ S} fun v ↦ v.val.adicCompletion K where
  coe a := a.val
  coe_injective _ _ := Subtype.ext

variable {R K S}

@[ext]
theorem ext {a b : Away R K S} (h : ∀ v, a v = b v) : a = b :=
  Subtype.ext <| funext h

@[simp]
theorem one_apply (v : {v : HeightOneSpectrum R // v ∉ S}) : (1 : Away R K S) v = 1 :=
  (rfl)

@[simp]
theorem zero_apply (v : {v : HeightOneSpectrum R // v ∉ S}) : (0 : Away R K S) v = 0 :=
  (rfl)

@[simp]
theorem neg_apply (a : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) : (-a) v = -a v :=
  (rfl)

@[simp]
theorem add_apply (a b : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (a + b) v = a v + b v :=
  (rfl)

@[simp]
theorem sub_apply (a b : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (a - b) v = a v - b v :=
  (rfl)

@[simp]
theorem mul_apply (a b : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (a * b) v = a v * b v :=
  (rfl)

/-- The subring of finite adeles away from {lean}`S` integral at every place outside {lean}`S`. -/
def integers : Subring (Away R K S) where
  carrier := {x | ∀ v : (Sᶜ : Set (HeightOneSpectrum R)), x v ∈ v.val.adicCompletionIntegers K}
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' hx hy v := by simpa only [add_apply] using add_mem (hx v) (hy v)
  mul_mem' hx hy v := by simpa only [mul_apply] using mul_mem (hx v) (hy v)
  neg_mem' hx v := by simpa only [neg_apply] using neg_mem (hx v)

/-- Integrality in the away ring means integrality in each of its local coordinates. -/
@[simp] theorem mem_integers {x : Away R K S} :
    x ∈ integers ↔ ∀ v : (Sᶜ : Set (HeightOneSpectrum R)), x v ∈ v.val.adicCompletionIntegers K :=
  Iff.rfl

/-- Integers in the away ring form an open subring for any omitted set {lean}`S`. -/
theorem isOpen_integers :
    IsOpen (↑(integers : Subring (Away R K S)) : Set (Away R K S)) :=
  RestrictedProduct.isOpen_forall_mem (fun _ ↦ Valued.isOpen_valuationSubring _)

end Away

/-- Forgetting the coordinates at {lean}`S`, as a ring homomorphism. It is upgraded to the
continuous {lean}`K`-algebra map {forward}`restrictAway` once {lean}`Away R K S` carries its
{lean}`K`-algebra structure. -/
def restrictAwayRingHom : FiniteAdeleRing R K →+* Away R K S :=
  RestrictedProduct.mapAlongRingHom (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v : {v : HeightOneSpectrum R // v ∉ S} ↦ v.val.adicCompletion K) Subtype.val
    Subtype.val_injective.tendsto_cofinite (fun _ ↦ RingHom.id _) (.of_forall fun _ _ hx ↦ hx)

@[simp]
theorem restrictAwayRingHom_apply (x : FiniteAdeleRing R K)
    (v : {v : HeightOneSpectrum R // v ∉ S}) :
    restrictAwayRingHom R K S x v = x v :=
  (rfl)

/-- The finite adele ring away from {lean}`S` is a {lean}`K`-algebra through the diagonal embedding
of {lean}`K` followed by forgetting the coordinates at {lean}`S`. -/
instance Away.instAlgebra : Algebra K (Away R K S) :=
  ((restrictAwayRingHom R K S).comp (algebraMap K (FiniteAdeleRing R K))).toAlgebra

@[simp]
theorem Away.algebraMap_apply (x : K) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    algebraMap K (Away R K S) x v = (x : v.val.adicCompletion K) :=
  (rfl)

variable {R} in
/-- Forgetting the coordinates at {lean}`S`: the continuous {lean}`K`-algebra map
$`\mathbb{A}_{K,f} \to \mathbb{A}_{K,f}^S`. -/
def restrictAway : FiniteAdeleRing R K →A[K] Away R K S where
  __ := restrictAwayRingHom R K S
  commutes' _ := (rfl)
  cont := RestrictedProduct.mapAlong_continuous (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v : {v : HeightOneSpectrum R // v ∉ S} ↦ v.val.adicCompletion K) Subtype.val
    Subtype.val_injective.tendsto_cofinite (fun _ ↦ id) (.of_forall fun _ _ hx ↦ hx)
    fun _ ↦ continuous_id

variable {K S} in
@[simp]
theorem restrictAway_apply (x : FiniteAdeleRing R K) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    restrictAway K S x v = x v :=
  (rfl)

variable {R K S} in
/-- The restriction of a finite adele to the places outside {lean}`S` is integral exactly when the
original adele is {lean}`S`-integral. -/
theorem restrictAway_mem_integers_iff {x : FiniteAdeleRing R K} :
    restrictAway K S x ∈ Away.integers ↔ x ∈ sIntegralAdeles R K S := by
  simp only [Away.mem_integers, restrictAway_apply, mem_sIntegralAdeles, Subtype.forall,
    Set.mem_compl_iff]

/-! ### The splitting along a finite set of places -/

variable {S}

/-- The local integers $`\mathcal{O}_v \subseteq K_v` as additive subgroups, the reference family of
the restricted product $`\mathbb{A}_{K,f}`. -/
private abbrev integersAddSubgroup (v : HeightOneSpectrum R) : AddSubgroup (v.adicCompletion K) :=
  (v.adicCompletionIntegers K).toAddSubgroup

/-- The additive away decomposition of the restricted product $`\mathbb{A}_{K,f}`. -/
private abbrev addDecomposition (hS : S.Finite) :=
  TauCeti.addAwayDecomposition S hS (integersAddSubgroup R K)

private theorem addDecomposition_fst (hS : S.Finite) (x : FiniteAdeleRing R K) (v : S) :
    (addDecomposition R K hS x).1 v = x v :=
  TauCeti.addAwayDecomposition_fst S hS (integersAddSubgroup R K) x v

private theorem addDecomposition_snd (hS : S.Finite) (x : FiniteAdeleRing R K)
    (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (addDecomposition R K hS x).2 v = x v :=
  TauCeti.addAwayDecomposition_snd S hS (integersAddSubgroup R K) x v

/-- For a finite set {lean}`S` of finite places, the finite adele ring is the product of the
completions at {lean}`S` and the finite adele ring away from {lean}`S`,
$`\mathbb{A}_{K,f} \simeq (\prod_{v \in S} K_v) \times \mathbb{A}_{K,f}^S`, as topological
{lean}`K`-algebras. Both directions are coordinatewise the identity: $`x` goes to
$`((x v)_{v \in S}, (x v)_{v \notin S})`. -/
def awayEquiv (hS : S.Finite) :
    FiniteAdeleRing R K ≃A[K] (∀ v : S, v.val.adicCompletion K) × Away R K S where
  toAlgEquiv := AlgEquiv.ofCommutes
    { toFun x := addDecomposition R K hS x
      invFun y := (addDecomposition R K hS).symm y
      left_inv := (addDecomposition R K hS).left_inv
      right_inv := (addDecomposition R K hS).right_inv
      map_add' := (addDecomposition R K hS).map_add'
      -- `TauCeti.addAwayDecomposition` is stated for `TauCeti.RestrictedProductAddGroup`, of
      -- which `FiniteAdeleRing R K` and `Away R K S` are type synonyms, so `change` restates each
      -- component of the goal at the synonyms, where multiplication is coordinatewise
      -- (`FiniteAdeleRing.mul_apply`).
      map_mul' x y := by
        refine Prod.ext (funext fun v ↦ ?_) (Away.ext fun v ↦ ?_)
        · change (addDecomposition R K hS (x * y)).1 v =
            (addDecomposition R K hS x).1 v * (addDecomposition R K hS y).1 v
          simp only [addDecomposition_fst, FiniteAdeleRing.mul_apply]
        · change (addDecomposition R K hS (x * y)).2 v =
            (addDecomposition R K hS x).2 v * (addDecomposition R K hS y).2 v
          simp only [addDecomposition_snd, FiniteAdeleRing.mul_apply] }
    fun c ↦ by
      refine Prod.ext (funext fun v ↦ ?_) (Away.ext fun v ↦ ?_)
      · exact addDecomposition_fst R K hS (algebraMap K (FiniteAdeleRing R K) c) v
      · exact addDecomposition_snd R K hS (algebraMap K (FiniteAdeleRing R K) c) v
  continuous_toFun := TauCeti.continuous_addAwayDecomposition S hS (integersAddSubgroup R K)
  continuous_invFun := TauCeti.continuous_addAwayDecomposition_symm S hS
    (integersAddSubgroup R K) fun v _ ↦ Valued.isOpen_valuationSubring _

variable (hS : S.Finite)

/-- The component of {name}`awayEquiv` at a place $`v \in S` is the coordinate at {lean}`v`. -/
@[simp]
theorem awayEquiv_apply_fst (x : FiniteAdeleRing R K) (v : S) :
    (awayEquiv R K hS x).1 v = x v :=
  addDecomposition_fst R K hS x v

/-- The component of {name}`awayEquiv` away from {lean}`S` is the restriction {name}`restrictAway`.
-/
@[simp]
theorem awayEquiv_apply_snd (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS x).2 = restrictAway K S x :=
  Away.ext fun v ↦ addDecomposition_snd R K hS x v

@[simp]
theorem awayEquiv_symm_apply_of_mem (y : (∀ v : S, v.val.adicCompletion K) × Away R K S)
    (v : HeightOneSpectrum R) (hv : v ∈ S) :
    (awayEquiv R K hS).symm y v = y.1 ⟨v, hv⟩ :=
  TauCeti.addAwayDecomposition_symm_apply_of_mem S hS (integersAddSubgroup R K) y v hv

@[simp]
theorem awayEquiv_symm_apply_of_notMem (y : (∀ v : S, v.val.adicCompletion K) × Away R K S)
    (v : HeightOneSpectrum R) (hv : v ∉ S) :
    (awayEquiv R K hS).symm y v = y.2 ⟨v, hv⟩ :=
  TauCeti.addAwayDecomposition_symm_apply_of_notMem S hS (integersAddSubgroup R K) y v
    hv

variable {R K} in
/-- Extending by zero at the omitted places preserves and reflects integrality. -/
theorem awayEquiv_symm_zero_mem_integralAdeles_iff (x : Away R K S) :
    (awayEquiv R K hS).symm (0, x) ∈ integralAdeles R K ↔ x ∈ Away.integers := by
  rw [mem_integralAdeles, Away.mem_integers]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rcases v with ⟨v, hv⟩
    simpa only [awayEquiv_symm_apply_of_notMem _ _ hS _ _ hv] using h v
  · by_cases hv : v ∈ S
    · simp [hv]
    · simpa only [awayEquiv_symm_apply_of_notMem _ _ hS _ _ hv] using h ⟨v, hv⟩


section extendByZero

variable {R K}

/-- Extension by zero $`\mathbb{A}_f^S \to \mathbb{A}_f`,
{lean}`fun y ↦ (awayEquiv R K hS).symm (0, y)`, as an additive map. -/
noncomputable def extendByZero : Away R K S →+ FiniteAdeleRing R K :=
  AddMonoidHom.mk' (fun y ↦ (awayEquiv R K hS).symm (0, y)) fun y z ↦ by
    rw [← map_add, Prod.mk_add_mk, add_zero]

/-- {lean}`extendByZero (K := K) hS` is the map {lean}`fun y ↦ (awayEquiv R K hS).symm (0, y)`. -/
theorem coe_extendByZero :
    ⇑(extendByZero (K := K) hS) = fun y ↦ (awayEquiv R K hS).symm (0, y) := by
  rw [extendByZero, AddMonoidHom.mk'_apply]

/-- The defining formula {lean}`extendByZero hS y = (awayEquiv R K hS).symm (0, y)`. -/
@[simp]
theorem extendByZero_apply (y : Away R K S) :
    extendByZero hS y = (awayEquiv R K hS).symm (0, y) := by
  rw [coe_extendByZero]

/-- Extension by zero is continuous. -/
@[fun_prop]
theorem continuous_extendByZero : Continuous (extendByZero (K := K) hS) := by
  rw [coe_extendByZero]
  fun_prop

/-- Extension by zero is a section of {name}`restrictAway`. -/
theorem restrictAway_extendByZero (y : Away R K S) : restrictAway K S (extendByZero hS y) = y := by
  rw [extendByZero_apply, ← awayEquiv_apply_snd R K hS, ContinuousAlgEquiv.apply_symm_apply]

end extendByZero

section restrictAt

variable {R} (S)

/-- The integers $`\prod_{v \in S} \mathcal{O}_v` of the product of the completions at a set
{lean}`S` of places. -/
def piIntegers : Subring (∀ v : S, v.val.adicCompletion K) where
  carrier := {y | ∀ v, y v ∈ v.val.adicCompletionIntegers K}
  mul_mem' hy hz v := mul_mem (hy v) (hz v)
  one_mem' _ := one_mem _
  add_mem' hy hz v := add_mem (hy v) (hz v)
  zero_mem' _ := zero_mem _
  neg_mem' hy v := neg_mem (hy v)

variable {K S} in
/-- An element of $`\prod_{v \in S} K_v` lies in $`\prod_{v \in S} \mathcal{O}_v` exactly when every
component is integral. -/
@[simp]
theorem mem_piIntegers {y : ∀ v : S, v.val.adicCompletion K} :
    y ∈ piIntegers K S ↔ ∀ v, y v ∈ v.val.adicCompletionIntegers K :=
  Iff.rfl

/-- The restriction $`\mathbb{A}_f \to \prod_{v \in S} K_v` to the components at a set {lean}`S` of
places. -/
def restrictAt : FiniteAdeleRing R K →+* ∀ v : S, v.val.adicCompletion K :=
  RingHom.pi fun v ↦ RestrictedProduct.evalRingHom _ v.val

variable {K S} in
/-- The component of the restriction to {lean}`S` at $`v \in S` is the component at {lean}`v`. -/
@[simp]
theorem restrictAt_apply (x : FiniteAdeleRing R K) (v : S) : restrictAt K S x v = x v :=
  (rfl)

/-- The restriction to a set of places is continuous. -/
@[fun_prop]
theorem continuous_restrictAt : Continuous (restrictAt K S) :=
  continuous_pi fun v ↦ RestrictedProduct.continuous_eval v.val

variable {K S}

/-- The first component of the decomposition {name}`awayEquiv` along a finite set {lean}`S` is the
restriction to {lean}`S`. -/
theorem awayEquiv_apply_fst_eq_restrictAt (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS x).1 = restrictAt K S x :=
  funext fun v ↦ awayEquiv_apply_fst R K hS x v

/-- Restricting {lean}`(awayEquiv R K hS).symm y` to the finite set {lean}`S` recovers the first
component of {lean}`y`. -/
@[simp]
theorem restrictAt_awayEquiv_symm
    (y : (∀ v : S, v.val.adicCompletion K) × Away R K S) :
    restrictAt K S ((awayEquiv R K hS).symm y) = y.1 := by
  rw [← awayEquiv_apply_fst_eq_restrictAt hS, ContinuousAlgEquiv.apply_symm_apply]

/-- Extension by zero $`\prod_{v \in S} K_v \to \mathbb{A}_f` from a finite set {lean}`S`,
{lean}`fun y ↦ (awayEquiv R K hS).symm (y, 0)`, as a non-unital ring homomorphism. -/
def extendByZeroAt : (∀ v : S, v.val.adicCompletion K) →ₙ+* FiniteAdeleRing R K where
  toFun y := (awayEquiv R K hS).symm (y, 0)
  map_mul' y z := by rw [← map_mul, Prod.mk_mul_mk, zero_mul]
  map_zero' := by rw [Prod.mk_zero_zero, map_zero]
  map_add' y z := by rw [← map_add, Prod.mk_add_mk, add_zero]

/-- The defining formula {lean}`extendByZeroAt hS y = (awayEquiv R K hS).symm (y, 0)`. -/
@[simp]
theorem extendByZeroAt_apply (y : ∀ v : S, v.val.adicCompletion K) :
    extendByZeroAt hS y = (awayEquiv R K hS).symm (y, 0) :=
  (rfl)

/-- At a place $`v \in S`, the extension by zero of {lean}`y` has the component of {lean}`y`. -/
theorem extendByZeroAt_apply_of_mem (y : ∀ v : S, v.val.adicCompletion K)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    extendByZeroAt hS y v = y ⟨v, hv⟩ :=
  awayEquiv_symm_apply_of_mem R K hS _ v hv

/-- At a place $`v \notin S`, the extension by zero of {lean}`y` has component $`0`. -/
theorem extendByZeroAt_apply_of_notMem (y : ∀ v : S, v.val.adicCompletion K)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    extendByZeroAt hS y v = 0 :=
  awayEquiv_symm_apply_of_notMem R K hS _ v hv

/-- Extension by zero from {lean}`S` is continuous. -/
@[fun_prop]
theorem continuous_extendByZeroAt : Continuous (extendByZeroAt (K := K) hS) := by
  simp_rw [funext (extendByZeroAt_apply hS)]
  fun_prop

/-- Extension by zero from {lean}`S` is a section of {name}`restrictAt`. -/
theorem restrictAt_extendByZeroAt (y : ∀ v : S, v.val.adicCompletion K) :
    restrictAt K S (extendByZeroAt hS y) = y :=
  restrictAt_awayEquiv_symm hS (y, 0)

/-- The finite idele with components $`t` at the places of a finite set {lean}`S` and $`1`
elsewhere. -/
def extendByOneUnits : (∀ v : S, v.val.adicCompletion K)ˣ →* (FiniteAdeleRing R K)ˣ :=
  Units.map ((awayEquiv R K hS).symm.toAlgEquiv.toRingHom.toMonoidHom.comp (MonoidHom.inl _ _))

/-- The finite idele {lean}`extendByOneUnits hS t` is the finite adele with components $`(t, 1)` in
the decomposition {name}`awayEquiv`. -/
theorem coe_extendByOneUnits (t : (∀ v : S, v.val.adicCompletion K)ˣ) :
    (extendByOneUnits hS t : FiniteAdeleRing R K) =
      (awayEquiv R K hS).symm ((t : ∀ v : S, v.val.adicCompletion K), 1) :=
  (rfl)

/-- The finite idele {lean}`extendByOneUnits hS t` has component $`t(v)` at a place $`v \in S`. -/
@[simp]
theorem extendByOneUnits_apply_of_mem (t : (∀ v : S, v.val.adicCompletion K)ˣ)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    (extendByOneUnits hS t : FiniteAdeleRing R K) v =
      (t : ∀ v : S, v.val.adicCompletion K) ⟨v, hv⟩ := by
  rw [coe_extendByOneUnits, awayEquiv_symm_apply_of_mem R K hS _ v hv]

/-- The finite idele {lean}`extendByOneUnits hS t` has component $`1` at a place $`v \notin S`. -/
@[simp]
theorem extendByOneUnits_apply_of_notMem (t : (∀ v : S, v.val.adicCompletion K)ˣ)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (extendByOneUnits hS t : FiniteAdeleRing R K) v = 1 := by
  rw [coe_extendByOneUnits, awayEquiv_symm_apply_of_notMem R K hS _ v hv, Away.one_apply]

/-- Restricting {lean}`extendByOneUnits hS t` to {lean}`S` recovers {lean}`t`. -/
@[simp]
theorem restrictAt_extendByOneUnits (t : (∀ v : S, v.val.adicCompletion K)ˣ) :
    restrictAt K S (extendByOneUnits hS t : FiniteAdeleRing R K) = t :=
  funext fun v ↦ by rw [restrictAt_apply, extendByOneUnits_apply_of_mem hS t v.property]

end restrictAt

end IsDedekindDomain.FiniteAdeleRing
