/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of corestriction from a normal subgroup

Let $`U` be an open normal subgroup of finite index in a profinite group $`G`, and $`M` a discrete
$`G`-module. Restriction back to $`U` of the corestriction from $`U` is the norm of the conjugation
action of $`G / U` on the cohomology of $`U`, in every degree $`n`:

```
res^G_U ∘ cor^G_U = ∑_{gU ∈ G ⧸ U} (g)_* : Hⁿ(U, M) ⟶ Hⁿ(U, M),
```

for any choice of representatives $`g` of the cosets, where $`(g)_*` is the conjugation
{name}`TauCeti.ContinuousCohomology.conjNormalMap`. This is the case $`V = U` of the Mackey
double-coset formula, in which every double coset is a single coset and every Mackey subgroup is
$`U` itself. In degree one on the explicit model it is
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent")}`TauCeti.ContCohomology.explicitRes1_explicitCor1_of_normal`.

## Main results

* {forward}`TauCeti.ContinuousCohomology.corestriction_comp_res_eq_sum_conjNormalMap`: for an open
  normal subgroup $`U`, $`\operatorname{res} \circ \operatorname{cor}` is the sum of the
  conjugations $`(g)_*` over a transversal of $`G / U`.
* {forward}`TauCeti.trivialF2CorMap_comp_trivialF2ResMap_eq_sum`: the same statement with trivial
  $`\mathbb{F}_2` coefficients, where $`(g)_*` is pullback along the conjugation
  $`u \mapsto g^{-1} u g` of $`U`.

## References

* K. S. Brown, _Cohomology of Groups_, Chapter III, (9.5)(ii).
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.5.6).
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open TauCeti.ContCohomology

universe u

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : Subgroup G) [U.Normal] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
  (hU : IsOpen (U : Set G)) [U.FiniteIndex]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [U.FiniteIndex] in
/-- A normal subgroup {lean}`U` lies in its conjugate $`gUg^{-1}`, stated with
{name}`MulEquiv.toMonoidHom` as {name}`DiscreteCoind.conj` takes it; Mathlib's
{name}`Subgroup.Normal.map_conj_eq` uses the {name}`MonoidHomClass` coercion instead, which is the
same map up to definitional unfolding. -/
private theorem le_map_conj_toMonoidHom (g : G) : U ≤ U.map (MulAut.conj g).toMonoidHom :=
  (Subgroup.Normal.map_conj_eq U g).ge

/-- The conjugation $`f \mapsto (x \mapsto g \cdot f(g^{-1} x))` of $`\operatorname{Coind}_U^G M`,
for normal {lean}`U`, as an endomorphism of its coefficient object. Shapiro's map carries its
coefficient map to $`(g)_*` ({name}`shapiroMap_comp_conjNormalMap`). -/
private noncomputable abbrev conjCoind (g : G) :
    ofDiscreteModule ℤ G (DiscreteCoind G U M) ⟶ ofDiscreteModule ℤ G (DiscreteCoind G U M) :=
  ofDiscreteModuleMap
    (DiscreteCoind.conj U U M g (le_map_conj_toMonoidHom U g)).toAddMonoidHom.toIntLinearMap
    fun h F => _root_.map_smul (DiscreteCoind.conj U U M g (le_map_conj_toMonoidHom U g)) h F

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- *The trace followed by the unit is the norm of conjugation* on $`\operatorname{Coind}_U^G M`,
for normal {lean}`U` and any transversal {lean}`t` of $`G / U`. -/
private theorem trace_comp_unit_eq_sum_conjCoind (t : G ⧸ U → G)
    (ht : ∀ x : G ⧸ U, (t x : G ⧸ U) = x) :
    ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
        (fun g f => _root_.map_smul (DiscreteCoind.trace G U M) g f) ≫
      ofDiscreteModuleMap (DiscreteCoind.unit G U M).toAddMonoidHom.toIntLinearMap
        (fun g m => _root_.map_smul (DiscreteCoind.unit G U M) g m) =
      ∑ x, conjCoind U M (t x) := by
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (Φ : DiscreteCoind G U M) =>
    DiscreteCoind.ext fun y => ?_)
  -- Evaluation at `Φ` and then at `y` is additive in the morphism.
  let ev : (ofDiscreteModule ℤ G (DiscreteCoind G U M) ⟶
      ofDiscreteModule ℤ G (DiscreteCoind G U M)) →+ M :=
    AddMonoidHom.mk' (fun f => DFunLike.coe (F := DiscreteCoind G U M) (f.hom Φ) y)
      fun _ _ => rfl
  have hl : DFunLike.coe (F := DiscreteCoind G U M)
      ((ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
          (fun g f => _root_.map_smul (DiscreteCoind.trace G U M) g f) ≫
        ofDiscreteModuleMap (DiscreteCoind.unit G U M).toAddMonoidHom.toIntLinearMap
          (fun g m => _root_.map_smul (DiscreteCoind.unit G U M) g m)).hom Φ) y =
      y • DiscreteCoind.trace G U M Φ :=
    DiscreteCoind.unit_apply _ y
  refine hl.trans (Eq.trans ?_ (map_sum ev _ _).symm)
  rw [DiscreteCoind.trace_eq_sum_transversal (fun x => y⁻¹ * t (y • x))
      (fun x => by rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ht, inv_smul_smul]),
    Finset.smul_sum]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (Equiv.sum_comp (MulAction.toPerm y : Equiv.Perm (G ⧸ U)) fun x => ev (conjCoind U M (t x)))
  rw [smul_smul, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  exact (DiscreteCoind.conj_apply _ _ Φ y).symm

/-- *Restriction of corestriction from a normal subgroup* (Brown III (9.5)(ii)). For an open normal
subgroup {lean}`U` of finite index in a profinite group {lean}`G`, a discrete {lean}`G`-module
{lean}`M` and any transversal {lean}`t` of $`G / U`, restriction to {lean}`U` of the corestriction
from {lean}`U` is the sum of the conjugations $`(t(x))_*` on $`H^n(U, M)`, in every degree:

```
res^G_U ∘ cor^G_U = ∑_{x ∈ G ⧸ U} (t x)_*.
```
-/
theorem corestriction_comp_res_eq_sum_conjNormalMap (t : G ⧸ U → G)
    (ht : ∀ x : G ⧸ U, (t x : G ⧸ U) = x) (n : ℕ) :
    corestriction U M hU n ≫ res U (ofDiscreteModule ℤ G M) n =
      ∑ x, conjNormalMap U M (t x) n :=
  corestriction_comp_res_eq_sum_of_trace_comp_unit U M hU U n _ _
    (trace_comp_unit_eq_sum_conjCoind U M t ht) fun x => shapiroMap_comp_conjNormalMap U M (t x) n

end TauCeti.ContinuousCohomology

/-! ### Trivial $`\mathbb{F}_2` coefficients -/

namespace TauCeti

open TauCeti.ContinuousCohomology

universe u

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex TopRep.distribMulAction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G)) [U.FiniteIndex]

/-- *Restriction of corestriction from a normal subgroup, with trivial $`\mathbb{F}_2`
coefficients*: for an open normal subgroup {lean}`U` of finite index and any transversal {lean}`t`
of $`G / U`, restriction of the corestriction from {lean}`U` is the sum over $`x \in G / U` of the
pullbacks along the conjugations $`u \mapsto t(x)^{-1} u \, t(x)` of {lean}`U`, in every degree. -/
theorem trivialF2CorMap_comp_trivialF2ResMap_eq_sum (t : G ⧸ U → G)
    (ht : ∀ x : G ⧸ U, (t x : G ⧸ U) = x) (n : ℕ) :
    trivialF2CorMap G U hU n ≫ trivialF2ResMap G U n =
      ∑ x, trivialF2Map (ContinuousMonoidHom.ofClass
        (ContinuousAut.conjNormal (t x)⁻¹ : ContinuousAut U)) n := by
  let M := (trivialF2 G).V
  have hM := ofDiscreteModule_subgroup_trivialF2 G U
  -- Restriction with trivial coefficients is restriction of `ofDiscreteModule ℤ G M`, read through
  -- the identifications of the coefficient objects; generalize the target object so that its
  -- identification with the model can be substituted away.
  have hres : ∀ (X : TopRep ℤ G) (hX : ofDiscreteModule ℤ G M = X)
      (hX' : TopRep.res (U.subtype : U →* G) X = trivialF2 U),
      eqToHom (congrArg (continuousCohomology n) hX) ≫ res U X n ≫
          eqToHom (congrArg (continuousCohomology n) hX') =
        res U (ofDiscreteModule ℤ G M) n ≫ eqToHom (congrArg (continuousCohomology n) hM) := by
    rintro X rfl hX'
    rw [eqToHom_refl, Category.id_comp]
  rw [trivialF2CorMap_def, trivialF2ResMap_def, Category.assoc, Category.assoc,
    hres _ (ofDiscreteModule_trivialF2 G) (res_trivialF2_hom U.subtype)]
  simp only [← eqToHom_conjNormalMap_eqToHom, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  -- Compared in term mode: the codomains `Hⁿ(U, res_U M)` and `Hⁿ(U, M)` of `res ∘ cor` and of
  -- the sum of the conjugations agree only up to `res_ofDiscreteModule`.
  exact congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _)
    (corestriction_comp_res_eq_sum_conjNormalMap U M hU t ht n)))

end TauCeti
