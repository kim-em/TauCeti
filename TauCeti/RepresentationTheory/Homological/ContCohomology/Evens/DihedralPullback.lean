/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.DihedralSixteen
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.IndexTwoNorm
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.IndexTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The index-two graph cochain as a pullback of the $`D_{16}` extension cocycle

Let $`U` be a subgroup of index two of a group $`G`, let $`s` be an element outside $`U` and let
$`\alpha` from $`U` to {lean}`Multiplicative (ZMod 2)` be a homomorphism. The two-point graph
cochain $`\nu_{\alpha}` of
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Cochain` represents the
index-two Evens norm of $`\alpha`. This file identifies $`\nu_{\alpha}`, on the nose, with the
pullback of the factor set of the central extension $`1 \to C_2 \to D_{16} \to C_2 \wr C_2 \to 1`
plus an explicit coboundary.

The universal case is the base group $`U_0 = C_2 \times C_2` of $`C_2 \wr C_2` with its tautological
character $`(a, b, 0) \mapsto a`. At every element $`t = (a, 0, 1)` outside $`U_0` the two Shapiro
components of the tautological character are the first two coordinates, and the graph cochain is

```
ν_taut = c_{D₁₆} + δ w,        w (a, b, c) = a + c,
```

where $`c_{D_{16}}` is the factor set {name}`TauCeti.wreathD16Cocycle` and $`w` is the indicator of
$`\{u, u v, s, v s\}`, with $`u = (1, 0, 0)`, $`v = (0, 1, 0)` and $`s = (0, 0, 1)`
({forward}`TauCeti.ContCohomology.evensGraphCochain_wreath`). This is a finite computation.

For general $`U`, $`s` and $`\alpha`, the *induced homomorphism*
$`\operatorname{Ind} \alpha : G \to C_2 \wr C_2,\ \gamma \mapsto (b_1(\gamma), b_s(\gamma), \chi_U(\gamma))`,
built from the two Shapiro components and the character $`\chi_U` of $`U`, is a homomorphism by the
cocycle law of the pair $`(b_1, b_s)`. It pulls $`U_0` back to $`U` and the tautological character
back to $`\alpha`, and it sends $`s` to an element of the form $`(a, 0, 1)`. Hence $`\nu_{\alpha}`
is the pullback of $`\nu_{\mathrm{taut}}` along $`\operatorname{Ind} \alpha`, and so

```
ν_α = c_{D₁₆} ∘ (Ind α × Ind α) + δ (w ∘ Ind α)
```

({forward}`TauCeti.ContCohomology.evensGraphCochain_eq_indexTwoInd_pullback`). When $`U` is open and
$`\alpha` is continuous, $`\operatorname{Ind} \alpha` is locally constant, so both pulled-back
functions are continuous. On classes, the coboundary disappears: the index-two Evens norm of the
class of $`\alpha` is the class of the pulled-back $`D_{16}` factor set,

```
N^{Ev}(α) = (Ind α)^* c_{D₁₆}
```

({forward}`TauCeti.ContCohomology.evensNormIndexTwo_eq_ind_pullback`).

Read through the signed-permutation representation $`C_2 \wr C_2 \subset O_2`,
$`\operatorname{Ind} \alpha` is the representation induced from $`\alpha`. By Kahn and Serre, the
class of $`c_{D_{16}}` is the second Stiefel–Whitney class of that representation of $`C_2 \wr C_2`,
so the identity above is the cochain-level form of the statement that the index-two Evens norm of
$`\alpha` is $`w_2` of the induced representation; the Stiefel–Whitney reading is not formalised
here.

## Main definitions

* {forward}`TauCeti.ContCohomology.wreathWitness`: the coboundary witness
  $`w = 1_{\{u, uv, s, vs\}}`.
* {forward}`TauCeti.ContCohomology.indexTwoInd`: the induced homomorphism
  $`\operatorname{Ind} \alpha : G \to C_2 \wr C_2`.

## Main results

* {forward}`TauCeti.ContCohomology.evensGraphCochain_wreath`: the universal identity
  $`\nu_{\mathrm{taut}} = c_{D_{16}} + \delta w` on $`C_2 \wr C_2`.
* {forward}`TauCeti.ContCohomology.comap_indexTwoInd_wreathBase` and
  {forward}`TauCeti.ContCohomology.wreathTautological_indexTwoInd`: $`\operatorname{Ind} \alpha`
  pulls the base group back to $`U` and the tautological character back to $`\alpha`.
* {forward}`TauCeti.ContCohomology.evensGraphCochain_indexTwoInd`: $`\nu_{\alpha}` is the pullback
  of $`\nu_{\mathrm{taut}}` along $`\operatorname{Ind} \alpha`.
* {forward}`TauCeti.ContCohomology.evensGraphCochain_eq_indexTwoInd_pullback`:
  $`\nu_{\alpha} = c_{D_{16}} \circ (\operatorname{Ind} \alpha \times \operatorname{Ind} \alpha) + \delta(w \circ \operatorname{Ind} \alpha)`.
* {forward}`TauCeti.ContCohomology.isLocallyConstant_indexTwoInd`,
  {forward}`TauCeti.ContCohomology.continuous_wreathD16Cocycle_indexTwoInd` and
  {forward}`TauCeti.ContCohomology.continuous_wreathWitness_indexTwoInd`: continuity of the
  pulled-back cocycle and witness.
* {forward}`TauCeti.ContCohomology.evensNormIndexTwo_eq_ind_pullback`: the index-two Evens norm of
  the class of $`\alpha` is the class of
  $`c_{D_{16}} \circ (\operatorname{Ind} \alpha \times \operatorname{Ind} \alpha)`.

## References

* B. Kahn, *Classes de Stiefel-Whitney de formes quadratiques et de représentations galoisiennes
  réelles*, Invent. Math. *78* (1984), 223–256, th. I.4.2 and Remarque II.2.3.
* J.-P. Serre, _L'invariant de Witt de la forme Tr(x²)_, Comment. Math. Helv. *59* (1984),
  651–676, Théorème 1′.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_, Proc. Amer. Math.
  Soc. *91* (1984), 309–313.
-/

public section

namespace TauCeti.ContCohomology

open Multiplicative WreathC2

universe u

section Universal

/-! ### The universal case: the tautological character of $`C_2 \wr C_2` -/

variable {t : WreathC2}

/-- The tautological character extended by zero is $`a(1 + c)` on coordinates. -/
private theorem evensExtend_wreathTautological (g : WreathC2) :
    evensExtend wreathBase wreathTautological g = coordA g * (1 + coordC g) := by
  by_cases h : g ∈ wreathBase
  · rw [evensExtend_of_mem h, toAdd_wreathTautological, mem_wreathBase_iff.1 h, add_zero,
      mul_one]
  · rw [evensExtend_of_notMem h, notMem_wreathBase_iff.1 h]
    generalize coordA g = a
    revert a
    decide

/-- *The first Shapiro component of the tautological character is the first coordinate,* at
every element $`t = (a, 0, 1)` outside the base group. -/
theorem evensB1_wreath (hB : coordB t = 0) (hC : coordC t = 1) (g : WreathC2) :
    evensB1 wreathBase t wreathTautological g = coordA g := by
  by_cases h : g ∈ wreathBase
  · rw [evensB1_of_mem h, evensExtend_wreathTautological, mem_wreathBase_iff.1 h, add_zero,
      mul_one]
  · rw [evensB1_of_notMem h, evensExtend_wreathTautological, coordA_mul, coordC_mul, hB, hC,
      notMem_wreathBase_iff.1 h]
    generalize coordA g = a
    generalize coordA t = a'
    revert a a'
    decide

/-- *The second Shapiro component of the tautological character is the second coordinate,* at
every element $`t = (a, 0, 1)` outside the base group. -/
theorem evensBs_wreath (hB : coordB t = 0) (hC : coordC t = 1) (g : WreathC2) :
    evensBs wreathBase t wreathTautological g = coordB g := by
  rw [evensBs_apply, evensB1_wreath hB hC, coordA_mul, coordA_inv, coordC_inv, hB, hC]
  generalize coordA g = a
  generalize coordB g = b
  generalize coordA t = a'
  revert a b a'
  decide

/-- *The coboundary witness* $`w = 1_{\{u, uv, s, vs\}}` on $`C_2 \wr C_2`, which on coordinates is
$`a + c` ({forward}`TauCeti.ContCohomology.wreathWitness_eq_one_iff`). Its coboundary is the
difference between the graph cochain of the tautological character and the $`D_{16}` extension
cocycle. -/
def wreathWitness (g : WreathC2) : ZMod 2 := coordA g + coordC g

/-- The witness is the indicator of $`\{u, uv, s, vs\}`, with $`u = (1, 0, 0)`, $`v = (0, 1, 0)` and
$`s = (0, 0, 1)`. -/
theorem wreathWitness_eq_one_iff (g : WreathC2) :
    wreathWitness g = 1 ↔
      g = mk 1 0 0 ∨ g = mk 1 0 0 * mk 0 1 0 ∨ g = mk 0 0 1 ∨ g = mk 0 1 0 * mk 0 0 1 := by
  rw [← mk_coordA_coordB_coordC g]
  simp only [wreathWitness, coordA_mk, coordC_mk, mk_mul_mk, mk_inj]
  generalize coordA g = a
  generalize coordB g = b
  generalize coordC g = c
  revert a b c
  decide

/-- *The universal identity:* the graph cochain of the tautological character of $`C_2 \wr C_2`, at
every element $`t = (a, 0, 1)` outside the base group, is the $`D_{16}` extension cocycle plus the
coboundary of the witness, $`\nu_{\mathrm{taut}} = c_{D_{16}} + \delta w`. This is an identity of
cochains; the consequence that the index-two Evens norm of the tautological character is the class
of the extension $`D_{16} \to C_2 \wr C_2` needs passing from cochains to classes and is not
formalised here. -/
theorem evensGraphCochain_wreath (hB : coordB t = 0) (hC : coordC t = 1) (g h : WreathC2) :
    evensGraphCochain wreathBase t wreathTautological (g, h) =
      wreathD16Cocycle (g, h) + (wreathWitness h - wreathWitness (g * h) + wreathWitness g) := by
  rw [wreathD16Cocycle_apply]
  simp only [wreathWitness, coordA_mul, coordC_mul]
  by_cases hg : g ∈ wreathBase
  · rw [evensGraphCochain_of_mem hg, evensB1_wreath hB hC, evensBs_wreath hB hC,
      mem_wreathBase_iff.1 hg]
    generalize coordA g = a₁; generalize coordB g = b₁
    generalize coordA h = a₂; generalize coordB h = b₂; generalize coordC h = c₂
    revert a₁ b₁ a₂ b₂ c₂
    decide
  · rw [evensGraphCochain_of_notMem hg, evensB1_wreath hB hC, evensB1_wreath hB hC,
      evensBs_wreath hB hC, notMem_wreathBase_iff.1 hg]
    generalize coordA g = a₁; generalize coordB g = b₁
    generalize coordA h = a₂; generalize coordB h = b₂; generalize coordC h = c₂
    revert a₁ b₁ a₂ b₂ c₂
    decide

end Universal

section IndexTwoInd

/-! ### The induced homomorphism $`\operatorname{Ind} \alpha : G \to C_2 \wr C_2` -/

variable {G : Type u} [Group G] (U : Subgroup G) (hU : U.index = 2) (s : G) (hs : s ∉ U)
  (α : U →* Multiplicative (ZMod 2))

/-- *The induced homomorphism $`\operatorname{Ind} \alpha : G \to C_2 \wr C_2`* of a homomorphism
{lean}`α` on a subgroup {lean}`U` of index two, at an element $`s \notin U`:
$`\gamma \mapsto (b_1 \gamma, b_s \gamma, \chi_U \gamma)`, with $`b_1`, $`b_s` the two Shapiro
components of {lean}`α` and $`\chi_U` the character of {lean}`U`. It is a homomorphism by the
cocycle law of the pair $`(b_1, b_s)` in the permutation module $`\mathbb{F}_2[G / U]`, which is the
multiplication of $`C_2 \wr C_2` read on coordinates. Read through $`C_2 \wr C_2 \subset O_2`, it is
the representation induced from {lean}`α`. -/
noncomputable def indexTwoInd : G →* WreathC2 :=
  MonoidHom.mk' (fun γ => mk (evensB1 U s α γ) (evensBs U s α γ)
    (toAdd (U.indexTwoCharacter hU γ))) fun γ η => by
    rw [mk_mul_mk, mk_inj, map_mul, toAdd_mul]
    by_cases hγ : γ ∈ U
    · rw [evensB1_mul_of_mem hU hs hγ, evensBs_mul_of_mem hU hs hγ,
        Subgroup.toAdd_indexTwoCharacter_of_mem hU hγ]
      simp
    · rw [evensB1_mul_of_notMem hU hs hγ, evensBs_mul_of_notMem hU hs hγ,
        Subgroup.toAdd_indexTwoCharacter_of_notMem hU hγ]
      generalize evensB1 U s α γ = a; generalize evensBs U s α γ = b
      generalize evensB1 U s α η = a'; generalize evensBs U s α η = b'
      generalize toAdd (U.indexTwoCharacter hU η) = c'
      revert a b a' b' c'
      decide

variable {U hU s hs α}

/-- $`\operatorname{Ind} \alpha (\gamma)` has coordinates
$`(b_1 \gamma, b_s \gamma, \chi_U \gamma)`. -/
theorem indexTwoInd_apply (γ : G) :
    indexTwoInd U hU s hs α γ =
      mk (evensB1 U s α γ) (evensBs U s α γ) (toAdd (U.indexTwoCharacter hU γ)) :=
  (rfl)

/-- The first coordinate of $`\operatorname{Ind} \alpha` is the first Shapiro component $`b_1`. -/
@[simp]
theorem coordA_indexTwoInd (γ : G) : coordA (indexTwoInd U hU s hs α γ) = evensB1 U s α γ := by
  rw [indexTwoInd_apply, coordA_mk]

/-- The second coordinate of $`\operatorname{Ind} \alpha` is the second Shapiro component $`b_s`. -/
@[simp]
theorem coordB_indexTwoInd (γ : G) : coordB (indexTwoInd U hU s hs α γ) = evensBs U s α γ := by
  rw [indexTwoInd_apply, coordB_mk]

/-- The third coordinate of $`\operatorname{Ind} \alpha` is the character $`\chi_U` of {lean}`U`. -/
@[simp]
theorem coordC_indexTwoInd (γ : G) :
    coordC (indexTwoInd U hU s hs α γ) = toAdd (U.indexTwoCharacter hU γ) := by
  rw [indexTwoInd_apply, coordC_mk]

/-- $`\operatorname{Ind} \alpha (\gamma)` lies in the base group exactly when {lean}`γ` lies in
{lean}`U`. -/
theorem indexTwoInd_mem_wreathBase_iff {γ : G} :
    indexTwoInd U hU s hs α γ ∈ wreathBase ↔ γ ∈ U := by
  rw [mem_wreathBase_iff, coordC_indexTwoInd, toAdd_eq_zero, Subgroup.indexTwoCharacter_eq_one_iff]

variable (U hU s hs α)

/-- *$`\operatorname{Ind} \alpha` pulls the base group of $`C_2 \wr C_2` back to {lean}`U`.* -/
theorem comap_indexTwoInd_wreathBase : wreathBase.comap (indexTwoInd U hU s hs α) = U :=
  Subgroup.ext fun _ => indexTwoInd_mem_wreathBase_iff

/-- *$`\operatorname{Ind} \alpha` pulls the tautological character back to {lean}`α`:* on {lean}`U`,
which $`\operatorname{Ind} \alpha` maps into the base group, the first coordinate of
$`\operatorname{Ind} \alpha` is {lean}`α`. -/
theorem coordA_indexTwoInd_coe (γ : U) : coordA (indexTwoInd U hU s hs α γ) = toAdd (α γ) := by
  rw [coordA_indexTwoInd, evensB1_of_mem γ.property, evensExtend_of_mem γ.property]

/-- *$`\operatorname{Ind} \alpha` pulls the tautological character back to {lean}`α`*, as
homomorphisms on {lean}`wreathBase.comap (indexTwoInd U hU s hs α)`, the preimage of the base group
under Ind α, which is identified with {lean}`U` by
{name}`TauCeti.ContCohomology.comap_indexTwoInd_wreathBase`. -/
theorem wreathTautological_indexTwoInd :
    wreathTautological.comp ((indexTwoInd U hU s hs α).subgroupComap wreathBase) =
      α.comp (MulEquiv.subgroupCongr (comap_indexTwoInd_wreathBase U hU s hs α)).toMonoidHom :=
  MonoidHom.ext fun γ => toAdd.injective <| by
    rw [MonoidHom.comp_apply, toAdd_wreathTautological]
    exact coordA_indexTwoInd_coe U hU s hs α (MulEquiv.subgroupCongr _ γ)

/-- The second coordinate of $`\operatorname{Ind} \alpha (s)` vanishes: $`b_s (s) = b_1 (1) = 0`. -/
theorem coordB_indexTwoInd_self : coordB (indexTwoInd U hU s hs α s) = 0 := by
  rw [coordB_indexTwoInd, evensBs_apply, inv_mul_cancel, evensB1_of_mem U.one_mem,
    evensExtend_of_mem U.one_mem]
  exact congrArg toAdd (map_one α)

/-- The third coordinate of $`\operatorname{Ind} \alpha (s)` is $`1`:
$`\operatorname{Ind} \alpha (s)` lies outside the base group. -/
theorem coordC_indexTwoInd_self : coordC (indexTwoInd U hU s hs α s) = 1 := by
  rw [coordC_indexTwoInd, Subgroup.toAdd_indexTwoCharacter_of_notMem hU hs]

/-- The graph cochain is unchanged by transporting $`\alpha` along an equality of subgroups. -/
private theorem evensGraphCochain_subgroupCongr {V W : Subgroup G} (e : V = W) (t : G)
    (β : W →* Multiplicative (ZMod 2)) (q : G × G) :
    evensGraphCochain V t (β.comp (MulEquiv.subgroupCongr e).toMonoidHom) q =
      evensGraphCochain W t β q := by
  subst e
  rfl

/-- *The graph cochain of {lean}`α` is the pullback along $`\operatorname{Ind} \alpha` of the graph
cochain of the tautological character,* taken at $`\operatorname{Ind} \alpha (s)`. -/
theorem evensGraphCochain_indexTwoInd (g h : G) :
    evensGraphCochain U s α (g, h) =
      evensGraphCochain wreathBase (indexTwoInd U hU s hs α s) wreathTautological
        (indexTwoInd U hU s hs α g, indexTwoInd U hU s hs α h) := by
  rw [← evensGraphCochain_comap, wreathTautological_indexTwoInd, evensGraphCochain_subgroupCongr]

/-- *The index-two graph cochain is the pulled-back $`D_{16}` extension cocycle plus a pulled-back
coboundary,* on the nose:
$`\nu_{\alpha} = c_{D_{16}} \circ (\operatorname{Ind} \alpha \times \operatorname{Ind} \alpha) + \delta(w \circ \operatorname{Ind} \alpha)`,
with $`w` the witness {name}`TauCeti.ContCohomology.wreathWitness`. -/
theorem evensGraphCochain_eq_indexTwoInd_pullback (g h : G) :
    evensGraphCochain U s α (g, h) =
      wreathD16Cocycle (indexTwoInd U hU s hs α g, indexTwoInd U hU s hs α h) +
        (wreathWitness (indexTwoInd U hU s hs α h) -
          wreathWitness (indexTwoInd U hU s hs α (g * h)) +
          wreathWitness (indexTwoInd U hU s hs α g)) := by
  rw [evensGraphCochain_indexTwoInd U hU s hs α,
    evensGraphCochain_wreath (coordB_indexTwoInd_self U hU s hs α)
      (coordC_indexTwoInd_self U hU s hs α), map_mul]

/-- *$`\operatorname{Ind} \alpha` is locally constant* when {lean}`U` is open and {lean}`α` is
continuous: its three coordinates are continuous maps to the discrete {lean}`ZMod 2`. -/
theorem isLocallyConstant_indexTwoInd [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) :
    IsLocallyConstant (indexTwoInd U hU s hs α) := by
  have hcoord : IsLocallyConstant fun γ =>
      (evensB1 U s α γ, evensBs U s α γ, toAdd (U.indexTwoCharacter hU γ)) :=
    (IsLocallyConstant.iff_continuous _).2 <|
      (continuous_evensB1 U s α hopen hα).prodMk <| (continuous_evensBs U s α hopen hα).prodMk <|
        continuous_toAdd.comp (Subgroup.continuous_indexTwoCharacter hU hopen)
  convert hcoord.comp fun p => mk p.1 p.2.1 p.2.2 using 1
  exact funext indexTwoInd_apply

/-- *The pulled-back $`D_{16}` extension cocycle is continuous* when {lean}`U` is open and {lean}`α`
is continuous. -/
theorem continuous_wreathD16Cocycle_indexTwoInd [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) :
    Continuous fun q : G × G =>
      wreathD16Cocycle (indexTwoInd U hU s hs α q.1, indexTwoInd U hU s hs α q.2) := by
  have h := isLocallyConstant_indexTwoInd U hU s hs α hopen hα
  exact (((h.comp_continuous continuous_fst).prodMk (h.comp_continuous continuous_snd)).comp
    wreathD16Cocycle).continuous

/-- *The pulled-back coboundary witness is continuous* when {lean}`U` is open and {lean}`α` is
continuous. -/
theorem continuous_wreathWitness_indexTwoInd [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) :
    Continuous fun γ : G => wreathWitness (indexTwoInd U hU s hs α γ) :=
  ((isLocallyConstant_indexTwoInd U hU s hs α hopen hα).comp wreathWitness).continuous

end IndexTwoInd

section NormPullback

/-! ### The index-two norm as the pullback of the $`D_{16}` class -/

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- *The index-two Evens norm is the pullback of the $`D_{16}` extension class:*
$`N^{Ev}(\alpha) = (\operatorname{Ind} \alpha)^* c_{D_{16}}`, the class of
$`c_{D_{16}} \circ (\operatorname{Ind} \alpha \times \operatorname{Ind} \alpha)`, at every
$`s \notin U`. The norm of the class of {lean}`α` is the class of the graph cochain at {lean}`s`,
which differs from the pulled-back factor set by the coboundary of
$`w \circ \operatorname{Ind} \alpha`
({name}`TauCeti.ContCohomology.evensGraphCochain_eq_indexTwoInd_pullback`). -/
theorem evensNormIndexTwo_eq_ind_pullback (U : OpenSubgroup G) (hU : U.toSubgroup.index = 2)
    (s : G) (hs : s ∉ U) (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    evensNormIndexTwo U hU (homClass U.toSubgroup α hα) =
      (trivialF2 G).cochainClass 2
        (inhomogeneousCochain2
          (fun q => wreathD16Cocycle
            (indexTwoInd U.toSubgroup hU s hs α q.1, indexTwoInd U.toSubgroup hU s hs α q.2))
          (continuous_wreathD16Cocycle_indexTwoInd U.toSubgroup hU s hs α U.isOpen' hα))
        (inhomogeneousCochain2_d_eq_zero _ _ fun g h j => by
          simp only [map_mul]
          exact wreathD16Cocycle_isCocycle _ _ _) := by
  rw [evensNormIndexTwo_homClass, graphClass_eq_cochainClass U hU s hs]
  exact cochainClass_inhomogeneousCochain2_eq_of_coboundary _ _ _ _ _
    (continuous_wreathWitness_indexTwoInd U.toSubgroup hU s hs α U.isOpen' hα)
    (evensGraphCochain_eq_indexTwoInd_pullback U.toSubgroup hU s hs α) _ _

end NormPullback

end TauCeti.ContCohomology
