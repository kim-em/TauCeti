/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.LowDimTopology.Heegaard.Triple.Basic
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# The class $`\varepsilon(x, y, w)` of a triple of generators

Let $`(\Sigma, \alpha, \beta, \gamma, z)` be a pointed Heegaard triple diagram, with generators
$`x \in T_{\alpha} \cap T_{\beta}`, $`y \in T_{\beta} \cap T_{\gamma}` and
$`w \in T_{\alpha} \cap T_{\gamma}`. Ozsváth and Szabó attach to them a class
$`\varepsilon(x, y, w) \in H_1(X_{\alpha\beta\gamma}; \mathbb{Z})`, where $`X_{\alpha\beta\gamma}`
is the four-manifold of the triple: join the points of $`x` to those of $`w` by paths in the
$`\alpha`-curves, those of $`w` to those of $`y` by paths in the $`\gamma`-curves and those of $`y`
back to those of $`x` by paths in the $`\beta`-curves, and take the class of the resulting loop in
$`H_1(\Sigma) / \langle [\alpha_1], \ldots, [\beta_1], \ldots, [\gamma_1], \ldots \rangle \cong H_1(X_{\alpha\beta\gamma})`.
Changing the paths changes the loop by whole curves, so the class is well defined, and it vanishes
exactly when there is a Whitney triangle with corners $`x`, $`y` and $`w` (Ozsváth–Szabó,
Proposition 8.3). So $`\varepsilon` decides which triples of generators carry triangle classes, the
classes from which the triangle maps are counted and the reference classes of the absolute grading
are chosen.

This file develops $`\varepsilon` for the incidence data {name}`TauCeti.HeegaardTripleRegionSystem`,
as {module -checked}`TauCeti.LowDimTopology.Heegaard.CurveHomology` does for a pair of curve
families. A $`1`-chain on $`\alpha \cup \beta \cup \gamma` is a triple of integer functions,
recording the coefficients of the $`\alpha`-, $`\beta`- and $`\gamma`-arcs starting at the
intersection points ({forward}`TauCeti.HeegaardTripleRegionSystem.ArcChain`). The class
$`\varepsilon(x, y, w)` lives in {forward}`TauCeti.HeegaardTripleRegionSystem.CurveHomology`, the
group of $`1`-cycles of $`\alpha \cup \beta \cup \gamma` modulo boundaries of domains and the cycles
supported on whole curves. For the incidence data of an actual triple whose arcs cover
$`\alpha \cup \beta \cup \gamma`, this is the image of $`H_1(\alpha \cup \beta \cup \gamma)` in
$`H_1(\Sigma) / \langle [\alpha_i], [\beta_j], [\gamma_k] \rangle \cong H_1(X_{\alpha\beta\gamma})`;
as for pairs, that identification is geometric and is not formalized here.

A triangle domain is a domain whose boundary is a chain of this kind
({forward}`TauCeti.HeegaardTripleRegionSystem.isTriangleChain_domainBoundary_iff`), and conversely a
chain of this kind is the boundary of a domain up to whole curves exactly when
$`\varepsilon(x, y, w) = 0`; the whole curves can then be absorbed, because chains with the same
corners differ by whole curves. The same construction applied to chains along two of the three
families gives the images in $`H_1(X_{\alpha\beta\gamma})` of the classes $`\varepsilon` of the
three Heegaard diagrams $`(\alpha, \beta)`, $`(\beta, \gamma)` and $`(\alpha, \gamma)` of the
triple, and changing one corner of a triangle changes $`\varepsilon(x, y, w)` by the class of the
corresponding pair, as juxtaposing a disk with a triangle changes its corner.

## Main definitions

* {forward}`TauCeti.HeegaardTripleRegionSystem.ArcChain`: the $`1`-chains on
  $`\alpha \cup \beta \cup \gamma`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.arcBoundary`: the boundary of a $`1`-chain.
* {forward}`TauCeti.HeegaardTripleRegionSystem.domainBoundary`: the boundary of a domain, as a
  $`1`-chain.
* {forward}`TauCeti.HeegaardTripleRegionSystem.arcCycles`,
  {forward (full := TauCeti.HeegaardTripleRegionSystem.curveCycles)}`curveCycles` and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.arcRelations)}`arcRelations`: the
  $`1`-cycles, the combinations of whole curves, and the relations, boundaries of domains plus whole
  curves.
* {forward}`TauCeti.HeegaardTripleRegionSystem.CurveHomology`: the $`1`-cycles modulo the relations.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleChain`: a $`1`-chain running from $`x` to
  $`w` along $`\alpha`, from $`w` to $`y` along $`\gamma` and from $`y` to $`x` along $`\beta`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.epsilon`: the class $`\varepsilon(x, y, w)`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaEpsilon`,
  {forward (full := TauCeti.HeegaardTripleRegionSystem.betaGammaEpsilon)}`betaGammaEpsilon` and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.alphaGammaEpsilon)}`alphaGammaEpsilon`: the
  classes of pairs of generators of the three Heegaard diagrams of the triple, in
  {forward (full := TauCeti.HeegaardTripleRegionSystem.CurveHomology)}`CurveHomology`.

## Main results

* {forward}`TauCeti.HeegaardTripleRegionSystem.exists_isTriangleChain`: any three generators are the
  corners of a triangle chain.
* {forward}`TauCeti.HeegaardTripleRegionSystem.epsilon_eq_zero_iff`: $`\varepsilon(x, y, w) = 0`
  exactly when some triangle domain has corners $`x`, $`y` and $`w`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaEpsilon_add_epsilon`,
  {forward}`TauCeti.HeegaardTripleRegionSystem.betaGammaEpsilon_add_epsilon` and
  {forward}`TauCeti.HeegaardTripleRegionSystem.epsilon_add_alphaGammaEpsilon`: changing a corner
  changes $`\varepsilon(x, y, w)` by the class of the corresponding pair of generators.
* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaEpsilon_eq_zero_iff` and its two
  counterparts: the class of a pair vanishes exactly when some domain joins the pair up to whole
  curves of the third family.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.alphaBetaEpsilon_eq_zero`
  and its two counterparts: the class of a pair joined by a domain of its diagram vanishes.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.1: the class $`\varepsilon(x, y, w)`
  and Proposition 8.3 ($`\pi_2(x, y, w)` is nonempty exactly when $`\varepsilon(x, y, w) = 0`); §2.4
  for the class $`\varepsilon(x, y)` of a pair.
-/

public section

namespace TauCeti

namespace HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

section Chains

variable (PointAB PointBC PointAC) in
/-- The $`1`-chains on $`\alpha \cup \beta \cup \gamma`: an $`\alpha`-part, a $`\beta`-part and a
$`\gamma`-part, each recording the coefficient of the arc of its family starting at each point on
that family. -/
abbrev ArcChain : Type (max u₁ u₂ u₃) :=
  (PointAB ⊕ PointAC → ℤ) × (PointAB ⊕ PointBC → ℤ) × (PointBC ⊕ PointAC → ℤ)

/-- The boundary of a $`1`-chain on $`\alpha \cup \beta \cup \gamma`, as a $`0`-chain on the points
of $`\alpha \cap \beta`, $`\beta \cap \gamma` and $`\alpha \cap \gamma`. At each point it adds the
boundaries of the two families through it. -/
def arcBoundary :
    ArcChain PointAB PointBC PointAC →+ (PointAB → ℤ) × (PointBC → ℤ) × (PointAC → ℤ) where
  toFun c :=
    (fun p => T.alphaArcBoundary c.1 (.inl p) + T.betaArcBoundary c.2.1 (.inl p),
      fun p => T.betaArcBoundary c.2.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inl p),
      fun p => T.alphaArcBoundary c.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inr p))
  map_zero' := by ext <;> simp
  map_add' c d := by
    ext p <;> simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply] <;> abel

@[simp]
theorem arcBoundary_apply (c : ArcChain PointAB PointBC PointAC) :
    T.arcBoundary c =
      (fun p => T.alphaArcBoundary c.1 (.inl p) + T.betaArcBoundary c.2.1 (.inl p),
        fun p => T.betaArcBoundary c.2.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inl p),
        fun p => T.alphaArcBoundary c.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inr p)) :=
  (rfl)

/-- The boundary of a domain as a $`1`-chain on $`\alpha \cup \beta \cup \gamma`: its $`\alpha`-,
$`\beta`- and $`\gamma`-parts. -/
def domainBoundary : (Region → ℤ) →+ ArcChain PointAB PointBC PointAC :=
  T.alphaBoundary.prod (T.betaBoundary.prod T.gammaBoundary)

@[simp]
theorem domainBoundary_apply (D : Region → ℤ) :
    T.domainBoundary D = (T.alphaBoundary D, T.betaBoundary D, T.gammaBoundary D) :=
  (rfl)

/-- The boundary of a domain is a cycle. -/
theorem arcBoundary_domainBoundary (D : Region → ℤ) : T.arcBoundary (T.domainBoundary D) = 0 := by
  ext p
  · exact T.boundary_boundary_alphaBeta_eq_zero D p
  · exact T.boundary_boundary_betaGamma_eq_zero D p
  · exact T.boundary_boundary_alphaGamma_eq_zero D p

/-- The $`1`-cycles of $`\alpha \cup \beta \cup \gamma`. -/
def arcCycles : AddSubgroup (ArcChain PointAB PointBC PointAC) :=
  T.arcBoundary.ker

variable {T} in
@[simp]
theorem mem_arcCycles_iff {c : ArcChain PointAB PointBC PointAC} :
    c ∈ T.arcCycles ↔ T.arcBoundary c = 0 :=
  AddMonoidHom.mem_ker

/-- The $`1`-chains that are combinations of whole $`\alpha`-, $`\beta`- and $`\gamma`-curves, that
is, whose three parts are all cycles. -/
def curveCycles : AddSubgroup (ArcChain PointAB PointBC PointAC) :=
  T.alphaArcBoundary.ker.prod (T.betaArcBoundary.ker.prod T.gammaArcBoundary.ker)

variable {T} in
/-- A $`1`-chain is a combination of whole curves exactly when its three parts are cycles. -/
@[simp]
theorem mem_curveCycles_iff {c : ArcChain PointAB PointBC PointAC} :
    c ∈ T.curveCycles ↔ T.alphaArcBoundary c.1 = 0 ∧ T.betaArcBoundary c.2.1 = 0 ∧
      T.gammaArcBoundary c.2.2 = 0 :=
  Iff.rfl

/-- The relations defining {forward}`CurveHomology`: boundaries of domains plus combinations of
whole curves. -/
def arcRelations : AddSubgroup (ArcChain PointAB PointBC PointAC) :=
  T.domainBoundary.range ⊔ T.curveCycles

variable {T} in
/-- A $`1`-chain is a relation exactly when it differs from the boundary of some domain by a
combination of whole curves. -/
theorem mem_arcRelations_iff {c : ArcChain PointAB PointBC PointAC} :
    c ∈ T.arcRelations ↔ ∃ D, c - T.domainBoundary D ∈ T.curveCycles := by
  simp only [arcRelations, AddSubgroup.mem_sup, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨D, rfl⟩, e, he, rfl⟩
    exact ⟨D, by simpa using he⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, ⟨D, rfl⟩, _, hD, add_sub_cancel _ _⟩

/-- The boundary of a domain is a relation. -/
theorem domainBoundary_mem_arcRelations (D : Region → ℤ) :
    T.domainBoundary D ∈ T.arcRelations :=
  AddSubgroup.mem_sup_left ⟨D, rfl⟩

/-- Combinations of whole curves are relations. -/
theorem curveCycles_le_arcRelations : T.curveCycles ≤ T.arcRelations :=
  le_sup_right

/-- Every relation is a cycle. -/
theorem arcRelations_le_arcCycles : T.arcRelations ≤ T.arcCycles := by
  refine sup_le ?_ fun c hc => ?_
  · rintro _ ⟨D, rfl⟩
    exact T.arcBoundary_domainBoundary D
  · rw [mem_curveCycles_iff] at hc
    rw [mem_arcCycles_iff]
    ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero, add_zero]

end Chains

section CurveHomology

/-- The $`1`-cycles of $`\alpha \cup \beta \cup \gamma` modulo boundaries of domains and
combinations of whole curves. For the incidence data of a pointed Heegaard triple diagram whose arcs
cover $`\alpha \cup \beta \cup \gamma`, this is the image of $`H_1(\alpha \cup \beta \cup \gamma)`
in
$`H_1(\Sigma) / \langle [\alpha_i], [\beta_j], [\gamma_k] \rangle \cong H_1(X_{\alpha\beta\gamma}; \mathbb{Z})`,
the group in which the classes $`\varepsilon(x, y, w)` live. -/
def CurveHomology : Type (max u₁ u₂ u₃) :=
  T.arcCycles ⧸ T.arcRelations.addSubgroupOf T.arcCycles

instance : AddCommGroup T.CurveHomology :=
  inferInstanceAs (AddCommGroup (T.arcCycles ⧸ T.arcRelations.addSubgroupOf T.arcCycles))

/-- The class of a $`1`-cycle of $`\alpha \cup \beta \cup \gamma` in {name}`CurveHomology`. -/
def CurveHomology.mk : T.arcCycles →+ T.CurveHomology :=
  QuotientAddGroup.mk' _

/-- Every element of {name}`CurveHomology` is the class of a cycle. -/
theorem CurveHomology.mk_surjective : Function.Surjective (CurveHomology.mk T) :=
  QuotientAddGroup.mk'_surjective _

/-- A cycle has class zero exactly when it is a relation. -/
@[simp]
theorem CurveHomology.mk_eq_zero_iff {c : T.arcCycles} :
    CurveHomology.mk T c = 0 ↔ (c : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- Two cycles have the same class exactly when they differ by a relation. -/
@[simp]
theorem CurveHomology.mk_eq_mk_iff {c d : T.arcCycles} :
    CurveHomology.mk T c = CurveHomology.mk T d ↔
      (c - d : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Two additive homomorphisms out of {name}`CurveHomology` agree once they agree on classes of
cycles. -/
@[ext]
theorem CurveHomology.hom_ext {A : Type*} [AddMonoid A] {f g : T.CurveHomology →+ A}
    (h : f.comp (CurveHomology.mk T) = g.comp (CurveHomology.mk T)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- An additive homomorphism on $`1`-cycles that vanishes on the relations descends to
{name}`CurveHomology`. -/
def CurveHomology.lift {A : Type*} [AddMonoid A] (f : T.arcCycles →+ A)
    (hf : ∀ c : T.arcCycles, (c : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations → f c = 0) :
    T.CurveHomology →+ A :=
  QuotientAddGroup.lift _ f fun c hc => hf c (AddSubgroup.mem_addSubgroupOf.mp hc)

@[simp]
theorem CurveHomology.lift_mk {A : Type*} [AddMonoid A] (f : T.arcCycles →+ A)
    (hf : ∀ c : T.arcCycles, (c : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations → f c = 0)
    (c : T.arcCycles) : CurveHomology.lift T f hf (CurveHomology.mk T c) = f c :=
  (rfl)

end CurveHomology

section TriangleChain

variable {T}
variable {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator}
  {w w' : T.alphaGamma.Generator} {c d : ArcChain PointAB PointBC PointAC}

/-- {lean}`c` is a triangle chain with corners {lean}`x`, {lean}`y` and {lean}`w`: the boundary of
its $`\alpha`-part is $`w - x`, that of its $`\beta`-part is $`x - y` and that of its $`\gamma`-part
is $`y - w`. Concretely, {lean}`c` runs from the points of {lean}`x` to those of {lean}`w` along the
$`\alpha`-curves, from those of {lean}`w` to those of {lean}`y` along the $`\gamma`-curves and from
those of {lean}`y` back to those of {lean}`x` along the $`\beta`-curves, like the boundary of a
triangle domain ({forward}`TauCeti.HeegaardTripleRegionSystem.isTriangleChain_domainBoundary_iff`).
-/
def IsTriangleChain (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) (c : ArcChain PointAB PointBC PointAC) : Prop :=
  T.alphaArcBoundary c.1 =
      Sum.elim (-T.alphaBeta.generatorChain x) (T.alphaGamma.generatorChain w) ∧
    T.betaArcBoundary c.2.1 =
      Sum.elim (T.alphaBeta.generatorChain x) (-T.betaGamma.generatorChain y) ∧
    T.gammaArcBoundary c.2.2 =
      Sum.elim (T.betaGamma.generatorChain y) (-T.alphaGamma.generatorChain w)

/-- Unfolding {name}`IsTriangleChain` into its three boundary conditions. -/
@[simp]
theorem isTriangleChain_iff :
    T.IsTriangleChain x y w c ↔
      T.alphaArcBoundary c.1 =
          Sum.elim (-T.alphaBeta.generatorChain x) (T.alphaGamma.generatorChain w) ∧
        T.betaArcBoundary c.2.1 =
          Sum.elim (T.alphaBeta.generatorChain x) (-T.betaGamma.generatorChain y) ∧
        T.gammaArcBoundary c.2.2 =
          Sum.elim (T.betaGamma.generatorChain y) (-T.alphaGamma.generatorChain w) :=
  Iff.rfl

/-- The boundary of a domain is a triangle chain with corners {lean}`x`, {lean}`y` and {lean}`w`
exactly when the domain is a triangle domain with these corners. -/
theorem isTriangleChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsTriangleChain x y w (T.domainBoundary D) ↔ T.IsTriangleDomain x y w D := by
  rw [isTriangleChain_iff, isTriangleDomain_iff, domainBoundary_apply]

alias ⟨_, IsTriangleDomain.isTriangleChain⟩ := isTriangleChain_domainBoundary_iff

namespace IsTriangleChain

/-- A triangle chain is a cycle. -/
theorem mem_arcCycles (hc : T.IsTriangleChain x y w c) : c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- Two triangle chains with the same corners differ by a combination of whole curves. -/
theorem sub_mem_curveCycles (hc : T.IsTriangleChain x y w c) (hd : T.IsTriangleChain x y w d) :
    c - d ∈ T.curveCycles := by
  simp [hc.1, hc.2.1, hc.2.2, hd.1, hd.2.1, hd.2.2]

end IsTriangleChain

variable (T)

/-- Two choices {lean}`u` and {lean}`v` of one point on each $`\alpha`-curve are joined by an
$`\alpha`-chain whose boundary is $`v - u`. -/
theorem exists_alphaArcBoundary_eq_sum_sub_sum [DecidableEq PointAB] [DecidableEq PointAC]
    {u v : Fin n → PointAB ⊕ PointAC}
    (hu : ∀ i, Sum.elim T.alphaBeta.alpha T.alphaGamma.alpha (u i) = i)
    (hv : ∀ i, Sum.elim T.alphaBeta.alpha T.alphaGamma.alpha (v i) = i) :
    ∃ a, T.alphaArcBoundary a = ∑ i, Pi.single (v i) 1 - ∑ i, Pi.single (u i) 1 := by
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (fun i => (T.alphaNext_isCycleOn i).2 (hu i) (hv i)) fun _ => (1 : ℤ)
  exact ⟨a, (funext (T.alphaArcBoundary_apply a)).trans ha⟩

/-- Two choices {lean}`u` and {lean}`v` of one point on each $`\beta`-curve are joined by a
$`\beta`-chain whose boundary is $`v - u`. -/
theorem exists_betaArcBoundary_eq_sum_sub_sum [DecidableEq PointAB] [DecidableEq PointBC]
    {u v : Fin n → PointAB ⊕ PointBC}
    (hu : ∀ j, Sum.elim T.alphaBeta.beta T.betaGamma.alpha (u j) = j)
    (hv : ∀ j, Sum.elim T.alphaBeta.beta T.betaGamma.alpha (v j) = j) :
    ∃ b, T.betaArcBoundary b = ∑ j, Pi.single (v j) 1 - ∑ j, Pi.single (u j) 1 := by
  obtain ⟨b, hb⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (fun j => (T.betaNext_isCycleOn j).2 (hu j) (hv j)) fun _ => (1 : ℤ)
  exact ⟨b, (funext (T.betaArcBoundary_apply b)).trans hb⟩

/-- Two choices {lean}`u` and {lean}`v` of one point on each $`\gamma`-curve are joined by a
$`\gamma`-chain whose boundary is $`v - u`. -/
theorem exists_gammaArcBoundary_eq_sum_sub_sum [DecidableEq PointBC] [DecidableEq PointAC]
    {u v : Fin n → PointBC ⊕ PointAC}
    (hu : ∀ k, Sum.elim T.betaGamma.beta T.alphaGamma.beta (u k) = k)
    (hv : ∀ k, Sum.elim T.betaGamma.beta T.alphaGamma.beta (v k) = k) :
    ∃ e, T.gammaArcBoundary e = ∑ k, Pi.single (v k) 1 - ∑ k, Pi.single (u k) 1 := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (fun k => (T.gammaNext_isCycleOn k).2 (hu k) (hv k)) fun _ => (1 : ℤ)
  exact ⟨e, (funext (T.gammaArcBoundary_apply e)).trans he⟩

/-- Any three generators {lean}`x`, {lean}`y` and {lean}`w` are the corners of a triangle chain. -/
theorem exists_isTriangleChain (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) : ∃ c, T.IsTriangleChain x y w c := by
  classical
  obtain ⟨a, ha⟩ := T.exists_alphaArcBoundary_eq_sum_sub_sum
    (u := fun i => .inl (T.alphaBeta.point x i)) (v := fun i => .inr (T.alphaGamma.point w i))
    (by simp) (by simp)
  obtain ⟨b, hb⟩ := T.exists_betaArcBoundary_eq_sum_sub_sum
    (u := fun j => .inr (T.betaGamma.point y j)) (v := fun j => .inl (T.alphaBeta.betaPoint x j))
    (by simp) (by simp)
  obtain ⟨e, he⟩ := T.exists_gammaArcBoundary_eq_sum_sub_sum
    (u := fun k => .inr (T.alphaGamma.betaPoint w k))
    (v := fun k => .inl (T.betaGamma.betaPoint y k)) (by simp) (by simp)
  refine ⟨(a, b, e), ?_, ?_, ?_⟩
  · rw [ha, T.alphaBeta.generatorChain_eq_sum_single, T.alphaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [hb, T.alphaBeta.generatorChain_eq_sum_single_betaPoint,
      T.betaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [he, T.betaGamma.generatorChain_eq_sum_single_betaPoint,
      T.alphaGamma.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

end TriangleChain

section PairChain

variable {T}
variable {x x' x'' : T.alphaBeta.Generator} {y y' y'' : T.betaGamma.Generator}
  {w w' w'' : T.alphaGamma.Generator} {c d : ArcChain PointAB PointBC PointAC}

/-- {lean}`c` connects {lean}`x` to {lean}`x'` in the Heegaard diagram $`(\Sigma, \alpha, \beta)` of
the triple: it has no $`\gamma`-part, the boundary of its $`\alpha`-part is $`x' - x` and that of
its $`\beta`-part is $`x - x'`. -/
def IsAlphaBetaConnectingChain (x x' : T.alphaBeta.Generator)
    (c : ArcChain PointAB PointBC PointAC) : Prop :=
  T.alphaArcBoundary c.1 =
      Sum.elim (T.alphaBeta.generatorChain x' - T.alphaBeta.generatorChain x) 0 ∧
    T.betaArcBoundary c.2.1 =
      Sum.elim (T.alphaBeta.generatorChain x - T.alphaBeta.generatorChain x') 0 ∧
    c.2.2 = 0

/-- {lean}`c` connects {lean}`y` to {lean}`y'` in the Heegaard diagram $`(\Sigma, \beta, \gamma)` of
the triple: it has no $`\alpha`-part, the boundary of its $`\beta`-part is $`y' - y` and that of its
$`\gamma`-part is $`y - y'`. -/
def IsBetaGammaConnectingChain (y y' : T.betaGamma.Generator)
    (c : ArcChain PointAB PointBC PointAC) : Prop :=
  c.1 = 0 ∧
    T.betaArcBoundary c.2.1 =
      Sum.elim (0 : PointAB → ℤ) (T.betaGamma.generatorChain y' - T.betaGamma.generatorChain y) ∧
    T.gammaArcBoundary c.2.2 =
      Sum.elim (T.betaGamma.generatorChain y - T.betaGamma.generatorChain y') 0

/-- {lean}`c` connects {lean}`w` to {lean}`w'` in the Heegaard diagram $`(\Sigma, \alpha, \gamma)`
of the triple: it has no $`\beta`-part, the boundary of its $`\alpha`-part is $`w' - w` and that of
its $`\gamma`-part is $`w - w'`. -/
def IsAlphaGammaConnectingChain (w w' : T.alphaGamma.Generator)
    (c : ArcChain PointAB PointBC PointAC) : Prop :=
  T.alphaArcBoundary c.1 =
      Sum.elim (0 : PointAB → ℤ) (T.alphaGamma.generatorChain w' - T.alphaGamma.generatorChain w) ∧
    c.2.1 = 0 ∧
    T.gammaArcBoundary c.2.2 =
      Sum.elim (0 : PointBC → ℤ) (T.alphaGamma.generatorChain w - T.alphaGamma.generatorChain w')

@[simp]
theorem isAlphaBetaConnectingChain_iff :
    T.IsAlphaBetaConnectingChain x x' c ↔
      T.alphaArcBoundary c.1 =
          Sum.elim (T.alphaBeta.generatorChain x' - T.alphaBeta.generatorChain x) 0 ∧
        T.betaArcBoundary c.2.1 =
          Sum.elim (T.alphaBeta.generatorChain x - T.alphaBeta.generatorChain x') 0 ∧
        c.2.2 = 0 :=
  Iff.rfl

@[simp]
theorem isBetaGammaConnectingChain_iff :
    T.IsBetaGammaConnectingChain y y' c ↔
      c.1 = 0 ∧
        T.betaArcBoundary c.2.1 = Sum.elim (0 : PointAB → ℤ)
          (T.betaGamma.generatorChain y' - T.betaGamma.generatorChain y) ∧
        T.gammaArcBoundary c.2.2 =
          Sum.elim (T.betaGamma.generatorChain y - T.betaGamma.generatorChain y') 0 :=
  Iff.rfl

@[simp]
theorem isAlphaGammaConnectingChain_iff :
    T.IsAlphaGammaConnectingChain w w' c ↔
      T.alphaArcBoundary c.1 = Sum.elim (0 : PointAB → ℤ)
          (T.alphaGamma.generatorChain w' - T.alphaGamma.generatorChain w) ∧
        c.2.1 = 0 ∧
        T.gammaArcBoundary c.2.2 = Sum.elim (0 : PointBC → ℤ)
          (T.alphaGamma.generatorChain w - T.alphaGamma.generatorChain w') :=
  Iff.rfl

/-- The boundary of a domain connects {lean}`x` to {lean}`x'` in $`(\Sigma, \alpha, \beta)` exactly
when the domain is a domain from {lean}`x` to {lean}`x'` of that diagram. -/
theorem isAlphaBetaConnectingChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsAlphaBetaConnectingChain x x' (T.domainBoundary D) ↔ T.IsAlphaBetaDomainBetween x x' D := by
  rw [isAlphaBetaConnectingChain_iff, isAlphaBetaDomainBetween_iff, domainBoundary_apply]

/-- The boundary of a domain connects {lean}`y` to {lean}`y'` in $`(\Sigma, \beta, \gamma)` exactly
when the domain is a domain from {lean}`y` to {lean}`y'` of that diagram. -/
theorem isBetaGammaConnectingChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsBetaGammaConnectingChain y y' (T.domainBoundary D) ↔ T.IsBetaGammaDomainBetween y y' D := by
  rw [isBetaGammaConnectingChain_iff, isBetaGammaDomainBetween_iff, domainBoundary_apply]

/-- The boundary of a domain connects {lean}`w` to {lean}`w'` in $`(\Sigma, \alpha, \gamma)` exactly
when the domain is a domain from {lean}`w` to {lean}`w'` of that diagram. -/
theorem isAlphaGammaConnectingChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsAlphaGammaConnectingChain w w' (T.domainBoundary D) ↔
      T.IsAlphaGammaDomainBetween w w' D := by
  rw [isAlphaGammaConnectingChain_iff, isAlphaGammaDomainBetween_iff, domainBoundary_apply]

alias ⟨_, IsAlphaBetaDomainBetween.isAlphaBetaConnectingChain⟩ :=
  isAlphaBetaConnectingChain_domainBoundary_iff

alias ⟨_, IsBetaGammaDomainBetween.isBetaGammaConnectingChain⟩ :=
  isBetaGammaConnectingChain_domainBoundary_iff

alias ⟨_, IsAlphaGammaDomainBetween.isAlphaGammaConnectingChain⟩ :=
  isAlphaGammaConnectingChain_domainBoundary_iff

/-- A connecting chain of $`(\Sigma, \alpha, \beta)` is a cycle. -/
theorem IsAlphaBetaConnectingChain.mem_arcCycles (hc : T.IsAlphaBetaConnectingChain x x' c) :
    c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- A connecting chain of $`(\Sigma, \beta, \gamma)` is a cycle. -/
theorem IsBetaGammaConnectingChain.mem_arcCycles (hc : T.IsBetaGammaConnectingChain y y' c) :
    c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- A connecting chain of $`(\Sigma, \alpha, \gamma)` is a cycle. -/
theorem IsAlphaGammaConnectingChain.mem_arcCycles (hc : T.IsAlphaGammaConnectingChain w w' c) :
    c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- Concatenating connecting chains of $`(\Sigma, \alpha, \beta)` from {lean}`x` to {lean}`x'` and
from {lean}`x'` to {lean}`x''` gives one from {lean}`x` to {lean}`x''`. -/
theorem IsAlphaBetaConnectingChain.add (hc : T.IsAlphaBetaConnectingChain x x' c)
    (hd : T.IsAlphaBetaConnectingChain x' x'' d) : T.IsAlphaBetaConnectingChain x x'' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.snd_add, hc.2.2, hd.2.2, add_zero]

/-- Concatenating connecting chains of $`(\Sigma, \beta, \gamma)` from {lean}`y` to {lean}`y'` and
from {lean}`y'` to {lean}`y''` gives one from {lean}`y` to {lean}`y''`. -/
theorem IsBetaGammaConnectingChain.add (hc : T.IsBetaGammaConnectingChain y y' c)
    (hd : T.IsBetaGammaConnectingChain y' y'' d) : T.IsBetaGammaConnectingChain y y'' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, hc.1, hd.1, add_zero]
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp

/-- Concatenating connecting chains of $`(\Sigma, \alpha, \gamma)` from {lean}`w` to {lean}`w'` and
from {lean}`w'` to {lean}`w''` gives one from {lean}`w` to {lean}`w''`. -/
theorem IsAlphaGammaConnectingChain.add (hc : T.IsAlphaGammaConnectingChain w w' c)
    (hd : T.IsAlphaGammaConnectingChain w' w'' d) :
    T.IsAlphaGammaConnectingChain w w'' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.fst_add, hc.2.1, hd.2.1, add_zero]
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp

/-- Concatenating a connecting chain of $`(\Sigma, \alpha, \beta)` from {lean}`x` to {lean}`x'` with
a triangle chain at the corner {lean}`x'` gives a triangle chain at the corner {lean}`x`. -/
theorem IsAlphaBetaConnectingChain.add_isTriangleChain (hc : T.IsAlphaBetaConnectingChain x x' c)
    (hd : T.IsTriangleChain x' y w d) : T.IsTriangleChain x y w (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
    abel
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.snd_add, hc.2.2, zero_add, hd.2.2]

/-- Concatenating a connecting chain of $`(\Sigma, \beta, \gamma)` from {lean}`y` to {lean}`y'` with
a triangle chain at the corner {lean}`y'` gives a triangle chain at the corner {lean}`y`. -/
theorem IsBetaGammaConnectingChain.add_isTriangleChain (hc : T.IsBetaGammaConnectingChain y y' c)
    (hd : T.IsTriangleChain x y' w d) : T.IsTriangleChain x y w (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, hc.1, zero_add, hd.1]
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
    abel
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp

/-- Concatenating a triangle chain at the corner {lean}`w` with a connecting chain of
$`(\Sigma, \alpha, \gamma)` from {lean}`w` to {lean}`w'` gives a triangle chain at the corner
{lean}`w'`. -/
theorem IsTriangleChain.add_isAlphaGammaConnectingChain (hc : T.IsTriangleChain x y w c)
    (hd : T.IsAlphaGammaConnectingChain w w' d) : T.IsTriangleChain x y w' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.fst_add, hd.2.1, add_zero, hc.2.1]
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp
    abel

variable (T)

/-- Any two generators of $`(\Sigma, \alpha, \beta)` are joined by a connecting chain. -/
theorem exists_isAlphaBetaConnectingChain (x x' : T.alphaBeta.Generator) :
    ∃ c, T.IsAlphaBetaConnectingChain x x' c := by
  classical
  obtain ⟨a, ha⟩ := T.exists_alphaArcBoundary_eq_sum_sub_sum
    (u := fun i => .inl (T.alphaBeta.point x i)) (v := fun i => .inl (T.alphaBeta.point x' i))
    (by simp) (by simp)
  obtain ⟨b, hb⟩ := T.exists_betaArcBoundary_eq_sum_sub_sum
    (u := fun j => .inl (T.alphaBeta.betaPoint x' j))
    (v := fun j => .inl (T.alphaBeta.betaPoint x j)) (by simp) (by simp)
  refine ⟨(a, b, 0), ?_, ?_, rfl⟩
  · rw [ha, T.alphaBeta.generatorChain_eq_sum_single, T.alphaBeta.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [hb, T.alphaBeta.generatorChain_eq_sum_single_betaPoint,
      T.alphaBeta.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

/-- Any two generators of $`(\Sigma, \beta, \gamma)` are joined by a connecting chain. -/
theorem exists_isBetaGammaConnectingChain (y y' : T.betaGamma.Generator) :
    ∃ c, T.IsBetaGammaConnectingChain y y' c := by
  classical
  obtain ⟨b, hb⟩ := T.exists_betaArcBoundary_eq_sum_sub_sum
    (u := fun j => .inr (T.betaGamma.point y j)) (v := fun j => .inr (T.betaGamma.point y' j))
    (by simp) (by simp)
  obtain ⟨e, he⟩ := T.exists_gammaArcBoundary_eq_sum_sub_sum
    (u := fun k => .inl (T.betaGamma.betaPoint y' k))
    (v := fun k => .inl (T.betaGamma.betaPoint y k)) (by simp) (by simp)
  refine ⟨(0, b, e), rfl, ?_, ?_⟩
  · rw [hb, T.betaGamma.generatorChain_eq_sum_single, T.betaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [he, T.betaGamma.generatorChain_eq_sum_single_betaPoint,
      T.betaGamma.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

/-- Any two generators of $`(\Sigma, \alpha, \gamma)` are joined by a connecting chain. -/
theorem exists_isAlphaGammaConnectingChain (w w' : T.alphaGamma.Generator) :
    ∃ c, T.IsAlphaGammaConnectingChain w w' c := by
  classical
  obtain ⟨a, ha⟩ := T.exists_alphaArcBoundary_eq_sum_sub_sum
    (u := fun i => .inr (T.alphaGamma.point w i)) (v := fun i => .inr (T.alphaGamma.point w' i))
    (by simp) (by simp)
  obtain ⟨e, he⟩ := T.exists_gammaArcBoundary_eq_sum_sub_sum
    (u := fun k => .inr (T.alphaGamma.betaPoint w' k))
    (v := fun k => .inr (T.alphaGamma.betaPoint w k)) (by simp) (by simp)
  refine ⟨(a, 0, e), ?_, rfl, ?_⟩
  · rw [ha, T.alphaGamma.generatorChain_eq_sum_single, T.alphaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [he, T.alphaGamma.generatorChain_eq_sum_single_betaPoint,
      T.alphaGamma.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

end PairChain

section Epsilon

/-- The class $`\varepsilon(x, y, w)` of Ozsváth and Szabó: the class in {name}`CurveHomology` of
any triangle chain with corners {lean}`x`, {lean}`y` and {lean}`w` (see
{forward}`IsTriangleChain.epsilon_eq`). -/
noncomputable def epsilon (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isTriangleChain x y w).choose_spec.mem_arcCycles⟩

variable {T}
variable {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}

/-- $`\varepsilon(x, y, w)` is the class of every triangle chain with corners {lean}`x`, {lean}`y`
and {lean}`w`. -/
theorem IsTriangleChain.epsilon_eq {c : ArcChain PointAB PointBC PointAC}
    (hc : T.IsTriangleChain x y w c) :
    T.epsilon x y w = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ :=
  (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations <|
    (T.exists_isTriangleChain x y w).choose_spec.sub_mem_curveCycles hc

/-- $`\varepsilon(x, y, w)` vanishes exactly when some triangle domain has corners {lean}`x`,
{lean}`y` and {lean}`w`: the combinatorial form of Ozsváth and Szabó's criterion that
$`\pi_2(x, y, w)` is nonempty exactly when $`\varepsilon(x, y, w) = 0`. -/
@[simp]
theorem epsilon_eq_zero_iff : T.epsilon x y w = 0 ↔ ∃ D, T.IsTriangleDomain x y w D := by
  obtain ⟨c, hc⟩ := T.exists_isTriangleChain x y w
  rw [hc.epsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ⟨fun h => ?_, fun h => hc.sub_mem_curveCycles h.isTriangleChain⟩
  rw [mem_curveCycles_iff] at h
  obtain ⟨hα, hβ, hγ⟩ := h
  simp only [domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub, sub_eq_zero] at hα hβ hγ
  exact isTriangleChain_domainBoundary_iff.mp ⟨hα ▸ hc.1, hβ ▸ hc.2.1, hγ ▸ hc.2.2⟩

/-- If a triangle domain has corners {lean}`x`, {lean}`y` and {lean}`w`, then
$`\varepsilon(x, y, w) = 0`. -/
theorem IsTriangleDomain.epsilon_eq_zero {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    T.epsilon x y w = 0 :=
  epsilon_eq_zero_iff.mpr ⟨D, hD⟩

end Epsilon

section PairEpsilon

/-- The class in {name}`CurveHomology` of the pair of generators {lean}`x`, {lean}`x'` of the
Heegaard diagram $`(\Sigma, \alpha, \beta)` of the triple: the class of any chain connecting
{lean}`x` to {lean}`x'` in that diagram (see
{forward}`IsAlphaBetaConnectingChain.alphaBetaEpsilon_eq`). On a geometric triple it is the image of
the class $`\varepsilon(x, x') \in H_1(Y_{\alpha\beta})` in $`H_1(X_{\alpha\beta\gamma})`. -/
noncomputable def alphaBetaEpsilon (x x' : T.alphaBeta.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isAlphaBetaConnectingChain x x').choose_spec.mem_arcCycles⟩

/-- The class in {name}`CurveHomology` of the pair of generators {lean}`y`, {lean}`y'` of the
Heegaard diagram $`(\Sigma, \beta, \gamma)` of the triple: the class of any chain connecting
{lean}`y` to {lean}`y'` in that diagram (see
{forward}`IsBetaGammaConnectingChain.betaGammaEpsilon_eq`). -/
noncomputable def betaGammaEpsilon (y y' : T.betaGamma.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isBetaGammaConnectingChain y y').choose_spec.mem_arcCycles⟩

/-- The class in {name}`CurveHomology` of the pair of generators {lean}`w`, {lean}`w'` of the
Heegaard diagram $`(\Sigma, \alpha, \gamma)` of the triple: the class of any chain connecting
{lean}`w` to {lean}`w'` in that diagram (see
{forward}`IsAlphaGammaConnectingChain.alphaGammaEpsilon_eq`). -/
noncomputable def alphaGammaEpsilon (w w' : T.alphaGamma.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isAlphaGammaConnectingChain w w').choose_spec.mem_arcCycles⟩

variable {T}
variable {x x' x'' : T.alphaBeta.Generator} {y y' y'' : T.betaGamma.Generator}
  {w w' w'' : T.alphaGamma.Generator} {c : ArcChain PointAB PointBC PointAC}

/-- The class of {lean}`x`, {lean}`x'` is the class of every chain connecting them in
$`(\Sigma, \alpha, \beta)`. -/
theorem IsAlphaBetaConnectingChain.alphaBetaEpsilon_eq
    (hc : T.IsAlphaBetaConnectingChain x x' c) :
    T.alphaBetaEpsilon x x' = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ := by
  refine (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations ?_
  obtain ⟨hα, hβ, hγ⟩ := (T.exists_isAlphaBetaConnectingChain x x').choose_spec
  simp [hα, hβ, hγ, hc.1, hc.2.1, hc.2.2]

/-- The class of {lean}`y`, {lean}`y'` is the class of every chain connecting them in
$`(\Sigma, \beta, \gamma)`. -/
theorem IsBetaGammaConnectingChain.betaGammaEpsilon_eq
    (hc : T.IsBetaGammaConnectingChain y y' c) :
    T.betaGammaEpsilon y y' = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ := by
  refine (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations ?_
  obtain ⟨hα, hβ, hγ⟩ := (T.exists_isBetaGammaConnectingChain y y').choose_spec
  simp [hα, hβ, hγ, hc.1, hc.2.1, hc.2.2]

/-- The class of {lean}`w`, {lean}`w'` is the class of every chain connecting them in
$`(\Sigma, \alpha, \gamma)`. -/
theorem IsAlphaGammaConnectingChain.alphaGammaEpsilon_eq
    (hc : T.IsAlphaGammaConnectingChain w w' c) :
    T.alphaGammaEpsilon w w' = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ := by
  refine (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations ?_
  obtain ⟨hα, hβ, hγ⟩ := (T.exists_isAlphaGammaConnectingChain w w').choose_spec
  simp [hα, hβ, hγ, hc.1, hc.2.1, hc.2.2]

/-- The class of a pair of generators of $`(\Sigma, \alpha, \beta)` is additive along a chain of
generators. -/
@[simp]
theorem alphaBetaEpsilon_add_alphaBetaEpsilon (x x' x'' : T.alphaBeta.Generator) :
    T.alphaBetaEpsilon x x' + T.alphaBetaEpsilon x' x'' = T.alphaBetaEpsilon x x'' := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaBetaConnectingChain x x'
  obtain ⟨d, hd⟩ := T.exists_isAlphaBetaConnectingChain x' x''
  rw [hc.alphaBetaEpsilon_eq, hd.alphaBetaEpsilon_eq, (hc.add hd).alphaBetaEpsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a pair of generators of $`(\Sigma, \beta, \gamma)` is additive along a chain of
generators. -/
@[simp]
theorem betaGammaEpsilon_add_betaGammaEpsilon (y y' y'' : T.betaGamma.Generator) :
    T.betaGammaEpsilon y y' + T.betaGammaEpsilon y' y'' = T.betaGammaEpsilon y y'' := by
  obtain ⟨c, hc⟩ := T.exists_isBetaGammaConnectingChain y y'
  obtain ⟨d, hd⟩ := T.exists_isBetaGammaConnectingChain y' y''
  rw [hc.betaGammaEpsilon_eq, hd.betaGammaEpsilon_eq, (hc.add hd).betaGammaEpsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a pair of generators of $`(\Sigma, \alpha, \gamma)` is additive along a chain of
generators. -/
@[simp]
theorem alphaGammaEpsilon_add_alphaGammaEpsilon (w w' w'' : T.alphaGamma.Generator) :
    T.alphaGammaEpsilon w w' + T.alphaGammaEpsilon w' w'' = T.alphaGammaEpsilon w w'' := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaGammaConnectingChain w w'
  obtain ⟨d, hd⟩ := T.exists_isAlphaGammaConnectingChain w' w''
  rw [hc.alphaGammaEpsilon_eq, hd.alphaGammaEpsilon_eq, (hc.add hd).alphaGammaEpsilon_eq,
    ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a generator of $`(\Sigma, \alpha, \beta)` with itself vanishes. -/
@[simp]
theorem alphaBetaEpsilon_self (x : T.alphaBeta.Generator) : T.alphaBetaEpsilon x x = 0 :=
  add_eq_left.mp (T.alphaBetaEpsilon_add_alphaBetaEpsilon x x x)

/-- The class of a generator of $`(\Sigma, \beta, \gamma)` with itself vanishes. -/
@[simp]
theorem betaGammaEpsilon_self (y : T.betaGamma.Generator) : T.betaGammaEpsilon y y = 0 :=
  add_eq_left.mp (T.betaGammaEpsilon_add_betaGammaEpsilon y y y)

/-- The class of a generator of $`(\Sigma, \alpha, \gamma)` with itself vanishes. -/
@[simp]
theorem alphaGammaEpsilon_self (w : T.alphaGamma.Generator) : T.alphaGammaEpsilon w w = 0 :=
  add_eq_left.mp (T.alphaGammaEpsilon_add_alphaGammaEpsilon w w w)

/-- Exchanging two generators of $`(\Sigma, \alpha, \beta)` negates their class. -/
@[simp]
theorem neg_alphaBetaEpsilon (x x' : T.alphaBeta.Generator) :
    -T.alphaBetaEpsilon x x' = T.alphaBetaEpsilon x' x :=
  neg_eq_of_add_eq_zero_right (by rw [alphaBetaEpsilon_add_alphaBetaEpsilon, alphaBetaEpsilon_self])

/-- Exchanging two generators of $`(\Sigma, \beta, \gamma)` negates their class. -/
@[simp]
theorem neg_betaGammaEpsilon (y y' : T.betaGamma.Generator) :
    -T.betaGammaEpsilon y y' = T.betaGammaEpsilon y' y :=
  neg_eq_of_add_eq_zero_right (by rw [betaGammaEpsilon_add_betaGammaEpsilon, betaGammaEpsilon_self])

/-- Exchanging two generators of $`(\Sigma, \alpha, \gamma)` negates their class. -/
@[simp]
theorem neg_alphaGammaEpsilon (w w' : T.alphaGamma.Generator) :
    -T.alphaGammaEpsilon w w' = T.alphaGammaEpsilon w' w :=
  neg_eq_of_add_eq_zero_right
    (by rw [alphaGammaEpsilon_add_alphaGammaEpsilon, alphaGammaEpsilon_self])

/-- The class of {lean}`x`, {lean}`x'` vanishes exactly when some domain runs from {lean}`x` to
{lean}`x'` along the $`\alpha`- and $`\beta`-curves and its $`\gamma`-boundary is a combination of
whole $`\gamma`-curves. Since the whole $`\gamma`-curves are relations in {name}`CurveHomology`,
this is weaker than the existence of a domain of $`(\Sigma, \alpha, \beta)` from {lean}`x` to
{lean}`x'` ({name}`IsAlphaBetaDomainBetween`), whose $`\gamma`-boundary vanishes. -/
@[simp]
theorem alphaBetaEpsilon_eq_zero_iff :
    T.alphaBetaEpsilon x x' = 0 ↔ ∃ D : Region → ℤ,
      T.alphaArcBoundary (T.alphaBoundary D) =
          Sum.elim (T.alphaBeta.generatorChain x' - T.alphaBeta.generatorChain x) 0 ∧
        T.betaArcBoundary (T.betaBoundary D) =
          Sum.elim (T.alphaBeta.generatorChain x - T.alphaBeta.generatorChain x') 0 ∧
        T.gammaArcBoundary (T.gammaBoundary D) = 0 := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaBetaConnectingChain x x'
  rw [hc.alphaBetaEpsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ?_
  simp only [mem_curveCycles_iff, domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub,
    hc.1, hc.2.1, hc.2.2, zero_sub, map_neg, neg_eq_zero, sub_eq_zero]
  exact and_congr eq_comm (and_congr eq_comm Iff.rfl)

/-- The class of {lean}`y`, {lean}`y'` vanishes exactly when some domain runs from {lean}`y` to
{lean}`y'` along the $`\beta`- and $`\gamma`-curves and its $`\alpha`-boundary is a combination of
whole $`\alpha`-curves. Since the whole $`\alpha`-curves are relations in {name}`CurveHomology`,
this is weaker than the existence of a domain of $`(\Sigma, \beta, \gamma)` from {lean}`y` to
{lean}`y'` ({name}`IsBetaGammaDomainBetween`), whose $`\alpha`-boundary vanishes. -/
@[simp]
theorem betaGammaEpsilon_eq_zero_iff :
    T.betaGammaEpsilon y y' = 0 ↔ ∃ D : Region → ℤ,
      T.alphaArcBoundary (T.alphaBoundary D) = 0 ∧
        T.betaArcBoundary (T.betaBoundary D) = Sum.elim (0 : PointAB → ℤ)
          (T.betaGamma.generatorChain y' - T.betaGamma.generatorChain y) ∧
        T.gammaArcBoundary (T.gammaBoundary D) =
          Sum.elim (T.betaGamma.generatorChain y - T.betaGamma.generatorChain y') 0 := by
  obtain ⟨c, hc⟩ := T.exists_isBetaGammaConnectingChain y y'
  rw [hc.betaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ?_
  simp only [mem_curveCycles_iff, domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub,
    hc.1, hc.2.1, hc.2.2, zero_sub, map_neg, neg_eq_zero, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr eq_comm eq_comm)

/-- The class of {lean}`w`, {lean}`w'` vanishes exactly when some domain runs from {lean}`w` to
{lean}`w'` along the $`\alpha`- and $`\gamma`-curves and its $`\beta`-boundary is a combination of
whole $`\beta`-curves. Since the whole $`\beta`-curves are relations in {name}`CurveHomology`, this
is weaker than the existence of a domain of $`(\Sigma, \alpha, \gamma)` from {lean}`w` to {lean}`w'`
({name}`IsAlphaGammaDomainBetween`), whose $`\beta`-boundary vanishes. -/
@[simp]
theorem alphaGammaEpsilon_eq_zero_iff :
    T.alphaGammaEpsilon w w' = 0 ↔ ∃ D : Region → ℤ,
      T.alphaArcBoundary (T.alphaBoundary D) = Sum.elim (0 : PointAB → ℤ)
          (T.alphaGamma.generatorChain w' - T.alphaGamma.generatorChain w) ∧
        T.betaArcBoundary (T.betaBoundary D) = 0 ∧
        T.gammaArcBoundary (T.gammaBoundary D) = Sum.elim (0 : PointBC → ℤ)
          (T.alphaGamma.generatorChain w - T.alphaGamma.generatorChain w') := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaGammaConnectingChain w w'
  rw [hc.alphaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ?_
  simp only [mem_curveCycles_iff, domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub,
    hc.1, hc.2.1, hc.2.2, zero_sub, map_neg, neg_eq_zero, sub_eq_zero]
  exact and_congr eq_comm (and_congr Iff.rfl eq_comm)

/-- If a domain of $`(\Sigma, \alpha, \beta)` joins {lean}`x` to {lean}`x'`, then their class
vanishes. -/
theorem IsAlphaBetaDomainBetween.alphaBetaEpsilon_eq_zero {D : Region → ℤ}
    (hD : T.IsAlphaBetaDomainBetween x x' D) : T.alphaBetaEpsilon x x' = 0 := by
  rw [hD.isAlphaBetaConnectingChain.alphaBetaEpsilon_eq, CurveHomology.mk_eq_zero_iff]
  exact T.domainBoundary_mem_arcRelations D

/-- If a domain of $`(\Sigma, \beta, \gamma)` joins {lean}`y` to {lean}`y'`, then their class
vanishes. -/
theorem IsBetaGammaDomainBetween.betaGammaEpsilon_eq_zero {D : Region → ℤ}
    (hD : T.IsBetaGammaDomainBetween y y' D) : T.betaGammaEpsilon y y' = 0 := by
  rw [hD.isBetaGammaConnectingChain.betaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff]
  exact T.domainBoundary_mem_arcRelations D

/-- If a domain of $`(\Sigma, \alpha, \gamma)` joins {lean}`w` to {lean}`w'`, then their class
vanishes. -/
theorem IsAlphaGammaDomainBetween.alphaGammaEpsilon_eq_zero {D : Region → ℤ}
    (hD : T.IsAlphaGammaDomainBetween w w' D) : T.alphaGammaEpsilon w w' = 0 := by
  rw [hD.isAlphaGammaConnectingChain.alphaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff]
  exact T.domainBoundary_mem_arcRelations D

/-- Moving the $`\alpha \cap \beta` corner of a triangle from {lean}`x'` to {lean}`x` changes
$`\varepsilon` by the class of the pair {lean}`x`, {lean}`x'`:
$`\varepsilon(x, x') + \varepsilon(x', y, w) = \varepsilon(x, y, w)`. -/
@[simp]
theorem alphaBetaEpsilon_add_epsilon (x x' : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) :
    T.alphaBetaEpsilon x x' + T.epsilon x' y w = T.epsilon x y w := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaBetaConnectingChain x x'
  obtain ⟨d, hd⟩ := T.exists_isTriangleChain x' y w
  rw [hc.alphaBetaEpsilon_eq, hd.epsilon_eq, (hc.add_isTriangleChain hd).epsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Moving the $`\beta \cap \gamma` corner of a triangle from {lean}`y'` to {lean}`y` changes
$`\varepsilon` by the class of the pair {lean}`y`, {lean}`y'`:
$`\varepsilon(y, y') + \varepsilon(x, y', w) = \varepsilon(x, y, w)`. -/
@[simp]
theorem betaGammaEpsilon_add_epsilon (x : T.alphaBeta.Generator) (y y' : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) :
    T.betaGammaEpsilon y y' + T.epsilon x y' w = T.epsilon x y w := by
  obtain ⟨c, hc⟩ := T.exists_isBetaGammaConnectingChain y y'
  obtain ⟨d, hd⟩ := T.exists_isTriangleChain x y' w
  rw [hc.betaGammaEpsilon_eq, hd.epsilon_eq, (hc.add_isTriangleChain hd).epsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Moving the $`\alpha \cap \gamma` corner of a triangle from {lean}`w` to {lean}`w'` changes
$`\varepsilon` by the class of the pair {lean}`w`, {lean}`w'`:
$`\varepsilon(x, y, w) + \varepsilon(w, w') = \varepsilon(x, y, w')`. -/
@[simp]
theorem epsilon_add_alphaGammaEpsilon (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w w' : T.alphaGamma.Generator) :
    T.epsilon x y w + T.alphaGammaEpsilon w w' = T.epsilon x y w' := by
  obtain ⟨c, hc⟩ := T.exists_isTriangleChain x y w
  obtain ⟨d, hd⟩ := T.exists_isAlphaGammaConnectingChain w w'
  rw [hc.epsilon_eq, hd.alphaGammaEpsilon_eq, (hc.add_isAlphaGammaConnectingChain hd).epsilon_eq,
    ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

end PairEpsilon

end HeegaardTripleRegionSystem

end TauCeti
