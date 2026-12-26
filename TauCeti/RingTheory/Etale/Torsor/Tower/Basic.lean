/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Colimit
public import TauCeti.RingTheory.Etale.Torsor.PiTensorProduct
public import TauCeti.RingTheory.Etale.Torsor.Splitting

import TauCeti.Algebra.Group.Pi.Finset
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.RingTheory.Etale.Small
import scripts.DocRoles

set_option doc.verso true

/-!
# Towers of finite étale torsors

A _finite étale torsor tower_ over a commutative ring $`A`
({forward}`TauCeti.FiniteEtaleTorsorTower` $`A`) is a directed system, over a nonempty directed
preorder, of finite étale torsors $`A_i` over $`A` under finite groups $`G_i`, with surjections
$`G_j \to G_i` and $`A`-algebra maps $`A_i \to A_j` equivariant along them, whose colimit
$`A_{\infty} = \operatorname{colim}_i A_i` has no nonsplit finite étale covers
({name}`TauCeti.IsFiniteEtaleSplit`). Geometrically,
$`\operatorname{Spec} A_{\infty} \to \operatorname{Spec} A` is a pro-finite étale Galois cover,
under the profinite group $`\lim_i G_i`, over which every finite étale cover of
$`\operatorname{Spec} A` becomes totally split: after pullback it is a finite disjoint union of
clopen subschemes of the base, which need not cover it. Its colimit is the ring-theoretic analogue
of a separable closure of a field, but it need not be a field even when $`A` is one. The tower is
purely algebraic and no topology is involved.

Every commutative ring has a finite étale torsor tower
({forward}`TauCeti.FiniteEtaleTorsorTower.nonempty_tower`). Choose, for each finite étale quotient
presentation $`S = A[X_1, \ldots, X_n] / I` ({name}`TauCeti.FiniteEtaleSkeleton` of $`A`, a small
family in which isomorphic algebras may repeat), a finite étale torsor $`P(S)` under a finite group
$`G(S)` over which $`S` becomes totally split
({name}`TauCeti.Algebra.exists_isFiniteEtaleTorsor_isTotallySplit`). The levels are indexed by the
finite sets $`F` of finite étale quotient presentations, ordered by inclusion: the level at $`F` is
$`\bigotimes_{S \in F} P(S)`, a torsor under $`\prod_{S \in F} G(S)`
({name}`TauCeti.Algebra.IsFiniteEtaleTorsor.piTensorProduct`), and the transition maps are the
inclusions of tensor factors ({name}`PiTensorProduct.finsetInclusion`) and the restrictions of group
elements ({name}`Finset.restrict₂MonoidHom`). Every finite étale $`A`-algebra is of finite type,
hence isomorphic to one of the finite étale quotient presentations
({name}`TauCeti.FiniteEtaleSkeleton.exists_algEquiv`), so it becomes totally split over some level,
and the colimit has no nonsplit finite étale covers
({name}`Ring.DirectLimit.isFiniteEtaleSplit_of_forall_exists_isTotallySplit`).

For $`i \le j`, the transition map makes $`A_j` a finite étale torsor over $`A_i` under the kernel
of $`G_j \to G_i` ({forward}`TauCeti.FiniteEtaleTorsorTower.transition_isFiniteEtaleTorsor`); in
particular the transition maps are injective and faithfully flat.

## Main definitions

* {forward}`TauCeti.FiniteEtaleTorsorTower` $`A`: a finite étale torsor tower over $`A`.
* {forward}`TauCeti.FiniteEtaleTorsorTower.colim`: its colimit
  $`A_{\infty} = \operatorname{colim}_i A_i`, with the canonical ring maps
  {forward}`TauCeti.FiniteEtaleTorsorTower.toColim` from the levels. It is an $`A`-algebra through
  any level ({forward}`TauCeti.FiniteEtaleTorsorTower.algebraMap_colim_apply`), and the maps from
  the levels are $`A`-algebra maps {forward}`TauCeti.FiniteEtaleTorsorTower.toColimAlgHom`.

## Main results

* {forward}`TauCeti.FiniteEtaleTorsorTower.nonempty_tower`: every commutative ring has a finite
  étale torsor tower.
* {forward}`TauCeti.FiniteEtaleTorsorTower.transition_isFiniteEtaleTorsor`: for $`i \le j`, $`A_j`
  is a finite étale torsor over $`A_i` under the kernel of $`G_j \to G_i`.
* {forward}`TauCeti.FiniteEtaleTorsorTower.transition_injective`,
  {forward}`TauCeti.FiniteEtaleTorsorTower.toColim_injective`: the transition maps and the maps to
  the colimit are injective.
* {forward}`TauCeti.FiniteEtaleTorsorTower.π_π`,
  {forward}`TauCeti.FiniteEtaleTorsorTower.transition_transition` and their identity and
  composition forms ({forward}`TauCeti.FiniteEtaleTorsorTower.π_comp_π`,
  {forward}`TauCeti.FiniteEtaleTorsorTower.transition_comp_transition`): the functoriality of
  {forward (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` and
  {forward (full := TauCeti.FiniteEtaleTorsorTower.transition)}`transition`.

## References

* P. Scholze, _Étale cohomology of diamonds_, §15, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, _Berkeley lectures on p-adic geometry_, Lecture 10, proof of
  Lemma 10.1.6.
-/

public section

universe u v w₁ w₂

open TensorProduct PiTensorProduct

namespace TauCeti

/-- A _finite étale torsor tower_ over a commutative ring {lean}`A`: a directed system, indexed by a
nonempty directed preorder {forward (full := TauCeti.FiniteEtaleTorsorTower.ι)}`ι`, of finite étale
torsors $`\operatorname{level}(i)` over {lean}`A` under finite groups $`G(i)`, with surjective
homomorphisms {name (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` $`h`, a group homomorphism from
$`G(j)` to $`G(i)` and {lean}`A`-algebra maps
$`\operatorname{transition}(h) : \operatorname{level}(i) \to_{A} \operatorname{level}(j)` for
$`i \le j`,
the latter equivariant along the former, such that the colimit
$`\operatorname{colim}_i \operatorname{level}(i)` has no nonsplit finite étale covers.

The groups form an inverse system and the levels a directed system:
{forward (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` and
{forward (full := TauCeti.FiniteEtaleTorsorTower.transition)}`transition` are the identity at
$`i \le i` and compatible with composition. The index set, the groups and the levels may live in
universes independent of that of {lean}`A`;
{forward (full := TauCeti.FiniteEtaleTorsorTower.nonempty_tower)}`nonempty_tower` constructs a tower
with all of them in the universe of {lean}`A`. -/
structure FiniteEtaleTorsorTower (A : Type u) [CommRing A] where
  /-- The index set. -/
  ι : Type v
  /-- The order on the index set. -/
  [preorder : Preorder ι]
  /-- The index set is directed. -/
  [isDirectedOrder : IsDirectedOrder ι]
  /-- The index set is nonempty. -/
  [nonempty : Nonempty ι]
  /-- The finite group at level $`i`. -/
  G : ι → Type w₁
  /-- The group structure at level {lean}`i`. -/
  [instGroup : ∀ i, Group (G i)]
  /-- The group at level {lean}`i` is finite. -/
  [finite : ∀ i, Finite (G i)]
  /-- The surjection group homomorphism from $`G(j)` to $`G(i)` for $`i \le j`. -/
  π : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i
  /-- The maps {name (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` are the identity at $`i \le i`
  and compatible with composition. -/
  [inverseSystem : InverseSystem (F := G) fun _ _ h ↦ ⇑(π h)]
  /-- The maps {name (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` are surjective. -/
  π_surjective : ∀ ⦃i j : ι⦄ (h : i ≤ j), Function.Surjective (π h)
  /-- The finite étale torsor at level $`i`. -/
  level : ι → Type w₂
  /-- The ring structure at level {lean}`i`. -/
  [commRing : ∀ i, CommRing (level i)]
  /-- The {lean}`A`-algebra structure at level {lean}`i`. -/
  [algebra : ∀ i, _root_.Algebra A (level i)]
  /-- The action of $`G(i)` on level {lean}`i`. -/
  [mulSemiringAction : ∀ i, MulSemiringAction (G i) (level i)]
  /-- The group $`G(i)` acts on level {lean}`i` by {lean}`A`-algebra automorphisms. -/
  [smulCommClass : ∀ i, SMulCommClass (G i) A (level i)]
  /-- Level {lean}`i` is a finite étale $`G(i)`-torsor over {lean}`A`. -/
  [isFiniteEtaleTorsor : ∀ i, Algebra.IsFiniteEtaleTorsor (G i) A (level i)]
  /-- The transition map $`\operatorname{level}(i) \to_{A} \operatorname{level}(j)` of
  {lean}`A`-algebras for $`i \le j`. -/
  transition : ∀ ⦃i j : ι⦄, i ≤ j → level i →ₐ[A] level j
  /-- The transition maps are the identity at $`i \le i` and compatible with composition. -/
  [directedSystem : DirectedSystem level fun _ _ h ↦ ⇑(transition h)]
  /-- The transition maps are equivariant along
  {name (full := TauCeti.FiniteEtaleTorsorTower.π)}`π`. -/
  transition_smul : ∀ ⦃i j : ι⦄ (h : i ≤ j) (g : G j) (a : level i),
    transition h (π h g • a) = g • transition h a
  /-- The colimit of the levels has no nonsplit finite étale covers. -/
  isFiniteEtaleSplit : IsFiniteEtaleSplit (Ring.DirectLimit level fun _ _ h ↦ transition h)

namespace FiniteEtaleTorsorTower

attribute [instance] preorder isDirectedOrder nonempty instGroup finite inverseSystem commRing
  algebra mulSemiringAction smulCommClass isFiniteEtaleTorsor directedSystem

section Functoriality

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j k : T.ι}

/-- The group surjection {name}`π` along $`i \le i` is the identity. -/
@[simp]
theorem π_self (h : i ≤ i) (g : T.G i) : T.π h g = g :=
  InverseSystem.map_self (f := fun _ _ h ↦ ⇑(T.π h)) g

/-- The group surjections {name}`π` compose. -/
@[simp]
theorem π_π (hij : i ≤ j) (hjk : j ≤ k) (g : T.G k) :
    T.π hij (T.π hjk g) = T.π (hij.trans hjk) g :=
  InverseSystem.map_map (f := fun _ _ h ↦ ⇑(T.π h)) hij hjk g

/-- The group surjection {name}`π` along $`i \le i` is the identity homomorphism. -/
theorem π_self_eq_id (h : i ≤ i) : T.π h = MonoidHom.id (T.G i) :=
  MonoidHom.ext (T.π_self h)

/-- The group surjections {name}`π` compose, as homomorphisms. -/
@[simp]
theorem π_comp_π (hij : i ≤ j) (hjk : j ≤ k) : (T.π hij).comp (T.π hjk) = T.π (hij.trans hjk) :=
  MonoidHom.ext (T.π_π hij hjk)

/-- The transition map along $`i \le i` is the identity. -/
@[simp]
theorem transition_self (h : i ≤ i) (a : T.level i) : T.transition h a = a :=
  DirectedSystem.map_self (f := fun _ _ h ↦ ⇑(T.transition h)) a

/-- The transition maps compose. -/
@[simp]
theorem transition_transition (hij : i ≤ j) (hjk : j ≤ k) (a : T.level i) :
    T.transition hjk (T.transition hij a) = T.transition (hij.trans hjk) a :=
  DirectedSystem.map_map (f := fun _ _ h ↦ ⇑(T.transition h)) hij hjk a

/-- The transition map along $`i \le i` is the identity algebra map. -/
theorem transition_self_eq_id (h : i ≤ i) : T.transition h = AlgHom.id A (T.level i) :=
  AlgHom.ext (T.transition_self h)

/-- The transition maps compose, as algebra maps. -/
@[simp]
theorem transition_comp_transition (hij : i ≤ j) (hjk : j ≤ k) :
    (T.transition hjk).comp (T.transition hij) = T.transition (hij.trans hjk) :=
  AlgHom.ext (T.transition_transition hij hjk)

end Functoriality

section Colimit

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j : T.ι}

/-- The colimit $`A_{\infty} = \operatorname{colim}_i \operatorname{level}(i)` of the levels of a
finite étale torsor tower. -/
abbrev colim : Type _ :=
  Ring.DirectLimit T.level fun _ _ h ↦ T.transition h

/-- The colimit of a finite étale torsor tower has no nonsplit finite étale covers. -/
instance isFiniteEtaleSplit_colim : IsFiniteEtaleSplit T.colim :=
  T.isFiniteEtaleSplit

/-- The canonical ring homomorphism from level {lean}`i` of a finite étale torsor tower to its
colimit. -/
noncomputable def toColim (i : T.ι) : T.level i →+* T.colim :=
  Ring.DirectLimit.of _ _ i

/-- The map from level {lean}`i` to the colimit is the canonical map {name}`Ring.DirectLimit.of`
into the direct limit. -/
theorem toColim_def (i : T.ι) : T.toColim i = Ring.DirectLimit.of _ _ i :=
  (rfl)

/-- The maps to the colimit are compatible with the transition maps. -/
@[simp]
theorem toColim_transition (h : i ≤ j) (a : T.level i) :
    T.toColim j (T.transition h a) = T.toColim i a :=
  Ring.DirectLimit.of_f h a

/-- Every element of the colimit comes from some level. -/
theorem exists_toColim (x : T.colim) : ∃ i a, T.toColim i a = x := by
  obtain ⟨i, a, rfl⟩ := Ring.DirectLimit.exists_of x
  exact ⟨i, a, by rw [toColim_def]⟩

/-- The colimit of a finite étale torsor tower is an {lean}`A`-algebra through any of its levels
({forward}`algebraMap_colim_apply`). -/
noncomputable instance algebraColim : _root_.Algebra A T.colim :=
  ((T.toColim (Classical.arbitrary T.ι)).comp (algebraMap A (T.level _))).toAlgebra

/-- The structure map $`A \to A_{\infty}` factors through every level. -/
theorem algebraMap_colim_apply (i : T.ι) (a : A) :
    algebraMap A T.colim a = T.toColim i (algebraMap A (T.level i) a) := by
  obtain ⟨k, hk₀, hk⟩ := exists_ge_ge (Classical.arbitrary T.ι) i
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← T.toColim_transition hk₀,
    ← T.toColim_transition hk, AlgHom.commutes, AlgHom.commutes]

/-- The canonical map from level {lean}`i` to the colimit, as an {lean}`A`-algebra map. -/
noncomputable def toColimAlgHom (i : T.ι) : T.level i →ₐ[A] T.colim where
  toRingHom := T.toColim i
  commutes' a := (T.algebraMap_colim_apply i a).symm

/-- The {lean}`A`-algebra map from level {lean}`i` to the colimit is the canonical ring map
{lean}`T.toColim i`. -/
@[simp]
theorem toColimAlgHom_apply (i : T.ι) (a : T.level i) : T.toColimAlgHom i a = T.toColim i a :=
  (rfl)

/-- The {lean}`A`-algebra maps to the colimit are compatible with the transition maps. -/
@[simp]
theorem toColimAlgHom_comp_transition (h : i ≤ j) :
    (T.toColimAlgHom j).comp (T.transition h) = T.toColimAlgHom i :=
  AlgHom.ext (T.toColim_transition h)

end Colimit

section Transition

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j : T.ι} (h : i ≤ j)

/-- For $`i \le j`, the kernel of {name (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` $`h`, a group
homomorphism from $`G(j)` to $`G(i)` acts on $`\operatorname{level}(j)` by
$`\operatorname{level}(i)`-algebra automorphisms, for the $`\operatorname{level}(i)`-algebra
structure given by the transition map. -/
theorem smulCommClass_ker :
    letI := (T.transition h).toAlgebra
    SMulCommClass (T.π h).ker (T.level i) (T.level j) :=
  letI := (T.transition h).toAlgebra
  Algebra.smulCommClass_ker (π := T.π h) fun g a ↦ (T.transition_smul h g a).symm

/-- *Transitions are torsors.* For $`i \le j`, the transition map makes $`\operatorname{level}(j)` a
finite étale torsor over $`\operatorname{level}(i)` under the kernel of
{name (full := TauCeti.FiniteEtaleTorsorTower.π)}`π` $`h`, a group homomorphism from $`G(j)` to
$`G(i)`. -/
theorem transition_isFiniteEtaleTorsor :
    letI := (T.transition h).toAlgebra
    haveI := T.smulCommClass_ker h
    Algebra.IsFiniteEtaleTorsor (T.π h).ker (T.level i) (T.level j) := by
  let := (T.transition h).toAlgebra
  have : IsScalarTower A (T.level i) (T.level j) := .of_algHom (T.transition h)
  exact Algebra.IsFiniteEtaleTorsor.of_surjective (A := A) (T.π_surjective h)
    fun g a ↦ (T.transition_smul h g a).symm

/-- The transition maps of a finite étale torsor tower are injective. -/
theorem transition_injective : Function.Injective (T.transition h) := by
  let := (T.transition h).toAlgebra
  have := T.smulCommClass_ker h
  have := (T.transition_isFiniteEtaleTorsor h).faithfullyFlat
  -- The transition map is the algebra map of the induced `level i`-algebra structure.
  have hinj := FaithfulSMul.algebraMap_injective (T.level i) (T.level j)
  rw [RingHom.algebraMap_toAlgebra] at hinj
  exact hinj

/-- The maps from the levels of a finite étale torsor tower to its colimit are injective. -/
theorem toColim_injective (i : T.ι) : Function.Injective (T.toColim i) := by
  rw [toColim_def]
  exact Ring.DirectLimit.of_injective (G := T.level) (fun _ _ h ↦ (T.transition h).toRingHom)
    (fun _ _ h ↦ T.transition_injective h) i

end Transition

section OfSplittingFamily

attribute [local instance] piMulSemiringAction

variable {A : Type u} [CommRing A] {τ : Type u} (G : τ → Type u) [∀ t, Group (G t)]
  (P : τ → Type u) [∀ t, CommRing (P t)] [∀ t, _root_.Algebra A (P t)]

/-- If an {lean}`A`-algebra {lean}`S` becomes totally split over {lean}`P t`, then it becomes
totally split over the singleton level $`\bigotimes_{s \in \{t\}} P(s)`. -/
private theorem isTotallySplit_singleton (t : τ) (S : Type u) [CommRing S]
    [_root_.Algebra A S] (hS : Algebra.IsTotallySplit (P t) (P t ⊗[A] S)) :
    Algebra.IsTotallySplit (⨂[A] s : ({t} : Finset τ), P s)
      ((⨂[A] s : ({t} : Finset τ), P s) ⊗[A] S) := by
  classical
  let incl := singleAlgHom (R := A) (A := fun s : ({t} : Finset τ) ↦ P s)
    ⟨t, Finset.mem_singleton_self t⟩
  let := incl.toAlgebra
  have : IsScalarTower A (P t) (⨂[A] s : ({t} : Finset τ), P s) := .of_algHom incl
  exact hS.tensorProduct_of_isScalarTower

open scoped Classical in
variable (A) [∀ t, Finite (G t)] [∀ t, MulSemiringAction (G t) (P t)]
  [∀ t, SMulCommClass (G t) A (P t)] [∀ t, Algebra.IsFiniteEtaleTorsor (G t) A (P t)] in
/-- The finite étale torsor tower of finite tensor products of a family of finite étale torsors
$`P(t)` over {lean}`A` under finite groups $`G(t)`, over which every finite étale {lean}`A`-algebra
becomes totally split. Its levels are indexed by the finite subsets $`F` of the index type: the
level at $`F` is $`\bigotimes_{t \in F} P(t)`, a torsor under $`\prod_{t \in F} G t`; the transition
maps are the inclusions of tensor factors and the restrictions of group elements. -/
private noncomputable def ofSplittingFamily
    (hsplit : ∀ (S : Type u) [CommRing S] [_root_.Algebra A S] [_root_.Algebra.Etale A S]
      [Module.Finite A S], ∃ t, Algebra.IsTotallySplit (P t) (P t ⊗[A] S)) :
    FiniteEtaleTorsorTower.{u, u, u, u} A where
  ι := Finset τ
  G F := ∀ t : F, G t
  π _ _ h := Finset.restrict₂MonoidHom (fun t ↦ G t) h
  inverseSystem :=
    { map_self _ g := DFunLike.congr_fun (Finset.restrict₂MonoidHom_refl (fun t ↦ G t)) g
      map_map _ _ _ h₁ h₂ g :=
        DFunLike.congr_fun (Finset.restrict₂MonoidHom_comp_restrict₂MonoidHom _ h₁ h₂) g }
  π_surjective F F' h := by
    -- Restriction is evaluation at the points of the injective inclusion `F → F'`.
    rw [Finset.coe_restrict₂MonoidHom]
    exact MonoidHom.pi_evalMonoidHom_surjective_of_injective
      (f := fun t : F ↦ (⟨t, h t.property⟩ : F')) fun _ _ hst ↦
        Subtype.ext (Subtype.mk.inj hst)
  level F := ⨂[A] t : F, P t
  transition _ _ h := finsetInclusion A P h
  transition_smul F F' h g x := by
    -- Restriction is `g ↦ fun t ↦ g (f t)` for the inclusion `f`, as `fiberwiseMul` expects.
    rw [Finset.coe_restrict₂MonoidHom, finsetInclusion_def]
    exact fiberwiseMul_piMulSemiringAction_smul (A := fun t : F' ↦ P t)
      (fun t : F ↦ (⟨t, h t.property⟩ : F')) g x
  isFiniteEtaleSplit := by
    have (F : Finset τ) : _root_.Algebra.Etale A (⨂[A] t : F, P t) :=
      Algebra.IsFiniteEtaleTorsor.etale (G := ∀ t : F, G t)
    have (F : Finset τ) : Module.Finite A (⨂[A] t : F, P t) :=
      Algebra.IsFiniteEtaleTorsor.finite (G := ∀ t : F, G t)
    refine Ring.DirectLimit.isFiniteEtaleSplit_of_forall_exists_isTotallySplit fun S _ _ _ _ ↦ ?_
    obtain ⟨t, ht⟩ := hsplit S
    exact ⟨{t}, isTotallySplit_singleton P t S ht⟩

end OfSplittingFamily

section Existence

variable (A : Type u) [CommRing A]

/-- A finite étale torsor over {lean}`A`, with group and algebra in the universe of {lean}`A`, over
which {lean}`S` becomes totally split. -/
private structure SplittingTorsor (S : Type*) [CommRing S] [_root_.Algebra A S] where
  /-- The group. -/
  G : Type u
  /-- The group structure. -/
  [group : Group G]
  /-- The group is finite. -/
  [finite : Finite G]
  /-- The torsor. -/
  P : Type u
  /-- The ring structure of the torsor. -/
  [commRing : CommRing P]
  /-- The {lean}`A`-algebra structure of the torsor. -/
  [algebra : _root_.Algebra A P]
  /-- The action of the group on the torsor. -/
  [mulSemiringAction : MulSemiringAction G P]
  /-- The group acts by {lean}`A`-algebra automorphisms. -/
  [smulCommClass : SMulCommClass G A P]
  /-- {name (full := TauCeti.FiniteEtaleTorsorTower.SplittingTorsor.P)}`P` is a finite étale
  {name}`G`-torsor over {lean}`A`. -/
  [isFiniteEtaleTorsor : Algebra.IsFiniteEtaleTorsor G A P]
  /-- {lean}`S` becomes totally split over
  {name (full := TauCeti.FiniteEtaleTorsorTower.SplittingTorsor.P)}`P`. -/
  isTotallySplit : Algebra.IsTotallySplit P (P ⊗[A] S)

attribute [instance] SplittingTorsor.group SplittingTorsor.finite SplittingTorsor.commRing
  SplittingTorsor.algebra SplittingTorsor.mulSemiringAction SplittingTorsor.smulCommClass
  SplittingTorsor.isFiniteEtaleTorsor

/-- A chosen splitting torsor of each finite étale quotient presentation. -/
private noncomputable def splittingTorsor (t : FiniteEtaleSkeleton A) :
    SplittingTorsor A t.toFGAlgCatSkeleton.eval.obj :=
  Classical.choice <|
    have ⟨G, _, _, P, _, _, _, _, _, hP⟩ := Algebra.exists_isFiniteEtaleTorsor_isTotallySplit A
      t.toFGAlgCatSkeleton.eval.obj
    ⟨⟨G, P, hP⟩⟩

/-- Every finite étale {lean}`A`-algebra becomes totally split over the chosen splitting torsor of
one of the finite étale quotient presentations. -/
private theorem exists_isTotallySplit_splittingTorsor (S : Type u) [CommRing S]
    [_root_.Algebra A S] [_root_.Algebra.Etale A S] [Module.Finite A S] :
    ∃ t : FiniteEtaleSkeleton A,
      Algebra.IsTotallySplit (splittingTorsor A t).P ((splittingTorsor A t).P ⊗[A] S) := by
  obtain ⟨t, ⟨e⟩⟩ := FiniteEtaleSkeleton.exists_algEquiv A S
  let P := (splittingTorsor A t).P
  exact ⟨t, (splittingTorsor A t).isTotallySplit.of_algEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P) e.symm)⟩

/-- *Every commutative ring has a finite étale torsor tower.* -/
theorem nonempty_tower : Nonempty (FiniteEtaleTorsorTower.{u, u, u, u} A) :=
  ⟨ofSplittingFamily A (fun t ↦ (splittingTorsor A t).G) (fun t ↦ (splittingTorsor A t).P)
    (exists_isTotallySplit_splittingTorsor A)⟩

end Existence

end FiniteEtaleTorsorTower

end TauCeti
