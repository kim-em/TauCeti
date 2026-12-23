/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric monoidal quasicategories

A symmetric monoidal quasicategory is a coCartesian fibration
$`p : C^{\otimes} \longrightarrow N(\operatorname{Fin}_*)` over the nerve of the category
{name}`TauCeti.FinPointed` of finite pointed sets $`\langle n\rangle = \operatorname{Fin}(n + 1)`,
satisfying the _Segal condition_: for every $`n`, the functors
$`(\rho i)_! : C_{\langle n\rangle} \longrightarrow C_{\langle1\rangle}` associated to the inert
projections $`\rho i : \langle n\rangle \longrightarrow \langle1\rangle` together give a categorical
equivalence $`C_{\langle n\rangle} \longrightarrow \prod_{i < n} C_{\langle1\rangle}`. The fiber
$`C = C_{\langle1\rangle}` is the underlying quasicategory, the fiber $`C_{\langle n\rangle}` is a
model of $`C^n`, and the functor associated to the active map
$`\langle2\rangle \longrightarrow \langle1\rangle` is the tensor product. The fiber
$`C_{\langle0\rangle}` is contractible, and the functor associated to the map
$`\langle0\rangle \longrightarrow \langle1\rangle` picks out the unit.

The functors $`(\rho i)_!` are given by coCartesian transports ({name}`SSet.CoCartesianTransport`),
and the Segal condition asks for transports along the projections whose product, the Segal map
{name}`SSet.CoCartesianTransport.piFunctor` of $`T`, is a categorical equivalence. Associated
functors are unique up to equivalence, so the Segal maps of two choices of transports are equivalent
in the functor quasicategory
({name (scope := "TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness")}`SSet.CoCartesianTransport.exists_isEquivalence_piFunctor`),
and the Segal condition does not depend on the choice of transports
({forward}`SSet.isSegal_iff_isCategoricalEquivalence_piFunctor`).

A symmetric monoidal functor between symmetric monoidal quasicategories $`p` and $`q` is a map
$`C^{\otimes} \longrightarrow D^{\otimes}` over $`N(\operatorname{Fin}_*)` preserving coCartesian
edges; a lax symmetric monoidal functor is only required to preserve the coCartesian edges lying
over inert maps, that is, it is a map of $`\infty`-operads
{forward_lean}`SSet.InfinityOperad.Hom p q`.

## Main definitions

* {forward}`SSet.IsSegal` of $`p`: the Segal condition.
* {forward_lean}`SSet.SymmetricMonoidal p`: the coCartesian fibration $`p` over
  $`N(\operatorname{Fin}_*)` satisfies the Segal condition.
* {forward_lean}`SSet.SymmetricMonoidalFunctor p q`: the coCartesian functors over
  $`N(\operatorname{Fin}_*)`, with their identities, composites ({name}`SSet.CoCartesianFunctor`)
  and underlying functors on the fibers over $`\langle1\rangle`.
* {forward}`SSet.SymmetricMonoidalFunctor.toOperadHom`: the underlying lax symmetric monoidal
  functor, a map of $`\infty`-operads.

## Main results

* {forward}`SSet.symmetricMonoidal_of_isIso`: an isomorphism onto $`N(\operatorname{Fin}_*)` is
  symmetric monoidal; for instance the identity of $`N(\operatorname{Fin}_*)`, the terminal
  symmetric monoidal quasicategory.
* {forward}`SSet.not_symmetricMonoidal_of_not_nonempty`: the empty simplicial set over
  $`N(\operatorname{Fin}_*)` is not symmetric monoidal, since its fiber over $`\langle0\rangle` is
  not a point.
* {forward}`SSet.IsSegal.isCategoricalEquivalence_piFunctor`,
  {forward}`SSet.isSegal_iff_isCategoricalEquivalence_piFunctor`: *the Segal condition does not
  depend on the choice of transports*: under it, the Segal map of every choice of transports is a
  categorical equivalence.

## References

* J. Lurie, _Higher Algebra_, Definition 2.0.0.7, Definition 2.1.3.7 and Remark 2.1.3.8.
* J. Lurie, _Higher Topos Theory_, §2.4.1, for the uniqueness of the functors associated to an
  edge.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet

variable {X Y : SSet.{u}}

open CoCartesianTransport (piFunctor)

/-- The Segal condition on an inner fibration
$`p : C^{\otimes} \longrightarrow N(\operatorname{Fin}_*)`: for every $`n` there are coCartesian
transports along the inert projections $`\rho i : \langle n\rangle \longrightarrow \langle1\rangle`
whose Segal map $`C_{\langle n\rangle} \longrightarrow \prod_{i < n} C_{\langle1\rangle}` is a
categorical equivalence. -/
def IsSegal (p : X ⟶ nerve FinPointed.{u}) [InnerFibration p] : Prop :=
  ∀ n : FinPointed.{u}, IsSegalAlong p fun i : Fin n.len ↦ nerve.edgeMk (FinPointed.ρ i)

/-- The Segal condition is the Segal condition along the inert projections of every
$`\langle n\rangle`. -/
lemma isSegal_iff_isSegalAlong (p : X ⟶ nerve FinPointed.{u}) [InnerFibration p] :
    IsSegal p ↔ ∀ n : FinPointed.{u},
      IsSegalAlong p fun i : Fin n.len ↦ nerve.edgeMk (FinPointed.ρ i) :=
  Iff.rfl

lemma isSegal_iff (p : X ⟶ nerve FinPointed.{u}) [InnerFibration p] :
    IsSegal p ↔ ∀ n : FinPointed.{u},
      ∃ T : ∀ i : Fin n.len, CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i)),
      QCat.IsCategoricalEquivalence (X := ⟨fiber p n.vertex, inferInstance⟩)
        (Y := ⟨∏ᶜ fun _ : Fin n.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet), inferInstance⟩)
        (ObjectProperty.homMk (piFunctor T)) :=
  forall_congr' fun _ ↦ isSegalAlong_iff _ _

/-! ### Independence of the choice of transports -/

/-- *Under the Segal condition, the Segal map of every choice of transports is a categorical
equivalence*: the Segal condition does not depend on the choice of transports. -/
theorem IsSegal.isCategoricalEquivalence_piFunctor {p : X ⟶ nerve FinPointed.{u}}
    [InnerFibration p] (hp : IsSegal p) {n : FinPointed.{u}}
    (T : ∀ i : Fin n.len, CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i))) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p n.vertex, inferInstance⟩)
      (Y := ⟨∏ᶜ fun _ : Fin n.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet), inferInstance⟩)
      (ObjectProperty.homMk (piFunctor T)) :=
  ((isSegal_iff_isSegalAlong p).1 hp n).isCategoricalEquivalence_piFunctor T

/-- For any choice {lean}`T` of coCartesian transports along the inert projections, the Segal
condition holds exactly when the Segal maps of {lean}`T` are categorical equivalences. -/
theorem isSegal_iff_isCategoricalEquivalence_piFunctor {p : X ⟶ nerve FinPointed.{u}}
    [InnerFibration p]
    (T : ∀ (n : FinPointed.{u}) (i : Fin n.len),
      CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i))) :
    IsSegal p ↔ ∀ n : FinPointed.{u},
      QCat.IsCategoricalEquivalence (X := ⟨fiber p n.vertex, inferInstance⟩)
        (Y := ⟨∏ᶜ fun _ : Fin n.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet), inferInstance⟩)
        (ObjectProperty.homMk (piFunctor (T n))) :=
  forall_congr' fun n ↦ isSegalAlong_iff_isCategoricalEquivalence_piFunctor (T n)

/-- A symmetric monoidal quasicategory: a coCartesian fibration
$`p : C^{\otimes} \longrightarrow N(\operatorname{Fin}_*)` satisfying the Segal condition. Its
underlying quasicategory is the fiber $`C_{\langle1\rangle}`. -/
class SymmetricMonoidal (p : X ⟶ nerve FinPointed.{u}) : Prop extends CoCartesianFibration p where
  isSegal : IsSegal p

/-- An isomorphism $`p : X \longrightarrow N(\operatorname{Fin}_*)` is a symmetric monoidal
quasicategory: its fibers are points, and so are their products. For instance the identity of
$`N(\operatorname{Fin}_*)` is the terminal symmetric monoidal quasicategory. -/
instance symmetricMonoidal_of_isIso (p : X ⟶ nerve FinPointed.{u}) [IsIso p] :
    SymmetricMonoidal p where
  isSegal := (isSegal_iff_isSegalAlong p).2 fun _ ↦ isSegalAlong_of_isIso p _

/-- A simplicial set without vertices is not a symmetric monoidal quasicategory over any map to
$`N(\operatorname{Fin}_*)`: its fiber over $`\langle0\rangle` is empty, while the empty product is a
point. -/
lemma not_symmetricMonoidal_of_not_nonempty (hX : ¬ X.Nonempty) (p : X ⟶ nerve FinPointed.{u}) :
    ¬ SymmetricMonoidal p := by
  intro h
  obtain ⟨T, hT⟩ := (isSegal_iff p).1 h.isSegal (.mk 0)
  obtain ⟨e, -⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 hT
  let y : Δ[0] ⟶ ∏ᶜ fun _ : Fin 0 ↦ (fiber p (FinPointed.mk 1).vertex : SSet) :=
    Pi.lift fun i ↦ i.elim0
  exact hX ⟨(fiber p _).ι.app _ (e.inv.hom.app _ (yonedaEquiv y))⟩

/-! ### Symmetric monoidal functors -/

variable {Z : SSet.{u}} {p : X ⟶ nerve FinPointed.{u}} {q : Y ⟶ nerve FinPointed.{u}}
  {r : Z ⟶ nerve FinPointed.{u}}

variable (p q) in
/-- A symmetric monoidal functor from $`p : C^{\otimes} \longrightarrow N(\operatorname{Fin}_*)` to
$`q : D^{\otimes} \longrightarrow N(\operatorname{Fin}_*)`: a map
$`C^{\otimes} \longrightarrow D^{\otimes}` over $`N(\operatorname{Fin}_*)` sending
{lean}`p`-coCartesian edges to {lean}`q`-coCartesian edges. -/
abbrev SymmetricMonoidalFunctor :=
  CoCartesianFunctor p q

namespace SymmetricMonoidalFunctor

/-- A symmetric monoidal functor is lax symmetric monoidal: it is a map of $`\infty`-operads. -/
def toOperadHom (F : SymmetricMonoidalFunctor p q) : InfinityOperad.Hom p q where
  hom := F.hom
  hom_comp := F.hom_comp
  isCoCartesian_map f hf _ := F.isCoCartesian_map f hf

@[simp]
lemma toOperadHom_hom (F : SymmetricMonoidalFunctor p q) : F.toOperadHom.hom = F.hom :=
  (rfl)

/-- The underlying functor $`C_{\langle1\rangle} \longrightarrow D_{\langle1\rangle}` of a symmetric
monoidal functor. -/
abbrev underlying (F : SymmetricMonoidalFunctor p q) :
    (fiber p (FinPointed.mk 1).vertex : SSet) ⟶ (fiber q (FinPointed.mk 1).vertex : SSet) :=
  F.fiberMap _

@[simp]
lemma toOperadHom_id : toOperadHom (CoCartesianFunctor.id p) = InfinityOperad.Hom.id p :=
  InfinityOperad.Hom.ext (by simp)

@[simp]
lemma toOperadHom_comp (F : SymmetricMonoidalFunctor p q) (G : SymmetricMonoidalFunctor q r) :
    toOperadHom (F.comp G) = F.toOperadHom.comp G.toOperadHom :=
  InfinityOperad.Hom.ext (by simp)

end SymmetricMonoidalFunctor

end SSet
