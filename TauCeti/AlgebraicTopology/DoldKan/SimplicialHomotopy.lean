/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Retract
public import TauCeti.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import TauCeti.AlgebraicTopology.SimplicialObject.Cylinder
import TauCeti.Algebra.Homology.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Simplicial homotopies and chain homotopies across the Dold–Kan correspondence

In an idempotent-complete preadditive category $`C` with finite coproducts, the Dold–Kan equivalence
({name}`CategoryTheory.Idempotents.DoldKan.equivalence`) identifies combinatorial simplicial
homotopies {name}`CategoryTheory.SimplicialObject.Homotopy` between $`f` and $`g` with chain
homotopies on alternating face map complexes or normalized chain complexes (Dold–Puppe, Satz 3.31).

While
{name (full := CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy)}`SimplicialObject.Homotopy.toChainHomotopy`
holds in any preadditive category, the converse constructs an internal chain map
$`K[\operatorname{cylinder}(C)(X)] \to K[Y]` restricting along
{forward_lean (ns := CategoryTheory.SimplicialObject.HomotopyEquiv)}`cylinderι₀` and
{forward_lean (ns := CategoryTheory.SimplicialObject.HomotopyEquiv)}`cylinderι₁` to $`K(f)` and
$`K(g)`, restricts it to
{name (full := CategoryTheory.Idempotents.DoldKan.N)}`Idempotents.DoldKan.N`, pulls it back along
the full faithfulness of $`N` to a simplicial morphism $`\operatorname{cylinder}(C)(X) \to Y`, and
applies
{name (full := CategoryTheory.SimplicialObject.Homotopy.ofCylinderHom)}`Homotopy.ofCylinderHom`. The
abelian normalized Moore complex variant lives in
{module -checked}`TauCeti.AlgebraicTopology.DoldKan.MooreHomotopy`.

## Main definitions and results

* {forward (full := CategoryTheory.SimplicialObject.Homotopy.ofAlternatingFaceMapComplexHomotopy)}`SimplicialObject.Homotopy.ofAlternatingFaceMapComplexHomotopy`,
  {forward (full := CategoryTheory.SimplicialObject.Homotopy.ofNHomotopy)}`ofNHomotopy`: lifting
  chain homotopies to simplicial homotopies.
* {forward (full := CategoryTheory.SimplicialObject.nonempty_homotopy_iff_alternatingFaceMapComplex)}`SimplicialObject.nonempty_homotopy_iff_alternatingFaceMapComplex`,
  {forward (full := CategoryTheory.SimplicialObject.nonempty_homotopy_iff_N)}`nonempty_homotopy_iff_N`:
  Dold–Puppe, Satz 3.31.
* {forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv.toNHomotopyEquiv)}`SimplicialObject.HomotopyEquiv.toNHomotopyEquiv`,
  {forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv.ofAlternatingFaceMapComplexHomotopyEquiv)}`SimplicialObject.HomotopyEquiv.ofAlternatingFaceMapComplexHomotopyEquiv`,
  {forward (full := CategoryTheory.SimplicialObject.homotopyEquivalences_alternatingFaceMapComplex_map_iff)}`SimplicialObject.homotopyEquivalences_alternatingFaceMapComplex_map_iff`:
  normalized-chain counterparts and lifting chain homotopy equivalences to simplicial homotopy
  equivalences.
* {forward (full := CategoryTheory.Idempotents.DoldKan.Γ.mapHomotopy)}`Idempotents.DoldKan.Γ.mapHomotopy`,
  {forward (full := CategoryTheory.Idempotents.DoldKan.Γ.mapHomotopyEquiv)}`Idempotents.DoldKan.Γ.mapHomotopyEquiv`:
  the inverse Dold–Kan functor $`\Gamma` preserves homotopies and homotopy equivalences.

## References

* A. Dold and D. Puppe, _Homologie nicht-additiver Funktoren. Anwendungen_, Ann. Inst. Fourier 11
  (1961), 201–312, §3.31.
* P. G. Goerss and J. F. Jardine, _Simplicial Homotopy Theory_, Chapter III, Corollary 2.16.
-/

public noncomputable section

universe v u

open CategoryTheory Limits Opposite SimplexCategory AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

namespace CategoryTheory.SimplicialObject

section CylinderChainMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]

/-- Degree-$`(i, j)` component of the null-homotopy correction for
{forward}`CategoryTheory.SimplicialObject.cylinderChainMap`: it equals {lean}`H.hom i j` on the
constant-$`1` summand $`\alpha(0) = 1` (i.e.
{forward_lean (ns := CategoryTheory.Idempotents.DoldKan.Γ)}`const ⦋i⦌ ⦋1⦌ 1`) and $`0` on all other
summands. -/
private def cylinderNullHomotopyTerm {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) (i j : ℕ) :
    ((alternatingFaceMapComplex C).obj ((cylinder C).obj X)).X i ⟶
      ((alternatingFaceMapComplex C).obj Y).X j :=
  cylinderDesc fun α ↦ if α.toOrderHom 0 = 1 then H.hom i j else 0

/-- Explicit chain map {lean}`K[(cylinder C).obj X] ⟶ K[Y]` associated to a chain homotopy
{lean}`H : Homotopy ((alternatingFaceMapComplex C).map f) ((alternatingFaceMapComplex C).map g)`,
defined as
$`K(\pi_X \gg f) - \operatorname{nullHomotopicMap}(\operatorname{cylinderNullHomotopyTerm}(H))`. Its
restrictions along {name}`cylinderι₀` and {name}`cylinderι₁` recover $`K(f)` and $`K(g)`. -/
private def cylinderChainMap {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (alternatingFaceMapComplex C).obj ((cylinder C).obj X) ⟶
      (alternatingFaceMapComplex C).obj Y :=
  (alternatingFaceMapComplex C).map ((cylinderπ C).app X ≫ f) -
    _root_.Homotopy.nullHomotopicMap (cylinderNullHomotopyTerm H)

@[reassoc]
private lemma alternatingFaceMapComplex_map_cylinderι₀_comp_cylinderChainMap
    {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : _root_.Homotopy
      ((alternatingFaceMapComplex C).map f) ((alternatingFaceMapComplex C).map g)) :
    (alternatingFaceMapComplex C).map ((cylinderι₀ C).app X) ≫ cylinderChainMap H =
      (alternatingFaceMapComplex C).map f := by
  have hcomp : (fun i j ↦ ((alternatingFaceMapComplex C).map ((cylinderι₀ C).app X)).f i ≫
      cylinderNullHomotopyTerm H i j) = 0 := by
    ext i j; simp [cylinderNullHomotopyTerm, SimplexCategory.const_apply]
  have hnull : (alternatingFaceMapComplex C).map ((cylinderι₀ C).app X) ≫
      _root_.Homotopy.nullHomotopicMap (cylinderNullHomotopyTerm H) = 0 := by
    rw [_root_.Homotopy.comp_nullHomotopicMap, hcomp]
    ext n; simp [_root_.Homotopy.nullHomotopicMap]
  rw [cylinderChainMap, Preadditive.comp_sub, hnull, sub_zero, ← Functor.map_comp,
    ← Category.assoc, ← NatTrans.comp_app, cylinderι₀_comp_cylinderπ, NatTrans.id_app,
    Category.id_comp]

@[reassoc]
private lemma alternatingFaceMapComplex_map_cylinderι₁_comp_cylinderChainMap
    {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : _root_.Homotopy
      ((alternatingFaceMapComplex C).map f) ((alternatingFaceMapComplex C).map g)) :
    (alternatingFaceMapComplex C).map ((cylinderι₁ C).app X) ≫ cylinderChainMap H =
      (alternatingFaceMapComplex C).map g := by
  have hnull : (alternatingFaceMapComplex C).map ((cylinderι₁ C).app X) ≫
      _root_.Homotopy.nullHomotopicMap (cylinderNullHomotopyTerm H) =
      _root_.Homotopy.nullHomotopicMap H.hom := by
    rw [_root_.Homotopy.comp_nullHomotopicMap]; congr 1; ext i j
    simp [cylinderNullHomotopyTerm, SimplexCategory.const_apply]
  rw [cylinderChainMap, Preadditive.comp_sub, hnull, ← Functor.map_comp, ← Category.assoc,
    ← NatTrans.comp_app, cylinderι₁_comp_cylinderπ, NatTrans.id_app, Category.id_comp,
    ← H.eq_sub_nullHomotopicMap]

end CylinderChainMap

section Pseudoabelian

open Idempotents.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
  [IsIdempotentComplete C]

namespace Homotopy

/-- In an idempotent-complete preadditive category with finite coproducts, any chain homotopy
between {lean}`(alternatingFaceMapComplex C).map f` and {lean}`(alternatingFaceMapComplex C).map g`
lifts to a combinatorial simplicial homotopy {lean}`Homotopy f g` (Dold–Puppe, Satz 3.31). -/
def ofAlternatingFaceMapComplexHomotopy {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) : Homotopy f g := by
  let Ψ : N.obj ((cylinder C).obj X) ⟶ N.obj Y :=
    inclusionN.app ((cylinder C).obj X) ≫ cylinderChainMap H ≫ PInftyToN.app Y
  let Φ : (cylinder C).obj X ⟶ Y := N.fullyFaithful.preimage Ψ
  have hΦ : N.map Φ = Ψ := N.fullyFaithful.map_preimage Ψ
  refine ofCylinderHom Φ ?_ ?_ <;>
    · apply N.fullyFaithful.map_injective
      rw [Functor.map_comp, hΦ]; dsimp [Ψ]; rw [inclusionN.naturality_assoc]
      first | rw [alternatingFaceMapComplex_map_cylinderι₀_comp_cylinderChainMap_assoc] |
        rw [alternatingFaceMapComplex_map_cylinderι₁_comp_cylinderChainMap_assoc]
      exact (N_map_eq_inclusionN_comp_PInftyToN _).symm

/-- A simplicial homotopy {lean}`Homotopy f g` induces a chain homotopy between {lean}`N.map f` and
{lean}`N.map g` for the pseudoabelian normalized chain functor {name}`Idempotents.DoldKan.N`. -/
def toNHomotopy {X Y : SimplicialObject C} {f g : X ⟶ Y} (h : Homotopy f g) :
    _root_.Homotopy (N.map f) (N.map g) :=
  h.toChainHomotopy.compLeftRightOfEq (inclusionN.app X) (PInftyToN.app Y)
    (N_map_eq_inclusionN_comp_PInftyToN f) (N_map_eq_inclusionN_comp_PInftyToN g)

/-- The components of {name}`Homotopy.toNHomotopy` are obtained by precomposing with
{name}`inclusionN` and postcomposing with {name}`PInftyToN`. -/
@[simp] lemma toNHomotopy_hom {X Y : SimplicialObject C} {f g : X ⟶ Y} (h : Homotopy f g)
    (p q : ℕ) : h.toNHomotopy.hom p q =
      (inclusionN.app X).f p ≫ h.toChainHomotopy.hom p q ≫ (PInftyToN.app Y).f q := by
  simp [toNHomotopy]

/-- Any chain homotopy between {lean}`N.map f` and {lean}`N.map g` lifts to a simplicial homotopy
{lean}`Homotopy f g`. -/
def ofNHomotopy {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : _root_.Homotopy (N.map f) (N.map g)) : Homotopy f g :=
  ofAlternatingFaceMapComplexHomotopy <| ((homotopyPInftyToId X).compRightId _).symm.trans <|
    (H.compLeftRightOfEq (PInftyToN.app X) (inclusionN.app Y)
      (PInfty_comp_alternatingFaceMapComplex_map_eq f)
      (PInfty_comp_alternatingFaceMapComplex_map_eq g)).trans
      ((homotopyPInftyToId X).compRightId _)

end Homotopy

/-- *Dold–Puppe, Satz 3.31* (alternating face map complex form): two morphisms
$`f, g : X \longrightarrow Y` of simplicial objects in an idempotent-complete preadditive category
with finite coproducts are simplicially homotopic if and only if their alternating face map complex
morphisms are chain homotopic. -/
theorem nonempty_homotopy_iff_alternatingFaceMapComplex {X Y : SimplicialObject C} (f g : X ⟶ Y) :
    Nonempty (Homotopy f g) ↔ Nonempty (_root_.Homotopy
      ((alternatingFaceMapComplex C).map f) ((alternatingFaceMapComplex C).map g)) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.toChainHomotopy⟩, fun ⟨H⟩ ↦ ⟨Homotopy.ofAlternatingFaceMapComplexHomotopy H⟩⟩

/-- *Dold–Puppe, Satz 3.31* (normalized chain complex form): two morphisms
$`f, g : X \longrightarrow Y` of simplicial objects in an idempotent-complete preadditive category
with finite coproducts are simplicially homotopic if and only if their normalized chain morphisms
{lean}`N.map f` and {lean}`N.map g` are chain homotopic. -/
theorem nonempty_homotopy_iff_N {X Y : SimplicialObject C} (f g : X ⟶ Y) :
    Nonempty (Homotopy f g) ↔ Nonempty (_root_.Homotopy (N.map f) (N.map g)) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.toNHomotopy⟩, fun ⟨H⟩ ↦ ⟨Homotopy.ofNHomotopy H⟩⟩

namespace HomotopyEquiv

/-- A combinatorial simplicial homotopy equivalence induces a chain homotopy equivalence on
pseudoabelian normalized chain complexes {name}`Idempotents.DoldKan.N`. -/
def toNHomotopyEquiv {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    _root_.HomotopyEquiv (N.obj X) (N.obj Y) where
  hom := N.map e.hom
  inv := N.map e.inv
  homotopyHomInvId := (_root_.Homotopy.ofEq (N.map_comp e.hom e.inv).symm).trans <|
    e.homotopyHomInvId.toNHomotopy.trans <| _root_.Homotopy.ofEq (N.map_id X)
  homotopyInvHomId := (_root_.Homotopy.ofEq (N.map_comp e.inv e.hom).symm).trans <|
    e.homotopyInvHomId.toNHomotopy.trans <| _root_.Homotopy.ofEq (N.map_id Y)

@[simp] lemma toNHomotopyEquiv_hom {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.toNHomotopyEquiv.hom = N.map e.hom := (rfl)

@[simp] lemma toNHomotopyEquiv_inv {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.toNHomotopyEquiv.inv = N.map e.inv := (rfl)

@[simp] lemma toNHomotopyEquiv_homotopyHomInvId_hom {X Y : SimplicialObject C}
    (e : HomotopyEquiv X Y) (p q : ℕ) :
    e.toNHomotopyEquiv.homotopyHomInvId.hom p q = (inclusionN.app X).f p ≫
      e.homotopyHomInvId.toChainHomotopy.hom p q ≫ (PInftyToN.app X).f q := by
  simp [toNHomotopyEquiv]

@[simp] lemma toNHomotopyEquiv_homotopyInvHomId_hom {X Y : SimplicialObject C}
    (e : HomotopyEquiv X Y) (p q : ℕ) :
    e.toNHomotopyEquiv.homotopyInvHomId.hom p q = (inclusionN.app Y).f p ≫
      e.homotopyInvHomId.toChainHomotopy.hom p q ≫ (PInftyToN.app Y).f q := by
  simp [toNHomotopyEquiv]

/-- A chain homotopy equivalence {lean}`e` between $`K[X]` and $`K[Y]` whose forward morphism is
$`K(f)` lifts to a simplicial homotopy equivalence {lean}`HomotopyEquiv X Y` with forward morphism
{lean}`f`. -/
def ofAlternatingFaceMapComplexHomotopyEquiv {X Y : SimplicialObject C} (f : X ⟶ Y)
    (e : _root_.HomotopyEquiv ((alternatingFaceMapComplex C).obj X)
      ((alternatingFaceMapComplex C).obj Y))
    (he : e.hom = (alternatingFaceMapComplex C).map f) : HomotopyEquiv X Y := by
  refine
    { hom := f, inv := N.fullyFaithful.preimage (inclusionN.app Y ≫ e.inv ≫ PInftyToN.app X)
      homotopyHomInvId := Homotopy.ofNHomotopy <|
        e.homotopyHomInvId.compLeftRightOfEq (inclusionN.app X) (PInftyToN.app X) ?_ ?_
      homotopyInvHomId := Homotopy.ofNHomotopy <|
        e.homotopyInvHomId.compLeftRightOfEq (inclusionN.app Y) (PInftyToN.app Y) ?_ ?_ }
  · rw [Functor.map_comp, N.fullyFaithful.map_preimage, inclusionN.naturality_assoc, ← he,
      Category.assoc]
  · rw [Category.id_comp, inclusionN_app_comp_PInftyToN_app, Functor.map_id]
  · rw [Functor.map_comp, N.fullyFaithful.map_preimage, Category.assoc, Category.assoc,
      ← PInftyToN.naturality, ← he, Category.assoc]
  · rw [Category.id_comp, inclusionN_app_comp_PInftyToN_app, Functor.map_id]

@[simp]
lemma ofAlternatingFaceMapComplexHomotopyEquiv_hom {X Y : SimplicialObject C} (f : X ⟶ Y)
    (e : _root_.HomotopyEquiv ((alternatingFaceMapComplex C).obj X)
      ((alternatingFaceMapComplex C).obj Y))
    (he : e.hom = (alternatingFaceMapComplex C).map f) :
    (ofAlternatingFaceMapComplexHomotopyEquiv f e he).hom = f := (rfl)

/-- The inverse morphism of {lean}`ofAlternatingFaceMapComplexHomotopyEquiv f e he` is the preimage
under {name}`N.fullyFaithful` of {lean}`inclusionN.app Y ≫ e.inv ≫ PInftyToN.app X`. -/
@[simp]
lemma ofAlternatingFaceMapComplexHomotopyEquiv_inv {X Y : SimplicialObject C} (f : X ⟶ Y)
    (e : _root_.HomotopyEquiv ((alternatingFaceMapComplex C).obj X)
      ((alternatingFaceMapComplex C).obj Y))
    (he : e.hom = (alternatingFaceMapComplex C).map f) :
    (ofAlternatingFaceMapComplexHomotopyEquiv f e he).inv =
      N.fullyFaithful.preimage (inclusionN.app Y ≫ e.inv ≫ PInftyToN.app X) := (rfl)

end HomotopyEquiv

/-- A morphism $`f : X \longrightarrow Y` of simplicial objects in an idempotent-complete
preadditive category with finite coproducts induces a chain homotopy equivalence on alternating face
map complexes if and only if {lean}`f` is the forward morphism of a simplicial homotopy equivalence.
-/
theorem homotopyEquivalences_alternatingFaceMapComplex_map_iff {X Y : SimplicialObject C}
    (f : X ⟶ Y) :
    HomologicalComplex.homotopyEquivalences C (.down ℕ) ((alternatingFaceMapComplex C).map f) ↔
      ∃ e : HomotopyEquiv X Y, e.hom = f :=
  ⟨fun ⟨e, he⟩ ↦ ⟨HomotopyEquiv.ofAlternatingFaceMapComplexHomotopyEquiv f e he, rfl⟩,
    fun ⟨e, h⟩ ↦ h ▸ by simpa using e.toChainHomotopyEquiv.homotopyEquivalences_hom⟩

end Pseudoabelian

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Idempotents.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
  [IsIdempotentComplete C]

/-- The inverse Dold–Kan functor {lean}`Γ : ChainComplex C ℕ ⥤ SimplicialObject C` carries chain
homotopies to combinatorial simplicial homotopies. -/
def Γ.mapHomotopy {K L : ChainComplex C ℕ} {φ ψ : K ⟶ L} (H : Homotopy φ ψ) :
    SimplicialObject.Homotopy (Γ.map φ) (Γ.map ψ) :=
  SimplicialObject.Homotopy.ofNHomotopy <| H.compLeftRightOfEq
    ((η (C := C)).hom.app K) ((η (C := C)).inv.app L)
    (NatIso.naturality_2 (η (C := C)) φ).symm (NatIso.naturality_2 (η (C := C)) ψ).symm

/-- Two chain maps $`\varphi, \psi : K \longrightarrow L` are chain homotopic if and only if
{lean}`Γ.map φ` and {lean}`Γ.map ψ` are simplicially homotopic. -/
theorem nonempty_homotopy_Γ_map_iff {K L : ChainComplex C ℕ} (φ ψ : K ⟶ L) :
    Nonempty (SimplicialObject.Homotopy (Γ.map φ) (Γ.map ψ)) ↔ Nonempty (Homotopy φ ψ) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.toNHomotopy.compLeftRightOfEq ((η (C := C)).inv.app K) ((η (C := C)).hom.app L)
      (NatIso.naturality_1 (η (C := C)) φ).symm (NatIso.naturality_1 (η (C := C)) ψ).symm⟩,
    fun ⟨H⟩ ↦ ⟨Γ.mapHomotopy H⟩⟩

/-- The inverse Dold–Kan functor {name}`Γ` carries chain homotopy equivalences to simplicial
homotopy equivalences. -/
def Γ.mapHomotopyEquiv {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    SimplicialObject.HomotopyEquiv (Γ.obj K) (Γ.obj L) where
  hom := Γ.map e.hom
  inv := Γ.map e.inv
  homotopyHomInvId :=
    ((Γ.mapHomotopy e.homotopyHomInvId).congrLeft (Γ.map_comp e.hom e.inv)).congrRight (Γ.map_id K)
  homotopyInvHomId :=
    ((Γ.mapHomotopy e.homotopyInvHomId).congrLeft (Γ.map_comp e.inv e.hom)).congrRight (Γ.map_id L)

@[simp]
lemma Γ.mapHomotopyEquiv_hom {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    (Γ.mapHomotopyEquiv e).hom = Γ.map e.hom := (rfl)

@[simp]
lemma Γ.mapHomotopyEquiv_inv {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    (Γ.mapHomotopyEquiv e).inv = Γ.map e.inv := (rfl)

@[simp]
lemma Γ.mapHomotopyEquiv_homotopyHomInvId_h {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L)
    {n : ℕ} (i : Fin (n + 1)) :
    (Γ.mapHomotopyEquiv e).homotopyHomInvId.h i = (Γ.mapHomotopy e.homotopyHomInvId).h i := by
  simp [Γ.mapHomotopyEquiv]

@[simp]
lemma Γ.mapHomotopyEquiv_homotopyInvHomId_h {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L)
    {n : ℕ} (i : Fin (n + 1)) :
    (Γ.mapHomotopyEquiv e).homotopyInvHomId.h i = (Γ.mapHomotopy e.homotopyInvHomId).h i := by
  simp [Γ.mapHomotopyEquiv]

end CategoryTheory.Idempotents.DoldKan
