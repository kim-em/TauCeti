/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak homotopy equivalences realize to homotopy equivalences

A map $`f : X \longrightarrow Y` of simplicial sets is a weak homotopy equivalence in the sense of
{name}`SSet.IsWeakHomotopyEquivalence` when it induces a bijection on homotopy classes of maps into
every Kan complex. We show that its geometric realization $`|f| : |X| \longrightarrow |Y|` is then a
homotopy equivalence ({forward}`SSet.IsWeakHomotopyEquivalence.toTopHomotopyEquiv`). Hence $`f` is a
weak equivalence of the Kan–Quillen model structure, whose weak equivalences are the maps with
weakly homotopy equivalent realizations
({forward}`SSet.modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence`).

The test objects are the singular simplicial sets $`\operatorname{Sing} T` of spaces, which are Kan
complexes. Maps $`X \longrightarrow \operatorname{Sing} T` are homotopic exactly when their adjoints
$`|X| \longrightarrow T` are ({name}`SSet.nonempty_homotopy_iff_homotopic_homEquiv_symm`), so $`f`
induces a bijection between the homotopy classes of maps $`|Y| \longrightarrow T` and
$`|X| \longrightarrow T`, for every space $`T`. Taking $`T = |X|`, the identity of $`|X|` is
homotopic to $`g \circ |f|` for some $`g : |Y| \longrightarrow |X|`. Taking $`T = |Y|`, the maps
$`|f| \circ g` and the identity of $`|Y|` become homotopic after composing with $`|f|`, hence are
homotopic.

The intermediate construction {name}`SSet.toTopHomotopyEquivOfHomotopyUnit` uses only the chosen map
into the singular complex and the two homotopies to the adjunction units.

Anodyne extensions are monomorphisms and weak homotopy equivalences
({name}`SSet.anodyneExtensions.isWeakHomotopyEquivalence`), so they are trivial cofibrations of the
Kan–Quillen model structure
({forward}`SSet.modelCategoryQuillen.anodyneExtensions_le_trivialCofibrations`). The converse
inclusion, that every trivial cofibration is anodyne, is not proved here.

## References

* P. G. Goerss and J. F. Jardine, _Simplicial homotopy theory_, Progress in Mathematics 174,
  Birkhäuser, 1999, Sections I.4 and I.11.
* J. Lurie, _Kerodon_, Definition 3.1.7.12 (Tag 00UA).
-/

public section

open CategoryTheory HomotopicalAlgebra Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}}

namespace IsWeakHomotopyEquivalence

variable (f : X ⟶ Y) [IsWeakHomotopyEquivalence f]

/-- If $`f : X \longrightarrow Y` is a weak homotopy equivalence, the unit
$`X \longrightarrow \operatorname{Sing} |X|` of the realization–singular adjunction is homotopic to
the composite of {lean}`f` with a map $`Y \longrightarrow \operatorname{Sing} |X|`. -/
private lemma exists_homotopy_unit :
    ∃ h : Y ⟶ TopCat.toSSet.obj |X|, Nonempty (Homotopy (f ≫ h) (sSetTopAdj.unit.app X)) :=
  exists_homotopy f _

/-- The realization of a weak homotopy equivalence $`f : X \longrightarrow Y` is a homotopy
equivalence. Its homotopy inverse $`|Y| \longrightarrow |X|` is adjoint to a map
$`h : Y \longrightarrow \operatorname{Sing} |X|` such that $`f \gg h` is homotopic to the unit
$`X \longrightarrow \operatorname{Sing} |X|` of the realization–singular adjunction.
-/
noncomputable def toTopHomotopyEquiv : ContinuousMap.HomotopyEquiv |X| |Y| :=
  toTopHomotopyEquivOfHomotopyUnit f (exists_homotopy_unit f).choose
    (exists_homotopy_unit f).choose_spec (by
      apply nonempty_homotopy f
      obtain ⟨H⟩ := (exists_homotopy_unit f).choose_spec
      have H' := H.postcomp (TopCat.toSSet.map (toTop.map f))
      rw [Category.assoc, sSetTopAdj.unit_naturality] at H'
      exact ⟨H'⟩)

/-- The realization of a weak homotopy equivalence {lean}`f` is a homotopy equivalence with
underlying map $`|f|`. -/
@[simp]
lemma toTopHomotopyEquiv_toFun : (toTopHomotopyEquiv f).toFun = (toTop.map f).hom := by
  simp only [toTopHomotopyEquiv, toTopHomotopyEquivOfHomotopyUnit_toFun]

end IsWeakHomotopyEquivalence

namespace modelCategoryQuillen

/-- A weak homotopy equivalence, tested against Kan complexes, is a weak equivalence of the
Kan–Quillen model structure: its realization is a weak homotopy equivalence. -/
theorem weakEquivalence_of_isWeakHomotopyEquivalence (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] :
    WeakEquivalence f := by
  apply (weakEquivalence_iff f).2
  simpa only [IsWeakHomotopyEquivalence.toTopHomotopyEquiv_toFun] using
    (IsWeakHomotopyEquivalence.toTopHomotopyEquiv f).isWeakHomotopyEquivalence

/-- An anodyne extension is a weak equivalence of the Kan–Quillen model structure. -/
theorem weakEquivalence_of_anodyneExtensions {i : X ⟶ Y} (hi : anodyneExtensions i) :
    WeakEquivalence i :=
  have := anodyneExtensions.isWeakHomotopyEquivalence hi
  weakEquivalence_of_isWeakHomotopyEquivalence i

/-- Anodyne extensions are trivial cofibrations of the Kan–Quillen model structure. -/
theorem anodyneExtensions_le_trivialCofibrations :
    anodyneExtensions.{u} ≤ trivialCofibrations SSet.{u} := fun _ _ i hi ↦
  have := weakEquivalence_of_anodyneExtensions hi
  ⟨anodyneExtensions_le_monomorphisms i hi, mem_weakEquivalences i⟩

end modelCategoryQuillen

end SSet
