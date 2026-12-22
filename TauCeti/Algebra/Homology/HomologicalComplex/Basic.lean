/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Images

import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.Opposite
import TauCeti.Algebra.Homology.Opposite
import TauCeti.CategoryTheory.Abelian.Images
import scripts.DocRoles

set_option doc.verso true

/-!
# Additional API for homological complexes

This file records additivity of the cycles functor and of opcycles maps
({forward}`HomologicalComplex.opcyclesMap_add`), that components and homology maps of a finite sum
of morphisms of complexes are the sums of those of the summands
({forward}`HomologicalComplex.sum_f`, {forward}`HomologicalComplex.homologyMap_sum`), that a cocycle
pulls back to a cocycle along a morphism of complexes
({forward}`HomologicalComplex.d_comp_f_comp_eq_zero`), degreewise recursion for powers of a complex
endomorphism, that the components of an isomorphism of complexes are mutually inverse in each degree
({forward}`HomologicalComplex.hom_inv_id_f`, {forward}`HomologicalComplex.inv_hom_id_f`), vanishing
of the abelian image of a differential between unrelated degrees
({forward}`HomologicalComplex.isZero_abelianImage_d_of_not_rel`), and the existence of coproducts of
complexes, computed degreewise. It also records the basic properties of the maps
$`\operatorname{toCycles}(K, i, j) : K_i \longrightarrow Z_j` induced by the differentials: they
kill the cycles in degree $`i`, commute with morphisms of complexes, vanish after a morphism from a
complex concentrated in degree $`i`, and are epimorphisms in degrees where the complex is exact;
consequently, a morphism of complexes which is an epimorphism in degree $`i` induces an epimorphism
on cycles in degree $`j` when its target is exact at $`j`
({forward}`HomologicalComplex.epi_cyclesMap_of_exactAt`). In a degree with no nonzero differential
into it, the identification of the homology with the cycles is natural
({forward}`HomologicalComplex.isoHomologyπ_inv_naturality`). A morphism out of $`K_j` killing the
boundaries from degree {name}`ComplexShape.prev` of $`c` at $`j` descends to the homology in degree
$`j` ({forward}`HomologicalComplex.descHomology`,
{forward}`HomologicalComplex.homologyπ_descHomology`). The sequence
$`Z_i \longrightarrow K_i \longrightarrow Z_j` of cycles is exact when $`j` is
{name}`ComplexShape.next` of $`c` at $`i` ({forward}`HomologicalComplex.cyclesShortComplex_exact`).
For adjacent degrees $`i` and $`j`, the cycles of a complex exact in degree $`j` fit into a short
exact sequence $`0 \longrightarrow Z_i \longrightarrow K_i \longrightarrow Z_j \longrightarrow 0`
({forward}`HomologicalComplex.cyclesShortComplex_shortExact`, written out as
{forward}`HomologicalComplex.shortExact_mk_iCycles_toCycles`), which stays short exact when its
outer terms are replaced by isomorphic objects
({forward}`HomologicalComplex.cyclesShortComplex_shortExact_of_iso`), and whose second map
$`K_i \longrightarrow Z_j` is an isomorphism when $`Z_i` vanishes
({forward}`HomologicalComplex.isIso_toCycles_of_isZero_cycles`); in particular
$`K^0 \longrightarrow Z^1` is an isomorphism for a cochain complex exact in degrees $`0` and $`1`
({forward}`CochainComplex.isIso_toCycles_zero_of_exactAt`). A morphism of nonnegative cochain
complexes that is an isomorphism on zero cochains and a monomorphism on one-cochains induces an
isomorphism on zero cohomology ({forward}`CochainComplex.isIso_homologyMap_zero_of_mono`). Likewise
a monomorphism onto the kernel of the differential $`K_i \longrightarrow K_j` gives a short exact
sequence $`0 \longrightarrow A \longrightarrow K_i \longrightarrow Z_j \longrightarrow 0`
({forward}`HomologicalComplex.shortExact_toCycles`). A morphism of complexes vanishing in some
degree induces zero on homology there
({forward}`HomologicalComplex.homologyMap_eq_zero_of_f_eq_zero`), and two morphisms of complexes
agreeing on the cycles in some degree induce the same map on homology there
({forward}`HomologicalComplex.homologyMap_eq_of_iCycles_comp`). The map
{name}`HomologicalComplex.opcyclesToCycles` of $`K` at $`i` and $`j` from the opcycles in degree
$`i` to the cycles in degree $`j` vanishes with the differential {name}`HomologicalComplex.d` of
$`K` from $`i` to $`j` ({forward}`HomologicalComplex.opcyclesToCycles_eq_zero_of_d_eq_zero`).
Constructing the bundled cycle sequence requires homology only in the two selected degrees. The
exactness results additionally require homology of the cycle sequence itself. Dually, the map
{name}`HomologicalComplex.fromOpcycles` of $`K` at $`i` and $`j` from the opcycles in degree $`i` to
$`K_j` is killed by the projection onto the opcycles in degree $`j`
({forward}`HomologicalComplex.fromOpcycles_pOpcycles`), and when {name}`ComplexShape.Rel` holds for
$`c`, $`i` and $`j`, that is, when the complex shape permits a differential from $`i` to $`j`, and
$`K` is exact in degree $`i`, the sequence
$`0 \longrightarrow \operatorname{opcycles}(K, i) \longrightarrow K_j \longrightarrow \operatorname{opcycles}(K, j) \longrightarrow 0`
is short exact ({forward}`HomologicalComplex.shortExact_mk_fromOpcycles_pOpcycles`). In a balanced
preadditive category with homology, for instance an abelian category, the map from the opcycles in
degree $`i` to the cycles in degree $`j` is an isomorphism when the complex is exact in both degrees
({forward}`HomologicalComplex.isIso_opcyclesToCycles`). For chain complexes indexed by the natural
numbers, the identification of zero chains with cycles is natural
({forward}`ChainComplex.cycles₀Iso_inv_naturality`), and so is the passage from zero chains to
zeroth homology ({forward}`ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap`); the
class of a zero cycle is its image in the opcycles
({forward}`ChainComplex.homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv`). Their
homology in degree zero is the cokernel of the first differential
({forward}`ChainComplex.homologyZeroIsoCokernel`). The isomorphisms
{name}`HomologicalComplex.homologyIsoSc'` are natural
({forward}`HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom`), and exactness in a degree is
the vanishing of the homology of the short complex {name}`HomologicalComplex.sc'` there
({forward}`HomologicalComplex.exactAt_iff_isZero_homology_sc'`), so that a morphism of complexes
which is an isomorphism in the degrees around $`j` identifies exactness at $`j` of its source and
target ({forward}`HomologicalComplex.exactAt_iff_of_isIso_f`). Homology of complexes commutes with a
functor preserving zero morphisms and homology
({forward}`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`), the complex-level
form of Mathlib's {name}`CategoryTheory.ShortComplex.homologyFunctorIso`, and natural in the functor
({forward}`CategoryTheory.NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`).
Stated for the mapped complex, whose short complex in degree $`i` is the image under
{name}`CategoryTheory.ShortComplex.map` along $`F` of {name}`HomologicalComplex.sc` of $`K` at $`i`
only up to unfolding, it carries the class map of the mapped complex to the image of the class map
({forward}`CategoryTheory.Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`,
{forward}`CategoryTheory.Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`),
and {name (full := CategoryTheory.ShortComplex.mapCyclesIso)}`ShortComplex.mapCyclesIso` carries the
image of the inclusion of cycles to the inclusion of cycles of the mapped complex
({forward}`CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles`,
{forward}`CategoryTheory.Functor.mapCyclesIso_inv_comp_iCycles`); so a morphism from a complex
mapped along $`F` to one mapped along another such functor acts on cycles as on chains
({forward}`CategoryTheory.Functor.mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles`).
Exactness of a mapped complex in degree $`i` reduces to exactness of the mapped short complex the
image under {name}`CategoryTheory.ShortComplex.map` along $`F` of {name}`HomologicalComplex.sc` of
$`K` at $`i` ({forward}`CategoryTheory.Functor.mapHomologicalComplex_obj_exactAt_iff`). A functor
preserving zero morphisms and the left homology of the relevant short complexes, whose images have
homology, sends an augmented cochain complex
$`F \longrightarrow K^0 \longrightarrow K^1 \longrightarrow \cdots`, exact at $`K^0` and in positive
degrees, to one with the same properties ({forward}`CochainComplex.map_augmentation_comp_d`,
{forward}`CochainComplex.map_augmentation_exact` and {forward}`CochainComplex.map_exactAt_succ`).
Every morphism between acyclic complexes is a quasi-isomorphism
({forward}`HomologicalComplex.quasiIso_of_acyclic`). A morphism of complexes that is an epimorphism
in degree {name}`ComplexShape.prev` of $`c` at $`i`, an isomorphism in degree $`i` and a
monomorphism in degree {name}`ComplexShape.next` of $`c` at $`i` is a quasi-isomorphism in degree
$`i` ({forward}`HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono`).

The native functorial cycles comparisons commute with cycle inclusions and homology projections.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c} {s : K ⟶ K}

/-- A chain map of complexes in a concrete category with zero morphisms commutes with the
differentials, on elements. -/
theorem Hom.comm_apply {FC : C → C → Type*} {CC : C → Type w}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j : ι) (x : ToType (K.X i)) :
    L.d i j (φ.f i x) = φ.f j (K.d i j x) := by
  rw [← ConcreteCategory.comp_apply, φ.comm, ConcreteCategory.comp_apply]

/-- A cocycle pulls back to a cocycle along a chain map: if $`\varphi \circ \partial = 0`, then
$`\varphi \circ f \circ \partial = 0`. -/
lemma d_comp_f_comp_eq_zero {K L : HomologicalComplex C c} (f : K ⟶ L) {M : C} {i j : ι}
    {φ : L.X j ⟶ M} (hφ : L.d i j ≫ φ = 0) : K.d i j ≫ f.f j ≫ φ = 0 := by
  rw [← f.comm_assoc, hφ, comp_zero]

/-- Degreewise recursion for the powers of a chain endomorphism. -/
lemma pow_f_succ (m : ℕ) (i : ι) :
    (End.of s ^ (m + 1)).asHom.f i = (End.of s ^ m).asHom.f i ≫ s.f i := by
  rw [pow_succ', End.mul_asHom, comp_f]

/-- The components in one degree of the hom and the inverse of an isomorphism of complexes
compose to the identity. -/
@[reassoc (attr := simp)]
lemma hom_inv_id_f {K L : HomologicalComplex C c} (e : K ≅ L) (i : ι) :
    e.hom.f i ≫ e.inv.f i = 𝟙 _ := by
  rw [← comp_f, e.hom_inv_id, id_f]

/-- The components in one degree of the inverse and the hom of an isomorphism of complexes
compose to the identity. -/
@[reassoc (attr := simp)]
lemma inv_hom_id_f {K L : HomologicalComplex C c} (e : K ≅ L) (i : ι) :
    e.inv.f i ≫ e.hom.f i = 𝟙 _ := by
  rw [← comp_f, e.inv_hom_id, id_f]

/-- Homological complexes have the coproducts that the underlying category has. They are
computed degreewise. -/
instance hasCoproducts [HasCoproducts.{w} C] : HasCoproducts.{w} (HomologicalComplex C c) :=
  .mk fun _ ↦ inferInstance

/-! ## The maps onto the cycles -/

section Cycles

variable (K) {L : HomologicalComplex C c}

/-- The map from the cycles in degree {lean}`i` to the cycles in degree {lean}`j` induced by the
differential vanishes. -/
@[reassoc]
lemma iCycles_toCycles (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.iCycles i ≫ K.toCycles i j = 0 := by
  rw [← cancel_mono (K.iCycles j), Category.assoc, toCycles_i, iCycles_d, zero_comp]

/-- The kernel of the corestricted differential $`K_i \longrightarrow Z_j` is the cycles in degree
{lean}`i`, when {lean}`j` is the next degree. -/
noncomputable def kernelToCyclesIso (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [HasKernel (K.toCycles i j)] (hij : c.next i = j) :
    kernel (K.toCycles i j) ≅ K.cycles i :=
  (kernelIsKernel _).conePointUniqueUpToIso
    (isKernelOfComp (K.iCycles j) (K.d i j) (K.cyclesIsKernel i j hij)
      (K.iCycles_toCycles i j) (K.toCycles_i i j))

/-- The identification of the kernel of the corestricted differential with cycles respects the
inclusion into the term of the complex. -/
@[reassoc (attr := simp)]
lemma kernelToCyclesIso_hom_iCycles (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [HasKernel (K.toCycles i j)] (hij : c.next i = j) :
    (K.kernelToCyclesIso i j hij).hom ≫ K.iCycles i = kernel.ι (K.toCycles i j) := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The map from the opcycles in degree {lean}`i` to {lean}`K.X j`, followed by the projection onto
the opcycles in degree {lean}`j`, vanishes. -/
@[reassoc (attr := simp)]
lemma fromOpcycles_pOpcycles (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.fromOpcycles i j ≫ K.pOpcycles j = 0 := by
  rw [← cancel_epi (K.pOpcycles i), K.p_fromOpcycles_assoc, K.d_pOpcycles, comp_zero]

/-- The short complex $`Z_i(K) \longrightarrow K_i \longrightarrow Z_j(K)` cut out of a homological
complex. Its second map is the differential with codomain restricted to the cycles in degree
{lean}`j`. -/
noncomputable def cyclesShortComplex (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j)

/-- The cycle sequence is formed by the inclusion of cycles and the corestricted differential. -/
lemma cyclesShortComplex_def (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.cyclesShortComplex i j =
      ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j) := (rfl)

@[simp]
lemma cyclesShortComplex_X₁ (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).X₁ = K.cycles i := (rfl)

@[simp]
lemma cyclesShortComplex_X₂ (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).X₂ = K.X i := (rfl)

@[simp]
lemma cyclesShortComplex_X₃ (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).X₃ = K.cycles j := (rfl)

/-- The first map of the cycle sequence is the inclusion of cycles, transported along the
object equalities {name}`cyclesShortComplex_X₁` and {name}`cyclesShortComplex_X₂`. -/
@[simp]
lemma cyclesShortComplex_f (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).f = eqToHom (K.cyclesShortComplex_X₁ i j) ≫ K.iCycles i ≫
      eqToHom (K.cyclesShortComplex_X₂ i j).symm :=
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- The second map of the cycle sequence is the corestricted differential, transported along the
object equalities {name}`cyclesShortComplex_X₂` and {name}`cyclesShortComplex_X₃`. -/
@[simp]
lemma cyclesShortComplex_g (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).g = eqToHom (K.cyclesShortComplex_X₂ i j) ≫ K.toCycles i j ≫
      eqToHom (K.cyclesShortComplex_X₃ i j).symm :=
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- A morphism out of {lean}`K.X j` that kills the boundaries from degree {lean}`i = c.prev j`
descends to the homology in degree {lean}`j`. This is the analogue for complexes of
{name}`ShortComplex.descHomology`. -/
noncomputable def descHomology {M : C} {j : ι} [K.HasHomology j] (f : K.X j ⟶ M) (i : ι)
    (hi : c.prev j = i) (hf : K.d i j ≫ f = 0) : K.homology j ⟶ M :=
  K.homologyι j ≫ K.descOpcycles f i hi hf

/-- The morphism induced on homology by {lean}`f` sends the class of a cycle to its image under
{lean}`f`. -/
@[reassoc (attr := simp)]
lemma homologyπ_descHomology {M : C} {j : ι} [K.HasHomology j] (f : K.X j ⟶ M) (i : ι)
    (hi : c.prev j = i) (hf : K.d i j ≫ f = 0) :
    K.homologyπ j ≫ K.descHomology f i hi hf = K.iCycles j ≫ f := by
  simp [descHomology]

variable {K}

/-- The maps onto the cycles induced by the differentials commute with morphisms of complexes. -/
@[reassoc]
lemma toCycles_cyclesMap (φ : K ⟶ L) (i j : ι) [K.HasHomology j] [L.HasHomology j] :
    K.toCycles i j ≫ cyclesMap φ j = φ.f i ≫ L.toCycles i j :=
  (cancel_mono (L.iCycles j)).1 <| by simp

/-- In a degree {lean}`j` with no nonzero differential into it, the identifications
{lean}`K.isoHomologyπ i j` of the homology with the cycles commute with the maps induced by a
morphism of complexes. -/
@[reassoc]
lemma isoHomologyπ_inv_naturality (φ : K ⟶ L) (i j : ι) (hi : c.prev j = i) (hK : K.d i j = 0)
    (hL : L.d i j = 0) [K.HasHomology j] [L.HasHomology j] :
    homologyMap φ j ≫ (L.isoHomologyπ i j hi hL).inv =
      (K.isoHomologyπ i j hi hK).inv ≫ cyclesMap φ j := by
  rw [← cancel_epi (K.isoHomologyπ i j hi hK).hom]
  simp

variable [HasZeroObject C] [DecidableEq ι] {i : ι} {X : C}

/-- A morphism from a complex concentrated in degree {lean}`i` vanishes after the differential out
of degree {lean}`i`. -/
@[reassoc]
lemma single_f_d (g : (single C c i).obj X ⟶ L) (j : ι) : g.f i ≫ L.d i j = 0 := by
  rw [g.comm i j, single_obj_d, zero_comp]

/-- A morphism from a complex concentrated in degree {lean}`i` vanishes after the map onto the
cycles in degree {lean}`j`. -/
@[reassoc]
lemma single_f_toCycles (g : (single C c i).obj X ⟶ L) (j : ι) [L.HasHomology j] :
    g.f i ≫ L.toCycles i j = 0 := by
  rw [← cancel_mono (L.iCycles j), Category.assoc, toCycles_i, single_f_d, zero_comp]

end Cycles

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c}

variable (K) in
/-- The sequence $`Z_i \longrightarrow K_i \longrightarrow Z_j` of the cycles of a complex {lean}`K`
is exact when {lean}`j` is the degree following {lean}`i`: the cycles in degree {lean}`i` are the
kernel of the differential. -/
lemma cyclesShortComplex_exact (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [hH : (K.cyclesShortComplex i j).HasHomology] (hij : c.next i = j) :
    (K.cyclesShortComplex i j).Exact := by
  rw [cyclesShortComplex_def] at hH ⊢
  let S := ShortComplex.mk _ _ (K.iCycles_toCycles i j)
  have hS := isKernelOfComp (K.iCycles j) (K.d i j) (K.cyclesIsKernel i j hij)
    (K.iCycles_toCycles i j) (K.toCycles_i i j)
  rw [S.exact_iff_iCycles_pOpcycles_zero]
  have h : hS.lift (KernelFork.ofι S.iCycles S.iCycles_g) ≫ S.f = S.iCycles :=
    Fork.IsLimit.lift_ι _
  rw [← h, Category.assoc, S.f_pOpcycles, comp_zero]

/-- A morphism killed by the differential $`K_i \longrightarrow K_j` is killed by its corestriction
to the cycles in degree {lean}`j`. -/
lemma comp_toCycles_eq_zero {A : C} {i : ι} (j : ι) [K.HasHomology j] (a : A ⟶ K.X i)
    (ha : a ≫ K.d i j = 0) : a ≫ K.toCycles i j = 0 := by
  rw [← cancel_mono (K.iCycles j), Category.assoc, K.toCycles_i, ha, zero_comp]

/-- The corestriction $`K_i \longrightarrow Z_j` of the differential has the same kernel as the
differential $`K_i \longrightarrow K_j`: if $`A \longrightarrow K_i \longrightarrow K_j` is exact,
then so is $`A \longrightarrow K_i \longrightarrow Z_j`. -/
lemma exact_toCycles {A : C} {i : ι} (j : ι) [K.HasHomology j] (a : A ⟶ K.X i)
    (ha : a ≫ K.d i j = 0) (hex : (ShortComplex.mk a (K.d i j) ha).Exact) :
    (ShortComplex.mk a (K.toCycles i j) (comp_toCycles_eq_zero j a ha)).Exact :=
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk a (K.toCycles i j) (comp_toCycles_eq_zero j a ha))
    (S₂ := ShortComplex.mk a (K.d i j) ha)
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles j }).2 hex

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c}

/-- In a complex exact in degree {lean}`j`, the map onto the cycles in degree {lean}`j` from the
preceding degree is an epimorphism. -/
lemma epi_toCycles_of_exactAt {i j : ι} [K.HasHomology j]
    (h : K.ExactAt j) (hij : c.prev j = i) :
    Epi (K.toCycles i j) := by
  rw [exactAt_iff' _ i j (c.next j) hij rfl] at h
  have := h.hasHomology
  rw [← epi_comp_iff_of_isIso _ (K.cyclesIsoSc' i j (c.next j) hij rfl).hom,
    K.toCycles_cyclesIsoSc'_hom]
  exact h.epi_toCycles

/-- A morphism of complexes which is an epimorphism in degree {lean}`i = c.prev j` induces an
epimorphism on the cycles in degree {lean}`j` when its target is exact at {lean}`j`. -/
lemma epi_cyclesMap_of_exactAt {L : HomologicalComplex C c} (φ : K ⟶ L) {i j : ι}
    [K.HasHomology j] [L.HasHomology j] (hij : c.prev j = i) [Epi (φ.f i)] (hL : L.ExactAt j) :
    Epi (cyclesMap φ j) := by
  have := epi_toCycles_of_exactAt hL hij
  refine epi_of_epi_fac (f := K.toCycles i j) (h := φ.f i ≫ L.toCycles i j) ?_
  simp [← cancel_mono (L.iCycles j)]

/-- The cycle sequence $`Z_i(K) \longrightarrow K_i \longrightarrow Z_j(K)` is short exact when
{lean}`i` and {lean}`j` are adjacent and {lean}`K` is exact in degree {lean}`j`. -/
lemma cyclesShortComplex_shortExact (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [(K.cyclesShortComplex i j).HasHomology]
    (hij : c.Rel i j) (hK : K.ExactAt j) : (K.cyclesShortComplex i j).ShortExact := by
  have hE := K.cyclesShortComplex_exact i j (c.next_eq' hij)
  rw [cyclesShortComplex_def] at hE ⊢
  exact ShortComplex.ShortExact.mk' hE
    inferInstance (epi_toCycles_of_exactAt hK (c.prev_eq' hij))

/-- {name}`HomologicalComplex.cyclesShortComplex_shortExact` with the short complex written out as
{lean}`ShortComplex.mk (K.iCycles i) (K.toCycles i j) _`, so that its terms are the cycles and the
term of {lean}`K` themselves. -/
lemma shortExact_mk_iCycles_toCycles (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [(K.cyclesShortComplex i j).HasHomology] (hij : c.Rel i j) (hK : K.ExactAt j) :
    (ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j)).ShortExact := by
  have := K.cyclesShortComplex_shortExact i j hij hK
  rwa [cyclesShortComplex_def] at this

/-- Let {lean}`c.Rel i j`, that is, let the complex shape permit a differential from {lean}`i` to
{lean}`j`. If {lean}`K` is exact in degree {lean}`i`, its opcycles fit into a short exact sequence
$`0 \longrightarrow \operatorname{opcycles}(K, i) \longrightarrow K_j \longrightarrow \operatorname{opcycles}(K, j) \longrightarrow 0`.
This is the dual of {name}`HomologicalComplex.shortExact_mk_iCycles_toCycles`. -/
lemma shortExact_mk_fromOpcycles_pOpcycles (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [(ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j)
      (K.fromOpcycles_pOpcycles i j)).HasHomology] (hij : c.Rel i j) (hK : K.ExactAt i) :
    (ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j)
      (K.fromOpcycles_pOpcycles i j)).ShortExact := by
  let S := ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j) (K.fromOpcycles_pOpcycles i j)
  let e : S.op ≅ K.op.cyclesShortComplex j i :=
    ShortComplex.isoMk (K.cyclesOpIso j).symm (Iso.refl _) (K.cyclesOpIso i).symm
      ((K.cyclesOpIso_inv_op_iCycles j).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (K.fromOpcycles_op_cyclesOpIso_inv i j).symm)
  have := ShortComplex.hasHomology_of_iso e
  exact (ShortComplex.shortExact_of_iso e.symm
    (K.op.cyclesShortComplex_shortExact j i hij hK.op)).unop

/-- The map $`K_i \longrightarrow Z_j(K)` onto the cycles is an isomorphism when {lean}`i` and
{lean}`j` are adjacent, {lean}`K` is exact in degree {lean}`j` and the cycles of {lean}`K` in degree
{lean}`i` vanish. -/
lemma isIso_toCycles_of_isZero_cycles [Balanced C] {i j : ι} [K.HasHomology i] [K.HasHomology j]
    (hij : c.Rel i j) (hK : K.ExactAt j) (hZ : IsZero (K.cycles i)) :
    IsIso (K.toCycles i j) := by
  have := epi_toCycles_of_exactAt hK (c.prev_eq' hij)
  have := Preadditive.mono_of_isZero_kernel' _
    (isKernelOfComp (K.iCycles j) (K.d i j) (K.cyclesIsKernel i j (c.next_eq' hij))
      (K.iCycles_toCycles i j) (K.toCycles_i i j)) hZ
  exact isIso_of_mono_of_epi _

/-- The cycle sequence $`Z_i(K) \longrightarrow K_i \longrightarrow Z_j(K)`, with its outer terms
replaced along isomorphisms $`X \cong Z_i(K)` and $`Z_j(K) \cong Y`, is short exact when {lean}`i`
and {lean}`j` are adjacent and {lean}`K` is exact in degree {lean}`j`. -/
lemma cyclesShortComplex_shortExact_of_iso {i j : ι} [K.HasHomology i] [K.HasHomology j]
    [(K.cyclesShortComplex i j).HasHomology] (hij : c.Rel i j) (hK : K.ExactAt j) {X Y : C}
    (e : X ≅ K.cycles i) (e' : K.cycles j ≅ Y) :
    (ShortComplex.mk (e.hom ≫ K.iCycles i) (K.toCycles i j ≫ e'.hom)
      (by simp [iCycles_toCycles_assoc])).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk e.symm (Iso.refl (K.X i)) e') <|
    K.cyclesShortComplex_def i j ▸ K.cyclesShortComplex_shortExact i j hij hK

/-- A monomorphism $`A \longrightarrow K_i` onto the kernel of the differential
$`K_i \longrightarrow K_j` fits into a short exact sequence
$`0 \longrightarrow A \longrightarrow K_i \longrightarrow Z_j \longrightarrow 0` when {lean}`i`
precedes {lean}`j` and {lean}`K` is exact in degree {lean}`j`. -/
lemma shortExact_toCycles {A : C} {i j : ι} [K.HasHomology j] (a : A ⟶ K.X i) [Mono a]
    (ha : a ≫ K.d i j = 0) (hex : (ShortComplex.mk a (K.d i j) ha).Exact)
    (hij : c.prev j = i) (hK : K.ExactAt j) :
    (ShortComplex.mk a (K.toCycles i j) (comp_toCycles_eq_zero j a ha)).ShortExact :=
  have := epi_toCycles_of_exactAt hK hij
  { exact := exact_toCycles j a ha hex }

end HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C] (K : CochainComplex C ℕ)
  [K.HasHomology 0] [K.HasHomology 1]

/-- The map $`K^0 \longrightarrow Z^1(K)` onto the cycles in degree $`1` is an isomorphism when
{lean}`K` is exact in degrees $`0` and $`1`, since the cycles $`Z^0(K) \cong H^0(K)` then vanish. -/
lemma isIso_toCycles_zero_of_exactAt (h₀ : K.ExactAt 0) (h₁ : K.ExactAt 1) :
    IsIso (K.toCycles 0 1) :=
  K.isIso_toCycles_of_isZero_cycles (by simp) h₁
    (((K.exactAt_iff_isZero_homology 0).1 h₀).of_iso K.isoHomologyπ₀)

/-- A morphism of nonnegative cochain complexes that is an isomorphism in degree zero and a
monomorphism in degree one induces an isomorphism on zeroth cohomology. -/
lemma isIso_homologyMap_zero_of_mono {D : Type*} [Category* D] [HasZeroMorphisms D]
    {K L : CochainComplex D ℕ} (f : K ⟶ L) [K.HasHomology 0] [L.HasHomology 0] [IsIso (f.f 0)]
    [Mono (f.f 1)] :
    IsIso (HomologicalComplex.homologyMap f 0) := by
  -- Complex homology is defined as homology of the three-term short complex at this degree.
  change IsIso (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map f))
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
  · -- The first component is evaluated at `prev 0`, which is zero for the nonnegative shape.
    change Epi (f.f ((ComplexShape.up ℕ).prev 0))
    have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
      (ComplexShape.up ℕ).prev_eq_self' 0 (by simp)
    rw [hp]
    infer_instance
  · -- The middle short-complex component is the map on zero cochains by definition.
    change IsIso (f.f 0)
    infer_instance
  · -- The last component is evaluated at `next 0`, which is one for the nonnegative shape.
    change Mono (f.f ((ComplexShape.up ℕ).next 0))
    rw [CochainComplex.next]
    infer_instance

end CochainComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A morphism of complexes that vanishes in degree {lean}`i` induces zero on homology in degree
{lean}`i`. -/
lemma homologyMap_eq_zero_of_f_eq_zero (φ : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i]
    (h : φ.f i = 0) : homologyMap φ i = 0 := by
  have hc : cyclesMap φ i = 0 := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i, h, comp_zero, zero_comp]
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hc, zero_comp, comp_zero]

/-- Two morphisms of complexes that agree on the cycles in degree {lean}`i` induce the same map on
homology in degree {lean}`i`. -/
lemma homologyMap_eq_of_iCycles_comp {f g : K ⟶ L} {i : ι} [K.HasHomology i] [L.HasHomology i]
    (h : K.iCycles i ≫ f.f i = K.iCycles i ≫ g.f i) : homologyMap f i = homologyMap g i := by
  have hc : cyclesMap f i = cyclesMap g i := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i, cyclesMap_i, h]
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, homologyπ_naturality, hc]

/-- If the differential {lean}`K.d i j` vanishes, so does the map {lean}`K.opcyclesToCycles i j` it
induces from the opcycles in degree {lean}`i` to the cycles in degree {lean}`j`. -/
lemma opcyclesToCycles_eq_zero_of_d_eq_zero (K : HomologicalComplex C c) {i j : ι}
    [K.HasHomology i] [K.HasHomology j] (h : K.d i j = 0) : K.opcyclesToCycles i j = 0 := by
  rw [← cancel_epi (K.pOpcycles i), ← cancel_mono (K.iCycles j), Category.assoc,
    pOpcycles_opcyclesToCycles_iCycles, h, comp_zero, zero_comp]

/-- The abelian image of a differential between unrelated degrees is a zero object. -/
lemma isZero_abelianImage_d_of_not_rel (K : HomologicalComplex C c) {i j : ι}
    [HasCokernel (K.d i j)] [HasKernel (cokernel.π (K.d i j))]
    (h : ¬ c.Rel i j) : IsZero (Abelian.image (K.d i j)) :=
  TauCeti.Abelian.isZero_abelianImage_of_eq_zero (K.shape _ _ h)

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C] [Balanced C]
  {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- If a complex is exact in degrees {lean}`i` and {lean}`j`, with {lean}`c.Rel i j`, the map from
the opcycles in degree {lean}`i` to the cycles in degree {lean}`j` is an isomorphism, by the exact
sequence $`H^i \longrightarrow \operatorname{opcycles}^i \longrightarrow Z^j \longrightarrow H^j`.
-/
lemma isIso_opcyclesToCycles {i j : ι} (hij : c.Rel i j) (hi : K.ExactAt i) (hj : K.ExactAt j) :
    IsIso (K.opcyclesToCycles i j) := by
  have h := HomologySequence.composableArrows₃_exact K i j hij
  have : Mono (K.opcyclesToCycles i j) :=
    (h.exact 0).mono_g (hi.isZero_homology.eq_of_src _ _)
  have : Epi (K.opcyclesToCycles i j) :=
    (h.exact 1).epi_f (hj.isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- Taking cycles is additive on morphisms of complexes. -/
@[simp]
lemma cyclesMap_add (f g : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    cyclesMap (f + g) i = cyclesMap f i + cyclesMap g i := by
  apply (cancel_mono (L.iCycles i)).1
  simp only [Preadditive.add_comp, cyclesMap_i, add_f_apply, Preadditive.comp_add]

/-- Taking opcycles is additive on morphisms of complexes. -/
@[simp]
lemma opcyclesMap_add (f g : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    opcyclesMap (f + g) i = opcyclesMap f i + opcyclesMap g i := by
  simp [← cancel_epi (K.pOpcycles i)]

instance cyclesFunctor_additive [CategoryWithHomology C] (i : ι) :
    (cyclesFunctor C c i).Additive where
  map_add := by
    intro X Y f g
    -- `cyclesFunctor` is opaque, so expose its defining map before applying the map-level API.
    change cyclesMap (f + g) i = cyclesMap f i + cyclesMap g i
    exact cyclesMap_add f g i

/-- The components of a finite sum of morphisms of complexes are the sums of the components. -/
@[simp]
lemma sum_f {κ : Type*} (s : Finset κ) (φ : κ → (K ⟶ L)) (i : ι) :
    (∑ a ∈ s, φ a).f i = ∑ a ∈ s, (φ a).f i :=
  map_sum (Hom.fAddMonoidHom i) φ s

/-- Taking homology commutes with finite sums of morphisms of complexes. -/
@[simp]
lemma homologyMap_sum {κ : Type*} (s : Finset κ) (φ : κ → (K ⟶ L)) (i : ι) [K.HasHomology i]
    [L.HasHomology i] :
    homologyMap (∑ a ∈ s, φ a) i = ∑ a ∈ s, homologyMap (φ a) i :=
  map_sum (AddMonoidHom.mk' (fun ψ : K ⟶ L ↦ homologyMap ψ i) fun ψ ψ' ↦ homologyMap_add ψ ψ' i)
    φ s

section HomologyIsoSc'

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L) (i j k : ι)
  (hi : c.prev j = i) (hk : c.next j = k) [K.HasHomology j] [L.HasHomology j]
  [(K.sc' i j k).HasHomology] [(L.sc' i j k).HasHomology]

/-- The isomorphisms {name}`homologyIsoSc'` are natural (this is the naturality of Mathlib's
{name}`homologyFunctorIso'`, for complexes which only individually have homology). -/
@[reassoc]
lemma homologyMap_comp_homologyIsoSc'_hom :
    homologyMap f j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' C c i j k).map f) := by
  rw [homologyIsoSc', homologyIsoSc', ShortComplex.homologyMapIso_hom,
    ShortComplex.homologyMapIso_hom, homologyMap]
  -- the source of `homologyMap f j` is `K.homology j`, which is `(K.sc j).homology` only up to
  -- unfolding `HomologicalComplex.homology`, so the generic `homologyMap_comp` needs `erw`
  erw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  congr 1
  exact (natIsoSc' C c i j k hi hk).hom.naturality f

end HomologyIsoSc'

/-- A homological complex is exact at {lean}`j` exactly when the homology of its short complex at
{lean}`j`, with explicit neighbouring indices, is zero. -/
lemma exactAt_iff_isZero_homology_sc' {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} (L : HomologicalComplex C c) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k) [(L.sc' i j k).HasHomology] :
    L.ExactAt j ↔ IsZero (L.sc' i j k).homology :=
  (exactAt_iff' L i j k hi hk).trans (ShortComplex.exact_iff_isZero_homology _)

/-- A morphism of homological complexes which is an isomorphism in the degrees {lean}`i`, {lean}`j`
and {lean}`k`, where {lean}`i` and {lean}`k` are the degrees before and after {lean}`j`, identifies
exactness at {lean}`j` of its source and of its target. -/
lemma exactAt_iff_of_isIso_f {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) [IsIso (φ.f i)] [IsIso (φ.f j)] [IsIso (φ.f k)] :
    K.ExactAt j ↔ L.ExactAt j := by
  -- the components of the morphism of short complexes are `φ.f i`, `φ.f j` and `φ.f k`
  have : IsIso ((shortComplexFunctor' C c i j k).map φ).τ₁ := inferInstanceAs (IsIso (φ.f i))
  have : IsIso ((shortComplexFunctor' C c i j k).map φ).τ₂ := inferInstanceAs (IsIso (φ.f j))
  have : IsIso ((shortComplexFunctor' C c i j k).map φ).τ₃ := inferInstanceAs (IsIso (φ.f k))
  have : IsIso ((shortComplexFunctor' C c i j k).map φ) := ShortComplex.isIso_of_isIso _
  rw [exactAt_iff' K i j k hi hk, exactAt_iff' L i j k hi hk]
  exact ShortComplex.exact_iff_of_iso (asIso ((shortComplexFunctor' C c i j k).map φ))

end HomologicalComplex

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {K L : ChainComplex C ℕ} [K.HasHomology 0] [L.HasHomology 0]

/-- The identification of degree-zero chains with degree-zero cycles is natural. -/
@[reassoc]
lemma cycles₀Iso_inv_naturality (φ : K ⟶ L) :
    K.cycles₀Iso.inv ≫ HomologicalComplex.cyclesMap φ 0 =
      φ.f 0 ≫ L.cycles₀Iso.inv := by
  apply (cancel_mono (L.iCycles 0)).1
  simp

/-- The passage from degree-zero chains to degree-zero homology, through the identification of
the homology with the opcycles, is natural. -/
@[reassoc]
lemma pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap (φ : K ⟶ L) :
    K.pOpcycles 0 ≫ K.isoHomologyι₀.inv ≫ HomologicalComplex.homologyMap φ 0 =
      φ.f 0 ≫ L.pOpcycles 0 ≫ L.isoHomologyι₀.inv := by
  rw [ChainComplex.isoHomologyι₀_inv_naturality, HomologicalComplex.p_opcyclesMap_assoc]

variable (K) in
/-- The class of a degree-zero cycle is its image in the opcycles, read through the
identification of the homology in degree zero with the opcycles. -/
lemma homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv :
    K.homologyπ 0 = K.iCycles 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
  rw [← Category.assoc, ← HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.isoHomologyι_hom_inv_id, Category.comp_id]

variable (K) in
/-- The homology in degree zero of a chain complex indexed by $`\mathbb{N}` is the cokernel of its
first differential {lean}`K.d 1 0`. The hypothesis {lean}`K.HasHomology 1` is inherited from
Mathlib's {name}`HomologicalComplex.opcyclesIsCokernel`; it holds in any category with homology. -/
noncomputable def homologyZeroIsoCokernel [K.HasHomology 1] [HasCokernel (K.d 1 0)] :
    K.homology 0 ≅ cokernel (K.d 1 0) :=
  -- The comparison is stated with source `cokernelIsCokernel` rather than with target `cokernel`,
  -- whose cocone is the colimit cocone only up to unfolding.
  K.isoHomologyι₀ ≪≫
    ((cokernelIsCokernel (K.d 1 0)).coconePointUniqueUpToIso
      (K.opcyclesIsCokernel 1 0 (by simp))).symm

/-- Under {name}`ChainComplex.homologyZeroIsoCokernel`, the projection of the cycles onto the
homology in degree zero is the projection of the chains onto the cokernel of {lean}`K.d 1 0`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_homologyZeroIsoCokernel_hom [K.HasHomology 1] [HasCokernel (K.d 1 0)] :
    K.homologyπ 0 ≫ K.homologyZeroIsoCokernel.hom = K.iCycles 0 ≫ cokernel.π (K.d 1 0) := by
  simp only [homologyZeroIsoCokernel, Iso.trans_hom, HomologicalComplex.isoHomologyι_hom,
    HomologicalComplex.homology_π_ι_assoc]
  exact congrArg (K.iCycles 0 ≫ ·) ((cokernelIsCokernel (K.d 1 0)
    ).comp_coconePointUniqueUpToIso_inv (K.opcyclesIsCokernel 1 0 (by simp))
      WalkingParallelPair.one)

end ChainComplex

namespace HomologicalComplex

section HomologyTransport

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι} {L L' M M' : HomologicalComplex C c}

/-- A morphism transported along equalities of complexes induces the corresponding transport
of the homology map. -/
lemma homologyMap_comp_eqToHom (ψ : L ⟶ L') (hM : M = L) (hM' : M' = L')
    (τ : M ⟶ M') (hτ : τ = eqToHom hM ≫ ψ ≫ eqToHom hM'.symm) (q : ι) [L.HasHomology q]
    [L'.HasHomology q] [M.HasHomology q] [M'.HasHomology q] :
    homologyMap τ q ≫ eqToHom (show M'.homology q = L'.homology q by subst hM'; rfl) =
      eqToHom (show M.homology q = L.homology q by subst hM; rfl) ≫ homologyMap ψ q := by
  subst hM hM' hτ
  simp

end HomologyTransport

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- The differential $`\operatorname{dFrom}(i)` vanishes if and only if every differential leaving
{lean}`i` vanishes. -/
lemma dFrom_eq_zero_iff (K : HomologicalComplex C c) (i : ι) :
    K.dFrom i = 0 ↔ ∀ j : ι, K.d i j = 0 :=
  ⟨fun h j ↦ by
      by_cases hrel : c.Rel i j
      · obtain rfl := c.next_eq' hrel; exact h
      · exact K.shape i j hrel,
   fun h ↦ h (c.next i)⟩

/-- The differential $`\operatorname{dTo}(i)` vanishes if and only if every differential entering
{lean}`i` vanishes. -/
lemma dTo_eq_zero_iff (K : HomologicalComplex C c) (i : ι) :
    K.dTo i = 0 ↔ ∀ j : ι, K.d j i = 0 :=
  ⟨fun h j ↦ by
      by_cases hrel : c.Rel j i
      · obtain rfl := c.prev_eq' hrel; exact h
      · exact K.shape j i hrel,
   fun h ↦ h (c.prev i)⟩

/-- A morphism between acyclic homological complexes is a quasi-isomorphism. -/
lemma quasiIso_of_acyclic {K L : HomologicalComplex C c} (f : K ⟶ L) [∀ i, K.HasHomology i]
    [∀ i, L.HasHomology i] (hK : K.Acyclic) (hL : L.Acyclic) : QuasiIso f :=
  (quasiIso_iff f).2 fun i ↦ (quasiIsoAt_iff_exactAt f i (hK i)).2 (hL i)

/-- A functor preserving zero morphisms and the left homology of the short complex of a homological
complex in degree {lean}`i` preserves exactness of the complex in degree {lean}`i`, provided the
mapped complex has homology there. This is {name}`ShortComplex.Exact.map_of_preservesLeftHomologyOf`
stated for the mapped complex. -/
theorem ExactAt.map {D : Type*} [Category* D] [HasZeroMorphisms D]
    {K : HomologicalComplex C c} {i : ι} (hK : K.ExactAt i)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesLeftHomologyOf (K.sc i)]
    [((F.mapHomologicalComplex c).obj K).HasHomology i] :
    ((F.mapHomologicalComplex c).obj K).ExactAt i := by
  rw [exactAt_iff] at hK ⊢
  -- The short complex of the mapped complex is `(K.sc i).map F` up to unfolding.
  have : ((K.sc i).map F).HasHomology := ‹_›
  exact hK.map_of_preservesLeftHomologyOf F

/-- A functor preserving zero morphisms and the left homology of the short complexes of a
homological complex preserves acyclicity of the complex, provided the mapped complex has
homology. -/
theorem Acyclic.map {D : Type*} [Category* D] [HasZeroMorphisms D]
    {K : HomologicalComplex C c} (hK : K.Acyclic)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [∀ i, F.PreservesLeftHomologyOf (K.sc i)]
    [∀ i, ((F.mapHomologicalComplex c).obj K).HasHomology i] :
    ((F.mapHomologicalComplex c).obj K).Acyclic :=
  fun i ↦ (hK i).map F

end HomologicalComplex

namespace CategoryTheory.Functor

/-- A functor {lean}`F` preserving zero morphisms maps a homological complex {lean}`K` to one exact
in degree {lean}`i` if and only if the mapped short complex {lean}`(K.sc i).map F` is exact. -/
theorem mapHomologicalComplex_obj_exactAt_iff {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {c : ComplexShape ι} (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).ExactAt i ↔ ((K.sc i).map F).Exact :=
  Iff.rfl

section HomologyFunctorIso

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology] {ι : Type*} (c : ComplexShape ι)
  (i : ι)

/-- Homology of homological complexes commutes with a functor preserving homology. -/
noncomputable def mapHomologicalComplexCompHomologyFunctorIso :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor C c i ⋙ F :=
  -- the short complex of `F` applied to `K` in degree `i` is `F` applied to that of `K`
  isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C c i) (ShortComplex.homologyFunctorIso F)

@[simp]
lemma mapHomologicalComplexCompHomologyFunctorIso_hom_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K =
      ((K.sc i).mapHomologyIso F).hom :=
  (rfl)

@[simp]
lemma mapHomologicalComplexCompHomologyFunctorIso_inv_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K =
      ((K.sc i).mapHomologyIso F).inv :=
  (rfl)

/-- Under {name}`mapHomologicalComplexCompHomologyFunctorIso`, the class map of {lean}`F` applied to
{lean}`K` is {lean}`F` applied to the class map of {lean}`K`, up to the identification
{name}`ShortComplex.mapCyclesIso` of the cycles. This is
{name}`ShortComplex.homologyπ_comp_mapHomologyIso_hom` stated for the mapped complex, whose short
complex in degree {lean}`i` is {lean}`(K.sc i).map F` only up to unfolding, so that it can be
rewritten with directly. -/
@[reassoc, elementwise nosimp]
lemma homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    (K : HomologicalComplex C c) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K =
      ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.homologyπ i) :=
  (K.sc i).homologyπ_comp_mapHomologyIso_hom F

/-- The inverse of {name}`mapHomologicalComplexCompHomologyFunctorIso` sends {lean}`F` applied to
the class map of {lean}`K` to the class map of {lean}`F` applied to {lean}`K`, up to the
identification {name}`ShortComplex.mapCyclesIso` of the cycles. This is
{name}`ShortComplex.map_homologyπ_comp_mapHomologyIso_inv` stated for the mapped complex. -/
@[reassoc, elementwise nosimp]
lemma map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app
    (K : HomologicalComplex C c) :
    F.map (K.homologyπ i) ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K =
      ((K.sc i).mapCyclesIso F).inv ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i :=
  (K.sc i).map_homologyπ_comp_mapHomologyIso_inv F

end HomologyFunctorIso

section Cycles

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {ι : Type*} (c : ComplexShape ι) (i : ι)

/-- Under the identification {name}`ShortComplex.mapCyclesIso` of the cycles, {lean}`F` applied to
the inclusion of the cycles of {lean}`K` is the inclusion of the cycles of {lean}`F` applied to
{lean}`K`. This is {name}`ShortComplex.mapCyclesIso_hom_iCycles` stated for the mapped complex. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mapCyclesIso_hom_comp_map_iCycles (K : HomologicalComplex C c) [K.HasHomology i]
    [((F.mapHomologicalComplex c).obj K).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)] :
    ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

/-- The inverse form of {name}`mapCyclesIso_hom_comp_map_iCycles`: under the identification
{name}`ShortComplex.mapCyclesIso` of the cycles, the inclusion of the cycles of {lean}`F` applied to
{lean}`K` is {lean}`F` applied to the inclusion of the cycles of {lean}`K`. This is
{name}`ShortComplex.mapCyclesIso_inv_comp_iCycles` stated for the mapped complex. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mapCyclesIso_inv_comp_iCycles (K : HomologicalComplex C c) [K.HasHomology i]
    [((F.mapHomologicalComplex c).obj K).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)] :
    ((K.sc i).mapCyclesIso F).inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) :=
  (K.sc i).mapCyclesIso_inv_comp_iCycles F

variable {E : Type*} [Category* E] [HasZeroMorphisms E] (G : E ⥤ D) [G.PreservesZeroMorphisms]

/-- A morphism {lean}`Φ` from {lean}`F` applied to {lean}`K` to {lean}`G` applied to {lean}`L` acts
on cycles as it acts on the underlying chains: carried along the identifications
{name}`ShortComplex.mapCyclesIso` of the cycles, its map of cycles followed by {lean}`G` applied to
the inclusion of the cycles of {lean}`L` is {lean}`F` applied to the inclusion of the cycles of
{lean}`K` followed by {lean}`Φ`. -/
@[reassoc, elementwise nosimp]
lemma mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles
    (K : HomologicalComplex C c) (L : HomologicalComplex E c)
    (Φ : (F.mapHomologicalComplex c).obj K ⟶ (G.mapHomologicalComplex c).obj L)
    [K.HasHomology i] [L.HasHomology i] [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [((G.mapHomologicalComplex c).obj L).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)]
    [G.PreservesLeftHomologyOf (L.sc i)] :
    ((K.sc i).mapCyclesIso F).inv ≫ HomologicalComplex.cyclesMap Φ i ≫
        ((L.sc i).mapCyclesIso G).hom ≫ G.map (L.iCycles i) =
      F.map (K.iCycles i) ≫ Φ.f i := by
  rw [mapCyclesIso_hom_comp_map_iCycles, HomologicalComplex.cyclesMap_i,
    mapCyclesIso_inv_comp_iCycles_assoc]

end Cycles

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [G.PreservesZeroMorphisms] [G.PreservesHomology] {ι : Type*} (c : ComplexShape ι) (i : ι)

/-- {name}`Functor.mapHomologicalComplexCompHomologyFunctorIso` is natural in the functor: under it,
the component of $`\tau : F \longrightarrow G` at the homology of {lean}`K` is the map induced on
homology by {lean}`τ` applied to {lean}`K` degreewise. This is
{name}`ShortComplex.homologyMap_mapNatTrans` stated for complexes. -/
@[reassoc]
theorem app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    τ.app (K.homology i) ≫ (G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K =
      (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i := by
  rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app,
    Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app]
  -- The homology map of the complexes is that of the short complexes in degree `i`.
  exact ((Iso.inv_comp_eq _).2 ((K.sc i).homologyMap_mapNatTrans τ)).symm

end CategoryTheory.NatTrans

/-! ### Augmented cochain complexes under functors -/

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (G : C ⥤ D) [G.PreservesZeroMorphisms] {F : C} {K : CochainComplex C ℕ} {ι : F ⟶ K.X 0}

/-- A functor preserving zero morphisms keeps an augmentation $`\iota : F \longrightarrow K^0` with
$`\iota \gg d^0 = 0` composing to zero with the first differential of the mapped complex. -/
lemma map_augmentation_comp_d (hι : ι ≫ K.d 0 1 = 0) :
    G.map ι ≫ ((G.mapHomologicalComplex (.up ℕ)).obj K).d 0 1 = 0 := by
  rw [Functor.mapHomologicalComplex_obj_d, ← G.map_comp, hι, G.map_zero]

/-- A functor preserving the left homology of $`F \longrightarrow K^0 \longrightarrow K^1` keeps it
exact, provided its image has homology. -/
lemma map_augmentation_exact {hι : ι ≫ K.d 0 1 = 0}
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact)
    [G.PreservesLeftHomologyOf (ShortComplex.mk ι (K.d 0 1) hι)]
    [(ShortComplex.mk _ _ (map_augmentation_comp_d G hι)).HasHomology] :
    (ShortComplex.mk _ _ (map_augmentation_comp_d G hι)).Exact := by
  -- The mapped short complex is `ShortComplex.mk ι (K.d 0 1) hι` mapped along `G`, up to unfolding.
  have : ((ShortComplex.mk ι (K.d 0 1) hι).map G).HasHomology := ‹_›
  exact hι'.map_of_preservesLeftHomologyOf G

/-- A functor preserving the left homology of the short complexes of a cochain complex in positive
degrees keeps the complex exact in every positive degree, provided the mapped complex has homology
there. -/
lemma map_exactAt_succ [∀ j, G.PreservesLeftHomologyOf (K.sc (j + 1))]
    [∀ j, ((G.mapHomologicalComplex (.up ℕ)).obj K).HasHomology (j + 1)]
    (hK : ∀ j, K.ExactAt (j + 1)) (j : ℕ) :
    ((G.mapHomologicalComplex (.up ℕ)).obj K).ExactAt (j + 1) :=
  (hK j).map G

end CochainComplex

/-! ### Cycles and homology under exact functors -/

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]
/-- For the identity functor, the homology comparison is the canonical identity map. -/
theorem mapHomologicalComplexCompHomologyFunctorIso_id_inv_app {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (n : ι) :
    ((𝟭 C).mapHomologicalComplexCompHomologyFunctorIso c n).inv.app K =
      HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexIdIso C c).inv.app K) n := by
  let S := K.sc n
  let φ := (HomologicalComplex.shortComplexFunctor C c n).map
    ((Functor.mapHomologicalComplexIdIso C c).inv.app K)
  let γ : ShortComplex.LeftHomologyMapData φ S.homologyData.left
      (S.homologyData.left.map (𝟭 C)) :=
    { φK := 𝟙 _, φH := 𝟙 _
      commi := by simp [φ, S]
      commf' := by simp [φ, S]
      commπ := by simp [S] }
  have hh : S.homologyData.left.homologyIso = Iso.refl S.homology := by
    apply Iso.ext
    -- The left-homology model compares with itself by inverse cancellation.
    change S.leftHomologyIso.inv ≫ S.leftHomologyIso.hom = 𝟙 _
    exact S.leftHomologyIso.inv_hom_id
  have h := γ.homologyMap_eq
  rw [hh] at h
  -- Both functor presentations induce the short-complex map of the identity chain comparison.
  change ((S.homologyData.left.map (𝟭 C)).homologyIso).inv =
    ShortComplex.homologyMap φ
  dsimp only [Iso.refl_hom, γ] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h.symm

end CategoryTheory.Functor

namespace HomologicalComplex
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
  {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)

variable {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E]
  (H : E ⥤ D) [H.PreservesZeroMorphisms] (L : HomologicalComplex E c)
  (φ : (G.mapHomologicalComplex c).obj K ⟶ (H.mapHomologicalComplex c).obj L)

section

variable [K.HasHomology i] [L.HasHomology i] [((G.mapHomologicalComplex c).obj K).HasHomology i]
  [((H.mapHomologicalComplex c).obj L).HasHomology i] [G.PreservesLeftHomologyOf (K.sc i)]
  [H.PreservesLeftHomologyOf (L.sc i)]

/-- The cycle map induced by a map between complexes after applying two functors. -/
noncomputable def cyclesComparison : G.obj (K.cycles i) ⟶ H.obj (L.cycles i) :=
  ((K.sc i).mapCyclesIso G).inv ≫ HomologicalComplex.cyclesMap φ i ≫
    ((L.sc i).mapCyclesIso H).hom

/-- The induced comparison of cycles commutes with their inclusions. -/
lemma cyclesComparison_iCycles :
    cyclesComparison G K i H L φ ≫ H.map (L.iCycles i) =
      G.map (K.iCycles i) ≫ φ.f i := by
  simpa only [cyclesComparison, Category.assoc] using
    G.mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles c i H K L φ

end

/-- The induced comparison of cycles commutes with passage to homology classes. -/
lemma cyclesComparison_homologyπ [CategoryWithHomology C] [CategoryWithHomology D]
    [CategoryWithHomology E] [G.PreservesHomology] [H.PreservesHomology] :
    G.map (K.homologyπ i) ≫
      ((G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K ≫
        HomologicalComplex.homologyMap φ i ≫
          (H.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app L) =
      cyclesComparison G K i H L φ ≫ H.map (L.homologyπ i) := by
  dsimp only [cyclesComparison]
  rw [← Category.assoc,
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc]
  simp only [Category.assoc]
  rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  exact congrArg (fun f ↦ ((K.sc i).mapCyclesIso G).inv ≫
    HomologicalComplex.cyclesMap φ i ≫ f)
    ((L.sc i).homologyπ_comp_mapHomologyIso_hom H)
end HomologicalComplex

namespace HomologicalComplex

/-- A functor preserving the homology of the short complexes in degree {lean}`i` of two homological
complexes sends a map between them which is a quasi-isomorphism in degree {lean}`i` to a
quasi-isomorphism in degree {lean}`i`. -/
lemma quasiIsoAt_map_of_preservesLeftHomologyOf {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {c : ComplexShape ι} (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι) [K.HasHomology i]
    [L.HasHomology i] [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [((F.mapHomologicalComplex c).obj L).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)]
    [F.PreservesLeftHomologyOf (L.sc i)] [QuasiIsoAt f i] :
    QuasiIsoAt ((F.mapHomologicalComplex c).map f) i := by
  rw [quasiIsoAt_iff] at *
  -- Evaluating the mapped complex at its three adjacent degrees gives the same short complex
  -- as mapping `K.sc i`: both constructions apply F to the same objects and differentials.
  have : (F.mapShortComplex.obj ((shortComplexFunctor C c i).obj K)).HasHomology :=
    ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
  have : (F.mapShortComplex.obj ((shortComplexFunctor C c i).obj L)).HasHomology :=
    ‹((F.mapHomologicalComplex c).obj L).HasHomology i›
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology F ((shortComplexFunctor C c i).map f)

/-- A morphism of homological complexes that is an epimorphism in degree {lean}`c.prev i`, an
isomorphism in degree {lean}`i` and a monomorphism in degree {lean}`c.next i` is a quasi-isomorphism
in degree {lean}`i`. -/
lemma quasiIsoAt_of_epi_of_isIso_of_mono {C ι : Type*} [Category* C] [HasZeroMorphisms C]
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι) [K.HasHomology i]
    [L.HasHomology i] [Epi (f.f (c.prev i))] [IsIso (f.f i)] [Mono (f.f (c.next i))] :
    QuasiIsoAt f i := by
  rw [quasiIsoAt_iff]
  -- The three maps of `K.sc i ⟶ L.sc i` are `f.f (c.prev i)`, `f.f i` and `f.f (c.next i)`.
  let φ := (shortComplexFunctor C c i).map f
  have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

end HomologicalComplex
