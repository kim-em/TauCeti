/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.AlgebraicTopology.Singular.Fibration.Disk
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.Topology.Homotopy.Affine
public import TauCeti.Topology.Homotopy.SerreFibration.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# The fibre-class map of a Serre fibration over a disk

Let $`p : E \longrightarrow D^r` be a Serre fibration over the closed unit ball of a real normed
space $`V` of finite dimension $`r`, with boundary sphere $`S^{r-1}`, and let $`L` be the local
system $`x \mapsto H_0(p^{-1}(x); M)` of zeroth homology of the fibres. The classes $`[e]` of the
points of $`E` in their fibres form a flat section of the pullback of $`L` to $`E`
({name}`TauCeti.TopCat.serreFiberClassSection`); pushing relative homology forward along it gives
the *fibre-class map over the disk*

$`H_n(E, p^{-1}(S^{r-1}); M) \longrightarrow H_n(D^r, S^{r-1}; L)`

({forward}`TauCeti.TopCat.serreDiskFiberClassMap`): a singular simplex $`\sigma` of $`E` goes to
$`p \circ \sigma` with coefficient the class of its initial vertex in its fibre. This is the map
that the fibre-class map {name}`TauCeti.TopCat.serreFiberClassMap` from the row $`q = 0` of the
first page of the Serre spectral sequence to cellular chains with coefficients in $`H_0(F)`
restricts to over one cell. This file shows that it is an isomorphism in degree $`r`
({forward}`TauCeti.TopCat.isIso_serreDiskFiberClassMap`), computing it on the classes carried by
sections:

* a Serre fibration over the disk has a section through the path component of every point of the
  central fibre ({name}`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`), lifting
  the straight-line contraction of the disk
  ({name}`TauCeti.HasHomotopyLiftingProperty.exists_section`);
* for a section $`s`, the composite of the map induced by $`s` with the fibre-class map is, once the
  local system $`L` on the contractible disk is identified with the constant system at its fibre
  $`H_0(p^{-1}(0); M)` over the centre, the change of coefficients
  $`M \longrightarrow H_0(p^{-1}(0); M)` along $`m \mapsto m [s 0]`
  ({forward}`TauCeti.TopCat.singularHomologyMap_comp_serreDiskFiberClassMap`). Indeed the flat
  section $`x \mapsto [s x]` is carried by transport to the constant section $`[s(0)]`, because the
  path of the contraction from $`x` to $`0` lifts along $`s`.

Both sides of the fibre-class map in degree $`r` are identified with $`H_0(p^{-1}(0); M)`, the
source by the computation of the homology of a fibration over a disk
({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso`), the target by the same computation for
the identity fibration, which is natural in the coefficient module
({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso_hom_coefficient_naturality`). Through a
section $`s` with $`s(0)` joined to $`y`, the class of a point $`y` of $`p^{-1}(0)` goes to the
class $`[s(0)]` of the coefficient module $`H_0(p^{-1}(0); M)` at the centre, that is to $`[y]`, so
the fibre-class map becomes an isomorphism. This is the computation over a single cell on which the
identification $`E^2_{n,0} \cong H_n(B; H_0(F))` of the row $`q = 0` of the second page of the Serre
spectral sequence rests.

## Main definitions

* {forward}`TauCeti.TopCat.serreDiskFiberClassMap`:
  $`H_n(E, p^{-1}(S^{r-1}); M) \longrightarrow H_n(D^r, S^{r-1}; H_0(F))`.

## Main results

* {forward}`TauCeti.TopCat.singularHomologyMap_comp_serreDiskFiberClassMap`: the fibre-class map on
  the classes carried by a section.
* {forward}`TauCeti.TopCat.isIso_serreDiskFiberClassMap`: the fibre-class map over a disk is an
  isomorphism in the degree of the disk.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Metric Module

open scoped unitInterval

universe u

namespace TauCeti.TopCat

variable {V : Type u} [NormedAddCommGroup V] {E : _root_.TopCat.{u}}
  {p : E ⟶ _root_.TopCat.of (closedBall (0 : V) 1)}

variable (hp : serreFibrations p) {R : Type*} [Ring R] (M : ModuleCat.{u} R)

/-- *The fibre-class map over a disk.* For a Serre fibration $`p : E \longrightarrow D^r` over the
closed unit ball, the pushforward
$`H_n(E, p^{-1}(S^{r-1}); M) \longrightarrow H_n(D^r, S^{r-1}; H_0(F))` of relative homology along
the flat section $`e \mapsto [e]` ({name}`TauCeti.TopCat.serreFiberClassSection`), with coefficients
in the local system of zeroth homology of the fibres: a singular simplex $`\sigma` of {lean}`E` goes
to $`p \circ \sigma` with coefficient the class of its initial vertex in its fibre.
-/
def serreDiskFiberClassMap (n : ℕ) :
    (TopPair.ofSubset (p ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1})).singularHomology M n ⟶
      (TopPair.ofSubset ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹'
        {x | (x : V) ∈ sphere (0 : V) 1})).twistedHomology (serreFiberLocalSystem hp M 0) n :=
  TopPair.sectionHomologyMap
    (TopPair.ofSubsetMap p (p.mapsTo_preimage_of_comp_eq (Category.comp_id p) _))
    (serreFiberLocalSystem hp M 0)
    (serreFiberClassSection hp M ((Category.id_comp p).trans (TopPair.ofSubsetMap_fst _ _).symm))
    n

lemma serreDiskFiberClassMap_def (n : ℕ) :
    serreDiskFiberClassMap hp M n =
      TopPair.sectionHomologyMap
        (TopPair.ofSubsetMap p (p.mapsTo_preimage_of_comp_eq (Category.comp_id p) _))
        (serreFiberLocalSystem hp M 0)
        (serreFiberClassSection hp M
          ((Category.id_comp p).trans (TopPair.ofSubsetMap_fst _ _).symm)) n :=
  (rfl)

variable {hp M} in
/-- Transport in the local system of zeroth fibre homology along a path {lean}`δ` of the disk sends
the class of a point {lean}`e₀ = s (δ 0)` of a section {lean}`s` to the class of {lean}`s (δ 1)`:
the path $`s \circ \delta` lifts {lean}`δ`. -/
private lemma singularHomology₀Section_comp_map_of_section
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    {b₀ b₁ : closedBall (0 : V) 1} (δ : Path b₀ b₁) {e₀ : E} (he₀ : p e₀ = b₀) (hse : s b₀ = e₀) :
    (singularHomology₀Section (X := p.fiber b₀) M ⟨e₀, he₀⟩ ≫
        (serreFiberLocalSystemObjIso hp M 0 (FundamentalGroupoid.mk b₀)).inv) ≫
        (serreFiberLocalSystem hp M 0).map (Path.Homotopic.Quotient.mk δ) =
      singularHomology₀Section (X := p.fiber b₁) M ⟨s b₁, ConcreteCategory.congr_hom hs _⟩ ≫
        (serreFiberLocalSystemObjIso hp M 0 (FundamentalGroupoid.mk b₁)).inv := by
  rw [serreFiberLocalSystem_map_mk, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    singularHomology₀Section_comp_fiberHomologyTransport hp M δ
      ((δ.map s.hom.continuous).cast hse.symm rfl)
      (fun t ↦ ConcreteCategory.congr_hom hs (δ t)) he₀ (ConcreteCategory.congr_hom hs b₁)]

variable {hp M} in
/-- *The fibre-class map over a disk on the classes carried by a section.* Let {lean}`s` be a
section of the Serre fibration $`p : E \longrightarrow D^r`, and identify the local system
$`L = H_0(F)` on the disk with the constant system at its fibre $`H_0(p^{-1}(0); M)` over the
centre, by transport along a contraction {lean}`H` of the disk onto $`0`. Then the map induced by
{lean}`s` on $`H_n(D^r, S^{r-1}; M)` followed by the fibre-class map
{name}`TauCeti.TopCat.serreDiskFiberClassMap` is the change of coefficients along
$`M \longrightarrow H_0(p^{-1}(0); M)`, $`m \mapsto m [s 0]`. -/
theorem singularHomologyMap_comp_serreDiskFiberClassMap
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    (H : (ContinuousMap.id (closedBall (0 : V) 1)).Homotopy
      (ContinuousMap.const (closedBall (0 : V) 1) ⟨0, mem_closedBall_self zero_le_one⟩))
    (n : ℕ) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs {x | (x : V) ∈ sphere (0 : V) 1}))
          M n ≫
        serreDiskFiberClassMap hp M n ≫
        TopPair.twistedHomologyCoefficientMap _
          (LocalCoefficientSystem.isoConstantOfHomotopy (X := _root_.TopCat.of _) H
            (serreFiberLocalSystem hp M 0)).hom n ≫
        (TopPair.twistedHomologyConstantIso _ ((serreFiberLocalSystem hp M 0).obj
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)) n).hom =
      HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map
          (singularHomology₀Section (X := p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) M
              ⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ ≫
            (serreFiberLocalSystemObjIso hp M 0
              (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)).inv)).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset
            ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1}))))
        n := by
  refine TopPair.singularHomologyMap_comp_sectionHomologyMap_of_comp_eq_id _ _ _ _ ?_ _ _
    (fun x ↦ ?_) n
  · exact TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      exact hs)
  · -- The section and the trivialization are indexed by the fundamental groupoid of the first
    -- space of an `ofSubset` pair, which is the total space only up to unfolding the pair, so
    -- their evaluation lemmas match only up to that unfolding.
    erw [serreFiberClassSection_app, LocalCoefficientSystem.isoConstantOfHomotopy_hom_app]
    refine singularHomology₀Section_comp_map_of_section hs (H.evalAt _) _ ?_
    rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    exact congrArg s (ConcreteCategory.congr_hom hs _)

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Under the identification of $`H_r(E, p^{-1}(S^{r-1}); M)` with the zeroth homology of the fibre
over the centre ({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso`), the class of a point
{lean}`y` of that fibre is the image, under the map induced by a section {lean}`s` with {lean}`s 0`
joined to {lean}`y`, of the class of the centre in the same identification for the identity
fibration of the disk. -/
private lemma singularHomology₀Section_comp_singularHomologyPreimageSphereIso_inv
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    {y : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0})}
    (hy : Joined y ⟨s ⟨0, mem_closedBall_self zero_le_one⟩,
      congrArg Subtype.val (ConcreteCategory.congr_hom hs _)⟩) :
    singularHomology₀Section M y ≫
        (singularHomologyPreimageSphereIso M hp 0 (finrank ℝ V) (zero_add _)).inv =
      singularHomology₀Section M (X := _root_.TopCat.of
          ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}))
          ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩ ≫
        (singularHomologyPreimageSphereIso M (serreFibrations.id_mem _) 0 (finrank ℝ V)
          (zero_add _)).inv ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs _)) M (finrank ℝ V) := by
  -- The section restricts to a map `g` from the centre of the disk to the fibre over it, which
  -- the disk computations intertwine with the map induced by `s`.
  let g : _root_.TopCat.of ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}) ⟶
      _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0}) :=
    _root_.TopCat.ofHom ⟨fun x ↦ ⟨s x.val,
      (congrArg Subtype.val (ConcreteCategory.congr_hom hs x.val)).trans x.prop⟩, by fun_prop⟩
  have hnat := singularHomologyPreimageSphereIso_hom_naturality M (serreFibrations.id_mem _) hp hs
    g (fun _ ↦ rfl) 0 (finrank ℝ V) (zero_add _)
  -- `g` sends the centre to the point `s 0` of the fibre over the centre.
  have hg : g ⟨_, rfl⟩ =
      ⟨s ⟨0, mem_closedBall_self zero_le_one⟩,
        congrArg Subtype.val (ConcreteCategory.congr_hom hs _)⟩ := Subtype.ext rfl
  rw [← hg] at hy
  rw [singularHomology₀Section_eq_of_joined M hy, ← singularHomology₀Section_naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]

variable {hp M} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Read through the identification of $`H_r(D^r, S^{r-1}; -)` with the zeroth homology of the
centre ({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso` for the identity fibration of the
disk), the map induced by a section {lean}`s`, followed by the fibre-class map and the
trivialization of the local system along a contraction {lean}`H`, is the change of coefficients
$`M \longrightarrow H_0(p^{-1}(0); M)`, $`m \mapsto m [s 0]`, on the homology of that point. -/
private lemma singularHomologyPreimageSphereIso_inv_comp_serreDiskFiberClassMap
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    (H : (ContinuousMap.id (closedBall (0 : V) 1)).Homotopy
      (ContinuousMap.const (closedBall (0 : V) 1) ⟨0, mem_closedBall_self zero_le_one⟩)) :
    (singularHomologyPreimageSphereIso M (serreFibrations.id_mem _) 0 (finrank ℝ V)
        (zero_add _)).inv ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs _)) M (finrank ℝ V) ≫
      serreDiskFiberClassMap hp M (finrank ℝ V) ≫
      TopPair.twistedHomologyCoefficientMap _
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := _root_.TopCat.of _) H
          (serreFiberLocalSystem hp M 0)).hom (finrank ℝ V) ≫
      (TopPair.twistedHomologyConstantIso _ ((serreFiberLocalSystem hp M 0).obj
        (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)) (finrank ℝ V)).hom ≫
      (singularHomologyPreimageSphereIso _ (serreFibrations.id_mem _) 0 (finrank ℝ V)
        (zero_add _)).hom =
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 0).map
      (singularHomology₀Section (X := p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) M
          ⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ ≫
        (serreFiberLocalSystemObjIso hp M 0
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)).inv)).app
      (_root_.TopCat.of ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0})) := by
  rw [reassoc_of% singularHomologyMap_comp_serreDiskFiberClassMap hs H (finrank ℝ V),
    ← singularHomologyPreimageSphereIso_hom_coefficient_naturality, Iso.inv_hom_id_assoc]

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- *The fibre-class map over a disk is an isomorphism.* For a Serre fibration
$`p : E \longrightarrow D^r` over the closed unit ball of a real normed space of finite dimension
$`r`, the fibre-class map $`H_r(E, p^{-1}(S^{r-1}); M) \longrightarrow H_r(D^r, S^{r-1}; H_0(F))` is
an isomorphism. Both sides are $`H_0(p^{-1}(0); M)`: the source by the computation of the homology
of a fibration over a disk ({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso`), the target
because the local system is constant on the disk and the disk computation is natural in the
coefficient module
({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso_hom_coefficient_naturality`); under these
identifications the fibre-class map sends the class of each point of $`p^{-1}(0)` to itself, as
computed along a section through it
({name}`TauCeti.TopCat.singularHomologyMap_comp_serreDiskFiberClassMap` and
{name}`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`). -/
theorem isIso_serreDiskFiberClassMap :
    IsIso (C := ModuleCat.{u} R) (serreDiskFiberClassMap hp M (finrank ℝ V)) := by
  let o : closedBall (0 : V) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let B := _root_.TopCat.of (closedBall (0 : V) 1)
  let L₀ : ModuleCat.{u} R := (serreFiberLocalSystem hp M 0).obj (FundamentalGroupoid.mk o)
  let P₀ : TopPair.{u} := TopPair.ofSubset ((𝟙 B) ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1})
  let H := ContinuousMap.Homotopy.affineOfConvex (convex_closedBall (0 : V) 1) (.id _) (.const _ o)
  -- The identifications of both sides with the homology of the fibre over the centre.
  let Ψ := singularHomologyPreimageSphereIso M hp 0 (finrank ℝ V) (zero_add _)
  let Θ := fun N : ModuleCat.{u} R ↦
    singularHomologyPreimageSphereIso N (serreFibrations.id_mem B) 0 (finrank ℝ V) (zero_add _)
  let κ := TopPair.twistedHomologyCoefficientIso.{_, u, u} (P := P₀)
      (LocalCoefficientSystem.isoConstantOfHomotopy (X := B) H
        (serreFiberLocalSystem hp M 0)) (finrank ℝ V) ≪≫
    TopPair.twistedHomologyConstantIso.{_, u, u} P₀ L₀ (finrank ℝ V)
  -- The fibre of the identity over the centre is a point.
  let c₀ : _root_.TopCat.of ((𝟙 B) ⁻¹' {x | (x : V) = 0}) := ⟨o, rfl⟩
  have : PathConnectedSpace (_root_.TopCat.of ((𝟙 B) ⁻¹' {x | (x : V) = 0})) :=
    ⟨⟨c₀⟩, fun x y ↦ (Subtype.ext (Subtype.ext (x.prop.trans y.prop.symm)) : x = y) ▸ .refl x⟩
  have : IsIso (singularHomology₀Section L₀ c₀) :=
    ⟨⟨_, singularHomology₀Section_singularHomology₀ε L₀ c₀,
      singularHomology₀ε_singularHomology₀Section L₀ c₀⟩⟩
  -- The two fibres over the centre, as a preimage of `{x | x = 0}` and of `{0}`, agree.
  let e : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0}) ≅ p.fiber o :=
    _root_.TopCat.isoOfHomeo (Homeomorph.setCongr (Set.ext fun _ ↦
      ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩))
  have hT : Ψ.inv ≫ serreDiskFiberClassMap hp M (finrank ℝ V) ≫ κ.hom ≫ (Θ L₀).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).map e.hom ≫
        (serreFiberLocalSystemObjIso hp M 0 (FundamentalGroupoid.mk o)).inv ≫
        singularHomology₀Section L₀ c₀ := by
    refine singularHomology₀_hom_ext M fun y ↦ ?_
    obtain ⟨s, hs, hy⟩ := exists_section_of_mem_serreFibrations_closedBall hp (e.hom y)
    have hjy := hy.map e.inv.hom.continuous
    rw [show e.inv.hom (e.hom y) = y from ConcreteCategory.congr_hom e.hom_inv_id y] at hjy
    have hΨ :=
      singularHomology₀Section_comp_singularHomologyPreimageSphereIso_inv (hp := hp) M hs hjy
    have hκ : κ.hom = TopPair.twistedHomologyCoefficientMap _
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := B) H
          (serreFiberLocalSystem hp M 0)).hom (finrank ℝ V) ≫
        (TopPair.twistedHomologyConstantIso _ L₀ (finrank ℝ V)).hom :=
      congrArg (· ≫ _) (TopPair.twistedHomologyCoefficientIso_hom _ _)
    rw [← Category.assoc, hΨ, hκ]
    simp only [Category.assoc]
    rw [singularHomologyPreimageSphereIso_inv_comp_serreDiskFiberClassMap hs H]
    -- Both sides are the class of `s 0` in the fibre over the centre, carried to the point class
    -- with coefficients in that fibre's zeroth homology.
    rw [singularHomology₀Section_coefficient_naturality, Category.assoc,
      ← singularHomology₀Section_eq_of_joined M hy, singularHomology₀Section_naturality_assoc]
  rw [← isIso_comp_right_iff _ (κ.hom ≫ (Θ L₀).hom), ← isIso_comp_left_iff Ψ.inv, hT]
  infer_instance

end TauCeti.TopCat
