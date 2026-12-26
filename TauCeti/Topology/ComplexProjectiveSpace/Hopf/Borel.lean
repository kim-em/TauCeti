/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus
public import TauCeti.Topology.ContinuousMap.Pi
public import TauCeti.Topology.FiberBundle.Associated.BaseMap
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
public import TauCeti.Topology.FiberBundle.Associated.TrivialAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite Borel constructions of a torus space

Let $`T = (S^1)^{\iota}` be the torus of a finite type $`\iota`, and let $`M` be a space with a
continuous action of $`T`. The finite torus model
$`ET_n = (S^{2n+1})^{\iota} \to BT_n = (\mathrm{CP}^n)^{\iota}` is a principal $`T`-bundle
({name}`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), and the associated bundle

$`ET_n \times_T M \to (\mathrm{CP}^n)^{\iota}`

with fibre $`M` is the $`n`-th finite *Borel construction* of $`M`
({forward}`TauCeti.ComplexProjectiveSpace.TorusBorel` applied to ι, n and M). Its points are the
classes $`[x, v]` of pairs $`x \in (S^{2n+1})^{\iota}`, $`v \in M`
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelMk`), with $`[x \cdot t, v] = [x, t \cdot v]`
for the right action $`x \cdot t = t \cdot x` of the torus on the model
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelMk_op_smul`). Two pairs have the same class
exactly when they lie in one orbit of this diagonal action
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelMk_eq_torusBorelMk_iff`), and
$`(x, v) \mapsto [x, v]` is an open quotient map
({forward}`TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_torusBorelMk`), so the Borel
construction is the orbit space $`(ET_n \times M) / T`. The projection $`[x, v] \mapsto [x]` is the
Borel fibration $`M_T \to BT_n`, and for each $`x` the map $`v \mapsto [x, v]`
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelFiberInclusion`) includes $`M` as its fibre over
the image of $`x`; it is the fibre inclusion of $`x` read as a frame of the finite torus model
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelFiberInclusion_eq_fiberInclusion`).

The Borel construction is natural in $`M`: a continuous $`T`-equivariant map $`h : M \to N` induces
the map $`[x, v] \mapsto [x, h v]` over $`(\mathrm{CP}^n)^{\iota}`
({name}`TauCeti.AssociatedBundle.totalSpaceMap`), which commutes with the fibre inclusions
({forward}`TauCeti.ComplexProjectiveSpace.totalSpaceMap_torusBorelMk`). The finite stages are
compatible: the inclusion $`ET_n \to ET_{n+1}` appending a zero coordinate induces the stage
inclusion $`[x, v] \mapsto [x, v]` of Borel constructions
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelInclusion`), a closed embedding
({forward}`TauCeti.ComplexProjectiveSpace.isClosedEmbedding_torusBorelInclusion`) over the
coordinatewise inclusion $`(\mathrm{CP}^n)^{\iota} \to (\mathrm{CP}^{n+1})^{\iota}`, commuting with
the fibre inclusions
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelInclusion_comp_torusBorelFiberInclusion`) and
with the maps induced by equivariant maps
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelInclusion_totalSpaceMap`).

When the torus acts trivially on $`M`, the Borel construction is the product
$`(\mathrm{CP}^n)^{\iota} \times M`, by the homeomorphism
{name}`TauCeti.AssociatedBundle.prodHomeomorphOfTrivial` sending $`[x, v]` to the pair of the image
of $`x` and $`v` ({forward}`TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelMk`);
under it the stage inclusions are the coordinatewise inclusions times the identity
({forward}`TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelInclusion`). This
applies to a closed invariant subspace $`F \subseteq M` on which the torus acts trivially, such as
the fixed locus $`M^T` of a Hausdorff torus space. The map
$`(\mathrm{CP}^n)^{\iota} \times F \to ET_n \times_T M` sending the image of $`x` and $`v` to
$`[x, v]` is a closed embedding over $`(\mathrm{CP}^n)^{\iota}`, compatible with the stage
inclusions
({forward}`TauCeti.ComplexProjectiveSpace.isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`,
{forward}`TauCeti.ComplexProjectiveSpace.torusBorelInclusion_totalSpaceMap_prodHomeomorphOfTrivial_symm`).
Pulling back along it is the restriction from the equivariant cohomology of $`M` to that of its
fixed locus, the map that the localization theorem compares.

For the rank-zero torus ($`\iota` empty) the model $`(\mathrm{CP}^n)^{\iota}` is a point and the
Borel construction is $`M` itself
({forward}`TauCeti.ComplexProjectiveSpace.torusBorelHomeomorphOfIsEmpty`).

The total space $`ET_n = (S^{2n+1})^{\iota}` is $`2n`-connected
({name}`TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_torusModel_of_lt`), so these
finite stages approximate the Borel construction $`ET \times_T M` of the universal torus bundle in a
range of degrees growing with $`n`. They are the spaces through which the equivariant cohomology of
a torus space, its equivariant Euler classes and the localization theorem are approached; none of
these is constructed here.

## Main definitions

* {forward}`TauCeti.ComplexProjectiveSpace.TorusBorel` applied to ι, n and M: the Borel construction
  $`ET_n \times_T M`, as a bundle over $`(\mathrm{CP}^n)^{\iota}` with fibre $`M`.
* {forward}`TauCeti.ComplexProjectiveSpace.torusBorelMk` applied to x and v: the class $`[x, v]`.
* {forward}`TauCeti.ComplexProjectiveSpace.torusBorelFiberInclusion` applied to M and x: the fibre
  inclusion $`v \mapsto [x, v]`, as a continuous map.
* {forward}`TauCeti.ComplexProjectiveSpace.torusBorelInclusion` applied to ι, n and M: the stage
  inclusion $`ET_n \times_T M \to ET_{n+1} \times_T M`.
* {forward}`TauCeti.ComplexProjectiveSpace.torusBorelSndOfTrivial` applied to n and hM: for a
  trivial action, the projection $`ET_n \times_T M \to M`, $`[x, v] \mapsto v`.
* {forward}`TauCeti.ComplexProjectiveSpace.torusBorelHomeomorphOfIsEmpty`: the Borel construction
  for the rank-zero torus is $`M`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelMk`: for a trivial
  action the Borel construction is $`(\mathrm{CP}^n)^{\iota} \times M`, with $`[x, v]` corresponding
  to the image of $`x` and $`v`.
* {forward}`TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelInclusion`: the stage
  inclusions of a trivial torus space are the inclusions
  $`(\mathrm{CP}^n)^{\iota} \to (\mathrm{CP}^{n+1})^{\iota}` times the identity.
* {forward (full := TauCeti.ComplexProjectiveSpace.isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm)}`isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`: the Borel map
  $`(\mathrm{CP}^n)^{\iota} \times F \to ET_n \times_T M` of an equivariant closed embedding of a
  trivial torus space is a closed embedding.

## References

* A. Borel, _Seminar on Transformation Groups_, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle Metric MulOpposite Set Topology TauCeti.AssociatedBundle

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable (ι : Type*) [Finite ι] (n : ℕ) (M : Type*) [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-! ### The Borel construction -/

/-- The {lean}`n`-th *finite Borel construction* $`ET_n \times_T M` of a space {lean}`M` with a
continuous action of the torus $`T = (S^1)^{\iota}`: the bundle over $`(\mathrm{CP}^n)^{\iota}` with
fibre {lean}`M` associated with the finite torus model
$`(S^{2n+1})^{\iota} \to (\mathrm{CP}^n)^{\iota}`. Its total space is the orbit space of
$`(S^{2n+1})^{\iota} \times M` under the diagonal action of the torus, and its projection to
$`(\mathrm{CP}^n)^{\iota}` is the Borel fibration. -/
abbrev TorusBorel : (ι → ComplexProjectiveSpace n) → Type _ :=
  AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M

variable {ι n M}

/-- The class $`[x, v]` in the Borel construction $`ET_n \times_T M` of a point {lean}`x` of the
finite torus model $`(S^{2n+1})^{\iota}` and a point {lean}`v` of {lean}`M`. It lies over the image
of {lean}`x` in $`(\mathrm{CP}^n)^{\iota}`. -/
def torusBorelMk (x : ET ι n) (v : M) : TotalSpace M (TorusBorel ι n M) :=
  ⟨torusModelProj ι n x, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1)
    (⟨x, rfl⟩ : MapFiber (torusModelProj ι n) _) v⟩

/-- The class of a point of a fibre of the finite torus model is the associated-bundle class over
its base point. -/
theorem torusBorelMk_val {b : ι → ComplexProjectiveSpace n} (x : MapFiber (torusModelProj ι n) b)
    (v : M) : torusBorelMk x.val v = ⟨b, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) x v⟩ := by
  obtain ⟨x, rfl⟩ := x
  rfl

/-- The class $`[x, v]` lies over the image of {lean}`x` in $`(\mathrm{CP}^n)^{\iota}`. -/
@[simp]
theorem torusBorelMk_proj (x : ET ι n) (v : M) :
    (torusBorelMk x v).proj = torusModelProj ι n x :=
  (rfl)

/-- *Invariance under the diagonal action.* For the right action $`x \cdot t = t \cdot x` of
the torus on the finite torus model, $`[x \cdot t, v] = [x, t \cdot v]`. -/
@[simp]
theorem torusBorelMk_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) (v : M) :
    torusBorelMk (op t • x) v = torusBorelMk x (t • v) := by
  have h := torusBorelMk_val (op t • (⟨x, rfl⟩ : MapFiber (torusModelProj ι n) _)) v
  rw [AssociatedBundle.mk_smul, coe_torusModelFiberAction_smul] at h
  exact h.trans (torusBorelMk_val ⟨x, rfl⟩ (t • v)).symm

/-- Two points of $`(S^{2n+1})^{\iota}` and {lean}`M` with the same first coordinate have the same
class exactly when their second coordinates agree: $`v \mapsto [x, v]` is injective. -/
theorem torusBorelMk_injective (x : ET ι n) : Function.Injective (torusBorelMk (M := M) x) := by
  intro v w h
  rw [torusBorelMk, torusBorelMk] at h
  exact (AssociatedBundle.mk_bijective _).injective (TotalSpace.mk_inj.1 h)

/-- Two classes over the same point of $`(S^{2n+1})^{\iota}` agree exactly when their points of
{lean}`M` do. -/
@[simp]
theorem torusBorelMk_inj {x : ET ι n} {v w : M} : torusBorelMk x v = torusBorelMk x w ↔ v = w :=
  (torusBorelMk_injective x).eq_iff

/-- *Equality of classes.* Two pairs have the same class in the Borel construction exactly when
they differ by the diagonal action of the torus, $`(x, v) \mapsto (x \cdot t, t^{-1} \cdot v)`. -/
theorem torusBorelMk_eq_torusBorelMk_iff {x y : ET ι n} {v w : M} :
    torusBorelMk x v = torusBorelMk y w ↔
      ∃ t : ι → sphere (0 : ℂ) 1, y = op t • x ∧ w = t⁻¹ • v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := (torusModelProj_eq_torusModelProj_iff x y).1
      (congrArg TotalSpace.proj h)
    rw [torusBorelMk_op_smul] at h
    exact ⟨t, rfl, by rw [torusBorelMk_injective x h, inv_smul_smul]⟩
  · rintro ⟨t, rfl, rfl⟩
    rw [torusBorelMk_op_smul, smul_inv_smul]

/-- Every point of the Borel construction is a class $`[x, v]`. -/
theorem exists_torusBorelMk (z : TotalSpace M (TorusBorel ι n M)) :
    ∃ (x : ET ι n) (v : M), torusBorelMk x v = z := by
  obtain ⟨b, w⟩ := z
  obtain ⟨x, v, rfl⟩ := AssociatedBundle.exists_mk w
  exact ⟨x.val, v, torusBorelMk_val x v⟩

/-- The map $`(x, v) \mapsto [x, v]` is the composite of the identification of $`(S^{2n+1})^{\iota}`
with the total space of the fibres of the finite torus model and the class map of the associated
bundle. -/
private theorem torusBorelMk_uncurry_eq :
    (fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2) =
      (fun x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) × M ↦
        (⟨x.1.proj, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) x.1.snd x.2⟩ :
          TotalSpace M (TorusBorel ι n M))) ∘
      Prod.map (MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm
        id := by
  funext xv
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  -- `simp` cannot rewrite the point of the total space under its dependent `.snd`, so `rw` it.
  rw [MapFiber.totalSpaceHomeomorph_symm_apply, torusBorelMk]

/-- *The Borel construction is the orbit space.* The map $`(x, v) \mapsto [x, v]` from
$`(S^{2n+1})^{\iota} \times M` onto the Borel construction is an open quotient map. -/
theorem isOpenQuotientMap_torusBorelMk :
    IsOpenQuotientMap fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2 := by
  rw [torusBorelMk_uncurry_eq]
  exact (isOpenQuotientMap_totalSpaceMk_mk (ι → sphere (0 : ℂ) 1) _ M).comp
    ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm.prodCongr
      (Homeomorph.refl M)).isOpenQuotientMap

/-- The class $`[x, v]` depends continuously on the pair $`(x, v)`. -/
@[fun_prop]
theorem continuous_torusBorelMk :
    Continuous fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2 :=
  isOpenQuotientMap_torusBorelMk.continuous

variable (M) in
/-- The inclusion $`v \mapsto [x, v]` of {lean}`M` in the Borel construction $`ET_n \times_T M` as
its fibre over the image of {lean}`x` in $`(\mathrm{CP}^n)^{\iota}`: the fibre inclusion of
{lean}`x`, read as a frame of the finite torus model. -/
def torusBorelFiberInclusion (x : ET ι n) : C(M, TotalSpace M (TorusBorel ι n M)) :=
  fiberInclusion (ι → sphere (0 : ℂ) 1) M ⟨torusModelProj ι n x, ⟨x, rfl⟩⟩

/-- The fibre inclusion of {lean}`x` sends {lean}`v` to the class $`[x, v]`. -/
@[simp]
theorem torusBorelFiberInclusion_apply (x : ET ι n) (v : M) :
    torusBorelFiberInclusion M x v = torusBorelMk x v := by
  rw [torusBorelFiberInclusion, fiberInclusion_apply]
  exact (torusBorelMk_val ⟨x, rfl⟩ v).symm

/-- The inclusion $`v \mapsto [x, v]` is the fibre inclusion of the frame {lean}`x` of the finite
torus model, the point of the total space of its fibres corresponding to {lean}`x`. -/
theorem torusBorelFiberInclusion_eq_fiberInclusion (x : ET ι n) :
    torusBorelFiberInclusion M x = fiberInclusion (ι → sphere (0 : ℂ) 1) M
      ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm x) := by
  rw [MapFiber.totalSpaceHomeomorph_symm_apply, torusBorelFiberInclusion]

/-- *Naturality of the Borel construction.* The map $`[x, v] \mapsto [x, h v]` induced by an
equivariant map $`h : M \to N` sends the class $`[x, v]` to $`[x, h(v)]`; in particular it commutes
with the inclusions $`v \mapsto [x, v]` of the fibres. -/
@[simp]
theorem totalSpaceMap_torusBorelMk {N : Type*} [TopologicalSpace N]
    [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]
    (h : M →[ι → sphere (0 : ℂ) 1] N) (x : ET ι n) (v : M) :
    totalSpaceMap h (torusBorelMk x v) = torusBorelMk x (h v) := by
  rw [torusBorelMk, torusBorelMk, totalSpaceMap_mk]

/-! ### The stage inclusions -/

variable (ι n M) in
/-- The *stage inclusion* $`ET_n \times_T M \to ET_{n+1} \times_T M` of finite Borel constructions,
$`[x, v] \mapsto [x, v]`, induced by the inclusion $`(S^{2n+1})^{\iota} \to (S^{2n+3})^{\iota}`
appending a zero coordinate in every factor. -/
def torusBorelInclusion :
    TotalSpace M (TorusBorel ι n M) → TotalSpace M (TorusBorel ι (n + 1) M) :=
  totalSpaceBaseMap (ContinuousMap.piMap fun _ : ι ↦ inclusion n) torusModelInclusionFiber
    torusModelInclusionFiber_op_smul

/-- The stage inclusion sends the class $`[x, v]` to the class of the image of {lean}`x` under the
inclusion of finite torus models; in particular it commutes with the inclusions of the fibres. -/
@[simp]
theorem torusBorelInclusion_torusBorelMk (x : ET ι n) (v : M) :
    torusBorelInclusion ι n M (torusBorelMk x v) = torusBorelMk (torusModelInclusion ι n x) v := by
  rw [torusBorelInclusion, torusBorelMk, totalSpaceBaseMap_mk]
  rw [← coe_torusModelInclusionFiber (torusModelProj ι n x) ⟨x, rfl⟩]
  exact (torusBorelMk_val (torusModelInclusionFiber _ ⟨x, rfl⟩) v).symm

/-- The stage inclusion commutes with the fibre inclusions: it sends the fibre $`v \mapsto [x, v]`
of $`ET_n \times_T M` to the fibre $`v \mapsto [x, v]` of $`ET_{n+1} \times_T M` over the image of
{lean}`x` in $`(S^{2n+3})^{\iota}`. -/
theorem torusBorelInclusion_comp_torusBorelFiberInclusion (x : ET ι n) :
    torusBorelInclusion ι n M ∘ torusBorelFiberInclusion M x =
      torusBorelFiberInclusion M (torusModelInclusion ι n x) := by
  ext1 v
  rw [Function.comp_apply, torusBorelFiberInclusion_apply, torusBorelFiberInclusion_apply,
    torusBorelInclusion_torusBorelMk]

/-- The stage inclusion lies over the coordinatewise inclusion
$`(\mathrm{CP}^n)^{\iota} \to (\mathrm{CP}^{n+1})^{\iota}`. -/
@[simp]
theorem torusBorelInclusion_proj (z : TotalSpace M (TorusBorel ι n M)) :
    (torusBorelInclusion ι n M z).proj = fun i ↦ inclusion n (z.proj i) := by
  rw [torusBorelInclusion, totalSpaceBaseMap_proj, ContinuousMap.coe_piMap]
  ext i
  rw [Pi.map_apply]

/-- The stage inclusion of finite Borel constructions is continuous. -/
@[fun_prop]
theorem continuous_torusBorelInclusion : Continuous (torusBorelInclusion ι n M) :=
  continuous_totalSpaceBaseMap _ continuous_torusModelInclusionFiber

/-- *The stage inclusion is a closed embedding.* The {lean}`n`-th finite Borel construction is a
closed subspace of the $`(n + 1)`-st: the part of $`ET_{n+1} \times_T M` over
$`(\mathrm{CP}^n)^{\iota} \subseteq (\mathrm{CP}^{n+1})^{\iota}`. -/
theorem isClosedEmbedding_torusBorelInclusion :
    IsClosedEmbedding (torusBorelInclusion ι n M) :=
  isClosedEmbedding_totalSpaceBaseMap _
    (IsClosedEmbedding.piMap fun _ ↦ isClosedEmbedding_inclusion n)
    continuous_torusModelInclusionFiber

/-- The image of the stage inclusion is the part of $`ET_{n+1} \times_T M` over the image of
$`(\mathrm{CP}^n)^{\iota}` in $`(\mathrm{CP}^{n+1})^{\iota}`. -/
theorem range_torusBorelInclusion :
    range (torusBorelInclusion ι n M) =
      TotalSpace.proj ⁻¹' range (Pi.map fun _ : ι ↦ inclusion n) := by
  rw [torusBorelInclusion, range_totalSpaceBaseMap, ContinuousMap.coe_piMap]

/-- *Naturality of the stage inclusions.* The stage inclusions commute with the maps of Borel
constructions induced by equivariant maps. -/
theorem torusBorelInclusion_totalSpaceMap {N : Type*} [TopologicalSpace N]
    [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]
    (h : M →[ι → sphere (0 : ℂ) 1] N) (z : TotalSpace M (TorusBorel ι n M)) :
    torusBorelInclusion ι n N (totalSpaceMap h z) = totalSpaceMap h (torusBorelInclusion ι n M z) :=
  totalSpaceBaseMap_totalSpaceMap _ _ _ h z

/-! ### Trivial actions and the Borel construction of a fixed locus -/

section Trivial

variable (hM : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), t • v = v)
include hM

/-- *The Borel construction of a trivial torus space is a product.* When the torus acts trivially on
{lean}`M`, the homeomorphism $`ET_n \times_T M \simeq_t (\mathrm{CP}^n)^{\iota} \times M` of an
associated bundle of a trivial action sends the class $`[x, v]` to the pair of the image of
{lean}`x` and {lean}`v`. -/
@[simp]
theorem prodHomeomorphOfTrivial_torusBorelMk (x : ET ι n) (v : M) :
    prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM (torusBorelMk x v) =
      (torusModelProj ι n x, v) :=
  prodHomeomorphOfTrivial_mk hM _ v

/-- For a trivial torus space, the inverse of the homeomorphism
$`ET_n \times_T M \simeq_t (\mathrm{CP}^n)^{\iota} \times M` sends the pair of the image of
{lean}`x` and {lean}`v` to the class $`[x, v]`. -/
theorem prodHomeomorphOfTrivial_symm_torusModelProj (x : ET ι n) (v : M) :
    (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM).symm (torusModelProj ι n x, v) =
      torusBorelMk x v :=
  (Homeomorph.symm_apply_eq _).2 (prodHomeomorphOfTrivial_torusBorelMk hM x v).symm

/-- For a trivial torus space, the stage inclusion $`ET_n \times_T M \to ET_{n+1} \times_T M` is the
product of the coordinatewise inclusion $`(\mathrm{CP}^n)^{\iota} \to (\mathrm{CP}^{n+1})^{\iota}`
with the identity of {lean}`M`. -/
theorem prodHomeomorphOfTrivial_torusBorelInclusion (z : TotalSpace M (TorusBorel ι n M)) :
    prodHomeomorphOfTrivial (MapFiber (torusModelProj ι (n + 1))) hM (torusBorelInclusion ι n M z) =
      Prod.map (fun b i ↦ inclusion n (b i)) id
        (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM z) := by
  obtain ⟨x, v, rfl⟩ := exists_torusBorelMk z
  simp [torusModelProj_torusModelInclusion]

variable (n) in
/-- For a trivial torus space, the projection $`ET_n \times_T M \to M`, $`[x, v] \mapsto v`: the
second coordinate of the homeomorphism $`ET_n \times_T M \simeq_t (\mathrm{CP}^n)^{\iota} \times M`.
-/
def torusBorelSndOfTrivial : C(TotalSpace M (TorusBorel ι n M), M) :=
  ContinuousMap.snd.comp
    (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM).toContinuousMap

/-- For a trivial torus space, the projection $`ET_n \times_T M \to M` sends $`[x, v]` to {lean}`v`.
-/
@[simp]
theorem torusBorelSndOfTrivial_torusBorelMk (x : ET ι n) (v : M) :
    torusBorelSndOfTrivial n hM (torusBorelMk x v) = v := by
  simp [torusBorelSndOfTrivial]

/-- For a trivial torus space, the projection $`[x, v] \mapsto v` is a left inverse of every fibre
inclusion $`v \mapsto [x, v]`. -/
@[simp]
theorem torusBorelSndOfTrivial_comp_torusBorelFiberInclusion (x : ET ι n) :
    (torusBorelSndOfTrivial n hM).comp (torusBorelFiberInclusion M x) = ContinuousMap.id M :=
  ContinuousMap.ext fun v ↦ by simp

variable {F : Type*} [TopologicalSpace F] [MulAction (ι → sphere (0 : ℂ) 1) F]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) F]

omit hM in
/-- A class $`[x, v]` lies in the image of the map of Borel constructions induced by an equivariant
map $`f : F \to M` exactly when {lean}`v` lies in the image of {lean}`f`. -/
theorem torusBorelMk_mem_range_totalSpaceMap_iff (f : F →[ι → sphere (0 : ℂ) 1] M) (x : ET ι n)
    (v : M) : torusBorelMk x v ∈ range (totalSpaceMap (P := MapFiber (torusModelProj ι n)) f) ↔
      v ∈ range f :=
  mk_mem_range_totalSpaceMap_iff f _ v

variable (hF : ∀ (t : ι → sphere (0 : ℂ) 1) (v : F), t • v = v)
include hF
omit hM

/-- *The Borel map of a trivial subspace.* For an equivariant map $`f : F \to M` from a space on
which the torus acts trivially, such as the inclusion of the fixed locus of {lean}`M`, the composite
of the homeomorphism $`(\mathrm{CP}^n)^{\iota} \times F \simeq_t ET_n \times_T F` with the induced
map $`ET_n \times_T F \to ET_n \times_T M` sends the pair of the image of {lean}`x` and {lean}`v` to
the class $`[x, f(v)]`. -/
theorem totalSpaceMap_prodHomeomorphOfTrivial_symm_torusModelProj
    (f : F →[ι → sphere (0 : ℂ) 1] M) (x : ET ι n) (v : F) :
    totalSpaceMap f ((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm
      (torusModelProj ι n x, v)) = torusBorelMk x (f v) := by
  rw [prodHomeomorphOfTrivial_symm_torusModelProj hF, totalSpaceMap_torusBorelMk]

/-- The Borel map $`(\mathrm{CP}^n)^{\iota} \times F \to ET_n \times_T M` of an equivariant closed
embedding $`f : F \to M` from a space with trivial action is a closed embedding over
$`(\mathrm{CP}^n)^{\iota}`. For the inclusion of the fixed locus $`M^T` of a Hausdorff torus space,
with the trivial action, it embeds the Borel construction $`(\mathrm{CP}^n)^{\iota} \times M^T` of
the fixed locus as a closed subspace of the Borel construction of {lean}`M`. -/
theorem isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm
    (f : F →[ι → sphere (0 : ℂ) 1] M) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (totalSpaceMap f ∘
      (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm) :=
  (isClosedEmbedding_totalSpaceMap f hf).comp (Homeomorph.isClosedEmbedding _)

/-- The Borel map $`(\mathrm{CP}^n)^{\iota} \times F \to ET_n \times_T M` of an equivariant map from
a space with trivial action commutes with the stage inclusions: on
$`(\mathrm{CP}^n)^{\iota} \times F` the stage inclusion is the product of the coordinatewise
inclusion $`(\mathrm{CP}^n)^{\iota} \to (\mathrm{CP}^{n+1})^{\iota}` with the identity of {lean}`F`.
-/
theorem torusBorelInclusion_totalSpaceMap_prodHomeomorphOfTrivial_symm
    (f : F →[ι → sphere (0 : ℂ) 1] M) (y : (ι → ComplexProjectiveSpace n) × F) :
    torusBorelInclusion ι n M (totalSpaceMap f
      ((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm y)) =
    totalSpaceMap f ((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι (n + 1))) hF).symm
      (Prod.map (fun b i ↦ inclusion n (b i)) id y)) := by
  rw [torusBorelInclusion_totalSpaceMap]
  congr 1
  rw [Homeomorph.eq_symm_apply, prodHomeomorphOfTrivial_torusBorelInclusion hF,
    Homeomorph.apply_symm_apply]

end Trivial

/-! ### The rank-zero torus -/

variable (ι n M) in
/-- *The Borel construction for the rank-zero torus.* When {lean}`ι` is empty the torus is trivial,
the model $`(\mathrm{CP}^n)^{\iota}` is a point, and the Borel construction $`ET_n \times_T M` is
homeomorphic to {lean}`M` by $`[x, v] \mapsto v`. -/
def torusBorelHomeomorphOfIsEmpty [IsEmpty ι] : TotalSpace M (TorusBorel ι n M) ≃ₜ M :=
  (prodHomeomorphOfTrivial _ fun t v ↦ by rw [Subsingleton.elim t 1, one_smul]).trans
    (Homeomorph.uniqueProd _ M)

/-- For the rank-zero torus, the homeomorphism of the Borel construction with {lean}`M` sends
$`[x, v]` to {lean}`v`. -/
@[simp]
theorem torusBorelHomeomorphOfIsEmpty_torusBorelMk [IsEmpty ι] (x : ET ι n) (v : M) :
    torusBorelHomeomorphOfIsEmpty ι n M (torusBorelMk x v) = v := by
  simp [torusBorelHomeomorphOfIsEmpty, torusBorelMk]

/-- For the rank-zero torus, the inverse of the homeomorphism of the Borel construction with
{lean}`M` sends {lean}`v` to the class $`[x, v]`, for any point {lean}`x` of the (one-point) model.
-/
theorem torusBorelHomeomorphOfIsEmpty_symm_apply [IsEmpty ι] (x : ET ι n) (v : M) :
    (torusBorelHomeomorphOfIsEmpty ι n M).symm v = torusBorelMk x v := by
  rw [Homeomorph.symm_apply_eq, torusBorelHomeomorphOfIsEmpty_torusBorelMk]

end TauCeti.ComplexProjectiveSpace
