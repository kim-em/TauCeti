/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Trivialization
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact homotopy sequence of a product projection

The projection $`B \times F \to B`
({name (full := CategoryTheory.CartesianMonoidalCategory.fst)}`CartesianMonoidalCategory.fst`
applied to $`B` and $`F`) is a Serre fibration ({name}`TauCeti.TopCat.mem_serreFibrations_fst`). Its
fibre over $`b` is $`F`, through $`(b, f) \mapsto f` ({name}`TauCeti.TopCat.fstFiberHomeomorph`),
and the fibre inclusion is the slice $`f \mapsto (b, f)` ({name}`TopCat.prodFiberInclusion`). This
file computes its exact homotopy sequence

$`\cdots \to \pi_{n+1}(B, b) \to \pi_n(F, f) \to \pi_n(B \times F, (b, f)) \to \pi_n(B, b) \to \cdots`.

* *The boundary map vanishes.* The slice $`b' \mapsto (b', f)` is a section of the projection
  through $`(b, f)`. Read through the boundary lifts of the exact sequence, a generalized loop
  $`\gamma` of $`B` at $`b` has the boundary lift $`(\gamma, f)`, which is at $`(b, f)` on the
  bottom face and over the boundary of the cube, so its top face is the constant loop. Hence the
  boundary map $`\partial : \pi_{n+1}(B, b) \to \pi_n(F, f)` is trivial
  ({forward}`TauCeti.TopCat.fibrationBoundary_fst`, and
  {forward}`TauCeti.TopCat.fibrationBoundaryOfHomeomorph_fst` with the fibre read as $`F`).
* *The sequence splits.* The slice $`f' \mapsto (b, f')` induces an injection
  $`\pi_n(F, f) \to \pi_n(B \times F, (b, f))`, split by the second projection
  ({forward}`TauCeti.TopCat.injective_homotopyGroupMap_prodFiberInclusion`), and the projection
  induces a surjection $`\pi_n(B \times F, (b, f)) \to \pi_n(B, b)`, split by the slice
  $`b' \mapsto (b', f)` ({forward}`TauCeti.TopCat.surjective_homotopyGroupMap_fst`). By exactness of
  the fibration sequence, the image of the first is the kernel of the second
  ({forward}`TauCeti.TopCat.mem_range_homotopyGroupMap_prodFiberInclusion_iff`). So the long exact
  sequence breaks into the split short exact sequences
  $`\pi_n(F) \hookrightarrow \pi_n(B \times F) \twoheadrightarrow \pi_n(B)`, of groups in positive
  degrees and of pointed sets in degree zero. They are the two coordinates of the product
  decomposition
  {name (scope := "TauCeti.Topology.Homotopy.HomotopyGroup.Product")}`HomotopyGroup.prodEquiv`.

The condition on the sides of the cube in a boundary lift is needed for the boundary map to land in
based classes. A lift of $`\gamma` prescribed only on the bottom face $`\{0\} \times I^N` may move
the point of $`F` along any path starting at $`f`. If that path ends at a point $`f' \ne f`, the top
face of the lift sends the boundary of $`I^N` to $`(b, f')`, off the base point $`(b, f)`, so it is
not a generalized loop at the base point ({forward}`TauCeti.TopCat.exists_lift_fst_apply_one_ne`).

## Main results

* {forward}`TauCeti.TopCat.fibrationBoundary_fst`,
  {forward}`TauCeti.TopCat.fibrationBoundaryOfHomeomorph_fst`: the boundary maps of the projection
  are trivial.
* {forward}`TauCeti.TopCat.injective_homotopyGroupMap_prodFiberInclusion`,
  {forward}`TauCeti.TopCat.surjective_homotopyGroupMap_fst`,
  {forward}`TauCeti.TopCat.mem_range_homotopyGroupMap_prodFiberInclusion_iff`: the split short exact
  sequences $`\pi_n(F) \hookrightarrow \pi_n(B \times F) \twoheadrightarrow \pi_n(B)`.
* {forward}`TauCeti.TopCat.exists_lift_fst_apply_one_ne`: a lift prescribed only on the bottom face
  need not have a based top face.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 4.41 and its proof.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Set unitInterval
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti.TopCat

variable {B F : TopCat.{u}} {N : Type*}

/-! ### The boundary map

The carrier of $`B \otimes F` in {name}`TopCat` is the product $`B \times F` (Mathlib's
{name}`TopCat.prodBinaryFan`), on which {lean}`fst B F` and {lean}`snd B F` are the two coordinate
projections, and {name (full := CategoryTheory.CartesianMonoidalCategory.lift)}`lift` applied to
$`g` and $`h` is $`x \mapsto (g x, h x)`. The proofs below use this by {name}`rfl` and through
{name}`Prod.ext` at the types $`B` and $`F`, as Mathlib's {name}`TopCat.tensor_apply` does.
-/

/-- *The boundary maps of a product projection vanish.* The boundary map of $`B \times F \to B` at a
point {lean}`e` of the fibre over {lean}`b` sends every class of $`\pi_{n+1}(B, b)` to the trivial
class. -/
@[simp]
theorem fibrationBoundary_fst [Finite N] {b : B} (e : (fst B F).fiber b)
    (a : HomotopyGroup (Option N) B b) :
    fibrationBoundary mem_serreFibrations_fst e a =
      (⟦GenLoop.const⟧ : HomotopyGroup N ((fst B F).fiber b) e) :=
  fibrationBoundary_eq_of_section mem_serreFibrations_fst
    (s := lift (𝟙 B) (TopCat.const (snd B F e.val))) (lift_fst _ _)
    (Prod.ext (α := B) (β := F) e.property.symm rfl) a

/-- *The boundary maps of a product projection vanish, read in {lean}`F`.* The boundary map
$`\pi_{n+1}(B, b) \to \pi_n(F, f)` of the projection $`B \times F \to B`, with its fibre over
{lean}`b` identified with {lean}`F`, sends every class to the class of the constant loop. -/
theorem fibrationBoundaryOfHomeomorph_fst [Finite N] {b : B} {e : (fst B F).fiber b} {f : F}
    (he : fstFiberHomeomorph F b e = f) (a : HomotopyGroup (Option N) B b) :
    fibrationBoundaryOfHomeomorph N mem_serreFibrations_fst (fstFiberHomeomorph F b) he a =
      (⟦GenLoop.const⟧ : HomotopyGroup N F f) := by
  rw [fibrationBoundaryOfHomeomorph_apply, fibrationBoundary_fst]
  exact HomotopyGroup.homeomorphEquivOfEq_mk_const _ he

/-! ### The split short exact sequences -/

/-- *The fibre injects.* The slice $`f' \mapsto (b, f')` induces an injection
$`\pi_n(F, f) \to \pi_n(B \times F, (b, f))` in every degree, split by the second projection. -/
theorem injective_homotopyGroupMap_prodFiberInclusion (b : B) (f : F) :
    Function.Injective (HomotopyGroup.map (N := N) (x := f)
      (TopCat.prodFiberInclusion B F b).hom rfl) :=
  Function.LeftInverse.injective (g := HomotopyGroup.map (N := N) (snd B F).hom
    (x := TopCat.prodFiberInclusion B F b f) (y := f)
    (ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_snd B F b) f))
    fun a ↦ HomotopyGroup.map_map_of_comp_eq_id _ _ rfl _
      (congrArg _root_.TopCat.Hom.hom (TopCat.prodFiberInclusion_snd B F b)) a

/-- *The projection is surjective on homotopy groups.* The projection $`B \times F \to B` induces a
surjection $`\pi_n(B \times F, (b, f)) \to \pi_n(B, b)` in every degree, split by the slice
$`b' \mapsto (b', f)`. -/
theorem surjective_homotopyGroupMap_fst (b : B) (f : F) :
    Function.Surjective (HomotopyGroup.map (N := N)
      (x := TopCat.prodFiberInclusion B F b f) (fst B F).hom
      (ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_fst B F b) f)) :=
  surjective_homotopyGroupMap_of_section (e := (⟨TopCat.prodFiberInclusion B F b f,
      ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_fst B F b) f⟩ : (fst B F).fiber b))
    (s := lift (𝟙 B) (TopCat.const f)) (lift_fst _ _)
    (TopCat.prodFiberInclusion_apply B F b f).symm

/-- *Exactness at $`\pi_n(B \times F)`.* A class of $`\pi_n(B \times F, (b, f))` comes from the
fibre {lean}`F`, through the slice $`f' \mapsto (b, f')`, exactly when its projection to
$`\pi_n(B, b)` is trivial. -/
theorem mem_range_homotopyGroupMap_prodFiberInclusion_iff [Finite N] (b : B) (f : F)
    {d : HomotopyGroup N ↑(B ⊗ F) (TopCat.prodFiberInclusion B F b f)} :
    d ∈ range (HomotopyGroup.map (N := N) (TopCat.prodFiberInclusion B F b).hom rfl) ↔
      HomotopyGroup.map (fst B F).hom
          (ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_fst B F b) f) d =
        (⟦GenLoop.const⟧ : HomotopyGroup N B b) :=
  mem_range_homotopyGroupMap_of_homeomorph_iff (e := (⟨TopCat.prodFiberInclusion B F b f,
      ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_fst B F b) f⟩ : (fst B F).fiber b))
    mem_serreFibrations_fst ((fstFiberHomeomorph_apply b _).trans
      (ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_snd B F b) f))
    (fun y ↦ (coe_fstFiberHomeomorph_symm_apply b y).symm) rfl

/-! ### Lifts prescribed on the bottom face only -/

/-- *A lift prescribed only on the bottom face need not be based on its top face.* If a point
{lean}`f'` of {lean}`F` other than {lean}`f` is joined to {lean}`f`, then every generalized loop
{lean}`γ` of {lean}`B` at {lean}`b` in dimension at least two ({lean}`N` nonempty, so that $`I^N`
has boundary points) has a lift along the projection $`B \times F \to B` which is at $`(b, f)` on
the bottom face $`\{0\} \times I^N`, but whose top face sends a point of the boundary of $`I^N` off
$`(b, f)`. -/
theorem exists_lift_fst_apply_one_ne [Nonempty N] {b : B} {f f' : F} (h : Joined f f')
    (hf' : f' ≠ f) (γ : Ω^ (Option N) B b) :
    ∃ G : C(I × I^N, ↑(B ⊗ F)),
      (∀ y, fst B F (G y) = γ ((piOptionEquivProdHomeomorph fun _ ↦ I).symm y)) ∧
        (∀ t, G (0, t) = TopCat.prodFiberInclusion B F b f) ∧
          ∃ t ∈ Cube.boundary N, G (1, t) ≠ TopCat.prodFiberInclusion B F b f := by
  let φ := piOptionEquivProdHomeomorph fun _ : Option N => I
  let G : C(I × I^N, ↑(B ⊗ F)) := ((γ : C(I^(Option N), B)).comp
    φ.symm.toContinuousMap).prodMk (h.somePath.toContinuousMap.comp ContinuousMap.fst)
  refine ⟨G, fun _ ↦ rfl, fun t ↦ (Prod.ext (α := B) (β := F)
    (GenLoop.apply_symm_of_mem_prodBoundary γ (Cube.mk_zero_mem_prodBoundary t))
    h.somePath.source).trans (TopCat.prodFiberInclusion_apply B F b f).symm, fun _ ↦ 0,
    ⟨Classical.arbitrary N, .inl rfl⟩, fun hG ↦ hf' ?_⟩
  exact h.somePath.target.symm.trans ((congrArg (snd B F) hG).trans
    (ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_snd B F b) f))

end TauCeti.TopCat
