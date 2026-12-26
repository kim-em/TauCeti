/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.Lifting.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre fibrations

A map $`p : E \to B` has the _homotopy lifting property_ with respect to a space $`A` when every
homotopy $`H : I \times A \to B` whose initial map lifts along $`p` to $`f : A \to E` lifts along
$`p` to a homotopy $`G : I \times A \to E` starting at $`f`. A _Serre fibration_ is a map with the
homotopy lifting property with respect to every disk $`D^n`. Equivalently, it has the right lifting
property with respect to the inclusions $`\iota_0 : D^n \longrightarrow D^n \otimes I` of the disks
as the bottoms of their cylinders, and this is how {forward}`TauCeti.TopCat.serreFibrations` is
defined, as a {name (full := CategoryTheory.MorphismProperty)}`MorphismProperty` of {name}`TopCat`.
Defining it as a right lifting property makes Mathlib's general theory of lifting properties apply:
Serre fibrations contain the isomorphisms, are closed under composition, retracts and products, and
are stable under base change.

The homotopy lifting property itself, {name}`TauCeti.HasHomotopyLiftingProperty`, is in
{module}`TauCeti.Topology.Homotopy.Lifting.Basic`. Since the closed unit ball of $`\mathbb{R}^n` is
homeomorphic to the cube $`I^n`, a Serre fibration is equivalently a map with the homotopy lifting
property with respect to every cube ({forward}`TauCeti.TopCat.mem_serreFibrations_iff_cube`); cubes
are the convenient test spaces for subdivision arguments.

A map of fibrations is a commutative square, and it induces maps between the fibres
({name}`CategoryTheory.CommSq.fiberMap`, in {module}`TauCeti.Topology.Category.TopCat.Fiber`). The
base change of a fibration along a map $`g : B' \longrightarrow B` is again a fibration
({forward}`TauCeti.TopCat.mem_serreFibrations_pullbackFst`), with the same fibres
({name}`TopCat.Hom.fiberPullbackFstIso`, in {module}`TauCeti.Topology.Category.TopCat.Pullback`).

## Main declarations

* {forward}`TauCeti.TopCat.serreFibrations`: Serre fibrations, the right lifting property with
  respect to the inclusions $`\iota_0 : D^n \longrightarrow D^n \otimes I`.
* {forward}`TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations`: a Serre fibration lifts paths.
  In particular a point joined in the base to a point with path-connected fibre is joined to it in
  the total space ({forward}`TauCeti.TopCat.joined_of_mem_serreFibrations`), so the total space is
  path-connected when the base and one fibre are
  ({forward}`TauCeti.TopCat.pathConnectedSpace_of_mem_serreFibrations`), and a point of the base
  joined to the image has a nonempty fibre
  ({forward}`TauCeti.TopCat.nonempty_fiber_of_mem_serreFibrations`).
* {forward}`TauCeti.TopCat.mem_serreFibrations_iff` and
  {forward}`TauCeti.TopCat.mem_serreFibrations_iff_cube`: Serre fibrations are the maps with the
  homotopy lifting property for every disk, equivalently for every cube. In particular they lift
  homotopies of paths
  ({forward}`TauCeti.TopCat.hasHomotopyLiftingProperty_unitInterval_of_mem_serreFibrations`).
* {forward}`IsCoveringMap.mem_serreFibrations` and
  {forward}`TauCeti.TopCat.mem_serreFibrations_fst`: covering maps and product projections are Serre
  fibrations.
* {forward}`TauCeti.TopCat.mem_serreFibrations_pullbackFst`: the base change of a Serre fibration is
  a Serre fibration.
* {forward}`TauCeti.TopCat.mem_serreFibrations_restrictPreimage`: the restriction of a Serre
  fibration over a subset of the base is a Serre fibration.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, the homotopy lifting property and the definition of a fibration.
* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951).
* The definition of {forward}`TauCeti.TopCat.serreFibrations` as the right lifting property with
  respect to a family of morphisms follows Mathlib's
  {name (scope := "Mathlib.AlgebraicTopology.Quasicategory.InnerFibration")}`SSet.innerFibrations`.
-/

public section

noncomputable section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  unitInterval

universe u

namespace TauCeti.TopCat

variable {A E B : TopCat.{u}}

/-- A morphism {lean}`p` of {name}`TopCat` has the right lifting property with respect to the
inclusion $`\iota_0 : A \longrightarrow A \otimes I` of {lean}`A` as the bottom of its cylinder
exactly when it has the homotopy lifting property with respect to {lean}`A`. -/
theorem hasLiftingProperty_ι₀_iff {p : E ⟶ B} :
    HasLiftingProperty (TopCat.ι₀ : A ⟶ A ⊗ TopCat.I) p ↔ HasHomotopyLiftingProperty p A := by
  -- `TopCat.I` is a universe lift of `I`, and the cylinder `A ⊗ I` has the interval second.  The
  -- carrier of `A ⊗ I` is only definitionally `A × I`, so both maps are typed through that product.
  let φ : C(I × A, ↑(A ⊗ TopCat.I)) :=
    ⟨fun x ↦ ((x.2, TopCat.I.homeomorph.symm x.1) : ↑A × ↑TopCat.I), by fun_prop⟩
  let ψ : C(↑(A ⊗ TopCat.I), I × A) :=
    (⟨fun x ↦ (TopCat.I.homeomorph x.2, x.1), by fun_prop⟩ : C(↑A × ↑TopCat.I, I × A))
  -- Every remaining step only evaluates morphisms on points of the cylinder.  Those values agree
  -- definitionally: `ι₀ a` is `(a, I.homeomorph.symm 0)`, and `φ` and `ψ` are mutually inverse
  -- because `I.homeomorph` is the universe lift `ULift.down`.
  constructor
  · intro h f H hH
    let top : A ⟶ E := TopCat.ofHom f
    let bot : A ⊗ TopCat.I ⟶ B := TopCat.ofHom (H.comp ψ)
    have sq : CommSq top TopCat.ι₀ p bot := ⟨by ext a; exact (hH a).symm⟩
    refine ⟨sq.lift.hom.comp φ, funext fun x ↦ ?_, fun a ↦ ?_⟩
    · exact ConcreteCategory.congr_hom sq.fac_right (φ x)
    · exact ConcreteCategory.congr_hom sq.fac_left a
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨G, hG, hG₀⟩ := h f.hom (g.hom.comp φ) fun a ↦
      (ConcreteCategory.congr_hom sq.w a).symm
    exact ⟨⟨{ l := TopCat.ofHom (G.comp ψ)
              fac_left := by ext a; exact hG₀ a
              fac_right := by ext x; exact congrFun hG (ψ x) }⟩⟩

/-- *Serre fibrations*: the morphisms of {name}`TopCat` with the right lifting property with respect
to the inclusions $`\iota_0 : D^n \longrightarrow D^n \otimes I` of the disks as the bottoms of
their cylinders, that is, with the homotopy lifting property with respect to every disk. -/
def serreFibrations : MorphismProperty TopCat.{u} :=
  (ofHoms fun n : ℕ ↦ (TopCat.ι₀ : TopCat.disk.{u} n ⟶ TopCat.disk n ⊗ TopCat.I)).rlp

instance : serreFibrations.{u}.IsMultiplicative := by unfold serreFibrations; infer_instance

instance : serreFibrations.{u}.RespectsIso := by unfold serreFibrations; infer_instance

instance : serreFibrations.{u}.IsStableUnderBaseChange := by
  unfold serreFibrations; infer_instance

instance : serreFibrations.{u}.IsStableUnderRetracts := by unfold serreFibrations; infer_instance

instance (J : Type*) : serreFibrations.{u}.IsStableUnderProductsOfShape J := by
  unfold serreFibrations; infer_instance

/-- A morphism is a Serre fibration exactly when it has the right lifting property with respect to
every inclusion $`\iota_0 : D^n \longrightarrow D^n \otimes I`. -/
theorem mem_serreFibrations_iff_hasLiftingProperty {p : E ⟶ B} :
    serreFibrations p ↔
      ∀ n : ℕ, HasLiftingProperty (TopCat.ι₀ : TopCat.disk.{u} n ⟶ TopCat.disk n ⊗ TopCat.I) p :=
  ⟨fun h n ↦ h _ (ofHoms.mk n), by rintro h _ _ _ ⟨n⟩; exact h n⟩

/-- A morphism is a Serre fibration exactly when it has the homotopy lifting property with respect
to the closed unit ball of $`\mathbb{R}^n` for every $`n`. -/
theorem mem_serreFibrations_iff {p : E ⟶ B} :
    serreFibrations p ↔ ∀ n : ℕ,
      HasHomotopyLiftingProperty p (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [mem_serreFibrations_iff_hasLiftingProperty]
  refine forall_congr' fun n ↦ ?_
  rw [hasLiftingProperty_ι₀_iff]
  -- `TopCat.disk n` is the universe lift of the closed unit ball
  exact (Homeomorph.ulift : ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ _)
    |>.hasHomotopyLiftingProperty_iff

/-- A morphism is a Serre fibration exactly when it has the homotopy lifting property with respect
to the cube $`I^n` for every $`n`. -/
theorem mem_serreFibrations_iff_cube {p : E ⟶ B} :
    serreFibrations p ↔ ∀ n : ℕ, HasHomotopyLiftingProperty p (Fin n → I) := by
  rw [mem_serreFibrations_iff]
  refine forall_congr' fun n ↦ ?_
  obtain ⟨e⟩ := nonempty_homeomorph_cube_closedBall (EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at e
  exact e.hasHomotopyLiftingProperty_iff.symm

/-- A morphism with the homotopy lifting property with respect to every space in its universe is a
Serre fibration. -/
theorem mem_serreFibrations_of_hasHomotopyLiftingProperty {p : E ⟶ B}
    (h : ∀ (A : Type u) [TopologicalSpace A], HasHomotopyLiftingProperty p A) :
    serreFibrations p :=
  mem_serreFibrations_iff_hasLiftingProperty.2 fun _ ↦ hasLiftingProperty_ι₀_iff.2 (h _)

/-- A Serre fibration lifts paths: a path in {lean}`B` starting at {lean}`p e` lifts to a path in
{lean}`E` starting at {lean}`e`. -/
theorem exists_path_lift_of_mem_serreFibrations {p : E ⟶ B} (hp : serreFibrations p) {e : E}
    {b : B} (γ : Path (p e) b) : ∃ Γ : C(I, E), Γ 0 = e ∧ p ∘ Γ = γ :=
  (mem_serreFibrations_iff_cube.1 hp 0).exists_path_lift γ

/-- A Serre fibration has the homotopy lifting property with respect to the interval: it lifts
homotopies of paths. -/
theorem hasHomotopyLiftingProperty_unitInterval_of_mem_serreFibrations {p : E ⟶ B}
    (hp : serreFibrations p) : HasHomotopyLiftingProperty p I :=
  (mem_serreFibrations_iff_cube.1 hp 1).of_homeomorph (Homeomorph.funUnique (Fin 1) I).symm

/-- *Path lifting into a path-connected fibre.* If the fibre of a Serre fibration {lean}`p` over
{lean}`p y` is path-connected, then a point {lean}`x` whose projection is joined to {lean}`p y` is
joined to {lean}`y`. -/
theorem joined_of_mem_serreFibrations {p : E ⟶ B} (hp : serreFibrations p) {x y : E}
    [PathConnectedSpace (p.fiber (p y))] (h : Joined (p x) (p y)) : Joined x y := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp h.somePath
  have hΓ1 : p (Γ 1) = p y := (congrFun hΓ 1).trans h.somePath.target
  exact Joined.trans ⟨⟨Γ, hΓ0, rfl⟩⟩ ((PathConnectedSpace.joined (⟨Γ 1, hΓ1⟩ : p.fiber (p y))
    ⟨y, rfl⟩).map continuous_subtypeVal)

/-- *The total space is path-connected when the base and one fibre are.* For a Serre fibration
$`p : E \to B` over a path-connected base, if the fibre over {lean}`b` is path-connected, then so is
{lean}`E`: a path from the projection of a point of {lean}`E` to {lean}`b` lifts to a path from that
point into the fibre over {lean}`b`. -/
theorem pathConnectedSpace_of_mem_serreFibrations {p : E ⟶ B} (hp : serreFibrations p) (b : B)
    [PathConnectedSpace B] [PathConnectedSpace (p.fiber b)] : PathConnectedSpace E := by
  obtain ⟨⟨y, hy⟩⟩ := (inferInstance : Nonempty (p.fiber b))
  obtain rfl : p y = b := Set.mem_singleton_iff.1 hy
  refine ⟨⟨y⟩, fun x z ↦ ?_⟩
  exact (joined_of_mem_serreFibrations hp (PathConnectedSpace.joined (p x) (p y))).trans
    (joined_of_mem_serreFibrations hp (PathConnectedSpace.joined (p z) (p y))).symm

/-- *Lifting the end point of a path.* If a point {lean}`b` of the base of a Serre fibration
{lean}`p` is joined to a point of the image of {lean}`p`, then the fibre of {lean}`p` over {lean}`b`
is nonempty. -/
theorem nonempty_fiber_of_mem_serreFibrations {p : E ⟶ B} (hp : serreFibrations p) {x : E}
    {b : B} (h : Joined (p x) b) : Nonempty (p.fiber b) := by
  obtain ⟨Γ, -, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp h.somePath
  exact ⟨⟨Γ 1, (congrFun hΓ 1).trans h.somePath.target⟩⟩

/-- The restriction $`p^{-1}(t) \to t` of a Serre fibration {lean}`p` over any subset {lean}`t` of
the base is a Serre fibration. -/
theorem mem_serreFibrations_restrictPreimage {p : E ⟶ B} (hp : serreFibrations p) (t : Set B) :
    serreFibrations (TopCat.ofHom (p.hom.restrictPreimage t) :
      TopCat.of (p ⁻¹' t) ⟶ TopCat.of t) :=
  mem_serreFibrations_iff.2 fun n ↦ (mem_serreFibrations_iff.1 hp n).restrictPreimage t

/-- The projection $`B \otimes F \longrightarrow B` is a Serre fibration. -/
theorem mem_serreFibrations_fst {B F : TopCat.{u}} : serreFibrations (fst B F) :=
  -- the underlying function of `fst B F` is `Prod.fst` on the carrier `B × F` of `B ⊗ F`
  mem_serreFibrations_of_hasHomotopyLiftingProperty fun A _ ↦
    hasHomotopyLiftingProperty_fst (B := B) F A

/-- The base change $`\{(b', e) \mid g(b') = p(e)\} \longrightarrow B'` of a Serre fibration
{lean}`p` along any map $`g : B' \longrightarrow B` is a Serre fibration. -/
theorem mem_serreFibrations_pullbackFst {B' : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
    (g : B' ⟶ B) : serreFibrations (TopCat.pullbackFst g p) :=
  serreFibrations.of_isPullback (TopCat.isPullback_pullbackSnd_pullbackFst g p) hp

end TauCeti.TopCat

/-- A covering map is a Serre fibration. -/
theorem IsCoveringMap.mem_serreFibrations {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) :
    TauCeti.TopCat.serreFibrations p :=
  TauCeti.TopCat.mem_serreFibrations_of_hasHomotopyLiftingProperty fun A _ ↦
    hp.hasHomotopyLiftingProperty A
