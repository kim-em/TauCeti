/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.Automorphism
public import TauCeti.GroupTheory.GroupAlgGeom.FreeVariables
public import TauCeti.GroupTheory.GroupAlgGeom.Lift.Basic
public import TauCeti.GroupTheory.GroupAlgGeom.Separated
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatibility and lifts in terms of coordinate groups

Let $`S \subseteq G[X]` and $`T \subseteq G[X \sqcup Y]` be systems of equations over $`G`, with
solutions sought in a group $`H` receiving the coefficients through a group homomorphism $`\iota`
from $`G` to $`H`. The system $`S \cup T` in the variables $`X \sqcup Y` is
{forward}`TauCeti.GroupAlgGeom.Lift.jointSystem` with arguments S and T, the union of $`T` with $`S`
read in the variables $`X \sqcup Y`. The inclusion of the variables $`X` induces a $`G`-homomorphism
of coordinate groups {forward}`TauCeti.GroupAlgGeom.Lift.coordGroupMap` with arguments ι, S and T,
of type $`G_{R(S)} \to G_{R(S \cup T)}`.

* $`T` is compatible with $`S` if and only if every $`G`-homomorphism $`G_{R(S)} \to H` extends
  along {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` to
  $`G_{R(S \cup T)}`; the map
  {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` is then injective
  (\[IFT\], Proposition 2).
* $`T` admits an $`S`-lift if and only if
  {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` has a left inverse
  $`G`-homomorphism, a retraction of $`G_{R(S \cup T)}` onto $`G_{R(S)}`; these retractions
  correspond, by their values on the variables $`Y`, to the solutions of $`T` at the generic point
  of $`S` (\[IFT\], Lemma 40 and Proposition 3).
* Lifts compose: if $`T(X, Y)` admits an $`S`-lift $`Y(X)` and $`T'(X, Y, Z)` admits an
  $`(S \cup T)`-lift $`Z(X, Y)`, then $`(Y(X), Z(X, Y(X)))` is an $`S`-lift of $`T \cup T'`, where
  $`Z(X, Y(X))` is the image of $`Z(X, Y)` under the left inverse of
  {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` determined by $`Y(X)`.

## Main definitions

* {forward}`TauCeti.GroupAlgGeom.Lift.jointSystem` with arguments S and T: the system $`S \cup T` in
  the variables $`X \sqcup Y`.
* {forward}`TauCeti.GroupAlgGeom.Lift.coordGroupMap` with arguments ι, S and T: the canonical map
  $`G_{R(S)} \to G_{R(S \cup T)}`.
* {forward}`TauCeti.GroupAlgGeom.Lift.extensionEquiv` with arguments T, hK and φ: for a group $`K`
  separated by $`H` over $`G` and a $`G`-homomorphism $`\varphi : G_{R(S)} \to K`, the extensions of
  $`\varphi` along {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` to
  $`G_{R(S \cup T)}` correspond, by their values on $`Y`, to the solutions of $`T` in $`K` at the
  image under $`\varphi` of the generic point of $`S`.
* {forward}`TauCeti.GroupAlgGeom.Lift.retractionEquiv` with arguments ι, S and T: the left inverses
  of {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` correspond, by their
  values on $`Y`, to the solutions of $`T` at the generic point of $`S` (\[IFT\], Lemma 40).

## Main results

* {forward}`TauCeti.GroupAlgGeom.Lift.isCompatible_iff_forall_exists_gHom`: compatibility as
  extension of homomorphisms.
* {forward}`TauCeti.GroupAlgGeom.Lift.IsCompatible.coordGroupMap_injective`: for a compatible system
  the canonical map of coordinate groups is injective. Together with the previous result this is
  \[IFT\], Proposition 2, which characterises compatibility by the embedding and the extension of
  homomorphisms.
* {forward}`TauCeti.GroupAlgGeom.Lift.hasLift_iff_exists_gHom`: lifts as left inverses of
  {forward (full := TauCeti.GroupAlgGeom.Lift.coordGroupMap)}`coordGroupMap` (\[IFT\], Proposition
  3).
* {forward}`TauCeti.GroupAlgGeom.Lift.sumElim_mem_V_image_jointSystem`,
  {forward}`TauCeti.GroupAlgGeom.Lift.HasLift.trans`: composition of lifts.

## References

* \[IFT\] O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra
  290 (2005), §6, Lemmas 36–40 and Propositions 2–3.
* \[LIFT\] O. Kharlampovich, A. Myasnikov, *Algebraic geometry over free groups: lifting solutions
  into generic points*, Contemp. Math. 378 (2005), §2, Propositions 2.5 and 2.8.
-/

public section

namespace TauCeti.GroupAlgGeom.Lift

open Monoid.Coprod

variable {G H X Y : Type*} [Group G] [Group H]

section Defs

variable (ι : G →* H) (S : Set (GX G X)) (T : Set (GX G (X ⊕ Y)))

/-- The system $`S(X) = 1 \land T(X, Y) = 1` in the variables $`X \sqcup Y`: the equations of
{lean}`S`, read in $`G[X \sqcup Y]`, together with those of {lean}`T`. -/
def jointSystem : Set (GX G (X ⊕ Y)) :=
  addFreeVars Y S ∪ T

theorem jointSystem_def : jointSystem S T = addFreeVars Y S ∪ T := (rfl)

variable {S T} in
@[simp]
theorem mem_jointSystem {w : GX G (X ⊕ Y)} :
    w ∈ jointSystem S T ↔ w ∈ addFreeVars Y S ∨ w ∈ T := Iff.rfl

@[simp]
theorem jointSystem_empty_left : jointSystem (∅ : Set (GX G X)) T = T := by
  simp [jointSystem_def, addFreeVars_def]

@[simp]
theorem jointSystem_empty_right : jointSystem S (∅ : Set (GX G (X ⊕ Y))) = addFreeVars Y S :=
  Set.union_empty _

variable {ι} in
/-- The solutions of $`S \cup T` are the solutions of {lean}`T` whose {lean}`X`-coordinates solve
{lean}`S`. -/
@[simp]
theorem V_jointSystem : V ι (jointSystem S T) = (· ∘ Sum.inl) ⁻¹' V ι S ∩ V ι T := by
  rw [jointSystem_def, V_union, V_addFreeVars]

variable {ι S T} in
/-- A point solves $`S \cup T` exactly when it solves {lean}`T` and its {lean}`X`-coordinates solve
{lean}`S`. -/
theorem mem_V_jointSystem {v : X ⊕ Y → H} : v ∈ V ι (jointSystem S T) ↔
    v ∘ Sum.inl ∈ V ι S ∧ v ∈ V ι T := by
  rw [V_jointSystem, Set.mem_inter_iff, Set.mem_preimage]

/-- The canonical {lean}`G`-homomorphism $`G_{R(S)} \to G_{R(S \cup T)}` of coordinate groups
induced by the inclusion of the variables {lean}`X` into $`X \sqcup Y`: the embedding of $`G_{R(S)}`
into the coordinate group of {lean}`S` with the free variables {lean}`Y`, followed by the quotient
map onto $`G_{R(S \cup T)}`. -/
def coordGroupMap : GHom (CoordGroup.coeff ι S) (CoordGroup.coeff ι (jointSystem S T)) :=
  (CoordGroup.homOfVSubset <| by
    rw [jointSystem_def]
    exact V_antitone ι Set.subset_union_left).comp (CoordGroup.inclFreeVarsHom ι Y S)

end Defs

variable {ι : G →* H} {S : Set (GX G X)} {T : Set (GX G (X ⊕ Y))}

/-- The canonical map of coordinate groups sends the class of a word $`w(X)` to the class of the
same word, read in the variables $`X \sqcup Y`. -/
@[simp]
theorem coordGroupMap_mk (w : GX G X) : coordGroupMap ι S T (w : CoordGroup ι S) =
    ((inclFreeVars G X Y w : GX G (X ⊕ Y)) : CoordGroup ι (jointSystem S T)) := by
  simp [coordGroupMap]

/-- The canonical map of coordinate groups sends the generic point of {lean}`S` to the
{lean}`X`-coordinates of the generic point of $`S \cup T`. -/
@[simp]
theorem coordGroupMap_genericPoint (x : X) : coordGroupMap ι S T (CoordGroup.genericPoint ι S x) =
    CoordGroup.genericPoint ι (jointSystem S T) (Sum.inl x) := by
  simp [CoordGroup.genericPoint_apply]

@[simp]
theorem coordGroupMap_comp_genericPoint :
    coordGroupMap ι S T ∘ CoordGroup.genericPoint ι S =
      CoordGroup.genericPoint ι (jointSystem S T) ∘ Sum.inl :=
  funext coordGroupMap_genericPoint

/-- Evaluation at a solution {lean}`v` of $`S \cup T` restricts along {name}`coordGroupMap` to
evaluation at the {lean}`X`-coordinates of {lean}`v`. -/
@[simp]
theorem evalGHom_coordGroupMap {v : X ⊕ Y → H} (hv : v ∈ V ι (jointSystem S T))
    (q : CoordGroup ι S) :
    CoordGroup.evalGHom v hv (coordGroupMap ι S T q) =
      CoordGroup.evalGHom (v ∘ Sum.inl) (mem_V_jointSystem.1 hv).1 q := by
  induction q using QuotientGroup.induction_on
  simp

@[simp]
theorem evalGHom_comp_coordGroupMap {v : X ⊕ Y → H} (hv : v ∈ V ι (jointSystem S T)) :
    (CoordGroup.evalGHom v hv).comp (coordGroupMap ι S T) =
      CoordGroup.evalGHom (v ∘ Sum.inl) (mem_V_jointSystem.1 hv).1 :=
  GHom.ext fun _ => by simp

/-- Evaluation at a solution {lean}`p` of $`S \cup T` in a group separated by {lean}`H` restricts
along {name}`coordGroupMap` to evaluation at the {lean}`X`-coordinates of {lean}`p`. -/
@[simp]
theorem evalGHomOfIsSeparatedBy_coordGroupMap {K : Type*} [Group K] {κ : G →* K}
    (hK : IsSeparatedBy κ ι) {p : X ⊕ Y → K} (hp : p ∈ V κ (jointSystem S T))
    (q : CoordGroup ι S) :
    CoordGroup.evalGHomOfIsSeparatedBy hK p hp (coordGroupMap ι S T q) =
      CoordGroup.evalGHomOfIsSeparatedBy hK (p ∘ Sum.inl) (mem_V_jointSystem.1 hp).1 q := by
  induction q using QuotientGroup.induction_on
  simp

@[simp]
theorem evalGHomOfIsSeparatedBy_comp_coordGroupMap {K : Type*} [Group K] {κ : G →* K}
    (hK : IsSeparatedBy κ ι) {p : X ⊕ Y → K} (hp : p ∈ V κ (jointSystem S T)) :
    (CoordGroup.evalGHomOfIsSeparatedBy hK p hp).comp (coordGroupMap ι S T) =
      CoordGroup.evalGHomOfIsSeparatedBy hK (p ∘ Sum.inl) (mem_V_jointSystem.1 hp).1 :=
  GHom.ext fun _ => by simp

/-- Restricting a {lean}`G`-homomorphism $`G_{R(S \cup T)} \to K` into a group separated by
{lean}`H` along {name}`coordGroupMap` restricts the corresponding solution of $`S \cup T` in
{lean}`K` to its {lean}`X`-coordinates. -/
@[simp]
theorem homEquivOfIsSeparatedBy_comp_coordGroupMap {K : Type*} [Group K] {κ : G →* K}
    (hK : IsSeparatedBy κ ι) (φ : GHom (CoordGroup.coeff ι (jointSystem S T)) κ) :
    (CoordGroup.homEquivOfIsSeparatedBy hK S (φ.comp (coordGroupMap ι S T)) : X → K) =
      (CoordGroup.homEquivOfIsSeparatedBy hK (jointSystem S T) φ : X ⊕ Y → K) ∘ Sum.inl := by
  funext x
  simp

/-- Restricting a {lean}`G`-homomorphism $`G_{R(S \cup T)} \to H` along {name}`coordGroupMap`
restricts the corresponding solution of $`S \cup T` to its {lean}`X`-coordinates. -/
@[simp]
theorem homEquiv_comp_coordGroupMap (φ : GHom (CoordGroup.coeff ι (jointSystem S T)) ι) :
    (CoordGroup.homEquiv ι S (φ.comp (coordGroupMap ι S T)) : X → H) =
      (CoordGroup.homEquiv ι (jointSystem S T) φ : X ⊕ Y → H) ∘ Sum.inl := by
  simpa only [CoordGroup.homEquivOfIsSeparatedBy_self] using
    homEquivOfIsSeparatedBy_comp_coordGroupMap (IsDiscriminatedBy.self ι).isSeparatedBy φ

/-! ### Extensions along the canonical map -/

/-- A {lean}`G`-homomorphism {lean}`ρ` out of the coordinate group of $`S \cup T` restricts along
{name}`coordGroupMap` to a {lean}`G`-homomorphism {lean}`φ` out of the coordinate group of {lean}`S`
exactly when {lean}`ρ` and {lean}`φ` agree on the {lean}`X`-coordinates of the generic points. -/
theorem comp_coordGroupMap_eq_iff {K : Type*} [Group K] {κ : G →* K}
    {ρ : GHom (CoordGroup.coeff ι (jointSystem S T)) κ} {φ : GHom (CoordGroup.coeff ι S) κ} :
    ρ.comp (coordGroupMap ι S T) = φ ↔
      ∀ x, ρ (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inl x)) =
        φ (CoordGroup.genericPoint ι S x) :=
  ⟨fun h x => by simpa using DFunLike.congr_fun h (CoordGroup.genericPoint ι S x),
    fun h => CoordGroup.gHom_ext fun x => by simpa [CoordGroup.genericPoint_apply] using h x⟩

/-- If a {lean}`G`-homomorphism {lean}`ρ` out of the coordinate group of $`S \cup T` restricts along
{name}`coordGroupMap` to {lean}`φ`, then the image under {lean}`φ` of the generic point of
{lean}`S`, together with the values of {lean}`ρ` on the variables {lean}`Y`, is a solution of
{lean}`T`. -/
theorem sumElim_comp_genericPoint_mem_V_of_comp_eq {K : Type*} [Group K] {κ : G →* K}
    {ρ : GHom (CoordGroup.coeff ι (jointSystem S T)) κ} {φ : GHom (CoordGroup.coeff ι S) κ}
    (hρ : ρ.comp (coordGroupMap ι S T) = φ) : Sum.elim (φ ∘ CoordGroup.genericPoint ι S)
      (fun y => ρ (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inr y))) ∈ V κ T := by
  -- The point is the image under `ρ` of the generic point of `S ∪ T`.
  have h : Sum.elim (φ ∘ CoordGroup.genericPoint ι S)
      (fun y => ρ (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inr y))) =
        ρ ∘ CoordGroup.genericPoint ι (jointSystem S T) :=
    funext <| Sum.forall.2 ⟨fun x => (comp_coordGroupMap_eq_iff.1 hρ x).symm, fun _ => rfl⟩
  rw [h]
  exact (mem_V_jointSystem.1 (ρ.comp_mem_V (CoordGroup.genericPoint_mem_V _))).2

section Extension

variable (T) {K : Type*} [Group K] {κ : G →* K} (hK : IsSeparatedBy κ ι)
  (φ : GHom (CoordGroup.coeff ι S) κ)

/-- Let {lean}`K` be separated by {lean}`H` over {lean}`G` and {lean}`φ` a {lean}`G`-homomorphism
from the coordinate group of {lean}`S` to {lean}`K`. The extensions of {lean}`φ` along
{name}`coordGroupMap` to the coordinate group of $`S \cup T` correspond, by their values on the
variables {lean}`Y`, to the solutions of {lean}`T` in {lean}`K` at the image under {lean}`φ` of the
generic point of {lean}`S`. -/
def extensionEquiv :
    {ρ : GHom (CoordGroup.coeff ι (jointSystem S T)) κ // ρ.comp (coordGroupMap ι S T) = φ} ≃
      {w : Y → K // Sum.elim (φ ∘ CoordGroup.genericPoint ι S) w ∈ V κ T} where
  toFun ρ := ⟨fun y => ρ.val (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inr y)),
    sumElim_comp_genericPoint_mem_V_of_comp_eq ρ.property⟩
  invFun w := ⟨CoordGroup.evalGHomOfIsSeparatedBy hK _
      (mem_V_jointSystem.2 ⟨φ.comp_mem_V (CoordGroup.genericPoint_mem_V S), w.property⟩),
    comp_coordGroupMap_eq_iff.2 fun x => by simp⟩
  left_inv ρ := Subtype.ext <| CoordGroup.gHom_ext <| Sum.forall.2
    ⟨fun x => by simpa [CoordGroup.genericPoint_apply] using
      (comp_coordGroupMap_eq_iff.1 ρ.property x).symm,
      fun y => by simp [CoordGroup.genericPoint_apply]⟩
  right_inv w := Subtype.ext <| funext fun y => by simp

variable {T φ}

@[simp]
theorem extensionEquiv_apply_coe (ρ) (y : Y) :
    (extensionEquiv T hK φ ρ : Y → K) y =
      ρ.val (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inr y)) := (rfl)

@[simp]
theorem extensionEquiv_symm_apply_mk (w) (u : GX G (X ⊕ Y)) :
    ((extensionEquiv T hK φ).symm w).val (u : CoordGroup ι (jointSystem S T)) =
      eval κ (Sum.elim (φ ∘ CoordGroup.genericPoint ι S) w) u :=
  CoordGroup.evalGHomOfIsSeparatedBy_mk hK _ u

@[simp]
theorem extensionEquiv_symm_apply_genericPoint (w) (z : X ⊕ Y) :
    ((extensionEquiv T hK φ).symm w).val (CoordGroup.genericPoint ι (jointSystem S T) z) =
      Sum.elim (φ ∘ CoordGroup.genericPoint ι S) w z := by
  simp [CoordGroup.genericPoint_apply]

@[simp]
theorem extensionEquiv_symm_comp_coordGroupMap (w) :
    ((extensionEquiv T hK φ).symm w).val.comp (coordGroupMap ι S T) = φ :=
  ((extensionEquiv T hK φ).symm w).property

end Extension

/-! ### Compatibility -/

/-- A system {lean}`T` is compatible with {lean}`S` if and only if every {lean}`G`-homomorphism from
the coordinate group of {lean}`S` to {lean}`H` extends along {name}`coordGroupMap` to the coordinate
group of $`S \cup T`. -/
theorem isCompatible_iff_forall_exists_gHom : IsCompatible ι S T ↔
    ∀ α : GHom (CoordGroup.coeff ι S) ι, ∃ α' : GHom (CoordGroup.coeff ι (jointSystem S T)) ι,
      α'.comp (coordGroupMap ι S T) = α := by
  rw [isCompatible_iff]
  refine ⟨fun h α => ?_, fun h v hv => ?_⟩
  · -- Extend the solution `α ∘ μ` of `S` to a solution of `T`, then extend `α` along it.
    obtain ⟨w, hw⟩ := h _ (α.comp_mem_V (CoordGroup.genericPoint_mem_V S))
    exact ⟨_, ((extensionEquiv T (IsDiscriminatedBy.self ι).isSeparatedBy α).symm ⟨w, hw⟩).property⟩
  · -- An extension of evaluation at `v` gives a solution of `T` over `v`.
    obtain ⟨α', hα'⟩ := h (CoordGroup.evalGHom v hv)
    have hT := sumElim_comp_genericPoint_mem_V_of_comp_eq hα'
    rw [CoordGroup.evalGHom_comp_genericPoint] at hT
    exact ⟨_, hT⟩

/-- If {lean}`T` is compatible with {lean}`S`, the canonical map {name}`coordGroupMap` from the
coordinate group of {lean}`S` to the coordinate group of $`S \cup T` is injective. -/
theorem IsCompatible.coordGroupMap_injective (h : IsCompatible ι S T) :
    Function.Injective (coordGroupMap ι S T) := by
  -- A nontrivial element of the kernel would survive some `α`, which extends along the map.
  refine (injective_iff_map_eq_one (coordGroupMap ι S T)).2 fun q hq => by_contra fun hq₁ => ?_
  obtain ⟨α, hα⟩ := (isSeparatedBy_def _ _).1 (CoordGroup.isSeparatedBy_coeff S) q hq₁
  obtain ⟨α', rfl⟩ := isCompatible_iff_forall_exists_gHom.1 h α
  exact hα (by simp [hq])

/-! ### Lifts as retractions -/

/-- A {lean}`G`-homomorphism {lean}`ρ` from the coordinate group of $`S \cup T` to the coordinate
group of {lean}`S` is a left inverse of {name}`coordGroupMap` exactly when it sends the
{lean}`X`-coordinates of the generic point of $`S \cup T` to the generic point of {lean}`S`. -/
theorem comp_coordGroupMap_eq_id_iff
    {ρ : GHom (CoordGroup.coeff ι (jointSystem S T)) (CoordGroup.coeff ι S)} :
    ρ.comp (coordGroupMap ι S T) = GHom.id _ ↔
      ∀ x, ρ (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inl x)) =
        CoordGroup.genericPoint ι S x := by
  simp [comp_coordGroupMap_eq_iff]

section Retraction

variable (ι S T)

/-- The left inverses of {name}`coordGroupMap`, which retract the coordinate group of $`S \cup T`
onto that of {lean}`S`, correspond by their values on the variables {lean}`Y` to the solutions of
{lean}`T` at the generic point of {lean}`S`. -/
def retractionEquiv :
    {ρ : GHom (CoordGroup.coeff ι (jointSystem S T)) (CoordGroup.coeff ι S) //
        ρ.comp (coordGroupMap ι S T) = GHom.id _} ≃
      {w : Y → CoordGroup ι S //
        Sum.elim (CoordGroup.genericPoint ι S) w ∈ V (CoordGroup.coeff ι S) T} :=
  (extensionEquiv T (CoordGroup.isSeparatedBy_coeff S) (GHom.id _)).trans
    (Equiv.subtypeEquivRight fun _ => by simp)

variable {ι S T}

@[simp]
theorem retractionEquiv_apply_coe (ρ) (y : Y) :
    (retractionEquiv ι S T ρ : Y → CoordGroup ι S) y =
      ρ.val (CoordGroup.genericPoint ι (jointSystem S T) (Sum.inr y)) := (rfl)

@[simp]
theorem retractionEquiv_symm_apply_mk (w) (u : GX G (X ⊕ Y)) :
    ((retractionEquiv ι S T).symm w).val (u : CoordGroup ι (jointSystem S T)) =
      eval (CoordGroup.coeff ι S) (Sum.elim (CoordGroup.genericPoint ι S) w) u := by
  simp [retractionEquiv]

@[simp]
theorem retractionEquiv_symm_apply_genericPoint (w) (z : X ⊕ Y) :
    ((retractionEquiv ι S T).symm w).val (CoordGroup.genericPoint ι (jointSystem S T) z) =
      Sum.elim (CoordGroup.genericPoint ι S) w z := by
  simp [CoordGroup.genericPoint_apply]

@[simp]
theorem retractionEquiv_symm_comp_coordGroupMap (w) :
    ((retractionEquiv ι S T).symm w).val.comp (coordGroupMap ι S T) = GHom.id _ :=
  ((retractionEquiv ι S T).symm w).property

end Retraction

/-- A system {lean}`T` admits an {lean}`S`-lift if and only if the canonical map
{name}`coordGroupMap` from the coordinate group of {lean}`S` to the coordinate group of $`S \cup T`
has a left inverse {lean}`G`-homomorphism. -/
theorem hasLift_iff_exists_gHom : HasLift ι S T ↔
    ∃ ρ : GHom (CoordGroup.coeff ι (jointSystem S T)) (CoordGroup.coeff ι S),
      ρ.comp (coordGroupMap ι S T) = GHom.id _ := by
  rw [hasLift_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨_, ((retractionEquiv ι S T).symm ⟨w, hw⟩).property⟩,
    fun ⟨ρ, hρ⟩ => ⟨_, (retractionEquiv ι S T ⟨ρ, hρ⟩).property⟩⟩

/-! ### Composition of lifts -/

section Composition

variable {Z : Type*} {T' : Set (GX G ((X ⊕ Y) ⊕ Z))}

/-- The composite of two lifts: let $`w = Y(X)` be an {lean}`S`-lift of $`T(X, Y)` and
$`z = Z(X, Y)` an $`(S \cup T)`-lift of $`T'(X, Y, Z)`, and let $`\rho` be the left inverse of
{lean}`coordGroupMap ι S T`, a retraction of $`G_{R(S \cup T)}` onto $`G_{R(S)}`, determined by
{lean}`w` (\[IFT\], Lemma 40); it substitutes $`Y(X)` for {lean}`Y`. Then $`(Y(X), Z(X, Y(X)))`,
that is {forward_lean}`Sum.elim w (ρ ∘ z)`, is an {lean}`S`-lift of $`T \cup T'`. Here $`T \cup T'`
is {lean}`jointSystem T T'` with its variables renamed from $`(X \sqcup Y) \sqcup Z` to
$`X \sqcup (Y \sqcup Z)` along {name}`Equiv.sumAssoc`, so that $`Y \sqcup Z` are the further
variables of the lift. -/
theorem sumElim_mem_V_image_jointSystem {w : Y → CoordGroup ι S}
    (hw : Sum.elim (CoordGroup.genericPoint ι S) w ∈ V (CoordGroup.coeff ι S) T)
    {z : Z → CoordGroup ι (jointSystem S T)}
    (hz : Sum.elim (CoordGroup.genericPoint ι (jointSystem S T)) z ∈
      V (CoordGroup.coeff ι (jointSystem S T)) T') :
    Sum.elim (CoordGroup.genericPoint ι S)
        (Sum.elim w (((retractionEquiv ι S T).symm ⟨w, hw⟩).val ∘ z)) ∈
      V (CoordGroup.coeff ι S) (GX.renameEquiv G (Equiv.sumAssoc X Y Z) '' jointSystem T T') := by
  set ρ := ((retractionEquiv ι S T).symm ⟨w, hw⟩).val
  -- `ρ` carries the solution `z` of `T'` over the generic point of `S ∪ T` to one over `(μ, w)`.
  have hμ : ρ ∘ CoordGroup.genericPoint ι (jointSystem S T) =
      Sum.elim (CoordGroup.genericPoint ι S) w :=
    funext (retractionEquiv_symm_apply_genericPoint _)
  have hT' := ρ.comp_mem_V hz
  rw [Sum.comp_elim, hμ] at hT'
  -- The point is stated explicitly: inferring it from `hw` would be a higher-order unification
  -- problem (`?v ∘ Sum.inl = (μ, w)`).
  have hjoint : Sum.elim (Sum.elim (CoordGroup.genericPoint ι S) w) (ρ ∘ z) ∈
      V (CoordGroup.coeff ι S) (jointSystem T T') := mem_V_jointSystem.2 ⟨hw, hT'⟩
  -- Re-bracketing the point along `Equiv.sumAssoc` gives the point of `hjoint`.
  have hassoc : Sum.elim (CoordGroup.genericPoint ι S) (Sum.elim w (ρ ∘ z)) ∘
      Equiv.sumAssoc X Y Z = Sum.elim (Sum.elim (CoordGroup.genericPoint ι S) w) (ρ ∘ z) := by
    ext ((_ | _) | _) <;> simp
  simpa only [mem_V, Set.forall_mem_image, GX.eval_renameEquiv, hassoc] using hjoint

/-- Lifts compose: if $`T(X, Y)` admits an {lean}`S`-lift and $`T'(X, Y, Z)` admits an
$`(S \cup T)`-lift, then $`T \cup T'`, with its variables renamed as in
{name}`sumElim_mem_V_image_jointSystem`, admits an {lean}`S`-lift. By \[IFT\], §6, Proposition 3
({name}`hasLift_iff_exists_gHom`), the first hypothesis holds exactly when the canonical map
{lean}`coordGroupMap ι S T` : $`G_{R(S)} \to G_{R(S \cup T)}` has a left inverse
{lean}`G`-homomorphism, that is a retraction of $`G_{R(S \cup T)}` onto $`G_{R(S)}` splitting it, so
no separate retraction hypothesis is needed. -/
theorem HasLift.trans (h : HasLift ι S T) (h' : HasLift ι (jointSystem S T) T') :
    HasLift ι S (GX.renameEquiv G (Equiv.sumAssoc X Y Z) '' jointSystem T T') := by
  obtain ⟨w, hw⟩ := hasLift_iff.1 h
  obtain ⟨z, hz⟩ := hasLift_iff.1 h'
  exact hasLift_iff.2 ⟨_, sumElim_mem_V_image_jointSystem hw hz⟩

end Composition

end TauCeti.GroupAlgGeom.Lift
