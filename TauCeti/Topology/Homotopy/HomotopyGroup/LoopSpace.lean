/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.GenLoop.Loop
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The loop-space shift for higher homotopy groups

{name}`GenLoop.homotopic_iff_joined` identifies homotopy of generalized loops relative to the cube
boundary with path connectedness in $`\Omega^N X x`. The payoff, proved here, is that _any_
homeomorphism between generalized-loop spaces preserves and reflects homotopy, hence descends to
a bijection of homotopy groups. Two of Mathlib's homeomorphisms are then put to work.

* {name}`GenLoop.congr`, reindexing the cube along an equivalence $`M \simeq N` of index types,
  gives {forward}`HomotopyGroup.congrEquiv` and its multiplicative form.
* {name}`GenLoop.genLoopGenLoopEquiv`, the homeomorphism
  $`\Omega^M(\Omega^N X x, \operatorname{const}) \cong \Omega^{M \oplus N} X x` currying a cube in
  $`M \oplus N` directions into an $`M`-cube of $`N`-cubes, gives the *loop-space shift*
  $`\pi_M(\Omega^N X x) \simeq_{*} \pi_{M \oplus N} X x`. Specialised to $`N` a singleton and
  Mathlib's loop space $`\Omega X x = \operatorname{Path}(x, x)`, this is the classical
  $`\pi_{n + 1}(\Omega X) \cong \pi_{n + 2}(X)`.

Read on the quotient instead of on representatives, the same correspondence is a statement about
path components: $`\operatorname{HomotopyGroup}(N, X, x)` is the set of path components of
$`\Omega^N X x`. For $`N` a singleton this says that two loops at $`x` are joined in $`\Omega X x`
exactly when they are homotopic, so the path components of $`\Omega X x` are the fundamental group
of $`X` at $`x`.

Multiplicativity is checked by hand in both cases: the product on
$`\operatorname{HomotopyGroup}(N, X, x)` is computed by {name}`HomotopyGroup.mul_spec` as the class
of a concatenation {name}`GenLoop.transAt` $`i` in an arbitrary cube direction $`i`, and both
homeomorphisms carry a concatenation in direction $`i` to a concatenation in the matching direction.

## Main declarations

* {name}`Homeomorph.genLoopHomotopic_iff`: a homeomorphism of generalized-loop spaces preserves and
  reflects homotopy.
* {forward}`HomotopyGroup.congrEquiv`, {forward}`HomotopyGroup.congrMulEquiv`: reindexing the cube
  directions along $`M \simeq N`, natural in the space by {forward}`HomotopyGroup.map_congrEquiv`
  and {forward}`HomotopyGroup.map_eq_congrEquiv_symm_comp`.
* {forward}`HomotopyGroup.zerothHomotopyEquiv`: *$`\pi_N(X, x)` is the set of path components of
  $`\Omega^N X x`*, with {forward}`Path.joined_iff_homotopic` its one-dimensional form and
  {forward}`HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup` the degree-zero shift
  $`\pi_0(\Omega X) \cong \pi_1(X)`.
* {forward}`HomotopyGroup.loopSpaceEquiv`, {forward}`HomotopyGroup.loopSpaceMulEquiv`: *the
  loop-space shift $`\pi_M(\Omega^N X x, \operatorname{const}) \simeq_{*} \pi_{M \oplus N} X x`.*
* {forward}`HomotopyGroup.piLoopSpaceMulEquiv`, {forward}`HomotopyGroup.pathLoopSpaceMulEquiv`: its
  $`\pi_n` forms, the latter for Mathlib's loop space $`\Omega X x`.
* {forward}`HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph`: the shift sends the
  class of a family of loops $`\gamma` to the class of the cube
  $`\operatorname{genLoopLoopHomeomorph}(x, \_, \gamma)`, whose last coordinate is the loop
  parameter.
* {forward}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`: its degree-one form
  $`\pi_1(\Omega X x, \operatorname{refl}(x)) \simeq_{*} \pi_2(X, x)`, with the fundamental group of
  the loop space. It sends the class of a double loop $`\beta` to the class of its square
  $`\operatorname{fromDoubleLoop}(\beta)`
  ({forward}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk`), and every element of
  $`\pi_2(X, x)` arises this way
  ({forward}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_surjective`).
* {forward}`HomotopyGroup.mul_comm_pathLoopSpace`: the homotopy groups
  $`\pi_{m + 1}(\Omega(X), \operatorname{refl}(x))` of the loop space are commutative, including the
  fundamental group.
* {forward}`TauCeti.zerothHomotopyDoubleLoopSpaceEquiv`: the path components of the double loop
  space $`\Omega(\Omega X x, \operatorname{refl}(x))` are the elements of $`\pi_2(X, x)`.
* {forward}`TauCeti.pathConnectedSpace_genLoop_iff`,
  {forward}`TauCeti.simplyConnectedSpace_genLoop_iff`: the space $`\Omega^N X x` is path connected
  exactly when $`\pi_N(X, x)` is trivial, and $`\Omega^{\operatorname{Fin}(n)} X x` is simply
  connected exactly when $`\pi_n(X, x)` and $`\pi_{n + 1}(X, x)` are trivial.

## References

The loop-space shift is the cubical form of the standard isomorphism
$`\pi_n(\Omega X) \cong \pi_{n + 1}(X)`; see Hatcher, _Algebraic Topology_, Section 4.1.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

section

open HomotopyGroup

variable {M N X : Type*} [TopologicalSpace X] {x : X}

namespace HomotopyGroup

/-! ### Reindexing the cube directions -/

/-- An equivalence $`M \simeq N` of index types reindexes the cube directions, and so identifies the
homotopy groups indexed by {lean}`M` and by {lean}`N`. -/
def congrEquiv (e : M ≃ N) : HomotopyGroup M X x ≃ HomotopyGroup N X x :=
  Quotient.congr (GenLoop.congr x e).toEquiv fun _ _ =>
    (Homeomorph.genLoopHomotopic_iff _).symm

@[simp]
theorem congrEquiv_mk (e : M ≃ N) (p : Ω^ M X x) :
    congrEquiv e (⟦p⟧ : HomotopyGroup M X x) = ⟦GenLoop.congr x e p⟧ :=
  by rw [congrEquiv.eq_1]; rfl

@[simp]
theorem congrEquiv_symm_mk (e : M ≃ N) (q : Ω^ N X x) :
    (congrEquiv e).symm (⟦q⟧ : HomotopyGroup N X x) = ⟦GenLoop.congr x e.symm q⟧ :=
  by rw [congrEquiv.eq_1]; rfl

/-- Reindexing the cube directions sends the trivial class to the trivial class. -/
theorem congrEquiv_const (e : M ≃ N) :
    congrEquiv e (⟦GenLoop.const⟧ : HomotopyGroup M X x) = ⟦GenLoop.const⟧ := by
  rw [congrEquiv_mk]
  exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)

/-- Reindexing the cube directions commutes with the maps induced by based continuous maps. -/
@[simp]
theorem map_congrEquiv {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y)) (hf : f x = y)
    (e : M ≃ N) (a : HomotopyGroup M X x) :
    map f hf (congrEquiv e a) = congrEquiv e (map f hf a) := by
  induction a using Quotient.inductionOn
  rw [congrEquiv_mk, map_mk, map_mk, congrEquiv_mk, GenLoop.congr_map]

/-- The map induced on the homotopy group indexed by {lean}`M` is the map induced on the group
indexed by {lean}`N`, conjugated by the reindexing $`e : M \simeq N` of the cube directions. -/
theorem map_eq_congrEquiv_symm_comp {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y))
    (hf : f x = y) (e : M ≃ N) :
    map (N := M) f hf = (congrEquiv e).symm ∘ map f hf ∘ congrEquiv e := by
  funext a
  rw [Function.comp_apply, Function.comp_apply, map_congrEquiv, Equiv.symm_apply_apply]

/-- Reindexing the cube directions along $`e : M \simeq N` does not change whether a based map
induces a bijection on homotopy groups. -/
theorem bijective_map_iff_of_equiv {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y))
    (hf : f x = y) (e : M ≃ N) :
    Function.Bijective (map (N := M) f hf) ↔ Function.Bijective (map (N := N) f hf) := by
  rw [map_eq_congrEquiv_symm_comp f hf e, Equiv.comp_bijective, Equiv.bijective_comp]

/-- In positive dimensions, reindexing the cube directions along $`e : M \simeq N` is an isomorphism
of homotopy groups. The target index type inherits its nonemptiness, hence its group structure,
from {lean}`e`; that is what the {tactic}`letI` in the statement records. -/
def congrMulEquiv [DecidableEq M] [DecidableEq N] [Nonempty M] (e : M ≃ N) :
    letI : Nonempty N := e.nonempty_congr.mp ‹_›
    HomotopyGroup M X x ≃* HomotopyGroup N X x :=
  letI : Nonempty N := e.nonempty_congr.mp ‹_›
  { toEquiv := congrEquiv e
    map_mul' := fun a b => Quotient.inductionOn₂ a b fun p q => by
      simp only [Equiv.toFun_as_coe,
        mul_spec (i := Classical.arbitrary M), congrEquiv_mk,
        GenLoop.congr_transAt]
      exact (mul_spec (i := e (Classical.arbitrary M))).symm }

@[simp]
theorem congrMulEquiv_apply [DecidableEq M] [DecidableEq N] [Nonempty M]
    (e : M ≃ N) (a : HomotopyGroup M X x) : congrMulEquiv e a = congrEquiv e a :=
  by rw [congrMulEquiv.eq_1]; rfl

@[simp]
theorem congrMulEquiv_symm_apply [DecidableEq M] [DecidableEq N] [Nonempty M]
    (e : M ≃ N) (b : HomotopyGroup N X x) :
    letI : Nonempty N := e.nonempty_congr.mp ‹_›
    (congrMulEquiv e).symm b = (congrEquiv e).symm b :=
  by rw [congrMulEquiv.eq_1]; rfl

@[simp]
theorem congrMulEquiv_mk [DecidableEq M] [DecidableEq N] [Nonempty M]
    (e : M ≃ N) (p : Ω^ M X x) :
    congrMulEquiv e (⟦p⟧ : HomotopyGroup M X x) =
      ⟦GenLoop.congr x e p⟧ :=
  (congrMulEquiv_apply e _).trans (congrEquiv_mk e p)

@[simp]
theorem congrMulEquiv_symm_mk [DecidableEq M] [DecidableEq N] [Nonempty M]
    (e : M ≃ N) (q : Ω^ N X x) :
    letI : Nonempty N := e.nonempty_congr.mp ‹_›
    (congrMulEquiv e).symm (⟦q⟧ : HomotopyGroup N X x) =
      ⟦GenLoop.congr x e.symm q⟧ :=
  (congrMulEquiv_symm_apply e _).trans (congrEquiv_symm_mk e q)

end HomotopyGroup

/-- In positive dimensions, reindexing the cube directions commutes with the maps induced by
based continuous maps. -/
theorem ContinuousMap.map_congrMulEquiv [DecidableEq M] [DecidableEq N] [Nonempty M]
    {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y)) (hf : f x = y) (e : M ≃ N)
    (a : HomotopyGroup M X x) :
    map f hf (congrMulEquiv e a) = congrMulEquiv e (map f hf a) := by
  rw [congrMulEquiv_apply, congrMulEquiv_apply]
  exact map_congrEquiv f hf e a

/-! ### Homotopy groups as path components of the loop space -/

namespace HomotopyGroup

/-- *The homotopy group $`\pi_N(X, x)` is the set of path components of the space of
{lean}`N`-dimensional generalized loops.* This is {name}`GenLoop.homotopic_iff_joined` read on the
quotient. -/
def zerothHomotopyEquiv :
    ZerothHomotopy (Ω^ N X x) ≃ HomotopyGroup N X x :=
  Quotient.congr (Equiv.refl _) fun _ _ => GenLoop.homotopic_iff_joined.symm

@[simp]
theorem zerothHomotopyEquiv_mk (p : Ω^ N X x) :
    zerothHomotopyEquiv (⟦p⟧ : ZerothHomotopy (Ω^ N X x)) = ⟦p⟧ :=
  by rw [zerothHomotopyEquiv.eq_1]; rfl

@[simp]
theorem zerothHomotopyEquiv_symm_mk (p : Ω^ N X x) :
    zerothHomotopyEquiv.symm (⟦p⟧ : HomotopyGroup N X x) =
      (⟦p⟧ : ZerothHomotopy (Ω^ N X x)) :=
  by rw [zerothHomotopyEquiv.eq_1]; rfl

end HomotopyGroup

/-- Mathlib's homeomorphism {lean}`Ω^ N X x ≃ₜ X` for empty {lean}`N` evaluates a zero-dimensional
generalized loop at the unique point of the cube. -/
@[simp]
theorem genLoopHomeoOfIsEmpty_apply [IsEmpty N] (p : Ω^ N X x) :
    genLoopHomeoOfIsEmpty N x p = p 0 :=
  rfl

/-- The inverse of Mathlib's homeomorphism {lean}`Ω^ N X x ≃ₜ X` for empty {lean}`N` sends a point
to the constant zero-dimensional generalized loop at it. -/
@[simp]
theorem genLoopHomeoOfIsEmpty_symm_apply [IsEmpty N] (c : X) (t : I^N) :
    (genLoopHomeoOfIsEmpty N x).symm c t = c :=
  rfl

/-- Mathlib's bijection between the homotopy group indexed by an empty type and the path components
of {lean}`X` sends the class of a zero-dimensional generalized loop to the path component of its
value. -/
@[simp]
theorem homotopyGroupEquivZerothHomotopyOfIsEmpty_mk [IsEmpty N] (p : Ω^ N X x) :
    homotopyGroupEquivZerothHomotopyOfIsEmpty N x (⟦p⟧ : HomotopyGroup N X x) =
      ZerothHomotopy.mk (p 0) :=
  rfl

/-- The image under a based map of the class of a zero-dimensional generalized loop is the path
component of the image of its value. -/
theorem homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk [IsEmpty N] {Y : Type*}
    [TopologicalSpace Y] {y : Y} (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) :
    homotopyGroupEquivZerothHomotopyOfIsEmpty N y (map f hf (⟦p⟧ : HomotopyGroup N X x)) =
      ZerothHomotopy.mk (f (p 0)) := by
  rw [map_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, GenLoop.map_apply]

/-- *Classes of zero-dimensional generalized loops are path components.* Two such loops have
the same class exactly when their values are joined by a path. -/
theorem HomotopyGroup.mk_eq_mk_iff_joined [IsEmpty N] {p q : Ω^ N X x} :
    (⟦p⟧ : HomotopyGroup N X x) = ⟦q⟧ ↔ Joined (p 0) (q 0) := by
  refine (homotopyGroupEquivZerothHomotopyOfIsEmpty N x).apply_eq_iff_eq.symm.trans ?_
  rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk]
  exact ZerothHomotopy.mk_eq_mk_iff

/-- *Two loops at {lean}`x` are joined by a path in the loop space exactly when they are homotopic.*
This is {name}`GenLoop.homotopic_iff_joined` for a singleton index type, carried across the
homeomorphism {name}`GenLoop.homeomorphOfUnique` onto Mathlib's loop space {lean}`Ω X x`. -/
theorem Path.joined_iff_homotopic {p q : Ω X x} : Joined p q ↔ p.Homotopic q := by
  set φ := GenLoop.homeomorphOfUnique (X := X) (x := x) (Fin 1)
  have hcoe : ∀ r : Ω^ (Fin 1) X x, genLoopEquivOfUnique (Fin 1) r = φ r := fun r =>
    Path.ext (funext fun t => (GenLoop.homeomorphOfUnique_apply (Fin 1) r t).symm)
  have key : GenLoop.Homotopic (φ.symm p) (φ.symm q) ↔ Joined p q := by
    rw [GenLoop.homotopic_iff_joined]
    exact ⟨fun h => by simpa using h.map φ.continuous, fun h => h.map φ.symm.continuous⟩
  rw [← key, ← GenLoop.homotopic_genLoopEquivOfUnique_iff, hcoe, hcoe,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

namespace HomotopyGroup

/-- *The path components of Mathlib's loop space {lean}`Ω X x` are the fundamental group of
{lean}`X` at {lean}`x`*: the degree-zero case of the loop-space shift. Both sides are quotients of
{lean}`Ω X x`, by path connectedness and by homotopy respectively, and
{name}`Path.joined_iff_homotopic` says the two relations agree. -/
noncomputable def zerothHomotopyLoopSpaceEquivFundamentalGroup :
    ZerothHomotopy (Ω X x) ≃ FundamentalGroup X x :=
  (Quotient.congr (Equiv.refl (Ω X x)) fun _ _ => Path.joined_iff_homotopic :
    ZerothHomotopy (Ω X x) ≃ Path.Homotopic.Quotient x x).trans
      (CategoryTheory.End.homEquiv (X := FundamentalGroupoid.mk x)).symm

@[simp]
theorem zerothHomotopyLoopSpaceEquivFundamentalGroup_mk (p : Ω X x) :
    zerothHomotopyLoopSpaceEquivFundamentalGroup (⟦p⟧ : ZerothHomotopy (Ω X x)) =
      FundamentalGroup.fromPath (.mk p) :=
  by rw [zerothHomotopyLoopSpaceEquivFundamentalGroup.eq_1]; rfl

@[simp]
theorem zerothHomotopyLoopSpaceEquivFundamentalGroup_symm_mk (p : Ω X x) :
    zerothHomotopyLoopSpaceEquivFundamentalGroup.symm
        (FundamentalGroup.fromPath (.mk p)) =
      (⟦p⟧ : ZerothHomotopy (Ω X x)) :=
  by rw [zerothHomotopyLoopSpaceEquivFundamentalGroup.eq_1]; rfl

/-! ### The loop-space shift -/

/-- *The loop-space shift.* Currying identifies the homotopy group indexed by {lean}`M` of the space
of {lean}`N`-dimensional generalized loops, based at the constant loop, with the homotopy group of
{lean}`X` indexed by $`M \oplus N`. -/
def loopSpaceEquiv :
    HomotopyGroup M (Ω^ N X x) GenLoop.const ≃ HomotopyGroup (M ⊕ N) X x :=
  Quotient.congr (GenLoop.genLoopGenLoopEquiv x).toEquiv fun _ _ =>
    (Homeomorph.genLoopHomotopic_iff _).symm

@[simp]
theorem loopSpaceEquiv_mk (p : Ω^ M (Ω^ N X x) GenLoop.const) :
    loopSpaceEquiv (⟦p⟧ : HomotopyGroup M (Ω^ N X x) GenLoop.const) =
      ⟦GenLoop.genLoopGenLoopEquiv x p⟧ :=
  by rw [loopSpaceEquiv.eq_1]; rfl

@[simp]
theorem loopSpaceEquiv_symm_mk (q : Ω^ (M ⊕ N) X x) :
    loopSpaceEquiv.symm (⟦q⟧ : HomotopyGroup (M ⊕ N) X x) =
      ⟦(GenLoop.genLoopGenLoopEquiv x).symm q⟧ :=
  by rw [loopSpaceEquiv.eq_1]; rfl

/-- *The loop-space shift is an isomorphism of groups* in positive dimensions:
$`\pi_M(\Omega^N X x) \simeq_{*} \pi_{M \oplus N} X x`. -/
def loopSpaceMulEquiv [DecidableEq M] [DecidableEq N] [Nonempty M] :
    HomotopyGroup M (Ω^ N X x) GenLoop.const ≃* HomotopyGroup (M ⊕ N) X x where
  toEquiv := loopSpaceEquiv
  map_mul' a b := Quotient.inductionOn₂ a b fun p q => by
    simp only [Equiv.toFun_as_coe,
      mul_spec (i := Classical.arbitrary M), loopSpaceEquiv_mk,
      GenLoop.genLoopGenLoopEquiv_transAt]
    exact (mul_spec (i := Sum.inl (Classical.arbitrary M))).symm

@[simp]
theorem loopSpaceMulEquiv_apply [DecidableEq M] [DecidableEq N] [Nonempty M]
    (a : HomotopyGroup M (Ω^ N X x) GenLoop.const) :
    loopSpaceMulEquiv a = loopSpaceEquiv a :=
  by rw [loopSpaceMulEquiv.eq_1]; rfl

@[simp]
theorem loopSpaceMulEquiv_mk [DecidableEq M] [DecidableEq N] [Nonempty M]
    (p : Ω^ M (Ω^ N X x) GenLoop.const) :
    loopSpaceMulEquiv
        (⟦p⟧ : HomotopyGroup M (Ω^ N X x) GenLoop.const) =
      ⟦GenLoop.genLoopGenLoopEquiv x p⟧ :=
  (loopSpaceMulEquiv_apply _).trans (loopSpaceEquiv_mk p)

@[simp]
theorem loopSpaceMulEquiv_symm_apply [DecidableEq M] [DecidableEq N] [Nonempty M]
    (b : HomotopyGroup (M ⊕ N) X x) :
    loopSpaceMulEquiv.symm b = loopSpaceEquiv.symm b :=
  by rw [loopSpaceMulEquiv.eq_1]; rfl

@[simp]
theorem loopSpaceMulEquiv_symm_mk [DecidableEq M] [DecidableEq N] [Nonempty M]
    (q : Ω^ (M ⊕ N) X x) :
    loopSpaceMulEquiv.symm (⟦q⟧ : HomotopyGroup (M ⊕ N) X x) =
      ⟦(GenLoop.genLoopGenLoopEquiv x).symm q⟧ :=
  (loopSpaceMulEquiv_symm_apply _).trans (loopSpaceEquiv_symm_mk q)

/-- The loop-space shift in the $`\pi_n` notation: $`\pi_{m + 1}` of the space of
{lean}`n`-dimensional generalized loops is $`\pi_{m + 1 + n}` of the space itself. -/
noncomputable def piLoopSpaceMulEquiv (m n : ℕ) :
    π_ (m + 1) (Ω^ (Fin n) X x) GenLoop.const ≃* π_ (m + 1 + n) X x :=
  loopSpaceMulEquiv.trans (congrMulEquiv finSumFinEquiv)

@[simp]
theorem piLoopSpaceMulEquiv_apply (m n : ℕ)
    (a : π_ (m + 1) (Ω^ (Fin n) X x) GenLoop.const) :
    piLoopSpaceMulEquiv m n a = congrMulEquiv finSumFinEquiv (loopSpaceMulEquiv a) :=
  by rw [piLoopSpaceMulEquiv.eq_1]; rfl

@[simp]
theorem piLoopSpaceMulEquiv_mk (m n : ℕ)
    (p : Ω^ (Fin (m + 1)) (Ω^ (Fin n) X x) GenLoop.const) :
    piLoopSpaceMulEquiv m n
        (⟦p⟧ : π_ (m + 1) (Ω^ (Fin n) X x) GenLoop.const) =
      ⟦GenLoop.congr x finSumFinEquiv
        (GenLoop.genLoopGenLoopEquiv x p)⟧ :=
  (piLoopSpaceMulEquiv_apply m n _).trans <|
    (congrArg (fun a : HomotopyGroup (Fin (m + 1) ⊕ Fin n) X x => congrMulEquiv finSumFinEquiv a)
      (loopSpaceMulEquiv_mk p)).trans
        (congrMulEquiv_mk finSumFinEquiv (GenLoop.genLoopGenLoopEquiv x p))

@[simp]
theorem piLoopSpaceMulEquiv_symm_apply (m n : ℕ) (b : π_ (m + 1 + n) X x) :
    (piLoopSpaceMulEquiv m n).symm b =
      loopSpaceMulEquiv.symm ((congrMulEquiv finSumFinEquiv).symm b) :=
  by rw [piLoopSpaceMulEquiv.eq_1]; rfl

@[simp]
theorem piLoopSpaceMulEquiv_symm_mk (m n : ℕ) (q : Ω^ (Fin (m + 1 + n)) X x) :
    (piLoopSpaceMulEquiv m n).symm (⟦q⟧ : π_ (m + 1 + n) X x) =
      ⟦(GenLoop.genLoopGenLoopEquiv x).symm
        (GenLoop.congr x finSumFinEquiv.symm q)⟧ :=
  (piLoopSpaceMulEquiv_symm_apply m n _).trans <|
    (congrArg (fun a : HomotopyGroup (Fin (m + 1) ⊕ Fin n) X x => loopSpaceMulEquiv.symm a)
      (congrMulEquiv_symm_mk finSumFinEquiv q)).trans
        (loopSpaceMulEquiv_symm_mk _)

/-- *The homotopy groups of the loop space are the higher homotopy groups of the space*:
{lean}`π_ (m + 1) (Ω X x) (Path.refl x) ≃* π_ (m + 2) X x`. -/
noncomputable def pathLoopSpaceMulEquiv (m : ℕ) :
    π_ (m + 1) (Ω X x) (Path.refl x) ≃* π_ (m + 2) X x :=
  (homeomorphMulEquivOfEq (N := Fin (m + 1)) (GenLoop.homeomorphOfUnique (Fin 1))
    (GenLoop.homeomorphOfUnique_const (Fin 1))).symm.trans (piLoopSpaceMulEquiv m 1)

@[simp]
theorem pathLoopSpaceMulEquiv_apply (m : ℕ) (a : π_ (m + 1) (Ω X x) (Path.refl x)) :
    pathLoopSpaceMulEquiv m a =
      piLoopSpaceMulEquiv m 1
        ((homeomorphMulEquivOfEq (N := Fin (m + 1)) (GenLoop.homeomorphOfUnique (Fin 1))
          (GenLoop.homeomorphOfUnique_const (Fin 1))).symm a) :=
  by rw [pathLoopSpaceMulEquiv.eq_1]; rfl

@[simp]
theorem pathLoopSpaceMulEquiv_mk (m : ℕ)
    (p : Ω^ (Fin (m + 1)) (Ω X x) (Path.refl x)) :
    pathLoopSpaceMulEquiv m (⟦p⟧ : π_ (m + 1) (Ω X x) (Path.refl x)) =
      ⟦GenLoop.congr x finSumFinEquiv
        (GenLoop.genLoopGenLoopEquiv x
          (GenLoop.map
            ⟨(GenLoop.homeomorphOfUnique (Fin 1)).symm,
              (GenLoop.homeomorphOfUnique (Fin 1)).symm.continuous⟩
            ((GenLoop.homeomorphOfUnique (Fin 1)).symm_apply_eq.mpr
              (GenLoop.homeomorphOfUnique_const (Fin 1)).symm) p))⟧ :=
  (pathLoopSpaceMulEquiv_apply m _).trans <|
    (congrArg (fun a : HomotopyGroup (Fin (m + 1)) (Ω^ (Fin 1) X x) GenLoop.const =>
        piLoopSpaceMulEquiv m 1 a)
      ((homeomorphMulEquivOfEq_symm_apply _ _ _).trans (map_mk _ _ p))).trans
        (piLoopSpaceMulEquiv_mk m 1 _)

@[simp]
theorem pathLoopSpaceMulEquiv_symm_apply (m : ℕ) (b : π_ (m + 2) X x) :
    (pathLoopSpaceMulEquiv m).symm b =
      homeomorphMulEquivOfEq (N := Fin (m + 1)) (GenLoop.homeomorphOfUnique (Fin 1))
        (GenLoop.homeomorphOfUnique_const (Fin 1)) ((piLoopSpaceMulEquiv m 1).symm b) :=
  by rw [pathLoopSpaceMulEquiv.eq_1]; rfl

@[simp]
theorem pathLoopSpaceMulEquiv_symm_mk (m : ℕ) (q : Ω^ (Fin (m + 2)) X x) :
    (pathLoopSpaceMulEquiv m).symm (⟦q⟧ : π_ (m + 2) X x) =
      ⟦GenLoop.map
        ⟨GenLoop.homeomorphOfUnique (Fin 1), (GenLoop.homeomorphOfUnique (Fin 1)).continuous⟩
        (GenLoop.homeomorphOfUnique_const (Fin 1))
        ((GenLoop.genLoopGenLoopEquiv x).symm
          (GenLoop.congr x finSumFinEquiv.symm q))⟧ :=
  (pathLoopSpaceMulEquiv_symm_apply m _).trans <|
    (congrArg (fun a : HomotopyGroup (Fin (m + 1)) (Ω^ (Fin 1) X x) GenLoop.const =>
        homeomorphMulEquivOfEq (N := Fin (m + 1)) (GenLoop.homeomorphOfUnique (Fin 1))
          (GenLoop.homeomorphOfUnique_const (Fin 1)) a)
      (piLoopSpaceMulEquiv_symm_mk m 1 q)).trans <|
      (homeomorphMulEquivOfEq_apply _ _ _).trans (map_mk _ _ _)

/-- {name}`pathLoopSpaceMulEquiv` sends the class of a family of loops {lean}`γ` to the class of the
cube {lean}`GenLoop.genLoopLoopHomeomorph x (m + 1) γ`, whose last coordinate is the loop parameter.
-/
theorem pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph (m : ℕ)
    (γ : Ω^ (Fin (m + 1)) (Ω X x) (Path.refl x)) :
    pathLoopSpaceMulEquiv m (⟦γ⟧ : π_ (m + 1) (Ω X x) (Path.refl x)) =
      ⟦GenLoop.genLoopLoopHomeomorph x (m + 1) γ⟧ := by
  rw [pathLoopSpaceMulEquiv_mk]
  congr 1
  ext z
  simp only [GenLoop.congr_apply, GenLoop.genLoopGenLoopEquiv_apply,
    GenLoop.map_apply, ContinuousMap.coe_mk, GenLoop.homeomorphOfUnique_symm_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, GenLoop.genLoopLoopHomeomorph_apply]
  -- `Fin.castSucc` is `Fin.castAdd 1`, and `Fin.natAdd` sends the point of `Fin 1` to `Fin.last`
  rw [Fin.castSucc, Subsingleton.elim (default : Fin 1) (Fin.last 0), Fin.natAdd_last]

/-- *The homotopy groups of the loop space are commutative*, in every positive degree: the shift
{name}`pathLoopSpaceMulEquiv` embeds $`\pi_{m + 1}(\Omega(X), \operatorname{refl}(x))` in the
commutative group $`\pi_{m + 2}(X, x)`. In degree one this is the commutativity of the fundamental
group of a loop space. -/
theorem mul_comm_pathLoopSpace (m : ℕ) (a b : π_ (m + 1) (Ω X x) (Path.refl x)) :
    a * b = b * a :=
  (pathLoopSpaceMulEquiv m).injective <| by rw [_root_.map_mul, _root_.map_mul, mul_comm]

/-- *The fundamental group of the loop space is the second homotopy group*:
$`\pi_1(\Omega X x, \operatorname{refl}(x)) \simeq_{*} \pi_2(X, x)`, the case $`m = 0` of
{name}`pathLoopSpaceMulEquiv` read through {name}`pi1MulEquivFundamentalGroup`. A loop of loops
$`s \mapsto \gamma_s` at the constant loop is the square $`(s, t) \mapsto \gamma_s t`, which sends
the boundary of the square to {lean}`x`. -/
noncomputable def fundamentalGroupLoopSpaceMulEquiv :
    FundamentalGroup (Ω X x) (Path.refl x) ≃* π_ 2 X x :=
  pi1MulEquivFundamentalGroup.symm.trans (pathLoopSpaceMulEquiv 0)

theorem fundamentalGroupLoopSpaceMulEquiv_apply (a : FundamentalGroup (Ω X x) (Path.refl x)) :
    fundamentalGroupLoopSpaceMulEquiv a =
      pathLoopSpaceMulEquiv 0 (pi1MulEquivFundamentalGroup.symm a) :=
  by rw [fundamentalGroupLoopSpaceMulEquiv.eq_1]; rfl

end HomotopyGroup

/-- The square $`(s, t) \mapsto \beta s t` of a double loop {lean}`β`, a loop at the constant loop
in the loop space {lean}`Ω X x`. It sends the boundary of the square to {lean}`x`, and it represents
the image of the class of {lean}`β` under {name}`fundamentalGroupLoopSpaceMulEquiv`
({forward}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk`). -/
def GenLoop.fromDoubleLoop (β : Ω (Ω X x) (Path.refl x)) : Ω^ (Fin 2) X x where
  val := ⟨fun z => β (z 0) (z 1),
    (Path.continuous_uncurry_iff.2 β.continuous).comp
      (((continuous_apply 0).prodMk (continuous_apply 1) :
        Continuous fun z : I^(Fin 2) => (z 0, z 1)))⟩
  property := by
    rintro z ⟨i, hi | hi⟩ <;> fin_cases i <;> simp_all

@[simp]
theorem GenLoop.fromDoubleLoop_apply (β : Ω (Ω X x) (Path.refl x)) (z : I^(Fin 2)) :
    GenLoop.fromDoubleLoop β z = β (z 0) (z 1) :=
  (rfl)

/-- {name}`fundamentalGroupLoopSpaceMulEquiv` sends the class of a double loop to the class of its
square. -/
@[simp]
theorem HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk
    (β : Ω (Ω X x) (Path.refl x)) :
    fundamentalGroupLoopSpaceMulEquiv (FundamentalGroup.fromPath (.mk β)) =
      ⟦GenLoop.fromDoubleLoop β⟧ := by
  rw [fundamentalGroupLoopSpaceMulEquiv_apply, pi1MulEquivFundamentalGroup_symm_fromPath_mk,
    pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph]
  refine congrArg _ (GenLoop.ext _ _ fun z => ?_)
  rw [GenLoop.fromDoubleLoop_apply, GenLoop.genLoopLoopHomeomorph_apply,
    GenLoop.genLoopEquivOfUnique_symm_apply]
  -- the cube coordinates `Fin.castSucc default` and `Fin.last 1` are `0` and `1`
  simp only [Nat.reduceAdd, Fin.default_eq_zero, Fin.isValue, Fin.castSucc_zero, Fin.reduceLast]

/-- *Every element of $`\pi_2(X, x)` comes from a double loop*: it is the image under
{name}`fundamentalGroupLoopSpaceMulEquiv` of the class of a loop at the constant loop in
{lean}`Ω X x`. -/
theorem HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_surjective :
    Function.Surjective fun β : Ω (Ω X x) (Path.refl x) =>
      fundamentalGroupLoopSpaceMulEquiv (FundamentalGroup.fromPath (.mk β)) := by
  -- An element of the fundamental group is `FundamentalGroup.fromPath` of its `toPath` by
  -- structure eta for `CategoryTheory.End.of`.
  have hfrom : Function.Surjective (FundamentalGroup.fromPath (x := (Path.refl x : Ω X x))) :=
    fun g ↦ ⟨g.toPath, rfl⟩
  exact fundamentalGroupLoopSpaceMulEquiv.surjective.comp
    (hfrom.comp Path.Homotopic.Quotient.mk_surjective)

section Natural

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

/-- The shift {name}`loopSpaceEquiv` is natural: it commutes with the maps induced on homotopy sets
by a based map {lean}`f` and by any map {lean}`F` of cube-loop spaces that postcomposes with
{lean}`f`. -/
theorem ContinuousMap.loopSpaceEquiv_map (f : C(X, Y)) (hf : f x = y)
    (F : C(Ω^ N X x, Ω^ N Y y)) (hFf : ∀ γ t, F γ t = f (γ t))
    (a : HomotopyGroup M (Ω^ N X x) GenLoop.const) :
    loopSpaceEquiv (map F (GenLoop.ext _ _ fun t => (hFf _ t).trans hf) a) =
      map f hf (loopSpaceEquiv a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [map_mk, loopSpaceEquiv_mk, loopSpaceEquiv_mk, map_mk]
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    simp [hFf]

/-- The $`\pi_n` form of the shift is natural, for any map {lean}`F` of cube-loop spaces that
postcomposes with {lean}`f`. -/
theorem ContinuousMap.piLoopSpaceMulEquiv_map (f : C(X, Y)) (hf : f x = y) (m n : ℕ)
    (F : C(Ω^ (Fin n) X x, Ω^ (Fin n) Y y)) (hFf : ∀ γ t, F γ t = f (γ t))
    (a : π_ (m + 1) (Ω^ (Fin n) X x) GenLoop.const) :
    piLoopSpaceMulEquiv m n (map F (GenLoop.ext _ _ fun t => (hFf _ t).trans hf) a) =
      map f hf (piLoopSpaceMulEquiv m n a) := by
  rw [piLoopSpaceMulEquiv_apply, piLoopSpaceMulEquiv_apply, loopSpaceMulEquiv_apply,
    loopSpaceMulEquiv_apply]
  exact (congrArg (congrMulEquiv finSumFinEquiv) (f.loopSpaceEquiv_map hf F hFf a)).trans
    (f.map_congrMulEquiv hf finSumFinEquiv _).symm

/-- The shift {name}`pathLoopSpaceMulEquiv` is natural: it commutes with the maps induced on
homotopy groups by a based map {lean}`f` and by any map {lean}`F` of loop spaces that postcomposes
loops with {lean}`f`. -/
theorem ContinuousMap.pathLoopSpaceMulEquiv_map (f : C(X, Y)) (hf : f x = y)
    (F : C(Ω X x, Ω Y y)) (hFf : ∀ γ t, F γ t = f (γ t)) (m : ℕ)
    (a : π_ (m + 1) (Ω X x) (Path.refl x)) :
    pathLoopSpaceMulEquiv m (map F (Path.ext (funext fun t => (hFf _ t).trans hf)) a) =
      map f hf (pathLoopSpaceMulEquiv m a) := by
  -- the loop space `Ω X x` is `Ω^ (Fin 1) X x` through `homeomorphOfUnique`, under which `F`
  -- becomes the postcomposition with `f` on cube loops
  let F' : C(Ω^ (Fin 1) X x, Ω^ (Fin 1) Y y) :=
    ⟨GenLoop.map f hf, GenLoop.continuous_map f hf⟩
  rw [pathLoopSpaceMulEquiv_apply, pathLoopSpaceMulEquiv_apply]
  have key : (homeomorphMulEquivOfEq (N := Fin (m + 1)) (GenLoop.homeomorphOfUnique (Fin 1))
      (GenLoop.homeomorphOfUnique_const (Fin 1))).symm
        (map F (Path.ext (funext fun t => (hFf _ t).trans hf)) a) =
      map (y := (GenLoop.const : Ω^ (Fin 1) Y y)) F'
        (GenLoop.map_const f hf)
        ((homeomorphMulEquivOfEq (N := Fin (m + 1)) (GenLoop.homeomorphOfUnique (Fin 1))
          (GenLoop.homeomorphOfUnique_const (Fin 1))).symm a) := by
    induction a using Quotient.inductionOn with
    | h p =>
      refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => GenLoop.ext _ _ fun s => ?_)
      simp [F', hFf]
  rw [key]
  exact f.piLoopSpaceMulEquiv_map hf m 1 F' (fun p t => GenLoop.map_apply f hf p t) _

end Natural

end

namespace TauCeti

open HomotopyGroup

variable {X : Type*} [TopologicalSpace X]

/-- The fixed-interval loop space {lean}`Ω X x` is path connected if and only if the fundamental
group {lean}`FundamentalGroup X x` is trivial. -/
theorem pathConnectedSpace_loopSpace_iff (x : X) :
    PathConnectedSpace (Ω X x) ↔ Subsingleton (FundamentalGroup X x) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  have hne : Nonempty (ZerothHomotopy (Ω X x)) := ⟨ZerothHomotopy.mk (Path.refl x)⟩
  simp only [hne, true_and]
  exact zerothHomotopyLoopSpaceEquivFundamentalGroup.subsingleton_congr

/-- The fixed-interval loop space {lean}`Ω X x` is path connected if and only if {lean}`π_ 1 X x` is
trivial. -/
theorem pathConnectedSpace_loopSpace_iff_subsingleton_pi1 (x : X) :
    PathConnectedSpace (Ω X x) ↔ Subsingleton (π_ 1 X x) :=
  (pathConnectedSpace_loopSpace_iff x).trans
    pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton_congr

/-- The fixed-interval double loop space {lean}`Ω (Ω X x) (Path.refl x)` is path connected if and
only if {lean}`π_ 2 X x` is trivial. -/
theorem pathConnectedSpace_doubleLoopSpace_iff (x : X) :
    PathConnectedSpace (Ω (Ω X x) (Path.refl x)) ↔ Subsingleton (π_ 2 X x) :=
  (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 (Path.refl x)).trans
    (pathLoopSpaceMulEquiv (X := X) (x := x) 0).toEquiv.subsingleton_congr

/-- The space {lean}`Ω^ N X x` of generalized loops is path connected if and only if the homotopy
group {lean}`HomotopyGroup N X x` is trivial: its path components are the elements of that group. -/
theorem pathConnectedSpace_genLoop_iff {N : Type*} (x : X) :
    PathConnectedSpace (Ω^ N X x) ↔ Subsingleton (HomotopyGroup N X x) := by
  rw [pathConnectedSpace_iff_zerothHomotopy, zerothHomotopyEquiv.subsingleton_congr]
  exact and_iff_right ⟨ZerothHomotopy.mk GenLoop.const⟩

/-- The fundamental group of the space {lean}`Ω^ (Fin n) X x` of {lean}`n`-dimensional generalized
loops, based at the constant loop, is trivial if and only if {lean}`π_ (n + 1) X x` is trivial. -/
theorem subsingleton_fundamentalGroup_genLoop_iff (n : ℕ) (x : X) :
    Subsingleton (FundamentalGroup (Ω^ (Fin n) X x) GenLoop.const) ↔
      Subsingleton (π_ (n + 1) X x) :=
  pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton_congr.trans
    ((piLoopSpaceMulEquiv 0 n).toEquiv.trans
      (congrEquiv (finCongr (by omega)))).subsingleton_congr

/-- *Simple connectivity of a space of generalized loops.* The space {lean}`Ω^ (Fin n) X x` of
{lean}`n`-dimensional generalized loops is simply connected if and only if {lean}`π_ n X x` and
{lean}`π_ (n + 1) X x` are both trivial. For $`n = 2` this says that the double loop space of
{lean}`X` is simply connected exactly when $`\pi_2(X, x)` and $`\pi_3(X, x)` vanish. -/
theorem simplyConnectedSpace_genLoop_iff (n : ℕ) (x : X) :
    SimplyConnectedSpace (Ω^ (Fin n) X x) ↔
      Subsingleton (π_ n X x) ∧ Subsingleton (π_ (n + 1) X x) := by
  rw [← pathConnectedSpace_genLoop_iff, ← subsingleton_fundamentalGroup_genLoop_iff]
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => ?_⟩
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup GenLoop.const

/-- The homotopy group {lean}`π_ k (Ω X x) (Path.refl x)` (including $`k = 0`) is trivial if and
only if {lean}`π_ (k + 1) X x` is trivial. -/
theorem subsingleton_homotopyGroup_loopSpace_iff (x : X) (k : ℕ) :
    Subsingleton (π_ k (Ω X x) (Path.refl x)) ↔ Subsingleton (π_ (k + 1) X x) := by
  cases k with
  | zero =>
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Path.refl x)).symm.trans
      (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 x)
  | succ m => exact (pathLoopSpaceMulEquiv (X := X) (x := x) m).toEquiv.subsingleton_congr

/-- All homotopy groups $`\pi_k(\Omega X x, \operatorname{refl}(x))` (including $`k = 0`) are
trivial if and only if $`\pi_{n + 1} X x` is trivial for every $`n : \mathbb{N}`. -/
theorem forall_subsingleton_homotopyGroup_loopSpace_iff (x : X) :
    (∀ k : ℕ, Subsingleton (π_ k (Ω X x) (Path.refl x))) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 1) X x) :=
  forall_congr' (subsingleton_homotopyGroup_loopSpace_iff x)

/-- All homotopy groups of the fixed-interval double loop space {lean}`Ω (Ω X x) (Path.refl x)`
(including $`k = 0`) are trivial if and only if $`\pi_{n + 2} X x` is trivial for every
$`n : \mathbb{N}`. -/
theorem forall_subsingleton_homotopyGroup_doubleLoopSpace_iff (x : X) :
    (∀ k : ℕ, Subsingleton (π_ k (Ω (Ω X x) (Path.refl x)) (Path.refl (Path.refl x)))) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 2) X x) :=
  (forall_subsingleton_homotopyGroup_loopSpace_iff (Path.refl x)).trans
    (forall_congr' fun n ↦
      (pathLoopSpaceMulEquiv (X := X) (x := x) n).toEquiv.subsingleton_congr)

/-- *The path components of the double loop space are the second homotopy group.* The component of a
double loop $`\gamma` is sent to the class of $`\gamma` under the loop-space shift. -/
noncomputable def zerothHomotopyDoubleLoopSpaceEquiv (x : X) :
    ZerothHomotopy (Ω (Ω X x) (Path.refl x)) ≃ π_ 2 X x :=
  zerothHomotopyLoopSpaceEquivFundamentalGroup.trans fundamentalGroupLoopSpaceMulEquiv.toEquiv

/-- The component of a double loop {lean}`γ` is the image of its homotopy class under
{name}`fundamentalGroupLoopSpaceMulEquiv`. -/
@[simp]
theorem zerothHomotopyDoubleLoopSpaceEquiv_mk (x : X) (γ : Ω (Ω X x) (Path.refl x)) :
    zerothHomotopyDoubleLoopSpaceEquiv x (.mk γ) =
      fundamentalGroupLoopSpaceMulEquiv (FundamentalGroup.fromPath (.mk γ)) :=
  congrArg fundamentalGroupLoopSpaceMulEquiv (zerothHomotopyLoopSpaceEquivFundamentalGroup_mk γ)

/-- The component of the constant double loop is the identity of $`\pi_2(X, x)`. -/
-- `high` priority: `simp` does not reduce the right-hand side of the general `_mk` lemma to `1`.
@[simp high]
theorem zerothHomotopyDoubleLoopSpaceEquiv_mk_refl (x : X) :
    zerothHomotopyDoubleLoopSpaceEquiv x
        (.mk (Path.refl (Path.refl x) : Ω (Ω X x) (Path.refl x))) = 1 := by
  rw [zerothHomotopyDoubleLoopSpaceEquiv_mk]
  -- the class of the constant path is the identity of the fundamental group
  exact fundamentalGroupLoopSpaceMulEquiv.map_one

end TauCeti
