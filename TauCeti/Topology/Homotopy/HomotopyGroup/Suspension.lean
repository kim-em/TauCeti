/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The suspension homomorphism on homotopy groups

Let $`(X, x_0)` be a pointed space and $`\Sigma X` its reduced suspension, the quotient of the
cylinder $`X \times I` collapsing both ends and the segment over the basepoint
({name}`TauCeti.ReducedSuspension`), with $`[x, s]` the image of $`(x, s)`. The *suspension* of a
generalized loop $`p : I^n \to X` at $`x_0` is the generalized loop

$`\Sigma p : I^{n+1} \to \Sigma X`, $`(y, s) \mapsto [p y, s]`

of $`\Sigma X`, the suspension coordinate $`s` appended last ({forward}`GenLoop.suspension`). It is
a generalized loop because $`[x_0, s]`, $`[x, 0]` and $`[x, 1]` are all the basepoint. On homotopy
classes it is the *suspension homomorphism*

$`E`, a monoid homomorphism from $`\pi_{n+1}(X, x_0)` to $`\pi_{n+2}(\Sigma X)`

({forward}`HomotopyGroup.suspension`). It is the map induced by the meridians
$`X \to \Omega(\Sigma X)`, $`x \mapsto (s \mapsto [x, s])`, the unit of the suspension–loop
adjunction, followed by the loop-space shift
$`\pi_{n+1}(\Omega(\Sigma X)) \cong \pi_{n+2}(\Sigma X)`
({name}`HomotopyGroup.pathLoopSpaceMulEquiv`), whose last cube coordinate is the loop parameter; so
it is a group homomorphism. It is natural in based maps $`f : X \to Y`:
$`E \circ f_* = (\Sigma f)_* \circ E` ({forward}`HomotopyGroup.suspension_map`).

For spheres, $`\Sigma S^n \cong S^{n+1}`
({name (scope := "TauCeti.AlgebraicTopology.Sphere.ReducedSuspension")}`TauCeti.sphereReducedSuspensionHomeomorph`)
turns $`E` into the maps $`\pi_{n+k}(S^n) \to \pi_{n+k+1}(S^{n+1})` whose colimit is the stable
stem; Freudenthal's theorem says these are isomorphisms for $`k \le n - 2`, and the suspension is
the map $`E` of the EHP sequence.

## Main declarations

* {forward}`GenLoop.suspension`: the suspension $`(y, s) \mapsto [p y, s]` of a generalized loop,
  with {forward}`GenLoop.suspension_apply` and its naturality {forward}`GenLoop.suspension_map`.
* {forward}`HomotopyGroup.suspension`: the suspension homomorphism
  $`\pi_{n+1}(X, x_0) \to_{*} \pi_{n+2}(\Sigma X)`, computed on
  representatives by {forward}`HomotopyGroup.suspension_mk`.
* {forward}`HomotopyGroup.suspension_map`: naturality of the suspension homomorphism in based maps.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 4.2 (the
  suspension map $`\pi_i(X) \to \pi_{i+1}(SX)` and the Freudenthal suspension theorem).
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VII.
-/

public section

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy TauCeti

namespace GenLoop

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {Y : Type*} [TopologicalSpace Y] {y₀ : Y}

/-- The *suspension* of a generalized loop $`p : I^n \to X` at {lean}`x₀`: the generalized loop
$`(y, s) \mapsto [p y, s]` of the reduced suspension $`\Sigma X`, with the suspension coordinate
$`s` last ({forward}`GenLoop.suspension_apply`). It is the family of meridians
$`y \mapsto (s \mapsto [p y, s])` read as a cube whose last coordinate is the loop parameter. -/
def suspension {n : ℕ} (p : Ω^ (Fin n) X x₀) :
    Ω^ (Fin (n + 1)) (ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  genLoopLoopHomeomorph _ n
    (map ReducedSuspension.meridian ReducedSuspension.meridian_basepoint p)

/-- The suspension of {lean}`p` sends $`(y, s)` to $`[p y, s]`, where $`y` is the first {lean}`n`
coordinates and $`s` the last one. -/
@[simp]
theorem suspension_apply {n : ℕ} (p : Ω^ (Fin n) X x₀) (t : I^(Fin (n + 1))) :
    suspension p t = ReducedSuspension.mk (p (Fin.init t), t (Fin.last n)) := by
  rw [suspension, genLoopLoopHomeomorph_apply, map_apply, ReducedSuspension.meridian_apply]
  rfl

/-- The suspension of the constant generalized loop is constant. -/
@[simp]
theorem suspension_const {n : ℕ} :
    suspension (const : Ω^ (Fin n) X x₀) = const :=
  ext _ _ fun t ↦ by simp

/-- *Naturality of the suspension*: suspending the image of {lean}`p` under a based map {lean}`f` is
applying the suspension $`\Sigma f` to the suspension of {lean}`p`. -/
theorem suspension_map {n : ℕ} (f : C(X, Y)) (hf : f x₀ = y₀) (p : Ω^ (Fin n) X x₀) :
    suspension (map f hf p) =
      map (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf) (suspension p) :=
  ext _ _ fun t ↦ by simp

end GenLoop

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {Y : Type*} [TopologicalSpace Y] {y₀ : Y}

variable (X x₀) in
/-- The *suspension homomorphism* $`E : \pi_{n+1}(X, x_0) \to_{*} \pi_{n+2}(\Sigma X)`, sending
the class of a generalized loop $`p` to the class of its suspension $`(y, s) \mapsto [p y, s]`
({forward}`HomotopyGroup.suspension_mk`). It is the map induced by the meridians
$`X \to \Omega(\Sigma X)` followed by the loop-space shift
$`\pi_{n+1}(\Omega(\Sigma X)) \simeq_{*} \pi_{n+2}(\Sigma X)`. -/
def suspension (n : ℕ) :
    π_ (n + 1) X x₀ →* π_ (n + 2) (ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  (pathLoopSpaceMulEquiv n).toMonoidHom.comp
    (mapHom ReducedSuspension.meridian ReducedSuspension.meridian_basepoint)

/-- The suspension homomorphism sends the class of {lean}`p` to the class of its suspension
$`(y, s) \mapsto [p y, s]`. -/
@[simp]
theorem suspension_mk (n : ℕ) (p : Ω^ (Fin (n + 1)) X x₀) :
    suspension X x₀ n (⟦p⟧ : π_ (n + 1) X x₀) =
      (⟦GenLoop.suspension p⟧ :
        π_ (n + 2) (ReducedSuspension X x₀) ReducedSuspension.basepoint) := by
  -- `suspension` applies the meridians and then the loop-space shift
  exact (congrArg (pathLoopSpaceMulEquiv n) (map_mk _ _ p)).trans
    (pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph n _)

/-- *Naturality of the suspension homomorphism*: for a based map $`f : X \to Y`, suspending the
image of a class under {lean}`f` is applying $`\Sigma f` to its suspension,
$`E \circ f_* = (\Sigma f)_* \circ E`. -/
theorem suspension_map (n : ℕ) (f : C(X, Y)) (hf : f x₀ = y₀) (a : π_ (n + 1) X x₀) :
    suspension Y y₀ n (map f hf a) =
      map (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf)
        (suspension X x₀ n a) := by
  induction a using Quotient.inductionOn with
  | h p => rw [map_mk, suspension_mk, suspension_mk, map_mk, GenLoop.suspension_map]

/-- Naturality of the suspension homomorphism, as an equality of homomorphisms:
$`E \circ f_* = (\Sigma f)_* \circ E`. -/
theorem suspension_comp_mapHom (n : ℕ) (f : C(X, Y)) (hf : f x₀ = y₀) :
    (suspension Y y₀ n).comp (mapHom f hf) =
      (mapHom (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf)).comp
        (suspension X x₀ n) :=
  MonoidHom.ext fun a ↦ suspension_map n f hf a

end HomotopyGroup
