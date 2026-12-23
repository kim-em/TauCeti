/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.ReducedSuspension
public import TauCeti.Topology.Homotopy.HomotopyGroup.Suspension
import scripts.DocRoles

set_option doc.verso true

/-!
# The suspension homomorphism of spheres

Let $`S^n` be the unit sphere of {forward_lean}`EuclideanSpace ℝ (Fin (n + 1))`, pointed at its
north pole, and $`n \ge 1`. The suspension map $`\sigma : S^n \times I \to S^{n+1}`
({name}`TauCeti.sphereSuspensionMap`) collapses
$`S^n \times \partial I \cup \{\text{north pole}\} \times I` to the north pole, so it descends to
the reduced suspension, where it is the homeomorphism $`\Sigma S^n \simeq_{t} S^{n+1}`
({name}`TauCeti.cubeSphereReducedSuspensionHomeomorph`). Composing the suspension homomorphism from
$`\pi_{m+1}(S^n)` to $`\pi_{m+2}(\Sigma S^n)` ({name}`HomotopyGroup.suspension`) with it gives the
*suspension homomorphism of spheres*

$`E`, a homomorphism from $`\pi_{m+1}(S^n)` to $`\pi_{m+2}(S^{n+1})`,
$`[p] \mapsto [(y, s) \mapsto \sigma(p(y), s)]`

({forward}`TauCeti.sphereSuspensionHom`,
{forward}`TauCeti.sphereSuspensionHom_eq_mapHom_comp_suspension`), the suspension coordinate $`s`
last. It sends the class $`\iota_n` of the collapse $`I^n \to S^n` of the boundary of the cube to
$`\iota_{n+1}` ({forward}`TauCeti.sphereSuspensionHom_sphereGenLoopClass`), since $`\sigma` reads
the cube maps with the interval coordinate last.

## Main declarations

* {forward}`TauCeti.sphereSuspensionHom`: the suspension homomorphism from $`\pi_{m+1}(S^n)` to
  $`\pi_{m+2}(S^{n+1})`.
* {forward}`TauCeti.sphereSuspensionHom_mk`: its value on the class of a generalized loop.
* {forward}`TauCeti.sphereSuspensionHom_sphereGenLoopClass`: it sends $`\iota_n` to $`\iota_{n+1}`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 4.2 (the
  suspension homomorphism and the Freudenthal suspension theorem).
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VII.
-/

public section

noncomputable section

open Metric
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

variable (n : ℕ) [NeZero n]

/-- The *suspension homomorphism of spheres* $`E`, a homomorphism from $`\pi_{m+1}(S^n)` to
$`\pi_{m+2}(S^{n+1})`, sending the class of a generalized loop $`p` to the class of
$`(y, s) \mapsto \sigma(p(y), s)`, where $`\sigma : S^n \times I \to S^{n+1}` is the suspension map
and $`s` is the last cube coordinate ({forward}`TauCeti.sphereSuspensionHom_mk`). It is the
suspension homomorphism from $`\pi_{m+1}(S^n)` to $`\pi_{m+2}(\Sigma S^n)` followed by the map
induced by the homeomorphism $`\Sigma S^n \simeq_{t} S^{n+1}`
({forward}`TauCeti.sphereSuspensionHom_eq_mapHom_comp_suspension`). -/
def sphereSuspensionHom (m : ℕ) :
    π_ (m + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) →*
      π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (sphereNorthPole (n + 1)) :=
  (HomotopyGroup.mapHom (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap
    (by rw [Homeomorph.coe_toContinuousMap, cubeSphereReducedSuspensionHomeomorph_basepoint])).comp
    (HomotopyGroup.suspension _ _ m)

/-- The suspension homomorphism of spheres is the suspension homomorphism from $`\pi_{m+1}(S^n)` to
$`\pi_{m+2}(\Sigma S^n)` followed by the map induced by the homeomorphism
$`\Sigma S^n \simeq_{t} S^{n+1}`. -/
theorem sphereSuspensionHom_eq_mapHom_comp_suspension (m : ℕ) :
    sphereSuspensionHom n m =
      (HomotopyGroup.mapHom (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap
        (by rw [Homeomorph.coe_toContinuousMap,
          cubeSphereReducedSuspensionHomeomorph_basepoint])).comp
        (HomotopyGroup.suspension _ _ m) :=
  (rfl)

variable {n} in
/-- The suspension homomorphism of spheres sends the class of {lean}`p` to the class of any
generalized loop {lean}`q` with $`q(y, s) = \sigma(p(y), s)`, where $`s` is the last cube
coordinate. -/
theorem sphereSuspensionHom_mk {m : ℕ}
    (p : Ω^ (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n))
    (q : Ω^ (Fin (m + 2)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
      (sphereNorthPole (n + 1)))
    (hq : ∀ t, q t = sphereSuspensionMap n (p (Fin.init t), t (Fin.last (m + 1)))) :
    sphereSuspensionHom n m (⟦p⟧ : π_ (m + 1) _ _) = (⟦q⟧ : π_ (m + 2) _ _) := by
  -- `sphereSuspensionHom` is the map induced by the homeomorphism after the suspension
  refine (congrArg (HomotopyGroup.map (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap _)
    (HomotopyGroup.suspension_mk m p)).trans ?_
  rw [HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
    rw [GenLoop.map_apply, GenLoop.suspension_apply, Homeomorph.coe_toContinuousMap,
      cubeSphereReducedSuspensionHomeomorph_mk, hq])

/-- *The suspension of $`\iota_n` is $`\iota_{n+1}`*: the suspension homomorphism sends the class of
the collapse $`I^n \to S^n` of the boundary of the cube to the class of the collapse
$`I^{n+1} \to S^{n+1}`. -/
@[simp]
theorem sphereSuspensionHom_sphereGenLoopClass (m : ℕ) :
    sphereSuspensionHom (m + 1) m (sphereGenLoopClass (m + 1)) = sphereGenLoopClass (m + 2) := by
  rw [sphereGenLoopClass_def, sphereGenLoopClass_def]
  exact sphereSuspensionHom_mk _ _ fun t ↦ by
    rw [sphereGenLoop_apply, sphereGenLoop_apply, sphereSuspensionMap_cubeToSphere,
      Fin.snoc_init_self]

end TauCeti
