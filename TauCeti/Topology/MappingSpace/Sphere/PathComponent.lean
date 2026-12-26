/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.MappingSpace.Sphere.Basic
public import TauCeti.Topology.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Path components of based mapping spaces out of spheres

For $`k \ge 1`, the set of path components of the based mapping space
$`\operatorname{Map}_*(S^k, X)`, with the compact-open topology, is the homotopy group
$`\pi_k(X, x)`: two based maps are joined by a path in $`\operatorname{Map}_*(S^k, X)` exactly when
they are based homotopic. This reads the homeomorphism
$`\operatorname{basedMapSphereHomeomorph} : \operatorname{Map}_*(S^k, X) \simeq_t \Omega^{\operatorname{Fin} k}(X, x)`
on path components and composes it with the identification {name}`HomotopyGroup.zerothHomotopyEquiv`
of $`\pi_k(X, x)` with the path components of the space of generalized loops. It is natural in $`X`.

For $`X = S^n` with $`n \ge 2`, the computation $`\pi_n(S^n) \cong \mathbb{Z}` then gives
$`\pi_0 \operatorname{Map}_*(S^n, S^n) \cong \mathbb{Z}`, in particular
$`\pi_0 \operatorname{Map}_*(S^2, S^2) \cong \mathbb{Z}`.

## Main declarations

* {forward}`TauCeti.zerothHomotopyBasedMapSphereEquiv`:
  $`\pi_0 \operatorname{Map}_*(S^k, X) \simeq \pi_k(X, x)` for $`k \ge 1`, natural in $`X` by
  {forward}`TauCeti.zerothHomotopyBasedMapSphereEquiv_map`.
* {forward}`TauCeti.exists_not_joined_of_nontrivial_homotopyGroup`: if $`\pi_k(X, x) \ne 0`, every
  based map $`S^k \to X` has a based map not joined to it.
* {forward}`TauCeti.zerothHomotopyBasedMapSphereSelfEquivInt`:
  $`\pi_0 \operatorname{Map}_*(S^n, S^n) \simeq \mathbb{Z}` for $`n \ge 2`, given an orthonormal
  basis of $`\mathbb{R}^{n+1}`, which fixes the sign.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter I.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.
-/

public section

noncomputable section

open Metric Topology.Homotopy

namespace TauCeti

section Maps

variable (k : ℕ) [NeZero k] {X : Type*} [TopologicalSpace X] (x : X)
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-- *The path components of $`\operatorname{Map}_*(S^k, X)` are the homotopy group $`\pi_k(X, x)`.*
For $`k \ge 1`, the path component of a based map $`f : S^k \to X` corresponds to the homotopy class
of the generalized loop $`z \mapsto f(\operatorname{sphereCollapse}(z))`. -/
def zerothHomotopyBasedMapSphereEquiv :
    ZerothHomotopy (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) ≃
      HomotopyGroup (Fin k) X x :=
  (basedMapSphereHomeomorph k x s₀).zerothHomotopyCongr.trans HomotopyGroup.zerothHomotopyEquiv

/-- The path component of a based map {lean}`f` corresponds to the class of its generalized loop
{lean}`basedMapSphereHomeomorph k x s₀ f`. -/
@[simp]
theorem zerothHomotopyBasedMapSphereEquiv_mk
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    zerothHomotopyBasedMapSphereEquiv k x s₀ (.mk f) = ⟦basedMapSphereHomeomorph k x s₀ f⟧ := by
  rw [zerothHomotopyBasedMapSphereEquiv, Equiv.trans_apply, Homeomorph.zerothHomotopyCongr_mk]
  exact HomotopyGroup.zerothHomotopyEquiv_mk _

/-- The class of a generalized loop {lean}`p` corresponds to the path component of the based map
{lean}`(basedMapSphereHomeomorph k x s₀).symm p`. -/
@[simp]
theorem zerothHomotopyBasedMapSphereEquiv_symm_mk (p : Ω^ (Fin k) X x) :
    (zerothHomotopyBasedMapSphereEquiv k x s₀).symm (⟦p⟧ : HomotopyGroup (Fin k) X x) =
      .mk ((basedMapSphereHomeomorph k x s₀).symm p) :=
  (Equiv.symm_apply_eq _).2 <| by
    rw [zerothHomotopyBasedMapSphereEquiv_mk, Homeomorph.apply_symm_apply]

/-- *Two based maps $`S^k \to X` are joined by a path in $`\operatorname{Map}_*(S^k, X)` exactly
when they are homotopic relative to the basepoint*, in the cubical form: their generalized loops are
homotopic relative to the boundary of the cube. -/
theorem joined_iff_homotopic_basedMapSphereHomeomorph
    {f g : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x} :
    Joined f g ↔ GenLoop.Homotopic (basedMapSphereHomeomorph k x s₀ f)
      (basedMapSphereHomeomorph k x s₀ g) := by
  rw [GenLoop.homotopic_iff_joined, Homeomorph.joined_iff]

/-- The identification $`\pi_0 \operatorname{Map}_*(S^k, X) \simeq \pi_k(X, x)` is natural in
{lean}`X`: postcomposition by a based map $`g : X \to Y` corresponds to the map {lean}`g` induces on
homotopy groups. -/
theorem zerothHomotopyBasedMapSphereEquiv_map {Y : Type*} [TopologicalSpace Y] {y : Y}
    (g : C(X, Y)) (hg : g x = y)
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    zerothHomotopyBasedMapSphereEquiv k y s₀ (.mk (BasedMap.map g hg f)) =
      HomotopyGroup.map g hg (zerothHomotopyBasedMapSphereEquiv k x s₀ (.mk f)) := by
  rw [zerothHomotopyBasedMapSphereEquiv_mk, zerothHomotopyBasedMapSphereEquiv_mk,
    basedMapSphereHomeomorph_map, HomotopyGroup.map_mk]

/-- *Based spheres outside a path component.* If $`\pi_k(X, x)` is nontrivial, then the based
mapping space $`\operatorname{Map}_*(S^k, X)` is not path connected: for every based sphere
{lean}`y₀` some based sphere $`y_1` is not joined to {lean}`y₀` by a path. -/
theorem exists_not_joined_of_nontrivial_homotopyGroup [Nontrivial (HomotopyGroup (Fin k) X x)]
    (y₀ : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    ∃ y₁ : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x, ¬Joined y₁ y₀ := by
  by_contra! h
  have : Subsingleton (ZerothHomotopy
      (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x)) :=
    ⟨Quotient.ind₂ fun y y' ↦ Quotient.sound ((h y).trans (h y').symm)⟩
  exact not_subsingleton (HomotopyGroup (Fin k) X x)
    (zerothHomotopyBasedMapSphereEquiv k x s₀).symm.subsingleton

end Maps

section Sphere

variable (n : ℕ) (b : OrthonormalBasis (Fin (n + 3)) ℝ (EuclideanSpace ℝ (Fin (n + 3))))
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)

/-- *$`\pi_0 \operatorname{Map}_*(S^m, S^m) \cong \mathbb{Z}` for $`m \ge 2`.* The path components
of the space of based self-maps of the sphere $`S^{n+2} \subseteq \mathbb{R}^{n+3}` are in bijection
with $`\mathbb{Z}`, through $`\pi_{n+2}(S^{n+2}) \cong \mathbb{Z}`
({name}`TauCeti.homotopyGroupSphereAddEquiv`); the orthonormal basis {lean}`b` fixes the sign. For
$`n = 0` this is $`\pi_0 \operatorname{Map}_*(S^2, S^2) \cong \mathbb{Z}`. -/
def zerothHomotopyBasedMapSphereSelfEquivInt :
    ZerothHomotopy (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) s₀ s₀) ≃ ℤ :=
  (zerothHomotopyBasedMapSphereEquiv (n + 2) s₀ s₀).trans
    (Additive.ofMul.trans (homotopyGroupSphereAddEquiv b s₀).toEquiv)

/-- The integer of a path component of based self-maps of the sphere is the image of the
corresponding element of $`\pi_{n+2}(S^{n+2})` under {name}`TauCeti.homotopyGroupSphereAddEquiv`; by
{name}`TauCeti.zerothHomotopyBasedMapSphereEquiv_mk`, for the component of $`f` this element is the
class of the generalized loop of $`f`. -/
@[simp]
theorem zerothHomotopyBasedMapSphereSelfEquivInt_apply
    (c : ZerothHomotopy (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) s₀ s₀)) :
    zerothHomotopyBasedMapSphereSelfEquivInt n b s₀ c =
      homotopyGroupSphereAddEquiv b s₀
        (Additive.ofMul (zerothHomotopyBasedMapSphereEquiv (n + 2) s₀ s₀ c)) := by
  rw [zerothHomotopyBasedMapSphereSelfEquivInt, Equiv.trans_apply, Equiv.trans_apply,
    AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]

end Sphere

end TauCeti
