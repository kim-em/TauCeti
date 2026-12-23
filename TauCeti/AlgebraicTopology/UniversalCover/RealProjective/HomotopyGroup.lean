/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Equiv.Int
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Topology.Homotopy.HomotopyGroup.Covering

import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The higher homotopy groups of real projective space

The antipodal quotient $`\operatorname{mk}(n) : S^n \to \mathrm{RP}^n` is a covering map
({name}`TauCeti.RealProjectiveSpace.isCoveringMap_mk`), so it induces isomorphisms
$`\pi_k(S^n, e) \simeq_{*} \pi_k(\mathrm{RP}^n, \operatorname{mk}(n, e))` for every $`k \ge 2`
({name}`IsCoveringMap.homotopyGroupPiMulEquiv`). Through the connectivity of spheres and
$`\pi_n(S^n) \cong \mathbb{Z}` this gives, for $`n \ge 2`:

* $`\pi_k(\mathrm{RP}^n)` is trivial for $`2 \le k < n`;
* $`\pi_n(\mathrm{RP}^n) \cong \mathbb{Z}`.

Hence, by the general facts on groups isomorphic to $`\mathbb{Z}`
({name}`TauCeti.not_isMulTorsion_of_addEquiv_int` and
{name}`TauCeti.not_surjective_pow_of_addEquiv_int`), $`\pi_n(\mathrm{RP}^n)` is not a torsion group,
no power map $`a \mapsto a^d` with $`d \ne 1` is surjective on it, and $`\mathrm{RP}^n` is not
aspherical. The power maps on $`\pi_n` of the projectivization
$`\mathbb{P}\,\mathbb{R}\,(\operatorname{Fin}(n + 1) \to \mathbb{R})` are not surjective either, by
transport along {name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Squaring not being
surjective on $`\pi_n(\mathrm{RP}^n)` is the hypothesis of Theorems 5.15 and C of Barraud, Damian,
Humilière and Oancea on closed characteristics in cotangent bundles, for the non-orientable
$`\mathrm{RP}^n` with $`n` even. Their hypothesis for Theorem 5.10 and Theorem A is verified for
$`\mathrm{RP}^n` in the module
{module -checked}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.RealProjectiveSpace`.

For $`n = 2` the first nontrivial higher group is $`\pi_2(\mathrm{RP}^2) \cong \mathbb{Z}`; for
$`n = 4` it is $`\pi_4(\mathrm{RP}^4) \cong \mathbb{Z}`.

## Main definitions

* {forward}`TauCeti.RealProjectiveSpace.homotopyGroupAddEquiv`:
  $`\pi_n(\mathrm{RP}^n, \operatorname{mk}(n, e)) \cong \mathbb{Z}` for $`n \ge 2`.

## Main results

* {forward}`TauCeti.RealProjectiveSpace.subsingleton_homotopyGroup_of_lt`: $`\pi_k(\mathrm{RP}^n)`
  is trivial for $`2 \le k < n`.
* {forward}`TauCeti.RealProjectiveSpace.nontrivial_homotopyGroup`: $`\pi_n(\mathrm{RP}^n)` is
  nontrivial for $`n \ge 2`.
* {forward}`TauCeti.RealProjectiveSpace.not_isMulTorsion_homotopyGroup`: $`\pi_n(\mathrm{RP}^n)` is
  not a torsion group.
* {forward}`TauCeti.RealProjectiveSpace.not_surjective_pow_homotopyGroup`: $`a \mapsto a^d` is not
  surjective on $`\pi_n(\mathrm{RP}^n)` for $`d \ne 1`.
* {forward}`TauCeti.RealProjectiveSpace.not_surjective_pow_homotopyGroup_projectivization`: the same
  on $`\pi_n` of $`\mathbb{P}\,\mathbb{R}\,(\operatorname{Fin}(n + 1) \to \mathbb{R})`.
* {forward}`TauCeti.RealProjectiveSpace.not_isAspherical`: $`\mathrm{RP}^n` is not aspherical for
  $`n \ge 2`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 4.1 (covering
  spaces and higher homotopy groups) and Corollary 4.25 ($`\pi_n(S^n) \cong \mathbb{Z}`).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorems 5.15 and C.
-/

public section

noncomputable section

open Metric Module
open scoped LinearAlgebra.Projectivization Topology Topology.Homotopy

namespace TauCeti

namespace RealProjectiveSpace

variable (n : ℕ)

/-- *The homotopy groups of $`\mathrm{RP}^n` vanish strictly between $`1` and {lean}`n`.* The
homotopy group $`\pi_k(\mathrm{RP}^n, x)` is trivial for $`2 \le k < n`, since the antipodal
covering identifies it with $`\pi_k(S^n)`. -/
theorem subsingleton_homotopyGroup_of_lt {k : ℕ} (hk : k + 2 < n) (x : RealProjectiveSpace n) :
    Subsingleton (π_ (k + 2) (RealProjectiveSpace n) x) := by
  obtain ⟨e, rfl⟩ := mk_surjective n x
  have := subsingleton_homotopyGroup_sphere_of_lt
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)) (N := Fin (k + 2))
    (by simpa using hk) e
  exact ((isCoveringMap_mk n).homotopyGroupPiMulEquiv e k).symm.toEquiv.subsingleton

/-- *The {lean}`n`-th homotopy group of $`\mathrm{RP}^n` is $`\mathbb{Z}`* for $`n \ge 2`: the
antipodal covering identifies $`\pi_{n+2}(\mathrm{RP}^{n+2}, \operatorname{mk}(e))` with
$`\pi_{n+2}(S^{n+2}, e)`, which is $`\mathbb{Z}` through the Hurewicz isomorphism and the standard
orientation of $`S^{n+2}` ({name}`TauCeti.homotopyGroupSphereAddEquiv`). -/
def homotopyGroupAddEquiv (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) :
    Additive (π_ (n + 2) (RealProjectiveSpace (n + 2)) (mk (n + 2) e)) ≃+ ℤ :=
  ((isCoveringMap_mk (n + 2)).homotopyGroupPiMulEquiv e n).symm.toAdditive.trans
    (homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (n + 2 + 1)) ℝ) e)

/-- {name}`TauCeti.RealProjectiveSpace.homotopyGroupAddEquiv` lifts a class along the antipodal
covering and evaluates the lift by {name}`TauCeti.homotopyGroupSphereAddEquiv`. -/
theorem homotopyGroupAddEquiv_apply (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)
    (a : Additive (π_ (n + 2) (RealProjectiveSpace (n + 2)) (mk (n + 2) e))) :
    homotopyGroupAddEquiv n e a =
      homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (n + 2 + 1)) ℝ) e
        (Additive.ofMul (((isCoveringMap_mk (n + 2)).homotopyGroupPiMulEquiv e n).symm
          a.toMul)) :=
  (rfl)

/-- *$`\pi_n(\mathrm{RP}^n)` is not a torsion group* for $`n \ge 2`, since it is $`\mathbb{Z}`. -/
theorem not_isMulTorsion_homotopyGroup (x : RealProjectiveSpace (n + 2)) :
    ¬ IsMulTorsion (π_ (n + 2) (RealProjectiveSpace (n + 2)) x) := by
  obtain ⟨e, rfl⟩ := mk_surjective (n + 2) x
  exact not_isMulTorsion_of_addEquiv_int (homotopyGroupAddEquiv n e)

/-- *$`\pi_n(\mathrm{RP}^n)` is nontrivial* for $`n \ge 2`, since it is $`\mathbb{Z}`. -/
theorem nontrivial_homotopyGroup (x : RealProjectiveSpace (n + 2)) :
    Nontrivial (π_ (n + 2) (RealProjectiveSpace (n + 2)) x) := by
  obtain ⟨e, rfl⟩ := mk_surjective (n + 2) x
  exact (Additive.ofMul.trans (homotopyGroupAddEquiv n e).toEquiv).nontrivial

/-- *No power map other than the identity is surjective on $`\pi_n(\mathrm{RP}^n)`* for $`n \ge 2`,
since $`\pi_n(\mathrm{RP}^n) \cong \mathbb{Z}` and $`1` is not a multiple of $`d \ne 1`. For
$`d = 2` this says that $`\pi_n(\mathrm{RP}^n) \otimes \mathbb{Z}/2` is nonzero. -/
theorem not_surjective_pow_homotopyGroup (x : RealProjectiveSpace (n + 2)) {d : ℕ} (hd : d ≠ 1) :
    ¬ Function.Surjective fun a : π_ (n + 2) (RealProjectiveSpace (n + 2)) x ↦ a ^ d := by
  obtain ⟨e, rfl⟩ := mk_surjective (n + 2) x
  exact not_surjective_pow_of_addEquiv_int (homotopyGroupAddEquiv n e) hd

/-- *No power map other than the identity is surjective on $`\pi_n` of
{lean}`ℙ ℝ (Fin (n + 1) → ℝ)`* for $`n \ge 2`: for every point {lean}`q` and every $`d \ne 1`, the
map $`a \mapsto a^d` on
$`\pi_n(\mathbb{P}\,\mathbb{R}\,(\operatorname{Fin}(n + 1) \to \mathbb{R}), q) \cong \mathbb{Z}` is
not surjective. -/
theorem not_surjective_pow_homotopyGroup_projectivization (q : ℙ ℝ (Fin (n + 2 + 1) → ℝ))
    {d : ℕ} (hd : d ≠ 1) :
    ¬ Function.Surjective fun a : π_ (n + 2) (ℙ ℝ (Fin (n + 2 + 1) → ℝ)) q ↦ a ^ d := by
  intro h
  let e := homeomorphProjectivization (n + 2)
  let φ := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (n + 2)) e (e.apply_symm_apply q)
  refine not_surjective_pow_homotopyGroup n (e.symm q) hd fun a ↦ ?_
  obtain ⟨b, hb⟩ := h (φ a)
  exact ⟨φ.symm b, by simp only [← map_pow, hb, MulEquiv.symm_apply_apply]⟩

/-- *Real projective space $`\mathrm{RP}^n` is not aspherical* for $`n \ge 2`: its {lean}`n`-th
homotopy group is $`\mathbb{Z}`. -/
theorem not_isAspherical (x : RealProjectiveSpace (n + 2)) :
    ¬ IsAspherical (RealProjectiveSpace (n + 2)) x := fun h ↦
  have := nontrivial_homotopyGroup n x
  not_subsingleton _ ((isAspherical_iff.1 h).2 n)

end RealProjectiveSpace

end TauCeti
