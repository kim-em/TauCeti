/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.ComplexProjectiveSpace.Line.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective line induces an isomorphism on $`\pi_2(\mathrm{CP}^n)`

An ordered orthonormal two-frame $`f = (f_0, f_1)` of $`\mathbb{C}^{n+1}` spans a complex plane,
whose projective line is the image of $`\iota_f : \mathrm{CP}^1 \to \mathrm{CP}^n`,
$`[a : b] \mapsto [a f_0 + b f_1]`
({forward_lean}`(TauCeti.ComplexProjectiveSpace.lineMap n).curry f`). The map $`\iota_f` is covered
by the isometric embedding $`S^3 \to S^{2n+1}`, $`(a, b) \mapsto a f_0 + b f_1`, of unit spheres,
which commutes with unit complex scalars. So $`\iota_f` is a map of Hopf fibrations, and on the
fibres over $`[e_0]` and $`[f_0]` it is the identity of the circle, read through
$`u \mapsto u \cdot e_0` and $`u \mapsto u \cdot f_0`. Naturality of the boundary map of the Hopf
fibration ({name}`TauCeti.ComplexProjectiveSpace.hopfBoundary_homotopyGroupMap_of_smul_comm`) then
shows that $`\iota_f` intertwines the boundary maps $`\pi_{k+1}(\mathrm{CP}^1) \to \pi_k(S^1)` and
$`\pi_{k+1}(\mathrm{CP}^n) \to \pi_k(S^1)` of the two Hopf fibrations
({forward}`TauCeti.ComplexProjectiveSpace.hopfBoundary_homotopyGroupMap_lineMap`).

In degree two both boundary maps are isomorphisms onto $`\pi_1(S^1)`
({name}`TauCeti.ComplexProjectiveSpace.bijective_hopfBoundary`), so $`\iota_f` induces an
isomorphism $`\pi_2(\mathrm{CP}^1, [e_0]) \cong \pi_2(\mathrm{CP}^n, [f_0])`
({forward}`TauCeti.ComplexProjectiveSpace.lineHomotopyGroupMulEquiv`). Composing with the
homeomorphism $`\mathrm{CP}^1 \simeq_{t} S^2` of the Hopf map, the projective line as a two-sphere,
$`\sigma_f : S^2 \to \mathrm{CP}^n` ({name}`TauCeti.ComplexProjectiveSpace.lineSphereFamily`),
induces an isomorphism $`\pi_2(S^2, \mathrm{north}) \cong \pi_2(\mathrm{CP}^n, [f_0])`
({forward}`TauCeti.ComplexProjectiveSpace.lineSphereHomotopyGroupMulEquiv`), so it sends a generator
of $`\pi_2(S^2)` to a generator of $`\pi_2(\mathrm{CP}^n)`. No sign normalization of this generator
is fixed here. The two-sphere $`\sigma_f` is meant as input for a based loop
$`S^1 \to \Omega \mathrm{CP}^n` adjoint to a projective line; that loop is not constructed in this
file.

Homotopy groups are indexed as in {name}`TauCeti.ComplexProjectiveSpace.hopfBoundary`: $`\pi_{k+1}`
is modelled on the cube $`I^{\operatorname{Option} N}` for a finite type $`N` of cardinality $`k`,
so $`\pi_2` is the case {forward_lean}`Nat.card N = 1`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.hopfBoundary_homotopyGroupMap_lineMap`: the projective
  line of $`f` intertwines the boundary maps of the Hopf fibrations of $`\mathrm{CP}^1` and
  $`\mathrm{CP}^n`, in every degree.
* {forward}`TauCeti.ComplexProjectiveSpace.bijective_homotopyGroupMap_lineMap`: the projective line
  induces a bijection $`\pi_2(\mathrm{CP}^1, [e_0]) \to \pi_2(\mathrm{CP}^n, [f_0])`.
* {forward}`TauCeti.ComplexProjectiveSpace.bijective_homotopyGroupMap_lineSphereFamily`: the
  projective line as a two-sphere induces a bijection
  $`\pi_2(S^2, \mathrm{north}) \to \pi_2(\mathrm{CP}^n, [f_0])`.
* {forward}`TauCeti.ComplexProjectiveSpace.lineHomotopyGroupMulEquiv`,
  {forward}`TauCeti.ComplexProjectiveSpace.lineSphereHomotopyGroupMulEquiv`: these bijections as
  group isomorphisms.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.41 and Example 4.45.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.5 (the projective lines in the proof
  of Proposition 6.38).
-/

public section

noncomputable section

open CategoryTheory Metric

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {N : Type*} (f : finiteOrthonormalFrame ℂ 2 (n + 1))

/-- The first standard basis vector {name}`e₀` of $`\mathbb{C}^2`, a unit vector. -/
private abbrev e₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

variable [Finite N]

/-- *The projective line intertwines the Hopf boundary maps.* The projective line
$`\iota_f : \mathrm{CP}^1 \to \mathrm{CP}^n` of an orthonormal two-frame {lean}`f` carries the
boundary map $`\pi_{k+1}(\mathrm{CP}^1, [e_0]) \to \pi_k(S^1, 1)` of the Hopf fibration of
$`\mathrm{CP}^1` to that of $`\mathrm{CP}^n` at $`[f_0]`: $`\partial (\iota_f)_* a = \partial a`. -/
@[simp]
theorem hopfBoundary_homotopyGroupMap_lineMap
    (a : HomotopyGroup (Option N) (ComplexProjectiveSpace 1)
      (mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩)) :
    hopfBoundary (f.toSphere 0) N
        (HomotopyGroup.map ((lineMap n).curry f) (lineMap_mk_single_zero f) a) =
      hopfBoundary ⟨EuclideanSpace.single 0 1, by simp⟩ N a :=
  hopfBoundary_homotopyGroupMap_of_smul_comm (lineVector_smul f) (lineMap_mk_lineVector f) e₀
    (Subtype.ext <| by simp) _ a

/-- *The projective line induces an isomorphism on $`\pi_2`.* For an orthonormal two-frame {lean}`f`
of $`\mathbb{C}^{n+1}`, the projective line $`\iota_f : \mathrm{CP}^1 \to \mathrm{CP}^n` induces a
bijection $`\pi_2(\mathrm{CP}^1, [e_0]) \to \pi_2(\mathrm{CP}^n, [f_0])`: it commutes with the
boundary maps of the Hopf fibrations, which are both bijections onto $`\pi_1(S^1)`. -/
theorem bijective_homotopyGroupMap_lineMap [Nonempty N] (hN : Nat.card N < 2) :
    Function.Bijective
      (HomotopyGroup.map (N := Option N) ((lineMap n).curry f)
        (lineMap_mk_single_zero f)) := by
  have hn := finiteOrthonormalFrame.nonempty_iff_le.1 ⟨f⟩
  refine (Function.Bijective.of_comp_iff' (bijective_hopfBoundary (f.toSphere 0)
    (N := N) (by omega)) _).1 ?_
  rw [show hopfBoundary (f.toSphere 0) N ∘
      HomotopyGroup.map ((lineMap n).curry f) (lineMap_mk_single_zero f) =
    hopfBoundary _ N from funext (hopfBoundary_homotopyGroupMap_lineMap f)]
  exact bijective_hopfBoundary _ (by omega)

/-- *The projective line as a two-sphere induces an isomorphism on $`\pi_2`.* For an orthonormal
two-frame {lean}`f` of $`\mathbb{C}^{n+1}`, the two-sphere $`\sigma_f : S^2 \to \mathrm{CP}^n`,
$`h (a, b) \mapsto [a f_0 + b f_1]`, induces a bijection
$`\pi_2(S^2, \mathrm{north}) \to \pi_2(\mathrm{CP}^n, [f_0])`. -/
theorem bijective_homotopyGroupMap_lineSphereFamily [Nonempty N] (hN : Nat.card N < 2) :
    Function.Bijective
      (HomotopyGroup.map (N := Option N) (lineSphereFamily n f)
        (lineSphereFamily_apply_north f)) := by
  have hcomp : ((lineMap n).curry f).comp homeomorphSphere2.symm.toContinuousMap =
      lineSphereFamily n f := ContinuousMap.ext fun x ↦ (lineSphereFamily_apply f x).symm
  rw [← HomotopyGroup.map_comp_map_of_comp_eq hcomp (lineMap_mk_single_zero f)
    homeomorphSphere2_symm_north]
  exact (bijective_homotopyGroupMap_lineMap f hN).comp
    (HomotopyGroup.homeomorphEquivOfEq homeomorphSphere2.symm
      homeomorphSphere2_symm_north).bijective

variable [DecidableEq N] [Nonempty N]

/-- The isomorphism $`\pi_2(\mathrm{CP}^1, [e_0]) \simeq_{*} \pi_2(\mathrm{CP}^n, [f_0])` induced by
the projective line of an orthonormal two-frame {lean}`f`. -/
def lineHomotopyGroupMulEquiv (hN : Nat.card N < 2) :
    HomotopyGroup (Option N) (ComplexProjectiveSpace 1)
      (mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩) ≃*
      HomotopyGroup (Option N) (ComplexProjectiveSpace n) (mk n (f.toSphere 0)) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom ((lineMap n).curry f) (lineMap_mk_single_zero f))
    (bijective_homotopyGroupMap_lineMap f hN)

@[simp]
theorem lineHomotopyGroupMulEquiv_apply (hN : Nat.card N < 2)
    (a : HomotopyGroup (Option N) (ComplexProjectiveSpace 1)
      (mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩)) :
    lineHomotopyGroupMulEquiv f hN a =
      HomotopyGroup.map ((lineMap n).curry f) (lineMap_mk_single_zero f) a :=
  (rfl)

/-- The isomorphism $`\pi_2(S^2, \mathrm{north}) \simeq_{*} \pi_2(\mathrm{CP}^n, [f_0])` induced by
the projective line of an orthonormal two-frame {lean}`f`, parametrized by the two-sphere through
the Hopf map. -/
def lineSphereHomotopyGroupMulEquiv (hN : Nat.card N < 2) :
    HomotopyGroup (Option N) Sphere2 Sphere2.north ≃*
      HomotopyGroup (Option N) (ComplexProjectiveSpace n) (mk n (f.toSphere 0)) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom _ (lineSphereFamily_apply_north f))
    (bijective_homotopyGroupMap_lineSphereFamily f hN)

@[simp]
theorem lineSphereHomotopyGroupMulEquiv_apply (hN : Nat.card N < 2)
    (a : HomotopyGroup (Option N) Sphere2 Sphere2.north) :
    lineSphereHomotopyGroupMulEquiv f hN a =
      HomotopyGroup.map (lineSphereFamily n f) (lineSphereFamily_apply_north f) a :=
  (rfl)

end TauCeti.ComplexProjectiveSpace
