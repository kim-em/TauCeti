/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.SymmetricPower.ProjectiveLine
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Algebra.Polynomial.Binomial
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import TauCeti.Topology.Sym.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The second homotopy group of a symmetric power of the Riemann sphere

The binary form identifies the $`n`-th symmetric power of the Riemann sphere with complex projective
space ({name}`Sym.binaryFormDiffeomorph`). Read in the sphere-quotient model of $`\mathrm{CP}^n`,
this is a homeomorphism
{forward_lean (ns := TauCeti)}`(Sym.homeomorphComplexProjectiveSpace : Sym (OnePoint ℂ) n ≃ₜ ComplexProjectiveSpace n)`,
along which the homotopy theory of $`\mathrm{CP}^n` carries over to the symmetric power:

* {forward_lean}`Sym (OnePoint ℂ) n` is simply connected
  ({forward}`Sym.instSimplyConnectedSpaceOnePointComplex`);
* for $`n \ge 1`, its second homotopy group is infinite cyclic, at every base point
  ({forward}`Sym.pi2MulEquivInt`), by the isomorphism $`\pi_2(\mathrm{CP}^n) \simeq_{*} \mathbb{Z}`
  of the Hopf fibration ({name}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt`).

The classes of the spheres along which some of the points move together are computed. Fix an
unordered tuple $`s` of $`m` points and let $`k` further points move together over the Riemann
sphere: the sphere $`z \mapsto k \cdot z + s` of {forward_lean}`Sym (OnePoint ℂ) (k + m)` is sent to
$`k` ({forward}`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`). Indeed, with the
points of $`s` written $`[w_{i0} : w_{i1}]` and $`Q = \prod_i (w_{i1} X - w_{i0})`, the binary form
of $`k \cdot z + s` at a finite point $`z` has the coefficients of $`(X - z)^k Q`
({name}`Sym.binaryForm_replicate_append_ofFn_mk`). These are polynomials of degree at most $`k` in
$`z` ({name}`TauCeti.coeffXSubCPowMul`), whose coefficients of $`z^k` are those of $`(-1)^k Q`, the
binary form of $`k \cdot \infty + s`. So the sphere is a polynomial sphere of degree $`k` in
$`\mathrm{CP}^{k+m}`, whose class is $`k` times the generator
({name}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt_map_riemannSphereSquare_of_polynomial`).

In particular the sphere of a single moving point, {forward_lean}`fun z => z ::ₛ s`, generates
$`\pi_2(\operatorname{Sym}^{m+1}(S^2)) \cong \mathbb{Z}`
({forward}`Sym.pi2MulEquivInt_symm_ofAdd_one`), and the diagonal sphere $`z \mapsto n \cdot z` is
$`n` times the generator. For a Heegaard diagram on the sphere with $`m + 2` basepoints, whose
symmetric product is $`\operatorname{Sym}^{m+1}(S^2)`, the sphere of one moving point is the sphere
class of Heegaard Floer homology.

## Main declarations

* {forward}`Sym.homeomorphComplexProjectiveSpace`: the homeomorphism from
  {forward_lean}`Sym (OnePoint ℂ) n` to $`\mathrm{CP}^n`.
* {forward}`Sym.isLocalDiffeomorph_homeomorphComplexProjectiveSpace`: it is a local biholomorphism.
* {forward}`Sym.instSimplyConnectedSpaceOnePointComplex`: the symmetric powers of the Riemann sphere
  are simply connected.
* {forward}`Sym.pi2MulEquivInt`: $`\pi_2(\operatorname{Sym}^n(S^2)) \simeq_{*} \mathbb{Z}` for
  $`n \ge 1`.
* {forward}`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`: the sphere
  $`z \mapsto k \cdot z + s` is sent to $`k`.
* {forward}`Sym.pi2MulEquivInt_symm_ofAdd_one`: the sphere {forward_lean}`fun z => z ::ₛ s`
  generates $`\pi_2`.
* {forward}`Sym.pi2MulEquivInt_map_riemannSphereSquare_replicate`: the diagonal sphere
  $`z \mapsto n \cdot z` is sent to $`n`.

## References

* I. G. Macdonald, _Symmetric products of an algebraic curve_, Topology *1* (1962), 319–343 (the
  symmetric products of a curve; $`\operatorname{Sym}^n(\mathbb{P}^1) \cong \mathbb{P}^n` is the
  genus-zero case).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004), 1027–1158, Section 2.4 ($`\pi_2` of the symmetric
  products of a surface and the sphere class).
-/

public section

open HomotopyGroup Metric Polynomial TauCeti
open scoped LinearAlgebra.Projectivization OnePoint ContDiff Manifold

namespace Sym

/-! ### The homeomorphism with complex projective space -/

variable {n : ℕ}

/-- *The symmetric power of the Riemann sphere is homeomorphic to $`\mathrm{CP}^n`*: the binary form
{name}`Sym.binaryFormDiffeomorph`, followed by the identification of the projectivization of
$`\mathbb{C}^{n+1}` with the sphere-quotient model {lean}`TauCeti.ComplexProjectiveSpace n`. -/
noncomputable def homeomorphComplexProjectiveSpace :
    Sym (OnePoint ℂ) n ≃ₜ ComplexProjectiveSpace n :=
  letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  binaryFormDiffeomorph.toHomeomorph.trans
    (ComplexProjectiveSpace.homeomorphProjectivization n).symm

/-- The homeomorphism from {forward_lean}`Sym (OnePoint ℂ) n` to $`\mathrm{CP}^n`, read in the
projectivization, is the binary form. -/
@[simp]
theorem homeomorphProjectivization_homeomorphComplexProjectiveSpace (t : Sym (OnePoint ℂ) n) :
    ComplexProjectiveSpace.homeomorphProjectivization n (homeomorphComplexProjectiveSpace t) =
      binaryForm (t.map (OnePoint.equivProjectivization ℂ)) := by
  let := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  simp [homeomorphComplexProjectiveSpace]

/-- The homeomorphism from {forward_lean}`Sym (OnePoint ℂ) n` to $`\mathrm{CP}^n` is a local
biholomorphism: it is the binary form {name}`Sym.binaryFormDiffeomorph` followed by the
biholomorphism between the projectivization and the sphere-quotient model of $`\mathrm{CP}^n`. -/
theorem isLocalDiffeomorph_homeomorphComplexProjectiveSpace :
    letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (homeomorphComplexProjectiveSpace : Sym (OnePoint ℂ) n → ComplexProjectiveSpace n) := by
  let := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  convert (binaryFormDiffeomorph.trans
    (ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm).isLocalDiffeomorph
  ext t
  simp [(ComplexProjectiveSpace.homeomorphProjectivization n).eq_symm_apply]

/-- *The symmetric powers of the Riemann sphere are simply connected*, as $`\mathrm{CP}^n` is. -/
instance instSimplyConnectedSpaceOnePointComplex : SimplyConnectedSpace (Sym (OnePoint ℂ) n) :=
  (homeomorphComplexProjectiveSpace (n := n)).toHomotopyEquiv.simplyConnectedSpace

/-! ### The second homotopy group -/

/-- *$`\pi_2` of the {lean}`n`-th symmetric power of the Riemann sphere is $`\mathbb{Z}`*, for
$`n \ge 1`: the homeomorphism from {forward_lean}`Sym (OnePoint ℂ) n` to $`\mathrm{CP}^n` followed
by the isomorphism $`\pi_2(\mathrm{CP}^n) \simeq_{*} \mathbb{Z}` of the Hopf fibration, at a base
point {lean}`t` sent to the class of a unit vector {lean}`v`. Every point of $`\mathrm{CP}^n` is
such a class ({name}`TauCeti.ComplexProjectiveSpace.mk_surjective`). -/
noncomputable def pi2MulEquivInt (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hn : n ≠ 0)
    {t : Sym (OnePoint ℂ) n}
    (ht : homeomorphComplexProjectiveSpace t = ComplexProjectiveSpace.mk n v) :
    HomotopyGroup (Fin 2) (Sym (OnePoint ℂ) n) t ≃* Multiplicative ℤ :=
  (homeomorphMulEquivOfEq homeomorphComplexProjectiveSpace ht).trans
    (ComplexProjectiveSpace.pi2MulEquivInt v hn)

/-- $`\pi_2(\operatorname{Sym}^n(S^2)) \simeq_{*} \mathbb{Z}` evaluated on a class {lean}`a`: push
{lean}`a` forward to $`\mathrm{CP}^n` and apply $`\pi_2(\mathrm{CP}^n) \simeq_{*} \mathbb{Z}`. -/
theorem pi2MulEquivInt_apply (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hn : n ≠ 0)
    {t : Sym (OnePoint ℂ) n}
    (ht : homeomorphComplexProjectiveSpace t = ComplexProjectiveSpace.mk n v)
    (a : HomotopyGroup (Fin 2) (Sym (OnePoint ℂ) n) t) :
    pi2MulEquivInt v hn ht a = ComplexProjectiveSpace.pi2MulEquivInt v hn
      (HomotopyGroup.map ⟨_, homeomorphComplexProjectiveSpace.continuous⟩ ht a) :=
  (rfl)

/-- *The class of the sphere of {lean}`k` points moving together.* Let {lean}`s` be an unordered
tuple of {lean}`m` points of the Riemann sphere and {lean}`w` the sphere $`z \mapsto k \cdot z + s`
of {lean}`Sym (OnePoint ℂ) (k + m)`, with $`k + m \ge 1`. Read through the standard sphere
{name}`TauCeti.riemannSphereSquare` of the Riemann sphere and based at
$`w \infty = k \cdot \infty + s`, its class is sent to {lean}`k` by
$`\pi_2(\operatorname{Sym}^{k+m}(S^2)) \simeq_{*} \mathbb{Z}`. -/
theorem pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate {k m : ℕ} (hn : k + m ≠ 0)
    (s : Sym (OnePoint ℂ) m) {w : C(OnePoint ℂ, Sym (OnePoint ℂ) (k + m))}
    (hw : ∀ z, w z = (replicate k z).append s)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (k + m + 1))) 1)
    (hv : homeomorphComplexProjectiveSpace (w ∞) = ComplexProjectiveSpace.mk (k + m) v) :
    pi2MulEquivInt v hn hv (HomotopyGroup.map w rfl ⟦riemannSphereSquare⟧) =
      Multiplicative.ofAdd (k : ℤ) := by
  obtain ⟨q, hq⟩ := ofFn_surjective (s.map (OnePoint.equivProjectivization ℂ))
  set Q : ℂ[X] := ∏ i, (C ((q i).rep 1) * X - C ((q i).rep 0))
  -- At a point `z = [u]`, the binary form of `w z` has the coefficients of `(u₁ X - u₀) ^ k Q`.
  have hform (z : OnePoint ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0)
      (hz : OnePoint.equivProjectivization ℂ z = Projectivization.mk ℂ u hu)
      {f : Fin (k + m + 1) → ℂ} (hf : f = fun j => ((C (u 1) * X - C (u 0)) ^ k * Q).coeff j) :
      ∃ h : f ≠ 0, ComplexProjectiveSpace.homeomorphProjectivization (k + m)
        (homeomorphComplexProjectiveSpace (w z)) = Projectivization.mk ℂ f h := by
    subst hf
    obtain ⟨h, he⟩ := binaryForm_replicate_append_ofFn_mk k hu fun i => (q i).rep_ne_zero
    refine ⟨h, ?_⟩
    rw [homeomorphProjectivization_homeomorphComplexProjectiveSpace, hw, map_append,
      map_replicate, hz, ← hq]
    simpa only [Projectivization.mk_rep] using he
  rw [pi2MulEquivInt_apply]
  refine (congrArg (ComplexProjectiveSpace.pi2MulEquivInt v hn)
    (map_comp_apply _ hv w rfl _)).trans ?_
  refine ComplexProjectiveSpace.pi2MulEquivInt_map_riemannSphereSquare_of_polynomial hn
    (P := fun j => coeffXSubCPowMul k Q j) (fun j => natDegree_coeffXSubCPowMul_le k Q j)
    (hform ∞ _ (OnePoint.equivProjectivization_apply_infinity ℂ)
      (funext fun j => by simp only [coeff_coeffXSubCPowMul_self, ← coeff_C_mul]; simp))
    (fun z => hform z _ (OnePoint.equivProjectivization_apply_coe ℂ z)
      (funext fun j => by simp)) v hv

/-- *The sphere of one moving point generates $`\pi_2`.* Let {lean}`s` be an unordered tuple of
{lean}`m` points of the Riemann sphere and {lean}`w` the sphere {forward_lean}`fun z => z ::ₛ s` of
{lean}`Sym (OnePoint ℂ) (m + 1)`. Read through the standard sphere of the Riemann sphere and based
at $`w(\infty) = \infty \mathbin{::_s} s`, its class is the generator of
$`\pi_2(\operatorname{Sym}^{m+1}(S^2)) \simeq_{*} \mathbb{Z}`. -/
theorem pi2MulEquivInt_symm_ofAdd_one {m : ℕ} (s : Sym (OnePoint ℂ) m)
    {w : C(OnePoint ℂ, Sym (OnePoint ℂ) (m + 1))} (hw : ∀ z, w z = z ::ₛ s)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1 + 1))) 1)
    (hv : homeomorphComplexProjectiveSpace (w ∞) = ComplexProjectiveSpace.mk (m + 1) v) :
    (pi2MulEquivInt v m.succ_ne_zero hv).symm (Multiplicative.ofAdd 1) =
      HomotopyGroup.map w rfl ⟦riemannSphereSquare⟧ := by
  -- Transport the case `k = 1` of the append/replicate theorem along `1 + m = m + 1`.
  suffices ∀ {n : ℕ} (h : 1 + m = n) (hn : n ≠ 0) {w : C(OnePoint ℂ, Sym (OnePoint ℂ) n)}
      (_ : ∀ z, w z = Sym.cast h ((replicate 1 z).append s))
      (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
      (hv : homeomorphComplexProjectiveSpace (w ∞) = ComplexProjectiveSpace.mk n v),
      (pi2MulEquivInt v hn hv).symm (Multiplicative.ofAdd 1) =
        HomotopyGroup.map w rfl ⟦riemannSphereSquare⟧ from
    this (Nat.add_comm 1 m) _ (fun z => (hw z).trans <| Sym.coe_injective <| by
      simp [Sym.coe_cons, Sym.coe_cast, Sym.coe_append, Sym.coe_replicate]) v hv
  rintro n rfl hn w hw v hv
  exact (MulEquiv.symm_apply_eq _).2
    (pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate hn s
      (fun z => (hw z).trans Sym.cast_rfl) v hv).symm

/-- *The diagonal sphere is {lean}`n` times the generator.* The sphere $`z \mapsto n \cdot z` of the
{lean}`n`-th symmetric power of the Riemann sphere, $`n \ge 1`, read through the standard sphere of
the Riemann sphere and based at $`n \cdot \infty`, is sent to {lean}`n` by
$`\pi_2(\operatorname{Sym}^n(S^2)) \simeq_{*} \mathbb{Z}`. -/
theorem pi2MulEquivInt_map_riemannSphereSquare_replicate (hn : n ≠ 0)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hv : homeomorphComplexProjectiveSpace (replicate n ∞) = ComplexProjectiveSpace.mk n v) :
    pi2MulEquivInt v hn hv (HomotopyGroup.map ⟨fun z => replicate n z, continuous_replicate⟩ rfl
      ⟦riemannSphereSquare⟧) = Multiplicative.ofAdd (n : ℤ) :=
  pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate (m := 0) hn .nil
    (fun z => Sym.coe_injective (by simp [Sym.coe_append])) v hv

end Sym
