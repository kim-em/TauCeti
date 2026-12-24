/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Cons
import scripts.DocRoles

set_option doc.verso true

/-!
# The basepoint multiplicities of the spheres in the symmetric powers of the Riemann sphere

For an unordered tuple $`s` of $`m` points of the Riemann sphere {lean}`OnePoint ℂ`, the sphere
{forward_lean}`fun z : OnePoint ℂ => (Sym.replicate k z).append (s : Sym (OnePoint ℂ) m)` of $`k`
points moving together in {forward_lean}`Sym (OnePoint ℂ) (k + m)` has, when $`k + m \ne 0`, class
$`k` in $`\pi_2(\operatorname{Sym}^{k+m}(S^2)) \simeq_{*} \mathbb{Z}`
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.HomotopyGroup")}`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`),
and the sphere {forward_lean}`fun z : OnePoint ℂ => z ::ₛ (s : Sym (OnePoint ℂ) m)` of one moving
point generates $`\pi_2`
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.HomotopyGroup")}`Sym.pi2MulEquivInt_symm_ofAdd_one`).
This file computes their multiplicities $`n_p` at the basepoint divisors $`V_p`, for points $`p` off
$`s`: the sphere of $`k` moving points meets every such $`V_p`, at finite $`p` and at $`p = \infty`,
with multiplicity $`k`, and the sphere
{forward_lean}`fun z : OnePoint ℂ => z ::ₛ (s : Sym (OnePoint ℂ) m)` meets every such finite $`V_p`
once. So for these representative spheres the multiplicity at a basepoint off $`s` equals their
class in $`\pi_2`, and the representative
{forward_lean}`fun z : OnePoint ℂ => z ::ₛ (s : Sym (OnePoint ℂ) m)` of the generator of
$`\pi_2(\operatorname{Sym}^{b-1}(S^2))`, for $`b \ge 2`, has $`n_{z_i} = 1` at each of $`b` finite
basepoints $`z_i` off $`s`, the property of the sphere class that the gradings of a multi-pointed
Heegaard diagram of genus zero use. This file does not prove that $`n_p` depends only on the
homotopy class of the sphere.

The multiplicities are the basepoint intersection numbers
{name}`TauCeti.basepointIntersectionNumber`, which are defined for curves parametrized by
$`\mathbb{C}`. A finite point $`p` is read through the parametrization
{lean}`fun t : ℂ => (t : OnePoint ℂ)` of the sphere minus $`\infty`. For $`k > 0` it misses only the
point $`\operatorname{append}(\operatorname{replicate}(k, \infty), s)` of the sphere, and that point
is off $`V_p` since $`p \notin s`; for $`k = 0` the sphere is the constant $`s` and the
parametrization misses nothing. The point $`\infty` is read through the parametrization the inverse
(symm) of {name}`OnePoint.invChart`, $`t \mapsto t^{-1}` with $`0 \mapsto \infty`, of the sphere
minus $`0`.

## Main results

* {forward}`TauCeti.basepointIntersectionNumber_coe_cons_left_eq_one`: the generator
  {forward_lean}`fun t : OnePoint ℂ => t ::ₛ (s : Sym (OnePoint ℂ) m)` meets $`V_p` once, for every
  finite $`p \notin s`.
* {forward}`TauCeti.basepointIntersectionNumber_coe_replicate_append_eq`: the sphere
  {forward_lean}`fun t : OnePoint ℂ => (Sym.replicate k t).append (s : Sym (OnePoint ℂ) m)` meets
  $`V_p` with multiplicity $`k`, for every finite $`p \notin s`.
* {forward}`TauCeti.basepointIntersectionNumber_invChart_symm_replicate_append_eq`: the same at
  $`p = \infty`, when $`\infty \notin s`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 ($`\pi_2` of the symmetric products
  and the multiplicity $`n_z` of the sphere class).
-/

public section

open OnePoint Set

namespace TauCeti

variable {k m : ℕ} {s : Sym (OnePoint ℂ) m}

/-- *The representative of the generator of $`\pi_2(\operatorname{Sym}^{m+1}(S^2))` meets every
finite basepoint divisor once.* For an unordered tuple {lean}`s` of points of the Riemann sphere and
a finite point $`p \notin s`, the sphere
{forward_lean}`fun t : OnePoint ℂ => t ::ₛ (s : Sym (OnePoint ℂ) m)` of one moving point meets the
basepoint divisor $`V_p` with multiplicity $`1`. -/
theorem basepointIntersectionNumber_coe_cons_left_eq_one {p : ℂ} (hp : (p : OnePoint ℂ) ∉ s) :
    basepointIntersectionNumber (p : OnePoint ℂ) (fun t : ℂ => (t : OnePoint ℂ) ::ₛ s) univ = 1 :=
  basepointIntersectionNumber_cons_left_eq_one isOpen_univ hp
    (contMDiff_coe.mdifferentiable (by simp)).mdifferentiableOn coe_injective.injOn
    (mem_image_of_mem _ (mem_univ p))

/-- *The sphere of {lean}`k` points moving together meets every finite basepoint divisor {lean}`k`
times.* For an unordered tuple {lean}`s` of points of the Riemann sphere and a finite point
$`p \notin s`, the sphere
{forward_lean}`fun t : OnePoint ℂ => (Sym.replicate k t).append (s : Sym (OnePoint ℂ) m)`, whose
class in $`\pi_2` is {lean}`k` when $`k + m \ne 0`, meets the basepoint divisor $`V_p` with
multiplicity {lean}`k`. For $`p = \infty` see
{forward}`TauCeti.basepointIntersectionNumber_invChart_symm_replicate_append_eq`. -/
theorem basepointIntersectionNumber_coe_replicate_append_eq {p : ℂ}
    (hp : (p : OnePoint ℂ) ∉ s) :
    basepointIntersectionNumber (p : OnePoint ℂ)
      (fun t : ℂ => (Sym.replicate k (t : OnePoint ℂ)).append s) univ = k :=
  basepointIntersectionNumber_replicate_append_eq isOpen_univ hp
    (contMDiff_coe.mdifferentiable (by simp)).mdifferentiableOn coe_injective.injOn
    (mem_image_of_mem _ (mem_univ p))

/-- *The sphere of {lean}`k` points moving together meets the divisor at infinity {lean}`k` times.*
For an unordered tuple {lean}`s` of points of the Riemann sphere not containing $`\infty`, the
sphere {forward_lean}`fun t : OnePoint ℂ => (Sym.replicate k t).append (s : Sym (OnePoint ℂ) m)`,
read through the parametrization $`t \mapsto t^{-1}` (with $`0 \mapsto \infty`) of the sphere minus
$`0`, meets the basepoint divisor $`V_{\infty}` with multiplicity {lean}`k`. -/
theorem basepointIntersectionNumber_invChart_symm_replicate_append_eq (hs : ∞ ∉ s) :
    basepointIntersectionNumber (∞ : OnePoint ℂ)
      (fun t : ℂ => (Sym.replicate k (invChart.symm t)).append s) univ = k := by
  refine basepointIntersectionNumber_replicate_append_eq isOpen_univ hs
    (contMDiff_invChart_symm.mdifferentiable (by simp)).mdifferentiableOn ?_
    ⟨0, mem_univ 0, invChart_symm_zero⟩
  simpa [invChart_target] using (invChart (𝕜 := ℂ)).symm.injOn

end TauCeti

end
