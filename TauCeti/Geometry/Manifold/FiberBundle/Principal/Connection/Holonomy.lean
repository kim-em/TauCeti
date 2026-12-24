/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Based holonomy of a principal connection

Let $`A` be a connection form on a smooth principal $`G`-bundle $`P \to B`
({name}`TauCeti.PrincipalBundle.IsConnectionForm`) and let $`\gamma : \mathbb{R} \to B` be a $`C^2`
path which returns at time $`t` to its point at time $`s`, $`\gamma t = \gamma s`. Parallel
transport along $`\gamma` from $`s` to $`t` ({name}`TauCeti.PrincipalBundle.horizontalLift`) maps
the fibre over $`\gamma s` to itself and commutes with the right action, so for each point $`p` over
$`\gamma s` it is right multiplication by a unique element of $`G`:

$`\tau(p) = p \cdot \operatorname{hol}_p(\gamma)`.

This element is the *based holonomy*, {forward}`TauCeti.PrincipalBundle.holonomy` applied to
$`A`, $`\gamma`, $`s`, $`t` and $`p`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_smul`).
Equivariance of transport makes it change by conjugation under change of the point of the fibre,

$`\operatorname{hol}_{p g}(\gamma) = g^{-1} \operatorname{hol}_p(\gamma) g`

({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_op_smul`). For a path passing three
times through the same point of the base, the holonomies over consecutive time intervals multiply in
the order $`\operatorname{hol}_{[s,u]} = \operatorname{hol}_{[t,u]} \operatorname{hol}_{[s,t]}`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`), the holonomy of the later
interval written on the left. This order is chosen so that a law for the concatenation of loops, not
proved here, will match Mathlib's convention $`p * q = \operatorname{trans}(q, p)` for paths.
Running backwards gives the inverse
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_symm`), and holonomy is invariant under
reparametrization ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_comp`). Along a
periodic path, the lift after one period is the right translate of the lift by the holonomy
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_add_period`), so moving the base
point along the loop, together with its point of the fibre, does not change the holonomy
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_add_period_horizontalLift`). Loops
staying in an open set over which there is a horizontal local section have trivial holonomy
({forward}`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`).

*Naturality.* A smooth equivariant map $`f` between the total spaces of principal $`G`-bundles,
covering a map $`h` of the bases, carries the horizontal lifts of $`f^* A` to those of $`A` along
$`h \circ \gamma`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_mpullback`), so
$`\operatorname{hol}^{f^* A}_p(\gamma) = \operatorname{hol}^A_{f(p)}(h \circ \gamma)`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback`). For a gauge transformation
$`\Phi_u(x) = x \cdot u(x)` this gives
$`\operatorname{hol}^{\Phi_u^* A}_p = u(p)^{-1} \operatorname{hol}^A_p u(p)`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap`); hence a gauge
function in the stabilizer of $`A` takes at every point $`p` a value commuting with every holonomy
based at $`p`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.holonomy`: the holonomy of $`A` along $`\gamma` from time $`s`
  to time $`t`, based at $`p`.
* {forward}`TauCeti.PrincipalBundle.holonomySet`: the set of holonomies of $`A` along $`C^2` loops,
  based at $`x_0`.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_smul`,
  {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_eq_iff`,
  {forward}`TauCeti.PrincipalBundle.holonomy_eq_of_horizontalLift_eq`: the defining property
  $`\tau(p) = p \cdot \operatorname{hol}_p(\gamma)`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_op_smul`:
  $`\operatorname{hol}_{p g} = g^{-1} \operatorname{hol}_p g`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`,
  {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_symm`: composition and inversion.
* {forward}`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`: loops over a horizontal
  local section have trivial holonomy.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback`,
  {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap`: naturality and
  gauge covariance.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`: the
  gauge stabilizer of a connection takes values in the centralizer of its holonomy.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §4 (the holonomy group, and its conjugation $`\Phi(u a) = a^{-1} \Phi(u) a` under
  change of the reference point).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  Theorem 11.7 (1) (holonomy groups of principal connections and their conjugation).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

open Classical in
/-- The *based holonomy* of {lean}`A` along a path $`\gamma : \mathbb{R} \to B` from time {lean}`s`
to time {lean}`t`, based at a point {lean}`p` of the total space: the element $`g` of {lean}`G` with
$`\tau(p) = p \cdot g`, where $`\tau(p)` is the parallel transport
{lean}`TauCeti.PrincipalBundle.horizontalLift A γ s p t` of {lean}`p` along {lean}`γ` from {lean}`s`
to {lean}`t`. Whenever the transport of {lean}`p` is $`p \cdot g` for some $`g`, the value is that
$`g`, which is unique because the action is free
({forward}`TauCeti.PrincipalBundle.holonomy_eq_of_horizontalLift_eq`). Such a $`g` exists when
{lean}`A` is a connection form, {lean}`γ` is $`C^2`, {lean}`p` lies over {lean}`γ s` and
{lean}`γ t = γ s`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_smul`); when no
such $`g` exists, the value is the junk value $`1`. -/
def holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (γ : ℝ → B) (s t : ℝ)
    (p : ManifoldTotalSpace G P) : G :=
  if h : ∃ g : G, horizontalLift A γ s p t = op g • p then h.choose else 1

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] in
/-- If parallel transport of {lean}`p` along {lean}`γ` from {lean}`s` to {lean}`t` is $`p \cdot g`,
then the holonomy is {lean}`g`. This holds with no hypothesis on {lean}`A` or {lean}`γ`, since the
right action is free. -/
theorem holonomy_eq_of_horizontalLift_eq {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {γ : ℝ → B} {s t : ℝ} {p : ManifoldTotalSpace G P} {g : G}
    (h : horizontalLift A γ s p t = op g • p) : holonomy A γ s t p = g := by
  have he : ∃ g : G, horizontalLift A γ s p t = op g • p := ⟨g, h⟩
  rw [holonomy, dite_eq_left he, ← op_smul_eq_op_smul_iff (x := p), ← he.choose_spec, h]

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The set of *based holonomies* of {lean}`A` at a point {lean}`x₀` of the total space: the
holonomies $`\operatorname{hol}_{x_0}(\gamma)` ({name}`TauCeti.PrincipalBundle.holonomy`) of
{lean}`A` along the $`C^2` loops $`\gamma` of the base at the base point of {lean}`x₀`, from any
time $`s` to any time $`t` with $`\gamma t = \gamma s`. Only the set is defined here; no group
structure on it is claimed. -/
def holonomySet (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Set G :=
  {h | ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ γ s = proj G P x₀ ∧
      γ t = γ s ∧ holonomy A γ s t x₀ = h}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- An element of {lean}`G` is a based holonomy of {lean}`A` at {lean}`x₀` when it is the holonomy
based at {lean}`x₀` of a $`C^2` loop at the base point of {lean}`x₀`. -/
@[simp]
theorem mem_holonomySet {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {h : G} :
    h ∈ holonomySet A x₀ ↔ ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧
      γ s = proj G P x₀ ∧ γ t = γ s ∧ holonomy A γ s t x₀ = h :=
  Iff.rfl

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {s t u : ℝ}
  {p : ManifoldTotalSpace G P}

/-- *Parallel transport around a loop is right multiplication by the holonomy*: for a $`C^2` path
{lean}`γ` with {lean}`γ t = γ s` and a point {lean}`p` over {lean}`γ s`, transporting {lean}`p`
along {lean}`γ` from {lean}`s` to {lean}`t` gives $`p \cdot \operatorname{hol}_p(\gamma)`. -/
theorem horizontalLift_eq_op_holonomy_smul (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (hts : γ t = γ s) :
    horizontalLift A γ s p t = op (holonomy A γ s t p) • p := by
  have h : ∃ g : G, horizontalLift A γ s p t = op g • p := by
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq
      ((hp.trans hts.symm).trans (hA.proj_horizontalLift hγ hp t).symm)
    exact ⟨g, hg.symm⟩
  rw [holonomy, dite_eq_left h]
  exact h.choose_spec

/-- *Characterization of the holonomy*: for a $`C^2` path {lean}`γ` with {lean}`γ t = γ s` and a
point {lean}`p` over {lean}`γ s`, the holonomy is the unique {lean}`g` such that transport along
{lean}`γ` from {lean}`s` to {lean}`t` takes {lean}`p` to $`p \cdot g`. -/
theorem holonomy_eq_iff (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) {g : G} :
    holonomy A γ s t p = g ↔ horizontalLift A γ s p t = op g • p := by
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, op_smul_eq_op_smul_iff]

/-- *Change of the point of the fibre*: the holonomy based at $`p \cdot g` is the conjugate
$`g^{-1} \operatorname{hol}_p g` of the holonomy based at {lean}`p`. -/
theorem holonomy_op_smul (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) (g : G) :
    holonomy A γ s t (op g • p) = g⁻¹ * holonomy A γ s t p * g := by
  rw [hA.holonomy_eq_iff hγ ((ManifoldTotalSpace.proj_smul _ p).trans hp) hts,
    hA.horizontalLift_op_smul hγ hp]
  beta_reduce
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, smul_smul, smul_smul, ← op_mul, ← op_mul,
    mul_assoc, mul_inv_cancel_left]

/-- The holonomy from a time to itself is trivial. -/
theorem holonomy_self (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) : holonomy A γ s s p = 1 := by
  rw [hA.holonomy_eq_iff hγ hp rfl, hA.horizontalLift_self hγ hp, op_one, one_smul]

/-- *Composition of holonomies.* For a $`C^2` path through the same point of the base at times
{lean}`s`, {lean}`t` and {lean}`u`, the holonomy from {lean}`s` to {lean}`u` is the holonomy from
{lean}`s` to {lean}`t` followed by that from {lean}`t` to {lean}`u`, multiplied in the order
$`\operatorname{hol}_{[s,u]} = \operatorname{hol}_{[t,u]} \operatorname{hol}_{[s,t]}`. -/
theorem holonomy_trans (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) (hus : γ u = γ s) :
    holonomy A γ s u p = holonomy A γ t u p * holonomy A γ s t p := by
  have hpt : proj G P p = γ t := hp.trans hts.symm
  rw [hA.holonomy_eq_iff hγ hp hus, ← hA.horizontalLift_horizontalLift hγ hp t,
    hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, hA.horizontalLift_op_smul hγ hpt]
  beta_reduce
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hpt (hus.trans hts.symm), smul_smul, ← op_mul]

/-- *Reversal.* The holonomy from {lean}`t` back to {lean}`s` is the inverse of the holonomy from
{lean}`s` to {lean}`t`. -/
theorem holonomy_symm (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy A γ t s p = (holonomy A γ s t p)⁻¹ := by
  have h := hA.holonomy_trans hγ hp hts rfl
  rw [hA.holonomy_self hγ hp] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- *Reparametrization.* For a $`C^2` change of time $`\varphi : \mathbb{R} \to \mathbb{R}`, the
holonomy of $`\gamma \circ \varphi` from {lean}`s` to {lean}`t` is the holonomy of {lean}`γ` from
{lean}`φ s` to {lean}`φ t`. -/
theorem holonomy_comp (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hp : proj G P p = γ (φ s)) :
    holonomy A (γ ∘ φ) s t p = holonomy A γ (φ s) (φ t) p := by
  rw [holonomy, holonomy, hA.horizontalLift_comp hγ hφ hp, comp_apply]

/-- The holonomy along a constant path is trivial. -/
theorem holonomy_const (hA : IsConnectionForm A) {b : B} (hp : proj G P p = b) :
    holonomy A (fun _ ↦ b) s t p = 1 := by
  rw [hA.holonomy_eq_iff contMDiff_const hp rfl, hA.horizontalLift_const hp, op_one, one_smul]

/-- *Lifts of periodic paths.* If {lean}`γ` is periodic with period {lean}`c`, the horizontal lift
of {lean}`γ` through {lean}`p` at time {lean}`s` is, one period later, the right translate of itself
by the holonomy of {lean}`γ` from {lean}`s` to $`s + c`. -/
theorem horizontalLift_add_period (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    {c : ℝ} (hc : Periodic γ c) (hp : proj G P p = γ s) (t : ℝ) :
    horizontalLift A γ s p (t + c) = op (holonomy A γ s (s + c) p) • horizontalLift A γ s p t := by
  have hpc : proj G P p = γ (s + c) := hp.trans (hc s).symm
  have hφ : ContDiff ℝ 2 fun t : ℝ ↦ t + c := contDiff_id.add contDiff_const
  -- Transport from `s + c` to `t + c` along `γ` is transport from `s` to `t` along `γ ∘ (· + c)`,
  -- which is `γ` itself.
  have hshift : horizontalLift A γ (s + c) p (t + c) = horizontalLift A γ s p t := by
    have h := congrFun (hA.horizontalLift_comp hγ hφ hpc) t
    rw [comp_apply, show γ ∘ (fun t : ℝ ↦ t + c) = γ from funext hc] at h
    exact h.symm
  calc horizontalLift A γ s p (t + c)
      = horizontalLift A γ (s + c) (horizontalLift A γ s p (s + c)) (t + c) := by
        rw [hA.horizontalLift_horizontalLift hγ hp]
    _ = op (holonomy A γ s (s + c) p) • horizontalLift A γ s p t := by
        rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp (hc s), hA.horizontalLift_op_smul hγ hpc]
        beta_reduce
        rw [hshift]

/-- *Moving the base point along a periodic path.* If {lean}`γ` is periodic with period {lean}`c`,
the holonomy of {lean}`γ` over the period starting at time {lean}`t`, based at the parallel
transport of {lean}`p` to time {lean}`t`, is the holonomy over the period starting at time
{lean}`s`, based at {lean}`p`. -/
theorem holonomy_add_period_horizontalLift (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {c : ℝ} (hc : Periodic γ c) (hp : proj G P p = γ s) (t : ℝ) :
    holonomy A γ t (t + c) (horizontalLift A γ s p t) = holonomy A γ s (s + c) p := by
  rw [hA.holonomy_eq_iff hγ (hA.proj_horizontalLift hγ hp t) (hc t),
    hA.horizontalLift_horizontalLift hγ hp t, hA.horizontalLift_add_period hγ hc hp t]

/-! ### Naturality and gauge covariance -/

section Naturality

variable {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
  {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q IB' IG]
  {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q} {h : B → B'}

/-- *Naturality of parallel transport.* Let {lean}`f` be a smooth equivariant map from the total
space of {lean}`P` to that of a principal {lean}`G`-bundle {lean}`Q`, covering a map {lean}`h` of
the bases, and let {lean}`A'` be a connection form on {lean}`Q`. Then {lean}`f` carries the
horizontal lift of {lean}`γ` for the pulled back connection $`f^* A'` through {lean}`p` to the
horizontal lift of $`h \circ \gamma` for {lean}`A'` through {lean}`f p`. -/
theorem apply_horizontalLift_mpullback (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, proj G Q (f x) = h (proj G P x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (t : ℝ) :
    f (horizontalLift (SmoothForm.mpullback f hf A') γ s p t) =
      horizontalLift A' (h ∘ γ) s (f p) t := by
  have hA := hA'.mpullback hf hfg
  -- The base map is smooth, since its composite with the projection is `proj ∘ f`.
  have hh : ContMDiff IB IB' 2 h :=
    (ManifoldTotalSpace.contMDiff_comp_proj_iff (F := G) (E := P) (IF := IG)).1
      (((ManifoldTotalSpace.contMDiff_proj 2 G Q IB' IG).comp (hf.of_le (by simp))).congr
        fun x ↦ (hfh x).symm)
  have hd := hA.mdifferentiable_horizontalLift hγ hp
  have hfd : MDifferentiable (IB.prod IG) (IB'.prod IG) f := hf.mdifferentiable (by simp)
  have hhor : IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A')
      (f ∘ horizontalLift (SmoothForm.mpullback f hf A') γ s p) :=
    (hA.isHorizontalMap_horizontalLift hγ hp).comp_left (fun _ ↦ hfd _) hd fun _ v hv ↦ by
      rwa [mem_horizontalDistribution, SmoothForm.mpullback_apply_one,
        ← mem_horizontalDistribution] at hv
  have h' := hA'.eq_horizontalLift (hh.comp hγ) (hfd.comp hd) hhor
    (fun t ↦ by rw [comp_apply, hfh, hA.proj_horizontalLift hγ hp, comp_apply]) s
  rw [comp_apply, hA.horizontalLift_self hγ hp] at h'
  exact congrFun h' t

/-- *Naturality of holonomy.* For a smooth equivariant map {lean}`f` of total spaces covering a map
{lean}`h` of the bases and a connection form {lean}`A'` on the target, the holonomy of the pulled
back connection $`f^* A'` along {lean}`γ` based at {lean}`p` is the holonomy of {lean}`A'` along
$`h \circ \gamma` based at {lean}`f p`. -/
theorem holonomy_mpullback (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, proj G Q (f x) = h (proj G P x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy (SmoothForm.mpullback f hf A') γ s t p = holonomy A' (h ∘ γ) s t (f p) := by
  refine (holonomy_eq_of_horizontalLift_eq ?_).symm
  rw [← hA'.apply_horizontalLift_mpullback hf hfg hfh hγ hp,
    (hA'.mpullback hf hfg).horizontalLift_eq_op_holonomy_smul hγ hp hts, hfg]

end Naturality

/-- *Gauge covariance of holonomy.* For a gauge function {lean}`u`, the holonomy of the gauge
transformed connection $`\Phi_u^* A`, with $`\Phi_u(x) = x \cdot u(x)`, based at {lean}`p`, is the
conjugate $`u(p)^{-1} \operatorname{hol}_p u(p)` of the holonomy of {lean}`A` based at {lean}`p`. -/
theorem holonomy_mpullback_gaugeMap (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s)
    (hts : γ t = γ s) :
    holonomy (SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A) γ s t p =
      (u p)⁻¹ * holonomy A γ s t p * u p := by
  rw [hA.holonomy_mpullback _ (gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup hu))
      (h := id) (proj_gaugeMap u) hγ hp hts, id_comp, gaugeMap_apply,
    hA.holonomy_op_smul hγ hp hts]

/-- *The stabilizer of a connection centralizes its holonomy.* A gauge function fixing the
connection form {lean}`A` takes at every point {lean}`p` a value commuting with every holonomy of
{lean}`A` based at {lean}`p`. -/
theorem commute_holonomy_of_mem_gaugeStabilizer (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    Commute ((u : ManifoldTotalSpace G P → G) p) (holonomy A γ s t p) := by
  have h := hA.holonomy_mpullback_gaugeMap u.property hγ hp hts
  rw [mem_gaugeStabilizer_iff.1 hu, mul_assoc, eq_inv_mul_iff_mul_eq] at h
  exact h

end IsConnectionForm

namespace IsHorizontalSectionOn

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B}
  {s : B → ManifoldTotalSpace G P} {U : Set B}

/-- *Loops over a horizontal local section have trivial holonomy.* If a $`C^2` path {lean}`γ` stays
in an open set {lean}`U` over which there is a horizontal local section and returns at time
{lean}`t` to its point at time {lean}`t₀`, its holonomy based at every point over {lean}`γ t₀` is
trivial. -/
theorem holonomy_eq_one (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A)
    (hU : IsOpen U) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγU : ∀ t, γ t ∈ U) {t₀ t : ℝ}
    (hts : γ t = γ t₀) {p : ManifoldTotalSpace G P} (hp : proj G P p = γ t₀) :
    holonomy A γ t₀ t p = 1 := by
  have hs₀ : proj G P (s (γ t₀)) = γ t₀ := hs.proj_apply _ (hγU t₀)
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq (hs₀.trans hp.symm)
  have h₁ : holonomy A γ t₀ t (s (γ t₀)) = 1 := by
    rw [hA.holonomy_eq_iff hγ hs₀ hts, hs.horizontalLift_eq_comp hA hU hγ hγU, comp_apply, hts,
      op_one, one_smul]
  rw [hA.holonomy_op_smul hγ hs₀ hts, h₁, mul_one, inv_mul_cancel]

end IsHorizontalSectionOn

end PrincipalBundle

end TauCeti
