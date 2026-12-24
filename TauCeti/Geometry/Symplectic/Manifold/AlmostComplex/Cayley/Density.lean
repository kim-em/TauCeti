/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.CompatiblePart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth tame and compatible almost complex structures are dense in those of finite regularity

Let $`\sigma` be a nondegenerate smooth two-form on a compact manifold $`M` without boundary,
modelled on a finite-dimensional real space. Transversality arguments for pseudoholomorphic curves
first produce regular almost complex structures of a finite regularity $`C^n`, by the Sard–Smale
theorem on the Banach manifold of $`C^n` structures, and then pass to smooth structures. That
passage needs the smooth structures to be dense in the $`C^n` ones. This file proves it for the
structures tamed by $`\sigma`: every $`C^n` almost complex structure tamed by $`\sigma` is a limit,
in the $`C^n` topology {name}`TauCeti.ContMDiffAlmostComplexStructure.frameTopology` of any covering
frame system of $`\operatorname{End}(TM)`, of smooth almost complex structures tamed by $`\sigma`
({name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology`).
Equivalently, the smooth tame structures are dense in the space of $`C^n` tame structures
({forward}`TauCeti.ContMDiffAlmostComplexStructure.dense_setOf_exists_toContMDiff_eq_tames_frameTopology`).

Relative arguments perturb the structure only away from a closed set $`S`, keeping its germ along
$`S`, and their passage to smooth structures needs the relative statement: a $`C^n` tame structure
$`J` that is already smooth near $`S` is a limit of smooth tame structures equal to $`J` near $`S`
({name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology`).
The absolute statement is its case $`S = \emptyset`.

The proof reads the structures in a Cayley chart. Choose a smooth almost complex structure $`J_0`
compatible with $`\sigma` ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`). A
$`C^n` structure $`J` tamed by $`\sigma` has $`J_0 + J` invertible at every point, so it has the
Cayley coordinate $`\eta = (J_0 - J)(J_0 + J)^{-1}`, a $`C^n` section of $`\operatorname{End}(TM)`,
and the Cayley parametrization $`\eta \mapsto (1 + \eta)^{-1} J_0 (1 + \eta)` recovers $`J` from it
({name}`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_cayleyCoord`).

* *Approximation of the coordinate.* The Cayley coordinate is a smooth function of $`J_0` and $`J`
  where $`J_0 + J` is invertible, so $`\eta` is smooth near $`S`
  ({name}`TauCeti.ContMDiffAlmostComplexStructure.contMDiffAt_cayleyCoord`). A $`C^n` section smooth
  near a closed set is a limit of smooth sections equal to it near that set
  ({name}`ContMDiffSection.mem_closure_setOf_contMDiff_and_eventually_eq`), so $`\eta` is a limit of
  smooth sections equal to $`\eta` near $`S`.
* *The domain of the parametrization is open.* On the compact manifold $`M`, the sections $`\eta'`
  with $`1 + \eta'` invertible everywhere form an open set
  ({name}`ContMDiffSection.isOpen_setOf_forall_mem_isUnit_one_add_frameTopology`), on which the
  Cayley parametrization is continuous
  ({name}`TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyParam_frameTopology`). It takes
  values in the almost complex structures for every such $`\eta'`, antilinear for $`J_0` or not, and
  it sends a smooth section to a smooth structure, since $`J_0` is smooth
  ({name}`TauCeti.ContMDiffAlmostComplexStructure.toContMDiff_toSmooth_cayleyParam`).
* *Tameness is open.* On a compact manifold, the structures tamed by $`\sigma` form an open set in
  the $`C^n` topology
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_setOf_tames_frameTopology`).

So the Cayley parametrizations of smooth sections near $`\eta` are smooth structures near $`J`,
equal to $`J` near $`S` when the sections equal $`\eta` there, and tamed by $`\sigma` once they are
close enough to $`J`.

*Compatible structures.* The same statements hold for the structures compatible with $`\sigma`
({name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology`,
{name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_compatible_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_compatible_frameTopology`,
{name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.dense_setOf_exists_toContMDiff_eq_compatible_frameTopology)}`dense_setOf_exists_toContMDiff_eq_compatible_frameTopology`).
In the Cayley chart at $`J_0`, a structure is compatible with $`\sigma` exactly where its Cayley
coordinate lies in the compatible Cayley ball, the part of the Cayley ball self-adjoint for the
metric $`\sigma(\cdot, J_0 \cdot)`
({name}`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_iff`). A smooth section close
to the coordinate $`\eta` of a compatible $`J` need not have this symmetry, so it is first projected
onto the compatible directions by the compatible part {name}`TauCeti.SmoothTwoForm.compatiblePart`:
with $`S = (C - C^\dagger) / 2` the $`\sigma`-skew part of $`C`, it is the average
$`(S + J_0 S J_0) / 2`. For $`J_0` compatible with $`\sigma` it anticommutes with $`J_0`, is
self-adjoint for $`\sigma(\cdot, J_0 \cdot)`, and fixes every endomorphism with these two
properties, such as $`\eta`
({name}`TauCeti.ContMDiffAlmostComplexStructure.compatiblePart_cayleyCoord`). It acts on the fibres
of $`\operatorname{End}(TM)` by a smooth map of the total space
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_compatiblePart`), so it sends smooth
sections to smooth sections and is continuous for the $`C^n` topologies
({name}`ContMDiffSection.continuous_map_frameTopology`). Since $`\eta` is its own projection, the
projections of smooth sections near $`\eta` are smooth sections in the compatible directions near
$`\eta`; their Cayley parametrizations are tame once close to $`J`, hence compatible. Both cases are
instances of one smoothing statement in the Cayley chart, for a continuous map $`Q` of sections that
fixes $`\eta`: $`Q` is the identity for tame structures
({name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology`)
and the compatible part for compatible ones ({name}`TauCeti.ContMDiffAlmostComplexStructure`.
{forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology`).

## Main results

* {name}`TauCeti.ContMDiffAlmostComplexStructure`.
  {forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology`:
  every $`C^n` almost complex structure tamed by $`\sigma` and smooth near a closed set $`S` is a
  limit of smooth almost complex structures tamed by $`\sigma` and equal to it near $`S`.
* {name}`TauCeti.ContMDiffAlmostComplexStructure`.
  {forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology`:
  every $`C^n` almost complex structure tamed by $`\sigma` is a limit of smooth almost complex
  structures tamed by $`\sigma`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.dense_setOf_exists_toContMDiff_eq_tames_frameTopology`:
  the smooth structures tamed by $`\sigma` are dense in the space of $`C^n` structures tamed by
  $`\sigma`.
* {name}`TauCeti.ContMDiffAlmostComplexStructure`.
  {forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology`,
  {name}`TauCeti.ContMDiffAlmostComplexStructure`.
  {forward (full := TauCeti.ContMDiffAlmostComplexStructure.mem_closure_setOf_exists_toContMDiff_eq_and_compatible_frameTopology)}`mem_closure_setOf_exists_toContMDiff_eq_and_compatible_frameTopology`,
  {name}`TauCeti.ContMDiffAlmostComplexStructure`.
  {forward (full := TauCeti.ContMDiffAlmostComplexStructure.dense_setOf_exists_toContMDiff_eq_compatible_frameTopology)}`dense_setOf_exists_toContMDiff_eq_compatible_frameTopology`:
  the same three statements for the structures compatible with $`\sigma`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.2 (the passage from $`C^{\mathcal{l}}` to smooth almost complex
  structures).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Proposition 2.5.13 (the Cayley chart on tame and compatible complex
  structures).
-/

public section

noncomputable section

open Bundle Filter Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- *Smoothing in a Cayley chart.* Let {lean}`J₀` be a smooth structure and {lean}`J` a $`C^n`
structure tamed by {lean}`σ` and smooth near a closed set {lean}`S`, with $`J_0 + J` invertible
everywhere and Cayley coordinate $`\eta` relative to {lean}`J₀`. Let {lean}`Q` be a continuous map
of $`C^n` sections of $`\operatorname{End}(TM)` which fixes $`\eta`, keeps smooth sections smooth,
and keeps every value of $`\eta`: $`Q s x = \eta x` wherever $`s x = \eta x`. Then every
neighbourhood of {lean}`J` contains the Cayley parametrization of $`Q(s)` for some section $`s` with
$`Q(s)` smooth, and this parametrization is tamed by {lean}`σ` and equal to {lean}`J` near
{lean}`S`. -/
private theorem exists_cayleyParam_mem_of_continuous (hcover : ∀ x, ∃ i, x ∈ U i) {S : Set M}
    (hS : IsClosed S) {J₀ : SmoothAlmostComplexStructure I M}
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x))
    (hJS : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        (J.toEndomorphism y)) x)
    (hJJ : ∀ x, IsUnit ((J₀.toContMDiff n).toEndomorphism x + J.toEndomorphism x))
    (Q : ContMDiffSection I (E →L[ℝ] E) n (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) →
      ContMDiffSection I (E →L[ℝ] E) n (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (hQs : ∀ s : ContMDiffSection I (E →L[ℝ] E) n _, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (s x)) →
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (Q s x)))
    (hQη : ∀ (s : ContMDiffSection I (E →L[ℝ] E) n _) x,
      s x = (J₀.toContMDiff n).cayleyCoord J hJJ x →
        Q s x = (J₀.toContMDiff n).cayleyCoord J hJJ x) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    Continuous Q → ∀ N ∈ 𝓝 J, ∃ s : ContMDiffSection I (E →L[ℝ] E) n _,
      ∃ hs : ∀ x, IsUnit (1 + Q s x),
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (Q s x)) ∧
        (J₀.toContMDiff n).cayleyParam (Q s) hs ∈ N ∧
        (∀ x, (hσ.symplecticFormAt x).Tames
          (((J₀.toContMDiff n).cayleyParam (Q s) hs).almostComplexStructureAt x)) ∧
        ∀ᶠ x in 𝓝ˢ S,
          ((J₀.toContMDiff n).cayleyParam (Q s) hs).toEndomorphism x = J.toEndomorphism x := by
  intro _ _ hQ N hN
  let J₀' := J₀.toContMDiff n
  let η := J₀'.cayleyCoord J hJJ
  have hηS := hJS.mono fun x hx ↦ contMDiffAt_cayleyCoord hJJ hx
  -- The Cayley parametrization, on the open set `O` of sections `η'` with `1 + η'` invertible.
  let O := {s : ContMDiffSection I (E →L[ℝ] E) n
    fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x | ∀ x, IsUnit (1 + s x)}
  have hO : IsOpen O := by
    simpa only [mem_univ, true_imp_iff] using
      ContMDiffSection.isOpen_setOf_forall_mem_isUnit_one_add_frameTopology (n := n) e U hU hcover
        isCompact_univ
  let Φ : O → ContMDiffAlmostComplexStructure I n M := fun s ↦ J₀'.cayleyParam s.val s.property
  have hΦ : Continuous Φ :=
    continuous_cayleyParam_frameTopology e U hU hcover (J₀ := fun _ ↦ J₀') (η := Subtype.val)
      (fun s ↦ s.property) continuous_const continuous_subtypeVal
  have hηO : η ∈ O := isUnit_one_add_cayleyCoord hJJ
  have hΦη : Φ ⟨η, hηO⟩ = J := cayleyParam_cayleyCoord hJJ
  -- The structures near `J` are tame.
  have hT : {J' : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J'.almostComplexStructureAt x)} ∈ 𝓝 J :=
    (SmoothTwoForm.IsNondegenerate.isOpen_setOf_tames_frameTopology e U hU hσ hcover).mem_nhds hJ
  obtain ⟨W, hWN, hWo, hJW⟩ := mem_nhds_iff.mp (Filter.inter_mem hN hT)
  -- The sections whose image under `Q` has its Cayley parametrization in `W` form an open set
  -- containing `η`, which meets the smooth sections equal to `η` near `S`.
  have hA : IsOpen (Q ⁻¹' (Subtype.val '' (Φ ⁻¹' W))) :=
    (hO.isOpenMap_subtypeVal _ (hWo.preimage hΦ)).preimage hQ
  have hQη' : Q η = η := ContMDiffSection.ext fun x ↦ hQη η x rfl
  obtain ⟨s, ⟨t, htW, hts⟩, hs, hsS⟩ :=
    mem_closure_iff.1 (ContMDiffSection.mem_closure_setOf_contMDiff_and_eventually_eq e U hU η hS
      hηS) _ hA ⟨⟨η, hηO⟩, by simpa only [mem_preimage, hΦη] using hJW, hQη'.symm⟩
  obtain ⟨t, ht⟩ := t
  subst hts
  refine ⟨s, ht, hQs s hs, (hWN htW).1, (hWN htW).2, ?_⟩
  filter_upwards [hsS] with x hx
  rw [cayleyParam_toEndomorphism_apply, hQη s x hx, ← cayleyParam_toEndomorphism_apply
    (η := J₀'.cayleyCoord J hJJ) (isUnit_one_add_cayleyCoord hJJ), cayleyParam_cayleyCoord]

/-- *Smooth tame structures with a prescribed germ approximate the tame structures with that germ.*
On a compact manifold without boundary with finite-dimensional model, let {lean}`σ` be a
nondegenerate smooth two-form and {lean}`S` a closed set. Every $`C^n` almost complex structure
{lean}`J` tamed by {lean}`σ` and smooth near {lean}`S` lies in the closure, for the $`C^n` topology
of a covering frame system of $`\operatorname{End}(TM)`, of the smooth almost complex structures
tamed by {lean}`σ` and equal to {lean}`J` near {lean}`S`. -/
theorem mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {S : Set M} (hS : IsClosed S)
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x))
    (hJS : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        (J.toEndomorphism y)) x) :
    let _ := frameTopology (n := n) e U hU
    J ∈ closure {J' : ContMDiffAlmostComplexStructure I n M |
      (∃ J'' : SmoothAlmostComplexStructure I M, J''.toContMDiff n = J') ∧
        (∀ x, (hσ.symplecticFormAt x).Tames (J'.almostComplexStructureAt x)) ∧
          ∀ᶠ x in 𝓝ˢ S, J'.toEndomorphism x = J.toEndomorphism x} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  -- Read `J` in the Cayley chart of a smooth compatible structure `J₀`, with `Q` the identity.
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  have hJJ (x : M) : IsUnit ((J₀.toContMDiff n).toEndomorphism x + J.toEndomorphism x) :=
    isUnit_add_of_tames hσ (hσ.compatible_toContMDiff h₀ n x).tames (hJ x)
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨s, hs, hsm, hN', hT, hS'⟩ := exists_cayleyParam_mem_of_continuous e U hU hσ hcover hS
    hJ hJS hJJ id (fun _ h ↦ h) (fun _ _ h ↦ h) continuous_id N hN
  exact ⟨_, hN', ⟨_, toContMDiff_toSmooth_cayleyParam hs hsm⟩, hT, hS'⟩

/-- *Smooth compatible structures with a prescribed germ approximate the compatible structures with
that germ.* On a compact manifold without boundary with finite-dimensional model, let {lean}`σ` be a
nondegenerate smooth two-form and {lean}`S` a closed set. Every $`C^n` almost complex structure
{lean}`J` compatible with {lean}`σ` and smooth near {lean}`S` lies in the closure, for the $`C^n`
topology of a covering frame system of $`\operatorname{End}(TM)`, of the smooth almost complex
structures compatible with {lean}`σ` and equal to {lean}`J` near {lean}`S`. -/
theorem mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {S : Set M} (hS : IsClosed S)
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (hJS : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        (J.toEndomorphism y)) x) :
    let _ := frameTopology (n := n) e U hU
    J ∈ closure {J' : ContMDiffAlmostComplexStructure I n M |
      (∃ J'' : SmoothAlmostComplexStructure I M, J''.toContMDiff n = J') ∧
        (∀ x, (hσ.symplecticFormAt x).Compatible (J'.almostComplexStructureAt x)) ∧
          ∀ᶠ x in 𝓝ˢ S, J'.toEndomorphism x = J.toEndomorphism x} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  -- Read `J` in the Cayley chart of a smooth compatible structure `J₀`, with `Q` the compatible
  -- part relative to `σ` and `J₀`, which fixes the Cayley coordinate of `J`.
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  have hJJ (x : M) : IsUnit ((J₀.toContMDiff n).toEndomorphism x + J.toEndomorphism x) :=
    isUnit_add_of_tames hσ (hσ.compatible_toContMDiff h₀ n x).tames (hJ x).tames
  have hϕ := (hσ.contMDiff_compatiblePart J₀).of_le
    (WithTop.coe_le_coe.2 le_top : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞)
  let P := ContMDiffSection.map (fun x ↦ σ.compatiblePart J₀ x) hϕ
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨s, hs, hsm, hN', hT, hS'⟩ := exists_cayleyParam_mem_of_continuous e U hU hσ hcover hS
    (fun x ↦ (hJ x).tames) hJS hJJ P (fun _ h ↦ by
      simp only [P, ContMDiffSection.map_apply]
      exact (hσ.contMDiff_compatiblePart J₀).comp h)
    (fun _ x h ↦ by
      simp only [P, ContMDiffSection.map_apply, h, compatiblePart_cayleyCoord hσ h₀ hJJ (hJ x)])
    (ContMDiffSection.continuous_map_frameTopology _ hϕ e U hU e U hU hcover) N hN
  exact ⟨_, hN', ⟨_, toContMDiff_toSmooth_cayleyParam hs hsm⟩,
    fun x ↦ compatible_cayleyParam_compatiblePart hσ h₀ hs (ContMDiffSection.map_apply _ hϕ s x)
      (hT x), hS'⟩

/-- *Smooth tame structures approximate every tame structure of finite regularity.* On a compact
manifold without boundary with finite-dimensional model, let {lean}`σ` be a nondegenerate smooth
two-form. Every $`C^n` almost complex structure tamed by {lean}`σ` lies in the closure, for the
$`C^n` topology of a covering frame system of $`\operatorname{End}(TM)`, of the smooth almost
complex structures tamed by {lean}`σ`. -/
theorem mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    J ∈ closure {J' : ContMDiffAlmostComplexStructure I n M |
      (∃ J'' : SmoothAlmostComplexStructure I M, J''.toContMDiff n = J') ∧
        ∀ x, (hσ.symplecticFormAt x).Tames (J'.almostComplexStructureAt x)} := by
  intro _
  refine closure_mono ?_
    (mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology e U hU hσ
      hcover isClosed_empty hJ (by simp))
  exact fun _ hJ' ↦ ⟨hJ'.1, hJ'.2.1⟩

/-- *Smooth tame structures are dense.* On a compact manifold without boundary with
finite-dimensional model, let {lean}`σ` be a nondegenerate smooth two-form. In the space of $`C^n`
almost complex structures tamed by {lean}`σ`, with the $`C^n` topology of a covering frame system of
$`\operatorname{End}(TM)`, the smooth structures form a dense set. -/
theorem dense_setOf_exists_toContMDiff_eq_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    Dense {J : {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} |
      ∃ J' : SmoothAlmostComplexStructure I M, J'.toContMDiff n = J.val} := by
  intro _ J
  refine closure_subtype.mpr (closure_mono ?_
    (mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology e U hU hσ hcover J.property))
  rintro _ ⟨⟨J'', rfl⟩, hJ'⟩
  exact ⟨⟨J''.toContMDiff n, hJ'⟩, ⟨J'', rfl⟩, rfl⟩

/-- *Smooth compatible structures approximate every compatible structure of finite regularity.* On a
compact manifold without boundary with finite-dimensional model, let {lean}`σ` be a nondegenerate
smooth two-form. Every $`C^n` almost complex structure compatible with {lean}`σ` lies in the
closure, for the $`C^n` topology of a covering frame system of $`\operatorname{End}(TM)`, of the
smooth almost complex structures compatible with {lean}`σ`. -/
theorem mem_closure_setOf_exists_toContMDiff_eq_and_compatible_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    J ∈ closure {J' : ContMDiffAlmostComplexStructure I n M |
      (∃ J'' : SmoothAlmostComplexStructure I M, J''.toContMDiff n = J') ∧
        ∀ x, (hσ.symplecticFormAt x).Compatible (J'.almostComplexStructureAt x)} := by
  intro _
  refine closure_mono ?_
    (mem_closure_setOf_exists_toContMDiff_eq_and_compatible_and_eventually_eq_frameTopology e U hU
      hσ hcover isClosed_empty hJ (by simp))
  exact fun _ hJ' ↦ ⟨hJ'.1, hJ'.2.1⟩

/-- *Smooth compatible structures are dense.* On a compact manifold without boundary with
finite-dimensional model, let {lean}`σ` be a nondegenerate smooth two-form. In the space of $`C^n`
almost complex structures compatible with {lean}`σ`, with the $`C^n` topology of a covering frame
system of $`\operatorname{End}(TM)`, the smooth structures form a dense set. -/
theorem dense_setOf_exists_toContMDiff_eq_compatible_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    Dense {J : {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} |
      ∃ J' : SmoothAlmostComplexStructure I M, J'.toContMDiff n = J.val} := by
  intro _ J
  refine closure_subtype.mpr (closure_mono ?_
    (mem_closure_setOf_exists_toContMDiff_eq_and_compatible_frameTopology e U hU hσ hcover
      J.property))
  rintro _ ⟨⟨J'', rfl⟩, hJ'⟩
  exact ⟨⟨J''.toContMDiff n, hJ'⟩, ⟨J'', rfl⟩, rfl⟩

end ContMDiffAlmostComplexStructure

end TauCeti
