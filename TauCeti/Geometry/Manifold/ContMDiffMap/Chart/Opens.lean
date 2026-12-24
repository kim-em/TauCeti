/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ExtChartAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps into open subsets and superposition operators in the weak Whitney topology

A $`C^n` map $`f : M \to N` whose values lie in an open subset $`O` of $`N` is a $`C^n` map into the
open submanifold $`O` ({forward}`ContMDiffMap.codRestrictOpens`). The charts of $`O` are the
restrictions of those of $`N`, so $`f` and its restriction have the same coordinate derivatives and
pass the same compact derivative tests
({forward}`ContMDiffMap.codRestrictOpens_mem_chartJetSet_iff`). Hence, on the maps with values in
$`O`, the restriction is continuous for the weak Whitney topologies
({forward}`ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney`).

Composing with the continuity of postcomposition gives the continuity of superposition operators
whose outer map is only defined on an open set. For maps between normed spaces this reads: if
$`g : F \to G` is $`C^n` on an open set $`O`, then $`f \mapsto g \circ f` is continuous for the weak
Whitney topologies on the $`C^n` maps $`f : M \to F` with values in $`O`, when the model of $`M` is
locally compact ({forward}`ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn`).
For a compact source, the maps with values in an open set form an open set
({forward}`ContMDiffMap.isOpen_setOf_forall_mem`), so a superposition operator extended in any way
to the other maps is continuous at the maps with values in the open set
({forward}`ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq`), for instance the composite
{forward}`ContMDiffMap.compOpens` applied to $`g` and $`d`, equal to $`g \circ f` on these maps and
to a fixed map $`d` elsewhere ({forward}`ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney`).
This is the continuity of Nemytskii operators in the compact $`C^n` topology. It applies for
instance to inversion, which is analytic on the open set of units of a complete normed algebra,
acting on the $`C^n` maps with invertible values.

## Main declarations

* {forward}`ContMDiffMap.codRestrictOpens`: a $`C^n` map with values in an open subset, as a map
  into it.
* {forward}`ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney`: codomain restriction is
  continuous.
* {forward}`ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney`: postcomposition with
  a $`C^n` map defined on an open subset is continuous.
* {forward}`ContMDiffMap.isOpen_setOf_forall_mem`: for a compact source, the maps with values in an
  open subset form an open set.
* {forward}`ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq`: for a compact source, a map
  agreeing with postcomposition by a $`C^n` map on an open subset, on the maps with values in it, is
  continuous at each of them.
* {forward}`ContMDiffMap.compOpens`,
  {forward}`ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney`: composition with a $`C^n` map
  on an open subset, extended by a fixed map, and its continuity at the maps with values in the open
  subset.
* {forward}`ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn`: the same for a
  map of normed spaces that is $`C^n` on an open set, in the form of a continuous family of maps.

## References

* M. Hirsch, _Differential Topology_, GTM 33, Chapter 2, §1 (the weak topology).
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J n N]

/-! ### Codomain restriction to an open subset -/

/-- A $`C^n` map with values in an open subset {lean}`O` of the target, as a $`C^n` map into
{lean}`O`. -/
def codRestrictOpens (f : C^n⟮I, M; J, N⟯) (O : Opens N) (hf : ∀ x, f x ∈ O) :
    C^n⟮I, M; J, O⟯ :=
  ⟨fun x ↦ ⟨f x, hf x⟩, fun x ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := O) _ univ x).mp (f.contMDiff x)⟩

omit [IsManifold I n M] [IsManifold J n N] in
@[simp]
theorem coe_codRestrictOpens_apply (f : C^n⟮I, M; J, N⟯) (O : Opens N) (hf : ∀ x, f x ∈ O)
    (x : M) : (f.codRestrictOpens O hf x : N) = f x :=
  (rfl)

/-- A map and its codomain restriction to an open subset pass the same compact derivative tests:
the charts of the open subset are the restrictions of those of the ambient manifold. -/
theorem codRestrictOpens_mem_chartJetSet_iff (f : C^n⟮I, M; J, N⟯) (O : Opens N)
    (hf : ∀ x, f x ∈ O) {x : M} {y : O} {m : ℕ} {K : Set (extChartAt I x).target}
    {V : Set (E [×m]→L[𝕜] F)} :
    f.codRestrictOpens O hf ∈ chartJetSet x y m K V ↔ f ∈ chartJetSet x (y : N) m K V := by
  have hchart : extChartAt J y ∘ f.codRestrictOpens O hf = extChartAt J (y : N) ∘ f :=
    funext fun z ↦ O.extChartAt_apply y _
  simp only [mem_chartJetSet, O.mem_extChartAt_source_iff, coe_codRestrictOpens_apply]
  rw [← Function.comp_assoc, hchart, Function.comp_assoc]

variable (I M) in
/-- *Codomain restriction is continuous.* On the $`C^n` maps with values in an open subset
{lean}`O`, restricting the codomain to {lean}`O` is continuous for the weak Whitney topologies. -/
theorem continuous_codRestrictOpens_manifoldWeakWhitney (O : Opens N) :
    Continuous (fun f : {f : C^n⟮I, M; J, N⟯ // ∀ x, f x ∈ O} ↦
      f.val.codRestrictOpens O f.property) := by
  refine continuous_manifoldWeakWhitney_iff.mpr fun x y m hm K hK V hV ↦ ?_
  have hpre : (fun f : {f : C^n⟮I, M; J, N⟯ // ∀ x, f x ∈ O} ↦
      f.val.codRestrictOpens O f.property) ⁻¹' chartJetSet x y m K V =
      Subtype.val ⁻¹' chartJetSet x (y : N) m K V := by
    ext f
    exact codRestrictOpens_mem_chartJetSet_iff f.val O f.property
  rw [hpre]
  exact (isOpen_chartJetSet x (y : N) m hm hK hV).preimage continuous_subtypeVal

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' n P]
  [LocallyCompactSpace E]

variable (I M) in
/-- *Superposition with a map on an open subset is continuous.* For a $`C^n` map {lean}`g` defined
on an open subset {lean}`O` of {lean}`N`, the map $`f \mapsto g \circ f`, on the $`C^n` maps
$`f : M \to N` with values in {lean}`O`, is continuous for the weak Whitney topologies, when the
model of {lean}`M` is locally compact. -/
theorem continuous_comp_codRestrictOpens_manifoldWeakWhitney (O : Opens N)
    (g : C^n⟮J, O; I', P⟯) :
    Continuous (fun f : {f : C^n⟮I, M; J, N⟯ // ∀ x, f x ∈ O} ↦
      g.comp (f.val.codRestrictOpens O f.property)) :=
  (continuous_postcomp_manifoldWeakWhitney g).comp
    (continuous_codRestrictOpens_manifoldWeakWhitney I M O)

/-- For a compact source, the $`C^n` maps with values in an open subset {lean}`O` of the target form
an open set for the weak Whitney topology. -/
theorem isOpen_setOf_forall_mem [CompactSpace M] (O : Opens N) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | ∀ x, f x ∈ O} :=
  isOpen_iff_mem_nhds.2 fun _ hf ↦ (eventually_mapsTo isCompact_univ O.isOpen
    fun x _ ↦ hf x).mono fun _ hg x ↦ hg (mem_univ x)

/-- *Superposition with a map on an open subset is continuous at the maps into it.* Let {lean}`M` be
compact and let {lean}`g` be a $`C^n` map defined on an open subset {lean}`O` of {lean}`N`. A map
{lean}`s` sending each $`C^n` map $`f : M \to N` with values in {lean}`O` to $`g \circ f` is
continuous, for the weak Whitney topologies, at each such $`f`, whatever its values at the other
maps. -/
theorem continuousAt_manifoldWeakWhitney_of_apply_eq [CompactSpace M] (O : Opens N)
    (g : C^n⟮J, O; I', P⟯) {s : C^n⟮I, M; J, N⟯ → C^n⟮I, M; I', P⟯}
    (hs : ∀ f (hf : ∀ x, f x ∈ O) x, s f x = g ⟨f x, hf x⟩) {f₀ : C^n⟮I, M; J, N⟯}
    (hf₀ : ∀ x, f₀ x ∈ O) : ContinuousAt s f₀ :=
  (continuousOn_iff_continuous_domRestrict.2
    ((continuous_comp_codRestrictOpens_manifoldWeakWhitney I M O g).congr fun f ↦
      ContMDiffMap.ext fun x ↦ (hs f.val f.property x).symm)).continuousAt
    ((isOpen_setOf_forall_mem O).mem_nhds hf₀)

open Classical in
/-- The composite $`g \circ f` of a $`C^n` map {lean}`g` defined on an open subset {lean}`O` of
{lean}`N` with a $`C^n` map $`f : M \to N`, when {lean}`f` has values in {lean}`O`, and the map
{lean}`d` otherwise. -/
def compOpens {O : Opens N} (g : C^n⟮J, O; I', P⟯) (d : C^n⟮I, M; I', P⟯) (f : C^n⟮I, M; J, N⟯) :
    C^n⟮I, M; I', P⟯ :=
  if hf : ∀ x, f x ∈ O then g.comp (f.codRestrictOpens O hf) else d

omit [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P] [LocallyCompactSpace E] in
/-- At a map {lean}`f` with values in {lean}`O`, {lean}`ContMDiffMap.compOpens g d` is $`g \circ f`.
-/
theorem compOpens_apply {O : Opens N} (g : C^n⟮J, O; I', P⟯) (d : C^n⟮I, M; I', P⟯)
    {f : C^n⟮I, M; J, N⟯} (hf : ∀ x, f x ∈ O) (x : M) : compOpens g d f x = g ⟨f x, hf x⟩ := by
  rw [compOpens, dite_eq_left hf, ContMDiffMap.comp_apply]
  exact congrArg g (Subtype.ext (coe_codRestrictOpens_apply f O hf x))

omit [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P] [LocallyCompactSpace E] in
/-- At a map {lean}`f` with a value outside {lean}`O`, {lean}`ContMDiffMap.compOpens g d` is
{lean}`d`. -/
theorem compOpens_of_not_forall_mem {O : Opens N} (g : C^n⟮J, O; I', P⟯) (d : C^n⟮I, M; I', P⟯)
    {f : C^n⟮I, M; J, N⟯} (hf : ¬ ∀ x, f x ∈ O) : compOpens g d f = d :=
  dite_eq_right hf

/-- *Composition with a map on an open subset is continuous at the maps into it.* For a compact
source, {lean}`ContMDiffMap.compOpens g d` is continuous, for the weak Whitney topologies, at each
$`C^n` map with values in the domain of {lean}`g`. -/
theorem continuousAt_compOpens_manifoldWeakWhitney [CompactSpace M] {O : Opens N}
    (g : C^n⟮J, O; I', P⟯) (d : C^n⟮I, M; I', P⟯) {f : C^n⟮I, M; J, N⟯} (hf : ∀ x, f x ∈ O) :
    ContinuousAt (compOpens g d) f :=
  continuousAt_manifoldWeakWhitney_of_apply_eq O g (fun _ hf' ↦ compOpens_apply g d hf') hf

/-! ### Superposition operators between normed spaces -/

omit [IsManifold J n N] in
/-- *Continuity of superposition operators.* Let $`g : F \to G` be $`C^n` on an open set {lean}`O`,
and let $`f(p)` be a continuous family of $`C^n` maps $`M \to F` with values in {lean}`O`, for a
locally compact model of {lean}`M`. Then a family of $`C^n` maps $`s(p)` with
{lean}`∀ p x, s p x = g (f p x)` is continuous for the weak Whitney topologies. -/
theorem continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G]
    {O : Set F} (hO : IsOpen O) {g : F → G} (hg : ContDiffOn 𝕜 n g O)
    {X : Type*} [TopologicalSpace X] {f : X → C^n⟮I, M; 𝓘(𝕜, F), F⟯} (hf : Continuous f)
    (hfO : ∀ p x, f p x ∈ O) {s : X → C^n⟮I, M; 𝓘(𝕜, G), G⟯}
    (hs : ∀ p x, s p x = g (f p x)) : Continuous s := by
  let O' : Opens F := ⟨O, hO⟩
  -- The outer map, as a `C^n` map on the open submanifold `O'`.
  let g' : C^n⟮𝓘(𝕜, F), O'; 𝓘(𝕜, G), G⟯ :=
    ⟨fun y ↦ g y, fun y ↦ contMDiffAt_subtype_iff.mpr
      (hg.contDiffAt (hO.mem_nhds y.property)).contMDiffAt⟩
  have hc := (continuous_comp_codRestrictOpens_manifoldWeakWhitney I M O' g').comp
    (hf.subtype_mk fun p ↦ hfO p)
  exact hc.congr fun p ↦ ContMDiffMap.ext fun x ↦ (hs p x).symm

end ContMDiffMap
