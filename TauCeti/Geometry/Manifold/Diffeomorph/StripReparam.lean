/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Reparametrizing a self-map of $`M \times M` along its strips

Let $`U \subseteq M` be open. A self-map $`F` of $`M \times M` *preserves the strip leaves over
$`U`* ({forward_lean}`TauCeti.PreservesStripLeaves U F`) when it maps every horizontal leaf
$`M \times \{w\}` with $`w \in U` and every vertical leaf $`\{z\} \times M` with $`z \in U` into
itself. On the two strips $`M \times U` and $`U \times M` such a map has the form

$`F (z, w) = (\varphi (z, w), w)` for $`w \in U`, and $`F (z, w) = (z, \theta (z, w))` for
$`z \in U`,

so it is the identity on $`U \times U`, and on each strip it is a family of maps of the leaves
parametrized by the points of $`U`. Leaf-preserving maps contain the identity and are closed under
composition ({forward}`TauCeti.preservesStripLeaves_id`,
{forward}`TauCeti.PreservesStripLeaves.comp`).

Given a self-map $`\rho` of $`M`, the *strip reparametrization*
{forward_lean}`TauCeti.stripReparam U ρ F` replaces the parameter of these two families by its image
under $`\rho`:

$`(z, w) \mapsto (\varphi(z, \rho(w)), w)` for $`w \in U`, $`(z, w) \mapsto (z, \theta(\rho(z), w))`
for $`z \in U`,

and agrees with $`F` on the rest of $`M \times M`. The two formulas agree on $`U \times U`, where
both are the identity ({forward}`TauCeti.stripReparam_of_mem_right`,
{forward}`TauCeti.stripReparam_of_mem_left`). For an arbitrary $`F`, the three branches of the
definition are {forward}`TauCeti.stripReparam_of_mem_right`,
{forward}`TauCeti.stripReparam_of_mem_of_notMem` and {forward}`TauCeti.stripReparam_of_notMem`. The
result again preserves the strip leaves ({forward}`TauCeti.PreservesStripLeaves.stripReparam`), it
is $`F` itself for $`\rho = id` ({forward}`TauCeti.stripReparam_id`), and it agrees with $`F`
wherever $`\rho` fixes both coordinates ({forward}`TauCeti.stripReparam_of_apply_eq`). If $`\rho`
collapses a set $`D \subseteq U` to a point $`c` and $`F` fixes the two leaves through $`c`
pointwise, the reparametrization is the identity on $`(D \times M) \cup (M \times D)`
({forward}`TauCeti.stripReparam_of_mem_left_of_mem`,
{forward}`TauCeti.stripReparam_of_mem_right_of_mem`).

When $`\rho` maps $`U` into itself, reparametrization is compatible with composition
({forward}`TauCeti.stripReparam_comp`), provided the inner map does not move points of
$`U^c \times U^c` into the strips, which holds for an inverse of a leaf-preserving map
({forward}`TauCeti.PreservesStripLeaves.mapsTo_compl_prod_of_leftInverse`); the reparametrization of
the identity is the identity ({forward}`TauCeti.stripReparam_id_right`). So the reparametrizations
of a bijection and of its inverse are mutually inverse
({forward}`TauCeti.leftInverse_stripReparam`).

*Smoothness.* If $`F` is $`C^n`, and $`\rho` is $`C^n` and fixes every point outside a closed subset
$`K` of $`U`, then the reparametrization is $`C^n` ({forward}`ContMDiff.stripReparam`). Near a point
of a strip it is given by one of the two formulas, which are smooth there, and near a point of
$`U^c \times U^c` it agrees with $`F`, since $`\rho` fixes both coordinates nearby. The same holds
for a family $`\rho p` depending jointly $`C^n`-smoothly on a parameter $`p`
({forward}`TauCeti.contMDiff_stripReparam`). Hence, for $`\rho` mapping $`U` into itself, a $`C^n`
diffeomorphism whose inverse also preserves the strip leaves has a reparametrization which is again
a $`C^n` diffeomorphism, with inverse the reparametrization of the inverse
({forward}`Diffeomorph.stripReparam`). The diffeotopy of $`M \times M` given by a family $`\rho t`,
$`t \in [0, 1]`, starting at $`\rho 0 = id`, is in
{module -checked}`TauCeti.Geometry.Diffeomorphism.Diffeotopy.StripReparam`.

*Derivative.* On the horizontal strip the derivative of the reparametrization sends $`(v, b)` to
$`(\partial_1\varphi(v) + \partial_2\varphi(d\rho(b)), b)`, the partial derivatives of the first
component $`\varphi` of $`F` being taken at $`(z, \rho w)`
({forward}`TauCeti.mfderiv_stripReparam_of_mem_right`). On the vertical strip, for $`F` preserving
the strip leaves, it sends $`(v, b)` to $`(v, \partial_1\theta(d\rho(v)) + \partial_2\theta(b))` for
the second component $`\theta` of $`F` at $`(\rho z, w)`
({forward}`TauCeti.mfderiv_stripReparam_of_mem_left`). Their values on the coordinate planes are
{forward}`TauCeti.mfderiv_stripReparam_inl_of_mem_right`,
{forward}`TauCeti.mfderiv_stripReparam_inr_of_mem_right`,
{forward}`TauCeti.mfderiv_stripReparam_inl_of_mem_left` and
{forward}`TauCeti.mfderiv_stripReparam_inr_of_mem_left`. The positivity of the pulled-back product
symplectic form on the coordinate planes, which these formulas give, is in
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.StripReparam`.

This is the relative adjustment in Gromov's recognition of the standard symplectic $`\mathbb{R}^4`
among symplectic $`4`-manifolds standard at infinity. There $`M = S^2`, $`F` is the diffeomorphism
of $`S^2 \times S^2` built from the two families of holomorphic spheres, normalized on the strips
around the two cap spheres $`S^2 \times \{\infty\}` and $`\{\infty\} \times S^2`, $`U` and
$`D \subseteq U` are concentric discs about $`\infty`, and $`\rho` is a radial map collapsing $`D`
to $`\infty`, read through a disc chart
({name (scope := "TauCeti.Analysis.InnerProductSpace.Radial.Rescale")}`TauCeti.radialRescale` and
{name (scope := "TauCeti.Geometry.Manifold.Diffeomorph.Extend")}`TauCeti.chartExtend`). The
reparametrized diffeomorphism is the identity near the two cap spheres, so that it can be compared
with the given identification at infinity.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace TauCeti

section Leaves

variable {M : Type*} {U : Set M} {F G : M × M → M × M} {ρ : M → M} {z w : M}

/-- A self-map {lean}`F` of $`M \times M` *preserves the strip leaves over {lean}`U`* when it maps
every horizontal leaf $`M \times \{w\}` with $`w \in U`, and every vertical leaf $`\{z\} \times M`
with $`z \in U`, into itself. In particular it is the identity on $`U \times U`. -/
structure PreservesStripLeaves (U : Set M) (F : M × M → M × M) : Prop where
  /-- Each horizontal leaf $`M \times \{w\}` over a point $`w \in U` is mapped into itself. -/
  snd_apply_of_mem : ∀ z, ∀ w ∈ U, (F (z, w)).2 = w
  /-- Each vertical leaf $`\{z\} \times M` over a point $`z \in U` is mapped into itself. -/
  fst_apply_of_mem : ∀ z ∈ U, ∀ w, (F (z, w)).1 = z

/-- The identity preserves the strip leaves. -/
theorem preservesStripLeaves_id : PreservesStripLeaves U (id : M × M → M × M) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

namespace PreservesStripLeaves

/-- A map preserving the strip leaves is the identity on $`U \times U`. -/
theorem apply_of_mem_of_mem (hF : PreservesStripLeaves U F) (hz : z ∈ U) (hw : w ∈ U) :
    F (z, w) = (z, w) :=
  Prod.ext (hF.fst_apply_of_mem z hz w) (hF.snd_apply_of_mem z w hw)

/-- On the horizontal strip $`M \times U`, a map preserving the strip leaves keeps the second
coordinate. -/
theorem apply_of_mem_right (hF : PreservesStripLeaves U F) (hw : w ∈ U) :
    F (z, w) = ((F (z, w)).1, w) :=
  Prod.ext rfl (hF.snd_apply_of_mem z w hw)

/-- On the vertical strip $`U \times M`, a map preserving the strip leaves keeps the first
coordinate. -/
theorem apply_of_mem_left (hF : PreservesStripLeaves U F) (hz : z ∈ U) :
    F (z, w) = (z, (F (z, w)).2) :=
  Prod.ext (hF.fst_apply_of_mem z hz w) rfl

/-- Maps preserving the strip leaves are closed under composition. -/
theorem comp (hF : PreservesStripLeaves U F) (hG : PreservesStripLeaves U G) :
    PreservesStripLeaves U (F ∘ G) where
  snd_apply_of_mem z w hw := by
    rw [comp_apply, hG.apply_of_mem_right hw, hF.snd_apply_of_mem _ _ hw]
  fst_apply_of_mem z hz w := by
    rw [comp_apply, hG.apply_of_mem_left hz, hF.fst_apply_of_mem _ hz]

/-- A right inverse {lean}`G` of a map {lean}`F` preserving the strip leaves maps $`U^c \times U^c`
into itself: a point of a strip is mapped by {lean}`F` into the same strip. -/
theorem mapsTo_compl_prod_of_leftInverse (hF : PreservesStripLeaves U F) (hFG : LeftInverse F G) :
    MapsTo G (Uᶜ ×ˢ Uᶜ) (Uᶜ ×ˢ Uᶜ) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  refine ⟨fun h ↦ hz ?_, fun h ↦ hw ?_⟩
  · have := hF.fst_apply_of_mem _ h (G (z, w)).2
    rw [Prod.mk.eta, hFG] at this
    exact this ▸ h
  · have := hF.snd_apply_of_mem (G (z, w)).1 _ h
    rw [Prod.mk.eta, hFG] at this
    exact this ▸ h

end PreservesStripLeaves

open scoped Classical in
/-- The *strip reparametrization* of a self-map {lean}`F` of $`M \times M` by a self-map {lean}`ρ`
of {lean}`M`. On the horizontal strip $`M \times U` it is
{lean}`fun ((z, w) : M × M) ↦ ((F (z, ρ w)).1, w)`, on the rest of the vertical strip $`U \times M`
it is {lean}`fun ((z, w) : M × M) ↦ (z, (F (ρ z, w)).2)`, and elsewhere it is {lean}`F`. It is
intended for maps {lean}`F` preserving the strip leaves over {lean}`U`
({name}`TauCeti.PreservesStripLeaves`): then the two formulas agree on $`U \times U`, where both are
the identity, and the families of leaf maps of {lean}`F` over the strips are reparametrized by
{lean}`ρ`. -/
noncomputable def stripReparam (U : Set M) (ρ : M → M) (F : M × M → M × M) (x : M × M) :
    M × M :=
  if x.2 ∈ U then ((F (x.1, ρ x.2)).1, x.2)
  else if x.1 ∈ U then (x.1, (F (ρ x.1, x.2)).2) else F x

/-- On the horizontal strip $`M \times U`, the reparametrization reads the horizontal leaf map of
{lean}`F` over {lean}`ρ w`. -/
theorem stripReparam_of_mem_right (hw : w ∈ U) :
    stripReparam U ρ F (z, w) = ((F (z, ρ w)).1, w) := by
  simp [stripReparam, hw]

/-- On the part $`U \times U^c` of the vertical strip off the horizontal strip, the
reparametrization reads the vertical leaf map of {lean}`F` over {lean}`ρ z`, for an arbitrary
{lean}`F`. -/
theorem stripReparam_of_mem_of_notMem (hz : z ∈ U) (hw : w ∉ U) :
    stripReparam U ρ F (z, w) = (z, (F (ρ z, w)).2) := by
  simp [stripReparam, hw, hz]

/-- On the vertical strip $`U \times M`, the reparametrization reads the vertical leaf map of
{lean}`F` over {lean}`ρ z`. -/
theorem stripReparam_of_mem_left (hF : PreservesStripLeaves U F) (hz : z ∈ U) :
    stripReparam U ρ F (z, w) = (z, (F (ρ z, w)).2) := by
  by_cases hw : w ∈ U
  · rw [stripReparam_of_mem_right hw, hF.fst_apply_of_mem _ hz,
      hF.snd_apply_of_mem _ _ hw]
  · exact stripReparam_of_mem_of_notMem hz hw

/-- Off the two strips, the reparametrization is {lean}`F`. -/
theorem stripReparam_of_notMem (hz : z ∉ U) (hw : w ∉ U) :
    stripReparam U ρ F (z, w) = F (z, w) := by
  simp [stripReparam, hz, hw]

/-- The reparametrization agrees with {lean}`F` at every point both of whose coordinates {lean}`ρ`
fixes. -/
theorem stripReparam_of_apply_eq (hF : PreservesStripLeaves U F) (hz : ρ z = z) (hw : ρ w = w) :
    stripReparam U ρ F (z, w) = F (z, w) := by
  by_cases hwU : w ∈ U
  · rw [stripReparam_of_mem_right hwU, hw, ← hF.apply_of_mem_right hwU]
  · by_cases hzU : z ∈ U
    · rw [stripReparam_of_mem_left hF hzU, hz, ← hF.apply_of_mem_left hzU]
    · exact stripReparam_of_notMem hzU hwU

/-- The reparametrization by the identity is {lean}`F` itself. -/
@[simp]
theorem stripReparam_id (hF : PreservesStripLeaves U F) : stripReparam U id F = F := by
  ext1 ⟨z, w⟩
  exact stripReparam_of_apply_eq hF rfl rfl

/-- The reparametrization of the identity is the identity. -/
@[simp]
theorem stripReparam_id_right : stripReparam U ρ (id : M × M → M × M) = id := by
  ext1 ⟨z, w⟩
  by_cases hw : w ∈ U
  · simp [stripReparam, hw]
  · by_cases hz : z ∈ U <;> simp [stripReparam, hw, hz]

/-- The strip reparametrization of a map preserving the strip leaves preserves the strip
leaves. -/
theorem PreservesStripLeaves.stripReparam (hF : PreservesStripLeaves U F) :
    PreservesStripLeaves U (stripReparam U ρ F) where
  snd_apply_of_mem z w hw := by rw [stripReparam_of_mem_right hw]
  fst_apply_of_mem z hz w := by rw [stripReparam_of_mem_left hF hz]

/-- If {lean}`ρ` collapses a subset $`D \subseteq U` to a point {lean}`c` and {lean}`F` fixes the
horizontal leaf $`M \times \{c\}` pointwise, then the reparametrization is the identity on
$`M \times D`. -/
theorem stripReparam_of_mem_right_of_mem {D : Set M} {c : M} (hDU : D ⊆ U)
    (hρD : ∀ x ∈ D, ρ x = c) (hFc : ∀ x, F (x, c) = (x, c)) (hw : w ∈ D) :
    stripReparam U ρ F (z, w) = (z, w) := by
  rw [stripReparam_of_mem_right (hDU hw), hρD w hw, hFc]

/-- If {lean}`ρ` collapses a subset $`D \subseteq U` to a point {lean}`c`, and {lean}`F` preserves
the strip leaves and fixes the vertical leaf $`\{c\} \times M` pointwise, then the reparametrization
is the identity on $`D \times M`. -/
theorem stripReparam_of_mem_left_of_mem {D : Set M} {c : M} (hF : PreservesStripLeaves U F)
    (hDU : D ⊆ U) (hρD : ∀ x ∈ D, ρ x = c) (hFc : ∀ x, F (c, x) = (c, x))
    (hz : z ∈ D) : stripReparam U ρ F (z, w) = (z, w) := by
  rw [stripReparam_of_mem_left hF (hDU hz), hρD z hz, hFc]

/-- *Strip reparametrization is compatible with composition*, for maps preserving the strip leaves
and a map {lean}`ρ` sending {lean}`U` into itself, provided the inner map sends $`U^c \times U^c`
into itself. -/
theorem stripReparam_comp (hF : PreservesStripLeaves U F) (hG : PreservesStripLeaves U G)
    (hρ : MapsTo ρ U U) (hGc : MapsTo G (Uᶜ ×ˢ Uᶜ) (Uᶜ ×ˢ Uᶜ)) :
    stripReparam U ρ (F ∘ G) = stripReparam U ρ F ∘ stripReparam U ρ G := by
  ext1 ⟨z, w⟩
  by_cases hw : w ∈ U
  · rw [comp_apply, stripReparam_of_mem_right hw, stripReparam_of_mem_right hw,
      stripReparam_of_mem_right hw, comp_apply, hG.apply_of_mem_right (hρ hw)]
  by_cases hz : z ∈ U
  · rw [comp_apply, stripReparam_of_mem_left (hF.comp hG) hz, stripReparam_of_mem_left hG hz,
      stripReparam_of_mem_left hF hz, comp_apply, hG.apply_of_mem_left (hρ hz)]
  · obtain ⟨hz', hw'⟩ := hGc (mk_mem_prod hz hw)
    rw [comp_apply, stripReparam_of_notMem hz hw, stripReparam_of_notMem hz hw, comp_apply,
      ← Prod.mk.eta (p := G (z, w)), stripReparam_of_notMem hz' hw']

/-- Let {lean}`F` and a right inverse {lean}`G` of {lean}`F` both preserve the strip leaves, and let
{lean}`ρ` map {lean}`U` into itself. Then the reparametrization of {lean}`G` is a right inverse of
the reparametrization of {lean}`F`. -/
theorem leftInverse_stripReparam (hF : PreservesStripLeaves U F) (hG : PreservesStripLeaves U G)
    (hρ : MapsTo ρ U U) (hFG : LeftInverse F G) :
    LeftInverse (stripReparam U ρ F) (stripReparam U ρ G) := by
  intro x
  rw [← comp_apply (f := stripReparam U ρ F), ← stripReparam_comp hF hG hρ
    (hF.mapsTo_compl_prod_of_leftInverse hFG), hFG.comp_eq_id, stripReparam_id_right, id]

end Leaves

/-! ### Smoothness -/

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] {n : ℕ∞ω}
  {U K : Set M} {F : M × M → M × M}

/-- *Smooth dependence of the strip reparametrization on parameters.* Let $`U \subseteq M` be open,
{lean}`F` a $`C^n` self-map of $`M \times M` preserving the strip leaves over {lean}`U`, and
$`\rho p`, for $`p` in a manifold {lean}`P`, self-maps of {lean}`M` depending jointly
$`C^n`-smoothly on $`p` and the point, each fixing every point outside a closed subset
$`K \subseteq U`. Then the reparametrizations of {lean}`F` by the $`\rho p` depend jointly
$`C^n`-smoothly on $`p` and the point of $`M \times M`. -/
theorem contMDiff_stripReparam {ρ : P → M → M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hρ : ContMDiff (I'.prod I) I n fun q : P × M ↦ ρ q.1 q.2) (hρK : ∀ p, ∀ x ∉ K, ρ p x = x)
    (hF : ContMDiff (I.prod I) (I.prod I) n F)
    (hFU : PreservesStripLeaves U F) :
    ContMDiff (I'.prod (I.prod I)) (I.prod I) n
      fun q : P × (M × M) ↦ stripReparam U (ρ q.1) F q.2 := by
  rintro ⟨p₀, z₀, w₀⟩
  have h₁ : ContMDiff (I'.prod (I.prod I)) I n fun q : P × (M × M) ↦ q.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  have h₂ : ContMDiff (I'.prod (I.prod I)) I n fun q : P × (M × M) ↦ q.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  have hc₁ : Continuous fun q : P × (M × M) ↦ q.2.1 := continuous_fst.comp continuous_snd
  have hc₂ : Continuous fun q : P × (M × M) ↦ q.2.2 := continuous_snd.comp continuous_snd
  by_cases hw₀ : w₀ ∈ U
  · -- On the horizontal strip, the reparametrization is the reparametrized horizontal leaf map.
    have hs : ContMDiff (I'.prod (I.prod I)) (I.prod I) n
        fun q : P × (M × M) ↦ ((F (q.2.1, ρ q.1 q.2.2)).1, q.2.2) :=
      (contMDiff_fst.comp (hF.comp (h₁.prodMk (hρ.comp (contMDiff_fst.prodMk h₂))))).prodMk h₂
    refine (hs _).congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage hc₂).mem_nhds hw₀] with q hq
    exact stripReparam_of_mem_right hq
  by_cases hz₀ : z₀ ∈ U
  · -- On the vertical strip, the reparametrization is the reparametrized vertical leaf map.
    have hs : ContMDiff (I'.prod (I.prod I)) (I.prod I) n
        fun q : P × (M × M) ↦ (q.2.1, (F (ρ q.1 q.2.1, q.2.2)).2) :=
      h₁.prodMk (contMDiff_snd.comp (hF.comp ((hρ.comp (contMDiff_fst.prodMk h₁)).prodMk h₂)))
    refine (hs _).congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage hc₁).mem_nhds hz₀] with q hq
    exact stripReparam_of_mem_left hFU hq
  · -- Off the strips, `ρ` fixes both coordinates nearby, so the reparametrization is `F`.
    refine ((hF.comp contMDiff_snd) _).congr_of_eventuallyEq ?_
    filter_upwards [(hK.isOpen_compl.preimage hc₁).mem_nhds (fun h ↦ hz₀ (hKU h)),
      (hK.isOpen_compl.preimage hc₂).mem_nhds (fun h ↦ hw₀ (hKU h))] with q hq₁ hq₂
    exact stripReparam_of_apply_eq hFU (hρK _ _ hq₁) (hρK _ _ hq₂)

/-- *Smoothness of the strip reparametrization.* Let $`U \subseteq M` be open and {lean}`F` a $`C^n`
self-map of $`M \times M` preserving the strip leaves over {lean}`U`. If {lean}`ρ` is a $`C^n`
self-map of {lean}`M` fixing every point outside a closed subset $`K \subseteq U`, then the
reparametrization of {lean}`F` by {lean}`ρ` is $`C^n`. -/
theorem _root_.ContMDiff.stripReparam {ρ : M → M} (hF : ContMDiff (I.prod I) (I.prod I) n F)
    (hFU : PreservesStripLeaves U F) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hρ : ContMDiff I I n ρ) (hρK : ∀ x ∉ K, ρ x = x) :
    ContMDiff (I.prod I) (I.prod I) n (stripReparam U ρ F) :=
  (contMDiff_stripReparam (P := M × M) (I' := I.prod I) (ρ := fun _ ↦ ρ) hU hK hKU
    (hρ.comp contMDiff_snd) (fun _ ↦ hρK) hF hFU).comp
    (contMDiff_id.prodMk contMDiff_id)

end Smooth

/-! ### Derivative -/

section Derivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {U : Set M} {F : M × M → M × M} {ρ : M → M} {z w : M}

/-- *The derivative of the strip reparametrization on the horizontal strip.* At a point $`(z, w)`
with {lean}`w` in the open set {lean}`U`, the reparametrization is
$`(z, w) \mapsto (\varphi(z, \rho(w)), w)` for the first component $`\varphi` of {lean}`F`. Its
derivative sends a tangent vector $`(v, b)` to
$`(\partial_1\varphi(v) + \partial_2\varphi(d\rho(b)), b)`, the partial derivatives of $`\varphi`
being taken at {lean}`(z, ρ w)`. -/
theorem mfderiv_stripReparam_of_mem_right (hU : IsOpen U) (hw : w ∈ U)
    (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w)) (hρ : MDifferentiableAt I I ρ w)
    (v : TangentSpace (I.prod I) (z, w)) :
    mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) v =
      (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v.1 +
        mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w v.2), v.2) := by
  have hloc : stripReparam U ρ F =ᶠ[𝓝 (z, w)] fun x ↦ ((F (x.1, ρ x.2)).1, x.2) := by
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hw] with x hx
    exact stripReparam_of_mem_right hx
  have hφ : MDifferentiableAt (I.prod I) I (fun x : M × M ↦ (F (x.1, ρ x.2)).1) (z, w) :=
    mdifferentiableAt_fst.comp (z, w)
      (hF.comp (z, w) (mdifferentiableAt_fst.prodMk (hρ.comp (z, w) mdifferentiableAt_snd)))
  have hφ₂ : MDifferentiableAt I I (fun w' ↦ (F (z, w')).1) (ρ w) :=
    mdifferentiableAt_fst.comp (ρ w) (hF.comp (ρ w) (mdifferentiableAt_const.prodMk
      mdifferentiableAt_id))
  -- The two partial derivatives of the first component, the second through `ρ`.
  have hpart : mfderiv (I.prod I) I (fun x : M × M ↦ (F (x.1, ρ x.2)).1) (z, w) v =
      mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v.1 +
        mfderiv I I (fun w' ↦ (F (z, ρ w')).1) w v.2 :=
    mfderiv_prod_eq_add_apply hφ
  have hcomp : mfderiv I I (fun w' ↦ (F (z, ρ w')).1) w v.2 =
      mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w v.2) :=
    mfderiv_comp_apply w hφ₂ hρ v.2
  -- The derivative at `(z, w)` is read through the identity cast between equal points.
  rw [hloc.mfderiv_eq, ContinuousLinearMap.comp_apply, mfderiv_prodMk hφ mdifferentiableAt_snd,
    mfderiv_snd, ← hcomp, ← hpart]
  rfl

/-- *The derivative of the strip reparametrization on the vertical strip.* Let {lean}`F` preserve
the strip leaves over the open set {lean}`U`. At a point $`(z, w)` with $`z \in U`, the
reparametrization is $`(z, w) \mapsto (z, \theta(\rho(z), w))` for the second component $`\theta` of
{lean}`F`. Its derivative sends a tangent vector $`(v, b)` to
$`(v, \partial_1\theta(d\rho(v)) + \partial_2\theta(b))`, the partial derivatives of $`\theta` being
taken at {lean}`(ρ z, w)`. -/
theorem mfderiv_stripReparam_of_mem_left (hFU : PreservesStripLeaves U F) (hU : IsOpen U)
    (hz : z ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w))
    (hρ : MDifferentiableAt I I ρ z) (v : TangentSpace (I.prod I) (z, w)) :
    mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) v =
      (v.1, mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v.1) +
        mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w v.2) := by
  have hloc : stripReparam U ρ F =ᶠ[𝓝 (z, w)] fun x ↦ (x.1, (F (ρ x.1, x.2)).2) := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds hz] with x hx
    exact stripReparam_of_mem_left hFU hx
  have hθ : MDifferentiableAt (I.prod I) I (fun x : M × M ↦ (F (ρ x.1, x.2)).2) (z, w) :=
    mdifferentiableAt_snd.comp (z, w)
      (hF.comp (z, w) ((hρ.comp (z, w) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd))
  have hθ₁ : MDifferentiableAt I I (fun z' ↦ (F (z', w)).2) (ρ z) :=
    mdifferentiableAt_snd.comp (ρ z) (hF.comp (ρ z) (mdifferentiableAt_id.prodMk
      mdifferentiableAt_const))
  -- The two partial derivatives of the second component, the first through `ρ`.
  have hpart : mfderiv (I.prod I) I (fun x : M × M ↦ (F (ρ x.1, x.2)).2) (z, w) v =
      mfderiv I I (fun z' ↦ (F (ρ z', w)).2) z v.1 +
        mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w v.2 :=
    mfderiv_prod_eq_add_apply hθ
  have hcomp : mfderiv I I (fun z' ↦ (F (ρ z', w)).2) z v.1 =
      mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v.1) :=
    mfderiv_comp_apply z hθ₁ hρ v.1
  -- The derivative at `(z, w)` is read through the identity cast between equal points.
  rw [hloc.mfderiv_eq, ContinuousLinearMap.comp_apply, mfderiv_prodMk mdifferentiableAt_fst hθ,
    mfderiv_fst, ← hcomp, ← hpart]
  rfl

/-! The derivative on the two coordinate planes. Tangent vectors of $`M \times M` are pairs in
$`E \times E`, but the $`0` of these pairs and {name}`map_zero` are stated for the tangent spaces,
whose instances agree with those of $`E` only up to unfolding; hence {tactic}`erw` in the four
proofs below. -/

/-- On the horizontal strip, the derivative of the strip reparametrization sends $`(v, 0)` to
$`(\partial_1\varphi(v), 0)`. -/
theorem mfderiv_stripReparam_inl_of_mem_right (hU : IsOpen U) (hw : w ∈ U)
    (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w)) (hρ : MDifferentiableAt I I ρ w)
    (v : TangentSpace I z) :
    mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0) =
      (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v, 0) := by
  erw [mfderiv_stripReparam_of_mem_right hU hw hF hρ, map_zero, map_zero, add_zero]

/-- On the horizontal strip, the derivative of the strip reparametrization sends $`(0, b)` to
$`(\partial_2\varphi(d\rho(b)), b)`. -/
theorem mfderiv_stripReparam_inr_of_mem_right (hU : IsOpen U) (hw : w ∈ U)
    (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w)) (hρ : MDifferentiableAt I I ρ w)
    (b : TangentSpace I w) :
    mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b) =
      (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b), b) := by
  erw [mfderiv_stripReparam_of_mem_right hU hw hF hρ, map_zero, zero_add]
  rfl

/-- On the vertical strip, the derivative of the strip reparametrization sends $`(v, 0)` to
$`(v, \partial_1\theta(d\rho(v)))`. -/
theorem mfderiv_stripReparam_inl_of_mem_left (hFU : PreservesStripLeaves U F) (hU : IsOpen U)
    (hz : z ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w))
    (hρ : MDifferentiableAt I I ρ z) (v : TangentSpace I z) :
    mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0) =
      (v, mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v)) := by
  erw [mfderiv_stripReparam_of_mem_left hFU hU hz hF hρ, map_zero, add_zero]
  rfl

/-- On the vertical strip, the derivative of the strip reparametrization sends $`(0, b)` to
$`(0, \partial_2\theta(b))`. -/
theorem mfderiv_stripReparam_inr_of_mem_left (hFU : PreservesStripLeaves U F) (hU : IsOpen U)
    (hz : z ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w))
    (hρ : MDifferentiableAt I I ρ z) (b : TangentSpace I w) :
    mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b) =
      (0, mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b) := by
  erw [mfderiv_stripReparam_of_mem_left hFU hU hz hF hρ, map_zero, map_zero, zero_add]

end Derivative

end TauCeti

/-! ### Diffeomorphisms -/

namespace Diffeomorph

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {U K : Set M} {ρ : M → M}

/-- *The strip reparametrization of a diffeomorphism.* Let $`U \subseteq M` be open and {lean}`F` a
$`C^n` diffeomorphism of $`M \times M` which, together with its inverse, preserves the strip leaves
over {lean}`U`. If {lean}`ρ` is a $`C^n` self-map of {lean}`M` mapping {lean}`U` into itself and
fixing every point outside a closed subset $`K \subseteq U`, then the reparametrization of {lean}`F`
by {lean}`ρ` is a $`C^n` diffeomorphism ({forward}`Diffeomorph.coe_stripReparam`), whose inverse is
the reparametrization of {lean}`F.symm` ({forward}`Diffeomorph.stripReparam_symm`). -/
noncomputable def stripReparam (F : (M × M) ≃ₘ^n⟮I.prod I, I.prod I⟯ (M × M))
    (hF : PreservesStripLeaves U F) (hF' : PreservesStripLeaves U F.symm) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (hρ : ContMDiff I I n ρ) (hρK : ∀ x ∉ K, ρ x = x)
    (hρU : MapsTo ρ U U) : (M × M) ≃ₘ^n⟮I.prod I, I.prod I⟯ (M × M) where
  toFun := TauCeti.stripReparam U ρ F
  invFun := TauCeti.stripReparam U ρ F.symm
  left_inv := leftInverse_stripReparam hF' hF hρU F.symm_apply_apply
  right_inv := leftInverse_stripReparam hF hF' hρU F.apply_symm_apply
  contMDiff_toFun := F.contMDiff.stripReparam hF hU hK hKU hρ hρK
  contMDiff_invFun := F.symm.contMDiff.stripReparam hF' hU hK hKU hρ hρK

variable (F : (M × M) ≃ₘ^n⟮I.prod I, I.prod I⟯ (M × M)) (hF : PreservesStripLeaves U F)
  (hF' : PreservesStripLeaves U F.symm) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
  (hρ : ContMDiff I I n ρ) (hρK : ∀ x ∉ K, ρ x = x) (hρU : MapsTo ρ U U)

@[simp]
theorem coe_stripReparam :
    ⇑(F.stripReparam hF hF' hU hK hKU hρ hρK hρU) = TauCeti.stripReparam U ρ F :=
  (rfl)

/-- The inverse of the strip reparametrization of a diffeomorphism is the strip
reparametrization of its inverse. -/
@[simp]
theorem stripReparam_symm :
    (F.stripReparam hF hF' hU hK hKU hρ hρK hρU).symm =
      F.symm.stripReparam hF' hF hU hK hKU hρ hρK hρU :=
  (rfl)

end Diffeomorph
