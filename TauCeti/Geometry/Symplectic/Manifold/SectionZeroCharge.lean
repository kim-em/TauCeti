/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.VectorBundle.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero charges of discs for a section of a complex line bundle

Let $`E` be a complex line bundle over a space $`Y`, and let $`\alpha : Y \to E` be a continuous map
to its total space, for instance a section, such as the framing section of a Hermitian line on a
four-manifold. A continuous disc $`\sigma : \mathbb{D} \to Y` meets the zero set
$`Z = \{ y \mid \alpha(y) = 0 \text{ in its fibre} \}` in $`\sigma^{-1}(Z)`. Since $`\mathbb{D}` is
contractible, $`E` has a continuous frame
$`\varphi(z) : \mathbb{C} \simeq E_{\pi(\alpha(\sigma(z)))}` along $`\sigma`, and in such a frame
$`\alpha \circ \sigma` is a continuous function $`c : \mathbb{D} \to \mathbb{C}`,
$`\alpha(\sigma(z)) = \varphi(z)(c(z))`. The *zero charge*
{forward_lean}`ContinuousMap.sectionZeroCharge α σ` is the zero charge of the disc $`c` in
$`\mathbb{C}` ({name}`ContinuousMap.zeroCharge`): the number of zeros of $`\alpha \circ \sigma`,
counted with their topological multiplicities.

It does not depend on the frame ({forward}`ContinuousMap.sectionZeroCharge_eq_zeroCharge`). Two
frames differ by a continuous nonvanishing function $`a : \mathbb{D} \to \mathbb{C}`, which changes
the coordinate $`c` into $`a \cdot c`, and the zero charge is invariant under such gauge changes
({name}`ContinuousMap.zeroCharge_mul_left`). In particular, when $`\sigma` lands in the base set of
a linear trivialization $`e` of $`E`, the zero charge is that of the coordinate function
$`z \mapsto \operatorname{pr}_2(e(\alpha(\sigma(z))))` of $`\alpha \circ \sigma` in $`e`
({forward}`ContinuousMap.sectionZeroCharge_eq_zeroCharge_of_mem_baseSet`). So in a local
trivialization, where the framing section is a function $`Y \to \mathbb{C}`, it is the framed charge
of the flat chart, the winding number of $`\alpha \circ \sigma` along a circle enclosing its zeros
({name}`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`). For the same reason the zero charge does
not change when $`\alpha` is multiplied by a continuous function that vanishes nowhere along
$`\sigma`, for instance a unitary gauge transformation
({forward}`ContinuousMap.sectionZeroCharge_eq_of_eq_smul`).

When $`\sigma^{-1}(Z)` is compact, the zero charges obey, for every continuous $`\alpha`, the laws
of a positive cohomology assignment ({name}`TauCeti.PositiveCohomologyAssignment`) other than
positivity:

* *vacuum*: the zero charge vanishes when $`\sigma` misses $`Z`
  ({forward}`ContinuousMap.sectionZeroCharge_eq_zero_of_forall_ne_zero`);
* *homotopy*: it is constant along a homotopy whose total preimage of $`Z` is compact
  ({forward}`ContinuousMap.sectionZeroCharge_eq_of_homotopy`);
* *degree*: it multiplies by the degree of a proper reparametrization
  $`\theta : \mathbb{D} \to \mathbb{D}` ({forward}`ContinuousMap.sectionZeroCharge_comp`);
* *additivity*: it is the sum of the zero charges of finitely many disjoint subdiscs containing
  $`\sigma^{-1}(Z)`, parametrized by orientation-preserving open embeddings
  $`\mathbb{D} \to \mathbb{D}`
  ({forward}`ContinuousMap.sectionZeroCharge_eq_sum_of_isOpenEmbedding`), in particular of round
  subdiscs ({forward}`ContinuousMap.sectionZeroCharge_eq_sum`).

Each law is the law of {name}`ContinuousMap.zeroCharge` for the coordinate functions, read in a
frame along the whole homotopy, reparametrization or disc. These are the integers that a framing
section of a line bundle on a closed four-manifold assigns to discs, the input of the reconstruction
of pseudoholomorphic curves from positive cohomology assignments.

The zero charge is the relative Euler degree of $`\alpha \circ \sigma`. Give $`E` its canonical
orientation as a real plane bundle ({name}`TauCeti.VectorBundleOrientation.complex`), with Thom
class $`U \in H^2(E, E_0; \mathbb{Z})`. When the zero set $`A = \sigma^{-1}(Z)` is compact, the zero
charge is the Kronecker pairing of the relative Euler class
$`(\alpha \circ \sigma)^* U \in H^2(\mathbb{D}, \mathbb{D} \setminus A; \mathbb{Z})` with the
fundamental class $`[\mathbb{D}]_A` of the disc along $`A`
({forward}`ContinuousMap.sectionZeroCharge_eq_kronecker_thomClass`). In a complex frame along
$`\sigma`, that relative Euler class is the zero class of the coordinate of $`\alpha \circ \sigma`
({name}`TauCeti.VectorBundleOrientation`
{name (full := TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass)}`singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass`),
whose pairing is the zero charge of the coordinate
({name}`ContinuousMap.zeroCharge_eq_kronecker_zeroClass`). For a section $`\alpha`, the class
$`(\alpha \circ \sigma)^* U` is the pull-back along $`\sigma` of the relative Euler class
$`\alpha^* U \in H^2(Y, Y \setminus Z; \mathbb{Z})`
({name}`TauCeti.ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq`).

## Main definitions

* {forward_lean}`ContinuousMap.sectionZeroCharge α σ`: the zero charge of the disc $`\sigma` for
  the map $`\alpha` to the total space of a complex line bundle.

## Main results

* {forward}`ContinuousMap.sectionZeroCharge_eq_zeroCharge`: the zero charge in any continuous frame
  along $`\sigma`.
* {forward}`ContinuousMap.sectionZeroCharge_eq_zeroCharge_of_mem_baseSet`: the zero charge in a
  local trivialization.
* {forward}`ContinuousMap.sectionZeroCharge_eq_of_eq_smul`: invariance under nonvanishing rescaling.
* {forward}`ContinuousMap.sectionZeroCharge_eq_of_homotopy`,
  {forward}`ContinuousMap.sectionZeroCharge_comp`,
  {forward}`ContinuousMap.sectionZeroCharge_eq_sum_of_isOpenEmbedding`: the homotopy, degree and
  additivity laws; {forward}`ContinuousMap.sectionZeroCharge_eq_sum` is additivity over round
  subdiscs.
* {forward}`ContinuousMap.exists_sectionZeroCharge_comp_eq_zeroCharge`: along a map from a
  contractible space, the zero charges are those of the coordinate function in a frame.
* {forward}`ContinuousMap.sectionZeroCharge_eq_kronecker_thomClass`: the zero charge is the relative
  Euler degree, the pairing of the pulled-back Thom class with the fundamental class along the
  zeros.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Bundle Metric Set Topology TauCeti
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y]
  {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]
  (α : C(Y, TotalSpace ℂ E))

/-- The *zero charge* of a disc $`\sigma : \mathbb{D} \to Y` for a continuous map {lean}`α` to the
total space of a complex line bundle {lean}`E`, for instance a section: the zero charge
({name}`ContinuousMap.zeroCharge`) of the coordinate function of $`\alpha \circ \sigma` in a
continuous frame of {lean}`E` along {lean}`σ`. It counts the zeros of $`\alpha \circ \sigma` with
their topological multiplicities, does not depend on the frame
({forward}`ContinuousMap.sectionZeroCharge_eq_zeroCharge`), and is $`0` when the zero set of
$`\alpha \circ \sigma` is not compact. -/
def sectionZeroCharge (σ : C(𝔻, Y)) : ℤ :=
  (ContinuousMap.id ℂ).zeroCharge
    (exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)).choose_spec.choose

/-- *The zero charge in a frame.* If {lean}`φ` is a continuous frame of {lean}`E` along a map
{lean}`g` and {lean}`c` is the coordinate function of $`\alpha \circ \sigma` in it, then the zero
charge of {lean}`σ` for {lean}`α` is the zero charge of the disc {lean}`c` in $`\mathbb{C}`. -/
theorem sectionZeroCharge_eq_zeroCharge {σ : C(𝔻, Y)} {g : 𝔻 → Y} {φ : ∀ z, ℂ ≃L[ℂ] E (g z)}
    (hφ : Continuous fun q : 𝔻 × ℂ ↦ TotalSpace.mk' ℂ (g q.1) (φ q.1 q.2)) {c : C(𝔻, ℂ)}
    (hc : ∀ z, TotalSpace.mk' ℂ (g z) (φ z (c z)) = α (σ z)) :
    α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge c := by
  have hspec := (exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)).choose_spec
  set ψ := (exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)).choose
  set c' := hspec.choose
  obtain ⟨hψ, hc'⟩ := hspec.choose_spec
  -- The two frames differ by a continuous family `A` of automorphisms of `ℂ`.
  obtain ⟨A, hA, hAφ⟩ := exists_continuous_transition_of_continuous_frame (𝕜 := ℂ)
    (g := fun z ↦ ((α.comp σ) z).proj) (fun z ↦ congrArg TotalSpace.proj (hc z)) hφ hψ
  -- `A` is multiplication by the nonvanishing function `a`, which turns `c` into `c'`.
  let a : C(𝔻, ℂ) := ⟨fun z ↦ A z 1, hA.clm_apply continuous_const⟩
  have ha (z : 𝔻) : a z ≠ 0 := (A z).map_ne_zero_iff.2 one_ne_zero
  have hac : c' = a * c := by
    ext z
    have h := (hc' z).trans ((hc z).symm.trans (hAφ z (c z)).symm)
    have ha1 : a z = A z 1 := rfl
    have h2 : A z (c z) = c z * A z 1 := by
      simpa using (A z).map_smul (c z) 1
    rw [(ψ z).injective (TotalSpace.mk_inj.1 h), mul_apply, h2, ha1, mul_comm]
  -- By definition, the zero charge is computed in the chosen frame `ψ`.
  have hdef : α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge c' := rfl
  rw [hdef, hac]
  exact id_zeroCharge_mul_left c ha

omit [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ y, IsTopologicalAddGroup (E y)]
  [∀ y, ContinuousSMul ℂ (E y)] in
/-- The value of $`\alpha \circ G` is the frame applied to its coordinate. -/
private theorem snd_eq_frame_apply {B : Type*} {G : B → Y} {Φ : ∀ b, ℂ ≃L[ℂ] E (α (G b)).proj}
    {C : B → ℂ} (hC : ∀ b, TotalSpace.mk' ℂ (α (G b)).proj (Φ b (C b)) = α (G b)) (b : B) :
    (α (G b)).snd = Φ b (C b) :=
  (TotalSpace.mk_inj.1 ((hC b).trans (TotalSpace.eta _).symm)).symm

/-- A frame along $`\alpha \circ G` and the coordinate in it, read along a map
$`j : \mathbb{D} \to B` with $`G \circ j = \sigma`, compute the zero charge of {lean}`σ`. -/
private theorem sectionZeroCharge_eq_comp {B : Type*} [TopologicalSpace B] {G : C(B, Y)}
    {Φ : ∀ b, ℂ ≃L[ℂ] E (α (G b)).proj}
    (hΦ : Continuous fun q : B × ℂ ↦ TotalSpace.mk' ℂ (α (G q.1)).proj (Φ q.1 q.2))
    {C : C(B, ℂ)} (hC : ∀ b, TotalSpace.mk' ℂ (α (G b)).proj (Φ b (C b)) = α (G b))
    {σ : C(𝔻, Y)} (j : C(𝔻, B)) (hσ : ∀ z, G (j z) = σ z) :
    α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge (C.comp j) :=
  α.sectionZeroCharge_eq_zeroCharge (g := fun z ↦ (α (G (j z))).proj) (φ := fun z ↦ Φ (j z))
    (hΦ.comp (j.continuous.prodMap continuous_id)) fun z ↦ (hC (j z)).trans (by rw [hσ])

omit [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ y, IsTopologicalAddGroup (E y)]
  [∀ y, ContinuousSMul ℂ (E y)] in
/-- The coordinate of $`\alpha \circ G` vanishes exactly at the zeros of $`\alpha \circ G`. -/
private theorem preimage_coordinate_zero {B : Type*} {G : B → Y}
    {Φ : ∀ b, ℂ ≃L[ℂ] E (α (G b)).proj} {C : B → ℂ}
    (hC : ∀ b, TotalSpace.mk' ℂ (α (G b)).proj (Φ b (C b)) = α (G b)) :
    C ⁻¹' ((ContinuousMap.id ℂ) ⁻¹' {0}) = G ⁻¹' {y | (α y).snd = 0} := by
  ext b
  simp [snd_eq_frame_apply α hC b]

/-- The zero charge vanishes when the zero set of $`\alpha \circ \sigma` is not compact. -/
@[simp]
theorem sectionZeroCharge_of_not_isCompact {σ : C(𝔻, Y)}
    (h : ¬IsCompact {z | (α (σ z)).snd = 0}) : α.sectionZeroCharge σ = 0 := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  exact zeroCharge_of_not_isCompact ((preimage_coordinate_zero α hC).symm ▸ h)

/-- *Vacuum.* The zero charge of a disc missing the zeros of {lean}`α` vanishes. -/
theorem sectionZeroCharge_eq_zero_of_forall_ne_zero {σ : C(𝔻, Y)}
    (h : ∀ z, (α (σ z)).snd ≠ 0) : α.sectionZeroCharge σ = 0 := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  refine zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦ h z ?_
  rw [snd_eq_frame_apply α hC z, (Φ z).map_eq_zero_iff]
  exact hz

/-- *The zero charge in a local trivialization.* If {lean}`σ` lands in the base set of a linear
trivialization {lean}`e` of {lean}`E` and {lean}`c` is the coordinate function
$`z \mapsto \operatorname{pr}_2(e(\alpha(\sigma(z))))` of $`\alpha \circ \sigma` in {lean}`e`, the
zero charge of {lean}`σ` for {lean}`α` is the zero charge of the disc {lean}`c` in $`\mathbb{C}`. -/
theorem sectionZeroCharge_eq_zeroCharge_of_mem_baseSet (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℂ]
    {σ : C(𝔻, Y)} (he : ∀ z, (α (σ z)).proj ∈ e.baseSet) {c : C(𝔻, ℂ)}
    (hc : ∀ z, (e (α (σ z))).2 = c z) :
    α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge c := by
  let g : 𝔻 → Y := fun z ↦ (α (σ z)).proj
  have hg : Continuous g := (FiberBundle.continuous_proj ℂ E).comp (α.comp σ).continuous
  refine α.sectionZeroCharge_eq_zeroCharge (g := g)
    (φ := fun z ↦ (e.continuousLinearEquivAt ℂ _ (he z)).symm) ?_ fun z ↦ ?_
  · refine (e.continuousOn_symm.comp_continuous (hg.prodMap continuous_id)
      fun q ↦ ⟨he q.1, mem_univ _⟩).congr fun q ↦ ?_
    simp [e.symm_continuousLinearEquivAt_eq (R := ℂ) (he q.1), e.symmL_apply (R := ℂ) (he q.1), g]
  · rw [← hc z]
    simp [e.symm_continuousLinearEquivAt_eq (R := ℂ) (he z), e.symmL_apply (R := ℂ) (he z),
      e.symm_proj_apply _ (he z), g]

/-- *Gauge invariance.* If, along {lean}`σ`, {lean}`β` is {lean}`α` multiplied by a continuous
function {lean}`u` on the disc that vanishes nowhere, then {lean}`β` and {lean}`α` give {lean}`σ`
the same zero charge. -/
theorem sectionZeroCharge_eq_of_eq_smul {β : C(Y, TotalSpace ℂ E)} {σ : C(𝔻, Y)} {u : C(𝔻, ℂ)}
    (hβ : ∀ z, β (σ z) = TotalSpace.mk' ℂ (α (σ z)).proj (u z • (α (σ z)).snd))
    (hu : ∀ z, u z ≠ 0) :
    β.sectionZeroCharge σ = α.sectionZeroCharge σ := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  -- In the frame `Φ`, the coordinate of `β ∘ σ` is `u * C`.
  have hβC (z : 𝔻) :
      TotalSpace.mk' ℂ (α (σ z)).proj (Φ z ((u * C) z)) = β (σ z) := by
    rw [hβ, snd_eq_frame_apply α hC z]
    simp [← smul_eq_mul, map_smul]
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id,
    β.sectionZeroCharge_eq_zeroCharge hΦ hβC]
  exact id_zeroCharge_mul_left C hu

/-- *Homotopy invariance.* The zero charge is constant along a homotopy of discs whose total
preimage of the zeros of {lean}`α` in $`[0, 1] \times \mathbb{D}` is compact. -/
theorem sectionZeroCharge_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' {y | (α y).snd = 0})) :
    α.sectionZeroCharge σ₀ = α.sectionZeroCharge σ₁ := by
  -- A frame along the whole homotopy, over the contractible paracompact `[0, 1] × 𝔻`.
  obtain ⟨Φ, C, hΦ, hC⟩ :=
    exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp F.toContinuousMap)
  -- The coordinate `C` is a homotopy between the coordinates of the two ends.
  let j (t : unitInterval) : C(𝔻, unitInterval × 𝔻) := ⟨fun z ↦ (t, z), by fun_prop⟩
  rw [α.sectionZeroCharge_eq_comp hΦ hC (j 0) F.apply_zero,
    α.sectionZeroCharge_eq_comp hΦ hC (j 1) F.apply_one]
  let H : (C.comp (j 0)).Homotopy (C.comp (j 1)) :=
    { toContinuousMap := C
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  exact zeroCharge_eq_of_homotopy _ H ((preimage_coordinate_zero α hC).symm ▸ hF)

/-- *The degree law.* For a proper reparametrization $`\theta : \mathbb{D} \to \mathbb{D}` of a disc
{lean}`σ` with compact preimage of the zeros of {lean}`α`, the zero charge of $`\sigma \circ \theta`
is $`\deg \theta` times that of {lean}`σ`, the degree being taken for any orientation {lean}`o` of
$`\mathbb{D}` on both sides. -/
theorem sectionZeroCharge_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ) :
    α.sectionZeroCharge (σ.comp θ) =
      o.degree o Complex.finrank_real_complex θ * α.sectionZeroCharge σ := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC θ fun _ ↦ rfl,
    α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  exact zeroCharge_comp o ((preimage_coordinate_zero α hC).symm ▸ h) hθ

/-- *Additivity over embedded subdiscs.* If finitely many orientation-preserving open embeddings
$`e_i : \mathbb{D} \to \mathbb{D}` with pairwise disjoint images contain every zero of
$`\alpha \circ \sigma`, and the zeros of $`\alpha \circ \sigma` form a compact set, the zero charge
of {lean}`σ` is the sum of the zero charges of the restrictions $`\sigma \circ e_i`.
Orientation-preserving means that $`e_i` read in $`\mathbb{C}` pulls the canonical orientation of
$`\mathbb{C}` back to its restriction to $`\mathbb{D}`. -/
theorem sectionZeroCharge_eq_sum_of_isOpenEmbedding {ι : Type} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) (e : ι → C(𝔻, 𝔻))
    (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, (α (σ z)).snd = 0 → ∃ i, z ∈ range (e i)) :
    α.sectionZeroCharge σ = ∑ i, α.sectionZeroCharge (σ.comp (e i)) := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  have hZ := preimage_coordinate_zero α hC
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id,
    zeroCharge_eq_sum_of_isOpenEmbedding (hZ.symm ▸ h) e he ho hdisj fun z hz ↦ hcov z ?_]
  · exact Finset.sum_congr rfl fun i _ ↦
      (α.sectionZeroCharge_eq_comp hΦ hC (e i) fun _ ↦ rfl).symm
  · exact (Set.ext_iff.1 hZ z).1 hz

/-- *Additivity.* If finitely many disjoint round subdiscs $`B(c_i, r_i) \subseteq \mathbb{D}`
contain every zero of $`\alpha \circ \sigma`, and the zeros of $`\alpha \circ \sigma` form a compact
set, the zero charge of {lean}`σ` is the sum of the zero charges of the restrictions of {lean}`σ` to
these subdiscs. -/
theorem sectionZeroCharge_eq_sum {ι : Type} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) (c : ι → ℂ) (r : ι → ℝ)
    (hc : ∀ i, ‖c i‖ + r i ≤ 1) (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, (α (σ z)).snd = 0 → ∃ i, (z : ℂ) ∈ ball (c i) (r i)) :
    α.sectionZeroCharge σ =
      ∑ i, α.sectionZeroCharge (σ.comp (subdisc (c i) (r i) (hc i) (hr i))) :=
  α.sectionZeroCharge_eq_sum_of_isOpenEmbedding h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij)) fun z hz ↦
      (hcov z hz).imp fun _ ↦ mem_range_subdisc.2

/-- *The zero charges along a map are those of a function.* Along a continuous map $`G : B \to Y`
from a contractible paracompact R₁ space, for instance the disc $`\mathbb{D}` or the cylinder
$`[0, 1] \times \mathbb{D}`, the zero charges of the discs $`G \circ \tau` for {lean}`α` are the
zero charges of the discs $`\tau` for one continuous function $`c : B \to \mathbb{C}`, which
vanishes exactly where $`\alpha \circ G` does: the coordinate of $`\alpha \circ G` in a continuous
frame of {lean}`E` along it. -/
theorem exists_sectionZeroCharge_comp_eq_zeroCharge {B : Type*} [TopologicalSpace B] [R1Space B]
    [ParacompactSpace B] [ContractibleSpace B] (G : C(B, Y)) :
    ∃ c : C(B, ℂ), (∀ τ : C(𝔻, B), α.sectionZeroCharge (G.comp τ) = c.zeroCharge τ) ∧
      ∀ b, c b = 0 ↔ (α (G b)).snd = 0 := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp G)
  refine ⟨C, fun τ ↦ ?_, fun b ↦ ?_⟩
  · rw [α.sectionZeroCharge_eq_comp hΦ hC τ fun _ ↦ rfl, id_zeroCharge_comp]
  · rw [snd_eq_frame_apply α hC b, (Φ b).map_eq_zero_iff]

end ContinuousMap

/-! ### The zero charge as a relative Euler degree -/

namespace ContinuousMap

variable {Y : Type} [TopologicalSpace Y]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, IsScalarTower ℝ ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- *The zero charge is the relative Euler degree.* Let {lean}`E` be a complex line bundle with its
canonical orientation as a real plane bundle ({name}`TauCeti.VectorBundleOrientation.complex`) and
Thom class $`U \in H^2(E, E_0; \mathbb{Z})`, and let $`\alpha : Y \to E` be continuous. For a disc
$`\sigma : \mathbb{D} \to Y` whose zero set $`A = \{ z \mid \alpha(\sigma(z)) = 0 \}` is compact,
the zero charge of {lean}`σ` for {lean}`α` is the Kronecker pairing of the relative Euler class
$`(\alpha \circ \sigma)^* U \in H^2(\mathbb{D}, \mathbb{D} \setminus A; \mathbb{Z})`, the pull-back
of the Thom class along
$`\alpha \circ \sigma : (\mathbb{D}, \mathbb{D} \setminus A) \longrightarrow (E, E_0)`, with the
fundamental class $`[\mathbb{D}]_A` of the disc along $`A`. -/
theorem sectionZeroCharge_eq_kronecker_thomClass (α : C(Y, TotalSpace ℂ E)) {σ : C(𝔻, Y)}
    (h : IsCompact {z | (α (σ z)).snd = 0}) :
    α.sectionZeroCharge σ =
      (((TopPair.ofSubset ({z | (α (σ z)).snd = 0}ᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero (α.comp σ) fun _ hz ↦ hz) 2
          ((VectorBundleOrientation.reindex (finCongr (by simp))
            (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex))).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h)).down := by
  -- Read `α ∘ σ` in a continuous complex frame `φ` along it, with coordinate `c`.
  obtain ⟨φ, c, hφ, hc⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  have hcα (z : 𝔻) : φ z (c z) = (α (σ z)).snd :=
    (TotalSpace.mk_inj.1 ((hc z).trans (TotalSpace.eta _).symm))
  have hcS (z : 𝔻) (hz : z ∉ {z | (α (σ z)).snd = 0}) : c z ≠ 0 :=
    fun h0 ↦ hz (by rw [Set.mem_ofPred_eq, ← hcα z, h0, map_zero])
  -- The relative Euler class is the zero class of `c`.
  have ho (z : 𝔻) : Orientation.map (Fin 2) ((φ z).restrictScalars' ℝ).toLinearEquiv
      Complex.orientation = VectorBundleOrientation.reindex (finCongr (by simp))
        (VectorBundleOrientation.complex ℂ E) ((α.comp σ) z).proj := by
    rw [ContinuousLinearEquiv.restrictScalars'_toLinearEquiv]
    exact VectorBundleOrientation.map_orientation_eq_reindex_complex _ (φ z).toLinearEquiv
  have hφ' : Continuous fun q : 𝔻 × ℂ ↦
      TotalSpace.mk' ℂ ((α.comp σ) q.1).proj ((φ q.1).restrictScalars' ℝ q.2) := by
    simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hφ
  have hcα' (z : 𝔻) : (φ z).restrictScalars' ℝ (c z) = ((α.comp σ) z).snd := by
    rw [ContinuousLinearEquiv.coe_restrictScalars']
    exact hcα z
  have hK :=
    VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass _
      (α.comp σ) (S := {z | (α (σ z)).snd = 0}) (fun _ hz ↦ hz)
      (fun z ↦ (φ z).restrictScalars' ℝ) hφ' ho c hcα' hcS
  rw [hK, α.sectionZeroCharge_eq_zeroCharge hφ hc]
  -- The zero set of `α ∘ σ` is that of `c`, and the zero charge of `c` is the pairing of its zero
  -- class with the fundamental class along it.
  have hS : {z | (α (σ z)).snd = 0} = c ⁻¹' ((ContinuousMap.id ℂ) ⁻¹' {0}) := by
    ext z
    rw [Set.mem_ofPred_eq, ← hcα z, Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff,
      ContinuousMap.id_apply, (φ z).map_eq_zero_iff]
  -- Replace the zero set of `α ∘ σ` by that of `c` in the goal and in the hypotheses it depends on.
  clear hK
  generalize {z | (α (σ z)).snd = 0} = S at h hcS hS ⊢
  subst hS
  -- `(ContinuousMap.id ℂ).comp c` is `c` by definition (`ContinuousMap.id_comp`), so this is the
  -- pairing for the zero charge of `c`.
  exact (ContinuousMap.id ℂ).zeroCharge_eq_kronecker_zeroClass h

end ContinuousMap
