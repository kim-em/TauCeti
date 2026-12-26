/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Completion.Uniform
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Topology
public import TauCeti.Topology.UniformSpace.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# The uniformization of a Tate Huber pair

Let $`A` be a Tate ring. Its _uniformization_ $`A^u` is the separated completion of $`A` for its
spectral topology {forward_lean (ns := TauCeti.Huber.Pair.Hom)}`SpectralTop A`, that is, for the
spectral seminorm $`|\cdot|_{\mathrm{sp}}` of any norm datum. It is a complete Hausdorff uniform
Tate ring, and the canonical map $`\iota : A \to A^u` is continuous, has dense image, and kills
exactly the elements with $`|x|_{\mathrm{sp}} = 0`. For a Huber pair $`(A, A^+)` the plus ring
$`A^{u+}` is the closure of $`\iota(A^+)`, and $`\iota` is a morphism of Huber pairs
$`(A, A^+) \to (A^u, A^{u+})`.

For a Tate Huber pair $`(A, A^+)`, $`\iota` is universal among morphisms into complete Hausdorff
Huber pairs $`(B, B^+)` with $`B` uniform: every such morphism factors uniquely through $`\iota`.
The key input is that a continuous homomorphism into a uniform ring is continuous for the spectral
topology of its source ({name}`TauCeti.Huber.SpectralTop.continuous_comp_toSpectralTop_symm`). In
particular, when $`A` is itself complete, Hausdorff and uniform, $`\iota` is an isomorphism.

## Main definitions

* {forward}`TauCeti.Huber.Uniformization` applied to $`A`: the complete Hausdorff uniform Tate ring
  $`A^u`.
* {forward}`TauCeti.Huber.toUniformization` applied to $`A`: the canonical map $`\iota`, a ring
  homomorphism from $`A` to $`A^u`.
* {forward}`TauCeti.Huber.Uniformization.lift`: the extension to $`A^u` of a continuous homomorphism
  into a complete Hausdorff uniform ring.
* {forward}`TauCeti.Huber.Pair.uniformization`: the Huber pair $`(A^u, A^{u+})`.
* {forward}`TauCeti.Huber.Pair.uniformizationHom`: $`\iota` as a morphism of Huber pairs.
* {forward}`TauCeti.Huber.Pair.Hom.uniformizationLift`: the factorisation of a morphism into a
  complete Hausdorff uniform Huber pair through $`\iota`.

## Main results

* {forward}`TauCeti.Huber.denseRange_toUniformization`: $`\iota` has dense range.
* {forward}`TauCeti.Huber.toUniformization_eq_zero_iff`: $`\iota x = 0` if and only if
  $`|x|_{\mathrm{sp}} = 0`.
* {forward}`TauCeti.Huber.Uniformization.ringHom_ext`: continuous homomorphisms out of $`A^u` are
  determined on the image of $`\iota`.
* {forward}`TauCeti.Huber.isHomeomorph_toUniformization_iff`: for complete Hausdorff $`A`, $`\iota`
  is a homeomorphism if and only if $`A` is uniform.
* {forward}`TauCeti.Huber.Pair.uniformization_plus`: $`A^{u+}` is the closure of $`\iota(A^+)`.
* {forward}`TauCeti.Huber.Pair.Hom.uniformizationLift_comp_uniformizationHom` and
  {forward}`TauCeti.Huber.Pair.Hom.ext_uniformization`: the universal property of the
  uniformization.

## References

* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  Definition 2.8.13.
* D. Hansen and K. S. Kedlaya, _Sheafiness criteria for Huber rings_, §2, Remark 2.11.
-/

public section

open Topology UniformSpace

namespace TauCeti.Huber

section Ring

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- The _uniformization_ $`A^u` of a Tate ring {lean}`A`: the separated completion of {lean}`A` for
its spectral topology (Kedlaya–Liu, Definition 2.8.13). It is a complete Hausdorff Tate ring
({name}`TauCeti.Huber.IsTateRing.completion`) and it is uniform
({name}`TauCeti.Huber.IsUniform.completion`, as {lean}`SpectralTop A` is uniform). -/
abbrev Uniformization := Completion (SpectralTop A)

/-- The canonical map $`\iota : A \to A^u`: the continuous identity {lean}`A → SpectralTop A`
followed by the completion map. -/
noncomputable def toUniformization : A →+* Uniformization A :=
  Completion.coeRingHom.comp (toSpectralTop A : A →+* SpectralTop A)

variable {A}

/-- $`\iota x` is the image in the completion of {lean}`x`, viewed in the spectral topology. -/
theorem toUniformization_apply (x : A) :
    toUniformization A x = ((toSpectralTop A x : SpectralTop A) : Completion (SpectralTop A)) :=
  (rfl)

/-- The canonical map $`\iota : A \to A^u` is continuous. -/
@[fun_prop]
theorem continuous_toUniformization : Continuous (toUniformization A) :=
  (Completion.continuous_coe _).comp SpectralTop.continuous_toSpectralTop

/-- The canonical map $`\iota : A \to A^u` has dense range. -/
theorem denseRange_toUniformization : DenseRange (toUniformization A) :=
  Completion.denseRange_coe.comp (toSpectralTop A).surjective.denseRange
    (Completion.continuous_coe _)

/-- *The kernel of the uniformization map*: $`\iota x = 0` exactly when the spectral seminorm of
{lean}`x` vanishes, for any norm datum {lean}`d`. -/
theorem toUniformization_eq_zero_iff (d : TateNormDatum A) {x : A} :
    toUniformization A x = 0 ↔ spectralSeminorm d x = 0 := by
  -- `ι x = 0` says that `x` and `0` are inseparable in `SpectralTop A`, that is, that `x` lies in
  -- every ball of the spectral seminorm around zero
  rw [toUniformization_apply, ← Completion.coe_zero, Completion.coe_eq_coe_iff_inseparable,
    ← specializes_iff_inseparable,
    (SpectralTop.hasBasis_nhds_zero_spectralSeminorm d).specializes_iff]
  simp only [(toSpectralTop A).injective.mem_set_image, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ by simpa using h ε hε)
    (apply_nonneg _ x), fun h ε hε ↦ h ▸ hε⟩

namespace Uniformization

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsUniform B]

/-- *The universal property of the uniformization, at ring level*: a continuous homomorphism
$`\varphi : A \to B` into a complete Hausdorff uniform ring extends to $`A^u`. -/
noncomputable def lift (φ : A →+* B) (hφ : Continuous φ) : Uniformization A →+* B :=
  -- `φ` is continuous for the spectral topology of `A`, hence extends to the completion.
  Completion.extensionHom (φ.comp ((toSpectralTop A).symm : SpectralTop A →+* A))
    (SpectralTop.continuous_comp_toSpectralTop_symm hφ)

/-- The extension of {lean}`φ` to $`A^u` is continuous. -/
@[fun_prop]
theorem continuous_lift (φ : A →+* B) (hφ : Continuous φ) : Continuous (lift φ hφ) :=
  Completion.continuous_extension

/-- The extension of {lean}`φ` to $`A^u` restricts to {lean}`φ` along $`\iota`. -/
@[simp]
theorem lift_toUniformization (φ : A →+* B) (hφ : Continuous φ) (x : A) :
    lift φ hφ (toUniformization A x) = φ x := by
  rw [toUniformization_apply]
  exact (Completion.extensionHom_coe _ _ (toSpectralTop A x)).trans (by simp)

/-- The extension of {lean}`φ` to $`A^u` restricts to {lean}`φ` along $`\iota`, as ring
homomorphisms. -/
@[simp]
theorem lift_comp_toUniformization (φ : A →+* B) (hφ : Continuous φ) :
    (lift φ hφ).comp (toUniformization A) = φ :=
  RingHom.ext (lift_toUniformization φ hφ)

/-- *Continuous homomorphisms out of $`A^u` are determined on the image of $`\iota`*, for a
Hausdorff target. -/
theorem ringHom_ext {C : Type*} [Semiring C] [TopologicalSpace C] [T2Space C]
    {f g : Uniformization A →+* C} (hf : Continuous f) (hg : Continuous g)
    (h : f.comp (toUniformization A) = g.comp (toUniformization A)) : f = g :=
  RingHom.coe_inj <| denseRange_toUniformization.equalizer hf hg <| congrArg DFunLike.coe h

end Uniformization

/-- If the uniformization map $`\iota : A \to A^u` is a homeomorphism, then {lean}`A` is uniform,
since $`A^u` is. The converse holds for complete Hausdorff {lean}`A`
({forward}`TauCeti.Huber.isHomeomorph_toUniformization`).
-/
theorem IsUniform.of_isHomeomorph_toUniformization (h : IsHomeomorph (toUniformization A)) :
    IsUniform A :=
  let e := RingEquiv.ofBijective (toUniformization A) h.bijective
  IsUniform.of_ringEquiv e.symm (e.toEquiv.continuous_symm_iff.mpr h.isOpenMap) h.continuous

end Ring

section Complete

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A]

/-- *A complete Hausdorff uniform Tate ring is its own uniformization*: $`\iota : A \to A^u` is a
homeomorphism, with inverse the extension of the identity of {lean}`A`. -/
theorem isHomeomorph_toUniformization [CompleteSpace A] [T0Space A] [IsUniform A] :
    IsHomeomorph (toUniformization A) := by
  let r := Uniformization.lift (RingHom.id A) continuous_id
  have hr : Continuous r := Uniformization.continuous_lift _ _
  have hιr : (toUniformization A).comp r = RingHom.id (Uniformization A) :=
    Uniformization.ringHom_ext (continuous_toUniformization.comp hr) continuous_id
      (RingHom.ext fun x ↦ by simp [r])
  exact (Homeomorph.mk ⟨toUniformization A, r, fun x ↦ by simp [r],
    RingHom.congr_fun hιr⟩ continuous_toUniformization
    hr).isHomeomorph

/-- *A complete Hausdorff Tate ring is its own uniformization exactly when it is uniform*: the
uniformization map $`\iota : A \to A^u` is a homeomorphism if and only if {lean}`A` is uniform. -/
theorem isHomeomorph_toUniformization_iff [CompleteSpace A] [T0Space A] :
    IsHomeomorph (toUniformization A) ↔ IsUniform A :=
  ⟨IsUniform.of_isHomeomorph_toUniformization, fun _ ↦ isHomeomorph_toUniformization⟩

end Complete

namespace Pair

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- *The uniformization $`(A^u, A^{u+})` of a Tate Huber pair $`(A, A^+)`*: the completion of the
pair ({lean}`SpectralTop A`, $`A^+`). Its plus ring is the closure of $`\iota(A^+)`
({forward}`uniformization_plus`) (Kedlaya–Liu, Definition 2.8.13). -/
noncomputable def uniformization (S : Pair A) : Pair (Uniformization A) :=
  (SpectralTop.pair S).completion

/-- The plus ring $`A^{u+}` of the uniformization is the closure of the image of $`A^+` under
$`\iota`. -/
theorem uniformization_plus (S : Pair A) :
    S.uniformization.plus = (S.plus.map (toUniformization A)).topologicalClosure := by
  have h : (SpectralTop.pair S).plus = S.plus.map (toSpectralTop A : A →+* SpectralTop A) := by
    ext x
    rw [SpectralTop.mem_pair_plus, Subring.mem_map_equiv]
  rw [uniformization, completion_plus, completionPlus_def, h, Subring.map_map, toUniformization]

/-- *The uniformization map $`\iota : (A, A^+) \to (A^u, A^{u+})`* as a morphism of Huber pairs. -/
noncomputable def uniformizationHom (S : Pair A) : Hom S S.uniformization :=
  (SpectralTop.pair S).completionHom.comp (SpectralTop.pairHom S)

/-- The underlying ring homomorphism of {lean}`uniformizationHom S` is $`\iota`. -/
@[simp]
theorem Hom.toRingHom_uniformizationHom (S : Pair A) :
    S.uniformizationHom.toRingHom = toUniformization A := by
  rw [uniformizationHom, Hom.toRingHom_comp, toRingHom_completionHom,
    SpectralTop.toRingHom_pairHom, toUniformization]

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B] [IsUniform B] {S : Pair A} {T : Pair B}

/-- *The universal property of the uniformization*: a morphism $`f : (A, A^+) \to (B, B^+)` into a
complete Hausdorff Huber pair with {lean}`B` uniform factors through $`\iota` (Kedlaya–Liu,
Definition 2.8.13). The factorisation is unique by
{forward}`TauCeti.Huber.Pair.Hom.ext_uniformization`. -/
noncomputable def Hom.uniformizationLift (f : Hom S T) : Hom S.uniformization T :=
  Hom.extension (S := SpectralTop.pair S)
    { toRingHom := f.toRingHom.comp ((toSpectralTop A).symm : SpectralTop A →+* A)
      continuous_toRingHom := SpectralTop.continuous_comp_toSpectralTop_symm f.continuous_toRingHom
      map_mem_plus := fun _ ha ↦ f.map_mem_plus _ (SpectralTop.mem_pair_plus.mp ha) }

/-- The underlying ring homomorphism of {lean}`f.uniformizationLift` is the ring-level extension
{name}`TauCeti.Huber.Uniformization.lift`. -/
@[simp]
theorem Hom.toRingHom_uniformizationLift (f : Hom S T) :
    f.uniformizationLift.toRingHom = Uniformization.lift f.toRingHom f.continuous_toRingHom :=
  Hom.toRingHom_extension _

/-- The factorisation {lean}`f.uniformizationLift` restricts to {lean}`f` along $`\iota`. -/
@[simp]
theorem Hom.uniformizationLift_comp_uniformizationHom (f : Hom S T) :
    f.uniformizationLift.comp S.uniformizationHom = f := by
  ext x
  simp

/-- *Morphisms out of the uniformization are determined on {lean}`A`*: two morphisms into a
Hausdorff Huber pair that agree after $`\iota` are equal. -/
theorem Hom.ext_uniformization {C : Type*} [CommRing C] [TopologicalSpace C]
    [IsTopologicalRing C] [T2Space C] [IsHuberRing C] {U : Pair C}
    {g h : Hom S.uniformization U}
    (hgh : g.comp S.uniformizationHom = h.comp S.uniformizationHom) : g = h :=
  Hom.ext <| Uniformization.ringHom_ext g.continuous_toRingHom h.continuous_toRingHom <| by
    simpa using congrArg Hom.toRingHom hgh

end Pair

namespace Pair

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T0Space A] [IsUniform A]

/-- *A complete Hausdorff uniform Tate Huber pair is its own uniformization*: $`\iota` is an
isomorphism of Huber pairs, with inverse the factorisation of the identity. This direction
composes to the identity of $`(A^u, A^{u+})`; the other is
{name}`TauCeti.Huber.Pair.Hom.uniformizationLift_comp_uniformizationHom` for the identity. -/
theorem uniformizationHom_comp_uniformizationLift_id (S : Pair A) :
    S.uniformizationHom.comp (Hom.id S).uniformizationLift = Hom.id S.uniformization :=
  Hom.ext_uniformization <| by
    rw [Hom.comp_assoc, Hom.uniformizationLift_comp_uniformizationHom, Hom.comp_id, Hom.id_comp]

end Pair

end TauCeti.Huber
