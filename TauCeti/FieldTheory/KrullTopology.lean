/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.FieldTheory.Galois.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Openness, local constancy and conjugation for the Krull topology

{module}`Mathlib.FieldTheory.KrullTopology` supplies the Krull topology on
$`\operatorname{Gal}(L/K)`. For an element $`x` integral over $`K`, the orbit map
$`\sigma \mapsto \sigma x` is locally constant. Consequently, a unit whose underlying element is
integral over $`K` has an open stabilizer. Both results apply to arbitrary field extensions $`L/K`,
including transcendental extensions. An isomorphism of extensions $`L \simeq_{K} L'` conjugates
$`\operatorname{Gal}(L/K)` onto $`\operatorname{Gal}(L'/K)` continuously, so Galois groups of
isomorphic extensions are isomorphic as topological groups. More generally, conjugation along ring
isomorphisms $`K \simeq_{+*} K'` and $`L \simeq_{+*} L'` compatible with the algebra maps is
continuous; for $`K = K'` and $`L = L'` this covers conjugation by a ring automorphism of $`L` that
moves $`K`, such as a complex conjugation over a CM field.

Through Mathlib's {name}`continuousSMul_iff_stabilizer_isOpen` this is what makes the units of an
algebraic extension a _discrete module_ over the Galois group, in the sense continuous cohomology
asks for;
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Coefficients")}`TauCeti.unitsCoeff_continuousSMul`
is that consequence for a separable closure. The additive counterpart is
{forward}`TauCeti.continuousSMul_forcedDiscrete`: an algebraic extension $`L`, with the discrete
topology imposed by {name}`TauCeti.ForcedDiscrete`, is a discrete $`\operatorname{Gal}(L/K)`-module.

## Main results

* {forward}`IsIntegral.isLocallyConstant_apply`: for $`x` integral over $`K`, the orbit map
  $`\sigma \mapsto \sigma x` on $`\operatorname{Gal}(L/K)` is locally constant.
* {forward}`Matrix.isLocallyConstant_map`: the orbit map of a finite matrix with integral entries is
  locally constant.
* {forward}`IsLocallyConstant.of_mul_eq_of_fixes`: a function on $`\operatorname{Gal}(L/K)`
  invariant under right multiplication by the automorphisms fixing a finite set of integral elements
  is locally constant.
* {forward}`Units.stabilizer_isOpen_of_isIntegral`: the stabilizer of a unit of $`L` whose
  underlying element is integral over $`K` is open in $`\operatorname{Gal}(L/K)`.
* {forward}`AlgHom.stabilizer_isOpen`: the stabilizer of a point (a $`K`-algebra homomorphism from
  $`A` to $`L`) of a finite-dimensional $`K`-algebra, under the postcomposition action of
  $`\operatorname{Gal}(L/K)`, is open.
* {forward}`AlgEquiv.autCongr_mem_fixingSubgroup_iff`: conjugation by $`e : L \simeq_{K} L'` carries
  the subgroup fixing $`e^{-1}(E)` onto the subgroup fixing $`E`.
* {forward}`AlgEquiv.continuous_autCongr`: an isomorphism of field extensions $`L \simeq_{K} L'`
  induces a continuous isomorphism $`\operatorname{Gal}(L/K) \simeq_{*} \operatorname{Gal}(L'/K)` by
  conjugation.
* {forward}`AlgEquiv.autCongrContinuousMulEquiv`: that conjugation, as an isomorphism of topological
  groups $`\operatorname{Gal}(L/K) \simeq_{t*} \operatorname{Gal}(L'/K)`.
* {forward}`RingEquiv.continuous_algAutCongr`: conjugation
  $`\operatorname{Gal}(L/K) \simeq_{*} \operatorname{Gal}(L'/K')` along ring isomorphisms
  $`K \simeq_{+*} K'` and $`L \simeq_{+*} L'` compatible with the algebra maps is continuous; the
  isomorphism of $`L` need not be $`K`-linear.
* {forward}`RingEquiv.algAutCongrContinuousMulEquiv`: that conjugation, as an isomorphism of
  topological groups $`\operatorname{Gal}(L/K) \simeq_{t*} \operatorname{Gal}(L'/K')`, and
  {forward}`RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk` for its
  action on classes in the topological abelianization.
* {forward}`AlgEquiv.eq_of_eq_on_basis`: a $`K`-algebra automorphism of $`E` fixing
  $`\operatorname{algebraMap}(F, E, b(i))` for every vector of a $`K`-basis $`b` of $`F` fixes
  $`\operatorname{algebraMap}(F, E)` pointwise.
* {forward}`AlgEquiv.eventually_fix_algebraMap_of_finite`: for a finite-dimensional extension $`F/K`
  inside $`E` whose image is integral over $`M`, automorphisms of $`E/M` near $`1` in the Krull
  topology fix $`\operatorname{algebraMap}(F, E)` pointwise for any $`g : \operatorname{Gal}(E/K)`
  agreeing with them on $`E`.
* {forward}`AlgEquiv.continuous_restrictScalarsHom`: restriction of scalars from
  $`\operatorname{Gal}(E/L)` to $`\operatorname{Gal}(E/K)` is continuous for the Krull topologies on
  any tower of fields $`E/L/K`.
* {forward}`AlgEquiv.isEmbedding_restrictScalarsHom`: for a tower $`\Omega / K / F` with $`\Omega`
  algebraic over $`F`, restriction of scalars from $`\operatorname{Gal}(\Omega/K)` to
  $`\operatorname{Gal}(\Omega/F)` is a topological embedding.
* {forward}`IntermediateField.fixingSubgroupContinuousMulEquiv`: for $`\Omega` algebraic over $`F`,
  Mathlib's {name}`IntermediateField.fixingSubgroupEquiv`, as an isomorphism of topological groups.
* {forward}`IntermediateField.isOpen_ker_comp_restrictNormalHom`: an additive homomorphism from
  $`\operatorname{Gal}(E/K)` for a finite normal intermediate field $`E`, read on
  $`\operatorname{Gal}(L/K)` through restriction, has open kernel.
* {forward}`IntermediateField.range_restrictScalarsHom_mem_nhds_one`: for a finite-dimensional
  intermediate field $`E` of $`L/K`, the image of {name}`AlgEquiv.restrictScalarsHom` over $`K`, a
  group homomorphism from $`\operatorname{Gal}(L/E)` to $`\operatorname{Gal}(L/K)` is a Krull
  neighbourhood of $`1`.
* {forward}`TauCeti.continuousSMul_forcedDiscrete`: for an algebraic extension $`L/K`,
  {forward_lean (ns := TauCeti)}`ForcedDiscrete L` is a discrete $`\operatorname{Gal}(L/K)`-module.
-/

public section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped IntermediateField Pointwise Topology in
/-- The orbit map of an integral element is locally constant for the Krull topology.
The extension $`L/K` may be transcendental. -/
theorem IsIntegral.isLocallyConstant_apply {x : L} (hx : IsIntegral K x) :
    IsLocallyConstant fun σ : Gal(L/K) ↦ σ x := by
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  have hmem : σ₀ ∈ σ₀ • (K⟮x⟯.fixingSubgroup : Set Gal(L/K)) := ⟨1, one_mem _, mul_one σ₀⟩
  filter_upwards [(K⟮x⟯.fixingSubgroup_isOpen.leftCoset σ₀).mem_nhds hmem]
  rintro _ ⟨τ, hτ, rfl⟩
  simp only [smul_eq_mul, AlgEquiv.mul_apply]
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x
    (IntermediateField.mem_adjoin_simple_self K x)]

/-- *The orbit map of a finite matrix with integral entries is locally constant* for the Krull
topology: {lean}`fun σ : Gal(L/K) ↦ M.map σ`, the entrywise action of $`\operatorname{Gal}(L/K)` on
{lean}`M`, is locally constant. -/
theorem Matrix.isLocallyConstant_map {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m n L} (hM : ∀ i j, IsIntegral K (M i j)) :
    IsLocallyConstant fun σ : Gal(L/K) ↦ M.map σ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  filter_upwards [Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
    (IsLocallyConstant.iff_eventually_eq _).1 (hM i j).isLocallyConstant_apply σ₀] with σ hσ
  exact Matrix.ext fun i j ↦ hσ i j

/-- *A function invariant under the subgroup fixing a finite set is locally constant* for the Krull
topology: if $`f(\sigma \cdot u) = f(\sigma)` whenever $`u` fixes every element of a finite set
{lean}`s` of elements integral over {lean}`K`, then {lean}`f` is locally constant on
$`\operatorname{Gal}(L/K)`. The extension $`L/K` may be transcendental. -/
theorem IsLocallyConstant.of_mul_eq_of_fixes {X : Type*} {f : Gal(L/K) → X} (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x)
    (hf : ∀ σ u : Gal(L/K), (∀ x ∈ s, u x = x) → f (σ * u) = f σ) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  filter_upwards [(Filter.eventually_all_finset s).2 fun x hx ↦
    (IsLocallyConstant.iff_eventually_eq _).1 (hs x hx).isLocallyConstant_apply σ₀] with σ hσ
  -- `σ = σ₀ * u`, where `u = σ₀⁻¹ * σ` fixes `s`
  have h := hf σ₀ (σ₀⁻¹ * σ) fun x hx ↦ by
    rw [AlgEquiv.mul_apply, hσ x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rwa [mul_inv_cancel_left] at h

/-- The stabilizer of a unit whose underlying element is integral over {lean}`K` is open for the
Krull topology. The extension $`L/K` may be transcendental. -/
theorem Units.stabilizer_isOpen_of_isIntegral (u : Lˣ) (hu : IsIntegral K (u : L)) :
    IsOpen (MulAction.stabilizer Gal(L/K) u : Set Gal(L/K)) := by
  convert hu.isLocallyConstant_apply.isOpen_fiber (u : L) using 1
  ext σ
  simp [MulAction.mem_stabilizer_iff, Units.ext_iff]

/-- *The stabilizer of a point of a finite algebra is open.* For a finite-dimensional algebra
{lean}`A` over {lean}`K`, the subgroup of $`\operatorname{Gal}(L/K)` fixing a point
{lean}`φ : A →ₐ[K] L` is open in the Krull topology: it contains the subgroup fixing the finite
extension of {lean}`K` generated by the values of {lean}`φ` on a spanning set of {lean}`A`. The
extension $`L/K` may be transcendental. -/
theorem AlgHom.stabilizer_isOpen {A : Type*} [Ring A] [Algebra K A] [Module.Finite K A]
    (φ : A →ₐ[K] L) : IsOpen (MulAction.stabilizer Gal(L/K) φ : Set Gal(L/K)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := A)
  let E := IntermediateField.adjoin K (φ '' s)
  have : FiniteDimensional K E := by
    have : _root_.Finite (φ '' s) := (s.finite_toSet.image φ).to_subtype
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨a, -, rfl⟩
    exact (Algebra.IsIntegral.isIntegral a).map φ
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) E.fixingSubgroup_isOpen
  rw [MulAction.mem_stabilizer_iff]
  refine AlgHom.toLinearMap_injective (LinearMap.ext_on hs fun a ha ↦ ?_)
  have hE : φ a ∈ E := IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩
  simpa using (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ (φ a) hE

/-- An additive homomorphism from $`\operatorname{Gal}(E/K)` for a finite normal intermediate field
{lean}`E`, composed with restriction from $`\operatorname{Gal}(L/K)`, has open kernel. -/
theorem IntermediateField.isOpen_ker_comp_restrictNormalHom {A : Type*} [AddZeroClass A]
    (E : IntermediateField K L) [FiniteDimensional K E] [Normal K E]
    (χ : Additive Gal(E/K) →+ A) :
    IsOpen ((χ.comp (AlgEquiv.restrictNormalHom (K₁ := L) E).toAdditive).ker :
      Set (Additive Gal(L/K))) := by
  refine AddSubgroup.isOpen_mono (H₁ := Subgroup.toAddSubgroup E.fixingSubgroup)
    (fun x hx ↦ ?_) (E.fixingSubgroup_isOpen.preimage continuous_toMul)
  rw [Additive.mem_toAddSubgroup, ← IntermediateField.restrictNormalHom_ker,
    MonoidHom.mem_ker] at hx
  simp [hx]

open scoped Topology in
/-- For a finite-dimensional intermediate field {lean}`E` of $`L/K`, the image of
{lean}`AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)` is a Krull neighbourhood of $`1`. -/
theorem IntermediateField.range_restrictScalarsHom_mem_nhds_one (E : IntermediateField K L)
    [FiniteDimensional K E] :
    Set.range (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[E] L) →* (L ≃ₐ[K] L)) ∈
      𝓝 (1 : L ≃ₐ[K] L) := by
  refine Filter.mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun σ hσ ↦
    ⟨E.fixingSubgroupEquiv ⟨σ, hσ⟩, E.restrictScalars_fixingSubgroupEquiv ⟨σ, hσ⟩⟩

/-- *Conjugation transports fixing subgroups.* For an isomorphism {lean}`e : L ≃ₐ[K] L'` of field
extensions of {lean}`K`, the conjugate $`e \circ \sigma \circ e^{-1}` of
$`\sigma \in \operatorname{Gal}(L/K)` fixes an intermediate field {lean}`E` of {lean}`L'` exactly
when {lean}`σ` fixes $`e^{-1}(E)`. -/
theorem AlgEquiv.autCongr_mem_fixingSubgroup_iff {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') (E : IntermediateField K L') {σ : Gal(L/K)} :
    e.autCongr σ ∈ E.fixingSubgroup ↔ σ ∈ (E.map e.symm.toAlgHom).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h _ ⟨x, hx, hxy⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · have hσ := h x hx
    rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      ← AlgEquiv.eq_symm_apply] at hσ
    rwa [← hxy]
  · rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      h (e.symm x) ⟨x, hx, rfl⟩, AlgEquiv.apply_symm_apply]

/-- *Conjugation along compatible ring isomorphisms is continuous for the Krull topologies.* For
ring isomorphisms {lean}`e : K ≃+* K'` and {lean}`eL : L ≃+* L'` commuting with the algebra maps,
the isomorphism {lean}`RingEquiv.algAutCongr e eL heL`, given by
$`\sigma \mapsto \mathit{eL} \circ \sigma \circ \mathit{eL}^{-1}`, of $`\operatorname{Gal}(L/K)`
onto $`\operatorname{Gal}(L'/K')` is continuous: its conjugate of an automorphism fixing the images
under $`\mathit{eL}^{-1}` of a finite spanning set of a finite extension $`F` of {lean}`K'` in
{lean}`L'` fixes $`F`, and these images generate a finite extension of {lean}`K` in {lean}`L`. Here
{lean}`eL` need not be {lean}`K`-linear, as for a complex conjugation of {lean}`L` over a CM field
$`K = K'`. The extensions may be transcendental. -/
theorem RingEquiv.continuous_algAutCongr {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    Continuous (algAutCongr e eL heL) := by
  have heL' := symm_apply_algebraMap_of_compat heL
  refine continuous_of_continuousAt_one (algAutCongr e eL heL) fun U hU ↦ ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨F, _, hFU⟩ := hU
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K') (M := F)
  let F' := IntermediateField.adjoin K ((fun x : F ↦ eL.symm x) '' s)
  have : FiniteDimensional K F' := by
    have : _root_.Finite ((fun x : F ↦ eL.symm x) '' s) := (s.finite_toSet.image _).to_subtype
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨x, -, rfl⟩
    exact ((IsIntegral.of_finite K' x).map F.val).map_of_comp_eq (e.symm : K' →+* K)
      (eL.symm : L' →+* L) (RingHom.ext fun c ↦ (heL' c).symm)
  refine Filter.mem_map.2 <| (krullTopology_mem_nhds_one_iff K L _).2
    ⟨F', inferInstance, fun σ hσ ↦ hFU ?_⟩
  -- the conjugate of `σ` fixes the spanning set `s`, hence all of `F`
  have hσF : ((algAutCongr e eL heL σ).toAlgHom.comp F.val).toLinearMap = F.val.toLinearMap :=
    LinearMap.ext_on hs fun x hx ↦ by
      have hfix := (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ (eL.symm x)
        (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
      simp [hfix]
  exact (IntermediateField.mem_fixingSubgroup_iff F _).2 fun x hx ↦ by
    simpa using LinearMap.congr_fun hσF ⟨x, hx⟩

/-- *Conjugation along compatible ring isomorphisms is an isomorphism of topological groups.*
Bundles {name}`RingEquiv.algAutCongr` and {name}`RingEquiv.continuous_algAutCongr` as a
{name}`ContinuousMulEquiv` for the Krull topologies. -/
def RingEquiv.algAutCongrContinuousMulEquiv {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    Gal(L/K) ≃ₜ* Gal(L'/K') where
  toMulEquiv := algAutCongr e eL heL
  continuous_toFun := continuous_algAutCongr e eL heL
  continuous_invFun :=
    (continuous_algAutCongr e.symm eL.symm (symm_apply_algebraMap_of_compat heL)).congr
      fun g ↦ (DFunLike.congr_fun (algAutCongr_symm e eL heL) g).symm

/-- Evaluating {name}`RingEquiv.algAutCongrContinuousMulEquiv` agrees with
{name}`RingEquiv.algAutCongr`. -/
@[simp]
theorem RingEquiv.algAutCongrContinuousMulEquiv_apply {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (g : Gal(L/K)) :
    algAutCongrContinuousMulEquiv e eL heL g = algAutCongr e eL heL g :=
  (rfl)

/-- The underlying {name}`MulEquiv` of {name}`RingEquiv.algAutCongrContinuousMulEquiv` is
{name}`RingEquiv.algAutCongr`. -/
@[simp]
theorem RingEquiv.toMulEquiv_algAutCongrContinuousMulEquiv {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algAutCongrContinuousMulEquiv e eL heL : Gal(L/K) ≃* Gal(L'/K')) = algAutCongr e eL heL :=
  (rfl)

/-- The inverse of {name}`RingEquiv.algAutCongrContinuousMulEquiv` is conjugation along the inverse
isomorphisms. -/
@[simp]
theorem RingEquiv.algAutCongrContinuousMulEquiv_symm {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algAutCongrContinuousMulEquiv e eL heL).symm =
      algAutCongrContinuousMulEquiv e.symm eL.symm (symm_apply_algebraMap_of_compat heL) :=
  ContinuousMulEquiv.ext fun g ↦ DFunLike.congr_fun (algAutCongr_symm e eL heL) g

/-- The automorphism of {lean}`TopologicalAbelianization Gal(L/K)` induced by
{name}`RingEquiv.algAutCongrContinuousMulEquiv` sends the class of {lean}`g` to the class of
{lean}`RingEquiv.algAutCongr e eL heL g`. -/
theorem RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk
    {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (g : Gal(L/K)) :
    (algAutCongrContinuousMulEquiv e eL heL).topologicalAbelianizationCongr
        (g : TopologicalAbelianization Gal(L/K)) =
      (algAutCongr e eL heL g : TopologicalAbelianization Gal(L'/K')) :=
  (ContinuousMulEquiv.topologicalAbelianizationCongr_mk _ g).trans
    (congrArg QuotientGroup.mk (algAutCongrContinuousMulEquiv_apply e eL heL g))

/-- *Conjugation by an isomorphism of extensions is continuous for the Krull topologies.* For an
isomorphism {lean}`e : L ≃ₐ[K] L'` of field extensions of {lean}`K`, the isomorphism of Galois
groups {lean}`e.autCongr`, given by $`\sigma \mapsto e \circ \sigma \circ e^{-1}`, is continuous.
This is the case $`K = K'` of
{name}`RingEquiv.continuous_algAutCongr`; the extensions may be transcendental. -/
theorem AlgEquiv.continuous_autCongr {L' : Type*} [Field L'] [Algebra K L'] (e : L ≃ₐ[K] L') :
    Continuous e.autCongr := by
  rw [← RingEquiv.algAutCongr_refl_toRingEquiv e fun c ↦ by simp]
  exact RingEquiv.continuous_algAutCongr _ _ _

/-- A {lean}`K`-algebra automorphism {lean}`g : E ≃ₐ[K] E` that fixes
$`\operatorname{algebraMap}(F, E, b(i))` for every vector of a {lean}`K`-basis {lean}`b` of
{lean}`F` fixes {lean}`algebraMap F E y` for all $`y : F`. -/
theorem AlgEquiv.eq_of_eq_on_basis {K F E ι : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (b : Module.Basis ι K F) (g : E ≃ₐ[K] E)
    (hg : ∀ i, g (algebraMap F E (b i)) = algebraMap F E (b i)) (y : F) :
    g (algebraMap F E y) = algebraMap F E y := by
  have h : g.toLinearMap.comp (IsScalarTower.toAlgHom K F E).toLinearMap =
      (IsScalarTower.toAlgHom K F E).toLinearMap := b.ext hg
  exact LinearMap.congr_fun h y

/-- *Finite subextensions are fixed near $`1` in the Krull topology.* Given a finite-dimensional
extension $`F / K` inside {lean}`E` (with {lean}`[IsScalarTower K F E]`) and a field {lean}`M` over
which {lean}`E` is an algebra such that {lean}`algebraMap F E` has integral image over {lean}`M`,
automorphisms $`\sigma : \operatorname{Gal}(E/M)` in a Krull neighbourhood of $`1` fix
{lean}`algebraMap F E` pointwise for every $`g : \operatorname{Gal}(E/K)` agreeing with $`\sigma` on
{lean}`E`. -/
theorem AlgEquiv.eventually_fix_algebraMap_of_finite {M K F E : Type*} [Field M] [Field K]
    [Field F] [Field E] [Algebra M E] [Algebra K F] [FiniteDimensional K F]
    [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hint : ∀ y : F, IsIntegral M (algebraMap F E y)) :
    ∀ᶠ σ in nhds (1 : E ≃ₐ[M] E), ∀ (g : E ≃ₐ[K] E), (∀ x, g x = σ x) →
      ∀ y : F, g (algebraMap F E y) = algebraMap F E y := by
  let b := Module.finBasis K F
  let S : Set E := Set.range fun i ↦ algebraMap F E (b i)
  have : Finite S := (Set.finite_range _).to_subtype
  let F' : IntermediateField M E := IntermediateField.adjoin M S
  have : FiniteDimensional M F' :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hx
      exact hint (b i)
  refine Filter.mem_of_superset (F'.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun σ hσ g hg ↦
    AlgEquiv.eq_of_eq_on_basis b g fun i ↦ by
      rw [hg, (IntermediateField.mem_fixingSubgroup_iff F' σ).mp hσ _
        (IntermediateField.subset_adjoin M S ⟨i, rfl⟩)]

/-- *Restriction of scalars is continuous for the Krull topologies.* For any tower of fields
$`E / L / K` (possibly transcendental), {lean}`AlgEquiv.restrictScalarsHom K : Gal(E/L) →* Gal(E/K)`
is continuous for the Krull topologies. -/
theorem AlgEquiv.continuous_restrictScalarsHom (K L E : Type*) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] :
    Continuous (AlgEquiv.restrictScalarsHom K : (E ≃ₐ[L] E) →* (E ≃ₐ[K] E)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨F, hFfin, hFs⟩ := (krullTopology_mem_nhds_one_iff K E s).mp hs
  have : FiniteDimensional K F := hFfin
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := L) (K := K) (F := F) (E := E)
    fun y ↦ ((IsIntegral.of_finite K y).map (IsScalarTower.toAlgHom K F E)).tower_top
  rw [Filter.mem_map]
  filter_upwards [hev] with g hg
  refine hFs ((IntermediateField.mem_fixingSubgroup_iff F _).mpr fun x hx ↦ ?_)
  exact hg (AlgEquiv.restrictScalarsHom K g)
    (fun z ↦ by rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars]) ⟨x, hx⟩

/-- *Restriction of scalars is a topological embedding over an algebraic extension.* For a tower of
fields $`\Omega / K / F` with {lean}`Ω` algebraic over {lean}`F`, the Krull topology of
$`\operatorname{Gal}(\Omega/K)` is induced by that of $`\operatorname{Gal}(\Omega/F)` along
{lean}`(AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F))`.

The algebraicity of $`\Omega/F` is needed: for $`F = \mathbb{Q}`, $`K = \mathbb{Q}(t)` and {lean}`Ω`
an algebraic closure of {lean}`K`, the finite subextensions of $`\Omega/\mathbb{Q}` lie in the
algebraic closure $`A` of $`\mathbb{Q}` in {lean}`Ω`. Every automorphism of {lean}`Ω` over $`A(t)`
lies in the subgroup of $`\operatorname{Gal}(\Omega/K)` fixing any of them, and some such
automorphism moves $`\sqrt{t}`, so the subgroup fixing $`\sqrt{t}`, open in
$`\operatorname{Gal}(\Omega/K)`, is not open for the topology induced from
$`\operatorname{Gal}(\Omega/\mathbb{Q})`. -/
theorem AlgEquiv.isEmbedding_restrictScalarsHom (F K Ω : Type*) [Field F] [Field K] [Field Ω]
    [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω] [Algebra.IsAlgebraic F Ω] :
    Topology.IsEmbedding (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)) := by
  refine ⟨IsTopologicalGroup.isInducing_iff_nhds_one.2 (le_antisymm
    ((continuous_restrictScalarsHom F K Ω).tendsto' 1 1 (map_one _)).le_comap fun s hs ↦ ?_),
    AlgEquiv.restrictScalarsHom_injective F⟩
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  have : FiniteDimensional K E := hE
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := F) (K := K) (F := E) (E := Ω)
    fun y ↦ Algebra.IsIntegral.isIntegral (R := F) (algebraMap E Ω y)
  refine Filter.mem_comap.2 ⟨_, hev, fun g hg ↦ hEs ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff E g).2 fun x hx ↦ ?_
  simpa using hg g
    (fun z ↦ by rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars]) ⟨x, hx⟩

/-- *Mathlib's {name}`IntermediateField.fixingSubgroupEquiv` is a homeomorphism.* For an algebraic
extension $`\Omega/F` and an intermediate field {lean}`E`, the subgroup of
$`\operatorname{Gal}(\Omega/F)` fixing {lean}`E` is isomorphic to $`\operatorname{Gal}(\Omega/E)` as
a topological group, for the subspace topology on the former and the Krull topology on the latter.
-/
def IntermediateField.fixingSubgroupContinuousMulEquiv {F Ω : Type*} [Field F] [Field Ω]
    [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (E : IntermediateField F Ω) :
    E.fixingSubgroup ≃ₜ* Gal(Ω/E) where
  toMulEquiv := E.fixingSubgroupEquiv
  continuous_toFun := (AlgEquiv.isEmbedding_restrictScalarsHom F E Ω).continuous_iff.2 <| by
    convert continuous_subtypeVal using 1
    exact funext E.restrictScalars_fixingSubgroupEquiv
  continuous_invFun := ((AlgEquiv.continuous_restrictScalarsHom F E Ω).subtype_mk
    E.restrictScalars_mem_fixingSubgroup).congr
    fun σ ↦ Subtype.ext (E.coe_fixingSubgroupEquiv_symm σ).symm

/-- {lean}`IntermediateField.fixingSubgroupContinuousMulEquiv E` is
{lean}`IntermediateField.fixingSubgroupEquiv E`. -/
@[simp]
theorem IntermediateField.coe_fixingSubgroupContinuousMulEquiv {F Ω : Type*} [Field F] [Field Ω]
    [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (E : IntermediateField F Ω) :
    ⇑E.fixingSubgroupContinuousMulEquiv = E.fixingSubgroupEquiv :=
  (rfl)

/-- The inverse of {lean}`IntermediateField.fixingSubgroupContinuousMulEquiv E` is the inverse of
{lean}`IntermediateField.fixingSubgroupEquiv E`. -/
@[simp]
theorem IntermediateField.coe_fixingSubgroupContinuousMulEquiv_symm {F Ω : Type*} [Field F]
    [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (E : IntermediateField F Ω) :
    ⇑E.fixingSubgroupContinuousMulEquiv.symm = E.fixingSubgroupEquiv.symm :=
  (rfl)

/-- *Galois groups of isomorphic extensions are isomorphic topological groups.* An isomorphism
{lean}`e : L ≃ₐ[K] L'` of field extensions of {lean}`K` conjugates $`\operatorname{Gal}(L/K)` onto
$`\operatorname{Gal}(L'/K)`, $`\sigma \mapsto e \circ \sigma \circ e^{-1}`, and this is a
homeomorphism for the Krull topologies ({name}`AlgEquiv.continuous_autCongr`). It is
{name}`AlgEquiv.autCongr` with its continuity recorded. -/
def AlgEquiv.autCongrContinuousMulEquiv {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') : Gal(L/K) ≃ₜ* Gal(L'/K) where
  toMulEquiv := e.autCongr
  continuous_toFun := e.continuous_autCongr
  continuous_invFun := e.symm.continuous_autCongr

/-- {lean}`e.autCongrContinuousMulEquiv` sends {lean}`σ` to its conjugate {lean}`e.autCongr σ`. -/
@[simp]
theorem AlgEquiv.autCongrContinuousMulEquiv_apply {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') (σ : Gal(L/K)) : e.autCongrContinuousMulEquiv σ = e.autCongr σ :=
  (rfl)

/-- The inverse of conjugation by {lean}`e` is conjugation by $`e^{-1}`. -/
@[simp]
theorem AlgEquiv.autCongrContinuousMulEquiv_symm {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') : e.autCongrContinuousMulEquiv.symm = e.symm.autCongrContinuousMulEquiv :=
  (rfl)

namespace TauCeti

/-- *{lean}`L` is a discrete $`\operatorname{Gal}(L/K)`-module for an algebraic extension $`L/K`*:
every element of {lean}`L` is integral over {lean}`K`, so its stabilizer is open for the Krull
topology. -/
instance continuousSMul_forcedDiscrete [Algebra.IsIntegral K L] :
    ContinuousSMul Gal(L/K) (ForcedDiscrete L) :=
  (ForcedDiscrete.continuousSMul_iff L).2 stabilizer_isOpen_of_isIntegral

end TauCeti
