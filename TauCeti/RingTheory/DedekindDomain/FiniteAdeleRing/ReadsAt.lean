/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import TauCeti.MeasureTheory.Group.MapRestrict
import TauCeti.MeasureTheory.Integral.AddChar
import scripts.DocRoles

set_option doc.verso true

/-!
# Ring maps reading a set of places: the induced character and Haar measure

Let $`\mathbb{A}_f` be the finite adeles of a Dedekind domain, {forward_lean}`Ô` its integral finite
adeles, and $`e_A` the indicator of a set $`A` of finite places. Let $`O` be a subring of a
topological ring $`F`, such as the integers of a finite product of non-archimedean local fields. A
ring homomorphism $`\pi : \mathbb{A}_f \to F` *reads $`A`* ({forward}`TauCeti.ReadsAt`) if
$`\pi x \in O` exactly when $`e_A x \in \hat{O}`, and $`\pi` is continuous with a continuous
additive section $`\sigma` such that $`\sigma(\pi(x)) = e_A x`. The model case is the projection
onto the completions at a finite set $`A`, with extension by zero as section.

Let $`\psi_0` be a character of $`\mathbb{A}_f` for which {forward_lean}`Ô` is self-dual, such as
the character
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data")}`TauCeti.WeilData.selfDualAddChar`
of a CM field. The character $`\psi_F = \psi_0 \circ \sigma` of $`F`
({forward}`TauCeti.ReadsAt.addChar`) satisfies $`\psi_F(\pi(z)) = \psi_0(e_A z)` and has conductor
$`O`: $`\psi_F(t s) = 1` for all $`s \in O` exactly when $`t \in O`. Hence
$`\int_O \psi_F(t w) \, d\mu(w)` is $`1` for $`t \in O` and $`0` otherwise, for any left invariant
measure $`\mu` on $`F` with $`\mu O = 1`.

Reading through $`\pi` transports the analysis on $`F` to the finite adeles. The ring $`F` is
commutative, the subring $`O` is open, and compact when every local integer ring is, $`F` is a
topological ring, and $`F` is second countable when $`\mathbb{A}_f` is. A locally constant function
$`\Phi` with compact support on $`F^{\iota}` gives the function $`x \mapsto \Phi (\pi \circ x)`,
Schwartz–Bruhat above $`A`. When the Dedekind domain has countably many maximal ideals, all with
finite residue fields, and $`p` is finite, applying $`\pi` coordinatewise carries the Haar measure
on $`\mathbb{A}_f^p` giving $`\hat{O}^p` mass one, restricted to the vectors integral at every place
outside $`A`, to the product $`\mu^p` of any left invariant measure $`\mu` on $`F` with
$`\mu O = 1`. So integrals over that box of functions read through $`\pi` are integrals over $`F^p`.

## Main definitions

* {forward}`TauCeti.ReadsAt` of $`O`, $`A` and $`\pi`: $`\pi` reads the components at $`A`.
* {forward}`TauCeti.ReadsAt.lift`: the additive section $`\sigma` with $`\sigma(\pi(x)) = e_A x`.
* {forward}`TauCeti.ReadsAt.addChar`: the character $`\psi_F = \psi_0 \circ \sigma` of $`F`.

## Main results

* {forward}`TauCeti.ReadsAt.addChar_apply_map`: $`\psi_F(\pi(z)) = \psi_0(e_A z)`.
* {forward}`TauCeti.ReadsAt.map_mem_of_mem`: $`\pi` maps {forward_lean}`Ô` into $`O`.
* {forward}`TauCeti.ReadsAt.forall_addChar_mul_eq_one_iff`: if {forward_lean}`Ô` is self-dual for
  $`\psi_0`, then $`\psi_F` has conductor $`O`.
* {forward}`TauCeti.ReadsAt.commute`: $`F` is commutative.
* {forward}`TauCeti.ReadsAt.isOpen`: $`O` is open in $`F`.
* {forward}`TauCeti.ReadsAt.isCompact`: $`O` is compact if every local integer ring is.
* {forward}`TauCeti.ReadsAt.isTopologicalRing`: $`F` is a topological ring.
* {forward}`TauCeti.ReadsAt.isEmbedding_lift`: the section $`\sigma` embeds $`F` into
  $`\mathbb{A}_f`.
* {forward}`TauCeti.ReadsAt.isTopologicalAddGroup`: $`F` is a topological additive group.
* {forward}`TauCeti.ReadsAt.secondCountableTopology`: if $`\mathbb{A}_f` is second countable, so is
  $`F`.
* {forward}`TauCeti.ReadsAt.sigmaFinite`: if $`F` is second countable and translations of $`F` are
  measurable, a left invariant measure $`\mu` on $`F` with $`\mu O < \infty` is σ-finite.
* {forward}`TauCeti.ReadsAt.isSchwartzBruhatAbove_comp`: $`x \mapsto \Phi (\pi \circ x)` is
  Schwartz–Bruhat above $`A`.
* {forward}`TauCeti.ReadsAt.measurePreserving_comp`: if the Dedekind domain has countably many
  maximal ideals, all with finite residue fields, and $`p` is finite, then $`\pi` carries the Haar
  measure on the box of $`\mathbb{A}_f^p` integral outside $`A` to the product of a left invariant
  measure $`\mu` on $`F` with $`\mu O = 1`.
* {forward}`TauCeti.ReadsAt.setIntegral_addChar_mul`: orthogonality of characters on $`O`: if
  {forward_lean}`Ô` is self-dual for $`\psi_0` and $`\mu` is a left invariant measure on $`F` with
  $`\mu O = 1`, then $`\int_O \psi_F(t w) \, d\mu(w)` is $`1` if $`t \in O` and $`0` otherwise.
* {forward}`TauCeti.readsAt_restrictAway`: forgetting the places of a finite set $`S` reads $`S^c`;
  the away character
  {name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.FourierAway")}`TauCeti.GlobalNumberFields.shiftedFiniteAdeleAddCharAway`
  is its {forward (full := TauCeti.ReadsAt.addChar)}`addChar`.
* {forward}`TauCeti.readsAt_restrictAt`: the restriction $`\mathbb{A}_f \to \prod_{v \in S} K_v` to
  a finite set $`S` reads $`S`, with the integers $`\prod_{v \in S} \mathcal{O}_v` and extension by
  zero as section.

## Attribution

{forward}`TauCeti.ReadsAt` is adapted from New.Exchange.ReadsAt in
src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean, and {forward}`TauCeti.ReadsAt.lift`,
{forward}`TauCeti.ReadsAt.addChar` and their lemmas from New.Exchange.ReadsAt.lift,
New.Exchange.ReadsAt.ψ and their lemmas in src/Lib/Weil/MixedModel/Slices.lean of grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead1, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here the Dedekind domain, the subring $`O` and the self-dual character $`\psi_0` are arbitrary, and
$`A` need not be disjoint from its conjugate. {forward}`TauCeti.ReadsAt.isSchwartzBruhatAbove_comp`
and {forward}`TauCeti.ReadsAt.measurePreserving_comp` are adapted from
New.Exchange.ReadsAt.isSchwartzBruhat in src/Lib/Weil/DualPair/ThetaIntegrals.lean and
New.Exchange.ReadsAt.measurePreserving\_comp in src/Lib/Weil/MixedModel/Slices.lean, and
{forward}`TauCeti.ReadsAt.setIntegral_addChar_mul` from the source's orthogonality lemma for the
character New.Exchange.ReadsAt.ψ in the same file, of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean); here the measure on $`F` is any left invariant measure giving
$`O` mass one, and $`\Phi` is a function on vectors. {forward}`TauCeti.readsAt_restrictAt` is
adapted from New.Exchange.SplitTameChar.readsAt in
src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean of the same repository and commit; there
$`S` is the set of ramified places of a split tame character, and the map and its section are
New.evalPlaces and New.adeleOfLocal.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K F : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring F] [TopologicalSpace F]

/-- A ring homomorphism $`\pi : \mathbb{A}_f \to F` *reads the components at* a set {lean}`A` of
finite places: $`\pi x \in O` exactly when $`e_A x` is integral, and {lean}`π` is continuous with a
continuous additive section $`\sigma` such that $`\sigma(\pi(x)) = e_A x`, where $`e_A` is the
indicator of {lean}`A`. -/
structure ReadsAt (O : Subring F) (A : Set (HeightOneSpectrum R))
    (π : FiniteAdeleRing R K →+* F) : Prop where
  /-- {lean}`π x ∈ O` exactly when $`e_A x` is integral. -/
  mem_iff (x : FiniteAdeleRing R K) : π x ∈ O ↔ indicatorOne A * x ∈ integralAdeles R K
  /-- {lean}`π` is continuous. -/
  continuous : Continuous π
  /-- {lean}`π` has a continuous additive section $`\sigma` with $`\sigma(\pi(x)) = e_A x`. -/
  exists_section : ∃ σ : F →+ FiniteAdeleRing R K,
    Continuous σ ∧ (∀ y, π (σ y) = y) ∧ ∀ x, σ (π x) = indicatorOne A * x

namespace ReadsAt

variable {O : Subring F} {A : Set (HeightOneSpectrum R)} {π : FiniteAdeleRing R K →+* F}
  (h : ReadsAt O A π) {M : Type*} [Monoid M] (ψ₀ : AddChar (FiniteAdeleRing R K) M)

/-- The additive section $`\sigma` of {lean}`π` with $`\sigma(\pi(x)) = e_A x`. It is unique, since
{lean}`π` is surjective. -/
noncomputable def lift : F →+ FiniteAdeleRing R K := h.exists_section.choose

theorem continuous_lift : Continuous h.lift := h.exists_section.choose_spec.1

@[simp]
theorem apply_lift (y : F) : π (h.lift y) = y := h.exists_section.choose_spec.2.1 y

@[simp]
theorem lift_apply_map (x : FiniteAdeleRing R K) : h.lift (π x) = indicatorOne A * x :=
  h.exists_section.choose_spec.2.2 x

include h in
/-- A map reading a set of places is surjective, since it has a section. -/
theorem surjective : Function.Surjective π := fun y ↦ ⟨h.lift y, h.apply_lift y⟩

include h in
/-- {lean}`F` is commutative, being the image of the commutative ring $`\mathbb{A}_f` under
{lean}`π`. -/
theorem commute (a b : F) : Commute a b := by
  obtain ⟨x, rfl⟩ := h.surjective a
  obtain ⟨y, rfl⟩ := h.surjective b
  exact (Commute.all x y).map π

/-- The section {lean}`σ` of {lean}`π` with $`\sigma(\pi(x)) = e_A x` is unique. -/
theorem eq_lift (σ : F →+ FiniteAdeleRing R K) (hσ : ∀ x, σ (π x) = indicatorOne A * x) :
    σ = h.lift :=
  AddMonoidHom.ext fun y ↦ by obtain ⟨x, rfl⟩ := h.surjective y; rw [hσ, lift_apply_map]

/-- The character $`\psi_F = \psi_0 \circ \sigma` of {lean}`F`, where $`\sigma` = {lean}`h.lift` is
the section of {lean}`π`. -/
noncomputable def addChar : AddChar F M := ψ₀.compAddMonoidHom h.lift

/-- The defining formula $`\psi_F(y) = \psi_0(\sigma(y))`. -/
@[simp] theorem addChar_apply (y : F) : h.addChar ψ₀ y = ψ₀ (h.lift y) := (rfl)

/-- $`\psi_F = \psi_0 \circ \sigma` for any additive section {lean}`σ` with
$`\sigma(\pi(x)) = e_A x`. -/
theorem compAddMonoidHom_eq_addChar (σ : F →+ FiniteAdeleRing R K)
    (hσ : ∀ x, σ (π x) = indicatorOne A * x) : ψ₀.compAddMonoidHom σ = h.addChar ψ₀ := by
  rw [h.eq_lift σ hσ, addChar]

/-- $`\psi_F(\pi(z)) = \psi_0(e_A z)`. -/
theorem addChar_apply_map (z : FiniteAdeleRing R K) :
    h.addChar ψ₀ (π z) = ψ₀ (indicatorOne A * z) := by
  rw [addChar_apply, lift_apply_map]

/-- $`\psi_F` is continuous if {lean}`ψ₀` is. -/
theorem continuous_addChar [TopologicalSpace M] (hψ₀ : Continuous ψ₀) :
    Continuous (h.addChar ψ₀) :=
  hψ₀.comp h.continuous_lift

include h in
/-- {lean}`π` maps integral finite adeles into {lean}`O`. -/
theorem map_mem_of_mem {x : FiniteAdeleRing R K} (hx : x ∈ integralAdeles R K) : π x ∈ O :=
  (h.mem_iff x).2 (mul_mem (indicatorOne_mem_integralAdeles A) hx)

/-- *$`\psi_F` has conductor {lean}`O`*: if {forward_lean}`Ô` is self-dual for {lean}`ψ₀`, then
$`\psi_F(t s) = 1` for every $`s \in O` exactly when $`t \in O`. -/
theorem forall_addChar_mul_eq_one_iff
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles R K, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles R K) (t : F) :
    (∀ s ∈ O, h.addChar ψ₀ (t * s) = 1) ↔ t ∈ O := by
  obtain ⟨x, rfl⟩ := h.surjective t
  rw [h.mem_iff, ← hψ₀]
  refine ⟨fun h_triv u hu ↦ ?_, fun h_triv s hs ↦ ?_⟩
  · simpa [← map_mul, h.addChar_apply_map, mul_assoc] using h_triv (π u) (h.map_mem_of_mem hu)
  · obtain ⟨u, rfl⟩ := h.surjective s
    rw [← map_mul, h.addChar_apply_map, ← (isIdempotentElem_indicatorOne A).eq,
      mul_mul_mul_comm]
    exact h_triv _ ((h.mem_iff u).1 hs)

include h in
/-- The subring {lean}`O` read by {lean}`π` is open: it is the preimage of the open set
{forward_lean}`Ô` under the continuous map $`y \mapsto e_A \sigma(y)`. -/
theorem isOpen : IsOpen (O : Set F) := by
  have h_pre : (O : Set F) = (fun y ↦ indicatorOne A * h.lift y) ⁻¹' integralAdeles R K := by
    ext y
    simp [← h.mem_iff, h.apply_lift]
  rw [h_pre]
  exact (isOpen_integralAdeles R K).preimage (continuous_const.mul h.continuous_lift)

include h in
/-- Applying the section $`\sigma` to the coordinates of $`\pi \circ x` gives the projection
$`e_A x` of {lean}`x` onto {lean}`A`. -/
theorem lift_comp_comp {ι : Type*} (x : ι → FiniteAdeleRing R K) :
    h.lift ∘ (π ∘ x) = projectPlaces A x :=
  funext fun i ↦ by simp [h.lift_apply_map, projectPlaces_eq_smul]

include h in
/-- Applying {lean}`π` to the coordinates of the projection onto {lean}`A` of a vector {lean}`x`
gives the same as applying it to the coordinates of {lean}`x`. -/
theorem comp_projectPlaces {ι : Type*} (x : ι → FiniteAdeleRing R K) :
    π ∘ projectPlaces A x = π ∘ x := by
  rw [← h.lift_comp_comp]
  exact funext fun i ↦ h.apply_lift (π (x i))

include h in
/-- *Functions read through {lean}`π` are Schwartz–Bruhat above {lean}`A`.* If {lean}`Φ` on
$`F^{\iota}` is locally constant with compact support, then $`x \mapsto \Phi (\pi \circ x)` on
$`\mathbb{A}_f^{\iota}` is Schwartz–Bruhat above {lean}`A`. -/
theorem isSchwartzBruhatAbove_comp {ι : Type*} {Φ : (ι → F) → ℂ} (hΦ : IsLocallyConstant Φ)
    (hΦ_supp : HasCompactSupport Φ) :
    IsSchwartzBruhatAbove A fun x : ι → FiniteAdeleRing R K ↦ Φ (π ∘ x) := by
  -- The projected support lies in the image of `tsupport Φ` under the section, coordinatewise.
  refine isSchwartzBruhatAbove_iff.2 ⟨hΦ.comp_continuous (Pi.continuous_postcomp h.continuous),
    fun x ↦ by rw [h.comp_projectPlaces], (fun y ↦ h.lift ∘ y) '' tsupport Φ,
    hΦ_supp.isCompact.image (Pi.continuous_postcomp h.continuous_lift), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨π ∘ x, subset_tsupport _ hx, h.lift_comp_comp x⟩

/-- The section $`\sigma` embeds {lean}`F` into $`\mathbb{A}_f`: it is continuous, with continuous
left inverse {lean}`π`. -/
theorem isEmbedding_lift : Topology.IsEmbedding h.lift :=
  Function.LeftInverse.isEmbedding h.apply_lift h.continuous h.continuous_lift

include h in
/-- If $`\mathbb{A}_f` is second countable, so is {lean}`F`: the section $`\sigma` embeds {lean}`F`
into $`\mathbb{A}_f`. -/
theorem secondCountableTopology [SecondCountableTopology (FiniteAdeleRing R K)] :
    SecondCountableTopology F :=
  h.isEmbedding_lift.isInducing.secondCountableTopology

include h in
/-- Addition and negation on {lean}`F` are continuous: the additive section $`\sigma` embeds
{lean}`F` into the topological additive group $`\mathbb{A}_f`. -/
theorem isTopologicalAddGroup : IsTopologicalAddGroup F :=
  h.isEmbedding_lift.isInducing.isTopologicalAddGroup h.lift

include h in
/-- {lean}`F` is a topological ring: $`x(y) = \pi(\sigma(x) \cdot \sigma(y))` for the continuous
section $`\sigma`. -/
theorem isTopologicalRing : IsTopologicalRing F :=
  have := h.isTopologicalAddGroup
  have : ContinuousMul F := ⟨by
    have h_mul : (fun q : F × F ↦ q.1 * q.2) = fun q ↦ π (h.lift q.1 * h.lift q.2) := by
      ext q
      rw [map_mul, h.apply_lift, h.apply_lift]
    rw [h_mul]
    exact h.continuous.comp
      ((h.continuous_lift.comp continuous_fst).mul (h.continuous_lift.comp continuous_snd))⟩
  { }

include h in
/-- If every local integer ring is compact, then $`O = \pi(\hat{O})` is compact. -/
theorem isCompact [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    IsCompact (O : Set F) := by
  have h_image : π '' integralAdeles R K = O := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦ h.map_mem_of_mem hx) ?_
    intro y hy
    obtain ⟨x, rfl⟩ := h.surjective y
    exact ⟨indicatorOne A * x, (h.mem_iff x).1 hy, by rw [← h.lift_apply_map, h.apply_lift]⟩
  rw [← h_image]
  exact isCompact_integralAdeles.image h.continuous

open MeasureTheory in
include h in
/-- If {lean}`F` is second countable and its translations are measurable, a left invariant measure
{lean}`μ` on {lean}`F` with {lean}`μ O` finite is σ-finite: it is locally finite, the translates of
the open set {lean}`O` having finite mass. -/
theorem sigmaFinite [SecondCountableTopology F] [MeasurableSpace F] [MeasurableConstVAdd F F]
    (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O ≠ ⊤) : SigmaFinite μ := by
  have := h.isTopologicalAddGroup
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_vaddInvariant F h.isOpen
    ⟨0, O.zero_mem⟩ hμ
  infer_instance

open MeasureTheory in
include h in
/-- *{lean}`π` carries Haar measure to Haar measure.* Let the Dedekind domain have countably many
maximal ideals, all with finite residue fields, let {lean}`p` be finite and let {lean}`μ` be a left
invariant measure on the Borel space {lean}`F` with {lean}`μ O = 1`. Applying {lean}`π`
coordinatewise carries the Haar measure on $`\mathbb{A}_f^p` giving $`\hat{O}^p` mass one,
restricted to the vectors integral at every place outside {lean}`A`, to the product measure $`\mu^p`
on $`F^p`. -/
theorem measurePreserving_comp [Countable (HeightOneSpectrum R)]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] [MeasurableSpace F] [BorelSpace F]
    {p : Type*} [Fintype p] (μ : Measure F) [μ.IsAddLeftInvariant]
    (hμ : μ O = 1) :
    MeasurePreserving (fun b : p → FiniteAdeleRing R K ↦ π ∘ b)
      ((finiteVectorMeasure R K p).restrict
        (integralBox (K := K) (ι := p) Aᶜ : Set (p → FiniteAdeleRing R K)))
      (Measure.pi fun _ : p ↦ μ) := by
  -- Addition and negation on `F` are measurable, and `μ` is σ-finite.
  have := h.secondCountableTopology
  have := h.isTopologicalAddGroup
  have := h.sigmaFinite μ (by rw [hμ]; exact ENNReal.one_ne_top)
  have hπ_meas : Measurable π := h.continuous.measurable
  have h_meas : Measurable fun b : p → FiniteAdeleRing R K ↦ π ∘ b :=
    Measurable.of_eval fun i ↦ hπ_meas.comp (measurable_pi_apply i)
  refine ⟨h_meas, ?_⟩
  -- Translations by the lifts `e_A (σ ∘ z)` preserve the box, so
  -- `addMeasure_smul_map_restrict_eq_smul` applies; the preimage of `O ^ p` in
  -- the box is `Ô ^ p`, and both have mass one.
  have h_coe : ⇑(π.toAddMonoidHom.compLeft p) = fun b : p → FiniteAdeleRing R K ↦ π ∘ b :=
    funext fun b ↦ funext (AddMonoidHom.compLeft_apply π.toAddMonoidHom p b)
  have h_lift : (π.toAddMonoidHom.compLeft p).HasAddStableLifts
      (integralBox (K := K) (ι := p) Aᶜ : Set (p → FiniteAdeleRing R K)) := by
    refine AddMonoidHom.HasAddStableLifts.of_addSubgroup
      (integralBox (K := K) (ι := p) Aᶜ).toAddSubgroup fun z ↦ ⟨projectPlaces A (h.lift ∘ z),
        projectPlaces_mem_integralBox_compl (K := K) A (h.lift ∘ z), ?_⟩
    simp only [h_coe, h.comp_projectPlaces]
    exact funext fun i ↦ h.apply_lift (z i)
  have h_box : (π.toAddMonoidHom.compLeft p) ⁻¹' Set.univ.pi (fun _ ↦ (O : Set F)) =
      (integralBox (K := K) (ι := p) A : Set (p → FiniteAdeleRing R K)) := by
    ext b
    simp [mem_integralBox_iff, projectPlaces_eq_smul, h.mem_iff]
  have h_pre : (π.toAddMonoidHom.compLeft p) ⁻¹' Set.univ.pi (fun _ ↦ (O : Set F)) ∩
      (integralBox (K := K) (ι := p) Aᶜ : Set (p → FiniteAdeleRing R K)) =
        Set.univ.pi fun _ ↦ (integralAdeles R K : Set (FiniteAdeleRing R K)) := by
    rw [h_box, coe_integralBox_inter_coe_integralBox_compl, coe_piIntegralAdeles]
  have h_eq := Measure.addMeasure_smul_map_restrict_eq_smul
    (finiteVectorMeasure R K p) (Measure.pi fun _ : p ↦ μ) (by rw [h_coe]; exact h_meas) h_lift
    (MeasurableSet.univ_pi fun _ ↦ h.isOpen.measurableSet)
  rwa [h_pre, h_coe, finiteVectorMeasure_integral, Measure.pi_pi, Finset.prod_eq_one fun _ _ ↦ hμ,
    one_smul, one_smul] at h_eq

open MeasureTheory in
open scoped Classical in
/-- *Orthogonality of characters on {lean}`O`.* If {forward_lean}`Ô` is self-dual for {lean}`ψ₀`,
and {lean}`μ` is a left invariant measure on {lean}`F` with {lean}`μ O = 1`, then
$`\int_O \psi_F(t w) \, d\mu(w)` is $`1` if $`t \in O` and $`0` otherwise. -/
theorem setIntegral_addChar_mul [MeasurableSpace F] [OpensMeasurableSpace F] [MeasurableAdd F]
    (ψ₀ : AddChar (FiniteAdeleRing R K) Circle)
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles R K, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles R K)
    (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1) (t : F) :
    ∫ w in (O : Set F), (h.addChar ψ₀ (t * w) : ℂ) ∂μ = if t ∈ O then 1 else 0 := by
  have hO : MeasurableSet (O : Set F) := h.isOpen.measurableSet
  split_ifs with ht
  · -- The character is trivial on `t O`, so the integral is the mass of `O`.
    rw [setIntegral_congr_fun hO (g := fun _ ↦ (1 : ℂ)) fun w hw ↦ by
        rw [(h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ t).2 ht w hw, Circle.coe_one],
      setIntegral_const, measureReal_def, hμ, ENNReal.toReal_one, Complex.real_smul,
      Complex.ofReal_one, mul_one]
  · -- The character `w ↦ ψ_F(t w)` is nontrivial on `O`, so its integral over `O` vanishes.
    obtain ⟨s, hs, hψs⟩ : ∃ s ∈ O, h.addChar ψ₀ (t * s) ≠ 1 := by
      by_contra! h_all
      exact ht ((h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ t).1 h_all)
    simpa using AddChar.setIntegral_vadd_addSubgroup_eq_zero
      ((h.addChar ψ₀).compAddMonoidHom (AddMonoidHom.mulLeft t)) μ O.toAddSubgroup 0 hs hψs

end ReadsAt

end TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

/-- Extending by zero the restriction away from a finite set {lean}`S` multiplies by $`e_{S^c}`. -/
@[simp]
theorem awayEquiv_symm_zero_restrictAway (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS).symm (0, restrictAway K S x) = indicatorOne Sᶜ * x :=
  ext K fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

/-- Extending by zero the restriction away from {lean}`S` multiplies by $`e_{S^c}`. -/
theorem extendByZero_restrictAway (x : FiniteAdeleRing R K) :
    extendByZero hS (restrictAway K S x) = indicatorOne Sᶜ * x := by
  rw [extendByZero_apply, awayEquiv_symm_zero_restrictAway]

/-- Extending by zero the restriction to a finite set {lean}`S` multiplies by $`e_S`. -/
theorem extendByZeroAt_restrictAt (x : FiniteAdeleRing R K) :
    extendByZeroAt hS (restrictAt K S x) = indicatorOne S * x :=
  ext K fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

include hS in
/-- The restriction to the completions at a finite set {lean}`S` reads {lean}`S`, with the integers
$`\prod_{v \in S} \mathcal{O}_v` and extension by zero as section. -/
theorem readsAt_restrictAt : ReadsAt (piIntegers K S) S (restrictAt K S) where
  mem_iff x := by
    rw [mem_piIntegers, indicatorOne_mul_mem_integralAdeles_iff]
    simp
  continuous := continuous_restrictAt K S
  exists_section := ⟨(extendByZeroAt hS).toAddMonoidHom, continuous_extendByZeroAt hS,
    restrictAt_extendByZeroAt hS, extendByZeroAt_restrictAt hS⟩

include hS in
/-- Forgetting the places of a finite set {lean}`S` reads the places outside {lean}`S`, with
extension by zero as section. -/
theorem readsAt_restrictAway : ReadsAt Away.integers Sᶜ
    (FiniteAdeleRing.restrictAway K S : FiniteAdeleRing R K →+* Away R K S) where
  mem_iff x := by
    rw [RingHom.coe_coe, ← awayEquiv_symm_zero_restrictAway hS x,
      awayEquiv_symm_zero_mem_integralAdeles_iff]
  continuous := (FiniteAdeleRing.restrictAway K S).continuous
  exists_section := ⟨extendByZero hS, continuous_extendByZero hS,
    fun y ↦ by rw [RingHom.coe_coe, restrictAway_extendByZero],
    fun x ↦ by rw [RingHom.coe_coe, extendByZero_restrictAway]⟩

end TauCeti
