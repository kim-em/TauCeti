/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma.PositiveRoot
public import TauCeti.Algebra.Lie.HighestWeight.Verma.Uniqueness
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.Algebra.Lie.HighestWeight.Presentation
import TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice
import TauCeti.Algebra.Lie.ModuleHom
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Verma embeddings along the Bruhat order

Let $`lam` be a dominant integral weight, and write $`w \cdot lam = w(lam + \rho) - \rho` for the
dot action of the Weyl group. If $`u \le v` in the Bruhat order, the Verma module $`M(v \cdot lam)`
embeds in $`M(u \cdot lam)`. Along an edge $`v = s_{\beta} u` of the Bruhat graph, for a positive
root $`\beta`, the coroot of $`\beta` takes a natural number value on $`u \cdot lam + \rho`, and the
embedding is Verma's embedding of $`M(s_{\beta}\cdot mu)` in $`M(mu)` for $`mu = u \cdot lam`
({name}`TauCeti.exists_injective_vermaModuleHom_dotAction_ofIdx`).

For any weight $`lam`, {forward}`TauCeti.VermaModule.dotHom` chooses an embedding of
$`M(w \cdot lam)` in $`M(lam)` when there is one, and is zero otherwise, and
{forward}`TauCeti.VermaModule.dotTransition` chooses a map $`M(v \cdot lam) \to M(u \cdot lam)`
through which the chosen map of $`M(v \cdot lam)` factors through that of $`M(u \cdot lam)` when
there is one, and is zero otherwise. For $`lam` dominant integral and $`u \le v`, such a
factorisation exists, because nonzero homomorphisms between Verma modules are injective and unique
up to a scalar ({name}`TauCeti.VermaModule.exists_comp_eq_of_ne_zero`), and it is unique; these
transition maps are injective and compose along the Bruhat order. The differential of the
Bernstein–Gelfand–Gelfand complex has the transition maps, up to sign, as its components along the
edges of the Bruhat graph.

Along a simple root $`\alpha_i`, the chosen embedding of $`M(s_i \cdot lam)` has the same image as
the embedding {name}`TauCeti.simpleRootVermaHom`. So for $`lam` dominant integral, the kernel of
$`M(lam) \to L(lam)` is the sum of the images of the chosen embeddings of the $`M(s \cdot lam)` over
the simple reflections $`s`
({name}`TauCeti.ker_irreducibleQuotientMk_eq_iSup_range_simpleRootVermaHom`).

## Main definitions

* {forward}`TauCeti.VermaModule.dotHom`: a chosen embedding of $`M(w \cdot lam)` in $`M(lam)` if
  there is one, and zero otherwise.
* {forward}`TauCeti.VermaModule.dotTransition`: a chosen map $`M(v \cdot lam) \to M(u \cdot lam)`
  through which the chosen map of $`M(v \cdot lam)` factors through that of $`M(u \cdot lam)` if
  there is one, and zero otherwise.

## Main results

* {forward}`TauCeti.IsDominantIntegral.exists_injective_vermaModuleHom_of_bruhatLE`: *Verma
  embeddings along the Bruhat order*.
* {forward}`TauCeti.IsDominantIntegral.injective_dotHom` and
  {forward}`TauCeti.IsDominantIntegral.dotHom_comp_dotTransition`: for $`lam` dominant integral, the
  chosen maps are embeddings, and they factor through the transition maps.
* {forward}`TauCeti.IsDominantIntegral.dotTransition_comp_dotTransition` and
  {forward}`TauCeti.IsDominantIntegral.injective_dotTransition`: the transition maps compose, and
  are injective.
* {forward}`TauCeti.VermaModule.bijective_dotHom_one` and
  {forward}`TauCeti.VermaModule.dotHom_one_comp_dotTransition`: the chosen embedding of
  $`M(1 \cdot lam)` in $`M(lam)` is bijective, so every chosen map factors through it.
* {forward}`TauCeti.VermaModule.range_dotHom_ofIdx` and
  {forward}`TauCeti.IsDominantIntegral.ker_irreducibleQuotientMk_eq_iSup_range_dotHom`: the image of
  the chosen embedding along a simple root, and the kernel of $`M(lam) \to L(lam)`.

## References

* J. E. Humphreys, _Representations of Semisimple Lie Algebras in the BGG Category $`O`_, GSM 94,
  Theorem 4.2, Theorem 4.6 and §6.3.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H}

/-- *Verma embeddings along a step of the Bruhat order*: if {lean}`lam` is dominant integral and
$`u < v` is a step of the Bruhat order of the Weyl group, $`M(v \cdot lam)` embeds in
$`M(u \cdot lam)`. -/
theorem IsDominantIntegral.exists_injective_vermaModuleHom_of_bruhatStep
    (hlam : IsDominantIntegral b lam) {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatStep u v) :
    ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam), Function.Injective φ := by
  obtain ⟨β, hβ, hv, -⟩ := (RootPairing.bruhatStep_iff_exists_isPos _ b).mp h
  have hu : u = RootPairing.weylGroup.ofIdx _ β * v := by
    rw [hv, ← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]
  have hinv : β ∈ inversions (IsKilling.rootSystem H) b v⁻¹ :=
    (RootPairing.bruhatStep_ofIdx_mul_iff_mem_inversions _ b v hβ).mp (hu ▸ h)
  obtain ⟨n, hn⟩ := exists_coroot'_dotAction_add_weylVector_eq_of_dominantIntegral
    (isDominantIntegral_iff_forall_coroot'.mp hlam) hinv
  rw [← hu] at hn
  rw [hv, dotAction_mul]
  exact exists_injective_vermaModuleHom_dotAction_ofIdx (hlam.isIntegralWeight.dotAction u)
    (by rwa [mem_posRoots]) hn

/-- *Verma embeddings along the Bruhat order*: if {lean}`lam` is dominant integral and $`u \le v` in
the Bruhat order of the Weyl group, $`M(v \cdot lam)` embeds in $`M(u \cdot lam)`. -/
theorem IsDominantIntegral.exists_injective_vermaModuleHom_of_bruhatLE
    (hlam : IsDominantIntegral b lam) {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) :
    ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam), Function.Injective φ := by
  induction (CoxeterSystem.bruhatLE_iff_reflTransGen _).mp h with
  | refl => exact ⟨LieModuleHom.id, Function.injective_id⟩
  | tail _ hs ih =>
    obtain ⟨φ, hφ⟩ := ih (CoxeterSystem.bruhatLE_iff_reflTransGen _ |>.mpr ‹_›)
    obtain ⟨ψ, hψ⟩ := hlam.exists_injective_vermaModuleHom_of_bruhatStep hs
    exact ⟨φ.comp ψ, hφ.comp hψ⟩

namespace VermaModule

variable (b lam)

open scoped Classical in
/-- A chosen embedding of $`M(w \cdot lam)` in $`M(lam)` if there is one, and $`0` otherwise. When
{lean}`lam` is dominant integral there is one for every {lean}`w`
({forward}`TauCeti.IsDominantIntegral.injective_dotHom`). -/
noncomputable def dotHom (w : (IsKilling.rootSystem H).weylGroup) :
    VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆ VermaModule b lam :=
  if h : ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆
      VermaModule b lam, Function.Injective φ then h.choose else 0

open scoped Classical in
/-- A chosen map $`M(v \cdot lam) \to M(u \cdot lam)` through which the chosen map of
$`M(v \cdot lam)` to $`M(lam)` factors through that of $`M(u \cdot lam)` if there is such a
factorisation, and $`0` otherwise. When {lean}`lam` is dominant integral and $`u \le v` in the
Bruhat order, the factorisation exists and is unique, and these maps are injective and compose
({forward}`TauCeti.IsDominantIntegral.dotTransition_comp_dotTransition`). -/
noncomputable def dotTransition (u v : (IsKilling.rootSystem H).weylGroup) :
    VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam) :=
  if h : ∃ φ, (dotHom b lam u).comp φ = dotHom b lam v then h.choose else 0

variable {b lam}

/-- If $`M(w \cdot lam)` embeds in $`M(lam)`, the chosen map is injective. -/
theorem injective_dotHom_of_exists {w : (IsKilling.rootSystem H).weylGroup}
    (h : ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆
      VermaModule b lam, Function.Injective φ) :
    Function.Injective (dotHom b lam w) := by
  classical
  rw [dotHom, dite_eq_left h]
  exact h.choose_spec

/-- If $`M(w \cdot lam)` does not embed in $`M(lam)`, the chosen map is zero. -/
theorem dotHom_eq_zero_of_not_exists {w : (IsKilling.rootSystem H).weylGroup}
    (h : ¬∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆
      VermaModule b lam, Function.Injective φ) :
    dotHom b lam w = 0 := by
  classical
  rw [dotHom, dite_eq_right h]

/-- If the chosen map of $`M(v \cdot lam)` to $`M(lam)` factors through that of $`M(u \cdot lam)`,
the transition map is such a factorisation. -/
theorem dotHom_comp_dotTransition_of_exists {u v : (IsKilling.rootSystem H).weylGroup}
    (h : ∃ φ, (dotHom b lam u).comp φ = dotHom b lam v) :
    (dotHom b lam u).comp (dotTransition b lam u v) = dotHom b lam v := by
  classical
  rw [dotTransition, dite_eq_left h]
  exact h.choose_spec

/-- If the chosen map of $`M(v \cdot lam)` to $`M(lam)` does not factor through that of
$`M(u \cdot lam)`, the transition map is zero. -/
theorem dotTransition_eq_zero_of_not_exists {u v : (IsKilling.rootSystem H).weylGroup}
    (h : ¬∃ φ, (dotHom b lam u).comp φ = dotHom b lam v) :
    dotTransition b lam u v = 0 := by
  classical
  rw [dotTransition, dite_eq_right h]

variable (b lam)

/-- The chosen map of $`M(1 \cdot lam)` to $`M(lam)` is injective: as $`1 \cdot lam = lam`, the
generator of $`M(lam)` is a highest weight vector of weight $`1 \cdot lam`. -/
theorem injective_dotHom_one : Function.Injective (dotHom b lam 1) := by
  have hv : IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b 1 lam)
      (vermaGenerator b lam) := by
    rw [dotAction_one]
    exact isHighestWeightVector_vermaGenerator b lam
  exact injective_dotHom_of_exists ⟨_, hv.injective_lift⟩

/-- The chosen embedding of $`M(1 \cdot lam)` in $`M(lam)` sends the generator to a nonzero multiple
of the generator. -/
theorem exists_dotHom_one_vermaGenerator_eq_smul :
    ∃ c : K, c ≠ 0 ∧ dotHom b lam 1 (vermaGenerator b _) = c • vermaGenerator b lam := by
  -- The image of the generator is a highest weight vector of weight `1·lam = lam`.
  have hv : IsHighestWeightVector b lam (dotHom b lam 1 (vermaGenerator b _)) := by
    convert (isHighestWeightVector_vermaGenerator b _).map (dotHom b lam 1)
      ((map_ne_zero_iff _ (injective_dotHom_one b lam)).mpr (vermaGenerator_ne_zero b _))
      using 1
    exact (dotAction_one _ b lam).symm
  exact exists_eq_smul_of_isHighestWeightVector (isHighestWeightVector_vermaGenerator b lam) hv

/-- The chosen embedding of $`M(1 \cdot lam)` in $`M(lam)` is bijective. -/
theorem bijective_dotHom_one : Function.Bijective (dotHom b lam 1) := by
  refine ⟨injective_dotHom_one b lam,
    (LieModuleHom.range_eq_top _).mp (top_le_iff.mp ?_)⟩
  obtain ⟨c, hc, hgen⟩ := exists_dotHom_one_vermaGenerator_eq_smul b lam
  rw [← UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top (vermaIdeal b lam),
    LieSubmodule.lieSpan_le, Set.singleton_subset_iff]
  exact ⟨c⁻¹ • vermaGenerator b _, by rw [map_smul, hgen, inv_smul_smul₀ hc]⟩

/-- The chosen map of $`M(v \cdot lam)` to $`M(lam)` factors through the chosen embedding of
$`M(1 \cdot lam)` by the transition map: it is the bijection $`M(1 \cdot lam) \to M(lam)` composed
with its inverse. -/
theorem dotHom_one_comp_dotTransition (v : (IsKilling.rootSystem H).weylGroup) :
    (dotHom b lam 1).comp (dotTransition b lam 1 v) = dotHom b lam v := by
  let e := LieModuleEquiv.ofBijective _ (bijective_dotHom_one b lam)
  refine dotHom_comp_dotTransition_of_exists
    ⟨(e.symm : VermaModule b lam →ₗ⁅K,L⁆ _).comp (dotHom b lam v), LieModuleHom.ext fun x ↦ ?_⟩
  rw [LieModuleHom.comp_apply, LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom,
    ← LieModuleEquiv.ofBijective_apply _ (bijective_dotHom_one b lam)]
  exact e.apply_symm_apply _

/-- The pointwise form of {name}`TauCeti.VermaModule.dotHom_one_comp_dotTransition`. -/
@[simp]
theorem dotHom_one_dotTransition_apply (v : (IsKilling.rootSystem H).weylGroup)
    (x : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam)) :
    dotHom b lam 1 (dotTransition b lam 1 v x) = dotHom b lam v x :=
  DFunLike.congr_fun (dotHom_one_comp_dotTransition b lam v) x

variable {b lam}

/-- Along a simple root $`\alpha_i` on whose coroot {lean}`lam` takes a natural number value, the
chosen map of $`M(s_i \cdot lam)` to $`M(lam)` is a nonzero multiple of the embedding
{name}`TauCeti.simpleRootVermaHom` built from any nonzero {lean}`f`. -/
theorem exists_dotHom_ofIdx_eq_smul {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {f : L}
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hf0 : f ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ dotHom b lam (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) =
      c • simpleRootVermaHom hi hn f hf := by
  have hφ := injective_simpleRootVermaHom hi hn f hf hf0
  have hd := injective_dotHom_of_exists ⟨_, hφ⟩
  -- Both maps are injective, so they are nonzero.
  have hφ0 : simpleRootVermaHom hi hn f hf ≠ 0 := LieModuleHom.ne_zero_of_injective hφ
  have hd0 : dotHom b lam (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) ≠ 0 :=
    LieModuleHom.ne_zero_of_injective hd
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ne_zero hφ0 (dotHom b lam _)
  exact ⟨c, fun hc0 ↦ hd0 (by rw [hc, hc0, zero_smul]), hc⟩

/-- Along a simple root $`\alpha_i` on whose coroot {lean}`lam` takes a natural number value, the
chosen embedding of $`M(s_i \cdot lam)` in $`M(lam)` has the same image as the embedding
{name}`TauCeti.simpleRootVermaHom` built from any nonzero {lean}`f`. -/
theorem range_dotHom_ofIdx {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {f : L}
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hf0 : f ≠ 0) :
    (dotHom b lam (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i)).range =
      (simpleRootVermaHom hi hn f hf).range := by
  obtain ⟨c, hc0, hc⟩ := exists_dotHom_ofIdx_eq_smul hi hn hf hf0
  refine le_antisymm ?_ ?_ <;> intro _ hm <;> obtain ⟨x, rfl⟩ := (LieModuleHom.mem_range _ _).mp hm
  · exact (LieModuleHom.mem_range _ _).mpr ⟨c • x, by rw [map_smul, hc, smul_apply]⟩
  · exact (LieModuleHom.mem_range _ _).mpr
      ⟨c⁻¹ • x, by rw [hc, smul_apply, map_smul, smul_inv_smul₀ hc0]⟩

end VermaModule

open VermaModule

namespace IsDominantIntegral

variable (hlam : IsDominantIntegral b lam)
include hlam

/-- For {lean}`lam` dominant integral, the chosen map of $`M(w \cdot lam)` to $`M(lam)` is
injective. -/
theorem injective_dotHom (w : (IsKilling.rootSystem H).weylGroup) :
    Function.Injective (dotHom b lam w) := by
  obtain ⟨φ, hφ⟩ :=
    hlam.exists_injective_vermaModuleHom_of_bruhatLE (CoxeterSystem.one_bruhatLE _ w)
  exact injective_dotHom_of_exists ⟨(dotHom b lam 1).comp φ, (injective_dotHom_one b lam).comp hφ⟩

/-- For {lean}`lam` dominant integral and $`u \le v` in the Bruhat order, the embedding of
$`M(v \cdot lam)` in $`M(lam)` is that of $`M(u \cdot lam)` composed with the transition map. -/
theorem dotHom_comp_dotTransition {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) :
    (dotHom b lam u).comp (dotTransition b lam u v) = dotHom b lam v := by
  obtain ⟨ψ, hψ⟩ := hlam.exists_injective_vermaModuleHom_of_bruhatLE h
  -- Both maps are injective, so they are nonzero.
  have hψ0 : ψ ≠ 0 := LieModuleHom.ne_zero_of_injective hψ
  have hu0 : dotHom b lam u ≠ 0 := LieModuleHom.ne_zero_of_injective (hlam.injective_dotHom u)
  exact dotHom_comp_dotTransition_of_exists (exists_comp_eq_of_ne_zero hψ0 hu0 _)

/-- For {lean}`lam` dominant integral and $`u \le v` in the Bruhat order, the embedding of
$`M(u \cdot lam)` in $`M(lam)` takes the image of {lean}`x` under the transition map to the image of
{lean}`x` under the embedding of $`M(v \cdot lam)`. -/
theorem dotHom_dotTransition_apply {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) (x) :
    dotHom b lam u (dotTransition b lam u v x) = dotHom b lam v x :=
  DFunLike.congr_fun (hlam.dotHom_comp_dotTransition h) x

/-- *The transition maps compose*: for {lean}`lam` dominant integral and $`u \le v \le w` in the
Bruhat order, the transition $`M(w \cdot lam) \to M(u \cdot lam)` is the composite of those through
$`M(v \cdot lam)`. -/
theorem dotTransition_comp_dotTransition {u v w : (IsKilling.rootSystem H).weylGroup}
    (huv : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v)
    (hvw : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE v w) :
    (dotTransition b lam u v).comp (dotTransition b lam v w) = dotTransition b lam u w :=
  LieModuleHom.ext fun x ↦ hlam.injective_dotHom u <| by
    rw [LieModuleHom.comp_apply, hlam.dotHom_dotTransition_apply huv,
      hlam.dotHom_dotTransition_apply hvw, hlam.dotHom_dotTransition_apply (huv.trans hvw)]

/-- For {lean}`lam` dominant integral and $`u \le v` in the Bruhat order, the transition map
$`M(v \cdot lam) \to M(u \cdot lam)` is injective. -/
theorem injective_dotTransition {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) :
    Function.Injective (dotTransition b lam u v) := by
  have hv := hlam.injective_dotHom v
  rw [← hlam.dotHom_comp_dotTransition h, LieModuleHom.coe_comp] at hv
  exact hv.of_comp

/-- For {lean}`lam` dominant integral, the transition map from $`M(u \cdot lam)` to itself is the
identity.
-/
@[simp]
theorem dotTransition_self (u : (IsKilling.rootSystem H).weylGroup) :
    dotTransition b lam u u = LieModuleHom.id :=
  LieModuleHom.ext fun x ↦ hlam.injective_dotHom u <|
    hlam.dotHom_dotTransition_apply (CoxeterSystem.bruhatLE_refl _ u) x

/-- For {lean}`lam` dominant integral, the kernel of $`M(lam) \to L(lam)` is the sum of the images
of the chosen embeddings of the $`M(s \cdot lam)` in $`M(lam)`, over the simple reflections $`s`:
along a simple root they have the images of the embeddings {name}`TauCeti.simpleRootVermaHom`
({name}`TauCeti.ker_irreducibleQuotientMk_eq_iSup_range_simpleRootVermaHom`). -/
theorem ker_irreducibleQuotientMk_eq_iSup_range_dotHom :
    (irreducibleQuotientMk b lam).ker =
      ⨆ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = 1},
        (dotHom b lam w).range := by
  classical
  have hn : ∀ i ∈ b.support, ∃ n : ℕ, lam ((IsKilling.rootSystem H).coroot i) = n :=
    fun i hi ↦ hlam.exists_nat_apply_coroot (support_subset_posRoots _ b hi)
  choose! n hn using hn
  have hf : ∀ i ∈ b.support,
      ∃ f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K), f ≠ 0 :=
    fun i _ ↦ (-(i : Weight K H L)).exists_ne_zero
  choose! f hf hf0 using hf
  rw [ker_irreducibleQuotientMk_eq_iSup_range_simpleRootVermaHom hn hf hf0]
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (iSup_le fun w ↦ ?_)
  · rw [← range_dotHom_ofIdx hi (hn i hi) (hf i hi) (hf0 i hi)]
    exact le_iSup_of_le ⟨_, length_weylCoxeterSystem_ofIdx _ b hi⟩ le_rfl
  · obtain ⟨w, hw⟩ := w
    obtain ⟨⟨i, hi⟩, hwi⟩ := (CoxeterSystem.length_eq_one_iff _).mp hw
    rw [weylCoxeterSystem_simple] at hwi
    subst hwi
    exact le_iSup₂_of_le i hi (range_dotHom_ofIdx hi (hn i hi) (hf i hi) (hf0 i hi)).le

end IsDominantIntegral

end TauCeti
