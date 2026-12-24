/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Euclidean
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Kernel
public import TauCeti.Topology.FilledHull
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ham}_c = \operatorname{Symp}_{c,0}` when $`H^1_c(M) = 0`

Let $`\sigma` be a closed two-form on a connected boundaryless finite-dimensional manifold $`M`,
compact or not, for instance a symplectic form. The compactly supported endpoint flux
$`\operatorname{Symp}_{c,0}(M, \sigma) \to H^1_c(M) / \Gamma_{\sigma,c}`
({name}`TauCeti.compactEndpointFlux`) vanishes on the compactly supported Hamiltonian group
$`\operatorname{Ham}_c(M, \sigma)` ({name}`TauCeti.SmoothForm.compactHamiltonianGroup`). This file
proves that when the compactly supported cohomology $`H^1_c(M)` vanishes, every compactly supported
$`\sigma`-preserving isotopy is itself a compactly supported Hamiltonian isotopy, after a
reparametrization fixing its endpoint. The reparametrization is homotopic to the isotopy, relative
to both time ends, through time slices of the isotopy, so through diffeomorphisms preserving
$`\sigma` and equal to the identity outside one compact set
({forward}`TauCeti.Diffeotopy.exists_hasHamiltonian_homotopicWith`): this is the path-kernel
statement with common compact support, in which every path class of compactly supported symplectic
isotopies contains a compactly supported Hamiltonian isotopy. On final maps the two groups agree:

$`\operatorname{Ham}_c(M, \sigma) = \operatorname{Symp}_{c,0}(M, \sigma)`

({forward}`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer`). This is the exact sequence
$`1 \to \operatorname{Ham}_c(M, \sigma) \to \operatorname{Symp}_{c,0}(M, \sigma) \to H^1_c(M) / \Gamma_{\sigma,c} \to 0`
in the case where its last term vanishes. Neither nondegeneracy of $`\sigma` nor compactness of $`M`
is used. On a finite-dimensional real vector space $`E` of dimension other than one,
$`H^1_c(E) = 0`, so $`\operatorname{Ham}_c(E, \sigma) = \operatorname{Symp}_{c,0}(E, \sigma)`
({forward}`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer_of_finrank_ne_one`); on the
line $`H^1_c(\mathbb{R}) \cong \mathbb{R}`.

The hypothesis concerns compactly supported cohomology, where the compactly supported flux takes its
values, because a Hamiltonian of a compactly supported isotopy must itself vanish outside one
compact set. Vanishing of the ordinary flux is a weaker condition: on the cylinder
{forward_lean (ns := TauCeti)}`ℝ × AddCircle (p : ℝ)` the compactly supported shears have zero
ordinary flux but do not lie in $`\operatorname{Ham}_c`
({module -checked}`TauCeti.Geometry.Symplectic.Flux.Cylinder`).

The proof has three steps. Let $`\varphi_t` be a diffeotopy preserving $`\sigma` at every time and
equal to the identity outside a compact set $`K`.

* *Compactly supported Hamiltonians at each time.* After the reparametrization
  {name}`TauCeti.Diffeotopy.exists_homotopicWith_apply_eq`, which keeps the endpoint and the
  support, the motion is a smooth family $`\varphi_u`, $`u \in \mathbb{R}`, of diffeomorphisms
  preserving $`\sigma`. Its Eulerian velocity field $`X_u` vanishes outside $`K`
  ({name}`TauCeti.eulerianField_eq_zero_of_forall_apply_eq`), and $`\iota_{X_u} \sigma` is closed.
  So $`\iota_{X_u} \sigma` is a compactly supported closed one-form, and $`H^1_c(M) = 0` makes it
  the differential of a compactly supported function $`H_u`.
* *One smooth Hamiltonian.* The smooth selection of primitives
  ({name}`TauCeti.Diffeotopy.exists_hasHamiltonian_iff`) assembles these into one Hamiltonian $`F`,
  read along the motion, smooth on $`M \times [0, 1]`. At every time $`t` the function
  $`F_t \circ \varphi_t^{-1}` and $`H_t` are Hamiltonians of the same vector field, so they differ
  by a constant on the connected $`M`
  ({name}`TauCeti.Diffeotopy.HasHamiltonian.sub_apply_eq_sub_apply_of_isHamiltonianVectorField`).
* *A common compact support.* The compact set $`K` lies in a compact set $`L` all of whose
  complementary components have noncompact closure
  ({name}`TauCeti.exists_isCompact_finite_connectedComponents_compl`). On such a component $`H_t` is
  constant, because its differential vanishes off $`K`, and it vanishes somewhere, because its
  support is compact ({name}`MDifferentiable.eqOn_zero_compl_of_hasCompactSupport`). So every $`H_t`
  vanishes outside $`L`, and $`F(x, t) - F(y, t)`, for a fixed point $`y \notin L`, is a Hamiltonian
  ({name}`TauCeti.Diffeotopy.HasHamiltonian.sub_comp_snd`) vanishing outside $`L` at all times.

## Main results

* {forward}`TauCeti.interiorₗ_mem_compactlySupportedClosedForms_of_eulerianField`: the contractions
  $`\iota_{X_u} \sigma` of the velocity fields are compactly supported closed one-forms.
* {forward}`TauCeti.Diffeotopy.exists_hasHamiltonian_of_forall_hasCompactSupport`: a compactly
  supported isotopy whose velocity field has a compactly supported Hamiltonian at every time has one
  Hamiltonian vanishing outside a compact set at all times.
* {forward}`TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_of_forall_hasCompactSupport`,
  {forward}`TauCeti.Diffeotopy.compactFlux_eq_zero_of_forall_hasCompactSupport`: such an isotopy
  ends in $`\operatorname{Ham}_c(M, \sigma)` if it preserves $`\sigma`, and it has zero compactly
  supported flux.
* {forward}`TauCeti.Diffeotopy.exists_homotopicWith_inf_fixingSubgroup_apply_eq`: the
  reparametrization of a compactly supported isotopy preserving $`\sigma` keeps its support and is
  homotopic to it with that common support.
* {forward}`TauCeti.Diffeotopy.exists_hasHamiltonian_homotopicWith`: when $`H^1_c(M) = 0`, every
  compactly supported isotopy preserving $`\sigma` is homotopic, with a common compact support, to a
  compactly supported Hamiltonian isotopy.
* {forward}`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer`:
  $`\operatorname{Ham}_c(M, \sigma) = \operatorname{Symp}_{c,0}(M, \sigma)` when $`H^1_c(M) = 0`.
* {forward}`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer_of_finrank_ne_one`: the same
  on a finite-dimensional real vector space of dimension other than one.

## References

* Augustin Banyaga, _The Structure of Classical Diffeomorphism Groups_, Kluwer, 1997,
  Chapter 4 (the flux homomorphism on compactly supported symplectomorphisms and its kernel).
* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

open SmoothForm

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- *The contractions of the velocity fields are compactly supported and closed.* Let $`\varphi_u`,
$`u \in \mathbb{R}`, be a smooth family of diffeomorphisms, with smooth inverses, all preserving a
closed two-form {lean}`σ` and all equal to the identity outside a compact set {lean}`K`. At every
time {lean}`u`, the contraction $`\iota_{X_u} \sigma` of the Eulerian velocity field $`X_u` with
{lean}`σ` is a compactly supported closed one-form. -/
theorem interiorₗ_mem_compactlySupportedClosedForms_of_eulerianField {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    (hφσ : ∀ u, mpullback I I (φ u) (σ : RoughForm I M ℝ 2) = σ) {K : Set M} (hK : IsCompact K)
    (hφK : ∀ u, ∀ x ∉ K, φ u x = x) (u : ℝ) {Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hZ : ⇑Z = eulerianField I φ u) :
    σ.interiorₗ Z ∈ compactlySupportedClosedForms I M 1 := by
  -- `Z` is symplectic, since every `φ_u` preserves `σ`, and vanishes outside `K`.
  refine SmoothTwoForm.interiorₗ_mem_compactlySupportedClosedForms ?_ hK fun x hx ↦ ?_
  · rw [SmoothTwoForm.mem_symplecticVectorFields_iff, hZ]
    exact mextDeriv_interior_eulerianField_eq_zero (hφ.of_le (by simp)) (hφ'.of_le (by simp))
      (((isSmoothForm_def ∞ _).1 (SmoothForm.isSmoothForm σ)).mdifferentiable (by simp))
      ((isClosed_def σ).1 hσ) hφσ u
  · rw [hZ]
    exact eulerianField_eq_zero_of_forall_apply_eq (hφK · x hx)

/-- *Compactly supported Hamiltonians of the velocity fields.* Let $`\varphi_u`,
$`u \in \mathbb{R}`, be a smooth family of diffeomorphisms, with smooth inverses, all preserving a
closed two-form {lean}`σ` and all equal to the identity outside a compact set {lean}`K`. If
$`H^1_c(M) = 0`, then at every time {lean}`u` the Eulerian velocity field $`X_u` is the Hamiltonian
vector field of a smooth compactly supported function. -/
theorem exists_hasCompactSupport_isHamiltonianVectorField_eulerianField
    [Subsingleton (compactlySupportedDeRhamCohomology I M 1)] {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    (hφσ : ∀ u, mpullback I I (φ u) (σ : RoughForm I M ℝ 2) = σ) {K : Set M} (hK : IsCompact K)
    (hφK : ∀ u, ∀ x ∉ K, φ u x = x) (u : ℝ) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ G ∧ HasCompactSupport G ∧
      σ.IsHamiltonianVectorField G (eulerianField I φ u) := by
  -- The velocity field `Z` at time `u` as a smooth vector field, and its contraction `ι_Z σ`, a
  -- compactly supported closed one-form.
  have hZ : ContMDiff I I.tangent ∞
      (fun x ↦ (⟨x, eulerianField I φ u x⟩ : TangentBundle I M)) :=
    (contMDiff_eulerianField (m := ∞) (n := ∞) (by simp) hφ hφ').comp
      (contMDiff_const.prodMk contMDiff_id)
  have hβ := interiorₗ_mem_compactlySupportedClosedForms_of_eulerianField hσ hφ hφ' hφσ hK hφK u
    (Z := ⟨eulerianField I φ u, hZ⟩) rfl
  -- As `H¹_c(M) = 0`, the class of `ι_Z σ` vanishes: it has a compactly supported primitive.
  have hexact : σ.interiorₗ ⟨eulerianField I φ u, hZ⟩ ∈ exactCompactlySupportedForms I M 1 :=
    (compactlySupportedDeRhamCohomology.mk_eq_zero_iff I 1 ⟨_, hβ⟩).1 (Subsingleton.elim _ _)
  obtain ⟨G, hG, hGc, hdG⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I hexact
  exact ⟨G, hG, hGc, SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.2
    ((SmoothTwoForm.coe_interiorₗ _).symm.trans hdG.symm)⟩

omit [I.Boundaryless] [T2Space M] in
/-- A compactly supported Hamiltonian {lean}`G` of a vector field {lean}`X` vanishing outside
{lean}`K` vanishes outside every closed $`L \supseteq K` all of whose complementary components have
noncompact closure: on such a component {lean}`G` is constant, and the component is not contained in
the support of {lean}`G`. -/
private theorem eq_zero_of_isHamiltonianVectorField_of_hasCompactSupport
    [LocallyConnectedSpace M] {σ : SmoothTwoForm I M} {G : M → ℝ} {X : (x : M) → TangentSpace I x}
    (hG : MDifferentiable I 𝓘(ℝ) G) (hGc : HasCompactSupport G)
    (hGX : σ.IsHamiltonianVectorField G X) {K L : Set M} (hX : ∀ x ∉ K, X x = 0)
    (hL : IsClosed L) (hKL : K ⊆ L)
    (hLc : ∀ x ∈ Lᶜ, ¬IsCompact (closure (connectedComponentIn Lᶜ x))) {x : M} (hx : x ∉ L) :
    G x = 0 := by
  refine hG.eqOn_zero_compl_of_hasCompactSupport hGc hL hLc (fun y hy ↦ ?_) hx
  refine mvfderiv_eq_zero_iff.1 (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [← SmoothTwoForm.isHamiltonianVectorField_iff.1 hGX y v, hX y fun hyK ↦ hy (hKL hyK),
    SmoothBundleForm.eval₂_zero_left]
  exact (zero_apply (F := _ →L[ℝ] ℝ) v).symm

end

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [PreconnectedSpace M]
  [FiniteDimensional ℝ E]

/-- *One compactly supported Hamiltonian from compactly supported Hamiltonians at every time.* On a
connected boundaryless finite-dimensional manifold {lean}`M`, let $`\varphi_t` be a diffeotopy equal
to the identity outside a compact set. If at every time $`t` its velocity field is the Hamiltonian
vector field of a smooth compactly supported function, then $`\varphi_t` has a Hamiltonian, read
along the motion, which vanishes outside one compact set at every time. -/
theorem Diffeotopy.exists_hasHamiltonian_of_forall_hasCompactSupport
    {σ : SmoothTwoForm I M} {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hG : ∀ t, ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ G ∧ HasCompactSupport G ∧
      σ.IsHamiltonianVectorField G (Φ.velocity t)) :
    ∃ (F : M × unitInterval → ℝ) (L : Set M), Φ.HasHamiltonian σ F ∧ IsCompact L ∧
      ∀ x ∉ L, ∀ t, F (x, t) = 0 := by
  -- Compactly supported Hamiltonians `G t` of the velocity fields, and one smooth Hamiltonian `F`
  -- of `Φ` read along the motion.
  choose G hG hGc hGX using hG
  obtain ⟨F, hF⟩ := Diffeotopy.exists_hasHamiltonian_iff.2 fun t ↦
    ⟨G t, (hG t).mdifferentiable (by simp), hGX t⟩
  -- A compact `L ⊇ K` all of whose complementary components have noncompact closure. Every
  -- `G t` vanishes outside `L`.
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, -, hLc⟩ := exists_isCompact_finite_connectedComponents_compl hK
  have hKL' : K ⊆ L := hKL.trans interior_subset
  have hGL (t : unitInterval) (x : M) (hx : x ∉ L) : G t x = 0 :=
    eq_zero_of_isHamiltonianVectorField_of_hasCompactSupport ((hG t).mdifferentiable (by simp))
      (hGc t) (hGX t)
      (fun y hy ↦ Φ.velocity_eq_zero_of_forall_apply_eq (by simp) (fun s ↦ hΦK s hy) t)
      hL.isClosed hKL' hLc hx
  by_cases hLM : ∃ y, y ∉ L
  · -- Normalize `F` at a point `y ∉ L`. Outside `K`, `F_t` is a constant plus `G t`, so the
    -- normalized Hamiltonian vanishes outside `L` at all times.
    obtain ⟨y, hy⟩ := hLM
    have hc : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval ↦ F (y, t) :=
      hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨_, L, hF.sub_comp_snd hc, hL, fun x hx t ↦ ?_⟩
    -- `F_t - G t ∘ φ_t` is constant, and `φ_t` fixes `x, y ∉ L`, where `G t` vanishes.
    have hFG := hF.sub_apply_eq_sub_apply_of_isHamiltonianVectorField
      ((hG t).mdifferentiable (by simp)) (hGX t) x y
    have hΦx : Φ (t, x) = x := hΦK t fun h ↦ hx (hKL' h)
    have hΦy : Φ (t, y) = y := hΦK t fun h ↦ hy (hKL' h)
    rw [hΦx, hΦy, hGL t x hx, hGL t y hy, sub_zero, sub_zero] at hFG
    exact sub_eq_zero.2 hFG
  · -- Otherwise `L` is the whole compact manifold, and every Hamiltonian vanishes outside it.
    simp only [not_exists, not_not] at hLM
    exact ⟨F, L, hF, hL, fun x hx ↦ absurd (hLM x) hx⟩

/-- *Compactly supported Hamiltonians at every time.* On a connected boundaryless finite-dimensional
manifold {lean}`M`, let $`\varphi_t` be a diffeotopy preserving a two-form {lean}`σ` at every time
and equal to the identity outside a compact set. If at every time $`t` its velocity field is the
Hamiltonian vector field of a smooth compactly supported function, then $`\varphi_1` lies in
$`\operatorname{Ham}_c(M, \sigma)`. -/
theorem Diffeotopy.final_mem_compactHamiltonianGroup_of_forall_hasCompactSupport
    {σ : SmoothTwoForm I M} {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ)
    (hG : ∀ t, ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ G ∧ HasCompactSupport G ∧
      σ.IsHamiltonianVectorField G (Φ.velocity t)) :
    Φ.final ∈ compactHamiltonianGroup σ := by
  obtain ⟨F, L, hF, hL, hFL⟩ := Φ.exists_hasHamiltonian_of_forall_hasCompactSupport hK hΦK hG
  exact final_mem_compactHamiltonianGroup hK hΦK hΦσ hF hL hFL

/-- *A diffeotopy with compactly supported Hamiltonians at every time has zero compactly supported
flux.* On a connected boundaryless finite-dimensional manifold {lean}`M`, let $`\varphi_t` be a
diffeotopy equal to the identity outside a compact set whose final diffeomorphism preserves a closed
two-form {lean}`σ`. If at every time $`t` its velocity field is the Hamiltonian vector field of a
smooth compactly supported function, then its compactly supported flux vanishes. -/
theorem Diffeotopy.compactFlux_eq_zero_of_forall_hasCompactSupport {σ : closedForms I M 2}
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hG : ∀ t, ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ G ∧ HasCompactSupport G ∧
      SmoothTwoForm.IsHamiltonianVectorField σ.val G (Φ.velocity t))
    (hΦ : Φ.final ∈ diffeomorphStabilizer σ.val)
    (hc : Φ.fluxForm σ.val ∈ compactlySupportedForms I M 1) : Φ.compactFlux σ hΦ hc = 0 := by
  obtain ⟨F, L, hF, hL, hFL⟩ := Φ.exists_hasHamiltonian_of_forall_hasCompactSupport hK hΦK hG
  exact hF.compactFlux_eq_zero hL hFL hΦ hc

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M] in
/-- The reparametrization {name}`TauCeti.Diffeotopy.exists_homotopicWith_apply_eq` of a diffeotopy
$`\varphi_t` preserving {lean}`σ` at every time and equal to the identity outside {lean}`K` keeps
that support: the reparametrized diffeotopy and the smooth family $`\varphi_u`, $`u \in \mathbb{R}`,
of its time slices are the identity outside {lean}`K`, and for every $`L \supseteq K` the
reparametrization is homotopic to $`\varphi_t`, relative to both time ends, through diffeomorphisms
preserving {lean}`σ` and equal to the identity outside $`L`. -/
theorem Diffeotopy.exists_homotopicWith_inf_fixingSubgroup_apply_eq {σ : SmoothForm I M ℝ 2}
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) :
    ∃ (Φ' : Diffeotopy I ∞ M) (φ : ℝ → M ≃ M),
      (∀ L, K ⊆ L →
        HomotopicWith (diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ' Φ) ∧
      (∃ ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯, ρ 0 = 0 ∧ ρ 1 = 1 ∧
        Φ' = Φ.reparam ρ) ∧
      (∀ t, Φ'.timeSlice t ∈ diffeomorphStabilizer σ) ∧
      (∀ t, EqOn (fun x ↦ Φ' (t, x)) id Kᶜ) ∧
      (∀ (s : unitInterval) (y : M), φ s y = Φ' (s, y)) ∧
      (∀ u, ∀ x ∉ K, φ u x = x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (φ p.1).symm p.2) ∧
      ∀ u, mpullback I I (φ u) (σ : RoughForm I M ℝ 2) = σ := by
  obtain ⟨Φ', φ, -, ⟨ρ, hρ₀, hρ₁, rfl⟩, hΦ'σ, hφΦ', hφΦ, hφ, hφ', hφσ⟩ :=
    exists_homotopicWith_apply_eq hΦ
  -- Every `φ_u` is a time slice of `Φ`, so it is the identity outside `K`.
  have hφK (u : ℝ) (x : M) (hx : x ∉ K) : φ u x = x := by
    obtain ⟨s, hs⟩ := hφΦ u
    exact (hs x).trans (hΦK s hx)
  -- The straight-line homotopy of the reparametrization passes through time slices of `Φ`, which
  -- preserve `σ` and fix `Lᶜ ⊆ Kᶜ`.
  refine ⟨Φ.reparam ρ, φ, fun L hKL ↦ reparam_homotopicWith
      (S := diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Lᶜ)
      (mem_sliceSubgroup_inf.2 ⟨mem_sliceSubgroup.2 hΦ, mem_sliceSubgroup_fixingSubgroup_iff.2
        fun t ↦ (hΦK t).mono (compl_subset_compl.2 hKL)⟩) hρ₀ hρ₁,
    ⟨ρ, hρ₀, hρ₁, rfl⟩, hΦ'σ, fun t x hx ↦ (hφΦ' t x).symm.trans (hφK t x hx), hφΦ', hφK, hφ, hφ',
    hφσ⟩

/-- *Compactly supported symplectic isotopies are compactly supported Hamiltonian isotopies up to
homotopy with common support, when $`H^1_c(M) = 0`.* On a connected boundaryless finite-dimensional
manifold {lean}`M`, compact or not, with $`H^1_c(M) = 0` and a closed two-form {lean}`σ`, let
$`\varphi_t` be a diffeotopy preserving {lean}`σ` at every time and equal to the identity outside a
compact set. Then there are a compact set $`L` and a diffeotopy $`\psi_t` with a Hamiltonian, read
along the motion, vanishing outside $`L` at every time, such that $`\varphi_t` is homotopic to
$`\psi_t` relative to both time ends through diffeomorphisms preserving {lean}`σ` and equal to the
identity outside $`L`. (The proof takes for $`\psi_t` a reparametrization of $`\varphi_t`.) -/
theorem Diffeotopy.exists_hasHamiltonian_homotopicWith
    [Subsingleton (compactlySupportedDeRhamCohomology I M 1)] {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) :
    ∃ (L : Set M) (Ψ : Diffeotopy I ∞ M) (F : M × unitInterval → ℝ), IsCompact L ∧
      Ψ.HasHamiltonian σ F ∧ (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
      Diffeotopy.HomotopicWith (diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ := by
  -- Read the motion at all real times as a smooth family `φ_u` of time slices of `Φ`, by a
  -- reparametrization `Φ'` fixing both ends; these are the identity outside `K`.
  obtain ⟨Φ', φ, hhom, -, -, hΦ'K, hφΦ', hφK, hφ, hφ', hφσ⟩ :=
    Diffeotopy.exists_homotopicWith_inf_fixingSubgroup_apply_eq hΦK hΦσ
  have hvel (t : unitInterval) : Φ'.velocity t = eulerianField I φ t := funext fun x ↦
    Φ'.velocity_eq_eulerianField (by simp) hφΦ'
      ((hφ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
  -- The velocity fields of the reparametrization have compactly supported Hamiltonians, hence so
  -- does the reparametrization, outside one compact set `L`.
  obtain ⟨F, L, hF, hL, hFL⟩ :=
    Φ'.exists_hasHamiltonian_of_forall_hasCompactSupport hK hΦ'K fun t ↦ by
      obtain ⟨G, hG, hGc, hGX⟩ :=
        exists_hasCompactSupport_isHamiltonianVectorField_eulerianField hσ hφ hφ' hφσ hK hφK t
      exact ⟨G, hG, hGc, hvel t ▸ hGX⟩
  exact ⟨K ∪ L, Φ', F, hK.union hL, hF, fun x hx t ↦ hFL x (fun h ↦ hx (.inr h)) t,
    (hhom _ subset_union_left).symm⟩

/-- *$`\operatorname{Ham}_c(M, \sigma) = \operatorname{Symp}_{c,0}(M, \sigma)` when
$`H^1_c(M) = 0`.* On a connected boundaryless finite-dimensional manifold {lean}`M`, compact or not,
with $`H^1_c(M) = 0` and a closed two-form {lean}`σ`, every final map of a diffeotopy preserving
{lean}`σ` and equal to the identity outside one compact set is the final map of a compactly
supported Hamiltonian isotopy. -/
theorem compactHamiltonianGroup_eq_compactIsotopyStabilizer
    [Subsingleton (compactlySupportedDeRhamCohomology I M 1)] {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) :
    compactHamiltonianGroup σ = compactIsotopyStabilizer σ := by
  refine le_antisymm compactHamiltonianGroup_le_compactIsotopyStabilizer fun φ₁ hφ₁ ↦ ?_
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, hΦσ, rfl⟩ := mem_compactIsotopyStabilizer.1 hφ₁
  obtain ⟨L, Ψ, F, hL, hF, hFL, hhom⟩ := Φ.exists_hasHamiltonian_homotopicWith hσ hK hΦK hΦσ
  exact hhom.final_mem_compactHamiltonianGroup hL hF hFL

/-- *$`\operatorname{Ham}_c(V, \sigma) = \operatorname{Symp}_{c,0}(V, \sigma)` on vector spaces.* On
a finite-dimensional real vector space {lean}`V` of dimension other than one, for instance
$`\mathbb{R}^{2n}` with $`n \ge 1` and its standard symplectic form, every final map of a diffeotopy
preserving a closed two-form {lean}`σ` and equal to the identity outside one compact set is the
final map of a compactly supported Hamiltonian isotopy. -/
theorem compactHamiltonianGroup_eq_compactIsotopyStabilizer_of_finrank_ne_one
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V ≠ 1) {σ : SmoothTwoForm 𝓘(ℝ, V) V} (hσ : σ.IsClosed) :
    compactHamiltonianGroup σ = compactIsotopyStabilizer σ :=
  haveI := subsingleton_compactlySupportedDeRhamCohomology_normedSpace (E := V) hV.symm
  compactHamiltonianGroup_eq_compactIsotopyStabilizer hσ

end TauCeti
