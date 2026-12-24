/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number is local

The first Chern number of a symplectic manifold on a sphere only depends on the symplectic form near
the sphere. Precisely, let $`\varphi` be a partial diffeomorphism from $`M'` to $`M` pulling a
nondegenerate two-form $`\sigma` on $`M` back to a nondegenerate two-form $`\sigma'` on its source,
for instance the inclusion of a symplectic manifold as an open piece of another one. Then for a
sphere $`f : Y \to M'` with values in the source of $`\varphi`, the first Chern numbers of
$`\sigma'` on $`f` and of $`\sigma` on $`\varphi \circ f` agree
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_eval₂_mfderiv_eq`). This
extends {name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_mpullback_eq`, which is
the case of a global diffeomorphism.

The proof goes through almost complex structures.

* *Pseudoholomorphic local diffeomorphisms.* If a local diffeomorphism $`\psi : M \to N` is
  pseudoholomorphic from $`J` to $`K`, its differentials are complex-linear isomorphisms
  $`(T_x M, J) \simeq (T_{\psi x} N, K)`, continuous on total spaces, so the clutching numbers of
  $`(TM, J)` on a sphere $`p` and of $`(TN, K)` on $`\psi \circ p` agree
  ({forward}`TauCeti.IsPseudoholomorphic.clutchingNumber_map_of_isLocalDiffeomorph`). The inclusion
  of an open submanifold, with the restricted structure, is an example.
* *Pseudoholomorphic partial diffeomorphisms near a sphere.* If a partial diffeomorphism $`\varphi`
  is pseudoholomorphic from $`J` to $`K` on an open set $`U` of its source containing a sphere $`p`,
  the clutching numbers of $`(TM, J)` on $`p` and of $`(TN, K)` on $`\varphi \circ p` agree
  ({forward}`PartialDiffeomorph.clutchingNumber_eq_of_isPseudoholomorphicAt`): restrict $`J` to
  $`U`, and compare both sides with the clutching number on $`U` through the two pseudoholomorphic
  local diffeomorphisms $`U \to M` and $`\varphi : U \to N`.
* *Symplectic partial diffeomorphisms.* Given $`J'` compatible with $`\sigma'`, the relative
  extension of compatible structures ({name}`PartialDiffeomorph.exists_compatible_mfderiv_apply_eq`)
  gives a structure $`J` compatible with $`\sigma` for which $`\varphi` is pseudoholomorphic on a
  compact neighbourhood of the sphere, and the first Chern numbers are the clutching numbers for
  $`J'` and $`J`.

## Main results

* {forward}`TauCeti.IsPseudoholomorphic.clutchingNumber_map_of_isLocalDiffeomorph`: a
  pseudoholomorphic local diffeomorphism preserves clutching numbers of almost complex tangent
  bundles.
* {forward}`PartialDiffeomorph.clutchingNumber_eq_of_isPseudoholomorphicAt`: so does a partial
  diffeomorphism on spheres in an open set where it is pseudoholomorphic.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_eval₂_mfderiv_eq`: a partial
  diffeomorphism which is symplectic on its source preserves first Chern numbers of spheres in
  its source.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a surface by clutching).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford (2017),
  Section 2.6 (the first Chern class of a symplectic manifold) and Section 4.1 (relative existence
  of compatible almost complex structures).
-/

public section

noncomputable section

open Bundle Module Set Topology
open scoped ContDiff Manifold Topology.Homotopy

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
  {J : TauCeti.SmoothAlmostComplexStructure I M} {K : TauCeti.SmoothAlmostComplexStructure I' N}

namespace TauCeti.IsPseudoholomorphic

/-- *Pseudoholomorphic local diffeomorphisms preserve clutching numbers.* If a $`C^k` local
diffeomorphism $`\psi : M \to N`, $`k \ge 1`, is pseudoholomorphic from {lean}`J` to {lean}`K`, then
the clutching number of the tangent bundle $`(TN, K)` on the image $`\psi \circ p` of a sphere
{lean}`p` is the clutching number of $`(TM, J)` on {lean}`p`, for any complex model fibres and any
smoothness levels at which {lean}`J` and {lean}`K` are regarded. -/
theorem clutchingNumber_map_of_isLocalDiffeomorph {ψ : C(M, N)} (hψ : IsPseudoholomorphic J K ψ)
    {k : WithTop ℕ∞} (hψl : IsLocalDiffeomorph I I' k ψ) (hk : 1 ≤ k) (n m : ℕ∞) {x : M} {y : N}
    (hxy : ψ x = y) (p : Ω^ (Fin 2) M x) :
    clutchingNumber G' (K.toContMDiff m).toContinuousComplexStructure.Fiber
        (GenLoop.map ψ hxy p) =
      clutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber p := by
  -- The differentials of `ψ`, as real-linear isomorphisms of tangent spaces.
  let e : ∀ z : M, TangentSpace I z ≃L[ℝ] TangentSpace I' (ψ z) := fun z ↦
    (hψl z).mfderivToContinuousLinearEquiv (zero_lt_one.trans_le hk).ne'
  have he_apply : ∀ z v, e z v = mfderiv I I' ψ z v := fun z v ↦ by
    simp only [e, ← ContinuousLinearEquiv.coe_coe,
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
  have he : ∀ z (v : TangentSpace I z), e z ((J.toContMDiff n).toContinuousComplexStructure z v) =
      (K.toContMDiff m).toContinuousComplexStructure (ψ z) (e z v) := fun z v ↦ by
    rw [he_apply, he_apply]
    simpa using (isPseudoholomorphic_iff.1 hψ z).mfderiv_apply_commute v
  -- On total spaces, `e` is the tangent map of `ψ`.
  have hc : Continuous fun v : TangentBundle I M ↦
      TotalSpace.mk' E' (ψ v.proj) (e v.proj v.snd) :=
    (hψl.contMDiff.continuous_tangentMap hk).congr fun v ↦ by rw [tangentMap, he_apply]
  exact clutchingNumber_map_of_continuousLinearEquiv ψ
    ((J.toContMDiff n).toContinuousComplexStructure.fiberEquivOfIntertwines _ e he)
    ((J.toContMDiff n).toContinuousComplexStructure.continuous_fiberEquivOfIntertwines G _ e he G'
      hc) hxy p

end TauCeti.IsPseudoholomorphic

namespace PartialDiffeomorph

open TauCeti

/-- *Pseudoholomorphic partial diffeomorphisms preserve clutching numbers of nearby spheres.* Let
{lean}`φ` be a $`C^k` partial diffeomorphism from {lean}`M` to {lean}`N`, $`k \ge 1`, which is
pseudoholomorphic from {lean}`J` to {lean}`K` at every point of an open subset {lean}`U` of its
source. For a sphere {lean}`p` in {lean}`U` and its image $`q = \varphi \circ p`, the clutching
numbers of $`(TM, J)` on {lean}`p` and of $`(TN, K)` on {lean}`q` agree, for any complex model
fibres and any smoothness levels at which {lean}`J` and {lean}`K` are regarded. -/
theorem clutchingNumber_eq_of_isPseudoholomorphicAt {k : WithTop ℕ∞}
    (φ : PartialDiffeomorph I I' M N k) (hk : 1 ≤ k) {U : Set M} (hU : IsOpen U)
    (hUs : U ⊆ φ.source)
    (hφ : ∀ x ∈ U, IsPseudoholomorphicAt J K φ x) (n m : ℕ∞) {x : M} (p : Ω^ (Fin 2) M x)
    (hp : ∀ z, p z ∈ U) {y : N} (q : Ω^ (Fin 2) N y) (hq : ∀ z, q z = φ (p z)) :
    clutchingNumber G' (K.toContMDiff m).toContinuousComplexStructure.Fiber q =
      clutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber p := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  -- The base points, read at a corner of the square.
  have h0 : (0 : Fin 2 → unitInterval) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  have hx : x ∈ U := GenLoop.boundary p 0 h0 ▸ hp 0
  have hy : φ x = y := by rw [← GenLoop.boundary p 0 h0, ← hq, GenLoop.boundary q 0 h0]
  -- The sphere `p` as a sphere of the open submanifold `V`.
  let p' : Ω^ (Fin 2) V ⟨x, hx⟩ :=
    ⟨⟨fun z ↦ ⟨p z, hp z⟩, (map_continuous p).subtype_mk _⟩,
      fun z hz ↦ Subtype.ext (GenLoop.boundary p z hz)⟩
  -- The inclusion of `V` and the restriction of `φ` to `V` are pseudoholomorphic local
  -- diffeomorphisms from `J` restricted to `V`.
  let ι : C(V, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let ψ : C(V, N) := ⟨φ ∘ Subtype.val,
    φ.contMDiffOn.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ hUs z.property⟩
  have hψ : IsPseudoholomorphic (J.restrictOpen V) K ψ := isPseudoholomorphic_iff.2 fun z ↦
    (hφ z.val z.property).comp (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val V) z)
  have hψl : IsLocalDiffeomorph I I' k ψ := fun z ↦
    (isLocalDiffeomorph_subtype_val z).comp (hg := φ.isLocalDiffeomorphAt I I' k (hUs z.property))
  have hι : GenLoop.map ι rfl p' = p :=
    _root_.GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply ι rfl p' t).trans rfl
  have hψq : GenLoop.map ψ hy p' = q :=
    _root_.GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply ψ hy p' t).trans (hq t).symm
  rw [← hι, ← hψq, hψ.clutchingNumber_map_of_isLocalDiffeomorph (G := G) hψl hk n m hy p',
    (J.isPseudoholomorphic_subtype_val V).clutchingNumber_map_of_isLocalDiffeomorph (G := G)
      (G' := G) isLocalDiffeomorph_subtype_val hk n n rfl p']

end PartialDiffeomorph

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm I' N}

/-- *Symplectic partial diffeomorphisms preserve first Chern numbers.* Let {lean}`φ` be a partial
diffeomorphism from {lean}`M` to {lean}`N` pulling the nondegenerate two-form {lean}`τ` on {lean}`N`
back to the nondegenerate two-form {lean}`σ` on {lean}`M` at every point of its source. Let
$`f : Y \to M` be continuous with values in the source of {lean}`φ`, and $`g = \varphi \circ f`.
Then the first Chern number of {lean}`τ` on the image under {lean}`g` of a class
$`a \in \pi_2(Y, y)` is the first Chern number of {lean}`σ` on its image under {lean}`f`. -/
theorem firstChernHom_map_of_eval₂_mfderiv_eq (hσ : σ.IsNondegenerate)
    (hτ : τ.IsNondegenerate) (φ : PartialDiffeomorph I I' M N ∞)
    (hφ : ∀ x ∈ φ.source, ∀ v w : TangentSpace I x,
      τ.eval₂ (φ x) (mfderiv I I' φ x v) (mfderiv I I' φ x w) = σ.eval₂ x v w)
    {Y : Type*} [TopologicalSpace Y] (f : C(Y, M)) (g : C(Y, N)) (hf : ∀ y, f y ∈ φ.source)
    (hg : ∀ y, g y = φ (f y)) (y : Y) (a : π_ 2 Y y) :
    hτ.firstChernHom (g y) (.ofMul (HomotopyGroup.map g rfl a)) =
      hσ.firstChernHom (f y) (.ofMul (HomotopyGroup.map f rfl a)) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ (f y)⟩
  have : Fact (finrank ℝ E' = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E' / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hτ (g y)⟩
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  induction a using Quotient.inductionOn with
  | h p =>
    -- The sphere `f ∘ p` is compact, so it has a compact neighbourhood `L` in the source of `φ`.
    obtain ⟨L, hL, hpL, hLs⟩ := exists_compact_between
      (isCompact_range (map_continuous (GenLoop.map f rfl p))) φ.open_source
      (by rintro _ ⟨z, rfl⟩; simpa using hf (p z))
    -- A structure `J` compatible with `σ`, and a structure `K` compatible with `τ` for which `φ`
    -- is pseudoholomorphic on `L`.
    obtain ⟨J, hJ⟩ := exists_compatible hσ
    obtain ⟨K, hK, hKL⟩ := φ.exists_compatible_mfderiv_apply_eq J hτ φ.open_source subset_rfl
      (fun x ↦ hJ.isNondegenerate.symplecticFormAt x) (fun x _ ↦ hJ.compatibleAt x)
      (fun x hx v w ↦ (hφ x hx v w).trans (hJ.isNondegenerate.symplecticFormAt_apply x v w).symm)
      hL hLs
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk,
      firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E' / 2))) hτ hK.tames ⊤,
      firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hσ hJ.tames ⊤]
    exact φ.clutchingNumber_eq_of_isPseudoholomorphicAt (by simp) isOpen_interior
      (interior_subset.trans hLs)
      (fun x hx ↦ isPseudoholomorphicAt_of_hasMFDerivAt
        (φ.mdifferentiableAt (by simp) (hLs (interior_subset hx))).hasMFDerivAt
        (hKL x (interior_subset hx)))
      ⊤ ⊤ _ (fun z ↦ hpL ⟨z, rfl⟩) _ fun z ↦ by simpa using hg (p z)

end TauCeti.SmoothTwoForm.IsNondegenerate
