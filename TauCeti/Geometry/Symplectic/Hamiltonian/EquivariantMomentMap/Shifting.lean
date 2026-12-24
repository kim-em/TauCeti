/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# The shifting map of a moment map along a coadjoint orbit

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an action on $`(M, \sigma)` and let
$`\iota : N \to \mathfrak{g}^*` be a map of a manifold $`N` into a coadjoint orbit $`O`, such as the
orbit map $`G / G_c \to \mathfrak{g}^*`, $`[g] \mapsto \operatorname{Ad}^*_g c`. The *shifting map*
is

$`\Psi : M \times N \to \mathfrak{g}^*`, $`\Psi(x, n) = \mu(x) - \iota(n)`.

Its zero level is the set of pairs $`(x, n)` with $`\mu(x) = \iota(n)`, a copy of
$`\mu^{-1}(\iota(N))` when $`\iota` is injective, and of $`\mu^{-1}(O)` when $`\iota` is moreover
onto $`O`. For an orbit with its coadjoint-orbit symplectic form reversed, $`M \times O^-`, the map
$`\Psi` is the moment map of the diagonal action, and the reduced space of $`M` at $`c` is the
reduced space of $`M \times O^-` at zero: this is the shifting trick. As for the level sets of a
moment map ({name}`TauCeti.SmoothTwoForm.IsMomentMap.isRegularPoint_iff_isotropy_eq_bot`), $`\Psi`
is read in a basis $`b` of $`\mathfrak{g}`, as the map
$`(x, n) \mapsto (\mu(x)(b i) - \iota(n)(b i))_i` to $`\mathbb{R}^{\kappa}`.

This file proves the following.

* $`\Psi` is regular at every point where $`\mu` is, since $`d\Psi(v, 0) = d\mu(v)`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isRegularPoint_sub_of_surjective`).
* For a coadjoint-equivariant moment map of a Lie group action, if $`c` is a regular value of $`\mu`
  and $`\iota` takes values in the coadjoint orbit of $`c`, then zero is a regular value of $`\Psi`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_sub`): by equivariance,
  $`\mu` is a submersion at every point over the orbit.
* Hence $`\Psi^{-1}(0)` is an embedded submanifold of $`M \times N`. If the tangent images of
  $`\iota` are the tangent spaces $`\mathfrak{g} \cdot \iota(n)` of the orbit, then $`d\mu_x(v)`
  lies in the tangent image of $`\iota` exactly when it lies in $`\mathfrak{g} \cdot \mu(x)`
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mfderiv_components_eq_iff`), so the projection
  $`\Psi^{-1}(0) \to M`, $`(x, n) \mapsto x`, has tangent image
  $`d\mu^{-1}(\mathfrak{g} \cdot \mu(x)) = \ker d\mu_x + \mathfrak{g} \cdot x` at $`(x, n)`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.range_mfderiv_fst_sub`), and for a
  nondegenerate form it is a coisotropic map
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCoisotropicMap_fst_sub`), whether or not
  the orbit is a point. Its image is $`\mu^{-1}(\iota(N))`; when $`\iota` is injective, as the orbit
  map $`G / G_c \to \mathfrak{g}^*` is, $`\Psi^{-1}(0)` is a copy of $`\mu^{-1}(\iota(N))`, and of
  $`\mu^{-1}(O)` when $`\iota` is moreover onto $`O`.

## References

* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and the shifting trick).
* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

/-! ### Regular points of the shifting map -/

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}
  {κ : Type*} [Fintype κ]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The shifting map $`(x, n) \mapsto \mu(x) - \iota(n)`, read in a basis of {lean}`𝔤`, is smooth
when the components of {lean}`ι` are. -/
theorem contMDiff_sub (h : σ.IsMomentMap a μ) (b : Basis κ ℝ 𝔤) {ι : N → Module.Dual ℝ 𝔤}
    (hι : ContMDiff J 𝓘(ℝ, κ → ℝ) ∞ (fun m i ↦ ι m (b i))) :
    ContMDiff (I.prod J) 𝓘(ℝ, κ → ℝ) ∞ (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) :=
  ((h.contMDiff_components b).comp contMDiff_fst).sub
    (hι.comp contMDiff_snd)

/-- The derivative of the shifting map $`(x, n) \mapsto \mu(x) - \iota(n)`, read in a basis
{lean}`b` of {lean}`𝔤`, is the difference of the derivatives of its two terms. -/
theorem mfderiv_sub_apply (h : σ.IsMomentMap a μ) (b : Basis κ ℝ 𝔤)
    {ι : N → Module.Dual ℝ 𝔤} {x : M} {n : N}
    (hι : MDifferentiableAt J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n)
    (v : TangentSpace I x) (w : TangentSpace J n) (i : κ) :
    mfderiv (I.prod J) 𝓘(ℝ, κ → ℝ) (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) (x, n)
        (v, w) i =
      mfderiv I 𝓘(ℝ, κ → ℝ) (fun y i ↦ μ y (b i)) x v i -
        mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n w i := by
  have hΨ := ((h.mdifferentiableAt_components b x).hasMFDerivAt.comp (x, n)
    (hasMFDerivAt_fst (x, n))).sub (hι.hasMFDerivAt.comp (x, n) (hasMFDerivAt_snd (x, n)))
  -- The shifting map is by definition the difference of the two composites, the form in which
  -- `HasMFDerivAt.sub` states its derivative; that derivative is then evaluated pointwise.
  rw [show (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) =
      (fun y i ↦ μ y (b i)) ∘ Prod.fst - (fun m i ↦ ι m (b i)) ∘ Prod.snd from rfl,
    hΨ.mfderiv]
  -- `HasMFDerivAt.sub` types this derivative on `T_x M × T_n N` with values in the tangent space
  -- of `κ → ℝ`, type synonyms of `TangentSpace (I.prod J) (x, n)` and `κ → ℝ`. So `sub_apply`,
  -- `ContinuousLinearMap.fst` and `Pi.sub_apply` do not match syntactically (`rw` finds no
  -- type-correct motive, and the synonym has no `IsSubApply` instance): evaluate by unfolding.
  rfl

/-- *The shifting map is regular where the moment map is.* Let $`\iota : N \to \mathfrak{g}^*` have
differentiable components at {lean}`n`. Where $`d\mu_x` is surjective, the shifting map
$`(x, n) \mapsto \mu(x) - \iota(n)`, read in a basis of {lean}`𝔤`, has a regular point at $`(x, n)`:
its derivative already sends $`(v, 0)` to $`d\mu_x(v)`. -/
theorem isRegularPoint_sub_of_surjective (h : σ.IsMomentMap a μ) (b : Basis κ ℝ 𝔤)
    {ι : N → Module.Dual ℝ 𝔤} {x : M} {n : N}
    (hι : MDifferentiableAt J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n)
    (hx : Function.Surjective (h.differential x)) :
    IsRegularPoint (I.prod J) 𝓘(ℝ, κ → ℝ)
      (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) (x, n) := by
  classical
  rw [isRegularPoint_iff]
  intro y
  obtain ⟨v, hv⟩ := hx (b.dualBasis.equivFun.symm y)
  refine ⟨(v, 0), funext fun i ↦ (h.mfderiv_sub_apply b hι v 0 i).trans ?_⟩
  -- The `ι`-term vanishes on the zero vector of `T_n N`, read as the zero of `κ → ℝ`.
  rw [sub_eq_self.2 (by rw [map_zero]; exact Pi.zero_apply i), h.mfderiv_components_apply, hv,
    ← Basis.dualBasis_equivFun]
  exact congrFun (b.dualBasis.equivFun.apply_symm_apply _) i

/-- The image under the first projection of the kernel of the derivative of the shifting map. At a
point $`(x, n)` of its zero level, if the tangent image of {lean}`ι` at {lean}`n` consists of the
coordinates of the tangent space $`\mathfrak{g} \cdot \iota(n)` of the coadjoint orbit, then the
first components of the kernel vectors of the derivative of the shifting map are the vectors that
$`d\mu_x` sends into $`\mathfrak{g} \cdot \mu(x)`. -/
private theorem exists_mem_ker_mfderiv_sub_iff (h : σ.IsMomentMap a μ) (b : Basis κ ℝ 𝔤)
    {ι : N → Module.Dual ℝ 𝔤} {x : M} {n : N}
    (hι : MDifferentiableAt J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n) (hxn : μ x = ι n)
    (hιT : Set.range (mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n) =
      Set.range fun Z : 𝔤 ↦ fun i ↦ (⁅Z, ι n⁆ : Module.Dual ℝ 𝔤) (b i))
    (v : TangentSpace I x) :
    (∃ w : TangentSpace J n, ∀ i, mfderiv (I.prod J) 𝓘(ℝ, κ → ℝ)
        (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) (x, n) (v, w) i = 0) ↔
      v ∈ (LinearMap.range (μ x).coadjointTangentMap).comap (h.differential x) := by
  simp only [h.mfderiv_sub_apply b hι, sub_eq_zero]
  rw [← h.exists_mfderiv_components_eq_iff b hxn hιT v]
  exact exists_congr fun _ ↦ funext_iff.symm

end IsMomentMap

/-! ### The zero level of the shifting map -/

namespace IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
  [CompleteSpace E] [CompleteSpace E']
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {κ : Type*} [Fintype κ] {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι : N → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-- *Zero is a regular value of the shifting map.* For a coadjoint-equivariant moment map of a Lie
group action, let {lean}`c` be a regular value of {lean}`μ`, and let $`\iota : N \to \mathfrak{g}^*`
take values in the coadjoint orbit of {lean}`c`, with differentiable components. Then zero is a
regular value of the shifting map $`(x, n) \mapsto \mu(x) - \iota(n)`, read in a basis of
$`\mathfrak{g}`. -/
theorem isRegularValue_sub (h : σ.IsEquivariantMomentMap μ)
    (hreg : ∀ y, μ y = c → Function.Surjective (h.toIsMomentMap.differential y))
    (b : Basis κ ℝ (GroupLieAlgebra I G))
    (hι : ∀ n, MDifferentiableAt J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n)
    (hιc : ∀ n, ∃ g : G, ι n = Lie.coadjointRepresentation ℝ I G g c) :
    IsRegularValue (I'.prod J) 𝓘(ℝ, κ → ℝ)
      (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) 0 := by
  refine isRegularValue_iff.2 fun p hp ↦ ?_
  obtain ⟨g, hg⟩ := hιc p.2
  exact h.toIsMomentMap.isRegularPoint_sub_of_surjective b (hι p.2)
    (h.differential_surjective_of_apply_eq hreg
      ((b.ext fun i ↦ sub_eq_zero.1 (congrFun hp i)).trans hg))

variable [I'.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E'']
  [IsManifold J ∞ N]

/-- *The tangent image of the zero level of the shifting map.* For a coadjoint-equivariant moment
map of a Lie group action, let {lean}`c` be a regular value of {lean}`μ`, and let
$`\iota : N \to \mathfrak{g}^*` be a smooth map into the coadjoint orbit of {lean}`c` whose tangent
image at each $`n` consists of the coordinates of the tangent space $`\mathfrak{g} \cdot \iota(n)`
of the orbit. Give the zero level of the shifting map $`(x, n) \mapsto \mu(x) - \iota(n)`, read in a
basis of $`\mathfrak{g}`, its regular-fibre manifold structure. Then the projection
$`(x, n) \mapsto x` of this zero level to {lean}`M` has tangent image
$`d\mu_x^{-1}(\mathfrak{g} \cdot \mu(x))` at $`(x, n)`. -/
theorem range_mfderiv_fst_sub (h : σ.IsEquivariantMomentMap μ)
    (hreg : ∀ y, μ y = c → Function.Surjective (h.toIsMomentMap.differential y))
    (b : Basis κ ℝ (GroupLieAlgebra I G))
    (hιs : ContMDiff J 𝓘(ℝ, κ → ℝ) ∞ (fun m i ↦ ι m (b i)))
    (hιc : ∀ n, ∃ g : G, ι n = Lie.coadjointRepresentation ℝ I G g c)
    (hιT : ∀ n, Set.range (mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n) =
      Set.range fun Z : GroupLieAlgebra I G ↦ fun i ↦ (⁅Z, ι n⁆ : Module.Dual ℝ _) (b i)) :
    letI := regularFiberChartedSpace (by simp) (h.toIsMomentMap.contMDiff_sub b hιs)
      BoundarylessManifold.isInteriorPoint
      (h.isRegularValue_sub hreg b (fun n ↦ (hιs n).mdifferentiableAt (by simp)) hιc)
    ∀ z : {p : M × N // (fun i ↦ μ p.1 (b i) - ι p.2 (b i)) = 0},
      LinearMap.range (mfderiv 𝓘(ℝ, Fin (finrank ℝ (E' × E'') - finrank ℝ (κ → ℝ)) → ℝ) I'
          (fun z : {p : M × N // (fun i ↦ μ p.1 (b i) - ι p.2 (b i)) = 0} ↦ z.val.1)
          z).toLinearMap =
        (LinearMap.range (μ z.val.1).coadjointTangentMap).comap
          (h.toIsMomentMap.differential z.val.1) := by
  have hΨ := h.toIsMomentMap.contMDiff_sub b hιs
  have hι : ∀ n, MDifferentiableAt J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n :=
    fun n ↦ (hιs n).mdifferentiableAt (by simp)
  have hregΨ := h.isRegularValue_sub hreg b hι hιc
  let := regularFiberChartedSpace (by simp) hΨ BoundarylessManifold.isInteriorPoint hregΨ
  have := isManifold_regularFiber (by simp) hΨ BoundarylessManifold.isInteriorPoint hregΨ
  have hemb := isSmoothEmbedding_coe_regularFiber (by simp) hΨ BoundarylessManifold.isInteriorPoint
    hregΨ
  have hker := range_mfderiv_coe_regularFiber (by simp) hΨ BoundarylessManifold.isInteriorPoint
    hregΨ
  intro z
  have hxn : μ z.val.1 = ι z.val.2 := b.ext fun i ↦ sub_eq_zero.1 (congrFun z.property i)
  have hval : MDifferentiableAt 𝓘(ℝ, Fin (finrank ℝ (E' × E'') - finrank ℝ (κ → ℝ)) → ℝ)
      (I'.prod J) Subtype.val z :=
    (hemb.contMDiff z).mdifferentiableAt (by simp)
  -- Write the projection as `Prod.fst ∘ Subtype.val` to apply the chain rule.
  rw [show (fun z : {p : M × N // (fun i ↦ μ p.1 (b i) - ι p.2 (b i)) = 0} ↦ z.val.1) =
      Prod.fst ∘ Subtype.val from rfl, mfderiv_comp z mdifferentiableAt_fst hval, mfderiv_fst]
  ext v
  rw [← h.toIsMomentMap.exists_mem_ker_mfderiv_sub_iff b (hι _) hxn (hιT _)]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  -- The tangent image of the zero level is the kernel of the derivative of the shifting map, and
  -- membership in that kernel is the vanishing of each coordinate.
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨(mfderiv _ (I'.prod J) Subtype.val z ξ).2, ?_⟩
    have hξ : mfderiv _ (I'.prod J) Subtype.val z ξ ∈
        (mfderiv (I'.prod J) 𝓘(ℝ, κ → ℝ) _ z.val).ker := hker z ▸ LinearMap.mem_range_self _ ξ
    rw [LinearMap.mem_ker] at hξ
    exact fun i ↦ congrFun hξ i
  · rintro ⟨w, hw⟩
    have hw' : mfderiv (I'.prod J) 𝓘(ℝ, κ → ℝ)
        (fun p : M × N ↦ fun i ↦ μ p.1 (b i) - ι p.2 (b i)) z.val (v, w) = 0 := funext hw
    have hmem := LinearMap.mem_ker.2 hw'
    rw [← hker z] at hmem
    obtain ⟨ξ, hξ⟩ := hmem
    exact ⟨ξ, congrArg Prod.fst hξ⟩

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- *The zero level of the shifting map projects coisotropically to {lean}`M`.* For a nondegenerate
form and a coadjoint-equivariant moment map of a Lie group action, let {lean}`c` be a regular value
of {lean}`μ`, and let $`\iota : N \to \mathfrak{g}^*` be a smooth map into the coadjoint orbit of
{lean}`c` whose tangent image at each $`n` consists of the coordinates of the tangent space
$`\mathfrak{g} \cdot \iota(n)` of the orbit, such as the orbit map $`G / G_c \to \mathfrak{g}^*`.
Give the zero level of the shifting map $`(x, n) \mapsto \mu(x) - \iota(n)`, read in a basis of
$`\mathfrak{g}`, its regular-fibre manifold structure. Then the projection $`(x, n) \mapsto x` of
this zero level to {lean}`M`, whose image is the preimage $`\mu^{-1}(\iota(N))`, is a coisotropic
map. -/
theorem isCoisotropicMap_fst_sub (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hreg : ∀ y, μ y = c → Function.Surjective (h.toIsMomentMap.differential y))
    (b : Basis κ ℝ (GroupLieAlgebra I G))
    (hιs : ContMDiff J 𝓘(ℝ, κ → ℝ) ∞ (fun m i ↦ ι m (b i)))
    (hιc : ∀ n, ∃ g : G, ι n = Lie.coadjointRepresentation ℝ I G g c)
    (hιT : ∀ n, Set.range (mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n) =
      Set.range fun Z : GroupLieAlgebra I G ↦ fun i ↦ (⁅Z, ι n⁆ : Module.Dual ℝ _) (b i)) :
    letI := regularFiberChartedSpace (by simp) (h.toIsMomentMap.contMDiff_sub b hιs)
      BoundarylessManifold.isInteriorPoint
      (h.isRegularValue_sub hreg b (fun n ↦ (hιs n).mdifferentiableAt (by simp)) hιc)
    hσ.IsCoisotropicMap 𝓘(ℝ, Fin (finrank ℝ (E' × E'') - finrank ℝ (κ → ℝ)) → ℝ)
      (fun z : {p : M × N // (fun i ↦ μ p.1 (b i) - ι p.2 (b i)) = 0} ↦ z.val.1) := by
  let := regularFiberChartedSpace (by simp) (h.toIsMomentMap.contMDiff_sub b hιs)
    BoundarylessManifold.isInteriorPoint
    (h.isRegularValue_sub hreg b (fun n ↦ (hιs n).mdifferentiableAt (by simp)) hιc)
  exact h.toIsMomentMap.isCoisotropicMap_of_range_mfderiv_eq hσ
    (fun z ↦ h.momentCocycle_eq_zero z.val.1) (h.range_mfderiv_fst_sub hreg b hιs hιc hιT)

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
