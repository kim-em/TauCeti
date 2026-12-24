/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Manifold.RegularValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential and the rank of the orbit map of a Lie group action

Let a Lie group $`G` with Lie algebra $`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)` act
smoothly on the left on a manifold $`M`, and fix $`x \in M`. This file computes the differential of
the *orbit map* $`h \mapsto h \cdot x` at an arbitrary point $`g \in G`, not only at the identity,
where it is the evaluation $`\xi \mapsto \xi_M(x)` of the fundamental vector fields.

Every tangent vector at $`g` is the value $`\xi^R(g)` of a unique right-invariant vector field
({name (scope := "TauCeti.Geometry.Lie.RightInvariantVectorField")}`TauCeti.bijective_mulRightInvariantVectorField`),
with $`\xi = d(R_{g^{-1}}) w`, and the orbit map carries $`\xi^R` to $`\xi_M`
({name}`TauCeti.mfderiv_smul_mulRightInvariantVectorField`). Hence

$`d(h \mapsto h \cdot x)_g (\xi^R(g)) = \xi_M(g \cdot x)`,

so up to the linear isomorphism $`\xi \mapsto \xi^R(g)` the differential at $`g` is the evaluation
of the fundamental fields at $`g \cdot x`. Its image is the orbit tangent space
$`T_{g \cdot x}(G \cdot x) = \{\xi_M(g \cdot x)\}`, and its kernel is the right translate of the
isotropy algebra $`\mathfrak{g}_{g \cdot x}`.

Along an orbit the isotropy algebras are conjugate,
$`\mathfrak{g}_{g \cdot x} = \operatorname{Ad}_g \mathfrak{g}_x`
({name}`TauCeti.isotropy_fundamental_smul`), and the orbit tangent spaces correspond under the
differential of $`y \mapsto g \cdot y` ({name}`TauCeti.orbitTangent_fundamental_smul`). So the *rank
of the orbit map* is constant on $`G`: for finite-dimensional $`G`,

$`\operatorname{rank} d(h \mapsto h \cdot x)_g + \dim \mathfrak{g}_x = \dim \mathfrak{g}`.

In particular the differential of the orbit map is injective at one point, equivalently at every
point, exactly when $`\mathfrak{g}_x = 0`, that is when the action is locally free at $`x`; and it
is surjective at one point, equivalently at every point, exactly when the fundamental vector fields
span $`T_x M`. For finite-dimensional $`G` and $`M` these are the conditions for the orbit map to be
an immersion, respectively a submersion.

## Main results

* {forward}`TauCeti.mfderiv_smul_const_apply`: the differential of the orbit map at $`g` is that of
  the orbit map of $`g \cdot x` at the identity, precomposed with the differential of right
  translation by $`g^{-1}`.
* {forward}`TauCeti.mfderiv_smul_apply`: the differential of the action map
  $`(h, y) \mapsto h \cdot y` at $`(g, x)`.
* {forward}`TauCeti.range_mfderiv_smul_const`: the image of the differential of the orbit map at
  $`g` is the orbit tangent space at $`g \cdot x`.
* {forward}`TauCeti.mfderiv_smul_const_mulRightInvariantVectorField_eq_zero_iff`: its kernel
  consists of the values $`\xi^R(g)` with $`\xi \in \mathfrak{g}_{g \cdot x}`.
* {forward}`TauCeti.finrank_range_mfderiv_smul_const_add_finrank_isotropy`: *the rank of the orbit
  map*, $`\operatorname{rank} d(h \mapsto h \cdot x)_g + \dim \mathfrak{g}_x = \dim \mathfrak{g}`.
* {forward}`TauCeti.injective_mfderiv_smul_const_iff`: the differential at $`g` is injective exactly
  when $`\mathfrak{g}_x = 0`.
* {forward}`TauCeti.surjective_mfderiv_smul_const_iff`: it is surjective exactly when the orbit
  tangent space at $`x` is all of $`T_x M`.
* {forward}`TauCeti.finrank_range_mfderiv_smul_const_eq_zero_of_forall_smul_eq`: the orbit map of a
  point fixed by the whole group has rank $`0`.
* {forward}`TauCeti.mfderiv_fundamentalVectorField_eq_zero`,
  {forward}`TauCeti.orbitTangent_fundamental_le_ker_mfderiv`, and
  {forward}`TauCeti.ker_mfderiv_eq_orbitTangent_fundamental`: fundamental vector fields are vertical
  along locally orbit-invariant maps $`p : M \to Q` (with no differentiability assumption needed on
  $`p`), and $`\ker dp_x = \mathfrak{g} \cdot x` when $`x` is locally free, $`dp_x` is surjective,
  and $`\dim Q + \dim G = \dim M`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Chapter 7 (the equivariant
  rank theorem, which makes orbit maps of constant rank) and Chapter 20 (infinitesimal
  generators).
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition, §9.3
  (orbit tangent spaces and isotropy algebras).
-/

public section

noncomputable section

open Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### The differential of the orbit map -/

section Differential

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I 1 G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [ContMDiffSMul I I' 1 G M]

/-- The derivative at {lean}`g` of the orbit map of {lean}`x` is that of the orbit map of
$`g \cdot x` at the identity, precomposed with the derivative of right translation by $`g^{-1}`. -/
theorem mfderiv_smul_const_apply (g : G) (x : M) (v : TangentSpace I g) :
    mfderiv I I' (fun h : G ↦ h • x) g v =
      mfderiv I I' (fun h : G ↦ h • g • x) 1 (mfderiv I I (· * g⁻¹) g v) := by
  have hfun : (fun h : G ↦ h • x) = (fun h : G ↦ h • g • x) ∘ ((· * g⁻¹) : G → G) :=
    funext fun h ↦ by simp [mul_smul]
  rw [hfun]
  exact mfderiv_comp_apply_of_eq g
    (ContMDiffSMul.mdifferentiableAt_smul_const one_ne_zero (g • x) 1)
    (mdifferentiableAt_mul_right (a := g⁻¹)) (mul_inv_cancel g) v

/-- *The differential of the action map.* At $`(g, x)` the differential of
$`(h, y) \mapsto h \cdot y` sends $`(v, u)` to
$`d(g \cdot \cdot)_x (\xi_M(x)) + d(g \cdot \cdot)_x u`, where $`\xi = d(L_{g^{-1}})_g v` is the
left translate of {lean}`v` to the Lie algebra. -/
theorem mfderiv_smul_apply (g : G) (x : M) (v : TangentSpace (I.prod I') (g, x)) :
    mfderiv (I.prod I') I' (fun q : G × M ↦ q.1 • q.2) (g, x) v =
      mfderiv I' I' (fun y : M ↦ g • y) x
          (fundamentalVectorField (I := I) (G := G) I' (mfderiv I I (g⁻¹ * ·) g v.1) x) +
        mfderiv I' I' (fun y : M ↦ g • y) x v.2 := by
  -- The partial derivative in `g` is the orbit map, applied to the invariant field of `θ_g v`.
  have h₁ := (congrArg (mfderiv I I' (fun h : G ↦ h • x) g)
    (mulInvariantVectorField_mfderiv_inv_mul (g := g) v.1)).symm.trans
    (mfderiv_smul_mulInvariantVectorField (I' := I') (mfderiv I I (g⁻¹ * ·) g v.1) g x)
  rw [mfderiv_prod_eq_add_apply
    ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := 1)).mdifferentiableAt one_ne_zero),
    ← h₁]

omit [ContMDiffMul I 1 G] [ContMDiffSMul I I' 1 G M] in
/-- *The orbit map of a fixed point has rank zero.* If every element of the group fixes {lean}`x`,
the orbit map $`h \mapsto h \cdot x` is constant, so its differential vanishes at every point
{lean}`g`. -/
theorem finrank_range_mfderiv_smul_const_eq_zero_of_forall_smul_eq {x : M}
    (hx : ∀ g : G, g • x = x) (g : G) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I I' (fun h : G ↦ h • x) g).toLinearMap) = 0 := by
  have h0 : mfderiv I I' (fun h : G ↦ h • x) g = 0 :=
    ((hasMFDerivAt_const x g).congr_of_eventuallyEq (Eventually.of_forall hx)).mfderiv
  rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]

omit [ContMDiffMul I 1 G] [ContMDiffSMul I I' 1 G M] in
/-- *Fundamental vector fields are vertical along orbit-invariant maps.* If $`p : M \to Q` is
constant on the local orbit $`\{g \cdot x \mid g \text{ near } 1\}`, then $`dp_x` annihilates every
fundamental vector $`\xi_M(x)`. No differentiability hypothesis on {lean}`p` or the action is
required: where either map fails to be differentiable, the corresponding derivative is $`0`. -/
theorem mfderiv_fundamentalVectorField_eq_zero
    {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ]
    {HQ : Type*} [TopologicalSpace HQ] {JQ : ModelWithCorners 𝕜 EQ HQ}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {p : M → Q} {x : M}
    (hinv : ∀ᶠ g in 𝓝 (1 : G), p (g • x) = p x) (ξ : GroupLieAlgebra I G) :
    mfderiv I' JQ p x (fundamentalVectorField I' ξ x) = 0 := by
  have hle := range_mfderiv_le_ker_mfderiv_of_eventually_eq (I := I') (J := JQ) (K := I)
    (f := p) (g := fun g : G ↦ g • x) (p := (1 : G)) (y := p x) hinv
  rw [one_smul] at hle
  rw [fundamentalVectorField_apply]
  exact hle (LinearMap.mem_range_self _ ξ)

end Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

attribute [local instance] lieGroupOne
attribute [local instance] contMDiffSMulOneOfInfty

section CompleteSpace

variable [CompleteSpace E']

/-- *The image of the differential of the orbit map* at {lean}`g` is the orbit tangent space at
$`g \cdot x`, spanned by the values of the fundamental vector fields. -/
theorem range_mfderiv_smul_const (x : M) (g : G) :
    LinearMap.range (mfderiv I I' (fun h : G ↦ h • x) g).toLinearMap =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent (g • x) := by
  ext v
  simp only [LinearMap.mem_range, InfinitesimalAction.mem_orbitTangent_iff,
    InfinitesimalAction.fundamental_apply, ContinuousLinearMap.coe_coe]
  constructor
  · -- Every tangent vector at `g` is the value at `g` of a right-invariant field.
    rintro ⟨w, rfl⟩
    obtain ⟨ξ, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I) g).surjective w
    exact ⟨ξ, (mfderiv_smul_mulRightInvariantVectorField ξ g x).symm⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, mfderiv_smul_mulRightInvariantVectorField ξ g x⟩

/-- *The kernel of the differential of the orbit map* at {lean}`g`: the value $`\xi^R(g)` of the
right-invariant field generated by {lean}`ξ` is killed exactly when {lean}`ξ` lies in the isotropy
algebra of $`g \cdot x`. Since every tangent vector at {lean}`g` is such a value
({name (scope := "TauCeti.Geometry.Lie.RightInvariantVectorField")}`TauCeti.bijective_mulRightInvariantVectorField`),
the kernel is the right translate $`d(R_g) \mathfrak{g}_{g \cdot x}`. -/
theorem mfderiv_smul_const_mulRightInvariantVectorField_eq_zero_iff (x : M) (g : G)
    (ξ : GroupLieAlgebra I G) :
    mfderiv I I' (fun h : G ↦ h • x) g (mulRightInvariantVectorField ξ g) = 0 ↔
      ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy (g • x) := by
  rw [mfderiv_smul_mulRightInvariantVectorField, InfinitesimalAction.mem_isotropy_iff,
    InfinitesimalAction.fundamental_apply]

/-- The image of the differential of the orbit map has the dimension of the orbit tangent space at
{lean}`x`, at every point {lean}`g` of the group. -/
theorem finrank_range_mfderiv_smul_const (x : M) (g : G) :
    Module.finrank ℝ (LinearMap.range (mfderiv I I' (fun h : G ↦ h • x) g).toLinearMap) =
      Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) := by
  rw [range_mfderiv_smul_const, finrank_orbitTangent_fundamental_smul]

/-- *The rank of the orbit map.* At every point {lean}`g` of a finite-dimensional Lie group, the
rank of the differential of the orbit map $`h \mapsto h \cdot x` is
$`\dim \mathfrak{g} - \dim \mathfrak{g}_x`. -/
theorem finrank_range_mfderiv_smul_const_add_finrank_isotropy [FiniteDimensional ℝ E] (x : M)
    (g : G) :
    Module.finrank ℝ (LinearMap.range (mfderiv I I' (fun h : G ↦ h • x) g).toLinearMap) +
        Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) =
      Module.finrank ℝ (GroupLieAlgebra I G) := by
  rw [finrank_range_mfderiv_smul_const]
  exact InfinitesimalAction.finrank_orbitTangent_add_finrank_isotropy _ x

/-- *The differential of the orbit map is injective exactly where the action is locally free.* The
differential of $`h \mapsto h \cdot x` at any point {lean}`g` is injective exactly when the isotropy
algebra $`\mathfrak{g}_x` vanishes. -/
theorem injective_mfderiv_smul_const_iff (x : M) (g : G) :
    Injective (mfderiv I I' (fun h : G ↦ h • x) g) ↔
      (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  -- Up to the bijection `ξ ↦ ξ^R(g)`, the differential at `g` is evaluation at `g • x`.
  rw [← isotropy_smul_eq_bot_iff (g := g), InfinitesimalAction.isotropy_eq_bot_iff,
    ← Injective.of_comp_iff' _ (bijective_mulRightInvariantVectorField (I := I) g)]
  congr! 1
  ext ξ
  rw [comp_apply, mfderiv_smul_mulRightInvariantVectorField, InfinitesimalAction.eval_apply,
    InfinitesimalAction.fundamental_apply]

/-- *The differential of the orbit map is surjective exactly where the fundamental fields span.* The
differential of $`h \mapsto h \cdot x` at any point {lean}`g` is surjective exactly when the orbit
tangent space at {lean}`x` is the whole tangent space $`T_x M`. -/
theorem surjective_mfderiv_smul_const_iff (x : M) (g : G) :
    Surjective (mfderiv I I' (fun h : G ↦ h • x) g) ↔
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x = ⊤ := by
  rw [← orbitTangent_fundamental_smul_eq_top_iff g, ← range_mfderiv_smul_const,
    LinearMap.range_eq_top, ContinuousLinearMap.coe_coe]

end CompleteSpace

section VerticalKernel

variable {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {JQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- The orbit tangent space $`\mathfrak{g} \cdot x` is contained in the kernel of $`dp_x` whenever
{lean}`p` is locally invariant along the orbit of {lean}`x`. No differentiability assumption on
{lean}`p` is needed. -/
theorem orbitTangent_fundamental_le_ker_mfderiv [CompleteSpace E'] {p : M → Q} {x : M}
    (hinv : ∀ᶠ g in 𝓝 (1 : G), p (g • x) = p x) :
    (InfinitesimalAction.fundamental I G I' M).orbitTangent x ≤ (mfderiv I' JQ p x).ker := by
  have hle := range_mfderiv_le_ker_mfderiv_of_eventually_eq (I := I') (J := JQ) (K := I)
    (f := p) (g := fun g : G ↦ g • x) (p := (1 : G)) (y := p x) hinv
  rw [range_mfderiv_smul_const, one_smul] at hle
  exact hle

/-- *Vertical kernel by dimension counting.* If $`p : M \to Q` is locally invariant along the orbit
of a locally free point {lean}`x`, and has surjective differential $`dp_x` onto a target model of
complementary dimension $`\dim EQ + \dim E = \dim E'`, then $`\ker dp_x = \mathfrak{g} \cdot x`. -/
theorem ker_mfderiv_eq_orbitTangent_fundamental [FiniteDimensional ℝ E'] {p : M → Q} {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (hinv : ∀ᶠ g in 𝓝 (1 : G), p (g • x) = p x)
    (hsurj : Surjective (mfderiv I' JQ p x))
    (hdim : Module.finrank ℝ EQ + Module.finrank ℝ E = Module.finrank ℝ E') :
    (mfderiv I' JQ p x).ker = (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hreg : IsRegularPoint I' JQ p ((1 : G) • x) := by rwa [one_smul, isRegularPoint_iff]
  have heq := hreg.range_mfderiv_eq_ker_mfderiv (K := I) (g := fun h : G ↦ h • x) (p := (1 : G))
    (y := p x) hinv ((injective_mfderiv_smul_const_iff x 1).2 hx) (by omega)
  rw [range_mfderiv_smul_const, one_smul] at heq
  exact heq.symm

end VerticalKernel

end TauCeti
