/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Analysis.Normed.Lp.BoundedContinuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Left translation on $`\mathcal{l}^p` of a group action

Let a group $`G` act on a type $`X`. Left translation of sequences,

```
(L_g u)(x) = u (g⁻¹ • x),        L_g L_h = L_(g * h),
```

reindexes $`\mathcal{l}^p(X, E)` along the permutation {name}`MulAction.toPerm` of $`g` and
therefore defines, for $`1 \le p`, a group homomorphism {forward}`lp.leftTranslation` (with
explicit arguments $`p` and 𝕜) from $`G` to the group of 𝕜-linear isometric equivalences of
$`\mathcal{l}^p(X, E)` with itself.
On point masses it satisfies
$`L_g(\operatorname{single}(p, x, v)) = \operatorname{single}(p, g \cdot x, v)`, on finitely
supported probabilities {forward_lean}`(s : Convexity.StdSimplex ℝ X)` it agrees with
$`\operatorname{map}(g \cdot \cdot, s)`, and it preserves coordinate sums $`\sum_x u(x)`.

When $`X` is a topological space on which $`G` acts continuously, the isometric inclusion
{name}`BoundedContinuousFunction.toLpInfty` intertwines precomposition by $`g^{-1} \cdot \cdot` with
{forward}`lp.leftTranslation` at exponent $`\infty` over 𝕜, applied to $`g`, and the duality pairing
{name}`lp.bcfPairing` satisfies $`\langle L_g u, f\rangle = \langle u, f (g \cdot \cdot)\rangle`
(hence $`\langle L_g u, L_g f\rangle = \langle u, f\rangle`). Specializing to $`X = G` gives the
sequence-space counterpart of
{name (scope := "TauCeti.MeasureTheory.Function.Lp.LeftTranslation")}`MeasureTheory.Lp.leftTranslation`
on counting measure, without any measurability assumptions.

## Main definitions

* {forward}`lp.leftTranslation` (at exponent $`p`, over 𝕜): left translation $`g \mapsto L_g` on
  $`\ell^p(X, E)`, as a group homomorphism into linear isometry equivalences.

## Main results

* {forward}`lp.leftTranslation_single`:
  $`L_g(\operatorname{single}(p, x, v)) = \operatorname{single}(p, g \cdot x, v)`.
* {forward}`lp.leftTranslation_stdSimplex_toLp`:
  $`L_g(\operatorname{toLp}_p(s)) = \operatorname{toLp}_p(\operatorname{map}(g \cdot \cdot, s))`.
* {forward}`lp.tsum_leftTranslation`: left translation preserves $`\sum_x u(x)`.
* {forward}`lp.norm_leftTranslation_one_sub`:
  $`\|L_g u - u\|_1 = \sum_x \|u(g^{-1} \cdot x) - u(x)\|`.
* {forward}`lp.bcfPairing_leftTranslation`:
  $`\langle L_g u, f\rangle = \langle u, f (g \cdot \cdot)\rangle`.
-/

public section

noncomputable section

open scoped ENNReal BoundedContinuousFunction

namespace lp

section MulAction

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜]
  {G X E : Type*} [Group G] [MulAction G X] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Left translation $`g \mapsto L_g` on {lean}`lp (fun _ : X ↦ E) p` for a group {lean}`G` acting
on {lean}`X`, where $`(L_g u)(x) = u (g^{-1} \cdot x)`, as a group homomorphism into linear isometry
equivalences. -/
def leftTranslation : G →* (lp (fun _ : X ↦ E) p ≃ₗᵢ[𝕜] lp (fun _ : X ↦ E) p) where
  toFun g := LinearIsometryEquiv.lpCongrLeft p 𝕜 E (MulAction.toPerm g)
  map_one' := by
    ext u x
    simp
  map_mul' g h := by
    ext u x
    simp [mul_smul]

variable {p 𝕜}

theorem leftTranslation_eq_lpCongrLeft (g : G) :
    leftTranslation p 𝕜 (X := X) (E := E) g =
      LinearIsometryEquiv.lpCongrLeft p 𝕜 E (MulAction.toPerm g) := by
  rfl

theorem coeFn_leftTranslation (g : G) (u : lp (fun _ : X ↦ E) p) :
    ⇑(leftTranslation p 𝕜 g u) = fun x ↦ u (g⁻¹ • x) := by
  ext x
  simp [leftTranslation_eq_lpCongrLeft]

@[simp]
theorem leftTranslation_apply (g : G) (u : lp (fun _ : X ↦ E) p) (x : X) :
    leftTranslation p 𝕜 g u x = u (g⁻¹ • x) := by
  simp [leftTranslation_eq_lpCongrLeft]

/-- The inverse of left translation by {lean}`g` is left translation by $`g^{-1}`. -/
theorem leftTranslation_symm (g : G) :
    (leftTranslation p 𝕜 (X := X) (E := E) g).symm = leftTranslation p 𝕜 g⁻¹ := by
  rw [map_inv, LinearIsometryEquiv.inv_def]

@[simp]
theorem leftTranslation_symm_apply (g : G) (u : lp (fun _ : X ↦ E) p) (x : X) :
    (leftTranslation p 𝕜 g).symm u x = u (g • x) := by
  rw [leftTranslation_symm, leftTranslation_apply, inv_inv]

/-- Left translation by {lean}`g` sends the coordinate vector $`\operatorname{single}(p, x, v)` to
$`\operatorname{single}(p, g \cdot x, v)`. -/
@[simp]
theorem leftTranslation_single [DecidableEq X] (g : G) (x : X) (v : E) :
    leftTranslation p 𝕜 g (lp.single p x v) = lp.single p (g • x) v :=
  LinearIsometryEquiv.lpCongrLeft_single (MulAction.toPerm g) x v

@[simp]
theorem leftTranslation_symm_single [DecidableEq X] (g : G) (x : X) (v : E) :
    (leftTranslation p 𝕜 g).symm (lp.single p x v) = lp.single p (g⁻¹ • x) v := by
  rw [leftTranslation_symm, leftTranslation_single]

/-- Left translation preserves the series sum of coordinates. -/
theorem tsum_leftTranslation (g : G) (u : lp (fun _ : X ↦ E) p) :
    ∑' x, leftTranslation p 𝕜 g u x = ∑' x, u x := by
  simp_rw [leftTranslation_apply]
  exact (MulAction.toPerm g⁻¹).tsum_eq ⇑u

/-- Left translation of {lean}`Finsupp.toLp p f` pushes {lean}`f : X →₀ E` forward along
$`g \cdot \cdot`. -/
theorem leftTranslation_finsupp_toLp (g : G) (f : X →₀ E) :
    leftTranslation p 𝕜 g (Finsupp.toLp p f) = Finsupp.toLp p (f.mapDomain (g • ·)) := by
  simp_rw [← MulAction.toPerm_apply g, Finsupp.toLp_mapDomain_equiv (MulAction.toPerm g) f]
  rw [leftTranslation_eq_lpCongrLeft, LinearIsometryEquiv.coe_lpCongrLeft]

/-- Left translation preserves and reflects the pointwise order on $`\mathcal{l}^p`. -/
@[simp]
theorem coeFn_leftTranslation_le_coeFn_leftTranslation_iff [LE E] (g : G)
    {u v : lp (fun _ : X ↦ E) p} :
    ⇑(leftTranslation p 𝕜 g u) ≤ ⇑(leftTranslation p 𝕜 g v) ↔ ⇑u ≤ ⇑v := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ by simpa using h (g⁻¹ • x)⟩
  simpa using h (g • x)

/-- Left translation preserves and reflects pointwise nonnegativity on $`\mathcal{l}^p`. -/
@[simp]
theorem coeFn_leftTranslation_nonneg_iff [LE E] (g : G) {u : lp (fun _ : X ↦ E) p} :
    0 ≤ ⇑(leftTranslation p 𝕜 g u) ↔ 0 ≤ ⇑u :=
  ⟨fun h x ↦ by simpa using h (g • x), fun h x ↦ by simpa using h (g⁻¹ • x)⟩

/-- Left translation preserves pointwise nonnegativity on $`\mathcal{l}^p`. -/
theorem coeFn_leftTranslation_nonneg [LE E] (g : G) {u : lp (fun _ : X ↦ E) p} (hu : 0 ≤ ⇑u) :
    0 ≤ ⇑(leftTranslation p 𝕜 g u) :=
  (coeFn_leftTranslation_nonneg_iff g).2 hu

end MulAction

section Specializations

variable {G X : Type*} [Group G] [MulAction G X]

/-- The $`\mathcal{l}^1` norm of $`L_g u - u` is {lean}`∑' x, ‖u (g⁻¹ • x) - u x‖`. -/
theorem norm_leftTranslation_one_sub {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (g : G) (u : lp (fun _ : X ↦ E) 1) :
    ‖leftTranslation 1 𝕜 g u - u‖ = ∑' x, ‖u (g⁻¹ • x) - u x‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) (leftTranslation 1 𝕜 g u - u)

/-- Left translation fixes the constant sequence $`1` in $`\ell^\infty`. -/
@[simp]
theorem leftTranslation_one {𝕜 B : Type*} [NormedRing 𝕜] [NormedRing B] [NormOneClass B]
    [Module 𝕜 B] [IsBoundedSMul 𝕜 B] (g : G) :
    leftTranslation ∞ 𝕜 g (1 : lp (fun _ : X ↦ B) ∞) = 1 := by
  ext x
  simp

/-- Left translation of {lean}`s.toLp p` pushes {lean}`(s : Convexity.StdSimplex ℝ X)` forward along
$`g \cdot \cdot`.
-/
theorem leftTranslation_stdSimplex_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : G)
    (s : Convexity.StdSimplex ℝ X) :
    leftTranslation p ℝ g (s.toLp p) = (s.map (g • ·)).toLp p := by
  simpa [Convexity.StdSimplex.toLp_def] using
    leftTranslation_finsupp_toLp (p := p) (𝕜 := ℝ) g s.weights

end Specializations

section BoundedContinuous

variable {G X E : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  [NormedAddCommGroup E]

/-- {name}`BoundedContinuousFunction.toLpInfty` intertwines precomposition by $`g^{-1} \cdot \cdot`
with {forward}`lp.leftTranslation` at exponent $`\infty` over 𝕜, applied to $`g`. -/
theorem leftTranslation_toLpInfty {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (g : G) (f : X →ᵇ E) :
    leftTranslation ∞ 𝕜 g (BoundedContinuousFunction.toLpInfty 𝕜 f) =
      BoundedContinuousFunction.toLpInfty 𝕜
        (f.compContinuous ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩) := by
  ext x
  simp

/-- Pairing $`L_g u` in $`\mathcal{l}^1(X, \mathbb{k})` with {lean}`f : X →ᵇ E` equals pairing
{lean}`u` with $`x \mapsto f (g \cdot x)`. -/
theorem bcfPairing_leftTranslation {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] (g : G) (u : lp (fun _ : X ↦ 𝕜) 1) (f : X →ᵇ E) :
    bcfPairing 𝕜 X E (leftTranslation 1 𝕜 g u) f =
      bcfPairing 𝕜 X E u (f.compContinuous ⟨(g • ·), continuous_const_smul g⟩) := by
  simp only [bcfPairing_apply, leftTranslation_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  rw [← (MulAction.toPerm g).tsum_eq]
  simp

/-- Pairing $`L_g u` with the left translate $`x \mapsto f (g^{-1} \cdot x)` equals pairing
{lean}`u` with {lean}`f`. -/
@[simp]
theorem bcfPairing_leftTranslation_compContinuous_inv_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [CompleteSpace E] (g : G) (u : lp (fun _ : X ↦ 𝕜) 1) (f : X →ᵇ E) :
    bcfPairing 𝕜 X E (leftTranslation 1 𝕜 g u)
        (f.compContinuous ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩) =
      bcfPairing 𝕜 X E u f := by
  rw [bcfPairing_leftTranslation]
  congr 1
  ext x
  simp

end BoundedContinuous

/-- On a group {lean}`G` with separately continuous multiplication,
{name}`BoundedContinuousFunction.toLpInfty` intertwines precomposition with
{lean}`ContinuousMap.mulLeft g⁻¹` and {forward}`lp.leftTranslation` at exponent $`\infty` over 𝕜,
applied to $`g`. -/
theorem leftTranslation_toLpInfty_mulLeft {G E 𝕜 : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (g : G) (f : G →ᵇ E) :
    leftTranslation ∞ 𝕜 g (BoundedContinuousFunction.toLpInfty 𝕜 f) =
      BoundedContinuousFunction.toLpInfty 𝕜 (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) :=
  leftTranslation_toLpInfty (X := G) g f

end lp
