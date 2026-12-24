/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Trace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of the mixed semiclassical Sobolev norms on the fibres of a tube

Let $`B` and $`E` be finite-dimensional real inner product spaces, of dimensions $`m` and $`n`, and
let $`V` be a subspace of $`E`. In the tube $`B \times E`, with the Euclidean norm of
{forward_lean}`WithLp 2 (B × E)`, take the normal subspace $`0 \times V` (the image of $`V`
under {name}`WithLp.inrL2`): the directions of the base $`B` are horizontal, unscaled, and those
of $`V` are normal, scaled by $`h`. Restricting a field $`u` on the tube to the
fibre $`\{b\} \times E` over a point $`b` of the base loses $`m` derivatives and no power of $`h` in
the mixed semiclassical Sobolev norms $`\|\cdot\|_{j,h,V}`
({name}`Submodule.mixedSemiclassicalSobolevNorm`): for $`u` compactly supported of class $`C^{j+m}`,

$`\|u(b, \cdot)\|_{j,h,V} \le C(j, m) \|u\|_{j+m,h,0\times V}`,
$`C(j, m) = \prod_{i < m} (j + i + 1) 2^{j+i+2}`

({forward}`Submodule.mixedSemiclassicalSobolevNorm_fiber_le`). The constant depends only on $`j` and
$`m`, not on $`h`, $`b` or $`u`, and the normal volume $`h^{\dim V}` is the same on both sides.

The proof is by induction on $`m`. A unit vector $`e` of $`B` splits it isometrically as
$`\mathbb{R} \times (\mathbb{R} \cdot e)^{\perp}` ({name}`Submodule.orthogonalDecomposition`), and
so the tube as $`\mathbb{R} \times ((\mathbb{R} \cdot e)^{\perp} \times E)`, with the normal
subspace carried to $`0 \times (0 \times V)`. The mixed norms are invariant under such isometries
({name}`Submodule.mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv`). The trace on the tangent
hyperplane $`\{a\} \times ((\mathbb{R} \cdot e)^{\perp} \times E)` loses one derivative
({name}`Submodule.mixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2`), and the induction
hypothesis applies on the tube $`(\mathbb{R} \cdot e)^{\perp} \times E` of base dimension $`m - 1`.

For $`V = E` every direction of the fibre is normal, and the mixed norm on the fibre is the
isotropic semiclassical norm ({forward}`TauCeti.semiclassicalSobolevNorm_fiber_le`), which in the
rescaled coordinate $`w = y / h` is the unscaled Sobolev norm of $`w \mapsto u(b, h w)`
({name}`TauCeti.semiclassicalSobolevNorm_eq_comp_smul`). For a tube around a pseudoholomorphic curve
in a four-manifold, with $`B` and $`E` the tangent and normal planes and $`h = (2r)^{-1/2}`, this
restricts fields controlled in the tube norms of Taubes's large-parameter analysis to plane fields
on the normal fibres, the fields of the plane vortex equations.

The uniformly local mixed norms $`\|\cdot\|_{j,h,V,\eta}`
({name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`) have the same fibre trace, with the
cutoff $`\eta` restricted to $`\{0\} \times E`: the normal dilation fixes the horizontal coordinate
of $`(b, y) - (b, x) = (0, y - x)`, so localizing the trace about $`x \in E` is tracing the
localization about $`(b, x)`
({forward}`Submodule.mixedSemiclassicalSobolevNorm_localization_fiber_le`), and

$`\|f(b, \cdot)\|_{j,h,V,\eta(0, \cdot)} \le C(j, m) \|f\|_{j+m,h,0\times V,\eta}`

({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_fiber_le`), with no compact support
needed for $`f`.

## Main results

* {forward}`Submodule.mixedSemiclassicalSobolevNorm_fiber_le`: the fibre trace for the mixed norms,
  uniformly in $`h`.
* {forward}`TauCeti.semiclassicalSobolevNorm_fiber_le`: the fibre trace into the isotropic
  semiclassical norm of the fibre.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_localization_fiber_le`: centre by centre, the
  localization of the fibre trace about $`x` is bounded by the localization of $`f` about $`(b, x)`.
* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_fiber_le`: the fibre trace for the
  uniformly local mixed norms.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §5.5 (traces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace Submodule

open MeasureTheory Module Finset

section Fiber

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Over a trivial base the fibre is the whole tube. -/
private theorem mixedSemiclassicalSobolevNorm_fiber_eq_of_subsingleton (V : Submodule ℝ E)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B] [Subsingleton B] (j : ℕ) (h : ℝ)
    (u : WithLp 2 (B × E) → F) (b : B) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) =
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm j h u := by
  -- With a trivial base, `y ↦ (0, y)` identifies `E` with the tube.
  let : Unique B := uniqueOfSubsingleton 0
  let L : E ≃ₗᵢ[ℝ] WithLp 2 (B × E) := (LinearIsometryEquiv.withLpUniqueProd 2 ℝ B E).symm
  have hL (y : E) : L y = WithLp.inrL2 ℝ B E y := by
    simp [L, Subsingleton.elim (default : B) 0]
  have hu : (fun y ↦ u (WithLp.toLp 2 (b, y))) = u ∘ L := by
    ext y
    simp [L, Subsingleton.elim b default]
  rw [hu, V.mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv L
    (W := V.map (WithLp.inrL2 ℝ B E).toLinearMap) (congrArg (V.map ·) (LinearMap.ext hL))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A unit vector {lean}`e` of the base splits the tube $`B \times E` isometrically as
{lean}`ℝ × ((ℝ ∙ e)ᗮ × E)`, carrying the normal subspace $`0 \times V` to $`0 \times (0 \times V)`
and each fibre $`\{b\} \times E` to a fibre $`\{(a, b')\} \times E`. -/
private theorem exists_linearIsometryEquiv_tube (V : Submodule ℝ E) {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {e : B}
    (he : ‖e‖ = 1) :
    ∃ Φ : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 ((ℝ ∙ e)ᗮ × E)),
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).map (Φ.toLinearEquiv : _ →ₗ[ℝ] _) =
        (V.map (WithLp.inrL2 ℝ (ℝ ∙ e)ᗮ E).toLinearMap).map
          (WithLp.inrL2 ℝ ℝ (WithLp 2 ((ℝ ∙ e)ᗮ × E))).toLinearMap ∧
      ∀ b : B, ∃ a b', ∀ y, Φ.symm (WithLp.toLp 2 (a, WithLp.toLp 2 (b', y))) =
        WithLp.toLp 2 (b, y) := by
  let ψ : B ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) := (ℝ ∙ e).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton e he).symm
      (LinearIsometryEquiv.refl ℝ (ℝ ∙ e)ᗮ))
  let Φ : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 ((ℝ ∙ e)ᗮ × E)) :=
    (LinearIsometryEquiv.withLpProdCongr 2 ψ (LinearIsometryEquiv.refl ℝ E)).trans
      (LinearIsometryEquiv.withLpProdAssoc 2 ℝ ℝ (ℝ ∙ e)ᗮ E)
  have hΦs (z : WithLp 2 (ℝ × WithLp 2 ((ℝ ∙ e)ᗮ × E))) : Φ.symm z =
      WithLp.toLp 2 (ψ.symm (WithLp.toLp 2 (z.fst, z.snd.fst)), z.snd.snd) := by
    -- The second factor is moved by the identity isometry.
    have hrefl (y : E) : (LinearIsometryEquiv.refl ℝ E).symm y = y :=
      (LinearIsometryEquiv.refl ℝ E).symm_apply_eq.2 (by simp)
    simp only [Φ, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.withLpProdAssoc_symm_apply,
      LinearIsometryEquiv.withLpProdCongr_symm_apply, hrefl, WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨Φ, ?_, fun b ↦ ⟨(ψ b).fst, (ψ b).snd, fun y ↦ ?_⟩⟩
  · simp only [map_inrL2_eq_comap_bot_prod]
    ext z
    simp [mem_map_equiv, hΦs, and_assoc]
  · have hab : WithLp.toLp 2 ((ψ b).fst, (ψ b).snd) = ψ b :=
      (congrArg (WithLp.toLp 2) Prod.mk.eta).trans (WithLp.toLp_ofLp 2 _)
    simp [hΦs, hab]

/-- The fibre trace over a base of dimension {lean}`m`, by induction on {lean}`m`. -/
private theorem mixedSemiclassicalSobolevNorm_fiber_le_aux (V : Submodule ℝ E) {j : ℕ} {h : ℝ}
    (hh : 0 < h) (m : ℕ) {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] (hB : finrank ℝ B = m)
    {u : WithLp 2 (B × E) → F} (hu : ContDiff ℝ (j + m) u) (hsupp : HasCompactSupport u)
    (b : B) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range m, ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm (j + m) h u := by
  induction m generalizing B with
  | zero =>
    have : Subsingleton B := Module.finrank_zero_iff.1 hB
    rw [mixedSemiclassicalSobolevNorm_fiber_eq_of_subsingleton, prod_range_zero, one_mul, add_zero]
  | succ m ih =>
    -- Split off one horizontal coordinate, trace on the hyperplane it cuts, and apply the
    -- induction hypothesis on the remaining tube.
    have : Nontrivial B := Module.finrank_pos_iff (R := ℝ).1 (by omega)
    obtain ⟨e, he⟩ := exists_norm_eq B zero_le_one
    have : Fact (finrank ℝ B = m + 1) := ⟨hB⟩
    have hB' : finrank ℝ (ℝ ∙ e)ᗮ = m :=
      finrank_orthogonal_span_singleton (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero))
    obtain ⟨Φ, hΦ, hfib⟩ := exists_linearIsometryEquiv_tube V he
    obtain ⟨a, b', hab⟩ := hfib b
    set U := u ∘ Φ.symm
    have hU : ContDiff ℝ (j + m + 1) U :=
      (hu.comp Φ.symm.contDiff).of_le (by push_cast; rw [add_assoc])
    have hUc : HasCompactSupport U := hsupp.comp_homeomorph Φ.symm.toHomeomorph
    have hU' : ContDiff ℝ (j + m) fun z ↦ U (WithLp.toLp 2 (a, z)) :=
      (hU.of_le (by norm_cast; omega)).comp
        (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
    have hUc' : HasCompactSupport fun z ↦ U (WithLp.toLp 2 (a, z)) :=
      hUc.comp_isClosedEmbedding (WithLp.isClosedEmbedding_toLp_prodMk_left 2 a)
    have htr := (V.map (WithLp.inrL2 ℝ (ℝ ∙ e)ᗮ E).toLinearMap
      ).mixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2 (j := j + m) hU hUc hh a
    rw [← (V.map (WithLp.inrL2 ℝ B E).toLinearMap
      ).mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv Φ hΦ] at htr
    have hres : (fun y ↦ u (WithLp.toLp 2 (b, y))) =
        fun y ↦ U (WithLp.toLp 2 (a, WithLp.toLp 2 (b', y))) := by
      ext y
      simp [U, hab]
    rw [hres, prod_range_succ, mul_assoc, ← add_assoc]
    refine (ih hB' hU' hUc' b').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa [U, Function.comp_assoc] using htr

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] (V : Submodule ℝ E) {j : ℕ} {h : ℝ}

/-- *The fibre trace for the mixed norms, uniformly in the scale.* Let {lean}`V` be a subspace of
{lean}`E`, read as the normal directions of the tube $`B \times E` through the vectors $`(0, v)`,
$`v \in V`, so that the base {lean}`B`, of dimension $`m`, is horizontal. For $`h > 0` and {lean}`u`
compactly supported of class $`C^{j+m}` on $`B \times E`, the restriction of {lean}`u` to the fibre
$`\{b\} \times E` satisfies $`\|u(b, \cdot)\|_{j,h,V} \le C(j, m) \|u\|_{j+m,h,0\times V}` with
$`C(j, m) = \prod_{i < m} (j + i + 1) 2^{j+i+2}`, independent of {lean}`h`, {lean}`b` and {lean}`u`.
-/
theorem mixedSemiclassicalSobolevNorm_fiber_le {u : WithLp 2 (B × E) → F}
    (hu : ContDiff ℝ (j + finrank ℝ B) u) (hsupp : HasCompactSupport u) (hh : 0 < h) (b : B) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h u :=
  V.mixedSemiclassicalSobolevNorm_fiber_le_aux hh _ rfl hu hsupp b

variable {η : WithLp 2 (B × E) → ℝ} {f : WithLp 2 (B × E) → F}

/-- *The fibre trace of a localization.* For $`h > 0` and {lean}`η`, {lean}`f` of class $`C^{j+m}`
on the tube $`B \times E`, $`m = \dim B`, with {lean}`η` compactly supported, the localization about
$`x \in E` of the restriction of {lean}`f` to the fibre $`\{b\} \times E`, by the cutoff {lean}`η`
restricted to $`\{0\} \times E`, is the restriction of the localization of {lean}`f` about
$`(b, x)`. Its norm $`\|\cdot\|_{j,h,V}` is therefore at most $`C(j, m)` times the norm
$`\|\cdot\|_{j+m,h,0\times V}` of that localization. -/
theorem mixedSemiclassicalSobolevNorm_localization_fiber_le
    (hη : ContDiff ℝ (j + finrank ℝ B) η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ (j + finrank ℝ B) f) (hh : 0 < h) (b : B) (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y : E ↦
        η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h fun z ↦
            η ((V.map (WithLp.inrL2 ℝ B E).toLinearMap).normalDilation h⁻¹
              (z - WithLp.toLp 2 (b, x))) • f z := by
  set W := V.map (WithLp.inrL2 ℝ B E).toLinearMap
  -- The normal dilation fixes the vanishing horizontal coordinate of `(b, y) - (b, x)`.
  have hloc : (fun y : E ↦
      η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (b, y))) =
        fun y ↦ η (W.normalDilation h⁻¹ (WithLp.toLp 2 (b, y) - WithLp.toLp 2 (b, x))) •
          f (WithLp.toLp 2 (b, y)) := by
    ext y
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, normalDilation_map_inrL2_toLp]
  obtain ⟨hc, hs⟩ := W.contDiff_and_hasCompactSupport_localization (j := j + finrank ℝ B)
    (by exact_mod_cast hη) hηc (by exact_mod_cast hf) hh.ne' (WithLp.toLp 2 (b, x))
  rw [hloc]
  exact V.mixedSemiclassicalSobolevNorm_fiber_le (by exact_mod_cast hc) hs hh b

/-- When the localizations of {lean}`f` at order $`j + m` in the tube $`B \times E`, $`m = \dim B`,
with normal subspace $`0 \times V` are bounded above, so are the localizations at order {lean}`j` of
its restriction to the fibre $`\{b\} \times E`, by the cutoff {lean}`η` restricted to
$`\{0\} \times E`. -/
theorem bddAbove_mixedSemiclassicalSobolevNorm_localization_fiber
    (hη : ContDiff ℝ (j + finrank ℝ B) η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ (j + finrank ℝ B) f) (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm (j + finrank ℝ B) h
        fun y ↦ η ((V.map (WithLp.inrL2 ℝ B E).toLinearMap).normalDilation h⁻¹ (y - z)) • f y))
    (b : B) :
    BddAbove (Set.range fun x : E ↦ V.mixedSemiclassicalSobolevNorm j h fun y ↦
      η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (b, y))) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨(∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) * M,
    Set.forall_mem_range.2 fun x ↦ ?_⟩
  exact (V.mixedSemiclassicalSobolevNorm_localization_fiber_le hη hηc hf hh b x).trans
    (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self _)) (by positivity))

/-- *The fibre trace for the uniformly local mixed norms, uniformly in the scale.* Let {lean}`V` be
a subspace of {lean}`E`, read as the normal directions of the tube $`B \times E`, $`m = \dim B`. For
$`h > 0`, a compactly supported cutoff {lean}`η` of class $`C^{j+m}` on $`B \times E` and {lean}`f`
of class $`C^{j+m}` whose localizations at order $`j + m` are bounded above, the restriction of
{lean}`f` to the fibre $`\{b\} \times E` satisfies
$`\|f(b, \cdot)\|_{j,h,V,\eta(0, \cdot)} \le C(j, m) \|f\|_{j+m,h,0\times V,\eta}`, with
$`C(j, m) = \prod_{i < m} (j + i + 1) 2^{j+i+2}` independent of {lean}`h`, {lean}`b` and {lean}`f`.
-/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_fiber_le
    (hη : ContDiff ℝ (j + finrank ℝ B) η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ (j + finrank ℝ B) f) (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm (j + finrank ℝ B) h
        fun y ↦ η ((V.map (WithLp.inrL2 ℝ B E).toLinearMap).normalDilation h⁻¹ (y - z)) • f y))
    (b : B) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h (fun y : E ↦ η (WithLp.toLp 2 (0, y)))
        (fun y ↦ f (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).uniformlyLocalMixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h η f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_le fun x ↦
    (V.mixedSemiclassicalSobolevNorm_localization_fiber_le hη hηc hf hh b x).trans
      (mul_le_mul_of_nonneg_left
        (mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm _ hb _)
        (by positivity))

end Fiber

end Submodule

namespace TauCeti

open Module Finset

variable {B E F : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {j : ℕ} {h : ℝ} {u : WithLp 2 (B × E) → F}

/-- *The fibre trace into the semiclassical norm of the fibre.* In the tube $`B \times E`,
$`m = \dim B`, with every direction of the fibre {lean}`E` normal, the restriction of a compactly
supported field {lean}`u` of class $`C^{j+m}` to the fibre $`\{b\} \times E` satisfies
$`\|u(b, \cdot)\|_{j,h} \le C(j, m) \|u\|_{j+m,h,0\times E}` for the isotropic semiclassical norm
$`\|\cdot\|_{j,h}` of the fibre, uniformly in $`h > 0`. -/
theorem semiclassicalSobolevNorm_fiber_le (hu : ContDiff ℝ (j + finrank ℝ B) u)
    (hsupp : HasCompactSupport u) (hh : 0 < h) (b : B) :
    semiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        ((⊤ : Submodule ℝ E).map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h u := by
  rw [← Submodule.mixedSemiclassicalSobolevNorm_top]
  exact (⊤ : Submodule ℝ E).mixedSemiclassicalSobolevNorm_fiber_le hu hsupp hh b

end TauCeti
