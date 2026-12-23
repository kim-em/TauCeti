/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Homeomorph.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit sphere of an $`L^2` product as a union of two solid pieces

Let $`F` and $`G` be real seminormed spaces. A point $`x` of the unit sphere of the $`L^2` product
{forward_lean}`WithLp 2 (F × G)` satisfies
$`\|\operatorname{fst}(x)\|^2 + \|\operatorname{snd}(x)\|^2 = 1`, so the sphere is the union of the
two closed pieces $`\|\operatorname{fst}(x)\| \le \|\operatorname{snd}(x)\|` and
$`\|\operatorname{snd}(x)\| \le \|\operatorname{fst}(x)\|`, which meet in the common frontier
$`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|`. The first piece is homeomorphic to the
product of the closed unit ball of $`F` with the unit sphere of $`G`, through
$`x \mapsto (\operatorname{fst}(x) / \|\operatorname{snd}(x)\|, \operatorname{snd}(x) / \|\operatorname{snd}(x)\|)`,
whose inverse sends $`(u, v)` to $`(u, v) / \sqrt{1 + \|u\|^2}`; symmetrically, the second piece is
homeomorphic to the product of the unit sphere of $`F` with the closed unit ball of $`G`.

This is the decomposition of the join $`S(F) \cdot S(G) = S(F \oplus G)` into the two mapping
cylinders. For $`F = G = \mathbb{C}` it writes the $`3`-sphere as the union of two solid tori
$`D^2 \times S^1` and $`S^1 \times D^2` glued along the torus
$`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|`, the genus-one Heegaard splitting of the
$`3`-sphere.

## Main definitions

* {forward}`TauCeti.sphereProdFstLeHomeomorph` applied to $`F` and $`G`: the piece
  $`\|\operatorname{fst}(x)\| \le \|\operatorname{snd}(x)\|` of the unit sphere of
  {forward_lean}`WithLp 2 (F × G)` is homeomorphic to
  $`\operatorname{closedBall}(0 : F, 1) \times \operatorname{sphere}(0 : G, 1)`.
* {forward}`TauCeti.sphereProdSndLeHomeomorph` applied to $`F` and $`G`: the piece
  $`\|\operatorname{snd}(x)\| \le \|\operatorname{fst}(x)\|` is homeomorphic to
  $`\operatorname{sphere}(0 : F, 1) \times \operatorname{closedBall}(0 : G, 1)`.

## Main results

* {forward}`TauCeti.sq_norm_fst_add_sq_norm_snd_eq_one`: a unit vector $`x` of
  {forward_lean}`WithLp 2 (F × G)` has
  $`\|\operatorname{fst}(x)\|^2 + \|\operatorname{snd}(x)\|^2 = 1`; in particular
  $`\|\operatorname{snd}(x)\|^2` lies in the unit interval
  ({forward}`TauCeti.sq_norm_snd_mem_unitInterval`).
* {forward}`TauCeti.frontier_setOf_norm_fst_le_norm_snd` and
  {forward}`TauCeti.frontier_setOf_norm_snd_le_norm_fst`: the frontier of each piece in the unit
  sphere is the set where $`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|`.
* {forward}`TauCeti.norm_sphereProdFstLeHomeomorph_fst_eq_one_iff` and
  {forward}`TauCeti.norm_sphereProdSndLeHomeomorph_snd_eq_one_iff`: each homeomorphism carries this
  common frontier onto the product of the two unit spheres.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Chapter 0 (joins; the
  decomposition of $`S^3` into two solid tori).
-/

public section

noncomputable section

open Metric Set Topology

namespace TauCeti

variable {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

/-- The squared norms of the two components of a unit vector of the $`L^2` product add up to $`1`.
-/
theorem sq_norm_fst_add_sq_norm_snd_eq_one (p : sphere (0 : WithLp 2 (F × G)) 1) :
    ‖(p : WithLp 2 (F × G)).fst‖ ^ 2 + ‖(p : WithLp 2 (F × G)).snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, norm_eq_of_mem_sphere, one_pow]

/-- The squared norm of the second component of a unit vector of the $`L^2` product lies in the unit
interval. -/
theorem sq_norm_snd_mem_unitInterval (p : sphere (0 : WithLp 2 (F × G)) 1) :
    ‖(p : WithLp 2 (F × G)).snd‖ ^ 2 ∈ unitInterval := by
  have hn := sq_norm_fst_add_sq_norm_snd_eq_one p
  exact ⟨by positivity, by nlinarith [sq_nonneg ‖(p : WithLp 2 (F × G)).fst‖]⟩

/-- On the piece {lean}`‖x.fst‖ ≤ ‖x.snd‖` of the unit sphere, the second component is nonzero. -/
private theorem norm_snd_pos {x : WithLp 2 (F × G)} (hx : x ∈ sphere 0 1)
    (hle : ‖x.fst‖ ≤ ‖x.snd‖) : 0 < ‖x.snd‖ := by
  have h := sq_norm_fst_add_sq_norm_snd_eq_one ⟨_, hx⟩
  refine (norm_nonneg _).lt_of_ne' fun h0 ↦ ?_
  -- If `‖x.snd‖ = 0`, then also `‖x.fst‖ = 0`, contradicting `‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1`.
  simp [h0, (norm_nonneg _).antisymm' (h0 ▸ hle)] at h

/-- The positive scalar $`1 / \sqrt{1 + r^2}`; it normalizes $`(u, v)` when $`\|u\| = r` and $`v` is
a unit vector. -/
private def normalizer (r : ℝ) : ℝ := (√(1 + r ^ 2))⁻¹

private theorem normalizer_pos (r : ℝ) : 0 < normalizer r :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

private theorem normalizer_sq (r : ℝ) : normalizer r ^ 2 * (1 + r ^ 2) = 1 := by
  rw [normalizer, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- Exchanging the two factors of {lean}`WithLp 2 (F × G)` restricts to a homeomorphism of unit
spheres. -/
private def sphereProdComm : sphere (0 : WithLp 2 (F × G)) 1 ≃ₜ sphere (0 : WithLp 2 (G × F)) 1 :=
  (IsometryEquiv.withLpProdComm 2 F G).toHomeomorph.subtype fun x ↦ by
    simp only [mem_sphere_zero_iff_norm, IsometryEquiv.coe_toHomeomorph,
      (IsometryEquiv.withLpProdComm 2 F G).isometry.norm_map_of_map_zero (by simp)]

private theorem coe_sphereProdComm_apply (x : sphere (0 : WithLp 2 (F × G)) 1) :
    (sphereProdComm x : WithLp 2 (G × F)) =
      WithLp.toLp 2 ((x : WithLp 2 (F × G)).snd, (x : WithLp 2 (F × G)).fst) := by
  simp [sphereProdComm]

private theorem coe_sphereProdComm_symm_apply (y : sphere (0 : WithLp 2 (G × F)) 1) :
    (sphereProdComm.symm y : WithLp 2 (F × G)) =
      WithLp.toLp 2 ((y : WithLp 2 (G × F)).snd, (y : WithLp 2 (G × F)).fst) := by
  simp [sphereProdComm]

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- The inverse of {forward}`TauCeti.sphereProdFstLeHomeomorph`: the unit vector
$`(u, v) / \sqrt{1 + \|u\|^2}` for $`u` in the closed unit ball of {lean}`F` and $`v` in the unit
sphere of {lean}`G`. -/
private def sphereProdFstLeInv (p : closedBall (0 : F) 1 × sphere (0 : G) 1) :
    WithLp 2 (F × G) :=
  WithLp.toLp 2 (normalizer ‖(p.1 : F)‖ • (p.1 : F), normalizer ‖(p.1 : F)‖ • (p.2 : G))

private theorem norm_snd_sphereProdFstLeInv (p : closedBall (0 : F) 1 × sphere (0 : G) 1) :
    ‖(sphereProdFstLeInv p).snd‖ = normalizer ‖(p.1 : F)‖ := by
  simp [sphereProdFstLeInv, norm_smul, (normalizer_pos _).le, norm_eq_of_mem_sphere p.2]

private theorem norm_fst_sphereProdFstLeInv (p : closedBall (0 : F) 1 × sphere (0 : G) 1) :
    ‖(sphereProdFstLeInv p).fst‖ = normalizer ‖(p.1 : F)‖ * ‖(p.1 : F)‖ := by
  simp [sphereProdFstLeInv, norm_smul, (normalizer_pos _).le]

private theorem sphereProdFstLeInv_mem_sphere (p : closedBall (0 : F) 1 × sphere (0 : G) 1) :
    sphereProdFstLeInv p ∈ sphere (0 : WithLp 2 (F × G)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    WithLp.prod_norm_sq_eq_of_L2, norm_fst_sphereProdFstLeInv, norm_snd_sphereProdFstLeInv]
  linear_combination normalizer_sq ‖(p.1 : F)‖

private theorem norm_fst_le_norm_snd_sphereProdFstLeInv
    (p : closedBall (0 : F) 1 × sphere (0 : G) 1) :
    ‖(sphereProdFstLeInv p).fst‖ ≤ ‖(sphereProdFstLeInv p).snd‖ := by
  rw [norm_fst_sphereProdFstLeInv, norm_snd_sphereProdFstLeInv]
  exact mul_le_of_le_one_right (normalizer_pos _).le (mem_closedBall_zero_iff.1 p.1.property)

variable (F G) in
/-- The piece $`\|\operatorname{fst}(x)\| \le \|\operatorname{snd}(x)\|` of the unit sphere of
{lean}`WithLp 2 (F × G)` is homeomorphic to the product of the closed unit ball of {lean}`F` with
the unit sphere of {lean}`G`, through
$`x \mapsto (\operatorname{fst}(x) / \|\operatorname{snd}(x)\|, \operatorname{snd}(x) / \|\operatorname{snd}(x)\|)`,
with inverse $`(u, v) \mapsto (u, v) / \sqrt{1 + \|u\|^2}`. -/
def sphereProdFstLeHomeomorph :
    {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).fst‖ ≤
        ‖(x : WithLp 2 (F × G)).snd‖} ≃ₜ
      closedBall (0 : F) 1 × sphere (0 : G) 1 where
  toFun x :=
    (⟨‖(x : WithLp 2 (F × G)).snd‖⁻¹ • (x : WithLp 2 (F × G)).fst, by
        have h := norm_snd_pos x.val.property x.property
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_le_one₀ h]
        exact x.property⟩,
      ⟨‖(x : WithLp 2 (F × G)).snd‖⁻¹ • (x : WithLp 2 (F × G)).snd, by
        have h := norm_snd_pos x.val.property x.property
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']⟩)
  invFun p := ⟨⟨sphereProdFstLeInv p, sphereProdFstLeInv_mem_sphere p⟩,
    norm_fst_le_norm_snd_sphereProdFstLeInv p⟩
  left_inv x := by
    obtain ⟨⟨x, hx⟩, hle⟩ := x
    have h := norm_snd_pos hx hle
    have hsum := sq_norm_fst_add_sq_norm_snd_eq_one ⟨_, hx⟩
    -- The normalizer of `x.fst / ‖x.snd‖` is `‖x.snd‖`, since `‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1`.
    have hn : normalizer ‖‖x.snd‖⁻¹ • x.fst‖ = ‖x.snd‖ := by
      have hsq : 1 + ‖‖x.snd‖⁻¹ • x.fst‖ ^ 2 = (‖x.snd‖⁻¹) ^ 2 := by
        rw [norm_smul, norm_inv, norm_norm]
        field_simp
        linarith
      rw [normalizer, hsq, Real.sqrt_sq (by positivity), inv_inv]
    ext : 2
    simp only [sphereProdFstLeInv, hn, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  right_inv p := by
    obtain ⟨u, v⟩ := p
    have hn := normalizer_pos ‖(u : F)‖
    ext <;> simp only [norm_snd_sphereProdFstLeInv] <;>
      simp [sphereProdFstLeInv, smul_smul, inv_mul_cancel₀ hn.ne']
  continuous_toFun := by
    fun_prop (disch := exact fun x ↦ (norm_snd_pos x.val.property x.property).ne')
  continuous_invFun := by
    unfold sphereProdFstLeInv normalizer
    -- The discharger proves `√(1 + ‖u‖ ^ 2) ≠ 0`.
    fun_prop (disch := intro; positivity)

@[simp]
theorem coe_sphereProdFstLeHomeomorph_apply_fst
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).fst‖ ≤
        ‖(x : WithLp 2 (F × G)).snd‖}) :
    ((sphereProdFstLeHomeomorph F G x).1 : F) =
      ‖(x : WithLp 2 (F × G)).snd‖⁻¹ • (x : WithLp 2 (F × G)).fst :=
  (rfl)

@[simp]
theorem coe_sphereProdFstLeHomeomorph_apply_snd
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).fst‖ ≤
        ‖(x : WithLp 2 (F × G)).snd‖}) :
    ((sphereProdFstLeHomeomorph F G x).2 : G) =
      ‖(x : WithLp 2 (F × G)).snd‖⁻¹ • (x : WithLp 2 (F × G)).snd :=
  (rfl)

@[simp]
theorem coe_sphereProdFstLeHomeomorph_symm_apply (p : closedBall (0 : F) 1 × sphere (0 : G) 1) :
    (((sphereProdFstLeHomeomorph F G).symm p : sphere (0 : WithLp 2 (F × G)) 1) :
        WithLp 2 (F × G)) =
      WithLp.toLp 2 ((√(1 + ‖(p.1 : F)‖ ^ 2))⁻¹ • (p.1 : F),
        (√(1 + ‖(p.1 : F)‖ ^ 2))⁻¹ • (p.2 : G)) :=
  (rfl)

/-- {name}`TauCeti.sphereProdFstLeHomeomorph` carries the common frontier
$`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|` onto
{lean}`sphere (0 : F) 1 × sphere (0 : G) 1`, the boundary of
{lean}`closedBall (0 : F) 1 × sphere (0 : G) 1`. -/
theorem norm_sphereProdFstLeHomeomorph_fst_eq_one_iff
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).fst‖ ≤
        ‖(x : WithLp 2 (F × G)).snd‖}) :
    ‖((sphereProdFstLeHomeomorph F G x).1 : F)‖ = 1 ↔
      ‖(x : WithLp 2 (F × G)).fst‖ = ‖(x : WithLp 2 (F × G)).snd‖ := by
  rw [coe_sphereProdFstLeHomeomorph_apply_fst, norm_smul, norm_inv, norm_norm,
    inv_mul_eq_one₀ (norm_snd_pos x.val.property x.property).ne', eq_comm]

/-- The frontier of the piece $`\|\operatorname{fst}(x)\| \le \|\operatorname{snd}(x)\|` of the unit
sphere of {lean}`WithLp 2 (F × G)` is the set where
$`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|`. -/
theorem frontier_setOf_norm_fst_le_norm_snd :
    frontier {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).fst‖ ≤
        ‖(x : WithLp 2 (F × G)).snd‖} =
      {x : sphere (0 : WithLp 2 (F × G)) 1 |
        ‖(x : WithLp 2 (F × G)).fst‖ = ‖(x : WithLp 2 (F × G)).snd‖} := by
  refine (frontier_le_subset_eq (by fun_prop) (by fun_prop)).antisymm fun x (hx : _ = _) ↦ ?_
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hx.le, ?_⟩
  obtain ⟨x, hxs⟩ := x
  have hsnd : 0 < ‖x.snd‖ := norm_snd_pos hxs hx.le
  -- Lengthening the first component of `x` and normalizing leaves the piece.
  let w : ℝ → WithLp 2 (F × G) := fun t ↦ WithLp.toLp 2 ((1 + t) • x.fst, x.snd)
  have hw (t : ℝ) : 0 < ‖w t‖ := hsnd.trans_le (WithLp.norm_snd_le _ (w t))
  let γ : ℝ → sphere (0 : WithLp 2 (F × G)) 1 := fun t ↦ ⟨‖w t‖⁻¹ • w t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hw t).ne']⟩
  have hγ : Continuous γ :=
    .subtype_mk (.smul (.inv₀ (by fun_prop) fun t ↦ (hw t).ne') (by fun_prop)) _
  have hγ₀ : γ 0 = ⟨x, hxs⟩ := by
    have hw₀ : w 0 = x := WithLp.ofLp_injective 2 <| Prod.ext (by simp [w]) (by simp [w])
    ext1
    simp [γ, hw₀, mem_sphere_zero_iff_norm.1 hxs]
  rw [← hγ₀]
  refine map_mem_closure hγ (by simp) (s := Ioi 0) fun t (ht : 0 < t) ↦ ?_
  simp only [γ, w, mem_compl_iff, mem_ofPred_eq, WithLp.smul_fst, WithLp.smul_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_inv, norm_norm, not_le]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 (hw t))
  rw [Real.norm_of_nonneg (by linarith), ← hx]
  exact lt_mul_left (hx ▸ hsnd) (by linarith)

/-! ### The second piece -/

variable (F G) in
/-- The piece $`\|\operatorname{snd}(x)\| \le \|\operatorname{fst}(x)\|` of the unit sphere of
{lean}`WithLp 2 (F × G)` is homeomorphic to the product of the unit sphere of {lean}`F` with the
closed unit ball of {lean}`G`, through
$`x \mapsto (\operatorname{fst}(x) / \|\operatorname{fst}(x)\|, \operatorname{snd}(x) / \|\operatorname{fst}(x)\|)`,
with inverse $`(u, v) \mapsto (u, v) / \sqrt{1 + \|v\|^2}`. -/
def sphereProdSndLeHomeomorph :
    {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).snd‖ ≤
        ‖(x : WithLp 2 (F × G)).fst‖} ≃ₜ
      sphere (0 : F) 1 × closedBall (0 : G) 1 :=
  (sphereProdComm.subtype fun x ↦ by simp [coe_sphereProdComm_apply]).trans <|
    (sphereProdFstLeHomeomorph G F).trans (Homeomorph.prodComm _ _)

/-- {name}`TauCeti.sphereProdSndLeHomeomorph` is {name}`TauCeti.sphereProdFstLeHomeomorph` after the
coordinate swap. Unfolding the definition directly leaves the domain of
{name}`TauCeti.sphereProdFstLeHomeomorph` in the form produced by {name}`Homeomorph.subtype`, on
which {tactic}`simp` does not apply the simp lemmas of {name}`TauCeti.sphereProdFstLeHomeomorph`;
this lemma restates the composite with the domain written as in those simp lemmas. -/
private theorem sphereProdSndLeHomeomorph_apply
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).snd‖ ≤
        ‖(x : WithLp 2 (F × G)).fst‖}) :
    sphereProdSndLeHomeomorph F G x =
      (sphereProdFstLeHomeomorph G F ⟨sphereProdComm x.val, by
        simp only [mem_ofPred_eq, coe_sphereProdComm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
        exact x.property⟩).swap :=
  rfl

/-- The inverse of {name}`TauCeti.sphereProdSndLeHomeomorph` through the coordinate swap, for the
same reason as {name}`TauCeti.sphereProdSndLeHomeomorph_apply`. -/
private theorem coe_sphereProdSndLeHomeomorph_symm_apply_eq
    (p : sphere (0 : F) 1 × closedBall (0 : G) 1) :
    ((sphereProdSndLeHomeomorph F G).symm p : sphere (0 : WithLp 2 (F × G)) 1) =
      sphereProdComm.symm ((sphereProdFstLeHomeomorph G F).symm p.swap) :=
  rfl

@[simp]
theorem coe_sphereProdSndLeHomeomorph_apply_fst
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).snd‖ ≤
        ‖(x : WithLp 2 (F × G)).fst‖}) :
    ((sphereProdSndLeHomeomorph F G x).1 : F) =
      ‖(x : WithLp 2 (F × G)).fst‖⁻¹ • (x : WithLp 2 (F × G)).fst := by
  simp [sphereProdSndLeHomeomorph_apply, coe_sphereProdComm_apply]

@[simp]
theorem coe_sphereProdSndLeHomeomorph_apply_snd
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).snd‖ ≤
        ‖(x : WithLp 2 (F × G)).fst‖}) :
    ((sphereProdSndLeHomeomorph F G x).2 : G) =
      ‖(x : WithLp 2 (F × G)).fst‖⁻¹ • (x : WithLp 2 (F × G)).snd := by
  simp [sphereProdSndLeHomeomorph_apply, coe_sphereProdComm_apply]

@[simp]
theorem coe_sphereProdSndLeHomeomorph_symm_apply (p : sphere (0 : F) 1 × closedBall (0 : G) 1) :
    (((sphereProdSndLeHomeomorph F G).symm p : sphere (0 : WithLp 2 (F × G)) 1) :
        WithLp 2 (F × G)) =
      WithLp.toLp 2 ((√(1 + ‖(p.2 : G)‖ ^ 2))⁻¹ • (p.1 : F),
        (√(1 + ‖(p.2 : G)‖ ^ 2))⁻¹ • (p.2 : G)) := by
  simp [coe_sphereProdSndLeHomeomorph_symm_apply_eq, coe_sphereProdComm_symm_apply]

/-- {name}`TauCeti.sphereProdSndLeHomeomorph` carries the common frontier
$`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|` onto
{lean}`sphere (0 : F) 1 × sphere (0 : G) 1`, the boundary of
{lean}`sphere (0 : F) 1 × closedBall (0 : G) 1`. -/
theorem norm_sphereProdSndLeHomeomorph_snd_eq_one_iff
    (x : {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).snd‖ ≤
        ‖(x : WithLp 2 (F × G)).fst‖}) :
    ‖((sphereProdSndLeHomeomorph F G x).2 : G)‖ = 1 ↔
      ‖(x : WithLp 2 (F × G)).fst‖ = ‖(x : WithLp 2 (F × G)).snd‖ := by
  rw [sphereProdSndLeHomeomorph_apply, Prod.snd_swap,
    norm_sphereProdFstLeHomeomorph_fst_eq_one_iff]
  simp [coe_sphereProdComm_apply, eq_comm]

/-- The frontier of the piece $`\|\operatorname{snd}(x)\| \le \|\operatorname{fst}(x)\|` of the unit
sphere of {lean}`WithLp 2 (F × G)` is the set where
$`\|\operatorname{fst}(x)\| = \|\operatorname{snd}(x)\|`. -/
theorem frontier_setOf_norm_snd_le_norm_fst :
    frontier {x : sphere (0 : WithLp 2 (F × G)) 1 | ‖(x : WithLp 2 (F × G)).snd‖ ≤
        ‖(x : WithLp 2 (F × G)).fst‖} =
      {x : sphere (0 : WithLp 2 (F × G)) 1 |
        ‖(x : WithLp 2 (F × G)).fst‖ = ‖(x : WithLp 2 (F × G)).snd‖} := by
  have h := (sphereProdComm (F := F) (G := G)).preimage_frontier
    {x | ‖(x : WithLp 2 (G × F)).fst‖ ≤ ‖(x : WithLp 2 (G × F)).snd‖}
  rw [frontier_setOf_norm_fst_le_norm_snd] at h
  ext x
  exact Iff.symm (by simpa [coe_sphereProdComm_apply, eq_comm] using congrArg (x ∈ ·) h)

end TauCeti
