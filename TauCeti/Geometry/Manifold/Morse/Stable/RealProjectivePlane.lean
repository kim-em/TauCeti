/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum
import TauCeti.Dynamics.Flow.Lyapunov
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable and unstable manifolds of the moment function on $`\mathbb{R}\mathbb{P}^2`

On the real projective plane
$`\mathbb{R}\mathbb{P}^2 = \mathbb{P}(\mathbb{R}, \operatorname{Fin}(3) \to \mathbb{R})`, the moment
function $`f([v]) = \left(\sum_i w_i v_i^2\right) / \sum_i v_i^2` with three distinct weights has a
minimum $`[e_i]`, a saddle and a maximum $`[e_k]` at the coordinate points
({name}`TauCeti.criticalPoints_projectiveMomentFunction`). Let $`X` be a pseudo-gradient adapted to
$`f` which commutes with the sign changes of the homogeneous coordinates, such as the one of
{name}`TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`. This file
computes the stable manifold of the minimum and the unstable manifold of the maximum of $`X`: they
are the affine opens of the standard charts at these points,

$`W^s([e_i]) = \{[v] \mid v_i \ne 0\}`, $`W^u([e_k]) = \{[v] \mid v_k \ne 0\}`

({forward}`TauCeti.IsAdaptedPseudoGradient.stableSet_mk_single_projectiveMomentFunction_real`,
{forward}`TauCeti.IsAdaptedPseudoGradient.unstableSet_mk_single_projectiveMomentFunction_real`).
Since the stable manifolds of the critical points partition $`\mathbb{R}\mathbb{P}^2`, the stable
manifolds of the saddle and of the maximum together make up the projective line $`v_i = 0` through
them, and dually the unstable manifolds of the saddle and of the minimum make up the line
$`v_k = 0`. These lines are what make the Y-shaped flow lines of three such pseudo-gradients, which
count the Morse cup product, computable.

*Invariant lines.* The reflection negating the $`i`-th homogeneous coordinate fixes exactly the line
$`v_i = 0` and the point $`[e_i]` ({name}`TauCeti.mulSingle_neg_one_smul_eq_of_notMem_affineOpen`,
{name}`TauCeti.eq_mk_single_of_mulSingle_neg_one_smul_eq`). A flow commuting with it and resting at
$`[e_i]` therefore preserves the line, which is closed, so the trajectories through its points
converge to critical points on it
({name}`TauCeti.IsAdaptedPseudoGradient.notMem_affineOpen_of_notMem_affineOpen_of_mem_stableSet`).
This applies to $`X` and to $`-X`, and gives the inclusions of the line, away from the maximum, in
the stable manifold of the saddle, and away from the saddle, in the unstable manifold of the
maximum.

*Counting.* Conversely, every point $`y \ne [e_j]` of the stable manifold of the saddle $`[e_j]`
lies on a trajectory from the maximum, and the level of $`f` through $`y` meets the trajectories
from the maximum to the saddle in exactly two points
({name}`TauCeti.IsAdaptedPseudoGradient.ncard_unstableSet_inter_stableSet_inter_level_eq_two`). The
line $`v_i = 0` already supplies two such points, $`[v]` with $`v_i = 0`, $`v_j = 1` and
$`v k = \pm t`, so $`y` is one of them. So no point of the affine open at $`i` flows to the saddle
or to the maximum.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.stableSet_mk_single_projectiveMomentFunction_real)}`stableSet_mk_single_projectiveMomentFunction_real`:
  the stable manifold of the minimum $`[e_i]` is the affine open at $`i`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.unstableSet_mk_single_projectiveMomentFunction_real)}`unstableSet_mk_single_projectiveMomentFunction_real`:
  the unstable manifold of the maximum $`[e_k]` is the affine open at $`k`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real)}`notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real)}`notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real`:
  the stable manifolds of the other critical points lie in the line $`v_i = 0`, and the unstable
  manifolds of the other critical points in the line $`v_k = 0`.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the Morse complex of the real projective plane).
-/

public section

open Function Set Filter Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The stable manifold of the minimum -/

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

/-- The point $`[v]` of the line $`v_i = 0` with $`v_j = 1` and $`v_k = s`, for distinct $`i`,
{lean}`j`, {lean}`k`. -/
private noncomputable def linePoint (j k : Fin 3) (hjk : j ≠ k) (s : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (Pi.single j 1 + Pi.single k s) fun h ↦ by
    simpa [Pi.single_eq_of_ne hjk] using congrFun h j

private theorem linePoint_notMem_affineOpen {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (s : ℝ) : linePoint j k hjk s ∉ affineOpen i := by
  simp [linePoint, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]

private theorem linePoint_injective {j k : Fin 3} (hjk : j ≠ k) {s s' : ℝ}
    (h : linePoint j k hjk s = linePoint j k hjk s') : s = s' := by
  rw [linePoint, linePoint, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have hj := congrFun ha j
  have hk := congrFun ha k
  simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
    Pi.single_eq_of_ne hjk.symm, smul_eq_mul] at hj hk
  simp only [add_zero, mul_one] at hj
  simp only [zero_add, hj, one_mul] at hk
  exact hk.symm

/-- The value of the moment function at {lean}`linePoint j k hjk s`. -/
private theorem projectiveMomentFunction_linePoint {j k : Fin 3} (hjk : j ≠ k) (s : ℝ) :
    projectiveMomentFunction ℝ w (linePoint j k hjk s) = (w j + w k * s ^ 2) / (1 + s ^ 2) := by
  -- Only the coordinates `j` and `k` of the point are nonzero.
  have h (x : Fin 3) (hx : x ≠ j ∧ x ≠ k) :
      (Pi.single j 1 + Pi.single k s : Fin 3 → ℝ) x = 0 := by
    simp [Pi.single_eq_of_ne hx.1, Pi.single_eq_of_ne hx.2]
  rw [linePoint, projectiveMomentFunction_mk,
    Fintype.sum_eq_add j k hjk fun x hx ↦ by simp [h x hx],
    Fintype.sum_eq_add j k hjk fun x hx ↦ by simp [h x hx]]
  simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm]

/-- The value of the moment function at the points {name}`linePoint` at $`j`, $`k` and $`\pm s` of
the line through $`[e_j]` and $`[e_k]` with $`s^2 = (c - w j) / (w k - c)` is {lean}`c`, for
{lean}`w j < c ∧ c < w k`. -/
private theorem projectiveMomentFunction_linePoint_eq {j k : Fin 3} (hjk : j ≠ k) {c σ : ℝ}
    (hc : c ∈ Ioo (w j) (w k)) (hσ : σ ^ 2 = (c - w j) / (w k - c)) :
    projectiveMomentFunction ℝ w (linePoint j k hjk σ) = c := by
  rw [projectiveMomentFunction_linePoint hjk, hσ]
  have hkc : w k - c ≠ 0 := by linarith [hc.2]
  have hden : 1 + (c - w j) / (w k - c) ≠ 0 :=
    (add_pos one_pos (div_pos (by linarith [hc.1]) (by linarith [hc.2]))).ne'
  rw [div_eq_iff hden]
  field_simp
  ring

include hXε in
/-- A point of the line $`v_i = 0` through $`[e_l]` and $`[e_m]`, at a level strictly between
{lean}`w l` and {lean}`w m`, lies on a trajectory from $`[e_m]` to $`[e_l]`: the line is invariant
in both directions of time, and the flow decreases the moment function. -/
private theorem linePoint_mem_unstableSet_inter_stableSet (hw : Injective w) {i l m : Fin 3}
    (hli : l ≠ i) (hmi : m ≠ i) (hlm : l ≠ m) {σ : ℝ}
    (hl : w l < projectiveMomentFunction ℝ w (linePoint l m hlm σ))
    (hm : projectiveMomentFunction ℝ w (linePoint l m hlm σ) < w m) :
    linePoint l m hlm σ ∈
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∩
      hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) := by
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have hout := linePoint_notMem_affineOpen hli.symm hmi.symm hlm σ
  refine ⟨?_, ?_⟩
  · -- Backward, the trajectory converges to a critical point on the line, above the level.
    have hXn := hX.neg hf
    obtain ⟨b, hb, hzb⟩ := hXn.exists_mem_stableSet (linePoint l m hlm σ)
    have hbi := hXn.notMem_affineOpen_of_notMem_affineOpen_of_mem_stableSet
      (mfderiv_neg_eq_zero_iff.2 (mfderiv_projectiveMomentFunction_mk_single_eq_zero i))
      (fun x ↦ by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hXε]) hout hzb
    obtain ⟨b, rfl⟩ := exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw
      (mfderiv_neg_eq_zero_iff.1 hb)
    rw [hX.unstableSet_eq_stableSet_neg hf]
    obtain rfl | rfl | rfl : b = i ∨ b = l ∨ b = m := by omega
    · exact absurd ((mk_single_mem_affineOpen_iff b b).2 rfl) hbi
    · have hle' := Flow.le_of_mem_stableSet_of_antitone hzb
        hXn.mdifferentiable.continuous.continuousAt (hXn.antitone_flow _)
      simp only [Pi.neg_apply, projectiveMomentFunction_mk_single] at hle'
      linarith
    · exact hzb
  · -- Forward, the trajectory converges to a critical point on the line, below the level.
    obtain ⟨b, hb, hzb⟩ := hX.exists_mem_stableSet (linePoint l m hlm σ)
    have hbi := hX.notMem_affineOpen_of_notMem_affineOpen_of_mem_stableSet
      (mfderiv_projectiveMomentFunction_mk_single_eq_zero i) (hXε _) hout hzb
    obtain ⟨b, rfl⟩ := exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw hb
    obtain rfl | rfl | rfl : b = i ∨ b = l ∨ b = m := by omega
    · exact absurd ((mk_single_mem_affineOpen_iff b b).2 rfl) hbi
    · exact hzb
    · have hle' := Flow.le_of_mem_stableSet_of_antitone hzb
        hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
      rw [projectiveMomentFunction_mk_single] at hle'
      linarith

/-- A point $`y \ne [e_l]` flowing to a coordinate point $`[e_l]` other than the minimum $`[e_i]`
comes from a coordinate point $`[e_m]`, with {lean}`i`, {lean}`l` and $`m` distinct. Then $`[e_l]`
is the saddle and $`[e_m]` the maximum, from which every trajectory into $`[e_l]` comes. -/
private theorem exists_mem_unstableSet_of_mem_stableSet_mk_single (hw : Injective w) {i l : Fin 3}
    (hi : ∀ l, l ≠ i → w i < w l) (hli : l ≠ i) {y : ℙ ℝ (Fin 3 → ℝ)}
    (hy : y ∈ hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)))
    (hyl : y ≠ Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) :
    ∃ m, m ≠ i ∧ l ≠ m ∧
      y ∈ hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∧
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
        (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) + 1 = 2 ∧
      ∀ z ∈ hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)),
        z ≠ Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) →
        z ∈ hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) := by
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have h := hX.isMorseSmale_projectiveMomentFunction_real hw
  have hsub := subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw
  have hind (l : Fin 3) := manifoldMorseIndex_projectiveMomentFunction (𝕜 := ℝ) w l
  have hle (x : ℙ ℝ (Fin 3 → ℝ)) :
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x ≤ 2 :=
    manifoldMorseIndex_le_finrank.trans_eq (Module.finrank_fin_fun ℝ)
  obtain ⟨p, hp, hyp⟩ := hX.exists_mem_unstableSet y
  obtain ⟨m, rfl⟩ := exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw hp
  have hml : Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp) ≠
      Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) := by
    rintro hml
    rw [hml] at hyp
    exact hyl (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hyp, hy⟩)
  -- The index increases from `[eₗ]` to `[eₘ]`; it is at least `1` at `[eₗ]` and `0` at `[eᵢ]`.
  have hlt := h.manifoldMorseIndex_lt hf hml ⟨y, hyp, hy⟩
  have hl1 : 1 ≤ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) := by
    rw [hind, Module.finrank_self, one_mul]
    exact (ncard_pos (toFinite _)).2 ⟨i, hi l hli⟩
  have hi0 : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp)) = 0 := by
    rw [hind, Module.finrank_self, one_mul, ncard_eq_zero]
    exact eq_empty_of_forall_notMem fun x (hx : w x < w i) ↦ by
      rcases eq_or_ne x i with rfl | hxi
      · exact lt_irrefl _ hx
      · exact (hi x hxi).not_gt hx
  have hm2 := hle (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp))
  refine ⟨m, fun h ↦ by rw [h, hi0] at hlt; omega, fun h ↦ hml (by rw [h]), hyp, by omega,
    fun z hz hzl ↦ ?_⟩
  -- Every trajectory into the saddle comes from a critical point of index `2`, the maximum.
  obtain ⟨p', hp', hzp'⟩ := hX.exists_mem_unstableSet z
  have hp'l : p' ≠ Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) := by
    rintro rfl
    exact hzl (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hzp', hz⟩)
  have hlt' := h.manifoldMorseIndex_lt hf hp'l ⟨z, hzp', hz⟩
  have := hle p'
  rwa [← hsub 2 ⟨hp', by omega⟩ ⟨mfderiv_projectiveMomentFunction_mk_single_eq_zero m, by omega⟩]

include hXε in
/-- *The stable manifolds of the saddle and of the maximum lie on a line.* Let $`[e_i]` be the
minimum of the moment function on $`\mathbb{R}\mathbb{P}^2`, for distinct weights, and {lean}`X` an
adapted pseudo-gradient commuting with the sign changes. Then every point flowing to another
critical point {lean}`c` lies on the line $`v_i = 0`. -/
theorem notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real (hw : Injective w)
    {i : Fin 3} (hi : ∀ l, l ≠ i → w i < w l) {c y : ℙ ℝ (Fin 3 → ℝ)}
    (hc : c ≠ Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ hX.flow.stableSet c) :
    y ∉ affineOpen i := by
  obtain ⟨l, rfl⟩ := exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw
    (hX.mfderiv_eq_zero_of_mem_stableSet hy)
  have hli : l ≠ i := fun h ↦ hc (by rw [h])
  -- The coordinate point `[eₗ]` itself is off the affine open at `i`.
  by_cases hyl : y = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)
  · rw [hyl, mk_single_mem_affineOpen_iff]
    exact fun h ↦ hli h.symm
  -- Otherwise `y` lies on a trajectory from the maximum `[eₘ]` to the saddle `[eₗ]`, at a level
  -- `c` strictly between their values.
  obtain ⟨m, hmi, hlm, hyp, hind, hW⟩ :=
    exists_mem_unstableSet_of_mem_stableSet_mk_single hX hw hi hli hy hyl
  have hIoo := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (fun h ↦ hlm (mk_single_injective
    h).symm) ⟨hyp, hy⟩
  rw [projectiveMomentFunction_mk_single, projectiveMomentFunction_mk_single] at hIoo
  set c := projectiveMomentFunction ℝ w y
  -- That level meets these trajectories in exactly two points.
  have hcount := hX.ncard_unstableSet_inter_stableSet_inter_level_eq_two
    (mfderiv_projectiveMomentFunction_mk_single_eq_zero l) (by rw [Module.finrank_fin_fun]; omega)
    hW (c := c)
    (by rw [projectiveMomentFunction_mk_single]; exact hIoo.1)
    (by rw [projectiveMomentFunction_mk_single]; exact hIoo.2)
  -- The line `v i = 0` supplies two of them, `linePoint l m (±s)`.
  have hpos : 0 < (c - w l) / (w m - c) := div_pos (by linarith [hIoo.1]) (by linarith [hIoo.2])
  set s := Real.sqrt ((c - w l) / (w m - c))
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = (c - w l) / (w m - c) := Real.sq_sqrt hpos.le
  have hmem (σ : ℝ) (hσ : σ ^ 2 = s ^ 2) : linePoint l m hlm σ ∈
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∩
        hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) ∩
        {z | projectiveMomentFunction ℝ w z = c} := by
    have hval := projectiveMomentFunction_linePoint_eq hlm hIoo (hσ.trans hs2)
    exact ⟨linePoint_mem_unstableSet_inter_stableSet hX hXε hw hli hmi hlm
      (hval ▸ hIoo.1) (hval ▸ hIoo.2), hval⟩
  -- So `y`, a third point of this level, is one of them, and lies on the line.
  by_contra hyi
  have hne (σ : ℝ) : y ≠ linePoint l m hlm σ := fun h ↦
    linePoint_notMem_affineOpen hli.symm hmi.symm hlm σ (h ▸ hyi)
  have hne₃ : linePoint l m hlm s ≠ linePoint l m hlm (-s) := fun h ↦ by
    have := linePoint_injective hlm h
    linarith
  have hsub3 : ({y, linePoint l m hlm s, linePoint l m hlm (-s)} : Set _) ⊆
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∩
        hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) ∩
        {z | projectiveMomentFunction ℝ w z = c} := by
    rintro z (rfl | rfl | rfl)
    · exact ⟨⟨hyp, hy⟩, rfl⟩
    · exact hmem s rfl
    · exact hmem (-s) (by ring)
  have h3 := ncard_le_ncard hsub3 (finite_of_ncard_ne_zero (by rw [hcount]; norm_num))
  rw [ncard_insert_of_notMem (by simp [hne s, hne (-s)]), ncard_pair hne₃, hcount] at h3
  omega

include hXε in
/-- *The stable manifold of the minimum of $`\mathbb{R}\mathbb{P}^2` is an affine open.* For
distinct weights and an adapted pseudo-gradient of the moment function on the real projective plane
commuting with the sign changes of the homogeneous coordinates, the stable manifold of the minimum
$`[e_i]` is the affine open $`\{[v] \mid v_i \ne 0\}`. -/
theorem stableSet_mk_single_projectiveMomentFunction_real (hw : Injective w) {i : Fin 3}
    (hi : ∀ l, l ≠ i → w i < w l) :
    hX.flow.stableSet (Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp)) =
      affineOpen i := by
  ext y
  constructor
  · intro hy
    by_contra hyi
    exact hX.notMem_affineOpen_of_notMem_affineOpen_of_mem_stableSet
      (mfderiv_projectiveMomentFunction_mk_single_eq_zero i) (hXε _) hyi hy
      ((mk_single_mem_affineOpen_iff i i).2 rfl)
  · intro hyi
    obtain ⟨c, hc, hyc⟩ := hX.exists_mem_stableSet y
    by_contra hy
    have hci : c ≠ Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp) := by
      rintro rfl
      exact hy hyc
    exact hX.notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real hXε hw hi hci hyc hyi

include hXε in
/-- *The unstable manifold of the maximum of $`\mathbb{R}\mathbb{P}^2` is an affine open.* For
distinct weights and an adapted pseudo-gradient of the moment function on the real projective plane
commuting with the sign changes of the homogeneous coordinates, the unstable manifold of the maximum
$`[e_k]` is the affine open $`\{[v] \mid v_k \ne 0\}`. -/
theorem unstableSet_mk_single_projectiveMomentFunction_real (hw : Injective w) {k : Fin 3}
    (hk : ∀ l, l ≠ k → w l < w k) :
    hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single k 1 : Fin 3 → ℝ) (by simp)) =
      affineOpen k := by
  -- Reverse the flow: `-X` is adapted to the moment function of `-w`, whose minimum is `[eₖ]`.
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have hneg : -projectiveMomentFunction ℝ w = projectiveMomentFunction ℝ (-w) := by
    funext x
    induction x using ind with | h v hv =>
    simp [neg_div, Finset.sum_neg_distrib]
  rw [hX.unstableSet_eq_stableSet_neg hf]
  -- The flow of `-X` only depends on `-X`, so it may be read as adapted to `-w`.
  suffices key : ∀ (g : ℙ ℝ (Fin 3 → ℝ) → ℝ) (hg : IsAdaptedPseudoGradient g (-X)),
      g = projectiveMomentFunction ℝ (-w) →
        hg.flow.stableSet (Projectivization.mk ℝ (Pi.single k 1 : Fin 3 → ℝ) (by simp)) =
          affineOpen k from key _ (hX.neg hf) hneg
  rintro g hg rfl
  exact hg.stableSet_mk_single_projectiveMomentFunction_real
    (fun ε x ↦ by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hXε])
    (fun a b hab ↦ hw (by simpa using hab)) fun l hl ↦ neg_lt_neg (hk l hl)

include hXε in
/-- *The unstable manifolds of the saddle and of the minimum lie on a line.* Let $`[e_k]` be the
maximum of the moment function on $`\mathbb{R}\mathbb{P}^2`, for distinct weights, and {lean}`X` an
adapted pseudo-gradient commuting with the sign changes. Then every point coming from another
critical point {lean}`c` lies on the line $`v_k = 0`. -/
theorem notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real (hw : Injective w)
    {k : Fin 3} (hk : ∀ l, l ≠ k → w l < w k) {c y : ℙ ℝ (Fin 3 → ℝ)}
    (hc : c ≠ Projectivization.mk ℝ (Pi.single k 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ hX.flow.unstableSet c) :
    y ∉ affineOpen k := by
  rw [← hX.unstableSet_mk_single_projectiveMomentFunction_real hXε hw hk]
  exact fun hyk ↦ hc (Classical.byContradiction fun hne ↦
    disjoint_left.1 (Flow.disjoint_unstableSet hne) hy hyk)

end IsAdaptedPseudoGradient

end TauCeti
