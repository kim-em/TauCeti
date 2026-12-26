/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
public import TauCeti.Topology.FiberBundle.Empty
public import TauCeti.Topology.Grassmannian.ForgetLast
public import TauCeti.Topology.Grassmannian.StiefelFibration.Unitary
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# The sphere bundles $`V_{r+1}(\mathbb{k}^N) \to V_r(\mathbb{k}^N)` and connectivity of Stiefel
manifolds

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}` (any {forward_lean}`RCLike 𝕜`), and let
$`d = \operatorname{finrank}(\mathbb{R}, \mathbb{k})` be its real dimension. Deleting the last
vector of an orthonormal frame is the map
$`\operatorname{forgetLast} : V_{r+1}(\mathbb{k}^N) \to V_r(\mathbb{k}^N)`, whose fibres are the
unit spheres of the orthogonal complements of the frames
({name (full := TauCeti.finiteOrthonormalFrame.forgetLastFiberSphere)}`finiteOrthonormalFrame.forgetLastFiberSphere`),
unit spheres of $`\mathbb{k}^{N-r}`, of real dimension $`d(N - r) - 1`. This map is a locally
trivial bundle with this sphere as fibre, and hence a Serre fibration; for $`N \le r` the total
space and the sphere are empty. The map is equivariant for the unitary group $`U(N)`, so a
continuous local section of the orbit map $`U(N) \to V_r(\mathbb{k}^N)` through the standard frame
(which is the unitary Stiefel fibration {name}`TauCeti.unitaryFrameMap`) translates the fibre over
the standard frame onto the nearby fibres ({name}`TauCeti.equivariantLocalSectionTrivialization`).

Since the fibre is $`(d(N - r) - 2)`-connected, the map is $`(d(N - r) - 1)`-connected. Starting
from the one-point space $`V_0(\mathbb{k}^N)`, induction along the tower
$`V_r(\mathbb{k}^N) \to V_{r-1}(\mathbb{k}^N) \to \cdots \to V_0(\mathbb{k}^N)` shows that the
homotopy groups $`\pi_k` of $`V_r(\mathbb{k}^N)` vanish for $`k + 1 < d(N - r + 1)`. Over
$`\mathbb{R}` this says that $`V_r(\mathbb{R}^N)` is $`(N - r - 1)`-connected, and over
$`\mathbb{C}` that $`V_r(\mathbb{C}^N)` is $`2(N - r)`-connected; in particular every complex
Stiefel manifold $`V_r(\mathbb{C}^N)`, $`r \le N`, is path-connected, including the unitary group
$`V_N(\mathbb{C}^N) \cong U(N)`.

For $`r = 1` the base is the unit sphere ({name}`TauCeti.finiteOrthonormalFrame.sphereHomeomorph`),
and the map sends an orthonormal two-frame to its first vector: for $`\mathbb{k} = \mathbb{C}` this
is the sphere bundle $`S^{2N-3} \to V_2(\mathbb{C}^N) \to S^{2N-1}` of ordered orthonormal
two-frames of $`\mathbb{C}^N` over their first vector.

## Main results

* {forward}`TauCeti.finiteOrthonormalFrame.exists_trivialization_forgetLast`: forgetting the last
  vector has a chart around each frame, with fibre the unit sphere of $`\mathbb{k}^{N-r}`.
* {forward}`TauCeti.finiteOrthonormalFrame.forgetLast_mem_serreFibrations`: it is a Serre fibration.
* {forward}`TauCeti.finiteOrthonormalFrame.isNConnected_forgetLast`: it is a
  $`(d(N - r) - 1)`-connected map.
* {forward}`TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup`: $`\pi_k(V_r(\mathbb{k}^N))`
  is trivial for $`k + 1 + d r < d(N + 1)`;
  {forward}`TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup_real` and
  {forward}`TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup_complex` are the cases
  $`k + r < N` over $`\mathbb{R}` and $`k \le 2 (N - r)` over $`\mathbb{C}`.
* {forward}`TauCeti.finiteOrthonormalFrame.nontrivial_homotopyGroup_oneFrame`:
  $`\pi_{N-1}(V_1(\mathbb{R}^N))` is nontrivial for $`N \ge 3`.
* {forward}`TauCeti.finiteOrthonormalFrame.pathConnectedSpace`: $`V_r(\mathbb{k}^N)` is
  path-connected for $`r < N`, and
  {forward}`TauCeti.finiteOrthonormalFrame.pathConnectedSpace_complex`: $`V_r(\mathbb{C}^N)` is
  path-connected for $`r \le N`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Example 4.53 (the fibrations
  $`S^{n-k-1} \to V_{k+1}(\mathbb{R}^n) \to V_k(\mathbb{R}^n)` and their complex analogues, and the
  connectivity of Stiefel manifolds).
* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §25.
-/

public section

open Metric Set Topology Module

noncomputable section

namespace TauCeti.finiteOrthonormalFrame

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-! ### Local triviality -/

/-- Forgetting the last vector $`V_{r+1}(\mathbb{k}^N) \to V_r(\mathbb{k}^N)` has a chart with fibre
the unit sphere of $`\mathbb{k}^{N-r}` around each orthonormal {lean}`r`-frame. For $`N \le r` there
is no orthonormal $`(r + 1)`-frame and the sphere of $`\mathbb{k}^0` is empty, so the chart is
global with empty fibre. -/
theorem exists_trivialization_forgetLast (b : finiteOrthonormalFrame 𝕜 r N) :
    ∃ e : Bundle.Trivialization (sphere (0 : EuclideanSpace 𝕜 (Fin (N - r))) 1)
      (forgetLast : finiteOrthonormalFrame 𝕜 (r + 1) N → finiteOrthonormalFrame 𝕜 r N),
      b ∈ e.baseSet := by
  rcases lt_or_ge r N with h | h
  swap
  · have := isEmpty_of_lt (𝕜 := 𝕜) (Nat.lt_succ_of_le h)
    have : IsEmpty (sphere (0 : EuclideanSpace 𝕜 (Fin (N - r))) 1) := by
      rw [Nat.sub_eq_zero_of_le h]
      infer_instance
    exact ⟨Bundle.Trivialization.ofIsEmpty _ _, by simp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, hb⟩ := exists_trivialization_unitaryFrameMap (r := r) (m := m + 1) b
  let := unitaryMulAction 𝕜 (r + 1) (r + m + 1)
  let := unitaryMulAction 𝕜 r (r + m + 1)
  have : ContinuousSMul (Matrix.unitaryGroup (Fin (r + m + 1)) 𝕜)
      (finiteOrthonormalFrame 𝕜 (r + 1) (r + m + 1)) :=
    ⟨continuous_unitaryMap⟩
  obtain ⟨e₀, he₀⟩ := forgetLast_surjective h (standard 𝕜 h.le)
  -- The unitary Stiefel fibration is the orbit map of the standard frame, so the inverse of its
  -- chart at the fibre coordinate `1` is a local section of that orbit map.
  let e := equivariantLocalSectionTrivialization forgetLast continuous_forgetLast
    (fun A g ↦ forgetLast_unitaryMap A g) _ ⟨e₀, he₀⟩ c.baseSet c.open_baseSet
    (fun f ↦ c.toOpenPartialHomeomorph.symm (f, 1)) c.continuousOn_symm_prodMk_left
    fun f hf ↦ (unitaryFrameMap_eq_smul_standard _).symm.trans (c.proj_symm_apply' hf)
  refine ⟨e.transFiberHomeomorph (forgetLastFiberSphere _), ?_⟩
  simpa only [Bundle.Trivialization.transFiberHomeomorph, e,
    equivariantLocalSectionTrivialization_baseSet]
    using hb

/-- Forgetting the last vector $`V_{r+1}(\mathbb{k}^N) \to V_r(\mathbb{k}^N)` is a Serre fibration:
it is locally trivial with fibre the unit sphere of $`\mathbb{k}^{N-r}`. -/
theorem forgetLast_mem_serreFibrations :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨forgetLast, continuous_forgetLast⟩ :
        _root_.TopCat.of (finiteOrthonormalFrame 𝕜 (r + 1) N) ⟶
          _root_.TopCat.of (finiteOrthonormalFrame 𝕜 r N)) :=
  TopCat.mem_serreFibrations_of_exists_trivialization exists_trivialization_forgetLast

/-! ### Connectivity -/

/-- For $`r < N`, forgetting the last vector $`V_{r+1}(\mathbb{k}^N) \to V_r(\mathbb{k}^N)` is a
$`(d(N - r) - 1)`-connected map, where $`d = \operatorname{finrank}(\mathbb{R}, \mathbb{k})`: its
fibres are unit spheres of $`\mathbb{k}^{N-r}`, of real dimension $`d(N - r) - 1`, which are
$`(d(N - r) - 2)`-connected. -/
theorem isNConnected_forgetLast (h : r < N) :
    (⟨forgetLast, continuous_forgetLast⟩ :
      C(finiteOrthonormalFrame 𝕜 (r + 1) N, finiteOrthonormalFrame 𝕜 r N)).IsNConnected
        (finrank ℝ 𝕜 * (N - r) - 1) := by
  refine (TopCat.isNConnected_iff_of_mem_serreFibrations forgetLast_mem_serreFibrations _).2
    fun b ↦ ⟨?_, fun e k hk ↦ ?_⟩
  · obtain ⟨g, hg⟩ := forgetLast_surjective h b
    exact ⟨⟨g, hg⟩⟩
  · -- The fibre of the `TopCat` morphism is the fibre `{g // forgetLast g = b}`.
    let φ := ((Homeomorph.refl _).subtype fun _ ↦ Iff.rfl).trans (forgetLastFiberSphere b)
    have hpos : 0 < finrank ℝ 𝕜 * (N - r) := Nat.mul_pos finrank_pos (by omega)
    have hfin : finrank ℝ (EuclideanSpace 𝕜 (Fin (N - r))) = finrank ℝ 𝕜 * (N - r) - 1 + 1 := by
      rw [← finrank_mul_finrank ℝ 𝕜, finrank_euclideanSpace_fin]
      omega
    have := subsingleton_homotopyGroup_sphere_of_lt hfin (N := Fin k) (by simp; omega) (φ e)
    exact (HomotopyGroup.homeomorphEquiv φ e).subsingleton

/-- *Connectivity of Stiefel manifolds.* Let $`d = \operatorname{finrank}(\mathbb{R}, \mathbb{k})`.
The homotopy group of the Stiefel manifold $`V_r(\mathbb{k}^N)` indexed by a finite type of $`k`
cube directions is trivial whenever $`k + 1 + d r < d(N + 1)`, that is $`k + 1 < d(N - r + 1)`. Over
$`\mathbb{R}` this is $`k + r < N`
({forward}`TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup_real`), and over $`\mathbb{C}`
it is $`k \le 2 (N - r)`
({forward}`TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup_complex`). -/
theorem subsingleton_homotopyGroup {M : Type*}
    (h : Nat.card M + 1 + finrank ℝ 𝕜 * r < finrank ℝ 𝕜 * (N + 1))
    (f : finiteOrthonormalFrame 𝕜 r N) :
    Subsingleton (HomotopyGroup M (finiteOrthonormalFrame 𝕜 r N) f) := by
  -- For infinitely many cube directions every homotopy set is trivial.
  cases finite_or_infinite M
  swap
  · infer_instance
  have hd : 0 < finrank ℝ 𝕜 := finrank_pos
  induction r with
  | zero => infer_instance
  | succ r ih =>
    -- `d (r + 1) < d (N + 1)` gives `r < N`, so the last vector can be forgotten.
    have hr : r < N := by
      by_contra! hN
      nlinarith [Nat.mul_le_mul_left (finrank ℝ 𝕜) (Nat.succ_le_succ hN)]
    have := ih (by nlinarith) (forgetLast f)
    refine ((isNConnected_forgetLast hr).map_injective M ?_ f).subsingleton
    have : finrank ℝ 𝕜 * (N - r) + finrank ℝ 𝕜 * (r + 1) = finrank ℝ 𝕜 * (N + 1) := by
      rw [← mul_add]
      congr 1
      omega
    omega

/-- *Connectivity of real Stiefel manifolds.* The Stiefel manifold $`V_r(\mathbb{R}^N)` of
orthonormal {lean}`r`-frames is $`(N - r - 1)`-connected: its homotopy group indexed by a finite
type of $`k` cube directions is trivial whenever $`k + r < N`. -/
theorem subsingleton_homotopyGroup_real {M : Type*} (h : Nat.card M + r < N)
    (f : finiteOrthonormalFrame ℝ r N) :
    Subsingleton (HomotopyGroup M (finiteOrthonormalFrame ℝ r N) f) :=
  subsingleton_homotopyGroup (by simp only [finrank_self]; omega) f

/-- *Connectivity of complex Stiefel manifolds.* The Stiefel manifold $`V_r(\mathbb{C}^N)` of
orthonormal {lean}`r`-frames is $`2(N - r)`-connected: its homotopy group indexed by a finite type
of $`k` cube directions is trivial whenever $`k \le 2 (N - r)`. -/
theorem subsingleton_homotopyGroup_complex {M : Type*} (h : Nat.card M ≤ 2 * (N - r))
    (f : finiteOrthonormalFrame ℂ r N) :
    Subsingleton (HomotopyGroup M (finiteOrthonormalFrame ℂ r N) f) := by
  have hr : r ≤ N := nonempty_iff_le.1 ⟨f⟩
  exact subsingleton_homotopyGroup (by simp only [Complex.finrank_real_complex]; omega) f

/-- The $`(N - 1)`-th homotopy group of $`V_1(\mathbb{R}^N) \cong S^{N-1}` is nontrivial for
$`N \ge 3`, modelled on any finite index type {lean}`M` of $`N - 1` cube directions. -/
theorem nontrivial_homotopyGroup_oneFrame {k : ℕ} {M : Type*} [Finite M] (hM : Nat.card M = k + 2)
    (b : finiteOrthonormalFrame ℝ 1 (k + 3)) :
    Nontrivial (HomotopyGroup M (finiteOrthonormalFrame ℝ 1 (k + 3)) b) := by
  have := nontrivial_homotopyGroup_sphere (n := k) (by simp) (sphereHomeomorph ℝ (k + 3) b)
  exact ((HomotopyGroup.homeomorphEquiv (sphereHomeomorph ℝ (k + 3)) b).trans
    (HomotopyGroup.congrEquiv (Finite.equivFinOfCardEq hM))).nontrivial

/-- For $`r < N`, the Stiefel manifold $`V_r(\mathbb{k}^N)` is path-connected. -/
theorem pathConnectedSpace (h : r < N) : PathConnectedSpace (finiteOrthonormalFrame 𝕜 r N) := by
  obtain ⟨f⟩ := (nonempty_iff_le (𝕜 := 𝕜)).2 h.le
  have hd : 0 < finrank ℝ 𝕜 := finrank_pos
  refine (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) f).2
    (subsingleton_homotopyGroup ?_ f)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  nlinarith

/-- For $`r \le N`, the complex Stiefel manifold $`V_r(\mathbb{C}^N)` is path-connected. For
$`r = N` this includes the unitary group $`U(N) \simeq_{t} V_N(\mathbb{C}^N)`
({name}`TauCeti.finiteOrthonormalFrame.unitaryHomeomorph`), unlike the real case, where
$`V_N(\mathbb{R}^N) \cong O(N)` has two components. -/
theorem pathConnectedSpace_complex (h : r ≤ N) :
    PathConnectedSpace (finiteOrthonormalFrame ℂ r N) := by
  obtain ⟨f⟩ := (nonempty_iff_le (𝕜 := ℂ)).2 h
  exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) f).2
    (subsingleton_homotopyGroup_complex (by simp) f)

end TauCeti.finiteOrthonormalFrame
