/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Topology.CellularSet.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# Manifolds with two critical points are spheres

Let $`f` be a smooth function on a compact boundaryless manifold $`M` of dimension $`m`, with
exactly two critical points. Then $`M` is the union of two open sets, each homeomorphic to
$`\mathbb{R}^m` ({forward}`TauCeti.exists_twoEuclideanOpenCover_of_two_criticalPoints`). The
critical points may be degenerate: no Hessian condition is assumed, so the Morse lemma is not
available and the proof uses only the descending flow of $`f`.

When $`f` is not constant, its two critical points are its unique minimum $`x_0` and its unique
maximum $`x_1`, and every value strictly between $`f x_0` and $`f x_1` is regular. Choose open
neighbourhoods $`B` of $`x_0` and $`V` of $`x_1`, each homeomorphic to $`\mathbb{R}^m`. Since $`x_0`
is the unique minimum, a whole sublevel $`\{f \le a\}` with $`a > f x_0` lies in $`B`; since $`x_1`
is the unique maximum, the compact set $`M \setminus V` lies in a sublevel $`\{f \le b\}` with
$`b < f x_1`. The band $`f^{-1}[a, b]` is compact and free of critical points, so a diffeomorphism
$`\Phi` of $`M` carries $`\{f \le b\}` onto $`\{f \le a\}`
({name}`TauCeti.exists_diffeomorph_sublevel`). Hence $`\Phi` maps $`M \setminus V` into $`B`, and
the open sets $`\Phi^{-1}(B)`, homeomorphic to $`B`, and $`V` cover $`M`. When $`f` is constant,
every point is critical, so $`M` consists of the two critical points, and their coordinate
neighbourhoods cover it.

A compact Hausdorff space covered by two open sets homeomorphic to $`\mathbb{R}^m`, $`m > 0`, is
homeomorphic to the sphere $`S^m` (Milnor 1959, Corollary 1; Rosen 1960, Lemma 1;
{name}`TauCeti.nonempty_homeomorph_sphere_of_two_euclidean_opens`). With this cover it gives Reeb's
sphere theorem for functions with two possibly degenerate critical points
({forward}`TauCeti.nonempty_homeomorph_sphere_of_two_criticalPoints`): $`M` is homeomorphic to
$`S^m`. In dimension $`0` the two coordinate neighbourhoods are distinct points, so collapsing the
complement of the first one is a homeomorphism onto the one-point compactification of a point, which
is $`S^0`. For Morse functions that theorem is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Reeb")}`TauCeti.IsMorse.nonempty_homeomorph_sphere_of_totalCriticalCount_eq_two`,
proved by gluing two discs. Neither theorem identifies $`M` with the standard sphere up to
diffeomorphism.

## Main results

* {forward}`TauCeti.exists_diffeomorph_mem_of_two_criticalPoints`: a diffeomorphism of $`M` carrying
  the complement of a neighbourhood of the maximum into a neighbourhood of the minimum.
* {forward}`TauCeti.exists_twoEuclideanOpenCover_of_two_criticalPoints`: the cover of $`M` by two
  open sets homeomorphic to $`\mathbb{R}^m`.
* {forward}`TauCeti.nonempty_homeomorph_sphere_of_two_criticalPoints`: *Reeb's theorem for
  degenerate critical points*, $`M` is homeomorphic to $`S^m`.

## References

* J. Milnor, _Sommes de variétés différentiables et structures différentiables des sphères_,
  Bull. Soc. Math. France 87 (1959), 439–444, Theorem 1 and Corollary 1.
* R. H. Rosen, _A weak form of the star conjecture for manifolds_, Notices Amer. Math. Soc. 7
  (1960), abstract 570-28, p. 380, Lemma 1.
* M. Brown, _A proof of the generalized Schoenflies theorem_, Bull. Amer. Math. Soc. 66 (1960),
  74–76.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1 and Remark 1 after Theorem 4.1.
-/

public section

open Filter Set Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {f : M → ℝ}

/-- *Pushing a manifold into a neighbourhood of the minimum.* Let {lean}`f` be a smooth function on
a compact manifold with minimum {lean}`x₀` and maximum {lean}`x₁`, where {lean}`f x₀ < f x₁`, and
whose only critical points are {lean}`x₀` and {lean}`x₁`. For any open neighbourhoods {lean}`B` of
{lean}`x₀` and {lean}`V` of {lean}`x₁`, there is a diffeomorphism of {lean}`M` carrying every point
outside {lean}`V` into {lean}`B`. -/
theorem exists_diffeomorph_mem_of_two_criticalPoints (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x₀ x₁ : M}
    (hx₀ : IsMinOn f univ x₀) (hx₁ : IsMaxOn f univ x₁) (hlt : f x₀ < f x₁)
    (hcrit : ∀ x ∈ criticalPoints I f, x = x₀ ∨ x = x₁) {B V : Set M} (hB : IsOpen B)
    (hx₀B : x₀ ∈ B) (hV : IsOpen V) (hx₁V : x₁ ∈ V) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, ∀ x ∉ V, Φ x ∈ B := by
  have hfc : Continuous f := hf.continuous
  -- The minimum and the maximum are strict: another point attaining either value is critical.
  have hmin (y : M) (hy : y ≠ x₀) : f x₀ < f y :=
    (hx₀ (mem_univ y)).lt_of_ne fun h ↦ hy (hx₀.eq_of_le_of_two_criticalPoints hlt hcrit h.ge)
  have hmax (y : M) (hy : y ≠ x₁) : f y < f x₁ :=
    (hx₁ (mem_univ y)).lt_of_ne fun h ↦ hy (hx₁.eq_of_le_of_two_criticalPoints hlt hcrit h.ge)
  -- On the compact sets `M \ B` and `M \ V`, `f` stays away from its minimum and its maximum.
  obtain ⟨a', ha', ha'B⟩ := hB.isClosed_compl.isCompact.exists_forall_le' hfc.continuousOn
    fun y hy ↦ hmin y fun h ↦ hy (h ▸ hx₀B)
  obtain ⟨b', hb', hb'V⟩ := hV.isClosed_compl.isCompact.exists_forall_le' hfc.neg.continuousOn
    fun y hy ↦ neg_lt_neg (hmax y fun h ↦ hy (h ▸ hx₁V))
  -- A band `[a, b]` strictly between the two critical values, with `{f ≤ a} ⊆ B` and
  -- `M \ V ⊆ {f ≤ b}`.
  set c := (f x₀ + f x₁) / 2 with hc
  set a := min ((f x₀ + a') / 2) c
  set b := max (-b') c
  have hxa : f x₀ < a := lt_min (by linarith) (by linarith)
  have haa' : a < a' := (min_le_left _ _).trans_lt (by linarith)
  have hbx : b < f x₁ := max_lt (by linarith) (by linarith)
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_sublevel hf hab (isClosed_Icc.preimage hfc).isCompact
    fun x hax hxb h0 ↦ by
      rcases hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0) with rfl | rfl <;> linarith
  refine ⟨Φ, fun x hx ↦ by_contra fun hΦB ↦ ?_⟩
  have h₁ : a' ≤ f (Φ x) := ha'B _ hΦB
  have h₂ : f (Φ x) ≤ a := (hΦ x).1.2 ((le_neg.1 (hb'V x hx)).trans (le_max_left _ _))
  linarith

/-- *Two Euclidean open sets covering a manifold with two critical points.* If a smooth function on
a compact boundaryless manifold {lean}`M` modelled on a real vector space of dimension $`m` has
exactly two critical points, then {lean}`M` is the union of two open sets, each homeomorphic to
$`\mathbb{R}^m`. The critical points may be degenerate. No dimension or connectedness hypothesis is
needed; in dimension $`0` the manifold consists of the two critical points. -/
theorem exists_twoEuclideanOpenCover_of_two_criticalPoints (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h2 : totalCriticalCount I f = 2) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin (finrank ℝ E))) ∧
      Nonempty (V ≃ₜ EuclideanSpace ℝ (Fin (finrank ℝ E))) := by
  obtain ⟨x₀, x₁, hx₀, hx₁, -, hcrit, hlt | ⟨-, huniv⟩⟩ :=
    exists_isMinOn_isMaxOn_of_totalCriticalCount_eq_two hf.continuous h2
  · -- The critical points are the minimum `x₀` and the maximum `x₁`.
    obtain ⟨B, hB, hx₀B, ⟨eB⟩⟩ := exists_isOpen_mem_nonempty_homeomorph_euclideanSpace I x₀
    obtain ⟨V, hV, hx₁V, hVe⟩ := exists_isOpen_mem_nonempty_homeomorph_euclideanSpace I x₁
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_mem_of_two_criticalPoints hf hx₀ hx₁ hlt
      (fun x hx ↦ by rwa [hcrit] at hx) hB hx₀B hV hx₁V
    refine ⟨Φ ⁻¹' B, V, hB.preimage Φ.continuous, hV,
      eq_univ_of_forall fun x ↦ (em (x ∈ V)).elim Or.inr fun hx ↦ Or.inl (hΦ x hx),
      ⟨(Φ.toHomeomorph.sets (by rw [Diffeomorph.coe_toHomeomorph])).trans eB⟩, hVe⟩
  -- A constant function: every point is critical, so `M = {x₀, x₁}`.
  obtain ⟨U, hU, hx₀U, hUe⟩ := exists_isOpen_mem_nonempty_homeomorph_euclideanSpace I x₀
  obtain ⟨V, hV, hx₁V, hVe⟩ := exists_isOpen_mem_nonempty_homeomorph_euclideanSpace I x₁
  refine ⟨U, V, hU, hV, eq_univ_of_forall fun x ↦ ?_, hUe, hVe⟩
  have hx : x ∈ criticalPoints I f := huniv ▸ mem_univ x
  rw [hcrit, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  exacts [Or.inl hx₀U, Or.inr hx₁V]

/-- *Reeb's sphere theorem for degenerate critical points.* If a smooth function on a compact
boundaryless manifold {lean}`M` modelled on a real vector space of dimension $`m` has exactly two
critical points, then {lean}`M` is homeomorphic to the sphere $`S^m`. The critical points may be
degenerate, for instance with vanishing Hessian. In dimension $`0` every point is critical, so
{lean}`M` consists of two points, as does $`S^0`. The conclusion is a homeomorphism only: {lean}`M`
need not be diffeomorphic to the standard sphere. -/
theorem nonempty_homeomorph_sphere_of_two_criticalPoints (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h2 : totalCriticalCount I f = 2) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1) := by
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩⟩ :=
    exists_twoEuclideanOpenCover_of_two_criticalPoints hf h2
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hdim
  swap
  · exact nonempty_homeomorph_sphere_of_two_euclidean_opens hU hV hUV eU eV (by simpa using hdim)
      (by simp)
  -- In dimension `0`, `U` and `V` are single points, and `M` is the one-point compactification
  -- of `U`, which is `S⁰`.
  have : Subsingleton (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    Module.finrank_zero_iff (R := ℝ) |>.1 (by simpa using h0)
  -- `U` is not all of `M`, which has two critical points.
  obtain ⟨x, hx⟩ : Uᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    have : Subsingleton M := ((Homeomorph.Set.univ M).symm.trans eU).injective.subsingleton
    have h1 : (criticalPoints I f).encard ≤ 1 :=
      encard_le_one_iff.2 fun a b _ _ ↦ Subsingleton.elim a b
    rw [← totalCriticalCount_def, h2] at h1
    exact absurd h1 (by decide)
  have hVU : V = Uᶜ := by
    have hxV : x ∈ V := (eq_univ_iff_forall.1 hUV x).resolve_left hx
    have : Subsingleton V := eV.injective.subsingleton
    refine (subset_compl_iff_disjoint_right.2 ?_).antisymm fun y hy ↦
      (eq_univ_iff_forall.1 hUV y).resolve_left hy
    refine disjoint_left.2 fun y hy hyU ↦ hx ?_
    have hyx : y = x := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : V) ⟨x, hxV⟩)
    exact hyx ▸ hyU
  have hκ : Topology.IsOpenEmbedding (Subtype.val ∘ eV.symm) :=
    hV.isOpenEmbedding_subtypeVal.comp eV.symm.isOpenEmbedding
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 0 = univ :=
    eq_univ_of_forall fun v ↦ by simp [Subsingleton.elim v 0]
  obtain ⟨h⟩ := IsCellularSet.nonempty_homeomorph_onePoint hU (isCellularSet_closedBall 0 le_rfl)
    hκ (by rw [hball, image_univ, EquivLike.range_comp, Subtype.range_coe, hVU])
  exact ⟨h.trans (eU.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp)))⟩

end TauCeti
