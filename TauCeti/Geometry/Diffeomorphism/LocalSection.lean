/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
import TauCeti.Geometry.Manifold.Diffeomorph.PointMotion
import scripts.DocRoles

set_option doc.verso true

/-!
# Local sections of evaluation on the diffeomorphism group

Let $`M` be a compact boundaryless $`C^m` manifold modelled on a finite-dimensional space,
$`1 \le m`, and give the group $`\operatorname{Diff}(M)` of $`C^m` self-diffeomorphisms of $`M` the
weak Whitney topology. Evaluation at a point $`x`, $`g \mapsto g x`, has continuous local sections:
there are an open neighbourhood $`U` of $`x` and a map $`s : M \to \operatorname{Diff}(M)`,
continuous on $`U`, with $`s(z)(x) = z` for $`z \in U` and $`s(x) = 1`
({forward}`TauCeti.exists_continuousOn_diffeomorph_apply_eq`). The diffeomorphisms $`s(z)` can
moreover be chosen to fix every point outside a compact subset of any prescribed neighbourhood of
$`x`.

The section is built from cut-off translations. Read in the chart at $`x`, the maps
$`p \mapsto p + \rho(p) \cdot d`, with $`\rho` a bump function equal to $`1` near $`x`, are
compactly supported diffeomorphisms of the model space carrying $`x` to the point with chart
coordinate $`e(x) + d`, where $`e` is the chart. Extended by the identity outside the chart, they
form a family of diffeomorphisms of $`M` depending jointly $`C^m`-smoothly on $`d` and the point
({name}`TauCeti.exists_contMDiff_family_apply_eq`), hence a continuous map into
$`\operatorname{Diff}(M)`. Flows of vector fields would lose a derivative, since vector fields on a
$`C^m` manifold are only $`C^{m-1}`; cut-off translations do not, so $`C^m` regularity of $`M`
suffices.

Consequently evaluation at $`x_0` is a locally trivial principal bundle over the orbit of $`x_0`,
with structure group the stabilizer $`H` of $`x_0`: over a neighbourhood of each point of the orbit
it has the trivialization $`g \mapsto (g(x_0), \sigma(g(x_0))^{-1} \cdot g)` with inverse
$`(z, h) \mapsto \sigma(z) \cdot h`, for a local section $`\sigma`
({forward}`TauCeti.exists_trivialization_diffeomorph_apply`, by
{name}`TauCeti.orbitMapTrivialization`), and these trivializations are equivariant for right
multiplication by $`H`. The orbits themselves are open and closed
({name (scope := "TauCeti.Geometry.Diffeomorphism.Homogeneity")}`TauCeti.isClopen_orbit_diffeomorph`).
Off the orbit evaluation has empty fibres, so it is trivial over a neighbourhood of a point exactly
when the point lies in the orbit ({forward}`TauCeti.exists_trivialization_diffeomorph_apply_iff`):
on a disconnected manifold it need not be a bundle over all of $`M`.

## Main results

* {forward}`TauCeti.exists_continuousOn_diffeomorph_apply_eq`: evaluation
  $`\operatorname{Diff}(M) \to M` at a point has a continuous local section through the identity, by
  diffeomorphisms supported in a prescribed neighbourhood.
* {forward}`TauCeti.exists_continuousOn_diffeomorph_apply_eq_of_mem_orbit`: evaluation at $`x_0` has
  a continuous local section around every point of the orbit of $`x_0`.
* {forward}`TauCeti.exists_trivialization_diffeomorph_apply`: evaluation at $`x_0` is trivial, with
  fibre the stabilizer of $`x_0` and equivariantly for its right action, over a neighbourhood of
  each point of the orbit of $`x_0`, by the chart $`g \mapsto (g(x_0), \sigma(g(x_0))^{-1} \cdot g)`
  of a continuous local section $`\sigma`.
* {forward}`TauCeti.exists_trivialization_diffeomorph_apply_iff`: evaluation at $`x_0` has a
  trivialization whose base contains $`y` exactly when $`y` lies in the orbit of $`x_0`.

## References

* R. Palais, _Local triviality of the restriction map for embeddings_, Comment. Math. Helv. 34
  (1960), 305–312.
* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia
  (1965), §4, Homogeneity Lemma.
-/

public section

open Set Filter Metric Topology MulAction
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] {m : ℕ∞}

/-! ### The local section -/

section LocalSection

variable [CompactSpace M] [IsManifold I m M]

/-- *Local sections of evaluation.* Let {lean}`M` be a compact boundaryless $`C^m` manifold modelled
on a finite-dimensional space, $`1 \le m`. For every point {lean}`x` of an open set {lean}`V`, there
are an open neighbourhood $`U` of {lean}`x` and a map $`s : M \to \operatorname{Diff}(M)`,
continuous on $`U` for the weak Whitney topology, with $`s(z)(x) = z` for every $`z \in U` and
$`s(x) = 1`. Every $`s(z)` fixes each point outside a compact subset $`K` of {lean}`V`. -/
theorem exists_continuousOn_diffeomorph_apply_eq (hm : 1 ≤ m) {V : Set M} (hV : IsOpen V) {x : M}
    (hx : x ∈ V) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ (K : Set M) (s : M → M ≃ₘ^m⟮I, I⟯ M), IsCompact K ∧ K ⊆ V ∧
      ContinuousOn s U ∧ s x = 1 ∧ (∀ z ∈ U, s z x = z) ∧ ∀ z, EqOn (s z) id Kᶜ := by
  obtain ⟨U, hU, hxU, K, S, f, hK, hKV, hS, hf, hSx, hS1, hSK⟩ :=
    exists_contMDiff_family_apply_eq (I := I) hm hV hx
  exact ⟨U, hU.mem_nhds hxU, hU, K, fun z ↦ S (f z), hK, hKV,
    hS.continuous_diffeomorphWeakWhitney.comp_continuousOn hf, hS1, hSx, fun z ↦ hSK (f z)⟩

/-! ### Local triviality of evaluation -/

/-- Evaluation $`g \mapsto g(x_0) : \operatorname{Diff}(M) \to M` has a section $`\sigma`,
$`\sigma z x_0 = z`, continuous on an open neighbourhood of any point {lean}`y` of the orbit of
{lean}`x₀`. -/
theorem exists_continuousOn_diffeomorph_apply_eq_of_mem_orbit (hm : 1 ≤ m) {x₀ y : M}
    (hy : y ∈ orbit (M ≃ₘ^m⟮I, I⟯ M) x₀) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ σ : M → M ≃ₘ^m⟮I, I⟯ M, ContinuousOn σ U ∧
      ∀ z ∈ U, σ z x₀ = z := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 hy
  rw [Diffeomorph.smul_def]
  obtain ⟨U, hUx, hU, -, s, -, -, hs, -, hsU, -⟩ :=
    exists_continuousOn_diffeomorph_apply_eq (I := I) hm isOpen_univ (mem_univ (g x₀))
  refine ⟨U, hU, mem_of_mem_nhds hUx, fun z ↦ s z * g, hs.mul continuousOn_const, fun z hz ↦ ?_⟩
  rw [Diffeomorph.mul_apply]
  exact hsU z hz

/-- *Evaluation is a locally trivial principal bundle.* Let {lean}`M` be a compact boundaryless
$`C^m` manifold modelled on a finite-dimensional space, $`1 \le m`, and $`x_0 : M`. Over a
neighbourhood of every point {lean}`y` of the orbit of {lean}`x₀` under $`\operatorname{Diff}(M)`,
evaluation $`g \mapsto g(x_0) : \operatorname{Diff}(M) \to M` has a trivialization $`e` with fibre
the stabilizer {lean}`H` of {lean}`x₀`, equivariant for right multiplication by {lean}`H`. It is the
chart of a section $`\sigma` of evaluation, continuous on the base of $`e`: $`e` sends $`g` to
$`(g(x_0), \sigma(g(x_0))^{-1} \cdot g)`, and its inverse sends $`(z, h)` to $`\sigma(z) \cdot h`.
-/
theorem exists_trivialization_diffeomorph_apply (hm : 1 ≤ m) {x₀ y : M}
    (hy : y ∈ orbit (M ≃ₘ^m⟮I, I⟯ M) x₀) :
    ∃ (σ : M → M ≃ₘ^m⟮I, I⟯ M) (e : Bundle.Trivialization (stabilizer (M ≃ₘ^m⟮I, I⟯ M) x₀)
        (fun g : M ≃ₘ^m⟮I, I⟯ M ↦ g x₀)),
      y ∈ e.baseSet ∧ ContinuousOn σ e.baseSet ∧ (∀ z ∈ e.baseSet, σ z x₀ = z) ∧
      (∀ g ∈ e.source, ((e g).2 : M ≃ₘ^m⟮I, I⟯ M) = (σ (g x₀))⁻¹ * g) ∧
      (∀ p, e.toOpenPartialHomeomorph.symm p = σ p.1 * p.2) ∧
      ∀ g ∈ e.source, ∀ h : stabilizer (M ≃ₘ^m⟮I, I⟯ M) x₀,
        e (g * h) = ((e g).1, (e g).2 * h) := by
  obtain ⟨U, hU, hyU, σ, hσ, hσU⟩ :=
    exists_continuousOn_diffeomorph_apply_eq_of_mem_orbit hm hy
  -- Evaluation `g ↦ g x₀` is the orbit map `g ↦ g • x₀` by definition (`Diffeomorph.smul_def`).
  let e := orbitMapTrivialization x₀ (Diffeomorph.continuous_eval_const x₀) U hU σ hσ hσU
  have he : e.baseSet = U := orbitMapTrivialization_baseSet
  have hsource (g : M ≃ₘ^m⟮I, I⟯ M) (hg : g ∈ e.source) : g x₀ ∈ U := he ▸ e.mem_source.1 hg
  refine ⟨σ, e, he ▸ hyU, he ▸ hσ, he ▸ hσU,
    fun g hg ↦ orbitMapTrivialization_fiberCoordinate (hsource g hg),
    orbitMapTrivialization_symm_apply,
    fun g hg h ↦ orbitMapTrivialization_apply_mul (hsource g hg) h⟩

/-- *Evaluation is trivial exactly over the orbit.* Let {lean}`M` be a compact boundaryless $`C^m`
manifold modelled on a finite-dimensional space, $`1 \le m`, and $`x_0 : M`. Evaluation
$`g \mapsto g(x_0) : \operatorname{Diff}(M) \to M` has a trivialization, with fibre the stabilizer
of {lean}`x₀`, whose base contains {lean}`y` exactly when {lean}`y` lies in the orbit of {lean}`x₀`.
Its fibre over a point outside the orbit is empty, so no trivialization reaches that point. -/
theorem exists_trivialization_diffeomorph_apply_iff (hm : 1 ≤ m) {x₀ y : M} :
    (∃ e : Bundle.Trivialization (stabilizer (M ≃ₘ^m⟮I, I⟯ M) x₀)
        (fun g : M ≃ₘ^m⟮I, I⟯ M ↦ g x₀), y ∈ e.baseSet) ↔
      y ∈ orbit (M ≃ₘ^m⟮I, I⟯ M) x₀ := by
  refine ⟨fun ⟨e, hy⟩ ↦ e.proj_surjOn_baseSet.subset_range hy, fun hy ↦ ?_⟩
  obtain ⟨-, e, hye, -⟩ := exists_trivialization_diffeomorph_apply hm hy
  exact ⟨e, hye⟩

end LocalSection

end TauCeti
