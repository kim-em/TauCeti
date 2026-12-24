/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Pseudoconvex.Morse
public import TauCeti.Geometry.Manifold.Morse.CWModel.Proper
public import TauCeti.Geometry.Manifold.Morse.CWModel.Relative
public import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Topology.CWComplex.Classical.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# CW homotopy models of pseudoconvex complex manifolds and closed holomorphic embeddings

On a boundaryless Hausdorff complex manifold $`M` of complex dimension $`n`, a real Morse function
which is strongly $`q`-pseudoconvex at its critical points has real Morse index at most $`n + q` at
every critical point ({name}`TauCeti.IsManifoldStronglyPseudoconvexAt.manifoldMorseIndex_le`).
Feeding this index bound into the CW model of a proper bounded-below Morse function
({name}`TauCeti.IsMorse.exists_cwComplex_subcomplex_homotopyEquiv_of_manifoldMorseIndex_le`)
upgrades the homological Andreotti–Frankel vanishing theorems of the sublevel homology file and
the exhaustion homology file to genuine homotopy equivalences with finite-dimensional Hausdorff CW
complexes.

## Pseudoconvex Morse and smooth exhaustions

When a proper bounded-below Morse function $`f : M \to \mathbb{R}` is strongly $`q`-pseudoconvex at
its critical points, $`M` admits a regular exhaustion $`a 0 < a 1 < \cdots` and a finite-dimensional
Hausdorff CW homotopy model $`X \simeq_{h} M` exhausted by finite CW subcomplexes
$`W(k) \simeq_{h} \{f \le a(k)\}`, with $`m`-cells corresponding globally and at each stage to the
critical points of index $`m`, and with no cells in dimensions strictly above $`n + q`
({forward}`TauCeti.IsMorse.exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt`,
{forward}`TauCeti.IsMorse.exists_cwComplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt`), and
above $`n` in the strictly plurisubharmonic case $`q = 0` without assuming finite-dimensionality
({name}`FiniteDimensional`) of $`E` over $`\mathbb{C}`
({forward}`TauCeti.IsMorse.exists_cwComplex_homotopyEquiv_of_isManifoldStrictlyPlurisubharmonicAt`).
Across any compact regular band $`f^{-1}[a, b]`, the Morse polynomial identity of $`(M_b, M_a)`
holds already in every degree $`m \ge n + q` rather than only above the real dimension $`2n`, with
quotient coefficients equal to the cellular differential ranks of an auxiliary finite relative CW
complex $`(W, B)` without relative cells above dimension $`n + q`
({forward (full := TauCeti.IsMorse.exists_relCWComplex_sum_range_monomial_sublevelPair_of_isManifoldStronglyPseudoconvexAt)}`IsMorse.exists_relCWComplex_sum_range_monomial_sublevelPair_of_isManifoldStronglyPseudoconvexAt`);
the corresponding truncated Euler equality lives in the sublevel homology file.

When $`f : M \to \mathbb{R}` is smooth, proper, bounded below, and everywhere strongly
$`q`-pseudoconvex — without assuming $`f` is Morse — strong-Whitney Morse perturbation
({name}`TauCeti.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt_sub_compl`)
produces a smooth proper bounded-below strongly $`q`-pseudoconvex Morse exhaustion $`g` within
uniform $`C^0` distance $`1` of $`f` (agreeing with $`f` near any closed set on which $`f` is
already Morse). The sublevel-compatible CW exhaustion of $`g` therefore has regular sublevels
$`\{g \le a(k)\}` sandwiched between $`\{f \le a(k) - 1\}` and $`\{f \le a(k) + 1\}`, and $`M` has
the homotopy type of a finite-dimensional Hausdorff CW complex with no cells above dimension
$`n + q`
({forward}`TauCeti.exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt_sub_compl`,
{forward}`TauCeti.exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`),
and above $`n` in the strictly plurisubharmonic case $`q = 0` without assuming finite-dimensionality
({name}`FiniteDimensional`) of $`E` over $`\mathbb{C}`
({forward}`TauCeti.exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt`).

## Proper holomorphic immersions and closed holomorphic embeddings

Along a proper holomorphic immersion $`i : M \to F` into a proper complex inner product space, there
exist a centre $`z_0 : F`, a Morse squared distance $`x \mapsto \|i(x) - z_0\|^2`, regular
squared-distance values $`a 0 < a 1 < \cdots`, and a finite-dimensional Hausdorff CW homotopy model
exhausted by finite subcomplexes $`W(k) \simeq_{h} \{x \mid \|i(x) - z_0\|^2 \le a(k)\}` whose
$`m`-cells globally and at each stage correspond to the critical points of
$`x \mapsto \|i(x) - z_0\|^2` of index $`m`, with no cells above dimension $`n`
({forward}`TauCeti.exists_cwComplex_subcomplex_homotopyEquiv_norm_sq_sub_comp`). For an arbitrary
proper complex normed target $`F` (which need not carry an inner product) and a source $`M` whose
model $`E` is not assumed finite-dimensional a priori, choosing a complex continuous linear
equivalence
$`F \simeq_{L[\mathbb{C}]} \operatorname{EuclideanSpace}(\mathbb{C}, \operatorname{Fin}(\operatorname{finrank}_{\mathbb{C}} F))`
transfers the immersion to a Euclidean target, while
{forward (full := TauCeti.exists_cwComplex_subcomplex_homotopyEquiv_norm_sq_sub_comp)}`exists_cwComplex_subcomplex_homotopyEquiv_norm_sq_sub_comp`
handles empty $`M` via {name}`PEmpty` and forces $`E` to be finite-dimensional on nonempty $`M` via
the injective derivative. Every Hausdorff complex manifold admitting a proper holomorphic immersion
into a proper complex normed space — and in particular every complex manifold admitting a closed
holomorphic embedding into a finite-dimensional complex normed space, where Hausdorffness of $`M` is
itself inherited from the embedding — therefore has the homotopy type of a finite-dimensional
Hausdorff CW complex with no cells above its complex dimension $`n`
({forward}`TauCeti.exists_cwComplex_homotopyEquiv_of_isProperMap_holomorphic_immersion`,
{forward}`TauCeti.exists_cwComplex_homotopyEquiv_of_isClosedEmbedding`,
{forward}`Manifold.IsImmersion.exists_cwComplex_homotopyEquiv_of_isProperMap`,
{forward}`Manifold.IsImmersion.exists_cwComplex_homotopyEquiv_of_isClosedEmbedding`). Specializing
to polynomial equations gives the Andreotti–Frankel CW homotopy bound $`|\sigma| - |\iota|` (with
compatible sublevel CW subcomplexes and cell-to-critical-point bijections) for any smooth affine
complete intersection $`\operatorname{affineZeroLocus}(p) \subseteq \mathbb{C}^{\sigma}` with
surjective Jacobian ({forward}`TauCeti.exists_cwComplex_subcomplex_homotopyEquiv_affineZeroLocus`,
{forward}`TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus`).

## Checks

* $`\mathbb{C}` and general finite-dimensional complex normed spaces admit CW homotopy models of
  dimension at most their complex dimension ($`0` when subsingleton).
* $`0`-dimensional and empty affine zero loci, and exhaustion-independence of pseudoconvex CW
  models.
* The smooth affine hyperbola $`z_0 z_1 = 1` in $`\mathbb{C}^2` ($`\mathbb{C}^*`) with its homology
  and cohomology check is recorded in
  {module -checked}`TauCeti.Examples.Geometry.Manifold.Complex.AffineHyperbola`, and sharpness of
  properness / closedness on $`\mathbb{C}^2 \setminus \{0\}` in
  {module -checked}`TauCeti.Examples.Geometry.Manifold.Complex.PuncturedSpace`.

## References

* A. Andreotti and T. Frankel, _The Lefschetz theorem on hyperplane sections_, Annals of
  Mathematics (2) 69 (1959), 713–717.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5, Section 5, and Section 7, Theorems 7.1 and 7.2.
* R. Hain, _Notes on the Morse theory of complex manifolds_, Section 2.
-/

public section

noncomputable section

open CategoryTheory Filter Function Module Set Topology Topology.RelCWComplex
open Polynomial (monomial X)
open scoped ContDiff ContinuousMap Manifold Polynomial

universe u

namespace TauCeti

/-! ### Strongly $`q`-pseudoconvex Morse exhaustions and compact regular bands -/

namespace IsMorse

variable {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [T2Space M] {f : M → ℝ}

/-- *Sublevel-compatible CW exhaustion of a strongly {lean}`q`-pseudoconvex Morse function.* Let
{lean}`f` be a proper, bounded-below real Morse function on a Hausdorff complex manifold {lean}`M`
of complex dimension $`n`, strongly {lean}`q`-pseudoconvex at every critical point. Then {lean}`M`
admits a strictly increasing regular exhaustion $`a 0 < a 1 < \cdots` and a finite-dimensional
Hausdorff CW homotopy model $`X \simeq_{h} M` exhausted by finite CW subcomplexes
$`W(k) \simeq_{h} \{f \le a(k)\}`, whose $`m`-cells globally and at each stage correspond to the
critical points of index $`m`, with no cells in dimensions strictly above $`n + q`. -/
theorem exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt {q : ℕ}
    (hf : IsMorse 𝓘(ℝ, E) f) (hp : IsProperMap f) (hbdd : BddBelow (range f))
    (hq : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, IsManifoldStronglyPseudoconvexAt E q f x) :
    ∃ (a : ℕ → ℝ) (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CWComplex (univ : Set X)) (W : ℕ → CWComplex.Subcomplex (univ : Set X))
      (h : X ≃ₕ M) (hW : ∀ k, (W k : Set X) ≃ₕ {x | f x ≤ a k}),
      StrictMono a ∧ Tendsto a atTop atTop ∧ (∀ x, a 0 < f x) ∧
      (∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (a k)) ∧ Monotone W ∧
      (W 0 : Set X) = ∅ ∧ (⋃ k, (W k : Set X)) = univ ∧
      (∀ k, RelCWComplex.Finite (W k : Set X)) ∧
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
      (∀ k (x : (W k : Set X)), (hW k x : M) = h x) ∧
      (∀ k, MapsTo h.symm {x | f x ≤ a k} (W k)) ∧
      (∀ m, Nonempty (cell (univ : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = m})) ∧
      (∀ k m, Nonempty (cell (W k : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Iic (a k) |
          manifoldMorseIndex 𝓘(ℝ, E) f x = m})) ∧
      (∀ m, finrank ℂ E + q < m → IsEmpty (cell (univ : Set X) m)) ∧
      ∀ k m, finrank ℂ E + q < m → IsEmpty (cell (W k : Set X) m) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℂ, E) ∞ M := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  obtain ⟨a, X, _, _, _, W, h, hW, e, hmono, htop, ha0, hreg, hWmono, hW0, hWuniv, hWfin, hfd, -,
      hhW, hsymm, -, hWcell, -, hempty, hWempty⟩ :=
    hf.exists_cwComplex_subcomplex_homotopyEquiv_of_manifoldMorseIndex_le hp hbdd
      fun x hx ↦ (hq x hx).manifoldMorseIndex_le_of_mem_criticalPoints (hf.contMDiff x) hx
  exact ⟨a, X, _, ‹_›, ‹_›, W, h, hW, hmono, htop, ha0, hreg, hWmono, hW0, hWuniv, hWfin, hfd,
    hhW, hsymm, fun m ↦ ⟨e m⟩, hWcell, hempty, hWempty⟩

/-- *CW homotopy model of a strongly {lean}`q`-pseudoconvex Morse exhaustion.* If
$`f : M \to \mathbb{R}` is a proper, bounded-below Morse function on a Hausdorff complex manifold
{lean}`M` of complex dimension $`n` which is strongly {lean}`q`-pseudoconvex at every critical
point, then {lean}`M` is homotopy equivalent to a finite-dimensional Hausdorff CW complex whose
$`m`-cells correspond to the critical points of {lean}`f` of index $`m`, with no cells in dimensions
strictly above $`n + q`. -/
theorem exists_cwComplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt {q : ℕ}
    (hf : IsMorse 𝓘(ℝ, E) f) (hp : IsProperMap f) (hbdd : BddBelow (range f))
    (hq : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, IsManifoldStronglyPseudoconvexAt E q f x) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      (∀ m, Nonempty (cell (univ : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = m})) ∧
      ∀ m, finrank ℂ E + q < m → IsEmpty (cell (univ : Set X) m) := by
  obtain ⟨_, X, instTop, instT2, instCW, _, h, _, -, -, -, -, -, -, -, -, hfd, -, -, hcell, -,
      hempty, -⟩ :=
    hf.exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt hp hbdd hq
  exact ⟨X, instTop, instT2, instCW, hfd, ⟨h.symm⟩, hcell, hempty⟩

omit [FiniteDimensional ℂ E] in
/-- *CW homotopy model of a strictly plurisubharmonic Morse exhaustion.* If $`f : M \to \mathbb{R}`
is a proper, bounded-below Morse function on a Hausdorff complex manifold {lean}`M` of complex
dimension $`n` which is strictly plurisubharmonic at every critical point, then {lean}`M` is
homotopy equivalent to a finite-dimensional Hausdorff CW complex whose $`m`-cells correspond to the
critical points of {lean}`f` of index $`m`, with no cells in dimensions strictly above $`n`. No
separate finite-dimensionality assumption on {lean}`E` is needed. -/
theorem exists_cwComplex_homotopyEquiv_of_isManifoldStrictlyPlurisubharmonicAt
    (hf : IsMorse 𝓘(ℝ, E) f) (hp : IsProperMap f) (hbdd : BddBelow (range f))
    (hpos : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, IsManifoldStrictlyPlurisubharmonicAt E f x) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      (∀ m, Nonempty (cell (univ : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = m})) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  rcases isEmpty_or_nonempty M with hM | _
  · obtain ⟨X, instTop, instT2, instCW, h, hcell, -⟩ := hf.exists_cwComplex_homotopyEquiv hp hbdd
    have hempty (m : ℕ) : IsEmpty (cell (univ : Set X) m) :=
      (hcell m).isEmpty_congr.2 ⟨fun x ↦ hM.elim x.val⟩
    exact ⟨X, instTop, instT2, instCW,
      RelCWComplex.finiteDimensional_of_isEmpty_cell_gt _ (d := 0) fun m _ ↦ hempty m,
      ⟨h.symm⟩, fun m ↦ ⟨hcell m⟩, fun m _ ↦ hempty m⟩
  · have := hp.finiteDimensional_of_manifold 𝓘(ℂ, E)
    simpa only [add_zero] using
      hf.exists_cwComplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt (q := 0) hp hbdd
        fun x hx ↦ (hpos x hx).isManifoldStronglyPseudoconvexAt 0

/-- *Morse polynomial identity of a strongly {lean}`q`-pseudoconvex regular band, with cellular
coefficients.* Let {lean}`f` be a real Morse function on a Hausdorff complex manifold {lean}`M` of
complex dimension $`n`, and let $`a \le b` be regular values with compact band $`f^{-1}[a, b]` such
that {lean}`f` is strongly {lean}`q`-pseudoconvex at every critical point in $`(a, b]`. Then there
is a finite relative CW complex $`(W, B)` without relative cells above dimension $`n + q`, whose
relative $`m`-cells correspond to the critical points of index $`m` in $`(a, b]`, such that the
Morse polynomial identity of $`(M_b, M_a)` holds already in every degree $`m \ge n + q`, with
quotient coefficients equal to the ranks of the cellular differentials of $`(W, B)`. -/
theorem exists_relCWComplex_sum_range_monomial_sublevelPair_of_isManifoldStronglyPseudoconvexAt
    {q : ℕ} (hf : IsMorse 𝓘(ℝ, E) f) {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hq : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioc a b,
      IsManifoldStronglyPseudoconvexAt E q f x) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (B : Set W)
      (_ : RelCWComplex (univ : Set W) B),
      RelCWComplex.Finite (univ : Set W) ∧
      (∀ m, Nonempty (cell (univ : Set W) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex 𝓘(ℝ, E) f x = m})) ∧
      (∀ m, finrank ℂ E + q < m → IsEmpty (cell (univ : Set W) m)) ∧
      ∀ {k : Type u} [DivisionRing k] (V : ModuleCat.{u} k) [Module.Finite k V] {m : ℕ},
        finrank ℂ E + q ≤ m →
        ∑ i ∈ Finset.range (m + 1), monomial i
            ({x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioc a b |
              manifoldMorseIndex 𝓘(ℝ, E) f x = i}.ncard * finrank k V) =
          ∑ i ∈ Finset.range (m + 1),
            monomial i (finrank k ((sublevelPair f hab).singularHomology V i : ModuleCat k)) +
            (1 + X) * ∑ i ∈ Finset.range m, monomial i (finrank k
              (LinearMap.range ((cellularChainComplex (univ : Set W) V).d (i + 1) i).hom)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℂ, E) ∞ M := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  exact hf.exists_relCWComplex_sum_range_monomial_sublevelPair_eq_add_mul_of_manifoldMorseIndex_le
    hab hcompact ha hb fun x hx ↦
      (hq x hx).manifoldMorseIndex_le_of_mem_criticalPoints (hf.contMDiff x) hx.1

end IsMorse

/-! ### Smooth (possibly degenerate) strongly $`q`-pseudoconvex exhaustions -/

section PseudoconvexExhaustion

variable {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [T2Space M]

/-- *Relative perturbed CW exhaustion of a smooth strongly {lean}`q`-pseudoconvex exhaustion.* Let
$`f : M \to \mathbb{R}` be a smooth, proper, bounded-below, everywhere strongly
{lean}`q`-pseudoconvex function on a Hausdorff complex manifold {lean}`M` of complex dimension $`n`,
already Morse on a closed set {lean}`C`. Then there exist a smooth proper bounded-below strongly
{lean}`q`-pseudoconvex Morse exhaustion $`g` within $`C^0` distance $`1` of {lean}`f` (agreeing with
{lean}`f` near {lean}`C`), a regular exhaustion $`a 0 < a 1 < \cdots` for $`g`, and a
finite-dimensional Hausdorff CW homotopy model $`h : X \simeq_{h} M` exhausted by finite CW
subcomplexes $`W(k) \simeq_{h} \{g \le a(k)\}` with
$`\{f \le a(k) - 1\} \subseteq \{g \le a(k)\} \subseteq \{f \le a(k) + 1\}`, the inverse of $`h`
mapping $`\{f \le a(k) - 1\}` into $`W(k)` ({name}`Set.MapsTo`), and no cells in dimensions strictly
above $`n + q`. -/
theorem
    exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt_sub_compl
    {q : ℕ} {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hq : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x)
    {C : Set M} (hC : IsClosed C) (hfC : IsMorseOn 𝓘(ℝ, E) f C) :
    ∃ (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (a : ℕ → ℝ) (X : Type u) (_ : TopologicalSpace X)
      (_ : T2Space X) (_ : CWComplex (univ : Set X))
      (W : ℕ → CWComplex.Subcomplex (univ : Set X))
      (h : X ≃ₕ M) (hW : ∀ k, (W k : Set X) ≃ₕ {x | g x ≤ a k}),
      IsMorse 𝓘(ℝ, E) g ∧ IsProperMap g ∧ BddBelow (range g) ∧
      (∀ x, IsManifoldStronglyPseudoconvexAt E q g x) ∧
      (∀ x, |g x - f x| < 1) ∧ tsupport (fun x ↦ g x - f x) ⊆ Cᶜ ∧
      StrictMono a ∧ Tendsto a atTop atTop ∧
      (∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g (a k)) ∧ Monotone W ∧
      (W 0 : Set X) = ∅ ∧ (⋃ k, (W k : Set X)) = univ ∧
      (∀ k, RelCWComplex.Finite (W k : Set X)) ∧
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
      (∀ k (x : (W k : Set X)), (hW k x : M) = h x) ∧
      (∀ k, {x | f x ≤ a k - 1} ⊆ {x | g x ≤ a k}) ∧
      (∀ k, {x | g x ≤ a k} ⊆ {x | f x ≤ a k + 1}) ∧
      (∀ k, MapsTo h.symm {x | f x ≤ a k - 1} (W k)) ∧
      (∀ m, Nonempty (cell (univ : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) g | manifoldMorseIndex 𝓘(ℝ, E) g x = m})) ∧
      (∀ m, finrank ℂ E + q < m → IsEmpty (cell (univ : Set X) m)) ∧
      ∀ k m, finrank ℂ E + q < m → IsEmpty (cell (W k : Set X) m) := by
  have : IsManifold 𝓘(ℂ, E) ∞ M := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  obtain ⟨g, hgm, hgp, hg_bdd, hg_pos, -, hgf, hgs⟩ :=
    exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt_sub_compl hf hp hbdd hq
      hC hfC
  obtain ⟨a, X, instTop, instT2, instCW, W, h, hW, hmono, htop, -, hreg, hWmono, hW0, hWuniv,
      hWfin, hfd, hhW, hsymm, hcell, -, hempty, hWempty⟩ :=
    hgm.exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt hgp hg_bdd
      fun x _ ↦ hg_pos x
  have hsub₁ (k : ℕ) : {x | f x ≤ a k - 1} ⊆ {x | g x ≤ a k} :=
    ofPred_subset_ofPred.2 fun x hx ↦ by linarith [(abs_lt.1 (hgf x)).2]
  have hsub₂ (k : ℕ) : {x | g x ≤ a k} ⊆ {x | f x ≤ a k + 1} :=
    ofPred_subset_ofPred.2 fun x hx ↦ by linarith [(abs_lt.1 (hgf x)).1]
  exact ⟨g, a, X, instTop, instT2, instCW, W, h, hW, hgm, hgp, hg_bdd, hg_pos, hgf, hgs, hmono,
    htop, hreg, hWmono, hW0, hWuniv, hWfin, hfd, hhW, hsub₁, hsub₂,
    fun k ↦ (hsymm k).mono_left (hsub₁ k), hcell, hempty, hWempty⟩

/-- *CW homotopy model of a smooth strongly {lean}`q`-pseudoconvex exhaustion* (Andreotti–Frankel;
Hain). Every Hausdorff complex manifold {lean}`M` of complex dimension $`n` carrying a smooth,
proper, bounded-below, everywhere strongly {lean}`q`-pseudoconvex function $`f : M \to \mathbb{R}`
(not assumed to be Morse) is homotopy equivalent to a finite-dimensional Hausdorff CW complex with
no cells in dimensions strictly above $`n + q`. -/
theorem exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStronglyPseudoconvexAt
    {q : ℕ} {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hq : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, finrank ℂ E + q < m → IsEmpty (cell (univ : Set X) m) := by
  obtain ⟨_, _, X, instTop, instT2, instCW, _, h, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hfd,
      -, -, -, -, -, hempty, -⟩ :=
    exists_cwComplex_subcomplex_homotopyEquiv_of_isManifoldStronglyPseudoconvexAt_sub_compl
      hf hp hbdd hq isClosed_empty isMorseOn_empty
  exact ⟨X, instTop, instT2, instCW, hfd, ⟨h.symm⟩, hempty⟩

omit [FiniteDimensional ℂ E] in
/-- *CW homotopy model of a smooth strictly plurisubharmonic exhaustion.* Every Hausdorff complex
manifold {lean}`M` of complex dimension $`n` carrying a smooth, proper, bounded-below, everywhere
strictly plurisubharmonic function $`f : M \to \mathbb{R}` (for instance any Stein manifold) is
homotopy equivalent to a finite-dimensional Hausdorff CW complex with no cells in dimensions
strictly above $`n`. No separate finite-dimensionality assumption on {lean}`E` is needed. -/
theorem exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hpos : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  rcases isEmpty_or_nonempty M with hM | _
  · have hm : IsMorse 𝓘(ℝ, E) f := isMorse_iff.2 ⟨hf, fun x _ ↦ hM.elim x⟩
    obtain ⟨X, instTop, instT2, instCW, hfd, h, -, hempty⟩ :=
      hm.exists_cwComplex_homotopyEquiv_of_isManifoldStrictlyPlurisubharmonicAt hp hbdd
        fun x _ ↦ hM.elim x
    exact ⟨X, instTop, instT2, instCW, hfd, h, hempty⟩
  · have := hp.finiteDimensional_of_manifold 𝓘(ℂ, E)
    simpa only [add_zero] using
      exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStronglyPseudoconvexAt (q := 0)
        hf hp hbdd fun x ↦ (hpos x).isManifoldStronglyPseudoconvexAt 0

end PseudoconvexExhaustion

/-! ### Proper holomorphic immersions, closed holomorphic embeddings, and affine zero loci -/

/-- *Squared-distance CW exhaustion along a proper holomorphic immersion.* Let $`i : M \to F` be a
proper holomorphic immersion from a Hausdorff complex manifold {lean}`M` into a proper complex inner
product space {lean}`F`. Then for some centre $`z_0 : F` and regular squared-distance values
$`a 0 < a 1 < \cdots` tending to infinity, {lean}`M` admits a finite-dimensional Hausdorff CW
homotopy model $`X \simeq_{h} M` exhausted by finite CW subcomplexes
$`W(k) \simeq_{h} \{x \mid \|i(x) - z_0\|^2 \le a(k)\}`, with $`m`-cells globally and at each stage
corresponding to the critical points of $`x \mapsto \|i(x) - z_0\|^2` of index $`m`, and with no
cells in dimensions strictly above {lean}`finrank ℂ E`. -/
theorem exists_cwComplex_subcomplex_homotopyEquiv_norm_sq_sub_comp
    {E F : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [ProperSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [T2Space M]
    {i : M → F} (hi : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) i)
    (hinj : ∀ x, Injective (mvfderiv 𝓘(ℂ, E) i x)) (hip : IsProperMap i) :
    ∃ (z₀ : F) (a : ℕ → ℝ) (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CWComplex (univ : Set X)) (W : ℕ → CWComplex.Subcomplex (univ : Set X))
      (h : X ≃ₕ M) (hW : ∀ k, (W k : Set X) ≃ₕ {x | ‖i x - z₀‖ ^ 2 ≤ a k}),
      IsMorse 𝓘(ℝ, E) (fun x ↦ ‖i x - z₀‖ ^ 2) ∧
      StrictMono a ∧ Tendsto a atTop atTop ∧
      (∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ ‖i x - z₀‖ ^ 2) (a k)) ∧ Monotone W ∧
      (W 0 : Set X) = ∅ ∧ (⋃ k, (W k : Set X)) = univ ∧
      (∀ k, RelCWComplex.Finite (W k : Set X)) ∧
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
      (∀ k (x : (W k : Set X)), (hW k x : M) = h x) ∧
      (∀ k, MapsTo h.symm {x | ‖i x - z₀‖ ^ 2 ≤ a k} (W k)) ∧
      (∀ m, Nonempty (cell (univ : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ ‖i y - z₀‖ ^ 2) |
          manifoldMorseIndex 𝓘(ℝ, E) (fun y ↦ ‖i y - z₀‖ ^ 2) x = m})) ∧
      (∀ k m, Nonempty (cell (W k : Set X) m ≃
        ↥{x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ ‖i y - z₀‖ ^ 2) ∩
            {x | ‖i x - z₀‖ ^ 2 ≤ a k} |
          manifoldMorseIndex 𝓘(ℝ, E) (fun y ↦ ‖i y - z₀‖ ^ 2) x = m})) ∧
      (∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m)) ∧
      ∀ k m, finrank ℂ E < m → IsEmpty (cell (W k : Set X) m) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · -- When `M` is empty, `PEmpty` with constant empty subcomplexes witnesses every conjunct.
    let W : ℕ → CWComplex.Subcomplex (univ : Set PEmpty.{u + 1}) :=
      fun _ ↦ ⟨∅, fun _ ↦ ∅, isClosed_empty, by simp⟩
    have hempty (m : ℕ) : IsEmpty (cell (univ : Set PEmpty.{u + 1}) m) :=
      ⟨fun j ↦ PEmpty.elim (map m j 0)⟩
    have hWempty (k m : ℕ) : IsEmpty (cell (W k : Set PEmpty.{u + 1}) m) :=
      ⟨fun j ↦ PEmpty.elim (map m j 0)⟩
    have hEmptySet (s : Set M) : IsEmpty s := ⟨fun x ↦ hM.elim x.val⟩
    have (k : ℕ) : IsEmpty {x : M | ‖i x - 0‖ ^ 2 ≤ (k : ℝ)} := hEmptySet _
    refine ⟨0, Nat.cast, PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, W,
      Homeomorph.empty.toHomotopyEquiv, fun _ ↦ Homeomorph.empty.toHomotopyEquiv, ?_,
      Nat.strictMono_cast, tendsto_natCast_atTop_atTop,
      fun _ ↦ isRegularValue_iff.2 fun x ↦ hM.elim x, monotone_const, rfl,
      eq_univ_of_forall fun x ↦ PEmpty.elim x, fun k ↦ RelCWComplex.finite_of_finite_cells
        (have : IsEmpty (Σ n, cell (W k : Set PEmpty.{u + 1}) n) :=
          ⟨fun ⟨n, j⟩ ↦ (hWempty k n).elim j⟩
        inferInstance),
      RelCWComplex.finiteDimensional_of_isEmpty_cell_gt _ (d := 0) fun m _ ↦ hempty m,
      fun _ x ↦ PEmpty.elim x.val, fun _ x ↦ hM.elim x,
      fun m ↦ ⟨@Equiv.equivOfIsEmpty _ _ (hempty m) (hEmptySet _)⟩,
      fun k m ↦ ⟨@Equiv.equivOfIsEmpty _ _ (hWempty k m) (hEmptySet _)⟩,
      fun m _ ↦ hempty m, fun k m _ ↦ hWempty k m⟩
    · rw [← isMorseOn_univ, univ_eq_empty_iff.2 hM]
      exact isMorseOn_empty
  · have : FiniteDimensional ℂ F := .of_locallyCompactSpace ℂ
    have : FiniteDimensional ℂ E :=
      Module.Finite.of_injective (mvfderiv 𝓘(ℂ, E) i x₀).toLinearMap (hinj x₀)
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℂ, E) ∞ M := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
    have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
    obtain ⟨z₀, hmorse, hprop, hbdd, hidx⟩ :=
      exists_isMorse_isProperMap_bddBelow_and_manifoldMorseIndex_norm_sq_sub_comp_le
        hi.contMDiff hinj hip
    obtain ⟨a, X, instTop, instT2, instCW, W, h, hW, e, hmono, htop, -, hreg, hWmono, hW0, hWuniv,
        hWfin, hfd, -, hhW, hsymm, -, hWcell, -, hempty, hWempty⟩ :=
      hmorse.exists_cwComplex_subcomplex_homotopyEquiv_of_manifoldMorseIndex_le hprop hbdd hidx
    exact ⟨z₀, a, X, instTop, instT2, instCW, W, h, hW, hmorse, hmono, htop, hreg, hWmono, hW0,
      hWuniv, hWfin, hfd, hhW, hsymm, fun m ↦ ⟨e m⟩, hWcell, hempty, hWempty⟩

/-- *CW homotopy model along a proper holomorphic immersion* (Andreotti–Frankel; Milnor, Theorem
7.2). Let $`i : M \to F` be a proper holomorphic immersion from a Hausdorff complex manifold
{lean}`M` into a proper complex normed space {lean}`F` (no inner product on {lean}`F`,
finite-dimensionality of {lean}`E`, or second-countability of {lean}`M` is assumed). Then {lean}`M`
is homotopy equivalent to a finite-dimensional Hausdorff CW complex with no cells in dimensions
strictly above {lean}`finrank ℂ E`. -/
theorem exists_cwComplex_homotopyEquiv_of_isProperMap_holomorphic_immersion
    {E F : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [T2Space M]
    {i : M → F} (hi : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) i)
    (hinj : ∀ x, Injective (mvfderiv 𝓘(ℂ, E) i x)) (hip : IsProperMap i) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  have : FiniteDimensional ℂ F := .of_locallyCompactSpace ℂ
  let L : F ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ F)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hiL : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin (finrank ℂ F)))
      (L.toContinuousLinearMap ∘ i) :=
    L.contDiff.contMDiff.mdifferentiable one_ne_zero |>.comp hi
  have hinjL (x : M) : Injective (mvfderiv 𝓘(ℂ, E) (L.toContinuousLinearMap ∘ i) x) :=
    fun v w hvw ↦ hinj x (L.injective (by
      rw [L.toContinuousLinearMap.mvfderiv_comp_apply (hi x),
        L.toContinuousLinearMap.mvfderiv_comp_apply (hi x)] at hvw
      exact hvw))
  have hipL : IsProperMap (L.toContinuousLinearMap ∘ i) := L.toHomeomorph.isProperMap.comp hip
  obtain ⟨_, _, X, instTop, instT2, instCW, _, h, _, hrest⟩ :=
    exists_cwComplex_subcomplex_homotopyEquiv_norm_sq_sub_comp hiL hinjL hipL
  exact ⟨X, instTop, instT2, instCW, by tauto, ⟨h.symm⟩, by tauto⟩

/-- *The closed holomorphic embedding CW theorem* (Andreotti–Frankel; Milnor, _Morse Theory_,
Theorem 7.2). Let $`i : M \to F` be a holomorphic immersion of a complex manifold {lean}`M` into a
finite-dimensional complex normed space {lean}`F` which is a closed topological embedding. Then
{lean}`M` is homotopy equivalent to a finite-dimensional Hausdorff CW complex with no cells in
dimensions strictly above its complex dimension {lean}`finrank ℂ E`. Neither Hausdorffness of
{lean}`M`, finite-dimensionality of {lean}`E`, nor an inner product on {lean}`F` need be assumed
separately. -/
theorem exists_cwComplex_homotopyEquiv_of_isClosedEmbedding
    {E F : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    {i : M → F} (hi : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) i)
    (hinj : ∀ x, Injective (mvfderiv 𝓘(ℂ, E) i x)) (hclosed : IsClosedEmbedding i) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : T2Space M := hclosed.isEmbedding.t2Space
  exact exists_cwComplex_homotopyEquiv_of_isProperMap_holomorphic_immersion hi hinj
    hclosed.isProperMap

section AffineZeroLocus

/-- *Milnor's squared-distance CW exhaustion of a smooth affine complete intersection.* Let
{lean}`p : ι → MvPolynomial σ ℂ` be a finite polynomial family whose Jacobian matrix is surjective
at every point of $`V = \operatorname{affineZeroLocus}(p)`, so that $`V` is a closed complex
submanifold of $`\mathbb{C}^{\sigma}` of complex dimension $`d = |\sigma| - |\iota|`. Then for some
Euclidean centre $`a`, the squared distance $`y \mapsto \|\operatorname{toLp}(2, y) - a\|^2` is a
Morse function on $`V`, and for regular squared-distance values $`r 0 < r 1 < \cdots` tending to
infinity, $`V` admits a finite-dimensional Hausdorff CW model $`X \simeq_{h} V` exhausted by finite
CW subcomplexes $`W(k) \simeq_{h} \{y \in V \mid \|\operatorname{toLp}(2, y) - a\|^2 \le r(k)\}`,
both {name}`X` and each $`W(k)` have no cells above dimension $`d`, and $`m`-cells correspond
globally and at each stage to the index-$`m` critical points of
$`y \mapsto \|\operatorname{toLp}(2, y) - a\|^2`. -/
theorem exists_cwComplex_subcomplex_homotopyEquiv_affineZeroLocus {σ : Type u} {ι : Type*}
    [Fintype σ] [Fintype ι] {p : ι → MvPolynomial σ ℂ}
    (hp : ∀ x ∈ affineZeroLocus p, Surjective (jacobiMatrixAt p x).mulVec) :
    letI := affineZeroLocusChartedSpace hp
    ∃ (a : EuclideanSpace ℂ σ) (r : ℕ → ℝ) (X : Type u) (_ : TopologicalSpace X)
      (_ : T2Space X) (_ : CWComplex (univ : Set X))
      (W : ℕ → CWComplex.Subcomplex (univ : Set X)) (h : X ≃ₕ affineZeroLocus p)
      (hW : ∀ k, (W k : Set X) ≃ₕ
        {y : affineZeroLocus p | ‖WithLp.toLp 2 (y : σ → ℂ) - a‖ ^ 2 ≤ r k}),
      IsMorse 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℂ)
        (fun y : affineZeroLocus p ↦ ‖WithLp.toLp 2 (y : σ → ℂ) - a‖ ^ 2) ∧
      StrictMono r ∧ Tendsto r atTop atTop ∧
      (∀ k, IsRegularValue 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℂ) 𝓘(ℝ)
        (fun y : affineZeroLocus p ↦ ‖WithLp.toLp 2 (y : σ → ℂ) - a‖ ^ 2) (r k)) ∧
      Monotone W ∧ (W 0 : Set X) = ∅ ∧ (⋃ k, (W k : Set X)) = univ ∧
      (∀ k, RelCWComplex.Finite (W k : Set X)) ∧
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
      (∀ k (x : (W k : Set X)), (hW k x : affineZeroLocus p) = h x) ∧
      (∀ k, MapsTo h.symm
        {y : affineZeroLocus p | ‖WithLp.toLp 2 (y : σ → ℂ) - a‖ ^ 2 ≤ r k} (W k)) ∧
      (∀ m, Nonempty (cell (univ : Set X) m ≃
        ↥{y ∈ criticalPoints 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℂ)
            (fun z : affineZeroLocus p ↦ ‖WithLp.toLp 2 (z : σ → ℂ) - a‖ ^ 2) |
          manifoldMorseIndex 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℂ)
            (fun z : affineZeroLocus p ↦ ‖WithLp.toLp 2 (z : σ → ℂ) - a‖ ^ 2)
            y = m})) ∧
      (∀ k m, Nonempty (cell (W k : Set X) m ≃
        ↥{y ∈ criticalPoints 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℂ)
            (fun z : affineZeroLocus p ↦ ‖WithLp.toLp 2 (z : σ → ℂ) - a‖ ^ 2) ∩
            {y : affineZeroLocus p | ‖WithLp.toLp 2 (y : σ → ℂ) - a‖ ^ 2 ≤ r k} |
          manifoldMorseIndex 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℂ)
            (fun z : affineZeroLocus p ↦ ‖WithLp.toLp 2 (z : σ → ℂ) - a‖ ^ 2)
            y = m})) ∧
      (∀ m, Fintype.card σ - Fintype.card ι < m → IsEmpty (cell (univ : Set X) m)) ∧
      ∀ k m, Fintype.card σ - Fintype.card ι < m → IsEmpty (cell (W k : Set X) m) := by
  let _ := affineZeroLocusChartedSpace hp
  have := isManifold_affineZeroLocus hp 1
  have hclosed : IsClosedEmbedding
      (fun y : affineZeroLocus p ↦ WithLp.toLp 2 (y : σ → ℂ)) :=
    (EuclideanSpace.equiv σ ℂ).symm.toHomeomorph.isClosedEmbedding.comp
      (isClosed_affineZeroLocus p isClosed_singleton).isClosedEmbedding_subtypeVal
  simpa only [Module.finrank_fin_fun] using
    exists_cwComplex_subcomplex_homotopyEquiv_norm_sq_sub_comp
      ((contMDiff_toLp_coe_affineZeroLocus hp 1).mdifferentiable one_ne_zero)
      (injective_mvfderiv_toLp_coe_affineZeroLocus hp) hclosed.isProperMap

/-- *CW homotopy model of a smooth affine complete intersection* (Andreotti–Frankel). Let
$`\operatorname{affineZeroLocus}(p) \subseteq \mathbb{C}^{\sigma}` be the common zero locus of a
polynomial family $`p : \iota \to \mathbb{C}[X_{\sigma}]` whose Jacobian is surjective at every
common zero, a smooth affine complex complete intersection of dimension $`|\sigma| - |\iota|`. Then
{lean}`affineZeroLocus p` is homotopy equivalent to a finite-dimensional Hausdorff CW complex with
no cells in dimensions strictly above $`|\sigma| - |\iota|`. -/
theorem exists_cwComplex_homotopyEquiv_affineZeroLocus {σ : Type u} {ι : Type*}
    [Fintype σ] [Fintype ι] {p : ι → MvPolynomial σ ℂ}
    (hp : ∀ x ∈ affineZeroLocus p, Surjective (jacobiMatrixAt p x).mulVec) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (affineZeroLocus p ≃ₕ X) ∧
      ∀ m, Fintype.card σ - Fintype.card ι < m → IsEmpty (cell (univ : Set X) m) := by
  obtain ⟨_, _, X, instTop, instT2, instCW, _, h, _, hrest⟩ :=
    exists_cwComplex_subcomplex_homotopyEquiv_affineZeroLocus hp
  exact ⟨X, instTop, instT2, instCW, by tauto, ⟨h.symm⟩, by tauto⟩

end AffineZeroLocus

end TauCeti

namespace Manifold.IsImmersion

open Module Set Topology.RelCWComplex

/-- *CW homotopy model along a proper $`C^r` ($`r \ne 0`) holomorphic immersion.* Every Hausdorff
complex manifold admitting a proper $`C^r` ($`r \ne 0`) holomorphic immersion into a proper complex
normed space is homotopy equivalent to a finite-dimensional Hausdorff CW complex with no cells in
dimensions strictly above {lean}`finrank ℂ E`. Neither an inner product on the target,
finite-dimensionality of {lean}`E`, nor a separate {name}`IsManifold` instance need be assumed. -/
theorem exists_cwComplex_homotopyEquiv_of_isProperMap
    {E F : Type*} {M : Type u} {r : ℕ∞ω} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    {i : M → F} (h : IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, F) r i) (hr : r ≠ 0) (hip : IsProperMap i) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  have : IsManifold 𝓘(ℂ, E) r M := h.isManifold
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.2 hr)
  exact TauCeti.exists_cwComplex_homotopyEquiv_of_isProperMap_holomorphic_immersion
    (h.contMDiff.mdifferentiable hr)
    (fun x ↦ TauCeti.injective_mvfderiv_iff.2 (h.mfderiv_injective hr x)) hip

/-- *The closed holomorphic embedding CW theorem for {name}`Manifold.IsImmersion`.* Every complex
manifold admitting a $`C^r` ($`r \ne 0`) holomorphic immersion into a finite-dimensional complex
normed space which is a closed topological embedding is homotopy equivalent to a finite-dimensional
Hausdorff CW complex with no cells in dimensions strictly above {lean}`finrank ℂ E`. -/
theorem exists_cwComplex_homotopyEquiv_of_isClosedEmbedding
    {E F : Type*} {M : Type u} {r : ℕ∞ω} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M]
    {i : M → F} (h : IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, F) r i) (hr : r ≠ 0)
    (hclosed : IsClosedEmbedding i) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : T2Space M := hclosed.isEmbedding.t2Space
  exact h.exists_cwComplex_homotopyEquiv_of_isProperMap hr hclosed.isProperMap

end Manifold.IsImmersion

namespace TauCeti

/-! ### Checks -/

section Checks

open MvPolynomial

/-- *Check: finite-dimensional complex normed spaces.* The identity on any finite-dimensional
complex normed space `E` (in particular `ℂ`, with `finrank ℂ ℂ = 1`) is a closed holomorphic
embedding, yielding a finite-dimensional Hausdorff CW homotopy model with no cells above
`finrank ℂ E` (`0` when `E` is subsingleton). -/
example (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (E ≃ₕ X) ∧
      ∀ m, finrank ℂ E < m → IsEmpty (cell (univ : Set X) m) := by
  let h : Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (@id E) := Manifold.IsImmersion.id
  exact h.exists_cwComplex_homotopyEquiv_of_isClosedEmbedding (by simp) .id

/-- *Check: zero-dimensional complex manifolds.* A `0`-dimensional complex manifold admitting a
closed holomorphic embedding into a finite-dimensional complex normed space has a Hausdorff CW
homotopy model with `0`-cells only (`IsEmpty (cell (univ : Set X) m)` for all `m > 0`). -/
example {E F : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    {i : M → F} (hi : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) i)
    (hinj : ∀ x, Injective (mvfderiv 𝓘(ℂ, E) i x)) (hclosed : IsClosedEmbedding i) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧ Nonempty (M ≃ₕ X) ∧
      ∀ m, 0 < m → IsEmpty (cell (univ : Set X) m) := by
  simpa only [finrank_zero_of_subsingleton] using
    exists_cwComplex_homotopyEquiv_of_isClosedEmbedding hi hinj hclosed

/-- *Check: `0`-dimensional nonempty smooth affine zero locus (`z₀ = 0` in `ℂ¹`).* Its CW
model has no cells in positive dimensions. -/
example :
    let p : Unit → MvPolynomial (Fin 1) ℂ := fun _ ↦ MvPolynomial.X 0
    Nonempty (affineZeroLocus p) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
        Nonempty (affineZeroLocus p ≃ₕ X) ∧
        ∀ k, 0 < k → IsEmpty (cell (univ : Set X) k) := by
  intro p
  have hp : ∀ z ∈ affineZeroLocus p, Surjective (jacobiMatrixAt p z).mulVec := fun z _ ↦
    mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero.2 ⟨0, by simp [p]⟩
  obtain ⟨X, _, _, _, _, hX, hdim⟩ := exists_cwComplex_homotopyEquiv_affineZeroLocus hp
  refine ⟨⟨⟨![0], mem_affineZeroLocus.2 fun _ ↦ by simp [p]⟩⟩, X, _, ‹_›, ‹_›, hX, ?_⟩
  exact fun k hk ↦ hdim k (by simpa only [Fintype.card_fin, Fintype.card_unit] using hk)

/-- *Check: empty smooth affine zero locus (`1 = 0` in `ℂ¹`).* -/
example :
    let p : Unit → MvPolynomial (Fin 1) ℂ := fun _ ↦ 1
    IsEmpty (affineZeroLocus p) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
        Nonempty (affineZeroLocus p ≃ₕ X) ∧
        ∀ k, 0 < k → IsEmpty (cell (univ : Set X) k) := by
  intro p
  have hEmpty : IsEmpty (affineZeroLocus p) :=
    ⟨fun ⟨z, hz⟩ ↦ (one_ne_zero (α := ℂ)) (by
      simpa [p] using mem_affineZeroLocus.1 hz ())⟩
  have hp : ∀ z ∈ affineZeroLocus p, Surjective (jacobiMatrixAt p z).mulVec :=
    fun z hz ↦ hEmpty.elim ⟨z, hz⟩
  obtain ⟨X, _, _, _, _, hX, hdim⟩ := exists_cwComplex_homotopyEquiv_affineZeroLocus hp
  exact ⟨hEmpty, X, _, ‹_›, ‹_›, hX,
    fun k hk ↦ hdim k (by simpa only [Fintype.card_fin, Fintype.card_unit] using hk)⟩

/-- *Check: exhaustion-independence of CW homotopy models.* Any two smooth proper bounded-below
strongly pseudoconvex exhaustions `f₁` (with parameter `q₁`) and `f₂` (with parameter `q₂`) on
`M` yield Hausdorff CW models `X₁` and `X₂` that are directly homotopy equivalent to one another. -/
example {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [T2Space M] {q₁ q₂ : ℕ} {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f₁) (hp₁ : IsProperMap f₁)
    (hbdd₁ : BddBelow (range f₁))
    (hq₁ : ∀ x, IsManifoldStronglyPseudoconvexAt E q₁ f₁ x)
    (hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f₂) (hp₂ : IsProperMap f₂)
    (hbdd₂ : BddBelow (range f₂))
    (hq₂ : ∀ x, IsManifoldStronglyPseudoconvexAt E q₂ f₂ x) :
    ∃ (X₁ X₂ : Type u) (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂)
      (_ : T2Space X₁) (_ : T2Space X₂)
      (_ : CWComplex (univ : Set X₁)) (_ : CWComplex (univ : Set X₂)),
      Nonempty (M ≃ₕ X₁) ∧ Nonempty (M ≃ₕ X₂) ∧ Nonempty (X₁ ≃ₕ X₂) ∧
      (∀ k, finrank ℂ E + q₁ < k → IsEmpty (cell (univ : Set X₁) k)) ∧
      (∀ k, finrank ℂ E + q₂ < k → IsEmpty (cell (univ : Set X₂) k)) := by
  obtain ⟨X₁, _, _, _, _, ⟨h₁⟩, hd₁⟩ :=
    exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStronglyPseudoconvexAt
      hf₁ hp₁ hbdd₁ hq₁
  obtain ⟨X₂, _, _, _, _, ⟨h₂⟩, hd₂⟩ :=
    exists_cwComplex_homotopyEquiv_of_isProperMap_of_isManifoldStronglyPseudoconvexAt
      hf₂ hp₂ hbdd₂ hq₂
  exact ⟨X₁, X₂, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ⟨h₁⟩, ⟨h₂⟩,
    ⟨h₁.symm.trans h₂⟩, hd₁, hd₂⟩

end Checks

end TauCeti
