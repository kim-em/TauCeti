/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Homology
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Homology
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# The shifted homology of the critical submanifold across a Morse–Bott level

Let $`f` be a smooth function on a boundaryless manifold $`M`, in the quadratic normal form
$`f = c - s + t` on a tube $`W` around a critical submanifold on the level $`c`, and suppose that
the negative disc bundle $`\{x \in W \mid t(x) = 0,\ s(x) \le \varepsilon\}` is parametrized by the
disc bundle $`D_{\rho}(V)` of a real vector bundle $`V \to B` of rank $`r`, as in
{name}`TauCeti.nonempty_singularHomology_sublevelPair_iso_thomPair`. That theorem identifies the
relative homology $`H_n(M_{c+\varepsilon}, M_{c-\varepsilon})` of the sublevels $`M_t = \{f \le t\}`
with the homology $`H_n(V, V_0)` of the Thom pair of $`V`. This file applies the Thom isomorphism to
it, which gives Bott's description of the contribution of a critical submanifold of index $`r`: the
homology of the base, shifted up by the index.

* Below the index the relative homology vanishes: $`H_n(M_{c+\varepsilon}, M_{c-\varepsilon}) = 0`
  for $`n < r`, with coefficients in any abelian category with coproducts and exact filtered
  colimits ({forward}`TauCeti.isZero_singularHomology_sublevelPair_of_lt_finrank`).
* For a field $`K` and a Thom class of $`V` with coefficients in $`K`,
  $`H_{p+r}(M_{c+\varepsilon}, M_{c-\varepsilon}; K) \cong H_p(B; K)` in every degree $`p`
  ({forward}`TauCeti.nonempty_singularHomology_sublevelPair_iso_singularHomology_of_isThomClass`).
* Such a Thom class exists with no orientation when $`2 = 0` in $`K`, as for
  {forward_lean}`K = ZMod 2`
  ({forward}`TauCeti.nonempty_singularHomology_sublevelPair_iso_singularHomology_of_two_eq_zero`),
  and for every field when $`V` is oriented
  ({forward (full := TauCeti.nonempty_singularHomology_sublevelPair_iso_singularHomology_of_vectorBundleOrientation)}`nonempty_singularHomology_sublevelPair_iso_singularHomology_of_vectorBundleOrientation`).
* For a non-orientable negative bundle the shifted homology of the base must be taken with
  coefficients twisted by the orientation local system $`o(V)`: for every commutative ring $`K`,
  $`\mathbb{Z}` included,
  $`H_{p+r}(M_{c+\varepsilon}, M_{c-\varepsilon}; K) \cong H_p(B; o(V) \otimes K)` with no
  orientation of $`V`
  ({forward}`TauCeti.nonempty_singularHomology_sublevelPair_iso_twistedHomology_signLocalSystem`).
  For a Möbius negative line over a critical circle and $`K = \mathbb{Z}`, the circle contributes
  $`H_0(S^1; o(V)) \cong \mathbb{Z}/2` in degree $`1`, where constant coefficients would give
  $`\mathbb{Z}`
  ({name (scope := "TauCeti.Topology.VectorBundle.Thom.Moebius")}`TauCeti.not_nonempty_moebiusThomPair_singularHomology_one_linearEquiv`).

The twisted identification follows from the twisted Thom isomorphism, which holds over any base
({name (full := TauCeti.VectorBundleOrientationCover.nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem)}`nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem`,
in the namespace {name}`TauCeti.VectorBundleOrientationCover`). That isomorphism holds with the
base, the fibres and the ring in any common universe, so every statement here takes the manifold,
the base, the model fibre and the ring in one universe $`u`.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorem 15.4.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), Theorem 10.4.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Set Topology Module
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {f s t : M → ℝ} {c ε : ℝ} {W : Set M}
  {B : Type u} [TopologicalSpace B] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : B → Type u} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {ρ : TotalSpace F V → ℝ} {g : TotalSpace F V → M}

/-- *Across a Morse–Bott level the relative homology vanishes below the index.* In the setting of
{name}`TauCeti.nonempty_singularHomology_sublevelPair_iso_thomPair`, where the negative disc bundle
of the quadratic normal form $`f = c - s + t` is parametrized by the disc bundle of a real vector
bundle $`V \to B` of rank $`r`, the relative homology
$`H_n(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})` is zero for $`n < r`, with coefficients
in any abelian category with coproducts and exact filtered colimits. -/
theorem isZero_singularHomology_sublevelPair_of_lt_finrank
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hW : IsOpen W) (hs : ContMDiffOn I 𝓘(ℝ) ∞ s W)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t W) (hs₀ : ∀ x ∈ W, 0 ≤ s x) (ht₀ : ∀ x ∈ W, 0 ≤ t x)
    (hf : ∀ x ∈ W, f x = c - s x + t x)
    (hdir : ∀ x ∈ W, t x ≠ 0 → ∃ v : TangentSpace I x,
      mfderiv I 𝓘(ℝ) s x v = 0 ∧ mfderiv I 𝓘(ℝ) t x v ≠ 0)
    (φ : C(unitInterval × W, W)) (hφs : ∀ τ x, s (φ (τ, x)) = s x)
    (hφt : ∀ τ x, t (φ (τ, x)) = τ ^ 2 * t x) (hφ₁ : ∀ x, φ (1, x) = x)
    (hφ₀ : ∀ τ (x : W), t x = 0 → φ (τ, x) = x) (hε : 0 < ε)
    (hK : IsCompact {x | x ∈ W ∧ s x + 2 * t x ≤ 2 * ε})
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ W)
    (hρ : IsFiberGauge ρ)
    (hg : IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict g))
    (hgD : g '' gaugeDiscBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x ≤ ε})
    (hgS : g '' gaugeSphereBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x = ε})
    {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    [HasFilteredColimitsOfSize.{u, u} C] [AB5OfSize.{u, u} C] (R : C) {n : ℕ}
    (hn : n < finrank ℝ F) :
    IsZero ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology R n) :=
  let ⟨e⟩ := nonempty_singularHomology_sublevelPair_iso_thomPair hfs hW hs ht hs₀ ht₀ hf hdir φ
    hφs hφt hφ₁ hφ₀ hε hK hcompact hcrit hρ hg hgD hgS R n
  (isZero_singularHomology_thomPair R hn).of_iso e

omit [FiniteDimensional ℝ F] in
/-- *Across a Morse–Bott level the relative homology is the shifted homology of the critical
submanifold.* In the setting of {name}`TauCeti.nonempty_singularHomology_sublevelPair_iso_thomPair`,
let the negative disc bundle of the quadratic normal form $`f = c - s + t` be parametrized by the
disc bundle of a real vector bundle $`V \to B` of rank $`r`, and let {lean}`u` be a Thom class of
{lean}`V` with coefficients in a field {lean}`K`. Then
$`H_{p + r}(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong H_p(B; K)` for every
degree {lean}`p`. -/
theorem nonempty_singularHomology_sublevelPair_iso_singularHomology_of_isThomClass
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hW : IsOpen W) (hs : ContMDiffOn I 𝓘(ℝ) ∞ s W)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t W) (hs₀ : ∀ x ∈ W, 0 ≤ s x) (ht₀ : ∀ x ∈ W, 0 ≤ t x)
    (hf : ∀ x ∈ W, f x = c - s x + t x)
    (hdir : ∀ x ∈ W, t x ≠ 0 → ∃ v : TangentSpace I x,
      mfderiv I 𝓘(ℝ) s x v = 0 ∧ mfderiv I 𝓘(ℝ) t x v ≠ 0)
    (φ : C(unitInterval × W, W)) (hφs : ∀ τ x, s (φ (τ, x)) = s x)
    (hφt : ∀ τ x, t (φ (τ, x)) = τ ^ 2 * t x) (hφ₁ : ∀ x, φ (1, x) = x)
    (hφ₀ : ∀ τ (x : W), t x = 0 → φ (τ, x) = x) (hε : 0 < ε)
    (hK : IsCompact {x | x ∈ W ∧ s x + 2 * t x ≤ 2 * ε})
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ W)
    (hρ : IsFiberGauge ρ)
    (hg : IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict g))
    (hgD : g '' gaugeDiscBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x ≤ ε})
    (hgS : g '' gaugeSphereBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x = ε})
    {K : Type u} [Field K]
    {u : (thomPair F V).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F V u) (p : ℕ) :
    Nonempty ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology
        (ModuleCat.of K K) (finrank ℝ F + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of B)) := by
  obtain ⟨e⟩ := nonempty_singularHomology_sublevelPair_iso_thomPair hfs hW hs ht hs₀ ht₀ hf hdir φ
    hφs hφt hφ₁ hφ₀ hε hK hcompact hcrit hρ hg hgD hgS (ModuleCat.of K K) (finrank ℝ F + p)
  exact ⟨e ≪≫ homologyThomIso F V p _ rfl u hu⟩

/-- *Across a Morse–Bott level the relative homology in characteristic two is the shifted homology
of the critical submanifold, with no orientation.* In the setting of
{name}`TauCeti.nonempty_singularHomology_sublevelPair_iso_thomPair`, let the negative disc bundle of
the quadratic normal form $`f = c - s + t` be parametrized by the disc bundle of a real vector
bundle $`V \to B` of rank $`r`, and let {lean}`K` be a field of characteristic two, such as
{lean}`ZMod 2`. Then
$`H_{p + r}(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong H_p(B; K)` for every
degree {lean}`p`.
-/
theorem nonempty_singularHomology_sublevelPair_iso_singularHomology_of_two_eq_zero
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hW : IsOpen W) (hs : ContMDiffOn I 𝓘(ℝ) ∞ s W)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t W) (hs₀ : ∀ x ∈ W, 0 ≤ s x) (ht₀ : ∀ x ∈ W, 0 ≤ t x)
    (hf : ∀ x ∈ W, f x = c - s x + t x)
    (hdir : ∀ x ∈ W, t x ≠ 0 → ∃ v : TangentSpace I x,
      mfderiv I 𝓘(ℝ) s x v = 0 ∧ mfderiv I 𝓘(ℝ) t x v ≠ 0)
    (φ : C(unitInterval × W, W)) (hφs : ∀ τ x, s (φ (τ, x)) = s x)
    (hφt : ∀ τ x, t (φ (τ, x)) = τ ^ 2 * t x) (hφ₁ : ∀ x, φ (1, x) = x)
    (hφ₀ : ∀ τ (x : W), t x = 0 → φ (τ, x) = x) (hε : 0 < ε)
    (hK : IsCompact {x | x ∈ W ∧ s x + 2 * t x ≤ 2 * ε})
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ W)
    (hρ : IsFiberGauge ρ)
    (hg : IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict g))
    (hgD : g '' gaugeDiscBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x ≤ ε})
    (hgS : g '' gaugeSphereBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x = ε})
    (K : Type u) [Field K] (h2 : (2 : K) = 0) (p : ℕ) :
    Nonempty ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology
        (ModuleCat.of K K) (finrank ℝ F + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj (TopCat.of B)) :=
  let ⟨_, hu⟩ := exists_isThomClass_of_two_eq_zero (F := F) (E := V) K h2
  nonempty_singularHomology_sublevelPair_iso_singularHomology_of_isThomClass hfs hW hs ht hs₀ ht₀
    hf hdir φ hφs hφt hφ₁ hφ₀ hε hK hcompact hcrit hρ hg hgD hgS hu p

/-- *Across a Morse–Bott level with oriented negative bundle the relative homology is the shifted
homology of the critical submanifold.* In the setting of
{name}`TauCeti.nonempty_singularHomology_sublevelPair_iso_thomPair`, let the negative disc bundle of
the quadratic normal form $`f = c - s + t` be parametrized by the disc bundle of an oriented real
vector bundle $`V \to B` of rank $`r`. Then
$`H_{p + r}(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong H_p(B; K)` for every
field {lean}`K`, for instance $`\mathbb{Q}`, and every degree {lean}`p`. -/
theorem nonempty_singularHomology_sublevelPair_iso_singularHomology_of_vectorBundleOrientation
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hW : IsOpen W) (hs : ContMDiffOn I 𝓘(ℝ) ∞ s W)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t W) (hs₀ : ∀ x ∈ W, 0 ≤ s x) (ht₀ : ∀ x ∈ W, 0 ≤ t x)
    (hf : ∀ x ∈ W, f x = c - s x + t x)
    (hdir : ∀ x ∈ W, t x ≠ 0 → ∃ v : TangentSpace I x,
      mfderiv I 𝓘(ℝ) s x v = 0 ∧ mfderiv I 𝓘(ℝ) t x v ≠ 0)
    (φ : C(unitInterval × W, W)) (hφs : ∀ τ x, s (φ (τ, x)) = s x)
    (hφt : ∀ τ x, t (φ (τ, x)) = τ ^ 2 * t x) (hφ₁ : ∀ x, φ (1, x) = x)
    (hφ₀ : ∀ τ (x : W), t x = 0 → φ (τ, x) = x) (hε : 0 < ε)
    (hK : IsCompact {x | x ∈ W ∧ s x + 2 * t x ≤ 2 * ε})
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ W)
    (hρ : IsFiberGauge ρ)
    (hg : IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict g))
    (hgD : g '' gaugeDiscBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x ≤ ε})
    (hgS : g '' gaugeSphereBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x = ε})
    {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (o : VectorBundleOrientation F V ι) (K : Type u) [Field K]
    (p : ℕ) :
    Nonempty ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology
        (ModuleCat.of K K) (finrank ℝ F + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj (TopCat.of B)) :=
  let ⟨_, hu⟩ := o.exists_isThomClass hι K
  nonempty_singularHomology_sublevelPair_iso_singularHomology_of_isThomClass hfs hW hs ht hs₀ ht₀
    hf hdir φ hφs hφt hφ₁ hφ₀ hε hK hcompact hcrit hρ hg hgD hgS hu p

/-- *Across a Morse–Bott level the relative homology is the shifted homology of the critical
submanifold twisted by the orientation of the negative bundle.* In the setting of
{name}`TauCeti.nonempty_singularHomology_sublevelPair_iso_thomPair`, let the negative disc bundle of
the quadratic normal form $`f = c - s + t` be parametrized by the disc bundle of a real vector
bundle $`V \to B` of rank $`r`, orientable or not, with orientation local system $`o(V)`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`). Then
$`H_{p + r}(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong H_p(B; o(V) \otimes K)`
for every commutative ring {lean}`K`, for instance $`\mathbb{Z}`, and every degree {lean}`p`. -/
theorem nonempty_singularHomology_sublevelPair_iso_twistedHomology_signLocalSystem
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hW : IsOpen W) (hs : ContMDiffOn I 𝓘(ℝ) ∞ s W)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t W) (hs₀ : ∀ x ∈ W, 0 ≤ s x) (ht₀ : ∀ x ∈ W, 0 ≤ t x)
    (hf : ∀ x ∈ W, f x = c - s x + t x)
    (hdir : ∀ x ∈ W, t x ≠ 0 → ∃ v : TangentSpace I x,
      mfderiv I 𝓘(ℝ) s x v = 0 ∧ mfderiv I 𝓘(ℝ) t x v ≠ 0)
    (φ : C(unitInterval × W, W)) (hφs : ∀ τ x, s (φ (τ, x)) = s x)
    (hφt : ∀ τ x, t (φ (τ, x)) = τ ^ 2 * t x) (hφ₁ : ∀ x, φ (1, x) = x)
    (hφ₀ : ∀ τ (x : W), t x = 0 → φ (τ, x) = x) (hε : 0 < ε)
    (hK : IsCompact {x | x ∈ W ∧ s x + 2 * t x ≤ 2 * ε})
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ W)
    (hρ : IsFiberGauge ρ)
    (hg : IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict g))
    (hgD : g '' gaugeDiscBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x ≤ ε})
    (hgS : g '' gaugeSphereBundle ρ = {x | x ∈ W ∧ t x = 0 ∧ s x = ε})
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) (K : Type u) [CommRing K] (p : ℕ) :
    Nonempty ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology
        (ModuleCat.of K K) (finrank ℝ F + p) ≅
      LocalCoefficientSystem.twistedHomology
        (VectorBundleOrientationCover.signLocalSystem F V K hι) p) := by
  obtain ⟨e⟩ := nonempty_singularHomology_sublevelPair_iso_thomPair hfs hW hs ht hs₀ ht₀ hf hdir φ
    hφs hφt hφ₁ hφ₀ hε hK hcompact hcrit hρ hg hgD hgS (ModuleCat.of K K) (finrank ℝ F + p)
  -- The twisted Thom isomorphism computes the homology of the Thom pair over every ring.
  obtain ⟨e'⟩ := open VectorBundleOrientationCover in
    nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem (F := F) (E := V) hι K p
  rw [Nat.add_comm] at e'
  exact ⟨e ≪≫ e'⟩

end TauCeti
