/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.VectorBundle.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic set of a pseudodifferential operator between vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F` smooth complex vector bundles over
$`M` with finite-dimensional model fibres $`V` and $`W`. A classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`) has a principal symbol
$`\sigma_m(P)(x, \xi) : E_x \to F_x` at every covector $`\xi \in T^*_x M`
({name}`TauCeti.sectionClassicalPrincipalSymbol`). Its *characteristic set*
({forward}`TauCeti.sectionClassicalCharacteristicSet`) is the set of nonzero covectors at which
$`\sigma_m(P)(x, \xi)` is not bijective, a subset of the cotangent bundle
{name}`TauCeti.CotangentBundle`. It is the set that microlocal elliptic regularity,
$`\operatorname{WF}(u) \subseteq \operatorname{WF}(P u) \cup \operatorname{Char}(P)`, adds to the
wave front set of $`P u`. It is the counterpart for bundles of the scalar characteristic set
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.CharacteristicSet")}`TauCeti.classicalCharacteristicSet`,
where the principal symbol is a number and is bijective exactly when it is nonzero.

The characteristic set is conic, and empty exactly when $`P` is elliptic
({forward}`TauCeti.sectionClassicalCharacteristicSet_eq_empty_iff`); more precisely $`P` is elliptic
at $`x` exactly when no covector at $`x` is characteristic. It only depends on the principal symbol,
so it ignores operators of order $`m - 1` and nonzero scalar factors. Between bundles of different
ranks a linear map between the fibres is never bijective, so every nonzero covector is
characteristic ({forward}`TauCeti.sectionClassicalCharacteristicSet_of_finrank_ne`); the same holds
for an operator of order $`m - 1` unless both bundles have rank zero
({forward}`TauCeti.sectionClassicalCharacteristicSet_of_mem_sub_one`).

For a composition $`R \circ P`, the principal symbol is the composition of the principal symbols
({name}`TauCeti.sectionClassicalPrincipalSymbol_comp`), and a composition of linear maps is
bijective when both factors are. So
$`\operatorname{Char}(R \circ P) \subseteq \operatorname{Char}(R) \cup \operatorname{Char}(P)`
({forward}`TauCeti.sectionClassicalCharacteristicSet_comp_subset`), and an elliptic factor does not
change the characteristic set: $`\operatorname{Char}(R \circ P) = \operatorname{Char}(P)` when $`R`
is elliptic, and $`\operatorname{Char}(R \circ P) = \operatorname{Char}(R)` when $`P` is elliptic.
This is how an elliptic parametrix or an elliptic change of order is composed with an operator
without changing where it is characteristic.

The characteristic set is intrinsic and agrees in every chart with the characteristic set of the
chart symbol, defined on $`\mathbb{R}^n` by ellipticity in conic neighbourhoods at large frequencies
({name}`TauCeti.Symbol.characteristicSet`), which for a matrix-valued classical symbol $`a` consists
of the points at which the principal symbol of $`a` is not invertible
({name}`TauCeti.ClassicalSymbol.mem_characteristicSet_toSymbol_iff`). If $`a` is the symbol of the
chart compression $`u \mapsto \varphi \cdot t' (P (t^{-1} ((\psi u) \circ e))) \circ e^{-1}` of $`P`
in a chart $`e` and frames $`t`, $`t'`, then at a point $`x` where $`\varphi \psi` does not vanish
the covector $`\langle \eta, \cdot \rangle \circ de_x` is characteristic for $`P` exactly when
$`(e x, \eta)` is characteristic for $`a`
({forward}`TauCeti.mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet`). This
comparison carries the Euclidean microlocal elliptic regularity of matrix-valued symbols,
{name}`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`,
to the chart symbols of $`P`.

## Main definitions

* {forward}`TauCeti.sectionClassicalCharacteristicSet` $`m` $`P`: the nonzero covectors at which
  $`\sigma_m(P)` is not bijective.

## Main results

* {forward}`TauCeti.mk_smul_mem_sectionClassicalCharacteristicSet_iff`: the characteristic set is
  conic.
* {forward}`TauCeti.isSectionClassicalEllipticAt_iff_forall_notMem_sectionClassicalCharacteristicSet`,
  {forward}`TauCeti.sectionClassicalCharacteristicSet_eq_empty_iff`: $`P` is elliptic at $`x`
  exactly when no covector at $`x` is characteristic, and elliptic exactly when its characteristic
  set is empty.
* {forward}`TauCeti.sectionClassicalCharacteristicSet_add_of_mem_sub_one`,
  {forward}`TauCeti.sectionClassicalCharacteristicSet_smul`: operators of order $`m - 1` and nonzero
  scalar factors do not change the characteristic set.
* {forward}`TauCeti.sectionClassicalCharacteristicSet_of_finrank_ne`,
  {forward}`TauCeti.sectionClassicalCharacteristicSet_of_mem_sub_one`: between bundles of different
  ranks, or for an operator of order $`m - 1` between bundles not both of rank zero, every nonzero
  covector is characteristic.
* {forward}`TauCeti.sectionClassicalCharacteristicSet_comp_subset`,
  {forward}`TauCeti.sectionClassicalCharacteristicSet_comp_of_isSectionClassicalElliptic_left`,
  {forward}`TauCeti.sectionClassicalCharacteristicSet_comp_of_isSectionClassicalElliptic_right`: the
  characteristic set of a composition.
* {forward}`TauCeti.mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet`,
  {forward}`TauCeti.mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet`: the
  characteristic set read in a chart and frames is the characteristic set of the chart symbol.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (the characteristic set of a pseudodifferential operator between sections of vector
  bundles, defined by its principal symbol, and microlocal elliptic regularity).
* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §§7–8.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### The characteristic set -/

variable (m P) in
/-- The *characteristic set* of a classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`: the nonzero covectors $`\xi \in T^*_x M` at which
its principal symbol $`\sigma_m(P)(x, \xi) : E_x \to F_x`
({name}`TauCeti.sectionClassicalPrincipalSymbol`) is not bijective. If {lean}`P` is not of order
{lean}`m`, its principal symbol is $`0` by convention, and every nonzero covector at which $`E_x` or
$`F_x` is nonzero is characteristic. -/
def sectionClassicalCharacteristicSet : Set (CotangentBundle 𝓘(ℝ, CoordinateSpace n) M) :=
  {p | p.snd ≠ 0 ∧ ¬ Function.Bijective (sectionClassicalPrincipalSymbol m P p.proj p.snd)}

@[simp]
theorem mem_sectionClassicalCharacteristicSet_iff
    {p : CotangentBundle 𝓘(ℝ, CoordinateSpace n) M} :
    p ∈ sectionClassicalCharacteristicSet m P ↔
      p.snd ≠ 0 ∧ ¬ Function.Bijective (sectionClassicalPrincipalSymbol m P p.proj p.snd) :=
  Iff.rfl

/-- The characteristic set is conic: it depends on a covector only through its ray. -/
theorem mk_smul_mem_sectionClassicalCharacteristicSet_iff {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {t : ℝ} (ht : 0 < t) :
    TotalSpace.mk x (t • ξ) ∈ sectionClassicalCharacteristicSet m P ↔
      TotalSpace.mk x ξ ∈ sectionClassicalCharacteristicSet m P := by
  have hc : ((t ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ht m).ne'
  simp only [mem_sectionClassicalCharacteristicSet_iff,
    sectionClassicalPrincipalSymbol_smul_covector x ξ ht, ne_eq, smul_eq_zero, ht.ne', false_or,
    LinearMap.bijective_smul_iff hc.isUnit]

/-- *Ellipticity and the characteristic set.* {lean}`P` is elliptic at {lean}`x` exactly when no
covector at {lean}`x` is characteristic. -/
theorem isSectionClassicalEllipticAt_iff_forall_notMem_sectionClassicalCharacteristicSet {x : M} :
    IsSectionClassicalEllipticAt m P x ↔ ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ,
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P := by
  simp [isSectionClassicalEllipticAt_iff]

/-- {lean}`P` is elliptic exactly when its characteristic set is empty. -/
@[simp]
theorem sectionClassicalCharacteristicSet_eq_empty_iff :
    sectionClassicalCharacteristicSet m P = ∅ ↔ IsSectionClassicalElliptic m P := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_iff_forall_notMem_sectionClassicalCharacteristicSet,
    eq_empty_iff_forall_notMem]
  exact ⟨fun h x ξ ↦ h _, fun h p ↦ h p.proj p.snd⟩

/-- *The characteristic set ignores lower order terms.* Adding an operator of order $`m - 1` does
not change the characteristic set. -/
theorem sectionClassicalCharacteristicSet_add_of_mem_sub_one
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (m - 1)) :
    sectionClassicalCharacteristicSet m (P + Q) = sectionClassicalCharacteristicSet m P := by
  ext p
  simp [sectionClassicalPrincipalSymbol_add_of_mem_sub_one hQ]

/-- Multiplying by a nonzero complex number does not change the characteristic set. -/
@[simp]
theorem sectionClassicalCharacteristicSet_smul {c : ℂ} (hc : c ≠ 0) :
    sectionClassicalCharacteristicSet m (c • P) = sectionClassicalCharacteristicSet m P := by
  ext p
  simp only [mem_sectionClassicalCharacteristicSet_iff,
    sectionClassicalPrincipalSymbol_smul_of_ne_zero hc, LinearMap.bijective_smul_iff hc.isUnit]

/-- The identity of $`\Gamma(E)` has no characteristic covectors in order $`0`. -/
@[simp]
theorem sectionClassicalCharacteristicSet_id :
    sectionClassicalCharacteristicSet 0 (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) = ∅ :=
  sectionClassicalCharacteristicSet_eq_empty_iff.2 isSectionClassicalElliptic_id

/-! ### Characteristic covectors everywhere -/

/-- *Bundles of different ranks.* If {lean}`E` and {lean}`F` have different ranks, no linear map
$`E_x \to F_x` is bijective, so every nonzero covector is characteristic for every operator
$`\Gamma(E) \to \Gamma(F)`. -/
theorem sectionClassicalCharacteristicSet_of_finrank_ne (h : finrank ℂ V ≠ finrank ℂ W) :
    sectionClassicalCharacteristicSet m P = {p | p.snd ≠ 0} := by
  ext p
  exact and_iff_left_of_imp fun _ hbij ↦ h (finrank_eq_of_bijective_fiber hbij)

/-- *Operators of lower order are characteristic everywhere.* Unless both bundles have rank zero, an
operator of order $`m - 1` is characteristic in order {lean}`m` at every nonzero covector: its
principal symbol of order {lean}`m` is $`0`, which is not bijective between fibres not both zero. -/
theorem sectionClassicalCharacteristicSet_of_mem_sub_one (hVW : Nontrivial V ∨ Nontrivial W)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators (m - 1)) :
    sectionClassicalCharacteristicSet m P = {p | p.snd ≠ 0} := by
  ext p
  refine and_iff_left_of_imp fun _ hbij ↦ ?_
  rw [sectionClassicalPrincipalSymbol_eq_zero_of_mem_sub_one hP] at hbij
  obtain ⟨hV, hW⟩ := subsingleton_of_bijective_zero_fiber (F := V) (F' := W) p.proj hbij
  exact hVW.elim (fun _ ↦ not_subsingleton V hV) fun _ ↦ not_subsingleton W hW

/-! ### Compositions -/

section Composition

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m' : ℝ}
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}

/-- *The characteristic set of a composition.* For $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`
and $`R : \Gamma(F) \to \Gamma(G)` of order {lean}`m'`, a covector characteristic for $`R \circ P`
in order $`m' + m` is characteristic for {lean}`R` or for {lean}`P`. -/
theorem sectionClassicalCharacteristicSet_comp_subset
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionClassicalCharacteristicSet (m' + m) (R ∘ₗ P) ⊆
      sectionClassicalCharacteristicSet m' R ∪ sectionClassicalCharacteristicSet m P := by
  rintro p ⟨hp, hRP⟩
  by_contra h
  simp only [mem_union, mem_sectionClassicalCharacteristicSet_iff, hp, ne_eq, not_false_eq_true,
    true_and, not_or, not_not] at h
  rw [sectionClassicalPrincipalSymbol_comp hR hP, LinearMap.coe_comp] at hRP
  exact hRP (h.1.comp h.2)

/-- *An elliptic left factor keeps the characteristic set.* If $`R : \Gamma(F) \to \Gamma(G)` of
order {lean}`m'` is elliptic, then $`R \circ P` is characteristic in order $`m' + m` exactly where
{lean}`P` is characteristic in order {lean}`m`. -/
theorem sectionClassicalCharacteristicSet_comp_of_isSectionClassicalElliptic_left
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m' R) :
    sectionClassicalCharacteristicSet (m' + m) (R ∘ₗ P) =
      sectionClassicalCharacteristicSet m P := by
  ext p
  refine and_congr_right fun hp ↦ not_congr ?_
  rw [sectionClassicalPrincipalSymbol_comp hR hP, LinearMap.coe_comp]
  exact (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hRe p.proj) p.snd
    hp).of_comp_iff' _

/-- *An elliptic right factor keeps the characteristic set.* If $`P : \Gamma(E) \to \Gamma(F)` of
order {lean}`m` is elliptic, then $`R \circ P` is characteristic in order $`m' + m` exactly where
{lean}`R` is characteristic in order {lean}`m'`. -/
theorem sectionClassicalCharacteristicSet_comp_of_isSectionClassicalElliptic_right
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    sectionClassicalCharacteristicSet (m' + m) (R ∘ₗ P) =
      sectionClassicalCharacteristicSet m' R := by
  ext p
  refine and_congr_right fun hp ↦ not_congr ?_
  rw [sectionClassicalPrincipalSymbol_comp hR hP, LinearMap.coe_comp]
  exact Function.Bijective.of_comp_iff _
    (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe p.proj) p.snd hp)

end Composition

/-! ### The characteristic set in a chart -/

section Chart

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t] {hE : e.source ⊆ t.baseSet}
  {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']
  {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n V W m}

/-- *The characteristic set in a chart.* Let {lean}`a` be the symbol of the chart compression
$`u \mapsto \varphi \cdot t' (P (t^{-1} ((\psi u) \circ e))) \circ e^{-1}` of a classical
pseudodifferential operator {lean}`P` of order {lean}`m` between bundles, in a chart {lean}`e` whose
source lies in the base sets of the trivializations {lean}`t` and {lean}`t'`. At a point {lean}`x`
of the chart source where $`\varphi \psi` does not vanish, the covector
$`\langle \eta, \cdot \rangle \circ de_x` is characteristic for {lean}`P` exactly when
{lean}`(e x, η)` lies in the characteristic set of {lean}`a`
({name}`TauCeti.Symbol.characteristicSet`), defined by ellipticity of {lean}`a` in conic
neighbourhoods at large frequencies. -/
theorem mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hF : e.source ⊆ t'.baseSet)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y)))
    {x : M} (hx : x ∈ e.source) (hφψ : φ (e x) * ψ (e x) ≠ 0) (η : CoordinateSpace n) :
    TotalSpace.mk x ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x)) ∈
        sectionClassicalCharacteristicSet m P ↔ (e x, η) ∈ a.toSymbol.characteristicSet := by
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  rw [ClassicalSymbol.mem_characteristicSet_toSymbol_iff, mem_sectionClassicalCharacteristicSet_iff,
    isInvertible_coefficient_principal_iff_bijective_sectionClassicalPrincipalSymbol hP hF ha hx
      hφψ]
  exact and_congr_left' (innerSL_comp_mvfderiv_eq_zero_iff he₁ hx).not

/-- *The characteristic set in a chart, at a given covector.* Let {lean}`a` be the symbol of the
chart compression of {lean}`P` by {lean}`φ`, {lean}`ψ` in a chart {lean}`e` and frames {lean}`t`,
{lean}`t'`. At a point {lean}`x` of the chart source where $`\varphi \psi` does not vanish, a
covector $`\xi \in T^*_x M` is characteristic for {lean}`P` exactly when $`(e x, \eta)` lies in the
characteristic set of {lean}`a`, for the chart frequency $`\eta` dual to $`\xi \circ (de_x)^{-1}`.
-/
theorem mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hF : e.source ⊆ t'.baseSet)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y)))
    {x : M} (hx : x ∈ e.source) (hφψ : φ (e x) * ψ (e x) ≠ 0)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    TotalSpace.mk x ξ ∈ sectionClassicalCharacteristicSet m P ↔
      (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) ∈
        a.toSymbol.characteristicSet := by
  conv_lhs => rw [← innerSL_toDual_symm_comp_inverse_mvfderiv
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx ξ]
  exact mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet hP hF ha hx hφψ _

end Chart

end TauCeti
