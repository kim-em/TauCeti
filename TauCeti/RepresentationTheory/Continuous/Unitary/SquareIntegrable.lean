/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.RightTranslation
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Square-integrable irreducible representations have a formal degree

Let $`\pi` be a strongly continuous, topologically irreducible unitary representation of a group
$`G` on a complex Hilbert space $`V`, and let $`\mu` be a left-invariant and inversion-invariant
measure on $`G` (a Haar measure of a unimodular group), positive on open sets. Suppose that some
nonzero vector $`w_0` has square-integrable coefficients:
$`\int |\langle \pi(g) v, w_0 \rangle|^2 \, d\mu(g) < \infty` for every $`v`. Then $`\pi` has a
formal degree for $`\mu`
({forward}`ContRepresentation.IsTopologicallyIrreducible.exists_hasFormalDegree`): there is $`d > 0`
with $`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu(g) = \|v\|^2 \|w\|^2 / d` for *all* $`v, w`.
This is Schur orthogonality for square-integrable representations, from which
{module -checked}`TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Orthogonality` derives the
coefficient isometries and the polarized relations.

The proof:

* The integral $`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu` is symmetric in $`v` and $`w`, by
  unitarity and the inversion invariance of $`\mu`
  ({forward}`ContRepresentation.IsUnitary.lintegral_enorm_inner_sq_comm`), and does not change when
  $`w` is replaced by $`\pi(h) w`, by left invariance
  ({forward}`ContRepresentation.IsUnitary.lintegral_enorm_inner_map_right_sq`), hence also when $`v`
  is replaced by $`\pi(h) v`.
* If all coefficients $`w \mapsto \langle \pi(\cdot) v, w \rangle` of $`v` are square integrable,
  then the coefficient map $`T : V \to L^2(\mu)` ({forward}`ContRepresentation.coeffLp`) is bounded
  by the closed graph theorem (an $`L^2`-convergent sequence converges almost everywhere along a
  subsequence). As $`T(\pi(h) w)` is a left translate of $`T(w)`, the operator $`T^\dagger T`
  commutes with $`\pi`, so it is a scalar $`c` by Schur's lemma
  ({name}`ContRepresentation.IsTopologicallyIrreducible.exists_eq_smul_one`), and
  $`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = c \|w\|^2`
  ({forward}`ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq`).
* The vectors $`v` with all coefficients square integrable form an invariant subspace $`D`
  ({forward}`ContRepresentation.squareIntegrableVectors`,
  {forward}`ContRepresentation.IsUnitary.map_mem_squareIntegrableVectors`) containing $`w_0`.
  Comparing the scalars of $`v \in D` and $`w_0` through the symmetry gives
  $`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = C \|v\|^2 \|w\|^2` for $`v \in D` with one
  constant $`C`, so by Fatou's lemma $`D` is closed, and by irreducibility $`D = V`
  ({forward}`ContRepresentation.IsTopologicallyIrreducible.squareIntegrableVectors_eq_top`). The
  constant is positive because the coefficient of $`w_0` with itself is continuous and nonzero at
  $`1`.

The subspace $`D`, its invariance and the coefficient map make sense over any {name}`RCLike` field;
Schur's lemma, and so everything after it, needs complex scalars.

## Main definitions

* {forward}`ContRepresentation.squareIntegrableVectors`: the vectors of $`\pi` all of whose matrix
  coefficients lie in $`L^2(\mu)`.
* {forward}`ContRepresentation.coeffPMap`: the maximal signal operator
  $`a \mapsto (g \mapsto \langle \pi(g) u, a \rangle)` into $`L^2(\mu)`.
* {forward}`ContRepresentation.coeffLp`: the total coefficient map
  $`w \mapsto \langle \pi(\cdot) v, w \rangle : V \to L^2(\mu)` of a square-integrable vector $`v`.

## Main statements

* {forward}`ContRepresentation.isClosed_coeffPMap`: the graph of the coefficient map of
  $`u` is closed in $`V \times L^2_{\Bbbk}(\mu)`.
* {forward}`ContRepresentation.IsUnitary.isEquivariant_coeffPMap`: the coefficient map of $`u` is
  equivariant from $`\pi` to the left regular representation
  ({name}`MeasureTheory.Measure.leftRegular`).
* {forward}`ContRepresentation.map_mem_squareIntegrableVectors_of_isHaarMeasure` and
  {forward}`ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors`: invariance
  and density of the square-integrable vectors for a regular left Haar measure.
* {forward}`ContRepresentation.IsUnitary.map_mem_squareIntegrableVectors`: the square-integrable
  vectors are invariant.
* {forward}`ContRepresentation.IsTopologicallyIrreducible.squareIntegrableVectors_eq_top`: if an
  irreducible unitary representation has one nonzero square-integrable vector, every vector is
  square integrable.
* {forward}`ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq`: if
  every coefficient $`\langle \pi(\cdot) v, w \rangle` of a fixed $`v` is square integrable, its
  square norm is $`c \|w\|^2`.
* {forward}`ContRepresentation.IsTopologicallyIrreducible.exists_hasFormalDegree`: *Schur
  orthogonality*, a square-integrable irreducible unitary representation has a formal degree.

## References

* Goodman–de la Harpe–Jones, _Coxeter Graphs and Towers of Algebras_, §3.3, pp. 142–148
  (square-integrable representations and their formal degrees).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace ContRepresentation

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The *square-integrable vectors* of {lean}`π` for {lean}`μ`: the vectors $`v` all of whose matrix
coefficients $`g \mapsto \langle \pi(g) v, w \rangle` lie in $`L^2(\mu)`. They form a subspace. -/
def squareIntegrableVectors (π : ContRepresentation 𝕜 G V) (μ : Measure G) : Submodule 𝕜 V where
  carrier := {v | ∀ w, MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ}
  add_mem' {a b} ha hb w := by
    have h := (ha w).add (hb w)
    simp only [map_add, inner_add_left]
    exact h
  zero_mem' w := by
    simp only [map_zero, inner_zero_left]
    exact MemLp.zero'
  smul_mem' c a ha w := by
    have h := (ha w).const_mul (conj c)
    simp only [map_smul, inner_smul_left]
    exact h

/-- For a fixed window {lean}`u`, the maximal signal operator {lean}`fun a => fun g => ⟪π g u, a⟫_𝕜`
from its maximal $`L^2` domain into $`L^2(\mu)`. -/
noncomputable def coeffPMap (π : ContRepresentation 𝕜 G V) (μ : Measure G) (u : V) :
    V →ₗ.[𝕜] Lp 𝕜 2 μ where
  domain :=
    { carrier := {a | MemLp (fun g ↦ ⟪π g u, a⟫_𝕜) 2 μ}
      add_mem' := fun {a b} ha hb ↦ by
        have h := ha.add hb
        simp only [Set.mem_ofPred_eq, inner_add_right]
        exact h
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, inner_zero_right] using MemLp.zero'
      smul_mem' := fun c a ha ↦ by
        simpa only [Set.mem_ofPred_eq, inner_smul_right] using ha.const_mul c }
  toFun :=
    { toFun := fun a ↦ a.property.toLp _
      map_add' := fun a b ↦ by
        simp only [Submodule.coe_add, inner_add_right]
        exact MemLp.toLp_add a.property b.property
      map_smul' := fun c a ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply]
        exact MemLp.toLp_const_smul c a.property }

variable {π : ContRepresentation 𝕜 G V} {μ : Measure G}

/-- Membership in {name}`ContRepresentation.squareIntegrableVectors`. -/
theorem mem_squareIntegrableVectors {v : V} :
    v ∈ π.squareIntegrableVectors μ ↔ ∀ w, MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ :=
  Iff.rfl

/-- If right translation by {lean}`h` rescales {lean}`μ` by at most a finite scalar {lean}`c`, then
{lean}`π.squareIntegrableVectors μ` is mapped into itself by {lean}`π h`. -/
theorem map_mem_squareIntegrableVectors_of_map_mul_right_le [MeasurableMul G] (h : G) {c : ℝ≥0}
    (hμ : Measure.map (· * h) μ ≤ (c : ℝ≥0∞) • μ) {u : V}
    (hu : u ∈ π.squareIntegrableVectors μ) :
    π h u ∈ π.squareIntegrableVectors μ := by
  refine mem_squareIntegrableVectors.2 fun w ↦ ?_
  refine ((mem_squareIntegrableVectors.1 hu w).comp_mul_right_of_map_le hμ).ae_eq
    (.of_forall fun g ↦ ?_)
  simp only [map_mul, mul_apply_eq_comp]

/-- If every right translation rescales {lean}`μ` by at most a finite scalar and a topologically
irreducible representation has a nonzero square-integrable vector, then the square-integrable
vectors form a dense subspace. -/
theorem IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_forall_map_mul_right_le
    [MeasurableMul G] (hμ : ∀ h : G, ∃ c : ℝ≥0, Measure.map (· * h) μ ≤ (c : ℝ≥0∞) • μ)
    (hirr : π.IsTopologicallyIrreducible) {u : V} (hu₀ : u ≠ 0)
    (huD : u ∈ π.squareIntegrableVectors μ) :
    Dense (π.squareIntegrableVectors μ : Set V) := by
  refine (hirr.dense_span hu₀).mono ?_
  have hle : Submodule.span 𝕜 (Set.range fun g ↦ π g u) ≤ π.squareIntegrableVectors μ :=
    Submodule.span_le.2 <| by
      rintro _ ⟨g, rfl⟩
      obtain ⟨c, hc⟩ := hμ g
      exact map_mem_squareIntegrableVectors_of_map_mul_right_le g hc huD
  exact hle

/-- Membership in the domain of {name}`ContRepresentation.coeffPMap`. -/
theorem mem_coeffPMap_domain_iff {u a : V} :
    a ∈ (π.coeffPMap μ u).domain ↔ MemLp (fun g ↦ ⟪π g u, a⟫_𝕜) 2 μ :=
  Iff.rfl

/-- {lean}`π.coeffPMap μ u a` is {lean}`fun g ↦ ⟪π g u, (a : V)⟫_𝕜` as an element of $`L^2(\mu)`. -/
theorem coeffPMap_apply {u : V} (a : (π.coeffPMap μ u).domain) :
    π.coeffPMap μ u a = (mem_coeffPMap_domain_iff.1 a.property).toLp _ :=
  (rfl)

/-- {lean}`π.coeffPMap μ u a` is represented almost everywhere by
{lean}`fun g ↦ ⟪π g u, (a : V)⟫_𝕜`. -/
theorem coeFn_coeffPMap {u : V} (a : (π.coeffPMap μ u).domain) :
    π.coeffPMap μ u a =ᵐ[μ] fun g ↦ ⟪π g u, a⟫_𝕜 := by
  rw [coeffPMap_apply]
  exact MemLp.coeFn_toLp _

/-- A pair $`(a, f)` lies in the graph of {lean}`π.coeffPMap μ u` if and only if $`f` is represented
almost everywhere by $`g \mapsto \langle \pi(g) u, a \rangle_{\Bbbk}`. -/
theorem mem_graph_coeffPMap_iff {u : V} {p : V × Lp 𝕜 2 μ} :
    p ∈ (π.coeffPMap μ u).graph ↔ (p.2 : G → 𝕜) =ᵐ[μ] fun g ↦ ⟪π g u, p.1⟫_𝕜 := by
  constructor
  · intro hp
    obtain ⟨a, ha1, ha2⟩ := (π.coeffPMap μ u).mem_graph_iff.1 hp
    rw [← ha1, ← ha2]
    exact coeFn_coeffPMap a
  · intro h
    have ha : p.1 ∈ (π.coeffPMap μ u).domain :=
      mem_coeffPMap_domain_iff.2 ((Lp.memLp p.2).ae_eq h)
    refine (π.coeffPMap μ u).mem_graph_iff.2 ⟨⟨p.1, ha⟩, rfl, Lp.ext ?_⟩
    exact (coeFn_coeffPMap ⟨p.1, ha⟩).trans h.symm

/-- The graph of the maximal signal operator {lean}`π.coeffPMap μ u` is closed in
{lean}`V × Lp 𝕜 2 μ`. -/
theorem isClosed_coeffPMap (u : V) : (π.coeffPMap μ u).IsClosed := by
  refine IsSeqClosed.isClosed fun s p hs hlim ↦ ?_
  have h1 : Tendsto (fun n ↦ (s n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n ↦ (s n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have hall : ∀ᵐ g ∂μ, ∀ n, ((s n).2 : G → 𝕜) g = ⟪π g u, (s n).1⟫_𝕜 :=
    ae_all_iff.2 fun n ↦ mem_graph_coeffPMap_iff.1 (hs n)
  refine mem_graph_coeffPMap_iff.2 ?_
  filter_upwards [hae, hall] with g hg hgn
  refine tendsto_nhds_unique hg ?_
  simp only [hgn]
  exact tendsto_const_nhds.inner (h1.comp hns.tendsto_atTop)

/-- A window {lean}`u` is square integrable ({lean}`u ∈ π.squareIntegrableVectors μ`) if and only if
the maximal signal operator {lean}`π.coeffPMap μ u` has full domain. -/
theorem mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top {u : V} :
    u ∈ π.squareIntegrableVectors μ ↔ (π.coeffPMap μ u).domain = ⊤ := by
  simp only [mem_squareIntegrableVectors, Submodule.eq_top_iff', mem_coeffPMap_domain_iff]

/-- The *coefficient map* $`w \mapsto \langle \pi(\cdot) v, w \rangle` of a square-integrable vector
{lean}`v`, into $`L^2(\mu)`. -/
noncomputable def coeffLp {v : V} (hv : v ∈ π.squareIntegrableVectors μ) :
    V →ₗ[𝕜] Lp 𝕜 2 μ :=
  (π.coeffPMap μ v).toLinearMap (mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top.1 hv)

/-- {lean}`coeffLp hv` is the total linear map obtained from {lean}`π.coeffPMap μ v` on its full
domain. -/
theorem coeffLp_eq_toLinearMap_coeffPMap {v : V} (hv : v ∈ π.squareIntegrableVectors μ) :
    coeffLp hv =
      (π.coeffPMap μ v).toLinearMap
        (mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top.1 hv) :=
  (rfl)

/-- {lean}`coeffLp hv w` is {lean}`fun g ↦ ⟪π g v, w⟫_𝕜` as an element of $`L^2(\mu)`. -/
theorem coeffLp_apply {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :
    coeffLp hv w = (mem_squareIntegrableVectors.1 hv w).toLp _ :=
  coeffPMap_apply ⟨w, mem_coeffPMap_domain_iff.2 (hv w)⟩

/-- {lean}`coeffLp hv w` is the class of {lean}`fun g ↦ ⟪π g v, w⟫_𝕜`. -/
theorem coeFn_coeffLp {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :
    coeffLp hv w =ᵐ[μ] fun g ↦ ⟪π g v, w⟫_𝕜 :=
  coeFn_coeffPMap ⟨w, mem_coeffPMap_domain_iff.2 (hv w)⟩

/-- The $`L^2` inner product of the coefficient classes of two square-integrable vectors is the
integral of the product of the conjugate of the first coefficient with the second. -/
theorem inner_coeffLp_coeffLp_eq_integral {v₁ v₂ : V} (hv₁ : v₁ ∈ π.squareIntegrableVectors μ)
    (hv₂ : v₂ ∈ π.squareIntegrableVectors μ) (w₁ w₂ : V) :
    ⟪coeffLp hv₁ w₁, coeffLp hv₂ w₂⟫_𝕜 = ∫ g, conj ⟪π g v₁, w₁⟫_𝕜 * ⟪π g v₂, w₂⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coeffLp hv₁ w₁, coeFn_coeffLp hv₂ w₂] with g h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

/-- The coefficient map of a square-integrable vector is continuous, by the closed graph theorem
applied to the closed maximal operator {lean}`π.coeffPMap μ v`. -/
theorem continuous_coeffLp [CompleteSpace V] {v : V}
    (hv : v ∈ π.squareIntegrableVectors μ) :
    Continuous (coeffLp hv) := by
  refine (coeffLp hv).continuous_of_isClosed_graph ?_
  have hgraph : ((coeffLp hv).graph : Set (V × Lp 𝕜 2 μ)) = (π.coeffPMap μ v).graph := by
    ext ⟨a, f⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, SetLike.mem_coe, mem_graph_coeffPMap_iff]
    dsimp only
    constructor
    · rintro rfl
      exact coeFn_coeffLp hv a
    · intro hf
      exact Lp.ext (hf.trans (coeFn_coeffLp hv a).symm)
  rw [hgraph]
  exact isClosed_coeffPMap v

end Monoid

section RCLike

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {μ : Measure G}

namespace IsUnitary

omit [TopologicalSpace G] in
/-- *Symmetry of the square-integrability integral*: for a unitary representation and an
inversion-invariant measure,
$`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = \int |\langle \pi(g) w, v \rangle|^2 \, d\mu`. -/
theorem lintegral_enorm_inner_sq_comm [MeasurableInv G] [μ.IsInvInvariant] (hu : π.IsUnitary)
    (v w : V) :
    ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ = ∫⁻ g, ‖⟪π g w, v⟫_𝕜‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_inv_eq_self (μ := μ) fun g ↦ ‖⟪π g w, v⟫_𝕜‖ₑ ^ 2]
  refine lintegral_congr fun g ↦ ?_
  rw [hu.inner_map_left, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant measure,
$`\int |\langle \pi(g) v, \pi(h) w \rangle|^2 \, d\mu = \int |\langle \pi(g) v, w \rangle|^2 \, d\mu`.
-/
theorem lintegral_enorm_inner_map_right_sq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (h : G) (v w : V) :
    ∫⁻ g, ‖⟪π g v, π h w⟫_𝕜‖ₑ ^ 2 ∂μ = ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_mul_left_eq_self (fun g ↦ ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2) h⁻¹]
  refine lintegral_congr fun g ↦ ?_
  rw [hu.inner_map_right, map_mul, mul_apply_eq_comp]

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant, inversion-invariant measure,
$`\int |\langle \pi(g) \pi(h) v, w \rangle|^2 \, d\mu = \int |\langle \pi(g) v, w \rangle|^2 \, d\mu`.
-/
theorem lintegral_enorm_inner_map_left_sq [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hu : π.IsUnitary) (h : G) (v w : V) :
    ∫⁻ g, ‖⟪π g (π h v), w⟫_𝕜‖ₑ ^ 2 ∂μ = ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ := by
  rw [hu.lintegral_enorm_inner_sq_comm, hu.lintegral_enorm_inner_map_right_sq,
    hu.lintegral_enorm_inner_sq_comm]

end IsUnitary

/-- For a strongly continuous representation, {lean}`v` is square integrable exactly when
$`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu < \infty` for every $`w`. -/
theorem mem_squareIntegrableVectors_iff_lintegral_lt_top [OpensMeasurableSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {v : V} :
    v ∈ π.squareIntegrableVectors μ ↔ ∀ w, ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ < ∞ :=
  forall_congr' fun _ ↦
    ((hπ v).inner continuous_const).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant measure on a group with measurable
multiplication, the domain of {lean}`π.coeffPMap μ u` is invariant under {lean}`π`. -/
theorem IsUnitary.map_mem_coeffPMap_domain [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (u : V) (h : G) {a : V} (ha : a ∈ (π.coeffPMap μ u).domain) :
    π h a ∈ (π.coeffPMap μ u).domain := by
  have hcomp : MemLp ((fun g ↦ ⟪π g u, a⟫_𝕜) ∘ (h⁻¹ * ·)) 2 μ :=
    (mem_coeffPMap_domain_iff.1 ha).comp_measurePreserving (measurePreserving_mul_left μ h⁻¹)
  refine mem_coeffPMap_domain_iff.2 (hcomp.ae_eq (.of_forall fun g ↦ ?_))
  simp only [Function.comp_apply, hu.inner_map_right, map_mul, mul_apply_eq_comp]

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant measure on a group with measurable
multiplication, {lean}`π.coeffPMap μ u` intertwines {lean}`π` restricted to its invariant domain
with the left regular representation {lean}`μ.leftRegular 𝕜 𝕜 2`. -/
theorem IsUnitary.coeffPMap_map [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (u : V) (h : G) (a : (π.coeffPMap μ u).domain) :
    π.coeffPMap μ u ⟨π h a, hu.map_mem_coeffPMap_domain u h a.property⟩ =
      μ.leftRegular 𝕜 𝕜 2 h (π.coeffPMap μ u a) := by
  rw [Measure.leftRegular_apply, coeffPMap_apply, coeffPMap_apply,
    Lp.toLp_compMeasurePreserving (mem_coeffPMap_domain_iff.1 a.property)
      (measurePreserving_mul_left μ h⁻¹)]
  refine MemLp.toLp_congr _ _ (.of_forall fun g ↦ ?_)
  simp only [Function.comp_apply, hu.inner_map_right, map_mul, mul_apply_eq_comp]

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant measure on a group with measurable
multiplication, {lean}`π.coeffPMap μ u` is equivariant from {lean}`π` to
{lean}`μ.leftRegular 𝕜 𝕜 2`. -/
theorem IsUnitary.isEquivariant_coeffPMap [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (u : V) :
    (π.coeffPMap μ u).IsEquivariant π (μ.leftRegular 𝕜 𝕜 2) :=
  LinearPMap.IsEquivariant.of_map_apply (fun g a ↦ hu.map_mem_coeffPMap_domain u g a.property)
    (fun g a ↦ hu.coeffPMap_map u g a)

/-- For a regular left Haar measure on a locally compact group (not necessarily unimodular),
{lean}`π.squareIntegrableVectors μ` is invariant under {lean}`π`: right translation rescales
{lean}`μ` by the modular character
({name}`Measure.map_right_mul_eq_modularCharacter_smul_of_regular`). (In Mathlib {lean}`μ.Regular`
and {lean}`μ.InnerRegular` are incomparable; for an inner-regular Haar measure, use
{name}`map_mem_squareIntegrableVectors_of_map_mul_right_le` with
{name}`Measure.map_right_mul_eq_modularCharacterFun_smul`.) -/
theorem map_mem_squareIntegrableVectors_of_isHaarMeasure [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular]
    (h : G) {u : V} (hu : u ∈ π.squareIntegrableVectors μ) :
    π h u ∈ π.squareIntegrableVectors μ :=
  map_mem_squareIntegrableVectors_of_map_mul_right_le h
    (Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ h).le hu

/-- If a topologically irreducible representation has a nonzero square-integrable vector for a
regular left Haar measure on a locally compact group, then the square-integrable vectors form a
dense subspace. -/
theorem IsTopologicallyIrreducible.dense_squareIntegrableVectors [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular]
    (hirr : π.IsTopologicallyIrreducible) {u : V} (hu₀ : u ≠ 0)
    (huD : u ∈ π.squareIntegrableVectors μ) :
    Dense (π.squareIntegrableVectors μ : Set V) :=
  hirr.dense_squareIntegrableVectors_of_forall_map_mul_right_le
    (fun h ↦ ⟨_, (Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ h).le⟩) hu₀ huD

omit [TopologicalSpace G] in
/-- For a left-invariant measure, the coefficient map intertwines {lean}`π` with left translations,
so it preserves the inner products of translates. -/
theorem inner_coeffLp_map [MeasurableMul G] [μ.IsMulLeftInvariant] (hu : π.IsUnitary)
    {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (h : G) (a b : V) :
    ⟪coeffLp hv (π h a), coeffLp hv (π h b)⟫_𝕜 = ⟪coeffLp hv a, coeffLp hv b⟫_𝕜 := by
  rw [inner_coeffLp_coeffLp_eq_integral, inner_coeffLp_coeffLp_eq_integral,
    ← integral_mul_left_eq_self (fun g ↦ conj ⟪π g v, a⟫_𝕜 * ⟪π g v, b⟫_𝕜) h⁻¹]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [hu.inner_map_right, map_mul, mul_apply_eq_comp]

/-- For a strongly continuous unitary representation and a left-invariant, inversion-invariant
measure, the square-integrable vectors are invariant. -/
theorem IsUnitary.map_mem_squareIntegrableVectors [OpensMeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : G) {v : V} (hv : v ∈ π.squareIntegrableVectors μ) :
    π h v ∈ π.squareIntegrableVectors μ :=
  (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).2 fun w ↦ by
    rw [hu.lintegral_enorm_inner_map_left_sq h v w]
    exact (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).1 hv w

/-- If the square-integrable vectors $`v` satisfy
$`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = C \|v\|^2 \|w\|^2`, then they form a closed
subspace, by Fatou's lemma. -/
private theorem isClosed_squareIntegrableVectors [OpensMeasurableSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {C : ℝ}
    (hC : ∀ v ∈ π.squareIntegrableVectors μ, ∀ w,
      ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2)) :
    IsClosed (π.squareIntegrableVectors μ : Set V) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦
    (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).2 fun w ↦ ?_
  have hpt (g : G) : Tendsto (fun n ↦ ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2) atTop
      (𝓝 (‖⟪π g v, w⟫_𝕜‖ₑ ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp
      ((((π g).continuous.tendsto v).comp hlim).inner tendsto_const_nhds).eNorm
  have hmeas (n : ℕ) : AEMeasurable (fun g ↦ ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2) μ :=
    ((ENNReal.continuous_pow 2).comp
      ((hπ (u n)).inner continuous_const).eNorm).measurable.aemeasurable
  have hlimint : Tendsto (fun n ↦ ∫⁻ g, ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2 ∂μ) atTop
      (𝓝 (ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2))) := by
    simp only [fun n ↦ hC (u n) (hu n) w]
    exact ENNReal.tendsto_ofReal
      ((tendsto_const_nhds.mul (((continuous_norm.tendsto v).comp hlim).pow 2)).mul
        tendsto_const_nhds)
  calc ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ
      = ∫⁻ g, liminf (fun n ↦ ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2) atTop ∂μ :=
        lintegral_congr fun g ↦ (hpt g).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ g, ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2 ∂μ) atTop := lintegral_liminf_le' hmeas
    _ = ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2) := hlimint.liminf_eq
    _ < ∞ := ENNReal.ofReal_lt_top

end RCLike

section Complex

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {μ : Measure G}

namespace IsTopologicallyIrreducible

variable [CompleteSpace V]

omit [TopologicalSpace G] in
/-- If {lean}`v` is a square-integrable vector of an irreducible unitary representation, for a
left-invariant measure, then $`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = c \|w\|^2` for a
constant $`c \ge 0`: the coefficient map $`T : w \mapsto \langle \pi(\cdot) v, w \rangle` is
bounded, and $`T^\dagger T` commutes with {lean}`π`, so it is a scalar by Schur's lemma. -/
theorem exists_lintegral_enorm_inner_sq_eq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {v : V}
    (hv : v ∈ π.squareIntegrableVectors μ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ∫⁻ g, ‖⟪π g v, w⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (c * ‖w‖ ^ 2) := by
  let T : V →L[ℂ] Lp ℂ 2 μ := ⟨coeffLp hv, continuous_coeffLp hv⟩
  set S : V →L[ℂ] V := ContinuousLinearMap.adjoint T ∘L T
  have hS (a b : V) : ⟪S a, b⟫_ℂ = ⟪T a, T b⟫_ℂ := by
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hcomm (h : G) : π h * S = S * π h := by
    ext a : 1
    refine ext_inner_right ℂ fun b ↦ ?_
    simp only [mul_apply_eq_comp]
    have hinv : π h⁻¹ (π h a) = a := by
      simpa only [inv_inv] using ContRepresentation.apply_inv_apply _ _ π h⁻¹ a
    have := inner_coeffLp_map hu hv h⁻¹ (π h a) b
    rw [hinv] at this
    rw [hu.inner_map_left, hS, hS]
    exact this
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hu hcomm
  have hnorm (w : V) : ‖T w‖ ^ 2 = c.re * ‖w‖ ^ 2 := by
    have h1 : ((‖T w‖ ^ 2 : ℝ) : ℂ) = ⟪S w, w⟫_ℂ := by
      rw [hS, inner_self_eq_norm_sq_to_K]
      simp
    rw [hc] at h1
    simp only [smul_apply, one_apply_eq_self, inner_smul_left,
      inner_self_eq_norm_sq_to_K] at h1
    simpa [Complex.conj_re, ← Complex.ofReal_pow] using congrArg Complex.re h1
  refine ⟨c.re, ?_, fun w ↦ ?_⟩
  · -- `c.re ≥ 0`, tested on a nonzero vector.
    have := hirr.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖T w‖, hnorm w]
  · rw [← TauCeti.eLpNorm_two_sq_eq_lintegral (hv w).aestronglyMeasurable, ← hnorm,
      ContinuousLinearMap.coe_mk', coeffLp_apply, Lp.norm_toLp,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hv w).eLpNorm_ne_top]

omit [TopologicalSpace G] in
/-- On the square-integrable vectors,
$`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = C \|v\|^2 \|w\|^2` with the constant
$`C = c_0 / \|w_0\|^2` of one nonzero square-integrable vector {lean}`w₀`: compare the scalars of
{name}`exists_lintegral_enorm_inner_sq_eq` for {lean}`v` and {lean}`w₀` through the symmetry. -/
private theorem lintegral_enorm_inner_sq_eq_of_mem [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) {w₀ : V} (hw₀ : w₀ ≠ 0) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hb₀ : ∀ w, ∫⁻ g, ‖⟪π g w₀, w⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (c₀ * ‖w‖ ^ 2))
    {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :
    ∫⁻ g, ‖⟪π g v, w⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (c₀ / ‖w₀‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  obtain ⟨c, hc, hb⟩ := hirr.exists_lintegral_enorm_inner_sq_eq hu hv
  have hcw := (hb w₀).symm.trans ((hu.lintegral_enorm_inner_sq_comm v w₀).trans (hb₀ v))
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hcw
  rw [hb w]
  congr 1
  have : c = c₀ / ‖w₀‖ ^ 2 * ‖v‖ ^ 2 := by
    field_simp
    linarith
  rw [this]

/-- If a strongly continuous, topologically irreducible unitary representation has one nonzero
square-integrable vector, for a left-invariant, inversion-invariant measure, then every vector is
square integrable: the square-integrable vectors form a closed invariant subspace. -/
theorem squareIntegrableVectors_eq_top [OpensMeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    {w₀ : V} (hw₀ : w₀ ≠ 0) (hw₀D : w₀ ∈ π.squareIntegrableVectors μ) :
    π.squareIntegrableVectors μ = ⊤ := by
  obtain ⟨c₀, hc₀, hb₀⟩ := hirr.exists_lintegral_enorm_inner_sq_eq hu hw₀D
  rcases (π.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 _
      (isClosed_squareIntegrableVectors hπ fun v hv w ↦
        lintegral_enorm_inner_sq_eq_of_mem hirr hu hw₀ hc₀ hb₀ hv w)
      fun h _ hv ↦ hu.map_mem_squareIntegrableVectors hπ h hv with h | h
  · exact absurd (h ▸ hw₀D) (by simpa only [Submodule.mem_bot] using hw₀)
  · exact h

/-- *Schur orthogonality for square-integrable representations.* Let {lean}`π` be a strongly
continuous, topologically irreducible unitary representation of {lean}`G` on a complex Hilbert
space, and {lean}`μ` a left-invariant, inversion-invariant measure on {lean}`G`, positive on open
sets. If some nonzero vector {lean}`w₀` has square-integrable coefficients,
$`\int |\langle \pi(g) v, w_0 \rangle|^2 \, d\mu < \infty` for all $`v`, then {lean}`π` has a formal
degree: $`\int |\langle \pi(g) v, w \rangle|^2 \, d\mu = \|v\|^2 \|w\|^2 / d` for all $`v, w`, with
$`d > 0`. -/
theorem exists_hasFormalDegree [OpensMeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    {w₀ : V} (hw₀ : w₀ ≠ 0) (hsq : ∀ v, ∫⁻ g, ‖⟪π g v, w₀⟫_ℂ‖ₑ ^ 2 ∂μ < ∞) :
    ∃ d, HasFormalDegree π μ d := by
  have hw₀D : w₀ ∈ π.squareIntegrableVectors μ :=
    (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).2 fun w ↦ by
      rw [hu.lintegral_enorm_inner_sq_comm]
      exact hsq w
  obtain ⟨c₀, hc₀, hb₀⟩ := hirr.exists_lintegral_enorm_inner_sq_eq hu hw₀D
  set C := c₀ / ‖w₀‖ ^ 2 with hC
  have hformula (v : V) (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :=
    lintegral_enorm_inner_sq_eq_of_mem hirr hu hw₀ hc₀ hb₀ hv w
  have hDtop := hirr.squareIntegrableVectors_eq_top hu hπ hw₀ hw₀D
  -- The constant is positive: the coefficient of `w₀` with itself is nonzero near `1`.
  have hpos : 0 < ∫⁻ g, ‖⟪π g w₀, w₀⟫_ℂ‖ₑ ^ 2 ∂μ := by
    have hcont : Continuous fun g ↦ ‖⟪π g w₀, w₀⟫_ℂ‖ₑ ^ 2 :=
      (ENNReal.continuous_pow 2).comp ((hπ w₀).inner continuous_const).eNorm
    rw [lintegral_pos_iff_support hcont.measurable]
    refine hcont.isOpen_support.measure_pos μ ⟨1, ?_⟩
    simp [map_one, hw₀]
  have hCpos : 0 < C := by
    rw [hformula w₀ hw₀D w₀, ENNReal.ofReal_pos] at hpos
    have : 0 < ‖w₀‖ ^ 2 * ‖w₀‖ ^ 2 := by positivity
    nlinarith
  refine ⟨C⁻¹, inv_pos.2 hCpos, fun v w ↦ ?_⟩
  rw [hformula v (hDtop ▸ Submodule.mem_top) w, div_inv_eq_mul, hC]
  ring_nf

end IsTopologicallyIrreducible

end Complex

end ContRepresentation
