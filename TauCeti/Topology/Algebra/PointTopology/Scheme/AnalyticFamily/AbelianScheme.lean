/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ChartExponential
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.ContDiff.VanishingOnAxes
import TauCeti.Analysis.Normed.Module.FiniteDimension.LocallyCompact
import TauCeti.Topology.Algebra.Group.ChartExponential.Analytic
import TauCeti.Topology.Algebra.Group.ChartExponential.Factorization
import TauCeti.Topology.Algebra.Group.ChartExponential.Lattice
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.GroupScheme
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper
import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformisation of complex abelian schemes

Let $`A` be a commutative group scheme over $`\operatorname{Spec} \mathbb{C}` whose group of complex
points $`A(\mathbb{C})` is compact and divisible, for instance an abelian scheme over
$`\operatorname{Spec} \mathbb{C}`. Suppose that $`A(\mathbb{C})` has a holomorphic chart at the
unit: maps $`\varphi : A(\mathbb{C}) \to V` and $`\psi : V \to A(\mathbb{C})`, for a complex normed
space $`V`, with $`\varphi 1 = 0`, $`\psi \circ \varphi = id` near $`1`, $`\varphi \circ \psi = id`
near $`0`, $`\varphi` continuous near $`1` and $`\psi` a holomorphic family at $`0`, such that for
every family $`\gamma` of complex points that is holomorphic at a parameter $`w` with
$`\gamma w = 1`, the map $`\varphi \circ \gamma` is analytic at $`w` and its derivative there
vanishes on the directions in which $`\gamma` is constant to first order. Then the exponential $`e`
of the compact group $`A(\mathbb{C})` in this chart ({name}`TauCeti.chartExp`) is a uniformisation
of $`A` by $`V` ({name}`TauCeti.SchemePointTopology.IsUniformization`).

The product read in the chart, $`(p, q) \mapsto \varphi(\psi(p) \cdot \psi(q))`, is $`\varphi` along
the holomorphic family $`(p, q) \mapsto \psi(p) \cdot \psi(q)`, hence analytic at $`0`; this needs
only a monoid scheme, $`\psi 0 = 1`, and the analyticity of $`\varphi` along families through the
unit. If moreover $`A(\mathbb{C})` is locally compact, $`V` is finite-dimensional, since a
neighbourhood of $`0` in $`V` is the image under $`\varphi` of a compact set, so this map is $`C^2`
at $`0` and satisfies the bound $`\|\varphi(\psi(p) \cdot \psi(q)) - p - q\| \le C \|p\| \|q\|` near
$`0` that {name}`TauCeti.tendsto_nsmul_chartExp` asks for. The kernel of $`e` is then a full
lattice, and its image an open subgroup of finite index $`m`; this subgroup contains every $`m`-th
power, so $`e` is onto when $`A(\mathbb{C})` is divisible. Near $`0`,
$`e = \psi \circ (\varphi \circ e)` with $`\varphi \circ e` analytic
({name}`TauCeti.analyticAt_φ_chartExp`), so $`e` is holomorphic at $`0`. The derivative of
$`\varphi \circ e` at $`0` is the identity, so by the hypothesis on derivatives $`e` is constant to
first order only in the direction $`0`; at every other point $`e` is a translate of its germ at $`0`
({name}`TauCeti.SchemePointTopology.IsAnalyticImmersionAt.const_mul`). A homomorphism $`\gamma` that
is holomorphic at $`0` has $`\varphi \circ \gamma` complex differentiable at $`0`, so it factors
through $`e` by that derivative ({name}`TauCeti.eq_chartExp_of_hasFDerivAt`).

For an abelian scheme $`A` over $`\operatorname{Spec} \mathbb{C}`, the complex points are compact
because $`A` is proper ({name}`TauCeti.SchemePointTopology.compactSpace_of_isProper`), the group law
is commutative, and multiplication by a nonzero integer $`n` is surjective, hence the $`n`-th power
map of $`A(\mathbb{C})` is onto
({name}`TauCeti.AlgebraicGeometry.AbelianScheme.surjective_pow_points`). There the chart may be
given as an open partial homeomorphism $`c` of $`A(\mathbb{C})` with $`V` whose source contains the
unit and whose inverse is holomorphic at $`c(1)`, the shape of
{name}`TauCeti.SchemePointTopology.exists_openPartialHomeomorph_isAnalyticFamilyAt`, which provides
such a chart in relative dimension one; the two conditions on families through the unit then follow
from its definition by a regular function. So a complex abelian scheme of relative dimension one is
uniformised by $`\mathbb{C}`.

## Main results

* {forward}`TauCeti.SchemePointTopology.analyticAt_mul_of_chart`,
  {forward}`TauCeti.SchemePointTopology.exists_norm_mul_sub_sub_le_of_chart`: the product of a
  monoid scheme read in a chart at the unit is analytic at $`0`, and satisfies the bound of
  {name}`TauCeti.tendsto_nsmul_chartExp` when the points are locally compact.
* {forward}`TauCeti.SchemePointTopology.isAnalyticImmersionAt_chartExp`: for a holomorphic chart
  $`(\varphi, \psi)` at the unit of a commutative group scheme over $`\mathbb{C}` with compact
  complex points, the exponential {name}`TauCeti.chartExp` in the chart is a holomorphic immersion
  at every point.
* {forward}`TauCeti.SchemePointTopology.isUniformization_chartExp`: if moreover the complex points
  are divisible, this exponential is a uniformisation.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization_of_chart`: an abelian
  scheme over $`\operatorname{Spec} \mathbb{C}` with a holomorphic chart at the unit, given as an
  open partial homeomorphism of its complex points with $`V`, is uniformised by $`V`.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization_of_relativeDimension_one`:
  an abelian scheme over $`\operatorname{Spec} \mathbb{C}` smooth of relative dimension one is
  uniformised by $`\mathbb{C}`.

## References

* D. Mumford, _Abelian Varieties_, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at $`0`.
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology

universe v

namespace TauCeti.SchemePointTopology

section Chart

variable {A : Over (Spec (.of ℂ))}

section Monoid

/- A chart `(φ, ψ)` at the unit of the complex points of a monoid scheme `A` over `Spec ℂ`, with
values in a complex normed space `V`: `ψ 0 = 1`, `φ ∘ ψ = id` near `0`, `φ` is continuous near
`1`, `ψ` is a holomorphic family at `0`, and along every family `γ` holomorphic at `w` with
`γ w = 1`, the map `φ ∘ γ` is analytic at `w`. -/
variable [MonObj A] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {φ : Points (R := ℂ) A.hom → V} {ψ : V → Points (R := ℂ) A.hom}
  (hψ1 : ψ 0 = 1) (hφψ : ∀ᶠ v in 𝓝 0, φ (ψ v) = v) (hφ : ∀ᶠ x in 𝓝 1, ContinuousAt φ x)
  (hψ : IsAnalyticFamilyAt ψ 0)
  (hca : ∀ (P : Type v) [NormedAddCommGroup P] [NormedSpace ℂ P]
    (γ : P → Points (R := ℂ) A.hom) (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
      AnalyticAt ℂ (fun z ↦ φ (γ z)) w)

include hψ1 hψ hca in
/-- For maps $`\varphi : A(\mathbb{C}) \to V` and $`\psi : V \to A(\mathbb{C})` with
{lean}`ψ 0 = 1`, {lean}`ψ` a holomorphic family at $`0` and {lean}`φ` analytic along every
holomorphic family through the unit, the product read in the chart,
$`(p, q) \mapsto \varphi(\psi(p) \cdot \psi(q))`, is analytic at $`0`. -/
theorem analyticAt_mul_of_chart : AnalyticAt ℂ (fun x : V × V ↦ φ (ψ x.1 * ψ x.2)) 0 := by
  refine hca (V × V) _ 0 ?_ (by simp [hψ1])
  exact (hψ.comp_analyticAt (g := Prod.fst) (q := 0) analyticAt_fst).mul
    (hψ.comp_analyticAt (g := Prod.snd) (q := 0) analyticAt_snd)

include hψ1 hφψ hφ hψ hca in
/-- For maps $`(\varphi, \psi)` as in {name}`analyticAt_mul_of_chart` with moreover
$`\varphi \circ \psi = id` near $`0` and {lean}`φ` continuous near $`1`, on a locally compact
$`A(\mathbb{C})`, the product read in the chart satisfies
$`\|\varphi(\psi(p) \cdot \psi(q)) - p - q\| \le C \|p\| \|q\|` near $`0`, for some constant $`C`.
-/
theorem exists_norm_mul_sub_sub_le_of_chart [LocallyCompactSpace (Points (R := ℂ) A.hom)] :
    ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 * ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖ := by
  -- `V` is finite-dimensional, hence complete, so the analytic product is `C²`
  have : FiniteDimensional ℝ V :=
    finiteDimensional_of_eventually_leftInverse hψ.continuousAt (by rwa [hψ1]) hφψ
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm
    (G := Additive (Points (R := ℂ) A.hom)) (φ := fun x ↦ φ (Additive.toMul x))
    (ψ := fun v ↦ Additive.ofMul (ψ v))
    ((analyticAt_mul_of_chart hψ1 hψ hca).contDiffAt.restrict_scalars ℝ) hψ1 hφψ

end Monoid

section Group

/- A holomorphic chart `(φ, ψ)` at the unit of the complex points of a group scheme `A` over
`Spec ℂ`: `φ 1 = 0`, `ψ ∘ φ = id` near `1`, `φ ∘ ψ = id` near `0`, `φ` is continuous near `1`, `ψ`
is a holomorphic family at `0`, and along every family `γ` holomorphic at `w` with `γ w = 1`, the
map `φ ∘ γ` is analytic at `w` (`hca`), with derivative vanishing on the directions in which `γ`
is constant to first order (`hcd`). -/
variable [GrpObj A] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {φ : Points (R := ℂ) A.hom → V} {ψ : V → Points (R := ℂ) A.hom}
  (hφ1 : φ 1 = 0) (hψφ : ∀ᶠ x in 𝓝 1, ψ (φ x) = x) (hφψ : ∀ᶠ v in 𝓝 0, φ (ψ v) = v)
  (hφ : ∀ᶠ x in 𝓝 1, ContinuousAt φ x) (hψ : IsAnalyticFamilyAt ψ 0)
  (hca : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (γ : P → Points (R := ℂ) A.hom)
    (w : P), IsAnalyticFamilyAt γ w → γ w = 1 → AnalyticAt ℂ (fun z ↦ φ (γ z)) w)
  (hcd : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (γ : P → Points (R := ℂ) A.hom)
    (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
      ∀ v, IsFirstOrderConstAt γ w v → fderiv ℂ (fun z ↦ φ (γ z)) w v = 0)

include hφ1 hψφ hφψ hφ hψ hca hcd in
/-- For a holomorphic chart $`(\varphi, \psi)` at the unit of a compact commutative
$`A(\mathbb{C})`, the exponential {name}`chartExp` in the chart is a holomorphic immersion at every
point. -/
theorem isAnalyticImmersionAt_chartExp [IsCommMonObj A] [CompactSpace (Points (R := ℂ) A.hom)]
    (z : V) :
    IsAnalyticImmersionAt (fun u ↦ (chartExp (fun v ↦ Additive.ofMul (ψ v)) u).toMul) z := by
  set ψ' : V → Additive (Points (R := ℂ) A.hom) := fun v ↦ Additive.ofMul (ψ v)
  set φ' : Additive (Points (R := ℂ) A.hom) → V := fun x ↦ φ x.toMul
  set e := chartExp ψ'
  have hψ1 : ψ 0 = 1 := by simpa [hφ1] using hψφ.self_of_nhds
  have hm := exists_norm_mul_sub_sub_le_of_chart hψ1 hφψ hφ hψ hca
  have hψ0 := hψ.continuousAt
  -- `φ ∘ e` has derivative the identity at `0`, over `ℂ`
  have hD : HasFDerivAt (fun u ↦ φ (e u).toMul) (ContinuousLinearMap.id ℂ V) 0 :=
    hasFDerivAt_φ_chartExp_of_hasFDerivAt (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm (u := 0)
      ((hasFDerivAt_id (𝕜 := ℂ) (0 : V)).congr_of_eventuallyEq
        (hφψ.mono fun q hq ↦ by simp [φ', ψ', hq]))
  -- near `0`, `e = ψ ∘ (φ ∘ e)` with `φ ∘ e` analytic, so `e` is holomorphic at `0`
  have han : IsAnalyticFamilyAt (fun u ↦ (e u).toMul) 0 := by
    have hg := analyticAt_φ_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm
      (analyticAt_mul_of_chart hψ1 hψ hca)
    have hψe : IsAnalyticFamilyAt ψ (φ' (e 0)) := by simpa [φ', hφ1] using hψ
    refine (hψe.comp_analyticAt (g := fun u ↦ φ' (e u)) (q := 0) hg).congr ?_
    filter_upwards [eventually_ψ_φ_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm] with u hu
    exact congrArg Additive.toMul hu
  -- `e` is constant to first order at `0` only in the direction `0`
  have him : IsAnalyticImmersionAt (fun u ↦ (e u).toMul) 0 :=
    isAnalyticImmersionAt_iff.2 ⟨han, fun v hv ↦ by
      simpa [hD.fderiv] using hcd V _ 0 han (by simp) v hv⟩
  -- translate by `e z`
  have hz : IsAnalyticImmersionAt (fun u ↦ (e z).toMul * (e u).toMul) (z - z) := by
    rw [sub_self]
    exact him.const_mul _
  have hF : (fun u ↦ (e u).toMul) = (fun u ↦ (e z).toMul * (e u).toMul) ∘ fun v ↦ v - z := by
    funext v
    simp only [Function.comp_apply]
    rw [← toMul_add, ← map_add, add_sub_cancel]
  rw [hF]
  exact hz.comp (c := fun v ↦ v - z) (by fun_prop) (by
    rw [fderiv_sub_const, fderiv_fun_id]
    exact fun _ _ h ↦ h)

include hφ1 hψφ hφψ hφ hψ hca hcd in
/-- *Uniformisation by a holomorphic chart.* Let {lean}`A` be a commutative group scheme over
$`\operatorname{Spec} \mathbb{C}` whose complex points are compact and divisible, and
$`(\varphi, \psi)` a holomorphic chart at the unit of $`A(\mathbb{C})` with values in a complex
normed space {lean}`V`: {lean}`φ 1 = 0`, $`\psi \circ \varphi = id` near $`1`,
$`\varphi \circ \psi = id` near $`0`, {lean}`φ` continuous near $`1`, {lean}`ψ` a holomorphic family
at $`0`, and for every family $`\gamma` holomorphic at $`w` with $`\gamma w = 1`,
$`\varphi \circ \gamma` analytic at $`w` with derivative vanishing on the directions in which
$`\gamma` is constant to first order. Then the exponential of $`A(\mathbb{C})` in the chart,
$`\operatorname{chartExp}(\psi)` with {lean}`ψ` read in the additive group
{lean}`Additive (Points (R := ℂ) A.hom)`, is a uniformisation of {lean}`A` by {lean}`V`. -/
theorem isUniformization_chartExp [IsCommMonObj A] [CompactSpace (Points (R := ℂ) A.hom)]
    (hdiv : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun x : Points (R := ℂ) A.hom ↦ x ^ n) :
    IsUniformization (chartExp fun v ↦ Additive.ofMul (ψ v)) := by
  set ψ' : V → Additive (Points (R := ℂ) A.hom) := fun v ↦ Additive.ofMul (ψ v)
  set φ' : Additive (Points (R := ℂ) A.hom) → V := fun x ↦ φ x.toMul
  have hψ1 : ψ 0 = 1 := by simpa [hφ1] using hψφ.self_of_nhds
  have hm := exists_norm_mul_sub_sub_le_of_chart hψ1 hφψ hφ hψ hca
  have hψ0 := hψ.continuousAt
  refine isUniformization_complex_iff.2 ⟨fun x ↦ ?_,
    discreteTopology_ker_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm,
    span_ker_chartExp_eq_top (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm,
    isAnalyticImmersionAt_chartExp hφ1 hψφ hφψ hφ hψ hca hcd, fun n γ hγ ↦ ?_⟩
  · -- the image has finite index `m`, so it contains the `m`-th powers, which are everything
    have := finiteIndex_range_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm
    obtain ⟨y, hy : y ^ (chartExp ψ').range.index = x.toMul⟩ :=
      hdiv (chartExp ψ').range.index AddSubgroup.index_ne_zero x.toMul
    have hmem := (chartExp ψ').range.nsmul_index_mem (Additive.ofMul y)
    rw [← ofMul_pow, hy, ofMul_toMul] at hmem
    exact AddMonoidHom.mem_range.1 hmem
  · -- `φ ∘ γ` is complex differentiable at `0`, so `γ` factors through its derivative
    exact ⟨(fderiv ℂ (fun w ↦ φ (γ w).toMul) 0).toLinearMap,
      eq_chartExp_of_hasFDerivAt (𝕜 := ℂ) (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm
        (hca _ (fun w ↦ (γ w).toMul) 0 hγ (by simp)).differentiableAt.hasFDerivAt⟩

end Group

end Chart

end TauCeti.SchemePointTopology

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

/-- *Uniformisation of a complex abelian scheme by a chart.* Let {lean}`A` be an abelian scheme over
$`\operatorname{Spec} \mathbb{C}` and {lean}`c` an open partial homeomorphism of its complex points
with a complex normed space {lean}`V`, whose source contains the unit and whose inverse is a
holomorphic family at {lean}`c 1`, such that for every family $`\gamma` holomorphic at $`w` with
$`\gamma w = 1`, $`c \circ \gamma` is analytic at $`w` ({lean}`hca`) with derivative vanishing on
the directions in which $`\gamma` is constant to first order ({lean}`hcd`). Then {lean}`A` is
uniformised by {lean}`V`. -/
theorem exists_isUniformization_of_chart (A : AbelianScheme (Spec (.of ℂ))) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : OpenPartialHomeomorph (Points (R := ℂ) A.toOver.hom) V) (h1 : 1 ∈ c.source)
    (hsymm : IsAnalyticFamilyAt c.symm (c 1))
    (hca : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
      (γ : P → Points (R := ℂ) A.toOver.hom) (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
        AnalyticAt ℂ (fun z ↦ c (γ z)) w)
    (hcd : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
      (γ : P → Points (R := ℂ) A.toOver.hom) (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
        ∀ v, IsFirstOrderConstAt γ w v → fderiv ℂ (fun z ↦ c (γ z)) w v = 0) :
    ∃ e : V →+ Additive (Points (R := ℂ) A.toOver.hom), IsUniformization e := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  have hcont : Tendsto (fun v : V ↦ v + c 1) (𝓝 0) (𝓝 (c 1)) :=
    (continuous_id.add continuous_const).tendsto' 0 (c 1) (zero_add _)
  refine ⟨_, isUniformization_chartExp (φ := fun x ↦ c x - c 1) (ψ := fun v ↦ c.symm (v + c 1))
    (sub_self _) ?_ ?_ ?_ ?_ (fun P _ _ γ w hγ hγ1 ↦ (hca P γ w hγ hγ1).sub analyticAt_const)
    (fun P _ _ γ w hγ hγ1 v hv ↦ by rw [fderiv_sub_const]; exact hcd P γ w hγ hγ1 v hv)
    fun n hn ↦ A.surjective_pow_points (Nat.cast_ne_zero.2 hn)⟩
  · filter_upwards [c.open_source.mem_nhds h1] with x hx
    simp [c.left_inv hx]
  · filter_upwards [hcont.eventually (c.open_target.mem_nhds (c.map_source h1))] with v hv
    simp [c.right_inv hv]
  · filter_upwards [c.open_source.mem_nhds h1] with x hx
    exact (c.continuousAt hx).sub continuousAt_const
  · have h0 : IsAnalyticFamilyAt c.symm ((fun v : V ↦ v + c 1) 0) := by simpa using hsymm
    exact h0.comp_analyticAt (g := fun v ↦ v + c 1) (q := 0) (by fun_prop)

/-- *Uniformisation of a complex abelian scheme of relative dimension one.* An abelian scheme over
$`\operatorname{Spec} \mathbb{C}` that is smooth of relative dimension one is uniformised by
$`\mathbb{C}`: the chart at the unit given by a regular function with nonzero differential
({name}`TauCeti.SchemePointTopology.exists_openPartialHomeomorph_isAnalyticFamilyAt`) satisfies the
hypotheses of {name}`exists_isUniformization_of_chart`. -/
theorem exists_isUniformization_of_relativeDimension_one (A : AbelianScheme (Spec (.of ℂ)))
    [SmoothOfRelativeDimension 1 A.toOver.hom] :
    ∃ e : ℂ →+ Additive (Points (R := ℂ) A.toOver.hom), IsUniformization e := by
  obtain ⟨U, t, c, hU, h1, hct, hsymm⟩ :=
    exists_openPartialHomeomorph_isAnalyticFamilyAt (f := A.toOver.hom)
      (1 : Points (R := ℂ) A.toOver.hom)
  -- near `w`, the chart along a family through the unit at `w` is the value of the function `t`
  have hev (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
      (γ : P → Points (R := ℂ) A.toOver.hom) (w : P) (hγ : IsAnalyticFamilyAt γ w)
      (hγ1 : γ w = 1) : (fun z ↦ c (γ z)) =ᶠ[𝓝 w] fun z ↦ (γ z).val.sectionValue t := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (hγ1 ▸ h1 : γ w ∈ c.source))] with z hz
    exact hct _ hz
  refine A.exists_isUniformization_of_chart c h1 (hsymm _ (c.map_source h1))
    (fun P _ _ γ w hγ hγ1 ↦ ?_) fun P _ _ γ w hγ hγ1 v hv ↦ ?_
  · exact (isAnalyticFamilyAt_iff.mp hγ U (hγ1 ▸ hU) t).congr (hev P γ w hγ hγ1).symm
  · rw [(hev P γ w hγ hγ1).fderiv_eq]
    exact isFirstOrderConstAt_iff.1 hv U (hγ1 ▸ hU) t

end TauCeti.AlgebraicGeometry.AbelianScheme
