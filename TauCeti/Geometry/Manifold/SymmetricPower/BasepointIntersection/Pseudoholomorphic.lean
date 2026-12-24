/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Stability
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import scripts.DocRoles

set_option doc.verso true

/-!
# The basepoint intersection number of pseudoholomorphic curves

Let $`\alpha` be a Hausdorff complex curve, such as a Riemann surface $`\Sigma`, and $`z` a point of
$`\alpha`. The basepoint divisor $`V_z \subseteq \operatorname{Sym} \alpha n` consists of the
unordered tuples containing $`z`, and the multiplicity $`n_z` of a curve
$`u : \mathbb{C} \to \operatorname{Sym} \alpha n` on a parameter domain $`U` is the sum of its local
intersection orders with $`V_z` ({name}`TauCeti.basepointIntersectionNumber`). The finiteness,
positivity and stability of this count are proved in the files of
the basepoint intersection directory for curves with analytic
coordinates in the elementary-symmetric charts.

Ozsváth and Szabó count holomorphic disks in $`\operatorname{Sym}^g(\Sigma)` for an almost complex
structure $`J` that is only _nearly symmetric_: it is the complex structure
$`\operatorname{Sym}^n(j)` of the symmetric power on an open neighbourhood $`V` of the diagonal and
of the basepoint divisors, and is merely tamed by the product form elsewhere
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.NearlySymmetric")}`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric`).
Their disks are not holomorphic, so the results above do not apply to them directly. This file
supplies the missing step. All that is used about $`J` is that it is $`\operatorname{Sym}^n(j)` on
an open set $`V` containing $`V_z`, which a nearly symmetric structure satisfies by
{name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.NearlySymmetric")}`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.toEndomorphism_eq`.

* *Holomorphic near the divisor.* A curve that is $`J`-pseudoholomorphic on an open set $`U` is
  holomorphic on the open set of parameters that it sends into $`V`, so its chart coordinates are
  analytic at each of them ({forward}`TauCeti.analyticAt_symChartAt_of_isPseudoholomorphicAt`).
* *Finiteness and positivity.* On a bounded connected domain $`U` whose frontier the curve sends off
  $`V_z`, it meets $`V_z` at finitely many parameters
  ({forward}`TauCeti.finite_basepointDivisor_intersections_of_isPseudoholomorphicAt`), its
  intersection number is finite
  ({forward}`TauCeti.basepointIntersectionNumber_ne_top_of_isPseudoholomorphicAt`) and at least the
  number of intersection points
  ({forward}`TauCeti.encard_le_basepointIntersectionNumber_of_isPseudoholomorphicAt`), and it
  vanishes exactly when the curve misses $`V_z` on $`U`
  ({forward}`TauCeti.basepointIntersectionNumber_eq_zero_iff_of_isPseudoholomorphicAt`). So
  $`n_z \ge 0`, with each intersection contributing positively.
* *Stability.* For a jointly continuous family of curves $`u_p`, each pseudoholomorphic for an
  almost complex structure $`J_p` that is $`\operatorname{Sym}^n(j)` on the same $`V`, the
  intersection number does not jump
  ({forward}`TauCeti.eventually_basepointIntersectionNumber_eq_of_isPseudoholomorphicAt`), and is a
  locally constant function of the parameter
  ({forward}`TauCeti.isLocallyConstant_basepointIntersectionNumber_of_isPseudoholomorphicAt`). The
  structure may vary with the parameter, as along a path of nearly symmetric structures.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (nearly symmetric almost complex
  structures, and the positivity of $`n_z` for their disks).
-/

public section

open Filter Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

open SmoothAlmostComplexStructure

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}
  [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

attribute [local instance] symChartedSpace isManifold_symChartedSpace_real

local instance instIsManifoldSymBasepointPseudoholomorphic :
    IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (Sym α n) :=
  IsManifold.of_ne_zero ∞ (by simp) isManifold_symChartedSpace

variable {z : α} {V : Set (Sym α n)} {U : Set ℂ}

/-- *Pseudoholomorphic curves are holomorphic near the divisor.* Let {lean}`J` be an almost complex
structure on {lean}`Sym α n` equal to the complex structure of the symmetric power on an open set
{lean}`V`, for instance a nearly symmetric one. If a curve {lean}`u` is {lean}`J`-pseudoholomorphic
at every parameter of an open set {lean}`U`, then its coordinates in the chosen elementary-symmetric
chart at {lean}`u w` are analytic at each parameter $`w \in U` sent into {lean}`V`. -/
theorem analyticAt_symChartAt_of_isPseudoholomorphicAt
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n)} (hV : IsOpen V)
    (hJ : ∀ x ∈ V,
      J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x)
    {u : ℂ → Sym α n} (hU : IsOpen U)
    (hu : ∀ t ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) J u t) {w : ℂ} (hw : w ∈ U)
    (hwV : u w ∈ V) :
    AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (u w) (u t)) w := by
  have hc : ContinuousOn u U := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  -- on the open set of parameters sent into `V`, the curve is holomorphic
  refine analyticAt_symChartAt_of_mdifferentiableOn (hc.isOpen_inter_preimage hU hV)
    (fun t ⟨htU, htV⟩ => ?_) ⟨hw, hwV⟩
  exact (isPseudoholomorphicAt_ofComplexManifold_iff.1
    ((hu t htU).congr_target (hJ _ htV))).mdifferentiableWithinAt

variable {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n)} {u : ℂ → Sym α n}

/-- At each of its intersections with a basepoint divisor contained in the open set {lean}`V`, a
curve pseudoholomorphic on an open set {lean}`U`, for an almost complex structure equal to the
complex structure of {lean}`Sym α n` on {lean}`V`, has analytic chart coordinates. This is the
hypothesis of the finiteness and positivity results for the basepoint intersection number. -/
private theorem analyticAt_symChartAt_of_isPseudoholomorphicAt_of_mem (hV : IsOpen V)
    (hzV : Sym.basepointDivisor z ⊆ V)
    (hJ : ∀ x ∈ V,
      J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x)
    (hU : IsOpen U) (hu : ∀ t ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) J u t) :
    ∀ w ∈ U, u w ∈ Sym.basepointDivisor z →
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (u w) (u t)) w := fun _ hw hwz =>
  analyticAt_symChartAt_of_isPseudoholomorphicAt hV hJ hU hu hw (hzV hwz)

section BoundedDomain

variable (hUo : IsOpen U) (hU : IsPreconnected U) (hUc : IsCompact (closure U))
  (hV : IsOpen V) (hzV : Sym.basepointDivisor z ⊆ V)
  (hJ : ∀ x ∈ V,
    J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x)
  (hf : ContinuousOn u (closure U))
  (hu : ∀ t ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) J u t)
  (hfr : ∀ t ∈ frontier U, u t ∉ Sym.basepointDivisor z)
include hUo hU hUc hV hzV hJ hf hu hfr

/-- *Finitely many intersections.* Let {lean}`J` be an almost complex structure on {lean}`Sym α n`
equal to the complex structure of the symmetric power on an open set {lean}`V` containing the
basepoint divisor $`V_z`, for instance a nearly symmetric one. A curve that is continuous on the
closure of a bounded connected open set {lean}`U`, {lean}`J`-pseudoholomorphic on {lean}`U`, and
sends the frontier of {lean}`U` off $`V_z`, meets $`V_z` at only finitely many parameters of
{lean}`U`. -/
theorem finite_basepointDivisor_intersections_of_isPseudoholomorphicAt :
    (U ∩ u ⁻¹' Sym.basepointDivisor z).Finite :=
  finite_basepointDivisor_intersections_of_frontier z hUo hU hUc hf
    (analyticAt_symChartAt_of_isPseudoholomorphicAt_of_mem hV hzV hJ hUo hu) hfr

/-- *Finiteness of the multiplicity $`n_z`.* Let {lean}`J` be an almost complex structure on
{lean}`Sym α n` equal to the complex structure of the symmetric power on an open set {lean}`V`
containing the basepoint divisor $`V_z`, for instance a nearly symmetric one. A curve that is
continuous on the closure of a bounded connected open set {lean}`U`, {lean}`J`-pseudoholomorphic on
{lean}`U`, and sends the frontier of {lean}`U` off $`V_z`, has a finite basepoint intersection
number on {lean}`U`. -/
theorem basepointIntersectionNumber_ne_top_of_isPseudoholomorphicAt :
    basepointIntersectionNumber z u U ≠ ⊤ :=
  basepointIntersectionNumber_ne_top_of_frontier hUo hU hUc hf
    (analyticAt_symChartAt_of_isPseudoholomorphicAt_of_mem hV hzV hJ hUo hu) hfr

/-- *Positivity of the multiplicity $`n_z`.* Let {lean}`J` be an almost complex structure on
{lean}`Sym α n` equal to the complex structure of the symmetric power on an open set {lean}`V`
containing the basepoint divisor $`V_z`, for instance a nearly symmetric one. For a curve that is
continuous on the closure of a bounded connected open set {lean}`U`, {lean}`J`-pseudoholomorphic on
{lean}`U`, and sends the frontier of {lean}`U` off $`V_z`, every intersection with $`V_z`
contributes at least one: the number of intersection points in {lean}`U` is at most the basepoint
intersection number on {lean}`U`. -/
theorem encard_le_basepointIntersectionNumber_of_isPseudoholomorphicAt :
    (U ∩ u ⁻¹' Sym.basepointDivisor z).encard ≤ basepointIntersectionNumber z u U :=
  encard_le_basepointIntersectionNumber
    (finite_basepointDivisor_intersections_of_isPseudoholomorphicAt hUo hU hUc hV hzV hJ hf hu hfr)
    (analyticAt_symChartAt_of_isPseudoholomorphicAt_of_mem hV hzV hJ hUo hu)

/-- *Vanishing of the multiplicity $`n_z`.* Let {lean}`J` be an almost complex structure on
{lean}`Sym α n` equal to the complex structure of the symmetric power on an open set {lean}`V`
containing the basepoint divisor $`V_z`, for instance a nearly symmetric one. For a curve that is
continuous on the closure of a bounded connected open set {lean}`U`, {lean}`J`-pseudoholomorphic on
{lean}`U`, and sends the frontier of {lean}`U` off $`V_z`, the basepoint intersection number on
{lean}`U` vanishes exactly when the curve misses $`V_z` on {lean}`U`. -/
theorem basepointIntersectionNumber_eq_zero_iff_of_isPseudoholomorphicAt :
    basepointIntersectionNumber z u U = 0 ↔ ∀ w ∈ U, u w ∉ Sym.basepointDivisor z :=
  basepointIntersectionNumber_eq_zero_iff
    (finite_basepointDivisor_intersections_of_isPseudoholomorphicAt hUo hU hUc hV hzV hJ hf hu hfr)
    (analyticAt_symChartAt_of_isPseudoholomorphicAt_of_mem hV hzV hJ hUo hu)

end BoundedDomain

section Family

variable {P : Type*} [TopologicalSpace P] {F : P → ℂ → Sym α n}
  {J : P → SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n)} {p₀ : P}

/-- *Stability of the multiplicity $`n_z` of pseudoholomorphic curves.* Let
$`U \subseteq \mathbb{C}` be a bounded connected open set and {lean}`V` an open set containing the
basepoint divisor $`V_z`. Let {lean}`F` be a family of curves in {lean}`Sym α n` that is jointly
continuous within {lean}`P × closure U` at every point of {lean}`({p₀} : Set P) ×ˢ closure U`, such
that for $`p` near {lean}`p₀` the curve $`F(p)` is pseudoholomorphic on {lean}`U` for an almost
complex structure $`J(p)` equal to the complex structure of the symmetric power on {lean}`V`, for
instance a nearly symmetric one. If {lean}`F p₀` sends the frontier of {lean}`U` off $`V_z`, then
for $`p` near {lean}`p₀` the basepoint intersection number of $`F(p)` on {lean}`U` is that of
{lean}`F p₀`. -/
theorem eventually_basepointIntersectionNumber_eq_of_isPseudoholomorphicAt (hUo : IsOpen U)
    (hU : IsPreconnected U) (hUc : IsCompact (closure U)) (hV : IsOpen V)
    (hzV : Sym.basepointDivisor z ⊆ V)
    (hJ : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ V,
      (J p).toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x)
    (hF : ∀ t ∈ closure U, ContinuousWithinAt (uncurry F) (univ ×ˢ closure U) (p₀, t))
    (hu : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (J p) (F p) t)
    (hfr : ∀ t ∈ frontier U, F p₀ t ∉ Sym.basepointDivisor z) :
    ∀ᶠ p in 𝓝 p₀, basepointIntersectionNumber z (F p) U =
      basepointIntersectionNumber z (F p₀) U :=
  eventually_basepointIntersectionNumber_eq hUo hU hUc hV hzV hF
    (hu.mono fun _ hp t ht => (hp t ht).continuousAt.continuousWithinAt)
    ((hJ.and hu).mono fun _ hp _ ht htV =>
      analyticAt_symChartAt_of_isPseudoholomorphicAt hV hp.1 hUo hp.2 ht htV) hfr

/-- *The multiplicity $`n_z` is locally constant along families of pseudoholomorphic curves.* Let
$`U \subseteq \mathbb{C}` be a bounded connected open set and {lean}`V` an open set containing the
basepoint divisor $`V_z`. Let {lean}`F` be a family of curves in {lean}`Sym α n`, jointly continuous
on {lean}`P × closure U`, such that each curve $`F(p)` is pseudoholomorphic on {lean}`U` for an
almost complex structure $`J(p)` equal to the complex structure of the symmetric power on {lean}`V`,
for instance a nearly symmetric one, and sends the frontier of {lean}`U` off $`V_z`. Then the
basepoint intersection number of $`F(p)` on {lean}`U` is a locally constant function of $`p`; in
particular it is constant when {lean}`P` is preconnected. -/
theorem isLocallyConstant_basepointIntersectionNumber_of_isPseudoholomorphicAt (hUo : IsOpen U)
    (hU : IsPreconnected U) (hUc : IsCompact (closure U)) (hV : IsOpen V)
    (hzV : Sym.basepointDivisor z ⊆ V)
    (hJ : ∀ p, ∀ x ∈ V,
      (J p).toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x)
    (hF : ContinuousOn (uncurry F) (univ ×ˢ closure U))
    (hu : ∀ p, ∀ t ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (J p) (F p) t)
    (hfr : ∀ p, ∀ t ∈ frontier U, F p t ∉ Sym.basepointDivisor z) :
    IsLocallyConstant fun p => basepointIntersectionNumber z (F p) U :=
  isLocallyConstant_basepointIntersectionNumber hUo hU hUc hV hzV hF
    (fun p _ ht htV => analyticAt_symChartAt_of_isPseudoholomorphicAt hV (hJ p) hUo (hu p) ht htV)
    hfr

end Family

end TauCeti
