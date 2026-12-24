/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The truncations of jet bundles are smooth

Let $`V \to M` be a vector bundle with bundles of jets $`J_rV`. Forgetting the derivatives of order
greater than $`r'` is the truncation $`J_rV \to J_r'V` for $`r' \le r`, and keeping only the value
is the projection $`J_rV \to V`. For $`r' = r - 1` they fit in the truncation sequence

$`0 \to \operatorname{Sym}^r T^*M \otimes V \to J_r V \to J_{r-1} V \to 0`,

which is exact in each fibre
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol")}`TauCeti.JetBundle.range_ofTop`,
{name}`TauCeti.JetBundle.truncate_surjective`). This file shows that the truncations and the
projection are smooth bundle maps, with no regularity beyond the order that the jet bundles need:

* the truncation $`J_rV \to J_r'V` is a $`C^n` section of $`\operatorname{Hom}(J_rV, J_r'V)` for
  every $`n` ({forward}`TauCeti.JetBundle.contMDiff_truncate`), hence a $`C^n` map of total spaces
  ({forward}`TauCeti.JetBundle.contMDiff_totalSpace_truncate`);
* the projection $`J_rV \to V` is a $`C^n` map of total spaces for every $`n`
  ({forward}`TauCeti.JetBundle.contMDiff_totalSpace_value`).

No connection is needed. The coordinate changes of jets commute with the truncation of symmetric
jets ({name}`TauCeti.JetBundle.coordChange_truncate`), so in the preferred trivializations of
$`J_rV` and $`J_r'V` at any point the truncation is the constant map
{name}`TauCeti.SymmetricJet.truncate`. The value of a jet transforms by the coordinate change of
$`V` ({name}`TauCeti.JetBundle.toJets_coordChange_zero`), since the component of order zero of a
transformed Taylor polynomial is its value; so in the trivializations of $`J_rV` and $`V` at any
point, the projection reads $`A \mapsto A_0`, the component of order zero
{name}`TauCeti.SymmetricJet.valueL` ({forward}`TauCeti.JetBundle.trivializationAt_value`).

For $`r = 1` the projection is the projection of the first-jet bundle
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Jet.FirstJet")}`TauCeti.JetBundle.value_firstJetBundleEquiv`),
whose smoothness is {forward}`TauCeti.FirstJetBundle.contMDiff_totalSpace_value`.

## References

* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_,
  §§12.2–12.5 and 12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.JetBundle

open SymmetricJet
open FirstJetBundle (mem_baseSet_iff)

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {r r' : ℕ} [IsManifold I r M] [ContMDiffVectorBundle r F V I]
  [IsManifold I r' M] [ContMDiffVectorBundle r' F V I] {n : ℕ∞ω}

/-! ### The truncation -/

/-- *The truncation $`J_rV \to J_r'V` is a $`C^n` bundle morphism.* For every {lean}`n`, the
truncations form a $`C^n` section of $`\operatorname{Hom}(J_rV, J_r'V)`: in the preferred
trivializations at any point they are the constant map {name}`SymmetricJet.truncate`. -/
theorem contMDiff_truncate (hr : r' ≤ r) :
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E F r')) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E F r')
        (E := fun x ↦ JetBundle I F V r x →L[𝕜] JetBundle I F V r' x) x (truncate hr x)) := by
  -- In each fibre the truncation is `SymmetricJet.truncate`.
  have htrunc (x : M) : truncate (I := I) (F := F) (V := V) hr x = SymmetricJet.truncate 𝕜 E F hr :=
    ContinuousLinearMap.ext (truncate_apply hr x)
  refine ((jetBundleCore I F V r).contMDiff_hom_const_of_coordChange (I := I)
    (jetBundleCore I F V r')
    (funext fun x ↦ by rw [jetBundleCore_indexAt, jetBundleCore_indexAt])
    (by rw [jetBundleCore_baseSet, jetBundleCore_baseSet]) (SymmetricJet.truncate 𝕜 E F hr)
    fun A hi hj ↦ ?_).congr fun x ↦ by rw [htrunc]
  rw [jetBundleCore_baseSet] at hi hj
  rw [jetBundleCore_coordChange, jetBundleCore_coordChange]
  exact coordChange_truncate hr hi hj A

/-- In the preferred trivializations at {lean}`x₀`, the truncation of a jet over a point {lean}`y`
of the jet chart domain at {lean}`x₀` is the truncation of its coordinates. -/
theorem trivializationAt_truncate (hr : r' ≤ r) {x₀ y : M}
    (hy : y ∈ FirstJetBundle.baseSet (H := H) F V x₀) (j : JetBundle I F V r y) :
    (trivializationAt (SymmetricJet 𝕜 E F r') (JetBundle I F V r') x₀ ⟨y, truncate hr y j⟩).2 =
      SymmetricJet.truncate 𝕜 E F hr
        (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) x₀ ⟨y, j⟩).2 := by
  rw [trivializationAt_apply_snd, trivializationAt_apply_snd, truncate_apply]
  exact coordChange_truncate (I := I) hr (FirstJetBundle.mem_baseSet_self F V y) hy j

/-- *The truncation $`J_rV \to J_r'V` is smooth*: it is a $`C^n` map of total spaces, for every
{lean}`n`. -/
theorem contMDiff_totalSpace_truncate (hr : r' ≤ r) :
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r')) n
      (fun p : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r) ↦
        TotalSpace.mk' (SymmetricJet 𝕜 E F r') (E := JetBundle I F V r') p.proj
          (truncate hr p.proj p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun x ↦ truncate hr x)
    (SymmetricJet.truncate 𝕜 E F hr) fun a _ hx ↦
      trivializationAt_truncate hr
        ((baseSet_trivializationAt (I := I) (V := V) (r := r) a).subset hx.1)

/-! ### The projection to $`V` -/

/-- In the trivialization of {lean}`V` at {lean}`x₀`, the value of an {lean}`r`-jet over a point
{lean}`y` of the jet chart domain at {lean}`x₀` is the value {name}`SymmetricJet.valueL`, the
component of order zero, of the jet in the jet chart at {lean}`x₀`. -/
theorem trivializationAt_value {x₀ y : M} (hy : y ∈ FirstJetBundle.baseSet (H := H) F V x₀)
    (j : JetBundle I F V r y) :
    (trivializationAt F V x₀ ⟨y, value y j⟩).2 =
      valueL 𝕜 E F r (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) x₀ ⟨y, j⟩).2 := by
  rw [trivializationAt_apply_snd, valueL_apply]
  refine Eq.trans ?_ (toJets_coordChange_zero (FirstJetBundle.mem_baseSet_self F V y) hy j).symm
  rw [value_apply, Trivialization.coordChangeL_apply _ _
    ⟨mem_baseSet_trivializationAt F V y, ((mem_baseSet_iff F V).1 hy).1⟩]

/-- *The projection $`J_rV \to V` is smooth*: the value of {lean}`r`-jets is a $`C^n` map of total
spaces, for every {lean}`n`. -/
theorem contMDiff_totalSpace_value :
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r) ↦
        TotalSpace.mk' F p.proj (value p.proj p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun x ↦ value x) (valueL 𝕜 E F r)
    fun a _ hx ↦
      trivializationAt_value ((baseSet_trivializationAt (I := I) (V := V) (r := r) a).subset hx.1)

end TauCeti.JetBundle
