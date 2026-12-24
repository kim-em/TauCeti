/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy invariance of de Rham cohomology

Smoothly homotopic maps induce the same map on de Rham cohomology
({forward}`TauCeti.deRhamCohomology.map_eq_of_homotopy`). A homotopy from $`f` to $`g` is a smooth
map $`F : M \times [0, 1] \to M'` with $`F(x, 0) = f(x)` and $`F(x, 1) = g(x)`, where the cylinder
$`M \times [0, 1]` is a manifold over the product ({name}`ModelWithCorners.prod`) of the model
$`I` of $`M` and the half-space model {lean}`modelWithCornersEuclideanHalfSpace 1`. The source $`M`
may have boundary or corners.

Since $`f` and $`g` factor through $`F` along the slice inclusions $`x \mapsto (x, 0)` and
$`x \mapsto (x, 1)`, functoriality reduces the statement to the cylinder itself: the two slice
inclusions induce the same map on cohomology
({forward}`TauCeti.deRhamCohomology.map_prodMk_left_zero_eq_map_prodMk_left_one`). In positive
degree this is the cochain-homotopy identity of the homotopy operator: for a closed form $`\varphi`
on $`M \times [0, 1]`, $`\iota_1^* \varphi - \iota_0^* \varphi = d(h(\varphi))`
({name}`TauCeti.mextDeriv_homotopyOperator`), and $`h \varphi` is again smooth. In degree zero a
closed form is a locally constant function, which is constant along each segment
$`\{x\} \times [0, 1]`. A constant map pulls forms of positive degree back to zero, so a smoothly
contractible manifold has no cohomology in positive degrees
({forward}`TauCeti.subsingleton_deRhamCohomology_of_contraction`).

On a compact manifold compactly supported and ordinary de Rham cohomology agree
({name}`TauCeti.compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective`), so smoothly
homotopic maps out of a compact manifold also induce the same map on compactly supported cohomology
({forward}`TauCeti.compactlySupportedDeRhamCohomology.map_eq_of_homotopy`). This is what makes the
mapping degree a homotopy invariant.

## Main declarations

* {forward}`TauCeti.deRhamCohomology.map_prodMk_left_zero_eq_map_prodMk_left_one`: the slice
  inclusions $`x \mapsto (x, 0)` and $`x \mapsto (x, 1)` of $`M` into $`M \times [0, 1]` induce the
  same map on cohomology.
* {forward}`TauCeti.deRhamCohomology.map_eq_of_homotopy`: smoothly homotopic maps induce the same
  map on de Rham cohomology.
* {forward}`TauCeti.deRhamCohomology.equivOfHomotopy`: a smooth homotopy equivalence induces a
  linear equivalence on de Rham cohomology.
* {forward}`TauCeti.subsingleton_deRhamCohomology_of_contraction`: a smoothly contractible manifold
  has no de Rham cohomology in positive degrees.
* {forward}`TauCeti.compactlySupportedDeRhamCohomology.map_eq_of_homotopy`: smoothly homotopic maps
  out of a compact manifold induce the same map on compactly supported de Rham cohomology.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 17, section Homotopy
  Invariance.
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, GTM 82, §4.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M']

namespace deRhamCohomology

section Homotopy

variable [IsManifold I' 2 M']

/-- The slice inclusions $`x \mapsto (x, 0)` and $`x \mapsto (x, 1)` of a smooth manifold {lean}`M`,
possibly with boundary or corners, into the cylinder $`M \times [0, 1]` induce the same map on de
Rham cohomology. -/
theorem map_prodMk_left_zero_eq_map_prodMk_left_one (k : ℕ) :
    map (I' := I.prod (𝓡∂ 1)) (fun x : M ↦ (x, (0 : Icc (0 : ℝ) 1)))
        (contMDiff_id.prodMk contMDiff_const) k =
      map (I' := I.prod (𝓡∂ 1)) (fun x : M ↦ (x, (1 : Icc (0 : ℝ) 1)))
        (contMDiff_id.prodMk contMDiff_const) k := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective (I.prod (𝓡∂ 1)) k c
  rw [map_mk, map_mk]
  cases k with
  | zero =>
    -- A closed `0`-form is locally constant, hence constant along `{x} × [0, 1]`.
    congr 1
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    have hφ := ((mem_closedForms_zero_iff _ φ.val).mp φ.property).comp_continuous
      (Continuous.prodMk_right x : Continuous fun t : Icc (0 : ℝ) 1 ↦ (x, t))
    ext v
    simp only [closedForms.coe_mpullback, SmoothForm.mpullback_apply]
    calc _ = φ.val.val (x, 0) 0 := congrArg _ (Subsingleton.elim _ _)
      _ = φ.val.val (x, 1) 0 := hφ.apply_eq_of_preconnectedSpace 0 1
      _ = _ := congrArg _ (Subsingleton.elim _ _)
  | succ k =>
    -- `ι₁^* φ - ι₀^* φ` is the exterior derivative of the smooth form `h φ`. Smoothness of
    -- `h φ` is `IsSmoothForm.homotopyOperator` at `r = ⊤`, stated for a `C^(⊤ + 1)` manifold.
    have : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
    rw [eq_comm, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff, exactForms_succ]
    refine ⟨⟨homotopyOperator φ.val.val,
      (IsSmoothForm.homotopyOperator φ.val.isSmoothForm).mem_smoothBundleForms⟩, ?_⟩
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [mextDerivₗ_apply, mextDeriv_homotopyOperator (φ.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms _ φ.val).mp φ.property)]
    simp

/-- *Homotopy invariance of de Rham cohomology.* If $`F : M \times [0, 1] \to M'` is a smooth
homotopy from {lean}`f` to {lean}`g`, then {lean}`f` and {lean}`g` induce the same map on de Rham
cohomology. The source {lean}`M` may have boundary or corners. -/
theorem map_eq_of_homotopy {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M'} (hF : ContMDiff (I.prod (𝓡∂ 1)) I' ∞ F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = g x) (k : ℕ) :
    map f hf k = map g hg k := by
  obtain rfl : F ∘ (fun x ↦ (x, 0)) = f := funext h₀
  obtain rfl : F ∘ (fun x ↦ (x, 1)) = g := funext h₁
  rw [map_comp (fun x ↦ (x, 0)) F (contMDiff_id.prodMk contMDiff_const) hF,
    map_comp (fun x ↦ (x, 1)) F (contMDiff_id.prodMk contMDiff_const) hF,
    map_prodMk_left_zero_eq_map_prodMk_left_one]

end Homotopy

section HomotopyEquivalence

variable [IsManifold I' ∞ M'] {f : M → M'} {g : M' → M} (hf : ContMDiff I I' ∞ f)
  (hg : ContMDiff I' I ∞ g) {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
  (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
  {G : M' × Icc (0 : ℝ) 1 → M'} (hG : ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ G)
  (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y)

include hF hF₀ hF₁ hG hG₀ hG₁ in
/-- *Smooth homotopy equivalences induce isomorphisms on de Rham cohomology.* Let $`f : M \to M'`
and $`g : M' \to M` be smooth maps such that {lean}`F` is a smooth homotopy from $`g \circ f` to the
identity of {lean}`M` and {lean}`G` is a smooth homotopy from $`f \circ g` to the identity of
{lean}`M'`. Then pullback along {lean}`f` is a linear equivalence $`H^k(M') \simeq H^k(M)`, with
inverse pullback along {lean}`g`. Either manifold may have boundary or corners. -/
def equivOfHomotopy (k : ℕ) : deRhamCohomology I' M' k ≃ₗ[ℝ] deRhamCohomology I M k :=
  LinearEquiv.ofLinearMap (map f hf k) (map g hg k)
    (by rw [← map_comp, map_eq_of_homotopy (hg.comp hf) contMDiff_id hF hF₀ hF₁, map_id])
    (by rw [← map_comp, map_eq_of_homotopy (hf.comp hg) contMDiff_id hG hG₀ hG₁, map_id])

@[simp]
theorem equivOfHomotopy_apply (k : ℕ) (c : deRhamCohomology I' M' k) :
    equivOfHomotopy hf hg hF hF₀ hF₁ hG hG₀ hG₁ k c = map f hf k c :=
  (rfl)

@[simp]
theorem equivOfHomotopy_symm_apply (k : ℕ) (c : deRhamCohomology I M k) :
    (equivOfHomotopy hf hg hF hF₀ hF₁ hG hG₀ hG₁ k).symm c = map g hg k c :=
  (rfl)

end HomotopyEquivalence

end deRhamCohomology

/-- *De Rham cohomology of a smoothly contractible manifold vanishes in positive degrees.* If
$`F : M \times [0, 1] \to M` is a smooth homotopy from the identity of {lean}`M` to the constant map
at {lean}`c`, then $`H^k(M) = 0` for $`k \ne 0`. The manifold {lean}`M` may have boundary or
corners. -/
theorem subsingleton_deRhamCohomology_of_contraction {F : M × Icc (0 : ℝ) 1 → M}
    (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F) {c : M} (hF₀ : ∀ x, F (x, 0) = x)
    (hF₁ : ∀ x, F (x, 1) = c) {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (deRhamCohomology I M k) := by
  have h := deRhamCohomology.map_eq_of_homotopy contMDiff_id contMDiff_const hF hF₀ hF₁ k
  rw [deRhamCohomology.map_id, deRhamCohomology.map_const_eq_zero hk] at h
  exact subsingleton_of_forall_eq 0 fun a ↦ by simpa using LinearMap.congr_fun h a

namespace compactlySupportedDeRhamCohomology

variable [IsManifold I' 2 M'] [CompactSpace M]

/-- *Homotopy invariance of compactly supported de Rham cohomology* for a compact source. If
$`F : M \times [0, 1] \to M'` is a smooth homotopy from {lean}`f` to {lean}`g`, and {lean}`M` is
compact, then the proper maps {lean}`f` and {lean}`g` induce the same map on compactly supported de
Rham cohomology. The source {lean}`M` may have boundary or corners. -/
theorem map_eq_of_homotopy {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    (hfp : IsProperMap f) (hgp : IsProperMap g) {F : M × Icc (0 : ℝ) 1 → M'}
    (hF : ContMDiff (I.prod (𝓡∂ 1)) I' ∞ F) (h₀ : ∀ x, F (x, 0) = f x)
    (h₁ : ∀ x, F (x, 1) = g x) (k : ℕ) :
    map f hf hfp k = map g hg hgp k :=
  LinearMap.ext fun c ↦ (toDeRhamCohomology_bijective I k).injective <| by
    rw [toDeRhamCohomology_map, toDeRhamCohomology_map,
      deRhamCohomology.map_eq_of_homotopy hf hg hF h₀ h₁]

end compactlySupportedDeRhamCohomology

end TauCeti
