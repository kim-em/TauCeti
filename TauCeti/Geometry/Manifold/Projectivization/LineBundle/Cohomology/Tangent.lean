/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Sum
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tangent
import scripts.DocRoles

set_option doc.verso true

/-!
# The first cohomology of the tangent bundle of $`\mathbb{C}P^{m+1}` along a line vanishes

Let $`\ell : \mathbb{CP}^1 \to \mathbb{CP}^{m+1}` be the coordinate line
$`[v_0 : v_1] \mapsto [v_0 : v_1 : 0 : \cdots : 0]` ({name}`Projectivization.coordLine`). The
pullback $`\ell^* T\mathbb{C}P^{m+1}` of the tangent bundle
({name}`Projectivization.CoordLineTangentSpace`) is holomorphically the split bundle
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` ({name}`Projectivization.coordLineTangentDiffeomorph`), so
the sheaves of holomorphic sections of the two bundles are isomorphic
({forward}`Projectivization.coordLineTangentSectionIso`), and so are their Čech cohomologies in
every degree ({forward}`Projectivization.coordLineTangentCechCohomologyIso`). All the twists
$`2, 1, \ldots, 1` are at least $`-1`, so the first Čech cohomology of the split bundle vanishes
({name}`Projectivization.isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le`),
and hence $`H^1(\mathbb{CP}^1, \ell^* T\mathbb{C}P^{m+1}) = 0`
({forward}`Projectivization.isZero_holomorphicSectionCechCohomology_one_coordLineTangentSpace`).

More generally, let $`\ell' : \mathbb{CP}^1 \to \mathbb{C}P^{m+1}` be any line, $`[v] \mapsto [f v]`
for an injective linear map $`f : \mathbb{C}^2 \to \mathbb{C}^{m+2}`. Its pullback
$`\ell'^* T\mathbb{C}P^{m+1}` is again $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`
({name}`Projectivization.exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist`),
so $`H^1(\mathbb{CP}^1, \ell'^* T\mathbb{C}P^{m+1}) = 0` as well
({forward}`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace`).
This is the vanishing of $`H^1(C, u^* T\mathbb{C}P^n)` on the line component $`u` of a genus-zero
stable map in the class of a line.

The group $`H^1(\mathbb{CP}^1, u^* TX)` is the cokernel of the linearized Cauchy–Riemann operator of
a holomorphic sphere $`u` in a complex manifold $`X` with its integrable complex structure, so its
vanishing says that every line is a regular holomorphic sphere in $`\mathbb{C}P^{m+1}`. That
identification of the cokernel is not made here.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_,
  arXiv:alg-geom/9608011, Lemma 10 (the vanishing of $`H^1(C, \mu^* T_X)` for genus-zero maps to
  convex targets such as $`\mathbb{P}^r`).
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, §5.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable (m : ℕ)

/-- The sheaf of holomorphic sections of the pullback $`\ell^* T\mathbb{C}P^{m+1}` of the tangent
bundle along the coordinate line is isomorphic to the sheaf of holomorphic sections of
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`, by the fibrewise isomorphisms
{name}`Projectivization.coordLineTangentEquiv`. -/
def coordLineTangentSectionIso :
    holomorphicSectionSheaf 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ) (CoordLineTangentSpace ℂ m) ≅
      holomorphicSectionSheaf 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := 1) (lineTwist m)).Fiber :=
  holomorphicSectionSheaf.isoOfLinearEquiv (fun x ↦ (coordLineTangentEquiv x).toLinearEquiv)
    contMDiff_coordLineTangentEquiv <|
      (coordLineTangentDiffeomorph (𝕜 := ℂ) (m := m) ω).symm.contMDiff.congr fun q ↦
        (coordLineTangentDiffeomorph_symm_apply (m := m) ω q).symm

variable {m}

@[simp]
theorem coordLineTangentSectionIso_hom_app_apply
    {U : (Opens (TopCat.of (ℙ ℂ (Fin 2 → ℂ))))ᵒᵖ}
    (s : (holomorphicSectionSheaf 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
      (CoordLineTangentSpace ℂ m)).obj.obj U) (x : ↥(unop U)) :
    (coordLineTangentSectionIso m).hom.hom.app U s x = coordLineTangentEquiv x (s x) :=
  holomorphicSectionSheaf.isoOfLinearEquiv_hom_app_apply _ _ _ s x

@[simp]
theorem coordLineTangentSectionIso_inv_app_apply
    {U : (Opens (TopCat.of (ℙ ℂ (Fin 2 → ℂ))))ᵒᵖ}
    (s : (holomorphicSectionSheaf 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) (lineTwist m)).Fiber).obj.obj U) (x : ↥(unop U)) :
    (coordLineTangentSectionIso m).inv.hom.app U s x = (coordLineTangentEquiv x).symm (s x) :=
  holomorphicSectionSheaf.isoOfLinearEquiv_inv_app_apply _ _ _ s x

variable (m)

/-- *$`H^p(\mathbb{CP}^1, \ell^* T\mathbb{C}P^{m+1}) \cong
    H^p(\mathbb{CP}^1, \mathcal{O}(2) \oplus \mathcal{O}(1)^m)`.*
The Čech cohomology of the pullback of the tangent bundle of $`\mathbb{C}P^{m+1}` along the
coordinate line is that of the split bundle $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`, in every
degree: the image of {name}`Projectivization.coordLineTangentSectionIso`. -/
def coordLineTangentCechCohomologyIso (p : ℕ) :
    holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
        (CoordLineTangentSpace ℂ m) p ≅
      holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := 1) (lineTwist m)).Fiber p :=
  (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin 2 → ℂ))) (ModuleCat.{0} ℂ) p).mapIso
    ((sheafToPresheaf _ _).mapIso (coordLineTangentSectionIso m))

@[simp]
theorem coordLineTangentCechCohomologyIso_hom (p : ℕ) :
    (coordLineTangentCechCohomologyIso m p).hom =
      (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin 2 → ℂ))) (ModuleCat.{0} ℂ) p).map
        (coordLineTangentSectionIso m).hom.hom :=
  (rfl)

@[simp]
theorem coordLineTangentCechCohomologyIso_inv (p : ℕ) :
    (coordLineTangentCechCohomologyIso m p).inv =
      (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin 2 → ℂ))) (ModuleCat.{0} ℂ) p).map
        (coordLineTangentSectionIso m).inv.hom :=
  (rfl)

/-- *$`H^1(\mathbb{CP}^1, \ell^* T\mathbb{C}P^{m+1}) = 0`.* The first Čech cohomology of the sheaf
of holomorphic sections of the pullback of the tangent bundle of $`\mathbb{C}P^{m+1}` along the
coordinate line vanishes. -/
theorem isZero_holomorphicSectionCechCohomology_one_coordLineTangentSpace :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
      (CoordLineTangentSpace ℂ m) 1) :=
  (isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le
    (Fin.cases (by simp) fun _ ↦ by simp)).of_iso (coordLineTangentCechCohomologyIso m 1)

variable {m} in
/-- *$`H^1(\mathbb{CP}^1, \ell'^* T\mathbb{C}P^{m+1}) = 0` for every line {lean}`ℓ'`.* Let
{lean}`ℓ'` be an analytic map $`\mathbb{CP}^1 \to \mathbb{C}P^{m+1}` sending $`[v]` to $`[f(v)]` for
an injective linear map $`f : \mathbb{C}^2 \to \mathbb{C}^{m+2}`, a line of $`\mathbb{C}P^{m+1}`.
The first Čech cohomology of the sheaf of holomorphic sections of the pullback
$`\ell'^* T\mathbb{C}P^{m+1}` of the tangent bundle vanishes:
$`\ell'^* T\mathbb{C}P^{m+1} \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^m`
({name}`Projectivization.exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist`),
and $`H^1(\mathbb{CP}^1, \mathcal{O}(k)) = 0` for $`k \ge -1`. -/
theorem isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace
    (f : (Fin 2 → ℂ) →ₗ[ℂ] Fin (m + 2) → ℂ) (hf : Function.Injective f)
    (ℓ' : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℂ, Fin (m + 1) → ℂ),
      ℙ ℂ (Fin (m + 2) → ℂ)⟯)
    (hℓ' : ∀ x, ℓ' x = map f hf x) :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
      ((ℓ' : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin (m + 2) → ℂ)) *ᵖ
        (TangentSpace 𝓘(ℂ, Fin (m + 1) → ℂ))) 1) := by
  obtain ⟨e, he⟩ :=
    exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist f hf ℓ' hℓ'
  refine (holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv e he 1).2
    (isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le
      (k := lineTwist m) fun l ↦ ?_)
  refine Fin.cases ?_ (fun l ↦ ?_) l
  · rw [lineTwist_zero]
    norm_num
  · rw [lineTwist_succ]
    norm_num

end Projectivization
