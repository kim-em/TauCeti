/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.RiemannSphereProd
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Area
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Rham class of the split form on $`S^2 \times S^2`

Let $`S^2` = {lean}`OnePoint ℂ` be the Riemann sphere and give $`S^2 \times S^2` a split form
$`\sigma \oplus \tau = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau`
({name}`TauCeti.SmoothTwoForm.prod`), for two-forms $`\sigma` and $`\tau` on $`S^2`; the main
example is
$`\omega_{a,b} = \operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})`,
built from the Fubini–Study form $`\omega_{FS}` of total area one. The integrals of
$`\sigma \oplus \tau` over the horizontal sphere $`z \mapsto (z, w_0)` and the vertical sphere
$`w \mapsto (z_0, w)` are $`\int \sigma` and $`\int \tau`
({forward}`TauCeti.deRhamCohomology.rulingPeriods_mk_prod`). Since these two ruling periods
determine the de Rham class of a closed two-form on $`S^2 \times S^2`
({name}`TauCeti.deRhamCohomology.rulingPeriodsEquiv`), a closed two-form $`\beta` is cohomologous to
$`\sigma \oplus \tau` exactly when its integrals over the two ruling spheres through some point are
$`\int \sigma` and $`\int \tau`
({forward}`TauCeti.sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq`); for $`\omega_{a,b}`
these are the areas $`a` and $`b`
({forward}`TauCeti.sub_prod_smul_fubiniStudyForm_mem_exactForms_iff_integralTopForm_mpullback_eq`).

*Pullbacks along maps preserving the rulings.* Let $`F : S^2 \times S^2 \to S^2 \times S^2` be
smooth and suppose that $`F` carries the horizontal sphere through $`p` to a sphere whose components
have degrees $`(1, 0)`, of class $`A = [S^2 \times pt]`, and the vertical sphere to one with degrees
$`(0, 1)`, of class $`B = [pt \times S^2]`. By the degree formula for areas in a product of surfaces
({name}`TauCeti.integralTopForm_mpullback_prod_eq_degree_mul_add_degree_mul`) the ruling periods of
$`F^*(\sigma \oplus \tau)` are then $`\int \sigma` and $`\int \tau`, so
$`F^*(\sigma \oplus \tau) - \sigma \oplus \tau` is exact
({forward}`TauCeti.mpullback_sub_prod_mem_exactForms`); in particular
$`F^* \omega_{a,b} - \omega_{a,b}` is exact. This is the equality $`[F^* \omega] = [\omega]` of de
Rham classes which, in Gromov's description of the symplectomorphisms of $`S^2 \times S^2`, lets
Moser's argument along the mixed-wedge path from $`\omega` to $`F^* \omega`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Prod.RelativeMoser")}`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`)
correct the diffeomorphism $`F` built from the two rulings into a symplectomorphism.

## Main results

* {forward}`TauCeti.deRhamCohomology.rulingPeriods_mk_prod`: the ruling periods of a split form
  $`\sigma \oplus \tau` are $`(\int \sigma, \int \tau)`.
* {forward}`TauCeti.sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq`: a closed two-form is
  cohomologous to $`\sigma \oplus \tau` exactly when its ruling periods are $`\int \sigma` and
  $`\int \tau`.
* {forward}`TauCeti.sub_prod_smul_fubiniStudyForm_mem_exactForms_iff_integralTopForm_mpullback_eq`:
  a closed two-form is cohomologous to $`\omega_{a,b}` exactly when its ruling periods are $`a` and
  $`b`.
* {forward}`TauCeti.mpullback_sub_prod_mem_exactForms`: the pullback of a split form
  $`\sigma \oplus \tau` along a smooth map carrying the two ruling spheres through a point to
  spheres of classes $`A` and $`B` is cohomologous to $`\sigma \oplus \tau`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. 82 (1985),
  307–347, §2.4.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open deRhamCohomology

/-- The ruling periods of the class of a split form
$`\sigma \oplus \tau = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau` on $`S^2 \times S^2`
are $`(\int \sigma, \int \tau)`. -/
theorem deRhamCohomology.rulingPeriods_mk_prod (p : OnePoint ℂ × OnePoint ℂ)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ))
    (h : σ.prod τ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    rulingPeriods p (mk _ 2 ⟨σ.prod τ, h⟩) =
      (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val,
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          τ.val) := by
  -- Every two-form on `S²` is closed, being of top degree, and the class of `σ ⊕ τ` is
  -- `pr₁^*[σ] + pr₂^*[τ]`.
  have hσ := mem_closedForms_of_finrank_le 𝓘(ℝ, ℂ) Complex.finrank_real_complex.le σ
  have hτ := mem_closedForms_of_finrank_le 𝓘(ℝ, ℂ) Complex.finrank_real_complex.le τ
  have h' : (⟨σ.prod τ, h⟩ : closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) =
      closedForms.mpullback Prod.fst contMDiff_fst 2 ⟨σ, hσ⟩ +
        closedForms.mpullback Prod.snd contMDiff_snd 2 ⟨τ, hτ⟩ := by
    ext : 1
    simp [closedForms.coe_mpullback, SmoothTwoForm.prod_def]
  rw [h']
  simp only [map_add, ← map_mk, rulingPeriods_map_fst, rulingPeriods_map_snd, integral_mk]
  simp

/-- *A closed two-form on $`S^2 \times S^2` is cohomologous to the split form $`\sigma \oplus \tau`
exactly when its ruling periods are $`\int \sigma` and $`\int \tau`*:
$`\beta - (\operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau)` is exact if and only if the
integrals of {lean}`β` over the horizontal sphere $`z \mapsto (z, w_0)` and the vertical sphere
$`w \mapsto (z_0, w)` through some, or any, point $`p = (z_0, w_0)` are $`\int \sigma` and
$`\int \tau`. -/
theorem sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq (p : OnePoint ℂ × OnePoint ℂ)
    {β : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} (hβ : β.IsClosed)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
    β - σ.prod τ ∈ exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 ↔
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const) β).val =
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          σ.val ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id) β).val =
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          τ.val := by
  have hστ := (SmoothTwoForm.isClosed_prod_of_finrank_le Complex.finrank_real_complex.le
    Complex.finrank_real_complex.le σ τ).mem_closedForms
  have h := (rulingPeriods_mk p ⟨σ.prod τ, hστ⟩).symm.trans (rulingPeriods_mk_prod p σ τ hστ)
  rw [Prod.mk.injEq] at h
  rw [← h.1, ← h.2]
  exact sub_mem_exactForms_iff_integralTopForm_mpullback_eq p ⟨β, hβ.mem_closedForms⟩
    ⟨σ.prod τ, hστ⟩

/-- *A closed two-form on $`S^2 \times S^2` is cohomologous to $`\omega_{a,b}` exactly when its
ruling periods are the areas {lean}`a` and {lean}`b`*: for the split form
$`\omega_{a,b} = \operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})`
of the Fubini–Study form, $`\beta - \omega_{a,b}` is exact if and only if {lean}`β` has integral
{lean}`a` over the horizontal sphere $`z \mapsto (z, w_0)` and integral {lean}`b` over the vertical
sphere $`w \mapsto (z_0, w)` through some, or any, point $`p = (z_0, w_0)`. -/
theorem sub_prod_smul_fubiniStudyForm_mem_exactForms_iff_integralTopForm_mpullback_eq
    (p : OnePoint ℂ × OnePoint ℂ)
    {β : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} (hβ : β.IsClosed)
    (a b : ℝ) :
    β - (a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm) ∈
        exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 ↔
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const) β).val = a ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id) β).val = b := by
  rw [sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq p hβ]
  simp [integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm]

/-- *The pullback of a split form along a map preserving the ruling classes is cohomologous to it.*
Let $`F : S^2 \times S^2 \to S^2 \times S^2` be smooth, and suppose that it carries the horizontal
sphere $`z \mapsto (z, w_0)` through $`p = (z_0, w_0)` to a sphere whose components have degrees
$`(1, 0)`, of class $`A = [S^2 \times pt]`, and the vertical sphere $`w \mapsto (z_0, w)` to one
whose components have degrees $`(0, 1)`, of class $`B = [pt \times S^2]`. Then
$`F^* (\sigma \oplus \tau) - \sigma \oplus \tau` is exact for any two-forms {lean}`σ` and {lean}`τ`
on $`S^2`, for instance for
$`\omega_{a,b} = \operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})`.
-/
theorem mpullback_sub_prod_mem_exactForms (p : OnePoint ℂ × OnePoint ℂ)
    {F : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hF : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ F)
    (hA₁ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun z ↦ (F (z, p.2)).1) = 1)
    (hA₂ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun z ↦ (F (z, p.2)).2) = 0)
    (hB₁ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun w ↦ (F (p.1, w)).1) = 0)
    (hB₂ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun w ↦ (F (p.1, w)).2) = 1)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
    SmoothForm.mpullback F hF (σ.prod τ) - σ.prod τ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
  -- Every two-form on `S²` is closed and compactly supported, `S²` being a compact surface.
  have hc (ρ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
      IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) ρ.val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  have hcl (ρ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) : ρ.IsClosed :=
    SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le ρ
  rw [sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq p
    ((SmoothTwoForm.isClosed_prod (hcl σ) (hcl τ)).mpullback F hF)]
  -- Each ruling period of `F^* (σ ⊕ τ)` is given by the degree formula for areas.
  set o := (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
  constructor <;>
    rw [SmoothForm.mpullback_mpullback,
      integralTopForm_mpullback_prod_eq_degree_mul_add_degree_mul o o o (hc σ) (hc τ)] <;>
    simp [Function.comp_def, hA₁, hA₂, hB₁, hB₂]

end TauCeti
