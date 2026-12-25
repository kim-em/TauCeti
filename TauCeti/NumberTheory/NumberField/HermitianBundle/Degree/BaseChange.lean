/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension
public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.RingTheory.Ideal.Norm.TensorProduct

import TauCeti.RingTheory.PicardGroup.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arakelov degree under base change

Let $`L/K` be a finite extension of number fields and $`(E, h)` a hermitian metric over
$`\mathcal{O} K`. Every complex embedding $`\sigma` of $`K` has exactly $`[L : K]` extensions
$`\tau` to $`L` ({name}`NumberField.ComplexEmbedding.natCard_extension`), and the base-changed
metric at $`\tau` is $`h` at $`\tau|K`. So for a section $`s : E` the archimedean term of the degree
of $`1 \otimes s` in $`\bar{E}_{\mathcal{O} L}` is $`[L : K]` times that of $`s`
({forward}`TauCeti.HermitianMetric.sum_log_norm_baseChange_one_tmul`). The index of
$`\mathcal{O} L (1 \otimes s)` in $`\mathcal{O} L \otimes E` is $`\#(E / \mathcal{O} K s)^{[L : K]}`
({name}`TauCeti.cardQuot_span_one_tmul`, from Mathlib's {name}`Ideal.absNorm_algebraMap`), so the
index term is multiplied by $`[L : K]` too, and the section degrees satisfy
$`\deg(1 \otimes s) = [L : K] \deg(s)` for every $`s`
({forward}`TauCeti.HermitianMetric.sectionDegree_baseChange`). For a nonzero section $`s` of a
hermitian line this is the Arakelov degree identity
$`\widehat{\deg}(\bar{E}_{\mathcal{O} L}) = [L : K] \widehat{\deg}(\bar{E})`
({forward}`TauCeti.HermitianMetric.lineDegree_baseChange`).

More generally, if the base change $`\bar{E}_{\mathcal{O} L}` is a sublattice of finite index of a
hermitian bundle $`F` over $`\mathcal{O} L` with the same metrics, then for a nonzero section $`s`
of a hermitian line {forward_lean}`Ē`,
$`\deg(F) = [L : K] \deg(\bar{E}) + \log \#(F / \bar{E}_{\mathcal{O} L})`
({forward}`TauCeti.HermitianMetric.sectionDegree_map_baseChange`).

## Main statements

* {forward}`TauCeti.HermitianMetric.sum_log_norm_baseChange_one_tmul`: the archimedean term of the
  degree is multiplied by $`[L : K]` under base change.
* {forward}`TauCeti.HermitianMetric.sectionDegree_baseChange`:
  $`\deg(1 \otimes s) = [L : K] \deg(s)`.
* {forward}`TauCeti.HermitianMetric.lineDegree_baseChange`:
  $`\widehat{\deg}(\bar{E}_{\mathcal{O} L}) = [L : K] \widehat{\deg}(\bar{E})` for a hermitian line
  {forward_lean}`Ē`.
* {forward}`TauCeti.HermitianMetric.sectionDegree_map_baseChange`: for a norm-preserving embedding
  $`f : \mathcal{O} L \otimes E \to F` of finite cokernel,
  $`\deg(f(1 \otimes s)) = [L : K] \deg(s) + \log \#(F / f(\mathcal{O} L \otimes E))`.

## References

* P. Deligne, _Preuves des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616,
  §1.2 (Remarque), p. 27.
* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73,
  §3, p. 354.
* X. Yuan, S.-W. Zhang, _The arithmetic Hodge index theorem for adelic line bundles_,
  arXiv:1507.06903v3, §1.1, pp. 2–3.
-/

public noncomputable section

open scoped TensorProduct
open NumberField NumberField.ComplexEmbedding

namespace TauCeti

namespace HermitianMetric

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {E : Type*} [AddCommGroup E] [Module (𝓞 K) E] (h : HermitianMetric K E)

/-- *The archimedean term under base change*:
$`\Sigma_{\tau} \log \|1 \otimes s\|_{\tau} = [L : K] \Sigma_{\sigma} \log \|s\|_{\sigma}`, since
each $`\sigma` has $`[L : K]` extensions $`\tau`, at which
$`\|1 \otimes s\|_{\tau} = \|s\|_{\sigma}`. -/
theorem sum_log_norm_baseChange_one_tmul (s : E) :
    ∑ τ : L →+* ℂ, Real.log (h.baseChange.norm τ (1 ⊗ₜ ((1 : 𝓞 L) ⊗ₜ s))) =
      Module.finrank K L * ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) := by
  simp only [norm_baseChange_tmul_tmul, map_one, norm_one, one_mul]
  rw [sum_comp_algebraMap (fun σ ↦ Real.log (h.norm σ (1 ⊗ₜ s))), nsmul_eq_mul]

/-- *The degree under base change*: the section degrees satisfy
$`\deg(1 \otimes s) = [L : K] \deg(s)` for every section {lean}`s`. When {lean}`s` is a nonzero
section of a hermitian line, this is the Arakelov degree identity
$`\deg(\bar{E}_{\mathcal{O} L}) = [L : K] \deg(\bar{E})`.
-/
theorem sectionDegree_baseChange (s : E) :
    h.baseChange.sectionDegree ((1 : 𝓞 L) ⊗ₜ s) = Module.finrank K L * h.sectionDegree s := by
  rw [sectionDegree_def, sectionDegree_def, sum_log_norm_baseChange_one_tmul,
    cardQuot_span_one_tmul (𝓞 L) s, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, Nat.cast_pow,
    Real.log_pow]
  ring

/-- *The Arakelov degree of a hermitian line under base change*:
$`\widehat{\deg}(\bar{E}_{\mathcal{O} L}) = [L : K] \widehat{\deg}(\bar{E})`. -/
theorem lineDegree_baseChange [Module.Invertible (𝓞 K) E] :
    (h.baseChange (L := L)).lineDegree = Module.finrank K L * h.lineDegree := by
  have := Module.Invertible.nontrivial (𝓞 K) E
  obtain ⟨s, hs⟩ := exists_ne (0 : E)
  have hs' : (1 : 𝓞 L) ⊗ₜ[𝓞 K] s ≠ 0 := fun h0 ↦
    hs (Module.Flat.tensorProduct_mk_injective (𝓞 K) E (𝓞 L) (by simpa using h0))
  rw [h.baseChange.lineDegree_eq_sectionDegree_of_invertible hs', sectionDegree_baseChange,
    h.lineDegree_eq_sectionDegree_of_invertible hs]

/-- *The degree of a lattice containing a base change*. Let {lean}`f : 𝓞 L ⊗ E → F` be an injective
{lean}`𝓞 L`-linear map preserving the norms, with $`F / f(\mathcal{O} L \otimes E)` finite. For a
section {lean}`s` with $`E / \mathcal{O} K s` finite,
$`\deg(f(1 \otimes s)) = [L : K] \deg(s) + \log \#(F / f(\mathcal{O} L \otimes E))`. When {lean}`s`
is a nonzero section of a hermitian line, this is
$`\deg(F) = [L : K] \deg(\bar{E}) + \log \#(F / f(\mathcal{O} L \otimes E))`. -/
theorem sectionDegree_map_baseChange {F : Type*} [AddCommGroup F] [Module (𝓞 L) F]
    {g : HermitianMetric L F} (f : 𝓞 L ⊗[𝓞 K] E →ₗ[𝓞 L] F) (hf : Function.Injective f)
    (hnorm : ∀ τ x, g.norm τ (1 ⊗ₜ f x) = h.baseChange.norm τ (1 ⊗ₜ x)) (s : E)
    [Finite (E ⧸ Submodule.span (𝓞 K) {s})] [Finite (F ⧸ LinearMap.range f)] :
    g.sectionDegree (f ((1 : 𝓞 L) ⊗ₜ s)) =
      Module.finrank K L * h.sectionDegree s + Real.log (LinearMap.range f).cardQuot := by
  have := finite_quotient_span_one_tmul (R := 𝓞 K) (𝓞 L) (s := s)
  rw [h.baseChange.sectionDegree_map_eq_add_log_cardQuot_range f hf hnorm,
    sectionDegree_baseChange]

end HermitianMetric

end TauCeti
