/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.KoszulComplex.Basis
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps out of a Koszul complex that are injective modulo an ideal

Let $`M` be a free module with basis $`(b_i)` and let $`\varphi : M \to R` be a linear functional,
with values $`x_i = \varphi(b_i)`. This file proves the inductive step of the proof of Stacks, Lemma
10.110.3 (00OA). Suppose the $`x_i` lie in an ideal $`I` and are linearly independent in $`I/I^2`,
and compare the Koszul complex with a complex whose differential $`d'` lands in $`I` times its
target, as for a minimal free resolution over a local ring with $`I` the maximal ideal. If a chain
map $`\alpha` is injective modulo $`I` in degree $`n`, with free target, then it is injective modulo
$`I` in degree $`n + 1`: if $`\alpha(z) \in I F'` then $`\alpha(d z) = d'(\alpha z) \in I^2 F`, so
$`\sum_i x_i \alpha(\iota_i z) \in I^2 F`, where $`\iota_i` is the contraction by the coordinate
$`b_i^*`, whence every $`\alpha(\iota_i z) \in I F`, every $`\iota_i z \in I \bigwedge^n M`, and
finally $`z \in I \bigwedge^{n+1} M` by
{name}`Module.Basis.mem_smul_top_iff_forall_koszulDifferential_coord_mem`.

Iterating the step, a chain map from the Koszul complex into a complex of free modules whose
differentials land in $`I` times their targets is injective modulo $`I` in every degree as soon as
it is so in degree $`0`. In degree $`0` this holds whenever the chain map lies over the augmentation
$`\bigwedge^0 M \cong R \to R / I`.

## Main results

* {forward}`LinearMap.comap_smul_top_le_of_comp_eq_mkQ_zeroEquiv`: a map out of $`\bigwedge^0 M`
  lifting the augmentation $`\bigwedge^0 M \cong R \to R / I` is injective modulo $`I`.
* {forward}`Module.Basis.comap_smul_top_le_of_comp_koszulDifferential`: a map compatible with the
  Koszul differential and a differential landing in $`I` times its target is injective modulo $`I`
  in degree $`n + 1` if it is so in degree $`n`.
* {forward}`Module.Basis.comap_smul_top_le_of_hom_koszulComplex`: a chain map from the Koszul
  complex into such a complex of free modules is injective modulo $`I` in every degree if it is so
  in degree $`0`.

## References

* [The Stacks Project, Lemma 10.110.3](https://stacks.math.columbia.edu/tag/00OA)
-/

public section

noncomputable section

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- *Degree $`0` of the comparison with a Koszul complex.* A map $`\alpha : \bigwedge^0 M \to F`
lifting the augmentation $`\bigwedge^0 M \cong R \to R / I` along some $`\pi : F \to R / I` is
injective modulo {lean}`I`: $`\alpha(z) \in I F` forces $`z \in I \bigwedge^0 M`, as {lean}`π`
carries $`I F` into $`I (R / I) = 0`. -/
theorem comap_smul_top_le_of_comp_eq_mkQ_zeroEquiv {F : Type*} [AddCommGroup F] [Module R F]
    {I : Ideal R} (α : ⋀[R]^0 M →ₗ[R] F) (π : F →ₗ[R] R ⧸ I)
    (h : π ∘ₗ α = I.mkQ ∘ₗ (exteriorPower.zeroEquiv R M).toLinearMap) :
    (I • ⊤ : Submodule R F).comap α ≤ I • ⊤ := by
  intro z hz
  -- `I` annihilates `R ⧸ I`, so `π (α z) ∈ I • (R ⧸ I)` vanishes.
  have hκ : (I • ⊤ : Submodule R (R ⧸ I)) = ⊥ := Submodule.le_annihilator_iff.mp <| by
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient]
  have h0 : π (α z) = 0 :=
    (Submodule.mem_bot R).mp (hκ ▸ Submodule.smul_top_le_comap_smul_top I π hz)
  have he : exteriorPower.zeroEquiv R M z ∈ I :=
    (Submodule.Quotient.mk_eq_zero I).mp (congr($h z).symm.trans h0)
  have key : (exteriorPower.zeroEquiv R M).symm (exteriorPower.zeroEquiv R M z • 1) ∈
      (I • ⊤ : Submodule R (⋀[R]^0 M)) := by
    rw [map_smul]
    exact Submodule.smul_mem_smul he Submodule.mem_top
  rwa [smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply] at key

end LinearMap

open TauCeti

namespace Module.Basis

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {ι : Type*}


/-- *The inductive step of Stacks 00OA.* Let $`\varphi(b_i) \in I` be linearly independent in
$`I/I^2`, let $`d : F' \to F` be a map into a free module with image in $`I F`, and let {lean}`α`,
{lean}`α'` be maps out of $`\bigwedge^n M` and $`\bigwedge^{n+1} M` with
$`d \circ \alpha' = \alpha \circ d_{\varphi}`, where $`d_{\varphi}` is the Koszul differential of
{lean}`φ`. If {lean}`α` is injective modulo {lean}`I`, i.e. $`\alpha(z) \in I F` forces
$`z \in I \bigwedge^n M`, then so is {lean}`α'`. -/
theorem comap_smul_top_le_of_comp_koszulDifferential [Finite ι] (b : Module.Basis ι R M)
    (φ : Module.Dual R M) {I : Ideal R} (hφ : ∀ i, φ (b i) ∈ I)
    (hli : LinearIndependent (R ⧸ I) fun i ↦ I.toCotangent ⟨φ (b i), hφ i⟩)
    {F F' : Type*} [AddCommGroup F] [Module R F] [Module.Free R F] [AddCommGroup F']
    [Module R F'] {d : F' →ₗ[R] F} (hd : LinearMap.range d ≤ I • ⊤) {n : ℕ}
    {α : ⋀[R]^n M →ₗ[R] F} {α' : ⋀[R]^(n + 1) M →ₗ[R] F'}
    (hcomm : d ∘ₗ α' = α ∘ₗ koszulDifferential φ n)
    (hα : (I • ⊤ : Submodule R F).comap α ≤ I • ⊤) :
    (I • ⊤ : Submodule R F').comap α' ≤ I • ⊤ := by
  let := Fintype.ofFinite ι
  intro z hz
  rw [Submodule.mem_comap] at hz
  -- Since `d` lands in `I F`, the image `d (α' z) = α (d_φ z)` lies in `I² F`.
  have hd' : d (α' z) ∈ I ^ 2 • (⊤ : Submodule R F) := by
    have : d (α' z) ∈ (I • ⊤ : Submodule R F').map d := Submodule.mem_map_of_mem hz
    rw [Submodule.map_smul'', Submodule.map_top] at this
    rw [pow_two, Submodule.mul_smul]
    exact smul_mono_right I hd this
  rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, b.koszulDifferential_eq_sum,
    map_sum] at hd'
  simp only [map_smul] at hd'
  refine (b.mem_smul_top_iff_forall_koszulDifferential_coord_mem I z).mpr fun i ↦ hα ?_
  exact I.mem_smul_top_of_sum_smul_mem_sq_smul_top hli hd' i

/-- *Comparison of a Koszul complex with a minimal complex* (Stacks 00OA). Let $`\varphi(b_i) \in I`
be linearly independent in $`I/I^2`, and let $`\alpha : K(\varphi) \to F` be a chain map into a
complex of free modules whose differentials land in {lean}`I` times their targets. If {lean}`α` is
injective modulo {lean}`I` in degree $`0`, then it is injective modulo {lean}`I` in every degree:
$`\alpha(z) \in I F_n` forces $`z \in I \bigwedge^n M`. -/
theorem comap_smul_top_le_of_hom_koszulComplex [Finite ι] (b : Module.Basis ι R M)
    (φ : Module.Dual R M) {I : Ideal R} (hφ : ∀ i, φ (b i) ∈ I)
    (hli : LinearIndependent (R ⧸ I) fun i ↦ I.toCotangent ⟨φ (b i), hφ i⟩)
    {F : ChainComplex (ModuleCat.{max u v} R) ℕ} [∀ k, Module.Free R (F.X k)]
    (hF : ∀ k, LinearMap.range (F.d (k + 1) k).hom ≤ I • ⊤) (α : koszulComplex φ ⟶ F)
    (hα : (I • ⊤ : Submodule R (F.X 0)).comap (α.f 0).hom ≤ I • ⊤) (n : ℕ) :
    (I • ⊤ : Submodule R (F.X n)).comap (α.f n).hom ≤ I • ⊤ := by
  induction n with
  | zero => exact hα
  | succ k ih =>
    refine b.comap_smul_top_le_of_comp_koszulDifferential φ hφ hli (hF k)
      (LinearMap.ext fun z ↦ ?_) ih
    -- The square `α ∘ d_K = d_F ∘ α` of the chain map, with `d_K` the Koszul differential.
    exact congr(($(α.comm (k + 1) k)).hom z).trans
      (congrArg (α.f k).hom (koszulComplex_d_apply φ k z))

end Module.Basis
