/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Involution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces of a tensor product of involutions

Let $`f` and $`g` be involutions of modules $`X` and $`Y` over a commutative ring $`k` in which $`2`
is invertible, so that $`X = X^+ \oplus X^-` and $`Y = Y^+ \oplus Y^-` split into their
$`\pm1`-eigenspaces. The tensor product $`f \otimes g` is again an involution, and its eigenspaces
are

$`\operatorname{Eig}(f \otimes g, 1) \simeq X^+ \otimes Y^+ \times X^- \otimes Y^-`,
$`\operatorname{Eig}(f \otimes g, -1) \simeq X^+ \otimes Y^- \times X^- \otimes Y^+`.

This is the even and odd part of the tensor product of two $`\mathbb{Z}/2`-graded modules, each
grading being given by its parity operator. Both cases are the single statement
$`\operatorname{Eig}(f \otimes g, \mu) \simeq \operatorname{Eig}(f, 1) \otimes \operatorname{Eig}(g, \mu) \times \operatorname{Eig}(f, -1) \otimes \operatorname{Eig}(g, -\mu)`
for a scalar with $`\mu^2 = 1`.

No flatness is needed: each eigenspace is a direct summand, cut out by the projection
$`\frac{1}{2} (1 + \mu g)` ({name}`Module.End.eigenProjOfInvolutive`), so tensoring the inclusions
stays injective. The equivalence applies these projections to both factors, and its inverse adds the
two tensor products of the inclusions; the two pieces add up to
$`\frac{1}{2} (1 + \mu (f \otimes g))`, which is the identity on
$`\operatorname{Eig}(f \otimes g, \mu)`.

## Main definitions

* {forward}`Module.End.eigenspaceTensorMapEquiv`:
  $`\operatorname{Eig}(f \otimes g, \mu) \simeq \operatorname{Eig}(f, 1) \otimes \operatorname{Eig}(g, \mu) \times \operatorname{Eig}(f, -1) \otimes \operatorname{Eig}(g, -\mu)`
  for involutions $`f`, $`g` and $`\mu \cdot \mu = 1`.

## Main results

* {forward}`Module.End.eigenspaceTensorMapEquiv_apply`: the forward map applies the tensor products
  of the eigenspace projections.
* {forward}`Module.End.coe_eigenspaceTensorMapEquiv_symm_apply`: the inverse is the sum of the two
  tensor products of the eigenspace inclusions.
-/

public section

noncomputable section

namespace Module.End

open TensorProduct

variable {k X Y : Type*} [CommRing k] [Invertible (2 : k)]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

variable {f : Module.End k X} {g : Module.End k Y}

/-- The map
$`\operatorname{Eig}(f, 1) \otimes \operatorname{Eig}(g, \mu) \times \operatorname{Eig}(f, -1) \otimes \operatorname{Eig}(g, -\mu) \to X \otimes Y`
adding the two tensor products of the eigenspace inclusions. -/
private def eigenspaceTensorIncl (μ : k) :
    (f.eigenspace 1 ⊗[k] g.eigenspace μ) × (f.eigenspace (-1) ⊗[k] g.eigenspace (-μ)) →ₗ[k]
      X ⊗[k] Y :=
  .coprod (map (f.eigenspace 1).subtype (g.eigenspace μ).subtype)
    (map (f.eigenspace (-1)).subtype (g.eigenspace (-μ)).subtype)

omit [Invertible (2 : k)] in
private theorem eigenspaceTensorIncl_mem (μ : k)
    (p : (f.eigenspace 1 ⊗[k] g.eigenspace μ) × (f.eigenspace (-1) ⊗[k] g.eigenspace (-μ))) :
    eigenspaceTensorIncl μ p ∈ eigenspace (map f g) μ := by
  rw [mem_eigenspace_iff]
  obtain ⟨p₁, p₂⟩ := p
  simp only [eigenspaceTensorIncl, LinearMap.coprod_apply, map_add, smul_add]
  congr 1
  · induction p₁ using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [map_tmul, Submodule.subtype_apply, mem_eigenspace_iff.1 x.property,
        mem_eigenspace_iff.1 y.property, one_smul, tmul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  · induction p₂ using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [map_tmul, Submodule.subtype_apply, mem_eigenspace_iff.1 x.property,
        mem_eigenspace_iff.1 y.property, tmul_smul, smul_tmul', smul_smul, mul_neg, mul_one,
            neg_neg]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- On $`X \otimes Y` the two projections, tensored and added, are
$`\frac{1}{2} (1 + \mu (f \otimes g))`. -/
private theorem eigenspaceTensorIncl_proj (hf : Function.Involutive f)
    (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1) (z : X ⊗[k] Y) :
    map (f.eigenspace 1).subtype (g.eigenspace μ).subtype
        (map (eigenProjOfInvolutive hf (one_mul 1)) (eigenProjOfInvolutive hg hμ) z) +
      map (f.eigenspace (-1)).subtype (g.eigenspace (-μ)).subtype
        (map (eigenProjOfInvolutive hf ((neg_mul_neg (1 : k) 1).trans (one_mul 1)))
          (eigenProjOfInvolutive hg ((neg_mul_neg μ μ).trans hμ)) z) =
      (⅟2 : k) • (z + μ • map f g z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [map_tmul, Submodule.subtype_apply, coe_eigenProjOfInvolutive_apply, one_smul,
      neg_smul, tmul_add, add_tmul, ← smul_tmul', tmul_smul, smul_add, smul_neg, tmul_neg, neg_tmul]
    -- The cross terms cancel and the diagonal terms double, which `2 * ⅟2 = 1` absorbs.
    linear_combination (norm := module)
      (⅟2 : k) • (mul_invOf_self (2 : k)) • (x ⊗ₜ[k] y + μ • (f x ⊗ₜ[k] g y))
  | add a b ha hb =>
    simp only [map_add]
    rw [add_add_add_comm, ha, hb]
    module

variable (f g) in
/-- *The eigenspaces of a tensor product of involutions.* For involutions {lean}`f` of {lean}`X` and
{lean}`g` of {lean}`Y` over a ring in which $`2` is invertible, and a scalar with
$`\mu \cdot \mu = 1`,

$`\operatorname{Eig}(f \otimes g, \mu) \simeq \operatorname{Eig}(f, 1) \otimes \operatorname{Eig}(g, \mu) \times \operatorname{Eig}(f, -1) \otimes \operatorname{Eig}(g, -\mu)`.

For $`\mu = 1` this is the even part $`X^+ \otimes Y^+ \oplus X^- \otimes Y^-` of the tensor product
of the graded modules $`(X, f)` and $`(Y, g)`, and for $`\mu = -1` its odd part
$`X^+ \otimes Y^- \oplus X^- \otimes Y^+`. -/
def eigenspaceTensorMapEquiv (hf : Function.Involutive f) (hg : Function.Involutive g) {μ : k}
    (hμ : μ * μ = 1) :
    eigenspace (map f g) μ ≃ₗ[k]
      (f.eigenspace 1 ⊗[k] g.eigenspace μ) × (f.eigenspace (-1) ⊗[k] g.eigenspace (-μ)) :=
  .symm <| .ofLinearMap
    (LinearMap.codRestrict _ (eigenspaceTensorIncl μ) (eigenspaceTensorIncl_mem μ))
    (LinearMap.prod (map (eigenProjOfInvolutive hf (one_mul 1)) (eigenProjOfInvolutive hg hμ))
        (map (eigenProjOfInvolutive hf ((neg_mul_neg (1 : k) 1).trans (one_mul 1)))
          (eigenProjOfInvolutive hg ((neg_mul_neg μ μ).trans hμ))) ∘ₗ
      (eigenspace (map f g) μ).subtype)
    (by
      ext z
      have hz := mem_eigenspace_iff.1 z.property
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.codRestrict_apply,
        Submodule.subtype_apply, LinearMap.prod_apply, Function.prod, eigenspaceTensorIncl,
        LinearMap.coprod_apply, LinearMap.id_coe, id_eq]
      rw [eigenspaceTensorIncl_proj hf hg hμ, hz, smul_smul, hμ, one_smul, ← two_smul k,
        invOf_smul_smul])
    (by
      apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intro x y <;>
        simp [eigenspaceTensorIncl, hμ])

/-- The forward map of {name}`Module.End.eigenspaceTensorMapEquiv` applies the tensor products of
the eigenspace projections $`\frac{1}{2} (1 + f)`, $`\frac{1}{2} (1 + \mu g)` and
$`\frac{1}{2} (1 - f)`, $`\frac{1}{2} (1 - \mu g)`. -/
@[simp]
theorem eigenspaceTensorMapEquiv_apply (hf : Function.Involutive f) (hg : Function.Involutive g)
    {μ : k} (hμ : μ * μ = 1) (z : eigenspace (map f g) μ) :
    eigenspaceTensorMapEquiv f g hf hg hμ z =
      (map (eigenProjOfInvolutive hf (one_mul 1)) (eigenProjOfInvolutive hg hμ) z,
        map (eigenProjOfInvolutive hf ((neg_mul_neg (1 : k) 1).trans (one_mul 1)))
          (eigenProjOfInvolutive hg ((neg_mul_neg μ μ).trans hμ)) z) :=
  (rfl)

/-- The inverse of {name}`Module.End.eigenspaceTensorMapEquiv` adds the two tensor products of the
eigenspace inclusions. -/
@[simp]
theorem coe_eigenspaceTensorMapEquiv_symm_apply (hf : Function.Involutive f)
    (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1)
    (p : (f.eigenspace 1 ⊗[k] g.eigenspace μ) × (f.eigenspace (-1) ⊗[k] g.eigenspace (-μ))) :
    ((eigenspaceTensorMapEquiv f g hf hg hμ).symm p : X ⊗[k] Y) =
      map (f.eigenspace 1).subtype (g.eigenspace μ).subtype p.1 +
        map (f.eigenspace (-1)).subtype (g.eigenspace (-μ)).subtype p.2 :=
  (rfl)

end Module.End
