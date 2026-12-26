/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Pi
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unimodular frames over the integral finite adeles

Let $`R` be a Dedekind domain with fraction field $`K` and $`\hat{O} = \prod_v \mathcal{O}_v` the
integral finite adeles. A _primitive_ $`\nu \times \beta` matrix over the finite adeles is one with
entries in {forward_lean}`Ô` and a left inverse with entries in {forward_lean}`Ô`. Every primitive
matrix is the block of the first columns of an element of $`\operatorname{GL}_{\nu}(\hat{O})`,
viewed in $`\operatorname{GL}_{\nu}(\mathbb{A}_f)` through
{name}`IsDedekindDomain.FiniteAdeleRing.integralGL`: the ring {forward_lean}`Ô` is isomorphic to the
product of the local rings $`\mathcal{O}_v`
({name}`IsDedekindDomain.FiniteAdeleRing.integralAdelesEquivPi`), and over a product of local rings
every unimodular frame completes to an invertible matrix
({name}`TauCeti.exists_smul_eq_of_mul_eq_one_pi`). The ring {forward_lean}`Ô` need not be semilocal,
so the semilocal {name}`TauCeti.exists_smul_eq_of_mul_eq_one` does not apply to it in general; the
product argument also covers infinitely many height-one primes of $`R`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.exists_submatrix_eq_of_mul_eq_one`: a primitive matrix
  is the block of the columns $`f (\beta)` of an element of $`\operatorname{GL}_{\nu}(\hat{O})`, for
  any injective $`f : \beta \to \nu`.
-/

public section
noncomputable section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ν β : Type*} [Fintype ν] [DecidableEq ν] [DecidableEq β]

/-- Over the integral finite adeles {forward_lean}`Ô`, every primitive matrix is the block of
columns of an invertible matrix: if {lean}`n` and {lean}`l` have integral entries and
$`l \cdot n = 1`, then for every injective $`f : \beta \to \nu` there is
$`g \in \operatorname{GL}_{\nu}(\hat{O})` whose columns $`f (\beta)`, in
$`\operatorname{GL}_{\nu}(\mathbb{A}_f)`, are those of {lean}`n`. -/
theorem exists_submatrix_eq_of_mul_eq_one {f : β → ν} (hf : Function.Injective f)
    {n : Matrix ν β (FiniteAdeleRing R K)} {l : Matrix β ν (FiniteAdeleRing R K)}
    (hn : ∀ i j, n i j ∈ integralAdeles R K) (hl : ∀ i j, l i j ∈ integralAdeles R K)
    (h : l * n = 1) :
    ∃ g : GL ν (integralAdeles R K),
      (integralGL K ν g : Matrix ν ν (FiniteAdeleRing R K)).submatrix id f = n := by
  have : Finite β := Finite.of_injective f hf
  set ψ := (integralAdelesEquivPi (R := R) K).symm
  -- Lift `n` and `l` to `Ô`, and then to the product of the local rings of integers.
  obtain ⟨n', rfl⟩ := Subalgebra.exists_map_algebraMap_eq hn
  obtain ⟨l', rfl⟩ := Subalgebra.exists_map_algebraMap_eq hl
  have h₀ : l' * n' = 1 := by
    refine Matrix.map_injective
      (FaithfulSMul.algebraMap_injective (integralAdeles R K) (FiniteAdeleRing R K)) ?_
    dsimp only
    rw [Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have h' : l'.map ψ.symm * n'.map ψ.symm = 1 := by
    rw [← Matrix.map_mul, h₀, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_mul_eq_one_pi
    (submatrix_one_mul_submatrix_one ⟨f, hf⟩) h'
  have hgf : (g : Matrix ν ν _).submatrix id f = n'.map ψ.symm := by
    have h1 := mul_submatrix_one (Equiv.refl ν) f g.val
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] at h1
    rw [← hg, GeneralLinearGroup.smul_def, Function.Embedding.coeFn_mk, h1]
  -- Push the invertible matrix into `GL_ν(Ô)` along the isomorphism.
  refine ⟨GeneralLinearGroup.map ψ.toRingHom g, Matrix.ext fun i j ↦ ?_⟩
  have hij := congrArg ψ (congrFun₂ hgf i j)
  rw [submatrix_apply, map_apply, RingEquiv.apply_symm_apply] at hij
  rw [submatrix_apply, integralGL_apply, map_apply, ← hij, id_eq,
    GeneralLinearGroup.map_apply, RingEquiv.coe_toRingHom, Subalgebra.algebraMap_apply]

end IsDedekindDomain.FiniteAdeleRing
