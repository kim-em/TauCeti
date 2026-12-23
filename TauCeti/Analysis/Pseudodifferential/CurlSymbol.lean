/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.CrossProduct
public import TauCeti.Analysis.Pseudodifferential.DeRham.Symbol
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal symbol of the curl

Let $`E` be an oriented three-dimensional real inner product space, the frequency (cotangent) space
of an oriented Riemannian three-manifold at a point. On one-forms the curl is
$`\operatorname{curl} = \star d`, the exterior derivative $`d : \Omega^1 \to \Omega^2` followed by
the Hodge star $`\star : \Omega^2 \to \Omega^1`; identifying one-forms with vector fields by the
metric, it is the classical curl of a vector field. In the Fourier convention
$`\sigma(\partial_j) = i \xi_j` its principal symbol is

$`\sigma(\operatorname{curl})(x, \xi) = i \star(\xi \wedge \cdot) : (\textstyle\bigwedge^1 E)_{\mathbb{C}} \to (\textstyle\bigwedge^1 E)_{\mathbb{C}}`

({forward}`TauCeti.HomogeneousSymbol.curl`), the complexification of $`i` times the cross product
$`v \mapsto \xi \times v`, characterized by
$`\langle \star(\xi \wedge v), w \rangle = \operatorname{vol}(\xi, v, w)`
({name}`Orientation.inner_hodgeStar_wedgeLeft_ιMulti`). It is the Hodge star applied to the de Rham
symbol $`\sigma(d) = i \varepsilon_{\xi}`
({forward}`TauCeti.HomogeneousSymbol.coefficient_curl_eq_comp_extDeriv`).

The cross product is skew-adjoint, so $`\sigma(\operatorname{curl})` is self-adjoint: the curl is
formally self-adjoint ({forward}`TauCeti.HomogeneousSymbol.adjoint_curl`). Write
$`\sigma(\operatorname{grad}) = \sigma(d) = i \xi` on functions and
$`\sigma(d^*) = \sigma(\operatorname{grad})^\dagger = -i \langle \xi, \cdot \rangle` for the symbol
of the codifferential $`d^* = -\operatorname{div}` on one-forms. Then

* $`\operatorname{curl} \circ \operatorname{grad} = 0` and $`d^* \circ \operatorname{curl} = 0`
  (that is, $`\operatorname{div} \circ \operatorname{curl} = 0`) on symbols
  ({forward}`TauCeti.HomogeneousSymbol.curl_comp_extDeriv_zero`,
  {forward}`TauCeti.HomogeneousSymbol.adjoint_extDeriv_zero_comp_curl`);
* $`\sigma(\operatorname{curl})^2 + \sigma(\operatorname{grad}) \sigma(d^*) = \|\xi\|^2 \operatorname{Id}`,
  the symbol of the identity
  $`\operatorname{curl} \operatorname{curl} + \operatorname{grad} d^* = \operatorname{curl} \operatorname{curl} - \operatorname{grad} \operatorname{div} = -\Delta`
  on vector fields of $`\mathbb{R}^3`
  ({forward}`TauCeti.HomogeneousSymbol.curl_comp_curl_add_extDeriv_zero_comp_adjoint`). It is the
  Laplacian of the de Rham symbol complex on one-forms, rewritten with $`\star` and
  $`\sigma(\operatorname{curl})^\dagger = \sigma(\operatorname{curl})`. Equivalently, the Laplacians
  of the symbol sequences $`\sigma(\operatorname{grad}), \sigma(\operatorname{curl})` and
  $`\sigma(\operatorname{curl}), \sigma(d^*)` are both $`\|\xi\|^2 \operatorname{Id}`
  ({forward}`TauCeti.HomogeneousSymbol.hodgeLaplacian_extDeriv_zero_curl`,
  {forward}`TauCeti.HomogeneousSymbol.hodgeLaplacian_curl_adjoint_extDeriv_zero`).

Consequently the symbol sequence of the complex $`\operatorname{grad}`,
{forward (full := TauCeti.HomogeneousSymbol.curl)}`curl`, $`d^*`,

$`0 \to \mathbb{C} \to (\textstyle\bigwedge^1 E)_{\mathbb{C}} \to (\textstyle\bigwedge^1 E)_{\mathbb{C}} \to \mathbb{C} \to 0`,

is exact at both middle terms at every nonzero covector
({forward}`TauCeti.HomogeneousSymbol.exact_extDeriv_zero_curl`,
{forward}`TauCeti.HomogeneousSymbol.exact_curl_adjoint_extDeriv_zero`). In particular the kernel of
$`\sigma(\operatorname{curl})(x, \xi)` is the line $`\mathbb{C} \xi` of gradient symbols, so *the
curl is not elliptic* ({forward}`TauCeti.HomogeneousSymbol.not_isElliptic_curl`). Reversing the
orientation negates the curl ({forward}`TauCeti.HomogeneousSymbol.curl_neg_orientation`).

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (symbol sequences of elliptic complexes).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1 (the Hodge star).
-/

public section

noncomputable section

open Module

namespace TauCeti

namespace HomogeneousSymbol

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 3)]
  (o : Orientation ℝ E (Fin 3))

/-- *The principal symbol of the curl* $`\star d` on one-forms of an oriented three-dimensional
space, in the Fourier convention $`\sigma(\partial_j) = i \xi_j`: at every position and every
covector $`\xi`, the complexification of $`i \star(\xi \wedge \cdot)`, that is of $`i` times the
cross product $`v \mapsto \xi \times v`. It is homogeneous of degree $`1`. -/
def curl :
    HomogeneousSymbol X E (WithLp 2 (Complexification (⋀[ℝ]^1 E)))
      (WithLp 2 (Complexification (⋀[ℝ]^1 E))) 1 :=
  ofLinear X <| Complex.I • ((ContinuousLinearMap.complexifyL2ₗᵢ _ _).toContinuousLinearMap ∘L
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
        LinearMap.llcomp ℝ (⋀[ℝ]^1 E) (⋀[ℝ]^(1 + 1) E) (⋀[ℝ]^1 E)
          (o.hodgeStar (k := 1 + 1) (l := 1) (Fact.out : finrank ℝ E = 3).symm).toLinearMap ∘ₗ
          ExteriorAlgebra.wedgeLeftₗ ℝ E 1))

variable {X E}

/-- The value of the curl symbol at $`(x, \xi)` is the complexification of
$`i \star(\xi \wedge \cdot)`. -/
@[simp]
theorem coefficient_curl (p : X × E) :
    (curl X E o).coefficient p =
      Complex.I •
        ((o.hodgeStar (k := 1 + 1) (l := 1) (Fact.out : finrank ℝ E = 3).symm).toLinearMap ∘ₗ
          ExteriorAlgebra.wedgeLeft p.2 1).toContinuousLinearMap.complexifyL2 := by
  simp [curl, LinearMap.llcomp_apply']

/-- The curl symbol is the Hodge star
$`\star : (\textstyle\bigwedge^2 E)_{\mathbb{C}} \to (\textstyle\bigwedge^1 E)_{\mathbb{C}}` applied
to the de Rham symbol $`\sigma(d) = i \varepsilon_{\xi}` on one-forms. -/
theorem coefficient_curl_eq_comp_extDeriv (p : X × E) :
    (curl X E o).coefficient p =
      ContinuousLinearMap.complexifyL2 (LinearMap.toContinuousLinearMap
        (o.hodgeStar (k := 1 + 1) (l := 1) (Fact.out : finrank ℝ E = 3).symm).toLinearMap) ∘L
          (extDeriv X E 1).coefficient p := by
  rw [coefficient_curl, coefficient_extDeriv, ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.complexifyL2_comp]
  -- `toContinuousLinearMap (⋆ ∘ₗ ε_ξ) = toContinuousLinearMap ⋆ ∘L toContinuousLinearMap ε_ξ`,
  -- compared as linear maps
  refine congrArg (Complex.I • ·) (congrArg _ (ContinuousLinearMap.coe_injective ?_))
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap]

/-- *The curl is formally self-adjoint*: the cross product $`\xi \times \cdot` is skew-adjoint, so
$`\sigma(\operatorname{curl})^\dagger = \sigma(\operatorname{curl})`. -/
@[simp]
theorem adjoint_curl : (curl X E o).adjoint = curl X E o := by
  ext1
  funext p
  set C := (LinearMap.toContinuousLinearMap
    ((o.hodgeStar (k := 1 + 1) (l := 1) (Fact.out : finrank ℝ E = 3).symm).toLinearMap ∘ₗ
      ExteriorAlgebra.wedgeLeft p.2 1)).complexifyL2
  rw [coefficient_adjoint, coefficient_curl, ContinuousLinearMap.adjoint.map_smulₛₗ,
    ContinuousLinearMap.adjoint_complexifyL2, ← LinearMap.adjoint_toContinuousLinearMap,
    o.adjoint_hodgeStar_comp_wedgeLeft, pow_one, map_smul, ContinuousLinearMap.complexifyL2_smul,
    Complex.conj_I]
  -- The scalar actions on these operator spaces are reached through the submodule instances of
  -- `⋀¹ E`, which `rw` does not unfold, so the sign lemmas are used through typed terms.
  rw [(neg_one_smul ℝ C : (-1 : ℝ) • C = -C)]
  exact neg_smul_neg _ _

/-- *$`\operatorname{curl} \circ \operatorname{grad} = 0`* on symbols, since
$`\star(\xi \wedge \xi \wedge \cdot) = 0`. -/
@[simp]
theorem curl_comp_extDeriv_zero : (curl X E o).comp (extDeriv X E 0) = 0 := by
  ext1
  funext p
  have h : (extDeriv X E 1).coefficient p ∘L (extDeriv X E 0).coefficient p = 0 :=
    coefficient_comp_coefficient_eq_zero (extDeriv_comp_extDeriv 0) p
  rw [coefficient_comp, coefficient_curl_eq_comp_extDeriv, ContinuousLinearMap.comp_assoc, h,
    ContinuousLinearMap.comp_zero, coefficient_zero, Pi.zero_apply]

/-- *$`\operatorname{div} \circ \operatorname{curl} = 0`* on symbols:
$`\sigma(d^*) \sigma(\operatorname{curl}) = 0`, where
$`\sigma(d^*) = \sigma(\operatorname{grad})^\dagger` is the symbol of the codifferential
$`d^* = -\operatorname{div}` on one-forms. -/
@[simp]
theorem adjoint_extDeriv_zero_comp_curl : (extDeriv X E 0).adjoint.comp (curl X E o) = 0 := by
  ext1
  funext p
  have h := congrArg ContinuousLinearMap.adjoint
    (coefficient_comp_coefficient_eq_zero (curl_comp_extDeriv_zero o) p)
  have hc : ContinuousLinearMap.adjoint ((curl X E o).coefficient p) = (curl X E o).coefficient p :=
    by rw [← coefficient_adjoint, adjoint_curl]
  rw [ContinuousLinearMap.adjoint_comp, map_zero, hc] at h
  rw [coefficient_comp, coefficient_adjoint, h, coefficient_zero, Pi.zero_apply]

/-- *The symbol of
$`\operatorname{curl} \operatorname{curl} + \operatorname{grad} d^*`
$`= \operatorname{curl} \operatorname{curl} - \operatorname{grad} \operatorname{div} = -\Delta`*:
$`\sigma(\operatorname{curl})^2 + \sigma(\operatorname{grad}) \sigma(d^*) = \|\xi\|^2 \operatorname{Id}`
on complex one-forms, where $`\sigma(d^*) = \sigma(\operatorname{grad})^\dagger` is the symbol of
the codifferential $`d^* = -\operatorname{div}`. -/
theorem coefficient_curl_comp_curl_add_extDeriv_zero_comp_adjoint (p : X × E) :
    ((curl X E o).comp (curl X E o)).coefficient p +
        ((extDeriv X E 0).comp (extDeriv X E 0).adjoint).coefficient p =
      (‖p.2‖ ^ 2 : ℝ) • ContinuousLinearMap.id ℂ _ := by
  -- With `σ(curl) = ⋆ σ(d)`, `σ(curl)† = σ(curl)` and `⋆† ⋆ = 1`, this is the Laplacian
  -- `σ(d) σ(d)† + σ(d)† σ(d)` of the de Rham symbol complex on one-forms.
  have h := coefficient_hodgeLaplacian_extDeriv (X := X) (E := E) 0 p
  rw [coefficient_hodgeLaplacian, ContinuousLinearMap.hodgeLaplacian_def] at h
  rw [coefficient_comp, coefficient_comp]
  nth_rw 1 [← adjoint_curl o]
  rw [coefficient_adjoint, coefficient_curl_eq_comp_extDeriv, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_assoc]
  set S := ContinuousLinearMap.complexifyL2 (LinearMap.toContinuousLinearMap
    (o.hodgeStar (k := 1 + 1) (l := 1) (Fact.out : finrank ℝ E = 3).symm).toLinearMap)
  -- `⋆` is an isometry, so `⋆† ⋆ = 1`
  have hS : ContinuousLinearMap.adjoint S ∘L S = ContinuousLinearMap.id ℂ _ := by
    rw [ContinuousLinearMap.adjoint_complexifyL2, ← ContinuousLinearMap.complexifyL2_comp,
      ← ContinuousLinearMap.complexifyL2_id, ← ContinuousLinearMap.one_def,
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (o.norm_hodgeStar _)]
  rw [← ContinuousLinearMap.comp_assoc _ S, hS, ContinuousLinearMap.id_comp, add_comm,
    coefficient_adjoint]
  exact h

/-- *The symbol of
$`\operatorname{curl} \operatorname{curl} + \operatorname{grad} d^*`
$`= \operatorname{curl} \operatorname{curl} - \operatorname{grad} \operatorname{div} = -\Delta`*:
$`\sigma(\operatorname{curl})^2 + \sigma(\operatorname{grad}) \sigma(d^*)` is the symbol
$`\|\xi\|^2 \operatorname{Id}` of degree $`2`. -/
theorem curl_comp_curl_add_extDeriv_zero_comp_adjoint :
    (curl X E o).comp (curl X E o) + (extDeriv X E 0).comp (extDeriv X E 0).adjoint =
      normRpow X E _ (1 + 1) :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_add, Pi.add_apply,
      coefficient_curl_comp_curl_add_extDeriv_zero_comp_adjoint,
      coefficient_normRpow_of_ne_zero _ _ _ hξ, one_add_one_eq_two, Real.rpow_two]

/-- The Laplacian
$`\sigma(\operatorname{curl}) \sigma(\operatorname{curl})^\dagger + \sigma(d^*)^\dagger \sigma(d^*)`
of the symbol sequence $`\sigma(\operatorname{curl})`, $`\sigma(d^*)` is the symbol
$`\|\xi\|^2 \operatorname{Id}` of degree $`2`. -/
theorem hodgeLaplacian_curl_adjoint_extDeriv_zero :
    (curl X E o).hodgeLaplacian (extDeriv X E 0).adjoint = normRpow X E _ (2 * 1) :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_hodgeLaplacian, ContinuousLinearMap.hodgeLaplacian_def, ← coefficient_adjoint,
      ← coefficient_adjoint, adjoint_curl, adjoint_adjoint, ← coefficient_comp, ← coefficient_comp,
      coefficient_curl_comp_curl_add_extDeriv_zero_comp_adjoint,
      coefficient_normRpow_of_ne_zero _ _ _ hξ, mul_one, Real.rpow_two]

/-- The Laplacian
$`\sigma(\operatorname{grad}) \sigma(\operatorname{grad})^\dagger + \sigma(\operatorname{curl})^\dagger \sigma(\operatorname{curl})`
of the symbol sequence $`\sigma(\operatorname{grad})`, $`\sigma(\operatorname{curl})` is the symbol
$`\|\xi\|^2 \operatorname{Id}` of degree $`2`. -/
theorem hodgeLaplacian_extDeriv_zero_curl :
    (extDeriv X E 0).hodgeLaplacian (curl X E o) = normRpow X E _ (2 * 1) := by
  have h := hodgeLaplacian_adjoint_adjoint (curl X E o) (extDeriv X E 0).adjoint
  rw [adjoint_curl, adjoint_adjoint] at h
  rw [h, hodgeLaplacian_curl_adjoint_extDeriv_zero]

/-- *Exactness at the first one-forms*: at a nonzero covector {lean}`ξ`, the kernel of
$`\sigma(\operatorname{curl})` is the image $`\mathbb{C} \xi` of $`\sigma(\operatorname{grad})`. -/
theorem exact_extDeriv_zero_curl {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    Function.Exact ((extDeriv X E 0).coefficient (x, ξ)) ((curl X E o).coefficient (x, ξ)) :=
  exact_of_isElliptic_hodgeLaplacian _ _ (curl_comp_extDeriv_zero o)
    (by rw [hodgeLaplacian_extDeriv_zero_curl]; exact isElliptic_normRpow X E _ _) hξ

/-- *Exactness at the second one-forms*: at a nonzero covector {lean}`ξ`, the kernel of
$`\sigma(d^*) = \sigma(\operatorname{grad})^\dagger` is the image of $`\sigma(\operatorname{curl})`.
-/
theorem exact_curl_adjoint_extDeriv_zero {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    Function.Exact ((curl X E o).coefficient (x, ξ))
      ((extDeriv X E 0).adjoint.coefficient (x, ξ)) :=
  exact_of_isElliptic_hodgeLaplacian _ _ (adjoint_extDeriv_zero_comp_curl o)
    (by rw [hodgeLaplacian_curl_adjoint_extDeriv_zero]; exact isElliptic_normRpow X E _ _) hξ

/-- *The curl is not elliptic*: at every nonzero covector $`\xi`,
$`\sigma(\operatorname{curl})(\xi)` kills the gradient symbol
$`\sigma(\operatorname{grad})(\xi) w = i \xi w`, which is nonzero for $`w \ne 0`. -/
theorem not_isElliptic_curl [Nonempty X] : ¬ (curl X E o).IsElliptic := by
  intro h
  have h3 : finrank ℝ E = 3 := Fact.out
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  have : Nontrivial (WithLp 2 (Complexification (⋀[ℝ]^0 E))) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by simp [WithLp.finrank_complexification])
  obtain ⟨w, hw⟩ := exists_ne (0 : WithLp 2 (Complexification (⋀[ℝ]^0 E)))
  set x := Classical.arbitrary X
  have h0 : (curl X E o).coefficient (x, ξ) ((extDeriv X E 0).coefficient (x, ξ) w) = 0 :=
    (exact_extDeriv_zero_curl o hξ _).2 ⟨w, rfl⟩
  have h1 : (extDeriv X E 0).coefficient (x, ξ) w = 0 :=
    (isElliptic_iff.1 h x ξ hξ).injective (h0.trans (map_zero _).symm)
  exact hw (injective_extDeriv_zero hξ (h1.trans (map_zero _).symm))

/-- Reversing the orientation negates the curl. -/
@[simp]
theorem curl_neg_orientation : curl X E (-o) = -curl X E o := by
  have hk : 1 + 1 + 1 = finrank ℝ E := (Fact.out : finrank ℝ E = 3).symm
  have h : ((-o).hodgeStar hk).toLinearMap = (-1 : ℝ) • (o.hodgeStar hk).toLinearMap :=
    LinearMap.ext fun x ↦ by simp
  ext1
  funext p
  set C := (LinearMap.toContinuousLinearMap
    ((o.hodgeStar hk).toLinearMap ∘ₗ ExteriorAlgebra.wedgeLeft p.2 1)).complexifyL2
  rw [coefficient_neg, Pi.neg_apply, coefficient_curl, coefficient_curl, h, LinearMap.smul_comp,
    map_smul, ContinuousLinearMap.complexifyL2_smul, smul_comm]
  -- The scalar actions on these operator spaces are reached through the submodule instances of
  -- `⋀¹ E`, which `rw` does not unfold, so the sign lemma is used through a typed term.
  exact neg_one_smul ℝ (Complex.I • C)

end HomogeneousSymbol

end TauCeti
