/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Analysis.Normed.Module.Alternating.Alternatization
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedges of several forms paired by a multilinear map

Let $`f` be a continuous multilinear map $`V_1 \times \cdots \times V_k \to W`, and let $`\varphi_i`
be a continuous alternating form of degree $`n_i` with values in $`V_i`. Their wedge along $`f` is
the form $`f(\varphi_1 \land \cdots \land \varphi_k)` of degree $`n_1 + \cdots + n_k` with values in
$`W`, given by

$`f(\varphi_1 \land \cdots \land \varphi_k)(v) = (n_1! \cdots n_k!)^{-1} \sum_\sigma \operatorname{sign}(\sigma) \cdot f(\varphi_1(v_\sigma|\mathrm{block}_1), \ldots, \varphi_k(v_\sigma|\mathrm{block}_k))`,

the sum running over all permutations $`\sigma` of the $`n_1 + \cdots + n_k` arguments, where block
$`i` consists of the $`n_i` consecutive arguments after the first $`n_1 + \cdots + n_{i-1}`. This
extends the determinant normalization of {name}`ContinuousAlternatingMap.pairedWedge`, the wedge of
two forms paired by a bilinear map, to $`k` forms: for $`k = 2` and $`f(x_0, x_1) = \mu x_0 x_1` it
is that paired wedge ({forward}`ContinuousMultilinearMap.multilinearWedge_apply_eq_pairedWedge`).

For $`f` an $`\operatorname{Ad}`-invariant symmetric multilinear form on a Lie algebra
$`\mathfrak{g}` and $`\mathfrak{g}`-valued curvature two-forms $`F_i`, this is the characteristic
form $`f(F_1 \land \cdots \land F_k)` of Chern–Weil theory; the forms of mixed degree, such as
$`f(A \land F \land \cdots \land F)` with a one-form $`A`, appear in its transgression
(Chern–Simons) forms. The construction here is pointwise linear algebra.

The wedge is bundled as a continuous multilinear map in the family of forms
({forward}`ContinuousMultilinearMap.multilinearWedge`), of operator norm at most the multinomial
coefficient $`(n_1 + \cdots + n_k)! / (n_1! \cdots n_k!)` times $`\|f\|`. It is natural in each
variable: it commutes with pullback of the forms along a continuous linear map, with postcomposition
of $`f` by a continuous linear map, and moving continuous linear maps $`L_i` applied to the values
of the forms onto the arguments of $`f`. So if $`f` is invariant under linear maps $`L_i` of its
arguments, as an $`\operatorname{Ad}`-invariant form is under the adjoint action, the wedge along
$`f` does not change when each $`\varphi_i` is replaced by $`L_i \circ \varphi_i`.

## Main definitions

* {forward}`ContinuousMultilinearMap.multilinearWedge` $`f`: the wedge
  $`f(\varphi_1 \land \cdots \land \varphi_k)` along $`f` of forms of degrees
  {forward_lean (ns := ContinuousMultilinearMap)}`(n : Fin k → ℕ)`, as a continuous multilinear map
  in $`(\varphi_1, \ldots, \varphi_k)`.

## Main results

* {forward}`ContinuousMultilinearMap.multilinearWedge_apply`: the signed permutation sum formula.
* {forward}`ContinuousMultilinearMap.multilinearWedge_apply_eq_pairedWedge`: for two forms, the
  wedge along $`f` is the paired wedge along the bilinear map $`\mu` with
  $`f(x_0, x_1) = \mu x_0 x_1`.
* {forward}`ContinuousMultilinearMap.norm_multilinearWedge_le`,
  {forward}`ContinuousMultilinearMap.norm_multilinearWedge_apply_le`: the multinomial norm bound.
* {forward}`ContinuousMultilinearMap.multilinearWedge_compContinuousAlternatingMap`: values of the
  forms transformed by continuous linear maps $`L_i` are the forms paired by
  $`f \circ (L_1, \ldots, L_k)`.
* {forward}`ContinuousMultilinearMap.multilinearWedge_compContinuousMultilinearMap`: postcomposing
  $`f` by a continuous linear map postcomposes the wedge.
* {forward}`ContinuousMultilinearMap.compContinuousLinearMap_multilinearWedge`: the wedge commutes
  with pullback along a continuous linear map.
* {forward}`ContinuousMultilinearMap.add_multilinearWedge`,
  {forward}`ContinuousMultilinearMap.smul_multilinearWedge`,
  {forward}`ContinuousMultilinearMap.zero_multilinearWedge`,
  {forward}`ContinuousMultilinearMap.neg_multilinearWedge`,
  {forward}`ContinuousMultilinearMap.sub_multilinearWedge`: linearity in the multilinear map.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (the wedge product in the determinant normalization).
* Johan L. Dupont, _Fibre Bundles and Chern–Weil Theory_, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (characteristic forms $`f(F \land \cdots \land F)` of a curvature
  form).
-/

public section

noncomputable section

open Finset

namespace ContinuousMultilinearMap

variable {k : ℕ} {E E' W W' : Type*} {V V' : Fin k → Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
  [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, SeminormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] [SeminormedAddCommGroup W'] [NormedSpace ℝ W']
  {n : Fin k → ℕ}

/-- The unalternated product
$`v \mapsto f(\varphi_1(v|\mathrm{block}_1), \ldots, \varphi_k(v|\mathrm{block}_k))`, multilinear
both in the family of forms and in the vectors. -/
private def wedgeTerm (f : ContinuousMultilinearMap ℝ V W) (n : Fin k → ℕ) :
    (Π i, E [⋀^Fin (n i)]→L[ℝ] V i) →ₘₗ[ℝ] (Fin (∑ i, n i) → E) →ₘₗ[ℝ] W where
  toFun φ := (f.toMultilinearMap.compMultilinearMap fun i ↦
    (φ i).toMultilinearMap).domDomCongr finSigmaFinEquiv
  map_update_add' φ i a b := by
    ext v
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
      add_apply, coe_coe, ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
    generalize Sigma.curry (γ := fun _ _ ↦ E) (fun j ↦ v (finSigmaFinEquiv j)) = w
    simp only [Function.apply_update (fun i' (ψ : E [⋀^Fin (n i')]→L[ℝ] V i') ↦ ψ (w i')),
      _root_.add_apply, f.map_update_add]
  map_update_smul' φ i c a := by
    ext v
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
      smul_apply, coe_coe, ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
    generalize Sigma.curry (γ := fun _ _ ↦ E) (fun j ↦ v (finSigmaFinEquiv j)) = w
    simp only [Function.apply_update (fun i' (ψ : E [⋀^Fin (n i')]→L[ℝ] V i') ↦ ψ (w i')),
      _root_.smul_apply, f.map_update_smul, RingHom.id_apply]

private theorem wedgeTerm_apply_apply (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    wedgeTerm f n φ v = f fun i ↦ φ i fun j ↦ v (finSigmaFinEquiv ⟨i, j⟩) := (rfl)

/-- The unalternated product is bounded by $`\|f\| \prod \|\varphi_i\| \prod \|v_m\|`. -/
private theorem norm_wedgeTerm_apply_apply_le (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    ‖wedgeTerm f n φ v‖ ≤ (‖f‖ * ∏ i, ‖φ i‖) * ∏ m, ‖v m‖ := by
  rw [wedgeTerm_apply_apply]
  calc
    _ ≤ ‖f‖ * ∏ i, ‖φ i fun j ↦ v (finSigmaFinEquiv ⟨i, j⟩)‖ := f.le_opNorm _
    _ ≤ ‖f‖ * ∏ i, (‖φ i‖ * ∏ j, ‖v (finSigmaFinEquiv ⟨i, j⟩)‖) := by
      gcongr with i
      exact (φ i).le_opNorm _
    _ = _ := by
      rw [prod_mul_distrib, mul_assoc, ← Fintype.prod_sigma
        (fun x ↦ ‖v (finSigmaFinEquiv x)‖), Equiv.prod_comp finSigmaFinEquiv (fun m ↦ ‖v m‖)]

/-- The unalternated product as a continuous multilinear map of continuous multilinear maps. -/
private def wedgeTermL (f : ContinuousMultilinearMap ℝ V W) (n : Fin k → ℕ) :
    ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i)
      (ContinuousMultilinearMap ℝ (fun _ : Fin (∑ i, n i) ↦ E) W) :=
  MultilinearMap.mkContinuousMultilinear (wedgeTerm f n) ‖f‖ (norm_wedgeTerm_apply_apply_le f)

private theorem wedgeTermL_apply_apply (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    wedgeTermL f n φ v = f fun i ↦ φ i fun j ↦ v (finSigmaFinEquiv ⟨i, j⟩) := (rfl)

private theorem norm_wedgeTermL_le (f : ContinuousMultilinearMap ℝ V W) :
    ‖(wedgeTermL f n : ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i) _)‖ ≤
      ‖f‖ :=
  (MultilinearMap.mkContinuousMultilinear_norm_le' _ _ _).trans_eq (max_eq_left (norm_nonneg f))

/-- *The wedge along a multilinear map.* For a continuous multilinear map
$`f : V_1 \times \cdots \times V_k \to W` and degrees {lean}`n : Fin k → ℕ`, this is the continuous
multilinear map sending a family of continuous alternating forms $`\varphi_i` of degree $`n_i` with
values in $`V_i` to the form $`f(\varphi_1 \land \cdots \land \varphi_k)` of degree
$`n_1 + \cdots + n_k` with values in {lean}`W`: the signed sum over permutations of the arguments of
$`f(\varphi_1(\mathrm{block}_1), \ldots, \varphi_k(\mathrm{block}_k))`, divided by
$`n_1! \cdots n_k!` ({forward}`ContinuousMultilinearMap.multilinearWedge_apply`). -/
def multilinearWedge (f : ContinuousMultilinearMap ℝ V W) :
    ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i)
      (E [⋀^Fin (∑ i, n i)]→L[ℝ] W) :=
  ((∏ i, ((n i).factorial : ℝ))⁻¹ • alternatizationL).compContinuousMultilinearMap
    (wedgeTermL f n)

/-- The wedge along {lean}`f` is the signed sum over permutations of the arguments of {lean}`f`
applied to the forms on consecutive blocks of arguments, divided by the product of the factorials of
the degrees. -/
theorem multilinearWedge_apply (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    f.multilinearWedge φ v = (∏ i, ((n i).factorial : ℝ))⁻¹ •
      ∑ σ : Equiv.Perm (Fin (∑ i, n i)), Equiv.Perm.sign σ •
        f fun i ↦ φ i fun j ↦ v (σ (finSigmaFinEquiv ⟨i, j⟩)) := by
  simp only [multilinearWedge, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, _root_.smul_apply, alternatizationL_apply,
    wedgeTermL_apply_apply]

/-- For two forms, the wedge along {lean}`f` is {name}`ContinuousAlternatingMap.pairedWedge` along a
bilinear map {lean}`μ` with $`f(x_0, x_1) = \mu x_0 x_1`, after identifying the degree $`n_0 + n_1`
with {lean}`∑ i, n i`. -/
theorem multilinearWedge_apply_eq_pairedWedge {V : Fin 2 → Type*}
    [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] {n : Fin 2 → ℕ}
    (f : ContinuousMultilinearMap ℝ V W) (μ : V 0 →L[ℝ] V 1 →L[ℝ] W)
    (hf : ∀ x, f x = μ (x 0) (x 1)) (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i)
    (v : Fin (∑ i, n i) → E) :
    f.multilinearWedge φ v = ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (φ 0) (φ 1)
      (v ∘ Fin.cast (Fin.sum_univ_two n).symm) := by
  rw [multilinearWedge_apply, ContinuousAlternatingMap.pairedWedge_apply, Fin.prod_univ_two]
  congr 1
  refine Fintype.sum_equiv (Equiv.permCongr (finCongr (Fin.sum_univ_two n))) _ _ fun σ ↦ ?_
  have h₀ (j : Fin (n 0)) : finSigmaFinEquiv ⟨0, j⟩ =
      Fin.cast (Fin.sum_univ_two n).symm (Fin.castAdd (n 1) j) := by
    ext; simp [finSigmaFinEquiv_apply]
  have h₁ (j : Fin (n 1)) : finSigmaFinEquiv ⟨1, j⟩ =
      Fin.cast (Fin.sum_univ_two n).symm (Fin.natAdd (n 0) j) := by
    ext; simp [finSigmaFinEquiv_apply]
  rw [Equiv.Perm.sign_permCongr, hf]
  simp [Equiv.permCongr_apply, h₀, h₁]

/-- *Norm bound for the wedge along a multilinear map*: its operator norm is at most the
multinomial coefficient $`(n_1 + \cdots + n_k)! / (n_1! \cdots n_k!)` times $`\|f\|`. -/
theorem norm_multilinearWedge_le (f : ContinuousMultilinearMap ℝ V W) :
    ‖multilinearWedge (E := E) (n := n) f‖ ≤ Nat.multinomial univ n * ‖f‖ := by
  have hfac : (0 : ℝ) < ∏ i, ((n i).factorial : ℝ) := by positivity
  have hmul : (∏ i, ((n i).factorial : ℝ)) * Nat.multinomial univ n =
      (Fintype.card (Fin (∑ i, n i))).factorial := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.multinomial_spec univ n
  calc
    _ ≤ ‖(∏ i, ((n i).factorial : ℝ))⁻¹ • (alternatizationL :
          ContinuousMultilinearMap ℝ (fun _ : Fin (∑ i, n i) ↦ E) W →L[ℝ]
            E [⋀^Fin (∑ i, n i)]→L[ℝ] W)‖ *
        ‖(wedgeTermL f n : ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i) _)‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ((∏ i, ((n i).factorial : ℝ))⁻¹ * (Fintype.card (Fin (∑ i, n i))).factorial) * ‖f‖ := by
      gcongr
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        rw [_root_.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hfac.le,
          mul_assoc, alternatizationL_eq_alternatization]
        exact mul_le_mul_of_nonneg_left (norm_alternatization_le x) (by positivity)
      · exact norm_wedgeTermL_le f
    _ = _ := by
      rw [← hmul, inv_mul_cancel_left₀ hfac.ne']

/-- *Norm bound for the wedge along a multilinear map*:
$`\|f(\varphi_1 \land \cdots \land \varphi_k)\| \le (n_1 + \cdots + n_k)! / (n_1! \cdots n_k!) \|f\| \|\varphi_1\| \cdots \|\varphi_k\|`.
-/
theorem norm_multilinearWedge_apply_le (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    ‖f.multilinearWedge φ‖ ≤ Nat.multinomial univ n * ‖f‖ * ∏ i, ‖φ i‖ :=
  ((multilinearWedge (E := E) (n := n) f).le_opNorm φ).trans <|
    mul_le_mul_of_nonneg_right (norm_multilinearWedge_le f) (by positivity)

/-- Continuous linear maps $`L_i` applied to the values of the forms move onto the arguments of
{lean}`f`:
$`f(L_1 \varphi_1 \land \cdots \land L_k \varphi_k) = (f \circ (L_1, \ldots, L_k))(\varphi_1 \land \cdots \land \varphi_k)`.
-/
theorem multilinearWedge_compContinuousAlternatingMap (f : ContinuousMultilinearMap ℝ V W)
    (L : ∀ i, V' i →L[ℝ] V i) (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V' i) :
    f.multilinearWedge (fun i ↦ (L i).compContinuousAlternatingMap (φ i)) =
      (f.compContinuousLinearMap L).multilinearWedge φ := by
  ext v
  simp [multilinearWedge_apply]

/-- Postcomposing {lean}`f` with a continuous linear map {lean}`g` postcomposes the wedge:
$`(g \circ f)(\varphi_1 \land \cdots \land \varphi_k) = g \circ f(\varphi_1 \land \cdots \land \varphi_k)`.
-/
@[simp]
theorem multilinearWedge_compContinuousMultilinearMap (g : W →L[ℝ] W')
    (f : ContinuousMultilinearMap ℝ V W) (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (g.compContinuousMultilinearMap f).multilinearWedge φ =
      g.compContinuousAlternatingMap (f.multilinearWedge φ) := by
  ext v
  simp [multilinearWedge_apply]

/-- The wedge along {lean}`f` commutes with pullback along a continuous linear map {lean}`ℓ`:
$`\ell^*(f(\varphi_1 \land \cdots \land \varphi_k)) = f(\ell^*\varphi_1 \land \cdots \land \ell^*\varphi_k)`.
-/
@[simp]
theorem compContinuousLinearMap_multilinearWedge (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (ℓ : E' →L[ℝ] E) :
    (f.multilinearWedge φ).compContinuousLinearMap ℓ =
      f.multilinearWedge fun i ↦ (φ i).compContinuousLinearMap ℓ := by
  ext v
  simp [multilinearWedge_apply, Function.comp_def]

/-- The wedge is additive in the multilinear map:
$`(f + f')(\varphi_1 \land \cdots \land \varphi_k)` is
$`f(\varphi_1 \land \cdots \land \varphi_k) + f'(\varphi_1 \land \cdots \land \varphi_k)`. -/
@[simp]
theorem add_multilinearWedge (f f' : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (f + f').multilinearWedge φ = f.multilinearWedge φ + f'.multilinearWedge φ := by
  ext v
  simp only [multilinearWedge_apply, add_apply, _root_.add_apply, smul_add, sum_add_distrib]

/-- The wedge is homogeneous in the multilinear map:
$`(c \cdot f)(\varphi_1 \land \cdots \land \varphi_k)` is
$`c \cdot f(\varphi_1 \land \cdots \land \varphi_k)`. -/
@[simp]
theorem smul_multilinearWedge (c : ℝ) (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (c • f).multilinearWedge φ = c • f.multilinearWedge φ := by
  ext v
  simp only [multilinearWedge_apply, smul_apply, _root_.smul_apply, smul_sum, smul_comm c]

/-- The wedge along the zero multilinear map vanishes. -/
@[simp]
theorem zero_multilinearWedge (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (0 : ContinuousMultilinearMap ℝ V W).multilinearWedge φ = 0 := by
  simpa using smul_multilinearWedge 0 (0 : ContinuousMultilinearMap ℝ V W) φ

/-- The wedge along $`-f` is the negative of the wedge along {lean}`f`. -/
@[simp]
theorem neg_multilinearWedge (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (-f).multilinearWedge φ = -f.multilinearWedge φ := by
  simpa using smul_multilinearWedge (-1) f φ

/-- The wedge is subtractive in the multilinear map:
$`(f - f')(\varphi_1 \land \cdots \land \varphi_k)` is
$`f(\varphi_1 \land \cdots \land \varphi_k) - f'(\varphi_1 \land \cdots \land \varphi_k)`. -/
@[simp]
theorem sub_multilinearWedge (f f' : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (f - f').multilinearWedge φ = f.multilinearWedge φ - f'.multilinearWedge φ := by
  rw [sub_eq_add_neg, add_multilinearWedge, neg_multilinearWedge, sub_eq_add_neg]

end ContinuousMultilinearMap
