/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Multiplicity
import Mathlib.Topology.Homotopy.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov index of a pair of Lagrangian paths

Let $`\gamma` and $`\delta` be paths of unitary frames, framing the paths of Lagrangians
$`\Lambda t = \gamma t \mathbb{R}^n` and $`\Lambda' t = \delta t \mathbb{R}^n` of $`\mathbb{C}^n`.
The unitary matrix $`\delta t` is symplectic and maps $`\mathbb{R}^n` onto $`\Lambda' t`, so
$`(\delta t)^{-1}` moves the pair $`(\Lambda t, \Lambda' t)` to the pair
$`((\delta t)^{-1} \gamma t \mathbb{R}^n, \mathbb{R}^n)`. The *Maslov index of the pair*
({forward}`Matrix.UnitaryGroup.pairMaslovIndex`) is the index of the second pair, Souriau's index
{name}`Matrix.UnitaryGroup.maslovIndex` of the path of frames $`t \mapsto (\delta t)^{-1} \gamma t`
relative to $`\mathbb{R}^n`. This is how Robbin and Salamon reduce their index
$`\mu(\Lambda, \Lambda')` of a pair to the index relative to a fixed Lagrangian, by naturality; when
$`\Lambda' = \mathbb{R}^n` is constant it is the index of $`\Lambda` relative to $`\mathbb{R}^n`
({forward}`Matrix.UnitaryGroup.pairMaslovIndex_refl_one`).

It has the properties of the Robbin–Salamon index of pairs:

* it depends only on the two paths of Lagrangians, not on their frames
  ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_souriau_eq`);
* it is natural: moving both paths by the same path of unitary matrices does not change it
  ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_mul_mul`);
* it is invariant under homotopies of the two paths fixing their endpoints
  ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopic`);
* it is additive under catenation ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_trans`) and under
  direct sums ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_sum`), and changes sign under reversal
  ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_symm`);
* it is antisymmetric, $`\mu(\Lambda', \Lambda) = -\mu(\Lambda, \Lambda')`
  ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_swap`), so $`\mu(\Lambda, \Lambda) = 0`;
* it vanishes on pairs whose intersections $`\Lambda t \cap \Lambda' t` keep the same dimension, the
  zero axiom ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_zero_of_finrank_eq`), and so it is
  also invariant under homotopies whose endpoints move through pairs whose intersections keep the
  same dimension ({forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopy_of_finrank_eq`).

Two properties of the index of a single path go into these proofs. Its invariance under moving the
frames pointwise by real orthogonal matrices
({name}`Matrix.UnitaryGroup.maslovIndex_eq_of_apply_eq_mul`) makes the pair index independent of the
frames of $`\Lambda'`: other frames $`\delta t O t` of $`\Lambda' t` replace
$`(\delta t)^{-1} \gamma t` by $`(O t)^{-1} (\delta t)^{-1} \gamma t`. Inverting the frames negates
the index ({name}`Matrix.UnitaryGroup.maslovIndex_inv`), which gives the antisymmetry, since
$`(\gamma t)^{-1} \delta t` is the inverse of $`(\delta t)^{-1} \gamma t`.

## Main declarations

* {forward}`Matrix.UnitaryGroup.pairMaslovIndex`: the Maslov index of a pair of paths of Lagrangian
  frames.
* {forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_souriau_eq`: independence of the frames.
* {forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopic`: the homotopy axiom.
* {forward}`Matrix.UnitaryGroup.pairMaslovIndex_trans`,
  {forward}`Matrix.UnitaryGroup.pairMaslovIndex_sum`: the catenation and direct-sum axioms.
* {forward}`Matrix.UnitaryGroup.finrank_realImage_inv_mul_inf_realSubspace`: moving the second
  Lagrangian of a pair to $`\mathbb{R}^n` preserves the dimension of their intersection.
* {forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_zero_of_finrank_eq`: the zero axiom.
* {forward}`Matrix.UnitaryGroup.pairMaslovIndex_swap`: antisymmetry.
* {forward}`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_coe_eq_submatrix`: reindexing the coordinates
  of $`\mathbb{C}^n` along an equivalence does not change the index.

## References

* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827--844,
  Theorem 3.2 (the axioms of the Maslov index for pairs of Lagrangian paths).
* S. Cappell, R. Lee and E. Miller, _On the Maslov index_, Comm. Pure Appl. Math. *47* (1994),
  121--186, §1 (the index of a pair of Lagrangian paths through unitary frames).
-/

public section

open Module TauCeti
open scoped unitInterval

namespace Matrix.UnitaryGroup

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The index of a pair of paths -/

/-- The *Maslov index of a pair of paths of Lagrangian frames* {lean}`γ` and {lean}`δ`: the
Robbin–Salamon index $`\mu(\Lambda, \Lambda')` of the pair of paths of Lagrangians
$`\Lambda t = \gamma t \mathbb{R}^n` and $`\Lambda' t = \delta t \mathbb{R}^n`. It is Souriau's
index of the path of frames $`t \mapsto (\delta t)^{-1} \gamma t`, which frames the image of
$`\Lambda t` under the unitary, hence symplectic, matrix $`(\delta t)^{-1}` mapping $`\Lambda' t` to
$`\mathbb{R}^n`. -/
noncomputable def pairMaslovIndex {U V U' V' : unitaryGroup n ℂ} (γ : Path U V)
    (δ : Path U' V') : ℝ :=
  maslovIndex (δ.inv.mul γ)

/-- The pair index is Souriau's index of $`t \mapsto (\delta t)^{-1} \gamma t`. -/
theorem pairMaslovIndex_def {U V U' V' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V') :
    pairMaslovIndex γ δ = maslovIndex (δ.inv.mul γ) :=
  (rfl)

/-- The pair index is computed from any path of frames pointwise equal to
$`t \mapsto (\delta t)^{-1} \gamma t`. -/
theorem pairMaslovIndex_eq_maslovIndex {U V U' V' W W' : unitaryGroup n ℂ} (γ : Path U V)
    (δ : Path U' V') (ε : Path W W') (h : ∀ t, ε t = (δ t)⁻¹ * γ t) :
    pairMaslovIndex γ δ = maslovIndex ε :=
  (pairMaslovIndex_def γ δ).trans (maslovIndex_eq_of_souriau_eq _ _ fun t ↦ by simp [h t])

/-- *Independence of the frames.* The pair index depends only on the two paths of Lagrangians
$`t \mapsto \gamma t \mathbb{R}^n` and $`t \mapsto \delta t \mathbb{R}^n`, that is, on the Souriau
maps of the frames. -/
theorem pairMaslovIndex_eq_of_souriau_eq {U V U' V' X Y X' Y' : unitaryGroup n ℂ} {γ : Path U V}
    {δ : Path U' V'} {γ' : Path X Y} {δ' : Path X' Y'} (hγ : ∀ t, souriau (γ t) = souriau (γ' t))
    (hδ : ∀ t, souriau (δ t) = souriau (δ' t)) :
    pairMaslovIndex γ δ = pairMaslovIndex γ' δ' := by
  -- Changing the frames of `γ` does not change the Souriau maps of `t ↦ (δ' t)⁻¹ γ t`.
  have hγ' : maslovIndex (δ'.inv.mul γ) = maslovIndex (δ'.inv.mul γ') :=
    maslovIndex_eq_of_souriau_eq _ _ fun t ↦ Subtype.ext <| by
      simp only [Path.mul_apply, Path.inv_apply, coe_souriau_mul_left, hγ t]
  -- Changing the frames of `δ` moves `t ↦ (δ t)⁻¹ γ t` by real orthogonal matrices.
  refine (maslovIndex_eq_of_apply_eq_mul _ _ (fun t ↦ (δ' t)⁻¹ * δ t) (fun t ↦ ?_)
    fun t ↦ ?_).symm.trans hγ'
  · exact inv_mul_mul_transpose_eq_one_of_souriau_eq (hδ t)
  · simp [mul_assoc]

/-- Relative to the constant Lagrangian $`\mathbb{R}^n`, framed by $`1`, the pair index is the
Maslov index relative to $`\mathbb{R}^n`. -/
@[simp]
theorem pairMaslovIndex_refl_one {U V : unitaryGroup n ℂ} (γ : Path U V) :
    pairMaslovIndex γ (Path.refl 1) = maslovIndex γ :=
  pairMaslovIndex_eq_maslovIndex γ _ γ fun _ ↦ by simp

/-- *Normalization.* Relative to the constant Lagrangian $`\mathbb{R}^n`, framed by a real
orthogonal matrix {lean}`O`, the pair index is the Maslov index relative to $`\mathbb{R}^n`. -/
theorem pairMaslovIndex_refl {U V : unitaryGroup n ℂ} (γ : Path U V) (O : unitaryGroup n ℂ)
    (hO : (O : Matrix n n ℂ) * (O : Matrix n n ℂ)ᵀ = 1) :
    pairMaslovIndex γ (Path.refl O) = maslovIndex γ :=
  (pairMaslovIndex_eq_of_souriau_eq (fun _ ↦ rfl) fun _ ↦ Subtype.ext (by simp [hO])).trans
    (pairMaslovIndex_refl_one γ)

/-- *Naturality.* Moving both paths of Lagrangians by the same path {lean}`Ψ` of unitary, hence
symplectic, matrices does not change the pair index. -/
@[simp]
theorem pairMaslovIndex_mul_mul {A B U V U' V' : unitaryGroup n ℂ} (Ψ : Path A B) (γ : Path U V)
    (δ : Path U' V') : pairMaslovIndex (Ψ.mul γ) (Ψ.mul δ) = pairMaslovIndex γ δ :=
  pairMaslovIndex_eq_maslovIndex _ _ _ fun t ↦ by simp [mul_assoc]

/-- *Homotopy invariance.* Homotopies of the two paths of frames relative to their endpoints do
not change the pair index. -/
theorem pairMaslovIndex_eq_of_homotopic {U V U' V' : unitaryGroup n ℂ} {γ₀ γ₁ : Path U V}
    {δ₀ δ₁ : Path U' V'} (hγ : γ₀.Homotopic γ₁) (hδ : δ₀.Homotopic δ₁) :
    pairMaslovIndex γ₀ δ₀ = pairMaslovIndex γ₁ δ₁ := by
  let f : C(unitaryGroup n ℂ × unitaryGroup n ℂ, unitaryGroup n ℂ) :=
    ⟨fun p ↦ p.2⁻¹ * p.1, by fun_prop⟩
  have h : ((γ₀.prod δ₀).map f.continuous).Homotopic ((γ₁.prod δ₁).map f.continuous) :=
    Path.Homotopic.map ⟨Path.Homotopic.prodHomotopy hγ.some hδ.some⟩ f
  rw [pairMaslovIndex_eq_maslovIndex γ₀ δ₀ ((γ₀.prod δ₀).map f.continuous) fun t ↦ by simp [f],
    pairMaslovIndex_eq_maslovIndex γ₁ δ₁ ((γ₁.prod δ₁).map f.continuous) fun t ↦ by simp [f],
    maslovIndex_eq_of_homotopic h]

/-- *Catenation.* The pair index of the catenations of two pairs of paths is the sum of their
pair indices. -/
@[simp]
theorem pairMaslovIndex_trans {U V W U' V' W' : unitaryGroup n ℂ} (γ₁ : Path U V)
    (γ₂ : Path V W) (δ₁ : Path U' V') (δ₂ : Path V' W') :
    pairMaslovIndex (γ₁.trans γ₂) (δ₁.trans δ₂) =
      pairMaslovIndex γ₁ δ₁ + pairMaslovIndex γ₂ δ₂ := by
  rw [pairMaslovIndex_eq_maslovIndex _ _ ((δ₁.inv.mul γ₁).trans (δ₂.inv.mul γ₂)) fun t ↦ ?_,
    maslovIndex_trans, pairMaslovIndex_def, pairMaslovIndex_def]
  simp only [Path.trans_apply, Path.mul_apply, Path.inv_apply]
  split_ifs <;> rfl

/-- *Reversal.* Reversing both paths negates the pair index. -/
@[simp]
theorem pairMaslovIndex_symm {U V U' V' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V') :
    pairMaslovIndex γ.symm δ.symm = -pairMaslovIndex γ δ := by
  rw [pairMaslovIndex_eq_maslovIndex _ _ (δ.inv.mul γ).symm fun t ↦ by simp, maslovIndex_symm,
    pairMaslovIndex_def]

/-- *The direct-sum axiom.* The pair index of the block-diagonal sums of two pairs of paths is
the sum of their pair indices. -/
theorem pairMaslovIndex_sum {U V U' V' : unitaryGroup n ℂ} {X Y X' Y' : unitaryGroup m ℂ}
    (γ₁ : Path U V) (δ₁ : Path U' V') (γ₂ : Path X Y) (δ₂ : Path X' Y') :
    pairMaslovIndex ((γ₁.prod γ₂).map continuous_sum) ((δ₁.prod δ₂).map continuous_sum) =
      pairMaslovIndex γ₁ δ₁ + pairMaslovIndex γ₂ δ₂ := by
  rw [pairMaslovIndex_eq_maslovIndex _ _
    (((δ₁.inv.mul γ₁).prod (δ₂.inv.mul γ₂)).map continuous_sum) fun t ↦ ?_, maslovIndex_sum,
    pairMaslovIndex_def, pairMaslovIndex_def]
  simp [← map_inv, ← map_mul]

/-- The pair index of two paths of frames does not change when both are reindexed along an
equivalence $`e : m \simeq n` of the index types: reindexing commutes with the products
$`(\delta t)^{-1} \gamma t` defining the index, and Souriau's index is natural under reindexing. -/
theorem pairMaslovIndex_eq_of_coe_eq_submatrix {U V U' V' : unitaryGroup n ℂ}
    {X Y X' Y' : unitaryGroup m ℂ} (γ : Path U V) (δ : Path U' V') (γ' : Path X Y)
    (δ' : Path X' Y') (e : m ≃ n)
    (hγ : ∀ t, (γ' t : Matrix m m ℂ) = (γ t : Matrix n n ℂ).submatrix e e)
    (hδ : ∀ t, (δ' t : Matrix m m ℂ) = (δ t : Matrix n n ℂ).submatrix e e) :
    pairMaslovIndex γ' δ' = pairMaslovIndex γ δ := by
  rw [pairMaslovIndex_def, pairMaslovIndex_def]
  refine maslovIndex_eq_of_coe_eq_submatrix _ _ e fun t ↦ ?_
  simp only [Path.mul_apply, Path.inv_apply, UnitaryGroup.mul_val, UnitaryGroup.inv_val, hγ, hδ,
    star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv]

/-- *Antisymmetry.* Exchanging the two paths negates the pair index:
$`\mu(\Lambda', \Lambda) = -\mu(\Lambda, \Lambda')`. -/
theorem pairMaslovIndex_swap {U V U' V' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V') :
    pairMaslovIndex δ γ = -pairMaslovIndex γ δ := by
  rw [pairMaslovIndex_eq_maslovIndex _ _ (δ.inv.mul γ).inv fun t ↦ by simp, maslovIndex_inv,
    pairMaslovIndex_def]

/-- The pair index of a path of Lagrangians with itself vanishes. -/
@[simp]
theorem pairMaslovIndex_self {U V : unitaryGroup n ℂ} (γ : Path U V) :
    pairMaslovIndex γ γ = 0 := by
  have h := pairMaslovIndex_swap γ γ
  linarith

/-- The unitary matrix $`A^{-1}` carries $`B \mathbb{R}^n \cap A \mathbb{R}^n` onto
$`A^{-1} B \mathbb{R}^n \cap \mathbb{R}^n`, so the two intersections have the same dimension: the
intersections of a pair of Lagrangians and of its image under $`A^{-1}`, which moves the second
Lagrangian to $`\mathbb{R}^n`. -/
theorem finrank_realImage_inv_mul_inf_realSubspace (A B : unitaryGroup n ℂ) :
    finrank ℝ (((A⁻¹ * B : unitaryGroup n ℂ) : Matrix n n ℂ).realImage ⊓ realSubspace n :
        Submodule ℝ (EuclideanSpace ℂ n)) =
      finrank ℝ ((B : Matrix n n ℂ).realImage ⊓ (A : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) := by
  rw [← finrank_realImage_mul_inf_realImage (det_isUnit A).ne_zero, ← Submonoid.coe_mul,
    mul_inv_cancel_left]

/-- *The zero axiom.* If the intersections $`\gamma t \mathbb{R}^n \cap \delta t \mathbb{R}^n` of
the two paths of Lagrangians keep the same dimension, the pair index vanishes. -/
theorem pairMaslovIndex_eq_zero_of_finrank_eq {U V U' V' : unitaryGroup n ℂ} (γ : Path U V)
    (δ : Path U' V') {k : ℕ}
    (h : ∀ t, finrank ℝ ((γ t : Matrix n n ℂ).realImage ⊓ (δ t : Matrix n n ℂ).realImage :
      Submodule ℝ (EuclideanSpace ℂ n)) = k) :
    pairMaslovIndex γ δ = 0 :=
  maslovIndex_eq_zero_of_finrank_eq _ fun t ↦
    (finrank_realImage_inv_mul_inf_realSubspace _ _).trans (h t)

/-- *The homotopy axiom, with moving endpoints.* Let {lean}`F` and {lean}`G` be homotopies, with
moving endpoints, from {lean}`γ₀` to {lean}`γ₁` and from {lean}`δ₀` to {lean}`δ₁`, such that the
intersections $`F (s, 0) \mathbb{R}^n \cap G (s, 0) \mathbb{R}^n` keep the same dimension for every
$`s`, and so do the intersections $`F (s, 1) \mathbb{R}^n \cap G (s, 1) \mathbb{R}^n`. Then the
pairs $`(\gamma_0, \delta_0)` and $`(\gamma_1, \delta_1)` have the same pair index. -/
theorem pairMaslovIndex_eq_of_homotopy_of_finrank_eq
    {U₀ V₀ U₁ V₁ U₀' V₀' U₁' V₁' : unitaryGroup n ℂ}
    (γ₀ : Path U₀ V₀) (γ₁ : Path U₁ V₁) (δ₀ : Path U₀' V₀') (δ₁ : Path U₁' V₁')
    (F G : C(I × I, unitaryGroup n ℂ)) (hF₀ : ∀ t, F (0, t) = γ₀ t) (hF₁ : ∀ t, F (1, t) = γ₁ t)
    (hG₀ : ∀ t, G (0, t) = δ₀ t) (hG₁ : ∀ t, G (1, t) = δ₁ t) {k₀ k₁ : ℕ}
    (hk₀ : ∀ s, finrank ℝ ((F (s, 0) : Matrix n n ℂ).realImage ⊓
      (G (s, 0) : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) = k₀)
    (hk₁ : ∀ s, finrank ℝ ((F (s, 1) : Matrix n n ℂ).realImage ⊓
      (G (s, 1) : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) = k₁) :
    pairMaslovIndex γ₀ δ₀ = pairMaslovIndex γ₁ δ₁ := by
  -- Apply the homotopy axiom of the single index to the homotopy `(s, t) ↦ G (s, t)⁻¹ F (s, t)`.
  let H : C(I × I, unitaryGroup n ℂ) := ⟨fun p ↦ (G p)⁻¹ * F p, by fun_prop⟩
  have hk (x : I) (k : ℕ) (hx : ∀ s, finrank ℝ ((F (s, x) : Matrix n n ℂ).realImage ⊓
      (G (s, x) : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) = k) (s : I) :
      (souriau (H (s, x)) : Matrix n n ℂ).charpoly.rootMultiplicity 1 = k :=
    (rootMultiplicity_one_charpoly_souriau _).trans
      ((finrank_realImage_inv_mul_inf_realSubspace _ _).trans (hx s))
  rw [pairMaslovIndex_def, pairMaslovIndex_def]
  exact maslovIndex_eq_of_homotopy_of_rootMultiplicity_eq _ _ H (fun t ↦ by simp [H, hF₀, hG₀])
    (fun t ↦ by simp [H, hF₁, hG₁]) (hk 0 k₀ hk₀) (hk 1 k₁ hk₁)

end Matrix.UnitaryGroup
