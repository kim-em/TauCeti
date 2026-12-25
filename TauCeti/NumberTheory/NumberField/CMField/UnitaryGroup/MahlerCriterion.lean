/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Instances.Matrix.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Mahler's criterion for the adelic unitary group

Let $`E` be a CM field, $`V = (J, x)` a hermitian space with an adelic frame of signs $`s`,
$`G(s) = G_{\infty}(s) \times G_f` the adelic unitary group and $`\Gamma_V` the rational points of
$`V` in $`G(s)`. This file proves one direction of the compactness criterion of Mahler and Godement:
for every $`R` the points $`g` of height $`ht_V(g) \le R` lie in $`\Gamma_V C` for one compact set
$`C`.

If a matrix $`Y` in a subgroup $`H \le \operatorname{GL}_n(E)` is a bounded rational frame of the
moved space $`V \cdot g`, the Gram matrices $`Y^* J Y` take finitely many values, so two such points
differ by a rational isometry in $`H`, up to a compact set. The lattice of $`V \cdot g` contains a
basis of $`E^n` over $`E` of vectors of length at most a constant times $`ht_V(g)`
({name}`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_vectorLength_le_mul_height`), and such
a basis is a bounded rational frame.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_rationalEmbedding_mul_mem`:
  the the points $`g` with a bounded rational frame from $`H` lie in
  $`x^{-1} (U_J(E) \cap H) x \cdot C`, $`C` compact.
* {forward}`TauCeti.FramedHermitianSpace.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem`:
  the points $`g` whose moved lattice contains a basis of $`E^n` over $`E` of bounded length lie in
  $`\Gamma_V C`, $`C` compact.
* {forward}`TauCeti.FramedHermitianSpace.exists_isCompact_setOf_height_le_subset_rationalPoints_mul`:
  Mahler's criterion, for any signs.

## References

* A. Borel, _Some finiteness properties of adele groups over number fields_, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.

## Attribution

The statements follow the source's Mahler criterion and the source's compactness lemma for bounded
frames in [src/Lib/Adelic/Reduction/DefiniteClassSums.lean][DefiniteClassSums] of
leanprover-community/riemann-hypothesis at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). Using the columns of a short basis of the moved lattice as the
matrix $`Y` follows the source's short basis matrix lemma in the same file. The proof of
{forward (full := TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_rationalEmbedding_mul_mem)}`exists_isCompact_forall_exists_rationalEmbedding_mul_mem`,
choosing one frame in $`H` for each of the finitely many Gram matrices, follows that of the source's
compactness lemma for bounded frames.

[DefiniteClassSums]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Reduction/DefiniteClassSums.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-! ### Bounded translates by rational points -/

/-- *A bounded rational frame from a subgroup gives a bounded translate.* Let {lean}`C₁` and
{lean}`C₂` be compact sets of matrices over $`E_{\infty}` and over $`\mathbb{A}_f`, and {lean}`H` a
subgroup of $`\operatorname{GL}_n(E)`. There is a compact set $`K \subseteq G(s)` with the following
property: if $`Y \in H` and the frame $`x g` of the moved space $`V \cdot g` has
$`(x_{\infty} g_{\infty})^{-1} Y \in C_1` and $`(x_f g_f)^{-1} Y \in C_2`, then
$`x^{-1} \gamma x g \in K` for some rational isometry $`\gamma \in H` of
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J`. -/
theorem exists_isCompact_forall_exists_rationalEmbedding_mul_mem (V : FramedHermitianSpace E s)
    {C₁ : Set (Matrix ι ι (InfiniteAdeleRing E))} {C₂ : Set (Matrix ι ι 𝔸ᶠ[E])}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (H : Subgroup (GL ι E)) :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧
      ∀ (g : adelicUnitaryGroup E s) (Y : GL ι E), Y ∈ H →
        (((MulOpposite.op g • V).frame.1⁻¹ *
            GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y : GL ι _) :
          Matrix ι ι (InfiniteAdeleRing E)) ∈ C₁ →
        (((MulOpposite.op g • V).frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y :
          GL ι _) : Matrix ι ι 𝔸ᶠ[E]) ∈ C₂ →
        ∃ γ : unitaryGroupOf V.gram, (γ : GL ι E) ∈ H ∧ V.rationalEmbedding γ * g ∈ K := by
  -- `T Y = Y* J Y` takes values in a finite set `S`; fix one `rep A ∈ H` for each `A`.
  let T (Y : GL ι E) : Matrix ι ι E := (Y : Matrix ι ι E)ᴴ * V.gram * Y
  let rep : Matrix ι ι E → H := Function.invFun fun Y : H ↦ T Y
  let D₁ := (fun c ↦ cᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * c) '' C₁
  let D₂ := (fun c : Matrix ι ι 𝔸ᶠ[E] ↦ cᴴ * c) '' C₂
  let S : Set (Matrix ι ι E) :=
    {A | A.map (algebraMap E (InfiniteAdeleRing E)) ∈ D₁ ∧ A.map (algebraMap E 𝔸ᶠ[E]) ∈ D₂}
  have hD : IsCompact (D₁ ×ˢ D₂) := (hC₁.image (by fun_prop)).prod (hC₂.image (by fun_prop))
  have hS : S.Finite :=
    (GlobalNumberFields.finite_setOf_map_mem_of_isCompact
      (hD.image (Matrix.prodHomeomorph ι ι _ _).symm.continuous)).subset
      fun A hA ↦ ⟨(_, _), hA, Matrix.ext fun i j ↦ Prod.ext (by simp) (by simp)⟩
  let K₁ := C₁ * (fun A ↦ ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E))
    (rep A : GL ι E)⁻¹ * V.frame.1 : GL ι _) : Matrix ι ι (InfiniteAdeleRing E))) '' S
  let K₂ := C₂ * (fun A ↦ ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (rep A : GL ι E)⁻¹ *
    V.frame.2 : GL ι _) : Matrix ι ι 𝔸ᶠ[E])) '' S
  refine ⟨(adelicUnitaryGroup.toMatrixProd E s ⁻¹' (K₁ ×ˢ K₂))⁻¹,
    ((adelicUnitaryGroup.isClosedEmbedding_toMatrixProd s).isCompact_preimage
      ((hC₁.mul (hS.image _).isCompact).prod (hC₂.mul (hS.image _).isCompact))).inv,
    fun g Y hY h₁ h₂ ↦ ?_⟩
  set W := MulOpposite.op g • V
  have hW := And.intro W.star_mul_gram_mul_fst W.star_mul_gram_mul_snd
  rw [gram_smul] at hW
  -- `T Y ∈ S`: `Y = (x g) M` with `M` bounded, and `x g` pulls `J` back to `diag(s)` and `1_n`
  have hTS : T Y ∈ S := by
    refine ⟨⟨_, h₁, ?_⟩, ⟨_, h₂, ?_⟩⟩ <;>
      simp only [T, Matrix.map_mul, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    · rw [GeneralLinearGroup.map_val_eq_mul_inv_mul W.frame.1,
        conjTranspose_mul_mul_mul_of_star_mul_mul_eq hW.1]
    · rw [GeneralLinearGroup.map_val_eq_mul_inv_mul W.frame.2,
        conjTranspose_mul_mul_mul_of_star_mul_mul_eq hW.2, Matrix.mul_one]
  have hγ : (rep (T Y) : GL ι E) * Y⁻¹ ∈ unitaryGroupOf V.gram := mem_unitaryGroupOf_iff.mpr (by
    simpa only [Units.val_mul, star_eq_conjTranspose, GeneralLinearGroup.coe_inv] using
      conjTranspose_mul_inv_mul_mul_mul_inv (isUnits_det_units _)
        (Function.invFun_eq (f := fun Y : H ↦ T Y) ⟨⟨Y, hY⟩, rfl⟩).symm)
  refine ⟨⟨_, hγ⟩, mul_mem (rep (T Y)).property (inv_mem hY), ?_⟩
  have hinv : ((V.rationalEmbedding ⟨_, hγ⟩ * g)⁻¹ : adelicUnitaryGroup E s) =
      (W.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y *
          (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (rep (T Y) : GL ι E)⁻¹ *
            V.frame.1),
        W.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y *
          (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (rep (T Y) : GL ι E)⁻¹ * V.frame.2)) := by
    rw [InvMemClass.coe_inv, Subgroup.coe_mul, coe_rationalEmbedding, frame_smul]
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_inv, Prod.snd_inv, Prod.fst_mul, Prod.snd_mul, map_mul, map_inv,
        MulOpposite.unop_op]
      group
  rw [Set.mem_inv, Set.mem_preimage, adelicUnitaryGroup.toMatrixProd_apply, hinv]
  exact ⟨Set.mul_mem_mul h₁ (Set.mem_image_of_mem _ hTS), Set.mul_mem_mul h₂ ⟨_, hTS, rfl⟩⟩

/-! ### Short bases and Mahler's criterion -/

/-- *A short basis puts a point near the rational points.* For every {lean}`r` there is a compact
set $`C \subseteq G(s)` with the following property: if the lattice of the moved space $`V \cdot g`
contains a basis of $`E^n` over {lean}`E` of vectors of length at most {lean}`r`, then
$`\gamma g \in C` for some $`\gamma \in \Gamma_V`. -/
theorem exists_isCompact_forall_basis_exists_rationalPoints_mul_mem
    (V : FramedHermitianSpace E s) (r : ℝ) :
    ∃ C : Set (adelicUnitaryGroup E s), IsCompact C ∧
      ∀ (g : adelicUnitaryGroup E s) (b : Basis ι E (ι → E)),
        (∀ j, b j ∈ (MulOpposite.op g • V).lattice ∧
          (MulOpposite.op g • V).vectorLength (b j) ≤ r) →
        ∃ γ ∈ V.rationalPoints, γ * g ∈ C := by
  -- each completion `E_w` is locally compact, so its closed balls are compact
  have hball (w : InfinitePlace E) : IsCompact (Metric.closedBall (0 : w.Completion) r) := by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _
  obtain ⟨C, hC, hmem⟩ := V.exists_isCompact_forall_exists_rationalEmbedding_mul_mem
    (isCompact_univ_pi hball).matrix
    (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix ⊤
  refine ⟨C, hC, fun g b hb ↦ ?_⟩
  set W := MulOpposite.op g • V
  let Y : GL ι E := ⟨(Pi.basisFun E ι).toMatrix b, b.toMatrix (Pi.basisFun E ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hY (j : ι) : (Y : Matrix ι ι E).col j ∈ W.lattice ∧
      W.vectorLength ((Y : Matrix ι ι E).col j) ≤ r := by
    rw [show (Y : Matrix ι ι E).col j = b j from funext fun i ↦ by simp [Y, Basis.toMatrix_apply]]
    exact hb j
  obtain ⟨γ, -, hγ⟩ := hmem g Y (Subgroup.mem_top Y) (fun i j w _ ↦ by
    -- the entry `(i, j)` of `(x_∞ g_∞)⁻¹ Y` is a coordinate of the column `j` in `V · g`
    rw [GeneralLinearGroup.mul_map_apply, mem_closedBall_zero_iff]
    exact (W.norm_inv_frame_mulVec_apply_le_vectorLength _ i w).trans (hY j).2) fun i j ↦ by
    -- the entry `(i, j)` of `(x_f g_f)⁻¹ Y` is integral, as the column `j` lies in `Λ_{V · g}`
    rw [GeneralLinearGroup.mul_map_apply, SetLike.mem_coe]
    exact (mem_lattice_iff _).1 (hY j).1 i
  exact ⟨_, by rw [rationalPoints_def]; exact ⟨γ, rfl⟩, hγ⟩

/-- *Mahler's criterion.* For a space {lean}`V` of any signs and every {lean}`R` there is a compact
set $`C \subseteq G(s)` such that every $`g` of height $`ht_V(g) \le R` lies in $`\Gamma_V C`. -/
theorem exists_isCompact_setOf_height_le_subset_rationalPoints_mul
    (V : FramedHermitianSpace E s) (R : ℝ) :
    ∃ C : Set (adelicUnitaryGroup E s), IsCompact C ∧
      {g | V.height g ≤ R} ⊆ (V.rationalPoints : Set (adelicUnitaryGroup E s)) * C := by
  obtain ⟨K, hK, h_basis⟩ := V.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, hC, hmem⟩ := V.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem (K * R)
  refine ⟨C, hC, fun g hg ↦ ?_⟩
  obtain ⟨b, hb⟩ := h_basis g
  obtain ⟨γ, hγ, hγg⟩ := hmem g b fun j ↦
    ⟨(hb j).1, (hb j).2.trans (mul_le_mul_of_nonneg_left hg hK)⟩
  exact ⟨γ⁻¹, inv_mem hγ, γ * g, hγg, inv_mul_cancel_left _ _⟩

end TauCeti.FramedHermitianSpace
