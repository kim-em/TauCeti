/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.NormTwoShell.CoverLift
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Relabelling the vertices of the signed shell Lie algebra

The bracket of {name}`Matrix.ShellLieAlgebra` $`B` uses the ordered sign $`\varepsilon` of the Gram
matrix $`B \in \operatorname{Matrix}(I, I, \mathbb{Z})`, which depends on the linear order of the
vertex set $`I`. Let $`e : I \simeq J` be a bijection onto a second linearly ordered finite set with
{name}`Matrix.reindex` $`e` $`e` $`B = B'`, for instance a change of the order of $`I`, or a diagram
automorphism ($`J = I` and $`B' = B`). The two ordered signs differ by the coboundary of the
inversion sign $`\sigma` of $`e` ({name}`Matrix.inversionSign`), and the root vectors are rescaled
accordingly: the linear equivalence {forward}`Matrix.ShellLieAlgebra.reindex`,

$`H_h \mapsto H_{h \circ e^{-1}}`, $`x_a \mapsto \sigma(a)\, x_{a \circ e^{-1}}`,

from {name}`Matrix.ShellLieAlgebra` $`B` to {name}`Matrix.ShellLieAlgebra` $`B'` is the action
{name}`Matrix.ShellLieAlgebra.coverEquiv` of the relabelled ordered sign cover
{name}`Matrix.SignCover.reindex` lying over $`a \mapsto a \circ e^{-1}`
({forward}`Matrix.ShellLieAlgebra.reindex_eq_coverEquiv`), so it preserves the bracket as soon as
$`B` is symmetric ({forward}`Matrix.ShellLieAlgebra.reindex_lie`). It is therefore an isomorphism of
Lie rings for positive definite $`B` with even diagonal
({forward}`Matrix.ShellLieAlgebra.reindexLieEquiv`). Since a coordinate vector has inversion sign
$`1`, it sends $`x_{\alpha_i}` and $`x_{-\alpha_i}` to $`x_{\alpha_{e i}}` and $`x_{-\alpha_{e i}}`
whenever these coordinate vectors lie in the shells. When $`B` is a simply laced Cartan matrix they
do, and together with $`H_{\alpha_i} \mapsto H_{\alpha_{e i}}` the relabelling sends the Chevalley
generators of $`B` to those of $`B'` at the vertex $`e(i)`, so it respects the simple positive
pinning. The relabellings are functorial ({forward}`Matrix.ShellLieAlgebra.reindex_refl`,
{forward}`Matrix.ShellLieAlgebra.reindex_trans`).

## Main definitions

* {forward}`Matrix.ShellLieAlgebra.rootReindex`: the signed permutation on the root coefficients.
* {forward}`Matrix.ShellLieAlgebra.reindex`: the relabelling $`H_h \mapsto H_{h \circ e^{-1}}`,
  $`x_a \mapsto \sigma(a)\, x_{a \circ e^{-1}}`, as a linear equivalence.
* {forward}`Matrix.ShellLieAlgebra.reindexLieEquiv`: the same map as an equivalence of Lie algebras
  over $`\mathbb{Z}`, for positive definite $`B` with even diagonal.

## Main results

* {forward}`Matrix.ShellLieAlgebra.reindex_cartan`, {forward}`Matrix.ShellLieAlgebra.reindex_root`:
  the values on Cartan and root vectors.
* {forward}`Matrix.ShellLieAlgebra.reindex_root_single`,
  {forward}`Matrix.ShellLieAlgebra.reindex_root_neg_single`: the relabelling preserves the simple
  root vectors.
* {forward}`Matrix.ShellLieAlgebra.reindex_eq_coverEquiv`: the relabelling is the action of the
  relabelled sign cover.
* {forward}`Matrix.ShellLieAlgebra.reindex_rootBracket`: the relabelling of a root bracket.
* {forward}`Matrix.ShellLieAlgebra.reindex_lie`: the relabelling preserves the bracket, for
  symmetric $`B`.
* {forward}`Matrix.ShellLieAlgebra.reindex_refl`, {forward}`Matrix.ShellLieAlgebra.reindex_trans`:
  functoriality.

## References

* V. G. Kac, _Infinite dimensional Lie algebras_, third edition, Cambridge University Press (1990),
  §7.8.
-/

public section

namespace Matrix.ShellLieAlgebra

open TauCeti Module

attribute [local instance] trivialMulDistribMulAction

variable {I J K : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [Fintype K]
  [LinearOrder K] {B : Matrix I I ℤ} {B' : Matrix J J ℤ} (e : I ≃ J) (he : B.reindex e e = B')

/-- The action on the root coefficients: $`\delta_a \mapsto s_\sigma(a)\, \delta_{\sigma a}`.
It is independent of the full Cartan group and its automorphism. -/
noncomputable def rootReindex (σ : Equiv.Perm I) (hσ : B.reindex σ σ = B) :
    (B.normTwoShell →₀ ℤ) ≃ₗ[ℤ] (B.normTwoShell →₀ ℤ) :=
  Finsupp.basisSingleOne.equiv
    (Finsupp.basisSingleOne.unitsSMul
      (fun a ↦ inversionSign B σ ((normTwoShellCongr hσ).symm a)))
    (normTwoShellCongr hσ)

/-- A root coordinate vector is sent to the relabelled coordinate with its pinned sign. -/
@[simp]
theorem rootReindex_single (σ : Equiv.Perm I) (hσ : B.reindex σ σ = B)
    (a : B.normTwoShell) (n : ℤ) :
    rootReindex σ hσ (Finsupp.single a n) =
      inversionSign B σ a • Finsupp.single (normTwoShellCongr hσ a) n := by
  have hone : rootReindex σ hσ (Finsupp.single a 1) =
      inversionSign B σ a • Finsupp.single (normTwoShellCongr hσ a) 1 := by
    rw [rootReindex, ← congrFun Finsupp.coe_basisSingleOne a, Basis.equiv_apply,
      Basis.unitsSMul_apply, Equiv.symm_apply_apply, Finsupp.coe_basisSingleOne]
  rw [← Finsupp.smul_single_one a n, map_smul, hone, smul_comm,
    Finsupp.smul_single_one]

/-- *Relabelling the signed shell Lie algebra.* For a relabelling $`e : I \simeq J` of the vertices
of {lean}`B` with {lean}`B.reindex e e = B'`, the linear equivalence
{lean}`ShellLieAlgebra B ≃ₗ[ℤ] ShellLieAlgebra B'` sending the Cartan vector $`H_h` to
$`H_{h \circ e^{-1}}` and the root vector $`x_a` to $`\sigma(a)\, x_{a \circ e^{-1}}`, where
$`\sigma` is the inversion sign {lean}`Matrix.inversionSign B e`. It preserves the bracket for
symmetric {lean}`B` ({forward}`Matrix.ShellLieAlgebra.reindex_lie`). -/
noncomputable def reindex : ShellLieAlgebra B ≃ₗ[ℤ] ShellLieAlgebra B' :=
  (basis B).equiv ((basis B').unitsSMul
      (Sum.elim 1 fun b => inversionSign B e ((normTwoShellCongr he).symm b)))
    (e.sumCongr (normTwoShellCongr he))

/-- The relabelling rescales the root vector $`x_a` by the inversion sign $`\sigma(a)` and moves it
to the relabelled root: $`x_a \mapsto \sigma(a)\, x_{a \circ e^{-1}}`. -/
@[simp]
theorem reindex_root (a : B.normTwoShell) :
    reindex e he (root B a) = inversionSign B e a • root B' (normTwoShellCongr he a) := by
  rw [← basis_inr, reindex, Basis.equiv_apply, Basis.unitsSMul_apply]
  simp [Function.comp_assoc]

/-- The relabelling sends the Cartan vector $`H_h` to the relabelled Cartan vector
$`H_{h \circ e^{-1}}`, with no sign. -/
@[simp]
theorem reindex_cartan (h : I → ℤ) : reindex e he (cartan B h) = cartan B' (h ∘ e.symm) := by
  classical
  have key : (reindex e he).toLinearMap ∘ₗ cartan B =
      cartan B' ∘ₗ LinearMap.funLeft ℤ ℤ e.symm :=
    (Pi.basisFun ℤ I).ext fun i => by
      have hsingle : LinearMap.funLeft ℤ ℤ e.symm (Pi.single i 1) = Pi.single (e i) 1 := by
        ext j
        simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
      rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, hsingle, ← basis_inl,
        ← basis_inl, LinearEquiv.coe_toLinearMap, reindex, Basis.equiv_apply]
      simp [Basis.unitsSMul_apply]
  exact congr($key h)

/-- The relabelling sends the simple root vector $`x_{\alpha_i}` to $`x_{\alpha_{e i}}`. -/
theorem reindex_root_single [DecidableEq I] [DecidableEq J] (i : I)
    (hi : Pi.single i 1 ∈ B.normTwoShell) (hi' : Pi.single (e i) 1 ∈ B'.normTwoShell) :
    reindex e he (root B ⟨Pi.single i 1, hi⟩) = root B' ⟨Pi.single (e i) 1, hi'⟩ := by
  rw [reindex_root, inversionSign_single, one_smul]
  congr 1
  exact Subtype.ext <| by rw [coe_normTwoShellCongr_apply, Pi.single_comp_equiv, Equiv.symm_symm]

/-- The relabelling sends the simple root vector $`x_{-\alpha_i}` to $`x_{-\alpha_{e i}}`. -/
theorem reindex_root_neg_single [DecidableEq I] [DecidableEq J] (i : I)
    (hi : -Pi.single i 1 ∈ B.normTwoShell) (hi' : -Pi.single (e i) 1 ∈ B'.normTwoShell) :
    reindex e he (root B ⟨-Pi.single i 1, hi⟩) = root B' ⟨-Pi.single (e i) 1, hi'⟩ := by
  rw [reindex_root, inversionSign_neg, inversionSign_single, one_smul]
  congr 1
  exact Subtype.ext <| by
    rw [coe_normTwoShellCongr_apply, Pi.neg_comp, Pi.single_comp_equiv, Equiv.symm_symm]

/-- *Relabelling is the action of the relabelled sign cover.* For a symmetric {lean}`B` and a
relabelling $`e : I \simeq J` of its vertices with {lean}`B.reindex e e = B'`, the relabelling
{lean}`Matrix.ShellLieAlgebra.reindex e he` is the action {name}`Matrix.ShellLieAlgebra.coverEquiv`
of the compatible pair formed by the relabelling {name}`Matrix.SignCover.reindex` of the ordered
sign covers and the isometry $`a \mapsto a \circ e^{-1}`. -/
theorem reindex_eq_coverEquiv (hB : B.IsSymm) :
    reindex e he = coverEquiv (SignCover.reindex e hB he : SignCover B →* SignCover B')
      (LinearEquiv.funCongrLeft ℤ ℤ e.symm)
      (fun a b => by subst he; exact comp_equiv_symm_dotProduct_reindex_mulVec e e B a b) := by
  refine (basis B).ext' fun k => ?_
  rcases k with i | a
  · classical
    rw [basis_inl, reindex_cartan, coverEquiv_cartan]
    exact congrArg (cartan B') (funext fun j => by simp [LinearMap.funLeft_apply])
  · rw [basis_inr, reindex_root, coverEquiv_root, SignCover.sectionSign_reindex,
      normTwoShellEquivOfIsometry_funCongrLeft he]

/-- *The relabelling of a root bracket*, for symmetric {lean}`B`: the ordered signs of the two
labellings differ by the coboundary of the inversion sign $`\sigma`, so
$`[x_a, x_b] \mapsto \sigma(a)\,\sigma(b)\,[x_{a \circ e^{-1}}, x_{b \circ e^{-1}}]`. -/
theorem reindex_rootBracket (hB : B.IsSymm) (a b : B.normTwoShell) :
    reindex e he (rootBracket B a b) =
      (inversionSign B e a * inversionSign B e b) •
        rootBracket B' (normTwoShellCongr he a) (normTwoShellCongr he b) := by
  rw [reindex_eq_coverEquiv e he hB,
    coverEquiv_rootBracket _ _ (fun u => by simp)
      (fun x => by simp [funext_iff, LinearMap.funLeft_apply]),
    SignCover.sectionSign_reindex, SignCover.sectionSign_reindex,
    normTwoShellEquivOfIsometry_funCongrLeft he, normTwoShellEquivOfIsometry_funCongrLeft he]

/-- *The relabelling preserves the bracket*, for symmetric {lean}`B`. -/
theorem reindex_lie (hB : B.IsSymm) (x y : ShellLieAlgebra B) :
    reindex e he ⁅x, y⁆ = ⁅reindex e he x, reindex e he y⁆ := by
  rw [reindex_eq_coverEquiv e he hB]
  exact coverEquiv_lie _ _ (fun u => by simp)
    (fun x => by simp [funext_iff, LinearMap.funLeft_apply]) x y

/-- *The identity relabels the signed shell Lie algebra by the identity.* -/
@[simp]
theorem reindex_refl : reindex (Equiv.refl I) (B := B) (by simp) = LinearEquiv.refl ℤ _ := by
  refine (basis B).ext' fun k => ?_
  rcases k with i | a
  · classical
    simp
  · simp only [basis_inr, reindex_root, inversionSign_refl, one_smul, LinearEquiv.refl_apply]
    congr 1
    exact Subtype.ext (by simp)

/-- *Relabellings of the signed shell Lie algebra compose*, for symmetric {lean}`B`. -/
theorem reindex_trans {B'' : Matrix K K ℤ} (f : J ≃ K) (hB : B.IsSymm) (hf : B'.reindex f f = B'') :
    (reindex e he).trans (reindex f hf) =
      reindex (e.trans f) (by rw [← hf, ← he]; ext; simp) := by
  subst he hf
  refine (basis B).ext' fun k => ?_
  rcases k with i | a
  · classical
    rw [basis_inl, LinearEquiv.trans_apply, reindex_cartan, reindex_cartan, reindex_cartan]
    rfl
  · rw [basis_inr, LinearEquiv.trans_apply, reindex_root, map_zsmul_unit, reindex_root,
      reindex_root, smul_smul, coe_normTwoShellCongr_apply, inversionSign_trans B e hB f]
    congr 2
    apply Subtype.ext
    rw [coe_normTwoShellCongr_apply, coe_normTwoShellCongr_apply, coe_normTwoShellCongr_apply]
    rfl

/-- *Relabelling as an isomorphism of Lie algebras.* For positive definite {lean}`B` with even
diagonal, the relabelling {name}`Matrix.ShellLieAlgebra.reindex` is an isomorphism of the signed Lie
rings of {lean}`B` and of {lean}`B' = B.reindex e e`, which is again positive definite with even
diagonal. -/
noncomputable def reindexLieEquiv (hB : B.PosDef) (hdiag : ∀ i, Even (B i i)) :
    letI := lieRing hB hdiag
    letI := lieRing (B := B') (he ▸ hB.submatrix e.symm.injective) fun j => by
      simpa [← he] using hdiag (e.symm j)
    ShellLieAlgebra B ≃ₗ⁅ℤ⁆ ShellLieAlgebra B' :=
  letI := lieRing hB hdiag
  letI := lieRing (B := B') (he ▸ hB.submatrix e.symm.injective) fun j => by
    simpa [← he] using hdiag (e.symm j)
  { reindex e he with
    map_lie' := reindex_lie e he hB.isHermitian.isSymm _ _ }

@[simp]
theorem reindexLieEquiv_apply (hB : B.PosDef) (hdiag : ∀ i, Even (B i i))
    (x : ShellLieAlgebra B) : reindexLieEquiv e he hB hdiag x = reindex e he x :=
  (rfl)

end Matrix.ShellLieAlgebra
