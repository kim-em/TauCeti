/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index as the Robbin–Salamon index of the graph

Let $`(V, \omega)` be a finite-dimensional symplectic vector space. The graphs
$`\{(u, \Psi(t)(u))\}` of a path $`\Psi` of linear maps preserving $`\omega` form a path of
Lagrangian subspaces of the twisted product $`(V \times V, \omega \ominus \omega)`
({forward}`TauCeti.SymplecticForm.graphLagrangianPath`), the image of the diagonal
$`\Delta = \{(u, u)\}` under $`id \times \Psi t`. Robbin and Salamon define the Conley–Zehnder index
of $`\Psi` as the Maslov index of this path relative to the diagonal; with the sign convention of
{name}`TauCeti.SymplecticForm.conleyZehnderIndex`, in which a small positive rotation of
$`\mathbb{R}^2` has index $`-1`, this is

$`\operatorname{CZ}(\Psi) = -\mu(\operatorname{Gr} \Psi, \Delta)`

({forward}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath`),
where $`\mu` is the Robbin–Salamon index of pairs of paths of Lagrangian subspaces of
$`(V \times V, \omega \ominus \omega)`
({name}`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`), here relative to the constant path
$`\Delta`.

The twisted product $`\omega \ominus \omega` is the form $`\omega \oplus (-\omega)`, the negative of
the form $`(-\omega) \oplus \omega` used by Robbin and Salamon. By their sign rule, which is not
formalized here, negating the form negates the index, so in $`(-\omega) \oplus \omega` the identity
would read $`\operatorname{CZ}(\Psi) = \mu(\operatorname{Gr} \Psi, \Delta)`, with a plus sign; the
theorem itself is only stated in $`\omega \ominus \omega`. This sign comes from the convention of
{name}`TauCeti.SymplecticForm.conleyZehnderIndex`, which reads $`\omega` in bases in which it has
the matrix {name}`Matrix.J`. In such a basis the constant orbit at a nondegenerate critical point
$`p` of a small Hamiltonian $`\varepsilon F` with $`\iota_{X_F} \omega = dF` has index
$`\operatorname{ind}_p(F) - n`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.ConleyZehnder")}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_morseIndex_sub_card`),
while it has index $`n - \operatorname{ind}_p(F)` in bases in which $`\omega` has the matrix $`-J`,
the coordinates of $`\mathbb{C}^n`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.ConleyZehnder")}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`).
The index of $`(V, \omega)` normalized by $`n - \operatorname{ind}_p(F)` is therefore
{name}`TauCeti.SymplecticForm.conleyZehnderIndex` of $`(V, -\omega)`. Applied to $`-\omega`, the
theorem says that this index is $`-\mu(\operatorname{Gr} \Psi, \Delta)` in
$`(-\omega) \ominus (-\omega)`; this twisted product is the form $`(-\omega) \oplus \omega`, which
is how Robbin and Salamon's identity with the opposite sign of the Conley–Zehnder index reads
(identifying the two forms is not formalized here).

The Conley–Zehnder index of $`\Psi` is defined through its matrices $`[\Psi t]` in a symplectic
basis $`b`, as minus the Maslov index of the straightened graphs $`T \Gamma([\Psi t])` relative to
$`\mathbb{R}^{n \oplus n}` ({name}`TauCeti.GLSymplectic.conleyZehnderIndex`). The proof exhibits
these as the images of the graphs of $`\Psi t` under one linear symplectomorphism
$`(V \times V, \omega \ominus \omega) \simeq (\mathbb{C}^{n \oplus n}, \operatorname{Im} \langle \cdot, \cdot \rangle)`:
in the coordinates $`x` of $`b` and with $`\varphi (x, y) = x + i y`, it sends $`(u, v)` to
$`T(\operatorname{conj}(\varphi(x(u))), \varphi(x(v)))`, where $`T` is the diagonal straightening
{name}`TauCeti.diagonalStraightening`. It carries the graph of $`\Psi t` onto $`T \Gamma([\Psi t])`
and the diagonal onto $`T \Gamma(1) = \mathbb{R}^{n \oplus n}`, so the index of $`\Psi` is computed
by the same frames as the Robbin–Salamon index of the pair
({name}`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`).

## Main declarations

* {forward}`TauCeti.SymplecticForm.graphLagrangianPath`: the path of graphs of a path of linear maps
  preserving $`\omega`.
* {forward}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath`:
  $`\operatorname{CZ}(\Psi) = -\mu(\operatorname{Gr} \Psi, \Delta)`.

## References

* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827--844,
  Section 4 (the Conley–Zehnder index as the Maslov index of the graph relative to the diagonal).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval ComplexConjugate InnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ω : SymplecticForm V)

/-- The *path of graphs* $`t \mapsto \{(u, \Psi(t)(u))\}` of a path {lean}`Ψ` of linear maps
preserving {lean}`ω`: a path of Lagrangian subspaces of the twisted product
$`(V \times V, \omega \ominus \omega)`, the image of the diagonal under $`id \times \Psi t`. -/
def graphLagrangianPath {A B : V →L[ℝ] V} (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) : (twistedProd ω ω).LagrangianPath where
  toFun t := (Ψ t : V →ₗ[ℝ] V).graph
  exists_frame := by
    refine ⟨_, isLagrangian_diagonal ω, fun t ↦ (ContinuousLinearMap.id ℝ V).prodMap (Ψ t),
      (ContinuousLinearMap.prodMapL ℝ V V V V).continuous.comp
        (continuous_const.prodMk Ψ.continuous), fun t p q ↦ by simp [hΨ], fun t ↦ ?_⟩
    ext ⟨u, v⟩
    simp [LinearMap.mem_graph_iff, eq_comm]

@[simp]
theorem graphLagrangianPath_apply {A B : V →L[ℝ] V} (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (t : I) :
    ω.graphLagrangianPath Ψ hΨ t = (Ψ t : V →ₗ[ℝ] V).graph :=
  (rfl)

/-! ### Coordinates on the twisted product -/

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates $`(u, v) \mapsto (\operatorname{conj}(\varphi(x(u))), \varphi(x(v)))` of the
twisted product, where $`x` are the coordinates of a basis {lean}`b` and
$`\varphi (x, y) = x + i y`. -/
private def graphCoord (b : Basis (ι ⊕ ι) ℝ V) : V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι) where
  toFun p := WithLp.toLp 2 (Sum.elim (fun i ↦ conj ((complexToRealPi ι).symm (b.repr p.1) i))
    fun i ↦ (complexToRealPi ι).symm (b.repr p.2) i)
  map_add' p q := by
    ext (i | i) <;> simp [complexToRealPi_symm_apply] <;> ring
  map_smul' c p := by
    ext (i | i) <;> simp [complexToRealPi_symm_apply] <;> ring

/-- In a symplectic basis, $`\omega (u, v)` is
$`-\operatorname{Im} \langle \varphi(x(u)), \varphi(x(v)) \rangle`. -/
private theorem apply_eq_neg_im_sum {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (u v : V) :
    ω u v = -∑ i, (conj ((complexToRealPi ι).symm (b.repr u) i) *
      (complexToRealPi ι).symm (b.repr v) i).im := by
  have h := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b ω.toBilinForm u v
  rw [hb] at h
  -- `ω u v` elaborates to the beta-redex `(fun u v ↦ ω.toBilinForm u v) u v`.
  beta_reduce
  rw [h]
  simp [J, dotProduct, Fintype.sum_sum_type, complexToRealPi_symm_apply,
    mulVec, Matrix.one_apply, Complex.mul_im, Finset.sum_add_distrib]
  ring

/-- The coordinates {name}`TauCeti.SymplecticForm.graphCoord` carry $`\omega \ominus \omega` to
$`\operatorname{Im} \langle \cdot, \cdot \rangle`. -/
private theorem im_inner_graphCoord {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (p q : V × V) :
    (⟪graphCoord b p, graphCoord b q⟫_ℂ).im = twistedProd ω ω p q := by
  rw [twistedProd_apply, apply_eq_neg_im_sum ω hb, apply_eq_neg_im_sum ω hb]
  simp [graphCoord, PiLp.inner_apply, Fintype.sum_sum_type, Complex.mul_im, Finset.sum_add_distrib,
    Complex.im_sum, mul_comm]
  ring

/-- The coordinates {name}`TauCeti.SymplecticForm.graphCoord` carry the graph of {lean}`A` onto the
graph $`\Gamma([A]_b)` of its matrix, framed by {name}`Matrix.graphFrame`. -/
private theorem map_graph_graphCoord (b : Basis (ι ⊕ ι) ℝ V) (A : V →ₗ[ℝ] V) :
    A.graph.map (graphCoord b) = (graphFrame (LinearMap.toMatrix b b A)).realImage := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_graph_iff, mem_realImage_iff_exists_mulVec,
    graphFrame_mulVec]
  constructor
  · rintro ⟨⟨u, v⟩, rfl : v = A u, rfl⟩
    refine ⟨b.repr u, ?_⟩
    rw [LinearMap.toMatrix_mulVec_repr]
    ext (i | i) <;> simp [graphCoord, complexToRealPi_symm_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨(b.equivFun.symm x, A (b.equivFun.symm x)), rfl, ?_⟩
    have hx : ⇑(b.repr (b.equivFun.symm x)) = x := by
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hAx : ⇑(b.repr (A (b.equivFun.symm x))) = LinearMap.toMatrix b b A *ᵥ x := by
      rw [← LinearMap.toMatrix_mulVec_repr b b A, hx]
    ext (i | i) <;> simp only [graphCoord, LinearMap.coe_mk, AddHom.coe_mk, hx, hAx] <;>
      simp [complexToRealPi_symm_apply]

/-- The coordinates {name}`TauCeti.SymplecticForm.graphCoord` followed by the diagonal
straightening {name}`TauCeti.diagonalStraightening`. -/
private def graphCoordStraightened (b : Basis (ι ⊕ ι) ℝ V) :
    V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι) :=
  (((toEuclideanCLM (𝕜 := ℂ) (diagonalStraightening ι) :
    EuclideanSpace ℂ (ι ⊕ ι) →L[ℂ] EuclideanSpace ℂ (ι ⊕ ι)) :
      EuclideanSpace ℂ (ι ⊕ ι) →ₗ[ℂ] EuclideanSpace ℂ (ι ⊕ ι)).restrictScalars ℝ) ∘ₗ
    graphCoord b

private theorem graphCoordStraightened_apply (b : Basis (ι ⊕ ι) ℝ V) (p : V × V) :
    graphCoordStraightened b p =
      toEuclideanCLM (𝕜 := ℂ) (diagonalStraightening ι) (graphCoord b p) :=
  rfl

variable [FiniteDimensional ℝ V]

/-- The diagonal straightening of the coordinates {name}`TauCeti.SymplecticForm.graphCoord`, a
linear symplectomorphism
$`(V \times V, \omega \ominus \omega) \simeq (\mathbb{C}^{n \oplus n}, \operatorname{Im} \langle \cdot, \cdot \rangle)`.
-/
private def graphCoordEquiv {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) :
    (V × V) ≃ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι) :=
  LinearEquiv.ofBijective (graphCoordStraightened b) <| by
    -- The map preserves the nondegenerate forms, so it is injective, and the dimensions agree.
    have hinj : Function.Injective (graphCoordStraightened b) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp ↦ (twistedProd ω ω).nondegenerate.1 p
        fun q ↦ ?_
      have h := mem_unitaryGroup_iff_inner_toEuclideanCLM.1
        (diagonalStraightening_mem_unitaryGroup (n := ι)) (graphCoord b p) (graphCoord b q)
      -- Nondegeneracy is stated for `toBilinForm`; `twistedProd ω ω p q` is its beta-redex.
      refine (im_inner_graphCoord ω hb p q).symm.trans ?_
      rw [← h]
      rw [graphCoordStraightened_apply] at hp
      simp [hp]
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
    rw [finrank_prod, finrank_eq_card_basis b, finrank_real_of_complex, finrank_euclideanSpace]
    simp only [Fintype.card_sum]
    ring

private theorem graphCoordEquiv_apply {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (p : V × V) :
    graphCoordEquiv ω hb p = toEuclideanCLM (𝕜 := ℂ) (diagonalStraightening ι) (graphCoord b p) :=
  (LinearEquiv.ofBijective_apply _ p).trans (graphCoordStraightened_apply b p)

/-- The linear map underlying {name}`TauCeti.SymplecticForm.graphCoordEquiv`. -/
private theorem graphCoordEquiv_toLinearMap {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) :
    (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι)) = graphCoordStraightened b :=
  LinearMap.ext fun p ↦ LinearEquiv.ofBijective_apply _ p

private theorem isSymplectomorphism_graphCoordEquiv {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) :
    IsSymplectomorphism (twistedProd ω ω) (imInnerSymplecticForm _) (graphCoordEquiv ω hb) :=
  isSymplectomorphism_iff.2 fun p q ↦ by
    rw [imInnerSymplecticForm_apply, graphCoordEquiv_apply, graphCoordEquiv_apply,
      mem_unitaryGroup_iff_inner_toEuclideanCLM.1 diagonalStraightening_mem_unitaryGroup,
      im_inner_graphCoord ω hb]

/-- The symplectomorphism {name}`TauCeti.SymplecticForm.graphCoordEquiv` carries the graph of a
linear map {lean}`A` preserving {lean}`ω` onto the straightened graph of its symplectic matrix,
framed by its unitary graph frame. -/
private theorem realImage_graphUnitaryFrame_toGLSymplectic {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (A : V →ₗ[ℝ] V)
    (hA : ∀ u v, ω (A u) (A v) = ω u v) :
    (GLSymplectic.graphUnitaryFrame (ω.toGLSymplectic hb A hA) :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ).realImage =
      A.graph.map (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι)) := by
  rw [GLSymplectic.realImage_graphUnitaryFrame, realImage_mul, coe_toGLSymplectic,
    ← map_graph_graphCoord, ← Submodule.map_comp, graphCoordEquiv_toLinearMap,
    graphCoordStraightened]

end Coordinates

/-! ### The Conley–Zehnder index as a Robbin–Salamon index -/

variable [FiniteDimensional ℝ V]

/-- *The Conley–Zehnder index is minus the Robbin–Salamon index of the graph relative to the
diagonal.* For a path {lean}`Ψ` of linear maps of a finite-dimensional symplectic vector space
$`(V, \omega)` preserving {lean}`ω`, the Conley–Zehnder index is
$`\operatorname{CZ}(\Psi) = -\mu(\operatorname{Gr} \Psi, \Delta)`, where $`\mu` is the
Robbin–Salamon index of the path of graphs of {lean}`Ψ` relative to the constant diagonal in
$`(V \times V, \omega \ominus \omega)`. The form $`\omega \ominus \omega` is
$`\omega \oplus (-\omega)`; by Robbin and Salamon's rule that negating the form negates the index,
which is not formalized here, in $`(-\omega) \oplus \omega` this would read
$`\operatorname{CZ}(\Psi) = \mu(\operatorname{Gr} \Psi, \Delta)`. -/
theorem conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath {A B : V →L[ℝ] V}
    (Ψ : Path A B) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    ω.conleyZehnderIndex Ψ hΨ =
      -(ω.graphLagrangianPath Ψ hΨ).pairMaslovIndex
        (LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω)) := by
  -- Read both indices through the unitary graph frames of the matrices of `Ψ` in a symplectic
  -- basis, which frame the images of the graphs under `TauCeti.SymplecticForm.graphCoordEquiv`.
  obtain ⟨m, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  have h1 : ∀ u v, ω ((LinearMap.id : V →ₗ[ℝ] V) u) ((LinearMap.id : V →ₗ[ℝ] V) v) = ω u v :=
    fun _ _ ↦ rfl
  -- The unitary graph frames of the matrices of `Ψ` frame the images of its graphs.
  have hgraph : ∀ t, ((ω.matrixPath hb Ψ hΨ).map GLSymplectic.continuous_graphUnitaryFrame t :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ).realImage =
        (ω.graphLagrangianPath Ψ hΨ t).map
          (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (Fin m ⊕ Fin m)) := fun t ↦ by
    rw [Path.map_coe, Function.comp_apply, matrixPath_apply, graphLagrangianPath_apply]
    exact realImage_graphUnitaryFrame_toGLSymplectic ω hb _ (hΨ t)
  -- The unitary graph frame of the identity frames the image of the diagonal.
  have hdiag : ∀ t, ((Path.refl (GLSymplectic.graphUnitaryFrame
      (ω.toGLSymplectic hb LinearMap.id h1))) t :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ).realImage =
          (LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω) t).map
            (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (Fin m ⊕ Fin m)) := fun t ↦ by
    rw [Path.refl_apply, LagrangianPath.const_apply]
    exact realImage_graphUnitaryFrame_toGLSymplectic ω hb _ h1
  -- The Souriau map of the graph frame of the identity is `1`.
  have hsouriau : (GLSymplectic.graphUnitaryFrame (1 : GLSymplectic (Fin m) ℝ) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *
        (GLSymplectic.graphUnitaryFrame (1 : GLSymplectic (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ = 1 := by
    simpa [coe_souriau] using congrArg Subtype.val GLSymplectic.souriau_graphUnitaryFrame_one
  rw [ω.conleyZehnderIndex_eq hb Ψ hΨ, GLSymplectic.conleyZehnderIndex_def,
    LagrangianPath.pairMaslovIndex_eq _ _ (graphCoordEquiv ω hb)
      (isSymplectomorphism_graphCoordEquiv ω hb) _ _ hgraph hdiag,
    toGLSymplectic_id, pairMaslovIndex_refl _ _ hsouriau]

end TauCeti.SymplecticForm
