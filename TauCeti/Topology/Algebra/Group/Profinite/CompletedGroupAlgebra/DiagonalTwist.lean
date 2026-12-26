/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Contragredient
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting modules over the completed group algebra by a matrix representation

Let $`R` be a compact, Hausdorff, totally disconnected commutative ring, such as $`\mathbb{Z}_p` or
the ring of integers $`O` of a finite extension of $`\mathbb{Q}_p`, let $`\Gamma` be a compact group
and let $`\rho`, a continuous monoid homomorphism from $`\Gamma` to
$`\operatorname{Matrix}(\iota, \iota, R)`, be a continuous representation on the free module
$`R^{\iota}` (its values are invertible, since $`\Gamma` is a group). Write $`\Lambda = R[[\Gamma]]`
for the completed group algebra.

The map $`\gamma \mapsto \rho(\gamma) \gamma`, sending $`\gamma` to the matrix with entries
$`\rho(\gamma)_{ij} \gamma`, is multiplicative and continuous, so it extends to a continuous
$`R`-algebra homomorphism $`\operatorname{matrixTwist}(\rho)` from $`\Lambda` to
$`\operatorname{Matrix}(\iota, \iota, \Lambda)`
({name}`TauCeti.completedGroupAlgebra.continuousLift`). For a $`\Lambda`-module $`N`, the *diagonal
twist* $`\operatorname{DiagonalTwist}(\rho, N)` is $`N^{\iota}` with $`x : \Lambda` acting through
the matrix $`\operatorname{matrixTwist}(\rho)(x)`. Reading $`N^{\iota}` as $`N \otimes_R R^{\iota}`,
the group element $`\gamma` acts by $`\gamma (m \otimes z) = \gamma m \otimes \rho(\gamma) z`: this
is the twist $`tw_{\rho}(N) = N \otimes_R R^{\iota}` of Coates–Fukaya–Kato– Sujatha–Venjakob,
through which characteristic elements are evaluated at representations and twisted Euler
characteristics are computed. The construction is algebraic: no topology on $`N` is needed, so it
applies to every $`\Lambda`-module.

The twist is an exact functor
({forward (full := TauCeti.completedGroupAlgebra.DiagonalTwist.map)}`DiagonalTwist.map`,
{forward (full := TauCeti.completedGroupAlgebra.DiagonalTwist.exact_map)}`DiagonalTwist.exact_map`),
commutes with products and direct sums, and sends free modules to free modules. The key case is
$`N = \Lambda`: for a group $`\Gamma` with continuous inversion, the untwisting
$`\gamma \otimes z \mapsto \gamma \otimes \rho(\gamma)^{-1} z` identifies the twisted module
$`\Lambda \otimes R^{\iota}` with the untwisted free module $`\Lambda^{\iota}`
({forward (full := TauCeti.completedGroupAlgebra.DiagonalTwist.untwist)}`DiagonalTwist.untwist`).
The untwisting itself is computed with the matrix twist by the contragredient representation
$`\gamma \mapsto \rho(\gamma^{-1})^T` ({name}`ContinuousMonoidHom.contragredient`), and its inverse
with $`\operatorname{matrixTwist}(\rho)`. Consequently, for a basis $`(b_k)` of $`N`, the vectors
$`b_k \otimes e_i` form a basis of $`\operatorname{DiagonalTwist}(\rho, N)`
({forward (full := TauCeti.completedGroupAlgebra.DiagonalTwist.basis)}`DiagonalTwist.basis`); in
particular the twist of $`\Lambda^m` is free of rank $`m \cdot |\iota|`.

## Main definitions

* $`\operatorname{matrixTwist}(\rho)`: the continuous $`R`-algebra homomorphism
  {forward_lean}`Λ → Matrix ι ι Λ` with $`\gamma \mapsto \rho(\gamma) \gamma`.
* $`\operatorname{DiagonalTwist}(\rho, N)`: the diagonal twist of a $`\Lambda`-module $`N`.
* {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.map`: the twist of a $`\Lambda`-linear map.
* {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.untwist`: the isomorphism
  $`tw_{\rho}(\Lambda) \simeq \Lambda^{\iota}`.
* {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.basis`: the basis $`b_k \otimes e_i` of the
  twist of a free module with basis $`b`.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.matrixTwist_of`,
  {forward (full := TauCeti.completedGroupAlgebra.continuous_matrixTwist)}`continuous_matrixTwist`,
  {forward (full := TauCeti.completedGroupAlgebra.eq_matrixTwist)}`eq_matrixTwist`:
  $`\operatorname{matrixTwist}(\rho)` sends $`\gamma` to $`\rho(\gamma) \gamma`, is continuous, and
  is the only continuous $`R`-algebra homomorphism doing so. For the trivial representation it is
  the scalar embedding
  ({forward (full := TauCeti.completedGroupAlgebra.matrixTwist_one)}`matrixTwist_one`).
* {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.coord_of_smul`: the diagonal action
  $`\gamma (m \otimes z) = \gamma m \otimes \rho(\gamma) z` in coordinates.
* {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.exact_map`: twisting preserves exact
  sequences.
* {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.piEquiv`,
  {forward}`TauCeti.completedGroupAlgebra.DiagonalTwist.finsuppEquiv`: twisting commutes with
  products and direct sums.
* The instances {name}`Module.Free` and {name}`Module.Finite`: the twist of a free, respectively
  finitely generated, $`\Lambda`-module is free, respectively finitely generated.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha and O. Venjakob, *The $`\operatorname{GL}_2` main
  conjecture for elliptic curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §3,
  (13) and Lemma 3.2.
-/

public section

open Matrix.Module

namespace TauCeti

namespace completedGroupAlgebra

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R] {Γ : Type v} [Group Γ]
  [TopologicalSpace Γ] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- *The diagonal twist* $`tw_{\rho}(N) = N \otimes_R R^{\iota}` of a module {lean}`N` over the
completed group algebra by a continuous representation {lean}`ρ : Γ →ₜ* Matrix ι ι R`. Its elements
are coordinate vectors $`N^{\iota}` ({forward}`DiagonalTwist.coord`), on which $`x : R[[\Gamma]]`
acts through the matrix $`\operatorname{matrixTwist}(\rho)(x)`
({forward}`DiagonalTwist.coord_smul`), so that a group element acts diagonally,
$`\gamma (m \otimes z) = \gamma m \otimes \rho(\gamma) z` ({forward}`DiagonalTwist.coord_of_smul`).
-/
@[ext]
structure DiagonalTwist (ρ : Γ →ₜ* Matrix ι ι R) (N : Type*) where
  /-- The element of the twist with the given coordinates. -/
  ofCoord ::
  /-- The coordinates of an element of the twist. -/
  coord : ι → N

namespace DiagonalTwist

variable {ρ : Γ →ₜ* Matrix ι ι R} {N : Type*}

@[simp]
theorem coord_ofCoord (v : ι → N) : (ofCoord v : DiagonalTwist ρ N).coord = v :=
  (rfl)

@[simp]
theorem ofCoord_coord (v : DiagonalTwist ρ N) : ofCoord v.coord = v :=
  (rfl)

variable [AddCommGroup N]

instance : AddCommGroup (DiagonalTwist ρ N) :=
  Equiv.addCommGroup ⟨coord, ofCoord, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem coord_zero : (0 : DiagonalTwist ρ N).coord = 0 :=
  (rfl)

@[simp]
theorem coord_add (v w : DiagonalTwist ρ N) : (v + w).coord = v.coord + w.coord :=
  (rfl)

@[simp]
theorem coord_neg (v : DiagonalTwist ρ N) : (-v).coord = -v.coord :=
  (rfl)

@[simp]
theorem coord_sub (v w : DiagonalTwist ρ N) : (v - w).coord = v.coord - w.coord :=
  (rfl)

@[simp]
theorem coord_sum {α : Type*} (s : Finset α) (f : α → DiagonalTwist ρ N) :
    (∑ a ∈ s, f a).coord = ∑ a ∈ s, (f a).coord :=
  map_sum (⟨⟨coord, rfl⟩, fun _ _ ↦ rfl⟩ : DiagonalTwist ρ N →+ (ι → N)) f s

end DiagonalTwist

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ]

section MatrixTwist

/-- The group elements twisted by a matrix representation, $`\gamma \mapsto \rho(\gamma) \gamma`, as
a homomorphism into the matrices over the completed group algebra. -/
private noncomputable def twistedMatrixOf (ρ : Γ →ₜ* Matrix ι ι R) :
    Γ →* Matrix ι ι (completedGroupAlgebra R Γ) where
  toFun γ := (ρ γ).map (· • of R Γ γ)
  map_one' := by
    ext i j
    rw [map_one, map_one, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' γ δ := by
    ext i j
    simp only [map_mul, Matrix.map_apply, Matrix.mul_apply, Finset.sum_smul, smul_mul_smul_comm]

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] in
private theorem twistedMatrixOf_apply (ρ : Γ →ₜ* Matrix ι ι R) (γ : Γ) :
    twistedMatrixOf ρ γ = (ρ γ).map (· • of R Γ γ) :=
  (rfl)

omit [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] [CompactSpace Γ] in
private theorem continuous_twistedMatrixOf (ρ : Γ →ₜ* Matrix ι ι R) :
    Continuous (twistedMatrixOf ρ) :=
  continuous_matrix fun i j ↦ (ρ.continuous.matrix_elem i j).smul (continuous_of R Γ)

omit [Fintype ι] [DecidableEq ι] in
/-- The matrices over the completed group algebra form a compact module. -/
private theorem isCompactModule_matrix :
    IsCompactModule R (Matrix ι ι (completedGroupAlgebra R Γ)) :=
  IsCompactModule.pi fun _ ↦ IsCompactModule.pi fun _ ↦ isCompactModule R Γ

/-- *The matrix twist.* For a continuous representation {lean}`ρ : Γ →ₜ* Matrix ι ι R`, the
continuous {lean}`R`-algebra homomorphism
$`R[[\Gamma]] \to \operatorname{Matrix}(\iota, \iota, R[[\Gamma]])` sending each group element
$`\gamma` to the matrix $`\rho(\gamma) \gamma` with entries $`\rho(\gamma)_{ij} \gamma`
({forward}`matrixTwist_of`). It is continuous ({forward}`continuous_matrixTwist`) and is the only
continuous {lean}`R`-algebra homomorphism with these values ({forward}`eq_matrixTwist`). -/
noncomputable def matrixTwist (ρ : Γ →ₜ* Matrix ι ι R) :
    completedGroupAlgebra R Γ →ₐ[R] Matrix ι ι (completedGroupAlgebra R Γ) :=
  continuousLift isCompactModule_matrix (twistedMatrixOf ρ) (continuous_twistedMatrixOf ρ)

/-- The matrix twist sends the group element {lean}`γ` to $`\rho(\gamma) \gamma`. -/
@[simp]
theorem matrixTwist_of (ρ : Γ →ₜ* Matrix ι ι R) (γ : Γ) :
    matrixTwist ρ (of R Γ γ) = (ρ γ).map (· • of R Γ γ) := by
  rw [matrixTwist, continuousLift_of, twistedMatrixOf_apply]

/-- The matrix twist is continuous. -/
theorem continuous_matrixTwist (ρ : Γ →ₜ* Matrix ι ι R) : Continuous (matrixTwist ρ) :=
  continuous_continuousLift _ _ _

/-- *Uniqueness of the matrix twist.* A continuous {lean}`R`-algebra homomorphism
$`R[[\Gamma]] \to \operatorname{Matrix}(\iota, \iota, R[[\Gamma]])` sending every group element
$`\gamma` to $`\rho(\gamma) \gamma` is the matrix twist. -/
theorem eq_matrixTwist (ρ : Γ →ₜ* Matrix ι ι R)
    {φ : completedGroupAlgebra R Γ →ₐ[R] Matrix ι ι (completedGroupAlgebra R Γ)}
    (hφ : Continuous φ) (h : ∀ γ : Γ, φ (of R Γ γ) = (ρ γ).map (· • of R Γ γ)) :
    φ = matrixTwist ρ :=
  eq_continuousLift _ _ _ hφ h

/-- The matrix twist by the trivial representation is the scalar embedding $`x \mapsto x \cdot 1`.
-/
@[simp]
theorem matrixTwist_one :
    matrixTwist (1 : Γ →ₜ* Matrix ι ι R) = Matrix.scalarAlgHom ι R := by
  refine (eq_matrixTwist _ (continuous_matrix fun i j ↦ ?_) fun γ ↦ ?_).symm
  · simp only [Matrix.scalarAlgHom_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    exacts [continuous_id, continuous_const]
  · ext i j
    by_cases h : i = j <;> simp [h]

end MatrixTwist

section Contragredient

/-- A sum of composites of entries of two matrix twists,
$`\sum_j (\tau\text{-twist of } (\sigma\text{-twist of } y)_{p_j})_{q_j}`, is $`c \cdot y` as soon
as the corresponding sum $`\sum_j \sigma(\gamma)_{p_j} \tau(\gamma)_{q_j}` of products of matrix
entries is {lean}`c` for every $`\gamma`: both sides are continuous and {lean}`R`-linear in
{lean}`y`, and they agree on the group elements. -/
private theorem sum_matrixTwist_matrixTwist (σ τ : Γ →ₜ* Matrix ι ι R) (p q : ι → ι × ι) (c : R)
    (h : ∀ γ : Γ, ∑ j, σ γ (p j).1 (p j).2 * τ γ (q j).1 (q j).2 = c)
    (y : completedGroupAlgebra R Γ) :
    ∑ j, matrixTwist τ (matrixTwist σ y (p j).1 (p j).2) (q j).1 (q j).2 = c • y := by
  let f : completedGroupAlgebra R Γ →ₗ[R] completedGroupAlgebra R Γ :=
    ∑ j, Matrix.entryLinearMap R _ (q j).1 (q j).2 ∘ₗ (matrixTwist τ).toLinearMap ∘ₗ
      Matrix.entryLinearMap R _ (p j).1 (p j).2 ∘ₗ (matrixTwist σ).toLinearMap
  have hf (x : completedGroupAlgebra R Γ) :
      f x = ∑ j, matrixTwist τ (matrixTwist σ x (p j).1 (p j).2) (q j).1 (q j).2 := by
    simp [f]
  have hcont : Continuous f := by
    rw [show (f : _ → _) = _ from funext hf]
    exact continuous_finsetSum _ fun j _ ↦ ((continuous_matrixTwist τ).matrix_elem _ _).comp
      ((continuous_matrixTwist σ).matrix_elem _ _)
  have hfc := linearMap_ext_of_continuous (g := c • LinearMap.id) hcont (continuous_const_smul c)
    fun γ ↦ by
      simp only [hf, matrixTwist_of, Matrix.map_apply, map_smul, Matrix.smul_apply, smul_smul]
      rw [← Finset.sum_smul, h, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← hf, hfc, LinearMap.smul_apply, LinearMap.id_apply]

variable [ContinuousInv Γ]

/-- Twisting by the contragredient and then by {lean}`ρ`, and summing over the inner column, is the
identity matrix: on $`\gamma` it is $`(\rho(\gamma) \rho(\gamma^{-1}))_{mi} \gamma`. -/
private theorem sum_matrixTwist_matrixTwist_contragredient (ρ : Γ →ₜ* Matrix ι ι R)
    (y : completedGroupAlgebra R Γ) (i m : ι) :
    ∑ j, matrixTwist ρ (matrixTwist ρ.contragredient y i j) m j = if m = i then y else 0 := by
  refine (sum_matrixTwist_matrixTwist ρ.contragredient ρ (fun j ↦ (i, j)) (fun j ↦ (m, j))
    ((1 : Matrix ι ι R) m i) (fun γ ↦ ?_) y).trans ?_
  · rw [← map_one ρ, ← mul_inv_cancel γ, map_mul, Matrix.mul_apply]
    simp only [ContinuousMonoidHom.contragredient_apply, Matrix.transpose_apply, mul_comm]
  · rw [Matrix.one_apply]
    split_ifs <;> simp

/-- Twisting by {lean}`ρ` and then by the contragredient, and summing over the inner row, is the
identity matrix: on $`\gamma` it is $`(\rho(\gamma^{-1}) \rho(\gamma))_{jk} \gamma`. -/
private theorem sum_matrixTwist_contragredient_matrixTwist (ρ : Γ →ₜ* Matrix ι ι R)
    (y : completedGroupAlgebra R Γ) (j k : ι) :
    ∑ i, matrixTwist ρ.contragredient (matrixTwist ρ y i k) i j = if j = k then y else 0 := by
  refine (sum_matrixTwist_matrixTwist ρ ρ.contragredient (fun i ↦ (i, k)) (fun i ↦ (i, j))
    ((1 : Matrix ι ι R) j k) (fun γ ↦ ?_) y).trans ?_
  · rw [← map_one ρ, ← inv_mul_cancel γ, map_mul, Matrix.mul_apply]
    simp only [ContinuousMonoidHom.contragredient_apply, Matrix.transpose_apply, mul_comm]
  · rw [Matrix.one_apply]
    split_ifs <;> simp

end Contragredient

namespace DiagonalTwist

variable (ρ : Γ →ₜ* Matrix ι ι R) (N : Type*) [AddCommGroup N]
  [Module (completedGroupAlgebra R Γ) N]

/-- The module structure of the diagonal twist: $`x` acts through the matrix
$`\operatorname{matrixTwist}(\rho)(x)`. -/
noncomputable instance : Module (completedGroupAlgebra R Γ) (DiagonalTwist ρ N) :=
  letI : Module (completedGroupAlgebra R Γ) (ι → N) :=
    Module.compHom (ι → N) (matrixTwist ρ).toRingHom
  AddEquiv.module _ ⟨⟨coord, ofCoord, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

variable {ρ N}

/-- {lean}`x` acts on the coordinates through the matrix {lean}`matrixTwist ρ x`. -/
@[simp]
theorem coord_smul (x : completedGroupAlgebra R Γ) (v : DiagonalTwist ρ N) (i : ι) :
    (x • v).coord i = ∑ j, matrixTwist ρ x i j • v.coord j :=
  (rfl)

/-- *The diagonal action.* The group element {lean}`γ` acts by
$`\gamma (m \otimes z) = \gamma m \otimes \rho(\gamma) z`: the {lean}`i`th coordinate of
$`\gamma \cdot v` is $`\sum_j \rho(\gamma)_{ij} (\gamma v_j)`. -/
theorem coord_of_smul (γ : Γ) (v : DiagonalTwist ρ N) (i : ι) :
    (of R Γ γ • v).coord i = ∑ j, (ρ γ i j • of R Γ γ) • v.coord j := by
  simp

variable {P Q : Type*} [AddCommGroup P] [Module (completedGroupAlgebra R Γ) P] [AddCommGroup Q]
  [Module (completedGroupAlgebra R Γ) Q]

variable (ρ) in
/-- *Functoriality of the twist.* A $`\Lambda`-linear map $`f : N \to P` induces $`f \otimes id` on
the twists, applying {lean}`f` to every coordinate. -/
def map (f : N →ₗ[completedGroupAlgebra R Γ] P) :
    DiagonalTwist ρ N →ₗ[completedGroupAlgebra R Γ] DiagonalTwist ρ P where
  toFun v := ofCoord (f ∘ v.coord)
  map_add' v w := by ext; simp
  map_smul' x v := by ext; simp [map_sum, map_smul]

@[simp]
theorem coord_map (f : N →ₗ[completedGroupAlgebra R Γ] P) (v : DiagonalTwist ρ N) (i : ι) :
    (map ρ f v).coord i = f (v.coord i) :=
  (rfl)

variable (ρ N) in
@[simp]
theorem map_id : map ρ (LinearMap.id : N →ₗ[completedGroupAlgebra R Γ] N) = LinearMap.id :=
  (rfl)

theorem map_comp (g : P →ₗ[completedGroupAlgebra R Γ] Q) (f : N →ₗ[completedGroupAlgebra R Γ] P) :
    map ρ (g ∘ₗ f) = map ρ g ∘ₗ map ρ f :=
  (rfl)

variable (ρ) in
/-- The twist of a $`\Lambda`-linear isomorphism. -/
noncomputable def mapEquiv (e : N ≃ₗ[completedGroupAlgebra R Γ] P) :
    DiagonalTwist ρ N ≃ₗ[completedGroupAlgebra R Γ] DiagonalTwist ρ P :=
  LinearEquiv.ofLinearMap (map ρ e.toLinearMap) (map ρ e.symm.toLinearMap)
    (by ext; simp) (by ext; simp)

@[simp]
theorem mapEquiv_symm (e : N ≃ₗ[completedGroupAlgebra R Γ] P) :
    (mapEquiv ρ e).symm = mapEquiv ρ e.symm :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem coord_mapEquiv (e : N ≃ₗ[completedGroupAlgebra R Γ] P) (v : DiagonalTwist ρ N) (i : ι) :
    (mapEquiv ρ e v).coord i = e (v.coord i) :=
  (rfl)

/-- *Twisting is exact.* -/
theorem exact_map {f : N →ₗ[completedGroupAlgebra R Γ] P} {g : P →ₗ[completedGroupAlgebra R Γ] Q}
    (h : Function.Exact f g) : Function.Exact (map ρ f) (map ρ g) := by
  intro v
  constructor
  · intro hv
    choose u hu using fun i ↦ (h (v.coord i)).1 (by simpa using congr(($hv).coord i))
    exact ⟨ofCoord u, by ext i; simp [hu]⟩
  · rintro ⟨u, rfl⟩
    ext i
    simp [h.apply_apply_eq_zero]

/-- Twisting preserves injectivity. -/
theorem map_injective {f : N →ₗ[completedGroupAlgebra R Γ] P} (hf : Function.Injective f) :
    Function.Injective (map ρ f) := fun v w h ↦
  DiagonalTwist.ext <| funext fun i ↦ hf <| by simpa using congr(($h).coord i)

/-- Twisting preserves surjectivity. -/
theorem map_surjective {f : N →ₗ[completedGroupAlgebra R Γ] P} (hf : Function.Surjective f) :
    Function.Surjective (map ρ f) := fun w ↦ by
  choose u hu using fun i ↦ hf (w.coord i)
  exact ⟨ofCoord u, by ext i; simp [hu]⟩

variable (ρ) in
/-- *Twisting commutes with products:* $`tw_{\rho}(\prod_k N_k) \simeq \prod_k tw_{\rho}(N_k)`. -/
def piEquiv {κ : Type*} (N : κ → Type*) [∀ k, AddCommGroup (N k)]
    [∀ k, Module (completedGroupAlgebra R Γ) (N k)] :
    DiagonalTwist ρ (∀ k, N k) ≃ₗ[completedGroupAlgebra R Γ] ∀ k, DiagonalTwist ρ (N k) where
  toFun v k := ofCoord fun i ↦ v.coord i k
  invFun w := ofCoord fun i k ↦ (w k).coord i
  map_add' v w := by ext; simp
  map_smul' x v := by ext; simp [Finset.sum_apply]
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coord_piEquiv_apply {κ : Type*} {N : κ → Type*} [∀ k, AddCommGroup (N k)]
    [∀ k, Module (completedGroupAlgebra R Γ) (N k)] (v : DiagonalTwist ρ (∀ k, N k)) (k : κ)
    (i : ι) : (piEquiv ρ N v k).coord i = v.coord i k :=
  (rfl)

@[simp]
theorem coord_piEquiv_symm_apply {κ : Type*} {N : κ → Type*} [∀ k, AddCommGroup (N k)]
    [∀ k, Module (completedGroupAlgebra R Γ) (N k)] (w : ∀ k, DiagonalTwist ρ (N k)) (i : ι)
    (k : κ) : ((piEquiv ρ N).symm w).coord i k = (w k).coord i :=
  (rfl)

variable (ρ N) in
/-- *Twisting commutes with direct sums:* $`tw_{\rho}(N^{\kappa}) \simeq tw_{\rho}(N)^{\kappa}`. An
element of the twist with coordinates $`v_i` (finitely supported functions from $`\kappa` to $`N`)
goes to the finitely supported family $`k \mapsto (v_i(k))_i`. -/
noncomputable def finsuppEquiv (κ : Type*) :
    DiagonalTwist ρ (κ →₀ N) ≃ₗ[completedGroupAlgebra R Γ] κ →₀ DiagonalTwist ρ N where
  toFun v := ∑ i, (v.coord i).mapRange (fun n ↦ ofCoord (Pi.single i n)) (by ext; simp)
  invFun w := ofCoord fun i ↦ w.mapRange (fun t ↦ t.coord i) rfl
  map_add' v w := by
    ext k j
    simp [sum_apply, Pi.single_apply, Finset.sum_apply]
  map_smul' x v := by
    ext k j
    simp [sum_apply, Pi.single_apply, Finset.sum_apply]
  left_inv v := by
    ext i k
    simp [sum_apply, Pi.single_apply, Finset.sum_apply]
  right_inv w := by
    ext k j
    simp [sum_apply, Pi.single_apply, Finset.sum_apply]

@[simp]
theorem coord_finsuppEquiv_symm_apply {κ : Type*} (w : κ →₀ DiagonalTwist ρ N) (i : ι) :
    ((finsuppEquiv ρ N κ).symm w).coord i = w.mapRange (fun t ↦ t.coord i) rfl :=
  (rfl)

@[simp]
theorem coord_finsuppEquiv_apply {κ : Type*} (v : DiagonalTwist ρ (κ →₀ N)) (k : κ) (i : ι) :
    (finsuppEquiv ρ N κ v k).coord i = v.coord i k := by
  simp [finsuppEquiv, sum_apply, Pi.single_apply, Finset.sum_apply]

section Untwist

variable (ρ) in
/-- The inverse of the untwisting: $`a \mapsto \sum_j a_j \cdot e_j`, for the standard vectors
$`e_j` of the twist of $`\Lambda`. -/
private noncomputable def twistBasisMap :
    (ι → completedGroupAlgebra R Γ) →ₗ[completedGroupAlgebra R Γ]
      DiagonalTwist ρ (completedGroupAlgebra R Γ) :=
  Fintype.linearCombination _ fun j ↦ ofCoord (Pi.single j 1)

private theorem coord_twistBasisMap (a : ι → completedGroupAlgebra R Γ) (m : ι) :
    (twistBasisMap ρ a).coord m = ∑ j, matrixTwist ρ (a j) m j := by
  simp [twistBasisMap, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply]

variable [ContinuousInv Γ]

variable (ρ) in
/-- *The untwisting isomorphism* $`tw_{\rho}(\Lambda) \simeq \Lambda^{\iota}`,
$`\gamma \otimes z \mapsto \gamma \otimes \rho(\gamma)^{-1} z`, inverse to the twist
$`\gamma e_j \mapsto \gamma \otimes \rho(\gamma) e_j`. The $`j`th entry of the image of $`v` is
$`\sum_i (\operatorname{matrixTwist}(\operatorname{contragredient}(\rho))(v_i))_{ij}`, computed with
the contragredient $`\gamma \mapsto \rho(\gamma^{-1})^T` ({forward}`untwist_apply`), and the
standard vector $`e_j` of the twist goes to the standard vector $`e_j` of $`\Lambda^{\iota}`
({forward}`untwist_ofCoord_single`); conversely $`a : \Lambda^{\iota}` goes to the element of the
twist with coordinates $`\sum_j (\operatorname{matrixTwist}(\rho)(a_j))_{mj}`
({forward}`coord_untwist_symm_apply`). -/
noncomputable def untwist :
    DiagonalTwist ρ (completedGroupAlgebra R Γ) ≃ₗ[completedGroupAlgebra R Γ]
      (ι → completedGroupAlgebra R Γ) :=
  LinearEquiv.symm
    { twistBasisMap ρ with
      invFun v j := ∑ i, matrixTwist ρ.contragredient (v.coord i) i j
      left_inv a := by
        funext j
        simp only [coord_twistBasisMap, LinearMap.toFun_eq_coe, map_sum, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp [sum_matrixTwist_contragredient_matrixTwist]
      right_inv v := by
        refine DiagonalTwist.ext (funext fun m ↦ ?_)
        simp only [coord_twistBasisMap, LinearMap.toFun_eq_coe, map_sum, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp [sum_matrixTwist_matrixTwist_contragredient] }

@[simp]
theorem untwist_apply (v : DiagonalTwist ρ (completedGroupAlgebra R Γ)) (j : ι) :
    untwist ρ v j = ∑ i, matrixTwist ρ.contragredient (v.coord i) i j :=
  (rfl)

@[simp]
theorem coord_untwist_symm_apply (a : ι → completedGroupAlgebra R Γ) (m : ι) :
    ((untwist ρ).symm a).coord m = ∑ j, matrixTwist ρ (a j) m j :=
  coord_twistBasisMap a m

/-- The inverse of the untwisting sends the standard vector $`e_j` of $`\Lambda^{\iota}` to the
standard vector $`e_j` of the twist. -/
@[simp]
theorem untwist_symm_single (j : ι) :
    (untwist ρ).symm (Pi.single j 1) = ofCoord (Pi.single j 1) := by
  refine DiagonalTwist.ext (funext fun m ↦ ?_)
  rw [coord_untwist_symm_apply, Fintype.sum_eq_single j fun c hc ↦ by simp [hc]]
  simp [Pi.single_apply, Matrix.one_apply]

@[simp]
theorem untwist_ofCoord_single (j : ι) :
    untwist ρ (ofCoord (Pi.single j 1)) = Pi.single j 1 := by
  rw [← untwist_symm_single, LinearEquiv.apply_symm_apply]

variable (ρ) in
/-- *The twist of a free module is free.* For a basis $`(b_k)` of {lean}`N`, the vectors
$`b_k \otimes e_i`, with coordinates {name}`Pi.single` of $`i` and $`b(k)`, form a basis of the
twist ({forward}`basis_apply`). -/
noncomputable def basis {κ : Type*} (b : Module.Basis κ (completedGroupAlgebra R Γ) N) :
    Module.Basis (κ × ι) (completedGroupAlgebra R Γ) (DiagonalTwist ρ N) :=
  .ofRepr <| mapEquiv ρ b.repr ≪≫ₗ finsuppEquiv ρ _ κ ≪≫ₗ
    Finsupp.mapRange.linearEquiv (untwist ρ ≪≫ₗ (Finsupp.linearEquivFunOnFinite _ _ ι).symm) ≪≫ₗ
    (Finsupp.curryLinearEquiv _).symm

@[simp]
theorem basis_apply {κ : Type*} (b : Module.Basis κ (completedGroupAlgebra R Γ) N) (k : κ)
    (i : ι) : basis ρ b (k, i) = ofCoord (Pi.single i (b k)) := by
  rw [basis, Module.Basis.coe_ofRepr]
  refine DiagonalTwist.ext (funext fun i' ↦ ?_)
  simp [Pi.single_apply, ite_smul]

instance [Module.Free (completedGroupAlgebra R Γ) N] :
    Module.Free (completedGroupAlgebra R Γ) (DiagonalTwist ρ N) :=
  .of_basis (basis ρ (Module.Free.chooseBasis _ N))

instance [Module.Finite (completedGroupAlgebra R Γ) N] :
    Module.Finite (completedGroupAlgebra R Γ) (DiagonalTwist ρ N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (completedGroupAlgebra R Γ) N
  have : Module.Finite (completedGroupAlgebra R Γ)
      (DiagonalTwist ρ (Fin n → completedGroupAlgebra R Γ)) :=
    .of_basis (basis ρ (Pi.basisFun _ (Fin n)))
  exact .of_surjective (map ρ f) (map_surjective hf)

end Untwist

end DiagonalTwist

end completedGroupAlgebra

end TauCeti
