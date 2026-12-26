/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.RingTheory.NovikovModule.Topology
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairings of completed combinations into the Novikov ring

Let $`M_1 = \operatorname{NovikovModule}(R, F_1)` and $`M_2 = \operatorname{NovikovModule}(R, F_2)`
be completed combinations on finite unions $`\Sigma i, P_1 i` and $`\Sigma j, P_2 j` of torsors
under a commutative group $`H`, indexed by finite types $`\iota_1` and $`\iota_2`, with equivariant
potentials $`F(h +_v p) = F(p) - N(h)`, and fix reference generators $`r_1`, $`r_2`. Each is a
finite free module over the Novikov ring $`\Lambda = \operatorname{NovikovSeries}(R, H, N)`, with
the basis of reference generators ({name}`TauCeti.NovikovModule.basis`).

A matrix $`G \in \operatorname{Matrix}(\iota_1, \iota_2, \Lambda)` defines a product kernel from
$`M_1 \times M_2` into the completed combinations of the single orbit {forward_lean}`Σ _ : Unit, H`
with potential $`\langle(), h\rangle \mapsto -N h`, whose coordinate at the reference generator $`0`
identifies them with $`\Lambda`. Its coefficient on generators $`p_1`, $`p_2` in the orbits $`i`,
$`j` and on the output $`\langle(), C\rangle` is the coefficient of $`G(i, j)` at
$`C - (p_1 -_v r_1(i)) - (p_2 -_v r_2(j))`; for a constant entry $`G(i, j) = g` this is $`g` when
$`C` is the sum of the two displacements and $`0` otherwise. The product of this kernel
({name}`TauCeti.NovikovModule.novikovProductOfMatrix`) read in that coordinate is the
$`\Lambda`-bilinear pairing of $`G`, {forward}`TauCeti.NovikovModule.novikovPairingOfMatrix`, a map
$`M_1 \to \operatorname{Hom}_{\Lambda}(M_2, \Lambda)`, given in reference coordinates by
$`\langle a, b\rangle = \sum_i \sum_j a_i b_j G_{ij}`.

* *Gram matrix.* The pairing of the reference basis vectors $`i` and $`j` is $`G(i, j)`, so the Gram
  matrix of the pairing in the reference bases is $`G`
  ({forward}`TauCeti.NovikovModule.toMatrix₂_novikovPairingOfMatrix`), and every $`\Lambda`-bilinear
  pairing of $`M_1` and $`M_2` into $`\Lambda` is the pairing of its Gram matrix
  ({forward}`TauCeti.NovikovModule.eq_novikovPairingOfMatrix`). Indeed the pairing of $`G` is
  Mathlib's bilinear map {name}`Matrix.toLinearMap₂` of $`G` in the reference bases
  ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_eq_toLinearMap₂`), and through the
  coordinates it is the bilinear form $`(v, w) \mapsto v \cdot (G w)` of Mathlib's
  {name}`Matrix.toLinearMap₂'` ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_eq_compl₁₂`).
  For a constant Gram matrix $`g`, on generators
  $`\langle e_i e^h, f_j e^{h'}\rangle = g(i, j) e^{h + h'}`
  ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_map_algebraMap_single_single`), and the
  flipped pairing is the pairing of the transposed matrix
  ({forward}`TauCeti.NovikovModule.flip_novikovPairingOfMatrix`).
* *Perfectness.* For a commutative ring $`R` and a square matrix $`G`
  ($`\iota_1 = \iota_2 = \iota`), the pairing of $`G` is perfect, that is, both maps
  $`M_1 \to \operatorname{Dual}(\Lambda, M_2)` and $`M_2 \to \operatorname{Dual}(\Lambda, M_1)` are
  bijective, exactly when $`\det G` is a unit of $`\Lambda`
  ({forward}`TauCeti.NovikovModule.isPerfPair_novikovPairingOfMatrix_iff`). In particular the
  pairing of a constant Gram matrix $`g \in \operatorname{Matrix}(\iota, \iota, R)` is perfect
  exactly when $`\det g` is a unit of $`R`
  ({forward}`TauCeti.NovikovModule.isPerfPair_novikovPairingOfMatrix_map_algebraMap_iff`), so the
  invertible rational Gram matrix of a perfect pairing of graded rational vector spaces in a basis
  stays perfect over the Novikov ring.
* *Filtration shift and continuity.* If every entry $`G(i, j)` lies in the period filtration at
  level $`c - F_1(r_1(i)) - F_2(r_2(j))`, the pairing sends combinations vanishing above the
  potentials $`D_1` and $`D_2` to series vanishing below the period $`c - D_1 - D_2`
  ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_mem_periodFiltration`); for a constant
  Gram matrix and reference generators of potential $`0` this holds with $`c = 0`
  ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_map_algebraMap_mem_periodFiltration`). The
  pairing is jointly continuous
  ({forward}`TauCeti.NovikovModule.continuous_novikovPairingOfMatrix`).
* *Degree.* For degrees $`d_1`, $`d_2` on the generators with $`d(h +_v p) = \delta(h) + d(p)` for a
  homomorphism $`\delta : H \to D`, if each entry $`G(i, j)` is homogeneous of degree
  $`d_1(r_1(i)) + d_2(r_2(j)) - n`, then the pairing of homogeneous combinations of degrees $`k` and
  $`l` is homogeneous of degree $`k + l - n`
  ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_mem_gradeBy`). For a constant Gram matrix
  this asks that $`g(i, j)` vanish unless $`d_1(r_1(i)) + d_2(r_2(j)) = n`, as for a pairing of
  graded vector spaces of degree $`-n`
  ({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_map_algebraMap_mem_gradeBy`).

For the completed state module of a closed symplectic manifold $`X`, the generators are
$`\Sigma_{b : B} H_2(X; \mathbb{Z})` for a homogeneous basis $`B` of the rational cohomology, with
potential $`\langle b, A\rangle \mapsto -\omega(A)`, degree
$`\langle b, A\rangle \mapsto \deg b + 2 c_1(A)` and reference generators $`\langle b, 0\rangle`,
and the Poincaré pairing has a constant invertible Gram matrix of degree $`-\dim_{\mathbb{R}} X`.
Its extension to the completed state module is then a perfect $`\Lambda_{\omega}`-bilinear pairing
into the Novikov ring which lowers the degree by $`\dim_{\mathbb{R}} X`; this is the duality through
which the quantum product is defined from three-point invariants.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 11.1,
  on the quantum cohomology ring and the extension of the Poincaré pairing to Novikov coefficients.
-/

public section

noncomputable section

namespace TauCeti.NovikovModule

section Pairing

variable {R H : Type*} [AddCommGroup H] {N : H →+ ℝ}

/-- The potential $`\langle(), h\rangle \mapsto -N h` of the single orbit {lean}`Σ _ : Unit, H` is
equivariant. -/
private theorem neg_period_vadd (u : Unit) (h p : H) :
    -N (⟨u, h +ᵥ p⟩ : Σ _ : Unit, H).2 = -N (⟨u, p⟩ : Σ _ : Unit, H).2 - N h := by
  simp only [vadd_eq_add, map_add]
  ring

section General

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ j, AddTorsor H (P₂ j)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₂ : (Σ j, P₂ j) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₂ : ∀ j h (p : P₂ j), F₂ ⟨j, h +ᵥ p⟩ = F₂ ⟨j, p⟩ - N h)
  (r₁ : ∀ i, P₁ i) (r₂ : ∀ j, P₂ j)

section CommSemiring

variable [CommSemiring R]

/-- *The Novikov pairing of a matrix.* For a matrix {lean}`G` of Novikov series indexed by the
orbits of two completed modules with reference generators {lean}`r₁` and {lean}`r₂`, this is the
product of the kernel of the matrix $`(i, j, ()) \mapsto G i j`
({name}`TauCeti.NovikovModule.novikovProductOfMatrix`) into the completed combinations of the single
orbit {lean}`Σ _ : Unit, H` with potential $`\langle(), h\rangle \mapsto -N h`, read in the
coordinate at the reference generator $`0`, which identifies them with the Novikov ring. It is
bilinear over the Novikov ring for the module structures of {name}`TauCeti.NovikovModule.module`,
and in reference coordinates it is $`\langle a, b\rangle = \sum_i \sum_j a_i b_j G_{ij}`
({forward}`TauCeti.NovikovModule.novikovPairingOfMatrix_apply`). -/
def novikovPairingOfMatrix (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    NovikovModule R F₁ →ₗ[NovikovSeries R H N] NovikovModule R F₂ →ₗ[NovikovSeries R H N]
      NovikovSeries R H N :=
  letI := module (R := R) hF₁
  letI := module (R := R) hF₂
  letI := module (R := R) (F := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd
  (novikovProductOfMatrix hF₁ hF₂ (F₀ := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd
      r₁ r₂ (fun _ => (0 : H)) fun i j _ => G i j).compr₂
    ((LinearMap.proj ()).comp (coordinatesLinearEquiv (R := R)
      (F := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd fun _ => (0 : H)).toLinearMap)

/-- The Novikov pairing of a matrix is the coordinate at the reference generator $`0` of the product
of its kernel. -/
private theorem novikovPairingOfMatrix_apply_eq_coordinates
    (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G a b =
      coordinates (F := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd (fun _ => (0 : H))
        (novikovProductOfMatrix hF₁ hF₂ (F₀ := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd
          r₁ r₂ (fun _ => (0 : H)) (fun i j _ => G i j) a b) () := by
  simp only [novikovPairingOfMatrix, LinearMap.compr₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap, coordinatesLinearEquiv_apply,
        LinearMap.proj_apply]

/-- *The coordinate formula for the Novikov pairing of a matrix.* In the coordinates relative to the
reference generators, the pairing of {lean}`a` and {lean}`b` is $`\sum_i \sum_j a_i b_j G_{ij}`. -/
theorem novikovPairingOfMatrix_apply (G : Matrix ι₁ ι₂ (NovikovSeries R H N))
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G a b =
      ∑ i, ∑ j, coordinates hF₁ r₁ a i * coordinates hF₂ r₂ b j * G i j := by
  rw [novikovPairingOfMatrix_apply_eq_coordinates]
  exact coordinates_novikovProductOfMatrix hF₁ hF₂ (F₀ := fun q : (Σ _ : Unit, H) => -N q.2)
    neg_period_vadd r₁ r₂ (fun _ => (0 : H)) (fun i j _ => G i j) a b ()

/-- *The Novikov pairing of a matrix is the bilinear map of the matrix in the reference bases.* It
is Mathlib's {name}`Matrix.toLinearMap₂` of {lean}`G` for the reference bases of the two completed
modules. -/
theorem novikovPairingOfMatrix_eq_toLinearMap₂ [DecidableEq ι₁] [DecidableEq ι₂]
    (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G =
      Matrix.toLinearMap₂ (basis hF₁ r₁) (basis hF₂ r₂) G := by
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  refine LinearMap.ext₂ fun a b => ?_
  rw [novikovPairingOfMatrix_apply, Matrix.toLinearMap₂_apply]
  simp only [basis_repr_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- *The Novikov pairing of a matrix in coordinates.* Read through the coordinates relative to the
reference generators, the Novikov pairing of {lean}`G` is the bilinear form
$`(v, w) \mapsto v \cdot (G w)` of the matrix {lean}`G` on the coordinate modules
({name}`Matrix.toLinearMap₂'`). -/
theorem novikovPairingOfMatrix_eq_compl₁₂ [DecidableEq ι₁] [DecidableEq ι₂]
    (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G =
      (Matrix.toLinearMap₂' (NovikovSeries R H N) G).compl₁₂
        (coordinatesLinearEquiv hF₁ r₁).toLinearMap
        (coordinatesLinearEquiv hF₂ r₂).toLinearMap := by
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  rw [novikovPairingOfMatrix_apply, LinearMap.compl₁₂_apply, Matrix.toLinearMap₂'_apply']
  simp only [LinearEquiv.coe_toLinearMap, coordinatesLinearEquiv_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The pairing of the reference basis vectors of the orbits {lean}`i` and {lean}`j` is the entry
{lean}`G i j`. -/
@[simp]
theorem novikovPairingOfMatrix_basis (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) (i : ι₁) (j : ι₂) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G (basis hF₁ r₁ i) (basis hF₂ r₂ j) = G i j := by
  classical
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  rw [novikovPairingOfMatrix_eq_toLinearMap₂, Matrix.toLinearMap₂_apply_basis]

/-- *The Gram matrix of the Novikov pairing of a matrix* in the reference bases is the matrix
itself. -/
@[simp]
theorem toMatrix₂_novikovPairingOfMatrix [DecidableEq ι₁] [DecidableEq ι₂]
    (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    LinearMap.toMatrix₂ (basis hF₁ r₁) (basis hF₂ r₂) (novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G) =
      G := by
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  rw [novikovPairingOfMatrix_eq_toLinearMap₂, LinearMap.toMatrix₂_toLinearMap₂]

/-- *Every pairing into the Novikov ring is the pairing of its Gram matrix.* A bilinear map over
the Novikov ring from two completed modules into the Novikov ring is the Novikov pairing of its
matrix of values on the reference basis vectors. -/
theorem eq_novikovPairingOfMatrix (B :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    NovikovModule R F₁ →ₗ[NovikovSeries R H N] NovikovModule R F₂ →ₗ[NovikovSeries R H N]
      NovikovSeries R H N) :
    B = novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ (fun i j => B (basis hF₁ r₁ i) (basis hF₂ r₂ j)) := by
  classical
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  have hB : (fun i j => B (basis hF₁ r₁ i) (basis hF₂ r₂ j)) =
      LinearMap.toMatrix₂ (basis hF₁ r₁) (basis hF₂ r₂) B :=
    funext₂ fun i j => (LinearMap.toMatrix₂_apply _ _ B i j).symm
  rw [hB, novikovPairingOfMatrix_eq_toLinearMap₂, Matrix.toLinearMap₂_toMatrix₂]

/-- The Novikov pairing is determined by its matrix: distinct matrices give distinct pairings. -/
theorem novikovPairingOfMatrix_injective :
    Function.Injective (novikovPairingOfMatrix (R := R) hF₁ hF₂ r₁ r₂) := by
  classical
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  intro G G' h
  simpa only [toMatrix₂_novikovPairingOfMatrix] using
    congrArg (LinearMap.toMatrix₂ (basis hF₁ r₁) (basis hF₂ r₂)) h

/-- *The Novikov pairing on generators.* The pairing of the point masses {lean}`x` at a generator
{lean}`p` of the orbit {lean}`i` and {lean}`y` at a generator {lean}`q` of the orbit {lean}`j` is
the monomial $`x y e^{(p -_v r_1(i)) + (q -_v r_2(j))}` times the entry {lean}`G i j`. -/
theorem novikovPairingOfMatrix_single_single [DecidableEq (Σ i, P₁ i)] [DecidableEq (Σ j, P₂ j)]
    (G : Matrix ι₁ ι₂ (NovikovSeries R H N))
    (i : ι₁) (p : P₁ i) (j : ι₂) (q : P₂ j) (x y : R) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G (single ⟨i, p⟩ x) (single ⟨j, q⟩ y) =
      NovikovSeries.single ((p -ᵥ r₁ i) + (q -ᵥ r₂ j)) (x * y) * G i j := by
  classical
  simp [novikovPairingOfMatrix_apply, Pi.single_apply, NovikovSeries.single_mul_single]

/-- *The pairing of a constant Gram matrix on generators.* For the matrix of constant series
{lean}`g i j`, the pairing of the point masses {lean}`x` at a generator {lean}`p` of the orbit
{lean}`i` and {lean}`y` at a generator {lean}`q` of the orbit {lean}`j` is the monomial
$`x y g(i, j) e^{(p -_v r_1(i)) + (q -_v r_2(j))}`: on generators,
$`\langle e_i e^h, f_j e^{h'}\rangle = g(i, j) e^{h + h'}`.
-/
theorem novikovPairingOfMatrix_map_algebraMap_single_single [DecidableEq (Σ i, P₁ i)]
    [DecidableEq (Σ j, P₂ j)] (g : Matrix ι₁ ι₂ R)
    (i : ι₁) (p : P₁ i) (j : ι₂) (q : P₂ j) (x y : R) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ (g.map (algebraMap R (NovikovSeries R H N)))
        (single ⟨i, p⟩ x) (single ⟨j, q⟩ y) =
      NovikovSeries.single ((p -ᵥ r₁ i) + (q -ᵥ r₂ j)) (x * y * g i j) := by
  rw [novikovPairingOfMatrix_single_single, Matrix.map_apply, NovikovSeries.algebraMap_self_apply,
    NovikovSeries.single_mul_single, add_zero]

/-- The flipped Novikov pairing of a matrix is the Novikov pairing of the transposed matrix. -/
theorem flip_novikovPairingOfMatrix (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    (novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G).flip =
      novikovPairingOfMatrix hF₂ hF₁ r₂ r₁ G.transpose := by
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  refine (basis hF₂ r₂).ext fun j => (basis hF₁ r₁).ext fun i => ?_
  rw [LinearMap.flip_apply, novikovPairingOfMatrix_basis, novikovPairingOfMatrix_basis,
    Matrix.transpose_apply]

end CommSemiring

section Filtration

variable [CommRing R]

/-- *The filtration shift of the Novikov pairing.* If every entry $`G(i, j)` lies in the period
filtration at level $`c - F_1(r_1(i)) - F_2(r_2(j))`, then the pairing sends combinations vanishing
above the potentials {lean}`D₁` and {lean}`D₂` to a Novikov series vanishing below the period
$`c - D_1 - D_2`. -/
theorem novikovPairingOfMatrix_mem_periodFiltration {G : Matrix ι₁ ι₂ (NovikovSeries R H N)}
    {c : ℝ}
    (hG : ∀ i j, G i j ∈ NovikovSeries.periodFiltration R N (c - F₁ ⟨i, r₁ i⟩ - F₂ ⟨j, r₂ j⟩))
    {D₁ D₂ : ℝ} {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ potentialFiltration R F₁ D₁) (hb : b ∈ potentialFiltration R F₂ D₂) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G a b ∈
      NovikovSeries.periodFiltration R N (c - D₁ - D₂) := by
  rw [mem_potentialFiltration_iff_coordinates hF₁ r₁] at ha
  rw [mem_potentialFiltration_iff_coordinates hF₂ r₂] at hb
  rw [novikovPairingOfMatrix_apply]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
  have hm := NovikovSeries.mul_mem_periodFiltration
    (NovikovSeries.mul_mem_periodFiltration (ha i) (hb j)) (hG i j)
  convert hm using 2
  ring

/-- *The filtration shift of the pairing of a constant Gram matrix.* If {lean}`c` is at most the sum
of the potentials of any two reference generators, the Novikov pairing of the matrix of constant
series $`g(i, j)` sends combinations vanishing above the potentials {lean}`D₁` and {lean}`D₂` to a
Novikov series vanishing below the period $`c - D_1 - D_2`. For reference generators of potential
$`0` this holds with $`c = 0`. -/
theorem novikovPairingOfMatrix_map_algebraMap_mem_periodFiltration (g : Matrix ι₁ ι₂ R) {c : ℝ}
    (hc : ∀ i j, c ≤ F₁ ⟨i, r₁ i⟩ + F₂ ⟨j, r₂ j⟩)
    {D₁ D₂ : ℝ} {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ potentialFiltration R F₁ D₁) (hb : b ∈ potentialFiltration R F₂ D₂) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ (g.map (algebraMap R (NovikovSeries R H N))) a b ∈
      NovikovSeries.periodFiltration R N (c - D₁ - D₂) := by
  refine novikovPairingOfMatrix_mem_periodFiltration hF₁ hF₂ r₁ r₂ (fun i j => ?_) ha hb
  rw [Matrix.map_apply, NovikovSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, NovikovSeries.single_mem_periodFiltration_iff, map_zero]
  exact Or.inr (by linarith [hc i j])

/-- *Continuity of the Novikov pairing.* The Novikov pairing of a matrix is jointly continuous
for the potential-cutoff topologies of the two completed modules and the period topology of the
Novikov ring. -/
@[fun_prop]
theorem continuous_novikovPairingOfMatrix (G : Matrix ι₁ ι₂ (NovikovSeries R H N)) :
    Continuous fun p : NovikovModule R F₁ × NovikovModule R F₂ =>
      novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G p.1 p.2 := by
  obtain ⟨C, hC⟩ := exists_potential_le_of_kernelOfMatrix_ne_zero hF₁ hF₂
    (F₀ := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd r₁ r₂ (fun _ => (0 : H))
    fun i j _ => G i j
  have hfin := kernelOfMatrix_mem (R := R) (F₀ := fun q : (Σ _ : Unit, H) => -N q.2)
    neg_period_vadd r₁ r₂ (fun _ => (0 : H)) fun i j _ => G i j
  have h : (fun p : NovikovModule R F₁ × NovikovModule R F₂ =>
      novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G p.1 p.2) = fun p =>
      coordinates (F := fun q : (Σ _ : Unit, H) => -N q.2) neg_period_vadd (fun _ => (0 : H))
        (kernelProduct hC hfin p.1 p.2) () := by
    funext p
    rw [novikovPairingOfMatrix_apply_eq_coordinates,
      novikovProductOfMatrix_eq_kernelProduct hF₁ hF₂ neg_period_vadd r₁ r₂ _ _ hC]
  rw [h]
  exact (continuous_apply ()).comp
    ((continuous_coordinates neg_period_vadd _).comp (continuous_kernelProduct hC hfin))

end Filtration

section Grading

variable [CommSemiring R] {D : Type*} [AddCommGroup D] (δ : H →+ D)
  {d₁ : (Σ i, P₁ i) → D} {d₂ : (Σ i, P₂ i) → D}
  (hd₁ : ∀ i h (p : P₁ i), d₁ ⟨i, h +ᵥ p⟩ = δ h + d₁ ⟨i, p⟩)
  (hd₂ : ∀ i h (p : P₂ i), d₂ ⟨i, h +ᵥ p⟩ = δ h + d₂ ⟨i, p⟩)

include hd₁ hd₂ in
/-- *The degree of the Novikov pairing.* If every entry $`G(i, j)` is homogeneous of degree
$`d_1(r_1(i)) + d_2(r_2(j)) - n`, then the pairing of homogeneous combinations of degrees {lean}`k`
and {lean}`l` is a homogeneous Novikov series of degree $`k + l - n`: the pairing lowers the total
degree by {lean}`n`. -/
theorem novikovPairingOfMatrix_mem_gradeBy {G : Matrix ι₁ ι₂ (NovikovSeries R H N)} {n : D}
    (hG : ∀ i j, G i j ∈ NovikovSeries.gradeBy R N δ (d₁ ⟨i, r₁ i⟩ + d₂ ⟨j, r₂ j⟩ - n))
    {k l : D} {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ gradeBy R F₁ d₁ k) (hb : b ∈ gradeBy R F₂ d₂ l) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G a b ∈ NovikovSeries.gradeBy R N δ (k + l - n) := by
  rw [mem_gradeBy_iff_coordinates hF₁ δ hd₁ r₁] at ha
  rw [mem_gradeBy_iff_coordinates hF₂ δ hd₂ r₂] at hb
  rw [novikovPairingOfMatrix_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded (ha i) (hb j)) (hG i j)
  convert hm using 2
  abel

include hd₁ hd₂ in
/-- *The degree of the pairing of a constant Gram matrix.* If the entry $`g(i, j)` vanishes unless
the reference degrees satisfy $`d_1(r_1(i)) + d_2(r_2(j)) = n`, as for a pairing of graded modules
of degree $`-n` in homogeneous bases, then the Novikov pairing of the matrix of constant series
$`g(i, j)` sends homogeneous combinations of degrees {lean}`k` and {lean}`l` to a homogeneous
Novikov series of degree $`k + l - n`. -/
theorem novikovPairingOfMatrix_map_algebraMap_mem_gradeBy {g : Matrix ι₁ ι₂ R} {n : D}
    (hg : ∀ i j, g i j ≠ 0 → d₁ ⟨i, r₁ i⟩ + d₂ ⟨j, r₂ j⟩ = n)
    {k l : D} {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ gradeBy R F₁ d₁ k) (hb : b ∈ gradeBy R F₂ d₂ l) :
    novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ (g.map (algebraMap R (NovikovSeries R H N))) a b ∈
      NovikovSeries.gradeBy R N δ (k + l - n) := by
  refine novikovPairingOfMatrix_mem_gradeBy hF₁ hF₂ r₁ r₂ δ hd₁ hd₂ (fun i j => ?_) ha hb
  rw [Matrix.map_apply, NovikovSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hij : g i j = 0
  · rw [hij, NovikovSeries.single_zero]
    exact Submodule.zero_mem _
  · rw [hg i j hij, sub_self, ← map_zero δ]
    exact NovikovSeries.single_mem_gradeBy _ _ _

end Grading

end General

section Perfect

variable [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P₁ P₂ : ι → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ i, AddTorsor H (P₂ i)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₂ : (Σ i, P₂ i) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₂ : ∀ i h (p : P₂ i), F₂ ⟨i, h +ᵥ p⟩ = F₂ ⟨i, p⟩ - N h)
  (r₁ : ∀ i, P₁ i) (r₂ : ∀ i, P₂ i)

/-- *Perfectness of the Novikov pairing of a matrix.* The pairing of {lean}`G` is a perfect pairing
of the two completed modules over the Novikov ring exactly when the determinant of {lean}`G` is a
unit of the Novikov ring. -/
theorem isPerfPair_novikovPairingOfMatrix_iff (G : Matrix ι ι (NovikovSeries R H N)) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    (novikovPairingOfMatrix hF₁ hF₂ r₁ r₂ G).IsPerfPair ↔ IsUnit G.det := by
  let := module (R := R) hF₁
  let := module (R := R) hF₂
  rw [novikovPairingOfMatrix_eq_toLinearMap₂]
  refine ⟨fun h => ?_, fun h => (basis hF₁ r₁).isPerfPair_of_isUnit_det (basis hF₂ r₂) _ ?_⟩
  · simpa only [LinearMap.toMatrix₂_toLinearMap₂] using
      (basis hF₁ r₁).isUnit_det_of_isPerfPair (basis hF₂ r₂) _ h
  · rwa [LinearMap.toMatrix₂_toLinearMap₂]

/-- *The pairing of a constant Gram matrix is perfect exactly when the Gram matrix is invertible.*
For a matrix {lean}`g` over the coefficient ring, the Novikov pairing of the matrix of constant
series $`g(i, j)` is a perfect pairing over the Novikov ring exactly when $`\det g` is a unit of
{lean}`R`, although the Novikov ring need not be a field or a domain. Over a field, such as
$`\mathbb{Q}`, the condition is $`\det g \ne 0`. -/
theorem isPerfPair_novikovPairingOfMatrix_map_algebraMap_iff (g : Matrix ι ι R) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    (novikovPairingOfMatrix hF₁ hF₂ r₁ r₂
      (g.map (algebraMap R (NovikovSeries R H N)))).IsPerfPair ↔ IsUnit g.det :=
  (isPerfPair_novikovPairingOfMatrix_iff hF₁ hF₂ r₁ r₂ _).trans <| by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, NovikovSeries.algebraMap_self_apply,
      NovikovSeries.isUnit_single_zero_iff]

end Perfect

end Pairing

end TauCeti.NovikovModule
