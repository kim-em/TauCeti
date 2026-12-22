/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.ScalarGrading
public import TauCeti.Algebra.Coalgebra.Comodule.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a polynomial representation of $`\operatorname{GL}_n` and the scalar torus

A rational representation $`M` of $`\operatorname{GL}_n` is polynomial when its coaction extends to
the coordinate bialgebra $`R[X_{ij}]` of the monoid of matrices. The extended comodule is the direct
sum of its homogeneous components $`M_d`, the vectors whose coefficients are homogeneous coordinates
of degree $`d` ({name}`TauCeti.MatrixMonoid.homogeneousSubcomodule`). This file identifies that
grading with the action of the scalar matrices $`t \mapsto t \cdot 1` of $`\operatorname{GL}_n`, the
cocharacter {name}`TauCeti.GeneralLinear.weightCocharacter` with all weights $`1`:

* the component $`M_d` is the weight space of the character $`t \mapsto t^d` of the scalar torus;
* the scalar torus has no weight $`t \mapsto t^z` with $`z < 0` on a polynomial representation.

Weight spaces of a cocharacter $`l` are those of {name}`TauCeti.DiagonalizableGroup.weightSpace`
along $`l` followed by the identification {name}`AddMonoidAlgebra.toMultiplicativeBialgEquiv` of the
Laurent polynomials with the monoid algebra of {lean}`Multiplicative ℤ`.

Both statements hold over every commutative ring and for every $`n`. For $`n = 0` the scalar
cocharacter is trivial, every vector has weight $`0`, and accordingly $`M_0 = M`
({name}`TauCeti.MatrixMonoid.homogeneousSubcomodule_zero_eq_top`).

Over a field this describes the representations with coefficients in one homogeneous coalgebra
$`A(n, d)` ({name}`TauCeti.MatrixMonoid.homogeneousSubcoalgebra`), Green's homogeneous polynomial
representations of degree $`d`: a rational representation of $`\operatorname{GL}_n` is a comodule
over $`A(n, d)` exactly when it is polynomial and the scalar torus acts on it through
$`t \mapsto t^d`. The polynomial condition cannot be dropped: for $`n = 2`, the tensor product of
the inverse determinant with the symmetric square of the standard representation has scalar weight
$`0`, but it is not trivial, so it is not a comodule over $`A(2, 0) = k`. The zero module is a
comodule over $`A(n, d)` for every $`d`, while a nonzero vector has at most one degree
({name}`TauCeti.MatrixMonoid.eq_of_mem_homogeneousSubcomodule`).

The proof compares the two scalar maps: restricted to polynomial coordinates, the scalar cocharacter
of $`\operatorname{GL}_n` is the scalar map $`X_{ij} \mapsto \delta_{ij} t` of the matrix monoid
followed by the inclusion $`R[t] \subseteq R[t, t^{-1}]`. Weight spaces for the latter are those for
$`R[t]` pushed forward along $`\mathbb{N} \to \mathbb{Z}`
({name}`TauCeti.DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp`).

## Main declarations

* {forward}`TauCeti.GeneralLinear.weightCocharacter_one_comp_polynomialCoordinateBialgHom`: on
  polynomial coordinates the scalar cocharacter of $`\operatorname{GL}_n` is the scalar map of the
  matrix monoid.
* {forward}`TauCeti.GeneralLinear.weightSpace_weightCocharacter_one_natCast`: the weight space of
  $`t \mapsto t^d` for the scalar torus is the homogeneous component of degree $`d`.
* {forward}`TauCeti.GeneralLinear.weightSpace_weightCocharacter_one_eq_bot_of_neg`: the scalar torus
  has no negative weight on a polynomial representation.
* {forward}`TauCeti.GeneralLinear.mem_weightSpace_weightCocharacter_one_natCast_iff`: a vector of a
  polynomial representation has weight $`t \mapsto t^d` exactly when its coefficients are
  homogeneous coordinates of degree $`d`.
* {forward}`TauCeti.GeneralLinear.existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff`: over a
  field, a rational representation is a comodule over $`A(n, d)` exactly when it is polynomial and
  the scalar torus acts through $`t \mapsto t^d`.

## References

* J. A. Green, _Polynomial Representations of GLₙ_, Lecture Notes in Math. 830, Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- *The scalar matrices of $`\operatorname{GL}_n` are the invertible scalar matrices.* Restricted
to polynomial coordinates, the cocharacter $`t \mapsto t \cdot 1` of $`\operatorname{GL}_n` is the
coordinate map $`X_{ij} \mapsto \delta_{ij} t` of the scalar matrices in the matrix monoid, followed
by the inclusion $`R[t] \subseteq R[t, t^{-1}]` of the monoid algebra of $`\mathbb{N}` into the
Laurent polynomials. -/
theorem weightCocharacter_one_comp_polynomialCoordinateBialgHom :
    (weightCocharacter (R := R) (N := n) fun _ ↦ 1).comp (polynomialCoordinateBialgHom R n) =
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp
        (MonoidAlgebra.mapDomainBialgHom R
          (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)))).comp
        (MatrixMonoid.scalarBialgHom R (Fin n)) := by
  apply BialgHom.coe_toAlgHom_injective
  apply MatrixMonoid.coordinateBialgebra_algHom_ext
  intro i j
  by_cases h : i = j <;>
    simp [polynomialCoordinateBialgHom_apply, h,
      AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single]

section Comodule

variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  (σ : Comodule R (MatrixMonoid.coordinateBialgebra R (Fin n)) M)
  (hσ : (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor M ∘ₗ σ.coact =
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n))

/-- On polynomial coordinates, the scalar cocharacter of $`\operatorname{GL}_n`, read in the monoid
algebra of {lean}`Multiplicative ℤ`, is the scalar map of the matrix monoid pushed forward along
$`\mathbb{N} \to \mathbb{Z}`. -/
private theorem toMultiplicativeBialgEquiv_weightCocharacter_one_polynomialCoordinateBialgHom
    (c : MatrixMonoid.coordinateBialgebra R (Fin n)) :
    AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
        (weightCocharacter (R := R) (N := n) (fun _ ↦ 1) (polynomialCoordinateBialgHom R n c)) =
      MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))
        (MatrixMonoid.scalarBialgHom R (Fin n) c) :=
  (congrArg (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ)
    congr($(weightCocharacter_one_comp_polynomialCoordinateBialgHom R n) c)).trans
  ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).apply_symm_apply _)

include hσ in
/-- The weight spaces of the scalar torus of $`\operatorname{GL}_n` on a polynomial representation
are those of the scalar matrices of the matrix monoid, with the characters pushed forward along
$`\mathbb{N} \to \mathbb{Z}`. -/
private theorem weightSpace_weightCocharacter_one (x : Multiplicative ℤ) :
    DiagonalizableGroup.weightSpace M
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (weightCocharacter (R := R) (N := n) fun _ ↦ 1)).toCoalgHom x =
      (letI := σ
       DiagonalizableGroup.weightSpace M
        ((MonoidAlgebra.mapDomainBialgHom R
            (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))).toCoalgHom.comp
          (MatrixMonoid.scalarBialgHom R (Fin n)).toCoalgHom) x) := by
  have hcomp : ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
        (weightCocharacter (R := R) (N := n) fun _ ↦ 1)).toCoalgHom.toLinearMap ∘ₗ
        (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap =
      ((MonoidAlgebra.mapDomainBialgHom R
          (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))).toCoalgHom.comp
        (MatrixMonoid.scalarBialgHom R (Fin n)).toCoalgHom).toLinearMap :=
    LinearMap.ext
      (toMultiplicativeBialgEquiv_weightCocharacter_one_polynomialCoordinateBialgHom R n)
  ext m
  rw [DiagonalizableGroup.mem_weightSpace, DiagonalizableGroup.mem_weightSpace, ← hσ,
    LinearMap.comp_apply, LinearMap.lTensor_def, TensorProduct.map_map, LinearMap.id_comp, hcomp]

include hσ in
/-- *The degree of a polynomial representation of $`\operatorname{GL}_n` is the weight of the scalar
torus.* If the coaction of a rational representation {lean}`M` of $`\operatorname{GL}_n` extends to
the matrix monoid, then the weight space of the character $`t \mapsto t^d` for the scalar matrices
$`t \mapsto t \cdot 1` is the submodule of vectors of degree {lean}`d` of the extended comodule. -/
theorem weightSpace_weightCocharacter_one_natCast (d : ℕ) :
    DiagonalizableGroup.weightSpace M
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (weightCocharacter (R := R) (N := n) fun _ ↦ 1)).toCoalgHom (.ofAdd (d : ℤ)) =
      (letI := σ; (MatrixMonoid.homogeneousSubcomodule R (Fin n) M d).toSubmodule) := by
  have hfibre : AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ) ⁻¹' {.ofAdd (d : ℤ)} =
      {.ofAdd d} := by
    ext x
    simp [Multiplicative.ext_iff]
  rw [weightSpace_weightCocharacter_one R n M σ hσ,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp, hfibre, iSup_singleton,
    MatrixMonoid.toSubmodule_homogeneousSubcomodule]

include hσ in
/-- *The scalar torus has no negative weight on a polynomial representation of
$`\operatorname{GL}_n`.* If the coaction of a rational representation {lean}`M` of
$`\operatorname{GL}_n` extends to the matrix monoid, then no nonzero vector has weight
$`t \mapsto t^z` with $`z < 0` for the scalar matrices $`t \mapsto t \cdot 1`. -/
theorem weightSpace_weightCocharacter_one_eq_bot_of_neg {z : ℤ} (hz : z < 0) :
    DiagonalizableGroup.weightSpace M
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (weightCocharacter (R := R) (N := n) fun _ ↦ 1)).toCoalgHom (.ofAdd z) = ⊥ := by
  rw [weightSpace_weightCocharacter_one R n M σ hσ,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp, iSup₂_eq_bot]
  intro x hx
  have hx' : (x.toAdd : ℤ) = z := by
    simpa [Set.mem_preimage, Multiplicative.ext_iff] using hx
  omega

include hσ in
/-- *A vector of a polynomial representation of $`\operatorname{GL}_n` has weight $`t \mapsto t^d`
for the scalar torus exactly when its coefficients are homogeneous coordinates of degree {lean}`d`.*
Here the coaction of the rational representation {lean}`M` extends to the matrix monoid, and the
coaction of the vector is required to lie in the image of $`M \otimes A(n, d)`, for the module
$`A(n, d)` of homogeneous coordinates of degree {lean}`d` on matrices, mapped into the coordinate
algebra of $`\operatorname{GL}_n`. The module {lean}`M` need not be flat. -/
theorem mem_weightSpace_weightCocharacter_one_natCast_iff {d : ℕ} {m : M} :
    m ∈ DiagonalizableGroup.weightSpace M
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (weightCocharacter (R := R) (N := n) fun _ ↦ 1)).toCoalgHom (.ofAdd (d : ℤ)) ↔
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) m ∈
        LinearMap.range (((polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ
          (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype).lTensor M) := by
  constructor
  · intro hm
    rw [weightSpace_weightCocharacter_one_natCast R n M σ hσ, Subcomodule.mem_toSubmodule,
      MatrixMonoid.mem_homogeneousSubcomodule] at hm
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, by rw [LinearMap.lTensor_comp_apply, hy, ← hσ, LinearMap.comp_apply]⟩
  · rintro ⟨y, hy⟩
    -- No flatness is needed: the witness `y` in `M ⊗ A(n, d)` is evaluated on the scalar matrices,
    -- which send a homogeneous coordinate `c` of degree `d` to `ε(c) tᵈ`, and the counit recovers
    -- the vector `m` from `y`.
    have hm : TensorProduct.rid R M ((Coalgebra.counit ∘ₗ
        (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ
          (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype).lTensor M y) =
        m := by
      rw [LinearMap.lTensor_comp_apply, hy, Comodule.rid_lTensor_counit_coact]
    rw [DiagonalizableGroup.mem_weightSpace, ← hy, ← hm]
    clear hy hm
    induction y using TensorProduct.inductionOn with
    | tmul v c =>
      simp [toMultiplicativeBialgEquiv_weightCocharacter_one_polynomialCoordinateBialgHom,
        MatrixMonoid.scalarBialgHom_apply_of_mem_homogeneousSubcoalgebra c.property,
        TensorProduct.smul_tmul]
    | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]

end Comodule

section Field

variable (k : Type u) [Field k]
variable (M : Type*) [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebra k n) M]

/-- *Over a field, the comodules over the homogeneous coordinates $`A(n, d)` are the polynomial
representations of $`\operatorname{GL}_n` on which the scalar torus acts through $`t \mapsto t^d`.*
The coaction of a rational representation of $`\operatorname{GL}_n` descends, uniquely, to the
coalgebra of homogeneous coordinates of degree {lean}`d` on matrices exactly when it takes values in
polynomial coordinates and every vector has weight $`t \mapsto t^d` for the scalar matrices
$`t \mapsto t \cdot 1`. The module may be infinite-dimensional, and $`n = 0` is allowed. -/
theorem existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff (d : ℕ) :
    (∃! τ : Comodule k (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule M,
      ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ∘ₗ
          (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule.subtype).lTensor M ∘ₗ
        τ.coact = Comodule.coact (R := k) (C := coordinateHopfAlgebra k n)) ↔
      (∀ m, Comodule.coact (R := k) (C := coordinateHopfAlgebra k n) m ∈
        LinearMap.range ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M)) ∧
      DiagonalizableGroup.weightSpace M
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp
          (weightCocharacter (R := k) (N := n) fun _ ↦ 1)).toCoalgHom (.ofAdd (d : ℤ)) = ⊤ := by
  have hj := polynomialCoordinateBialgHom_injective k n
  -- The inclusion of the homogeneous coordinates in the coordinate algebra of `GLₙ` is an
  -- injective coalgebra map, through which a coaction descends exactly when it lands in its range.
  let : Module.Free k (MatrixMonoid.coordinateBialgebra k (Fin n)) :=
    Module.Free.of_equiv (MatrixMonoid.coordinateBialgebraAlgEquiv k (Fin n)).toLinearEquiv
  let ι := (polynomialCoordinateBialgHom k n).toCoalgHom.comp
    (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).subtypeCoalgHom
  have hι : ι.toLinearMap = (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ∘ₗ
      (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule.subtype :=
    LinearMap.ext fun x ↦ by simp [ι]
  have hιinj : Function.Injective ι := fun x y h ↦ Subtype.ext (hj (by simpa [ι] using h))
  rw [← hι, CoalgHom.existsUnique_comoduleFactor_iff ι hιinj, hι, Submodule.eq_top_iff']
  -- In both directions the coaction is polynomial, so it extends to the matrix monoid, where the
  -- two conditions agree vector by vector.
  constructor
  · intro h
    have hpoly (m : M) : Comodule.coact (R := k) (C := coordinateHopfAlgebra k n) m ∈
        LinearMap.range ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M) := by
      obtain ⟨y, hy⟩ := h m
      exact ⟨(MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule.subtype.lTensor M y,
        by rw [← hy, LinearMap.lTensor_comp_apply]⟩
    obtain ⟨σ, hσ, -⟩ := (CoalgHom.existsUnique_comoduleFactor_iff _ hj).mpr hpoly
    exact ⟨hpoly, fun m ↦
      (mem_weightSpace_weightCocharacter_one_natCast_iff k n M σ hσ).mpr (h m)⟩
  · rintro ⟨hpoly, h⟩ m
    obtain ⟨σ, hσ, -⟩ := (CoalgHom.existsUnique_comoduleFactor_iff _ hj).mpr hpoly
    exact (mem_weightSpace_weightCocharacter_one_natCast_iff k n M σ hσ).mp (h m)

end Field

end TauCeti.GeneralLinear
