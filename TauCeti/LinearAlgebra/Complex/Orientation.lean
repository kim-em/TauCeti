/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.RingTheory.AlgebraTower
public import TauCeti.Algebra.Star.Basic
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.LinearAlgebra.Complex.Determinant
public import TauCeti.LinearAlgebra.Complex.Finrank
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Complex.Realification
public import TauCeti.LinearAlgebra.Orientation.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical real orientation of a complex vector space

A complex basis $`b` of a complex vector space $`E` determines the real basis
$`(b_0, I \cdot b_0, b_1, I \cdot b_1, \ldots)` of $`E` ({forward}`Module.Basis.complexToReal`). The
real change-of-basis determinant between two such real bases is the squared modulus of the complex
one ({forward}`Module.Basis.det_complexToReal`), so it is positive and all complex bases induce the
same real orientation. A finite-dimensional complex vector space therefore carries a canonical real
orientation {forward}`TauCeti.complexOrientation` of $`E`, which involves no choice of basis.
Complex-linear equivalences transport it, so complex-linear automorphisms preserve it. On
$`\mathbb{C}` itself it is Mathlib's standard orientation {name}`Complex.orientation`.

The canonical orientation of a product $`E \times F` is the ordered product {name}`Orientation.prod`
of the canonical orientations of the factors, the first factor's directions before the second's: the
real basis underlying the complex product basis $`(b, c)` is the real basis of $`b` followed by that
of $`c`. Exchanging two factors of real dimensions $`m` and $`n` multiplies a product orientation by
$`(-1)^{m \cdot n}`; for complex factors both real dimensions are even, so the exchange carries the
product of the canonical orientations of $`E` and $`F` to that of $`F` and $`E`. More generally, a
complex-linear equivalence $`E \times F \simeq G \times H` carries the product of the canonical
orientations of $`E` and $`F` to that of $`G` and $`H`.

This is the linear model for the canonical orientation of a complex manifold, whose chart
transitions have complex-linear derivatives.

A conjugate-linear equivalence $`f : E \to F`, such as the quaternionic structure $`j` of a
two-dimensional complex space or charge conjugation on the kernel and cokernel of a complex-linear
Dirac operator, is real-linear ({name}`LinearEquiv.restrictScalarsₛₗ`). It does not preserve
canonical orientations: in the real basis $`(b_0, I \cdot b_0, \ldots)` it sends $`I \cdot b_i` to
$`-(I \cdot f b_i)`, so it multiplies the canonical orientation by $`(-1)^n`, where $`n` is the
complex dimension. In particular the real determinant of a conjugate-linear automorphism has the
sign of $`(-1)^n`. Applied separately to the kernel and to the cokernel of a complex-linear map, the
two signs multiply to $`(-1)^{\operatorname{ind}}`, where $`\operatorname{ind}` is its complex
index. This is the contribution of the complex Dirac factor to the sign of charge conjugation on
Seiberg–Witten determinant lines, as in \[Taubes, _SW ⇒ Gr_\] and \[Morgan, _The Seiberg–Witten
equations_\]; the linear algebra itself is standard.

The real module structure of $`E` is an ambient one compatible with the complex structure
({name}`IsScalarTower` ℝ ℂ E), as for a complex normed space or a real space with a complex
structure.

## Main definitions

* {forward}`Module.Basis.complexToReal`: the real basis $`(b i, I \cdot b i)` underlying a complex
  basis $`b`.
* {forward}`TauCeti.complexOrientation`: the canonical real orientation of a complex vector space,
  indexed by $`\operatorname{Fin}(2 \cdot \operatorname{finrank}_{\mathbb{C}}(E))`.

## Main results

* {forward}`Module.Basis.det_complexToReal`: the real determinant between the real bases underlying
  two complex bases is the squared modulus of their complex determinant.
* {forward}`Module.Basis.orientation_complexToReal_eq`: all complex bases give the same real
  orientation.
* {forward}`Module.Basis.complexOrientation_eq`: every complex basis computes the canonical
  orientation.
* {forward}`LinearEquiv.map_complexOrientation`: complex-linear equivalences transport canonical
  orientations.
* {forward}`LinearEquiv.map_restrictScalarsₛₗ_complexOrientation`: conjugate-linear equivalences
  multiply canonical orientations by $`(-1)^n`, $`n` the complex dimension.
* {forward}`LinearEquiv.neg_one_pow_mul_det_restrictScalarsₛₗ_pos`: the real determinant of a
  conjugate-linear automorphism has the sign of $`(-1)^n`.
* {forward}`TauCeti.reindex_complexOrientation_complex`: on $`\mathbb{C}`, the canonical orientation
  is {name}`Complex.orientation`.
* {forward}`Complex.map_equivRealProdLm_orientation`: the real coordinates
  $`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)` carry {name}`Complex.orientation` to the
  standard orientation of $`\mathbb{R} \times \mathbb{R}`.
* {forward}`TauCeti.prod_complexOrientation`: the product of the canonical orientations of $`E` and
  $`F` is the canonical orientation of $`E \times F`.
* {forward}`TauCeti.map_prodComm_prod_complexOrientation`: exchanging the factors carries the
  product of canonical orientations of $`E` and $`F` to that of $`F` and $`E`, with sign $`1`.
* {forward}`LinearEquiv.map_prod_complexOrientation`,
  {forward}`LinearEquiv.map_prod_prod_complexOrientation`: complex-linear equivalences of products
  carry products of canonical orientations to products of canonical orientations.
* {forward}`LinearEquiv.map_complexOrientation_eq_prod_prod`: a complex-linear equivalence onto a
  triple product carries the canonical orientation to the product of the canonical orientations.

## References

* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, §1.
* D. Huybrechts, _Complex Geometry: An Introduction_, §1.2.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996) (charge conjugation).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
-/

public section

open Module

namespace Module.Basis

variable {ι ι' E F : Type*}
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- The real basis underlying a complex basis {lean}`b`: its vectors are $`b(i)` at index $`(i, 0)`
and $`I \cdot b i` at index $`(i, 1)`. -/
noncomputable def complexToReal (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  Complex.basisOneI.smulTower' b

/-- The vectors of the real basis {lean}`b.complexToReal` are {lean}`Complex.basisOneI k • b i`,
that is, {lean}`b i` and $`I \cdot b i`. -/
@[simp]
theorem complexToReal_apply (b : Basis ι ℂ E) (i : ι) (k : Fin 2) :
    b.complexToReal (i, k) = Complex.basisOneI k • b i :=
  smulTower'_apply _ _ _

/-- The real coordinates of a vector in the basis {lean}`b.complexToReal` are the real and imaginary
parts of its complex coordinates in {lean}`b`. -/
@[simp]
theorem complexToReal_repr_apply (b : Basis ι ℂ E) (x : E) (i : ι) (k : Fin 2) :
    b.complexToReal.repr x (i, k) = Complex.basisOneI.repr (b.repr x i) k :=
  smulTower'_repr _ _ _ _

/-- The real basis underlying a complex basis is natural in complex-linear equivalences. -/
theorem complexToReal_map (b : Basis ι ℂ E) (f : E ≃ₗ[ℂ] F) :
    (b.map f).complexToReal = b.complexToReal.map (f.restrictScalars ℝ) :=
  eq_of_apply_eq fun ⟨i, k⟩ ↦ by simp

/-- Reindexing a complex basis reindexes its underlying real basis. -/
theorem complexToReal_reindex (b : Basis ι ℂ E) (e : ι ≃ ι') :
    (b.reindex e).complexToReal = b.complexToReal.reindex (e.prodCongr (Equiv.refl _)) :=
  eq_of_apply_eq fun ⟨i, k⟩ ↦ by simp

/-- The real family underlying a complex basis is its real basis {lean}`b.complexToReal`, listed as
$`(b_0, I \cdot b_0, b_1, I \cdot b_1, \ldots)`. -/
theorem coe_complexToReal_reindex_complexRealIndexEquiv {n : ℕ}
    (b : Basis (Fin n) ℂ E) :
    ⇑(b.complexToReal.reindex (TauCeti.complexRealIndexEquiv n)) =
      TauCeti.complexToRealFamily ⇑b := by
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv n).surjective j
  simp

variable [Fintype ι] [DecidableEq ι]

/-- The real determinant between the real bases underlying two complex bases is the squared
modulus of their complex determinant. -/
theorem det_complexToReal (b c : Basis ι ℂ E) :
    b.complexToReal.det c.complexToReal = Complex.normSq (b.det c) := by
  -- `c` is the image of `b` under the complex-linear automorphism `f` with `f (b i) = c i`.
  set f : E ≃ₗ[ℂ] E := b.equiv c (Equiv.refl ι)
  have hc : c = b.map f := by simp [f, map_equiv]
  have hcR : ⇑c.complexToReal = (f.restrictScalars ℝ : E →ₗ[ℝ] E) ∘ b.complexToReal := by
    rw [hc, complexToReal_map, coe_map, LinearEquiv.coe_toLinearMap]
  have hcC : ⇑c = (f : E →ₗ[ℂ] E) ∘ b := by
    rw [hc, coe_map, LinearEquiv.coe_toLinearMap]
  rw [hcR, hcC]
  simp only [det_comp, det_self, mul_one]
  exact LinearMap.det_restrictScalars_eq_normSq _

/-- Any two complex bases induce the same real orientation. -/
theorem orientation_complexToReal_eq (b c : Basis ι ℂ E) :
    b.complexToReal.orientation = c.complexToReal.orientation := by
  rw [orientation_eq_iff_det_pos, det_complexToReal]
  exact Complex.normSq_pos.mpr (b.isUnit_det c).ne_zero

end Module.Basis

namespace TauCeti

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The canonical real orientation of a finite-dimensional complex vector space {lean}`E`: the
orientation of the real basis $`(b_0, I \cdot b_0, b_1, I \cdot b_1, \ldots)` for any complex basis
$`b` of {lean}`E` ({forward}`Module.Basis.complexOrientation_eq`). -/
noncomputable def complexOrientation : Orientation ℝ E (Fin (2 * finrank ℂ E)) :=
  Orientation.reindex ℝ E (complexRealIndexEquiv _) (finBasis ℂ E).complexToReal.orientation

end TauCeti

namespace Module.Basis

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The canonical real orientation is the orientation of the real basis
$`(b_0, I \cdot b_0, b_1, I \cdot b_1, \ldots)` underlying any complex basis {lean}`b`. -/
theorem complexOrientation_eq (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    TauCeti.complexOrientation E =
      Orientation.reindex ℝ E (TauCeti.complexRealIndexEquiv _) b.complexToReal.orientation := by
  rw [TauCeti.complexOrientation, orientation_complexToReal_eq (finBasis ℂ E) b]

/-- A complex basis indexed by {lean}`Fin m`, where {lean}`m` is the complex dimension, computes the
canonical real orientation after identifying the index types {lean}`Fin (2 * m)` and
{lean}`Fin (2 * finrank ℂ E)`. -/
theorem complexOrientation_eq_reindex {m : ℕ} (c : Basis (Fin m) ℂ E) (h : m = finrank ℂ E) :
    Orientation.reindex ℝ E (TauCeti.complexRealIndexEquiv m) c.complexToReal.orientation =
      Orientation.reindex ℝ E (finCongr (by rw [h])) (TauCeti.complexOrientation E) := by
  rw [(c.reindex (finCongr h)).complexOrientation_eq]
  simp only [← orientation_reindex, complexToReal_reindex]
  congr 1
  refine eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv _).surjective j
  simp

end Module.Basis

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]

/-- A complex-linear equivalence transports the canonical real orientation of its source to that
of its target, after identifying the index types through the equality of complex dimensions. -/
theorem map_complexOrientation (f : E ≃ₗ[ℂ] F) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) =
      Orientation.reindex ℝ F (finCongr (by rw [f.finrank_eq])) (complexOrientation F) := by
  set b := finBasis ℂ E
  rw [b.complexOrientation_eq, Orientation.map_reindex, ← Basis.orientation_map,
    ← Basis.complexToReal_map, (b.map f).complexOrientation_eq_reindex f.finrank_eq]

/-- Complex-linear automorphisms preserve the canonical real orientation. -/
@[simp]
theorem map_complexOrientation_self (f : E ≃ₗ[ℂ] E) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) = complexOrientation E := by
  simpa using f.map_complexOrientation

end LinearEquiv

/-! ### Conjugate-linear equivalences -/

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- A conjugate-linear equivalence $`f : E \to F` carries the canonical real orientation of
{lean}`E` to $`(-1)^n` times that of {lean}`F`, where $`n` is the complex dimension. In the real
basis $`(b_0, I \cdot b_0, b_1, I \cdot b_1, \ldots)` of {lean}`E`, {lean}`f` sends $`b_i` to
$`f b_i` but $`I \cdot b_i` to $`-(I \cdot f b_i)`, so it reverses one real direction in each
complex line. -/
theorem map_restrictScalarsₛₗ_complexOrientation (f : E ≃ₛₗ[starRingEnd ℂ] F) :
    Orientation.map _ (f.restrictScalarsₛₗ ℝ) (complexOrientation E) =
      (-1 : ℝˣ) ^ finrank ℂ E •
        Orientation.reindex ℝ F
          (finCongr (by rw [← finrank_real_eq_two_mul_finrank_complex,
            ← finrank_real_eq_two_mul_finrank_complex, (f.restrictScalarsₛₗ ℝ).finrank_eq]))
          (complexOrientation F) := by
  set b := finBasis ℂ E
  -- The sign `-1` on each vector `I • f bᵢ` of the real basis of `F`.
  set s : Fin (finrank ℂ E) × Fin 2 → ℝˣ := fun ik ↦ if ik.2 = 0 then 1 else -1
  -- The central comparison: `f` sends the real basis `(bᵢ, I • bᵢ)` of `E` to the real basis
  -- `(f bᵢ, I • f bᵢ)` of `F` with these signs, as `f (I • bᵢ) = -(I • f bᵢ)`.
  have hbasis :
      b.complexToReal.map (f.restrictScalarsₛₗ ℝ) = (b.mapₛₗ f).complexToReal.unitsSMul s :=
    Basis.eq_of_apply_eq fun ⟨i, k⟩ ↦ by
      fin_cases k <;> simp [s, Basis.unitsSMul_apply, map_smulₛₗ]
  have hs : (∏ ik, s ik)⁻¹ = (-1 : ℝˣ) ^ finrank ℂ E := by
    simp [s, Fintype.prod_prod_type, Fin.prod_univ_two, ← inv_pow]
  rw [b.complexOrientation_eq, Orientation.map_reindex, ← Basis.orientation_map, hbasis,
    Basis.orientation_unitsSMul, hs, ← (b.mapₛₗ f).complexOrientation_eq_reindex f.finrank_eqₛₗ]
  exact Orientation.reindex_units_smul _ _ _

/-- A conjugate-linear automorphism multiplies the canonical real orientation by $`(-1)^n`, where
$`n` is the complex dimension. -/
@[simp]
theorem map_restrictScalarsₛₗ_complexOrientation_self (f : E ≃ₛₗ[starRingEnd ℂ] E) :
    Orientation.map _ (f.restrictScalarsₛₗ ℝ) (complexOrientation E) =
      (-1 : ℝˣ) ^ finrank ℂ E • complexOrientation E := by
  simpa using f.map_restrictScalarsₛₗ_complexOrientation

/-- The real determinant of a conjugate-linear automorphism of a complex vector space of complex
dimension $`n` has the sign of $`(-1)^n`. -/
theorem neg_one_pow_mul_det_restrictScalarsₛₗ_pos (f : E ≃ₛₗ[starRingEnd ℂ] E) :
    0 < (-1) ^ finrank ℂ E * LinearMap.det (f.restrictScalarsₛₗ ℝ : E →ₗ[ℝ] E) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have h := (Orientation.map_units_smul_eq_iff_det_mul_pos (complexOrientation E)
    (f.restrictScalarsₛₗ ℝ) 1 ((-1) ^ finrank ℂ E)
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])).mp
    (by rw [one_smul, map_restrictScalarsₛₗ_complexOrientation_self])
  simpa using h

end LinearEquiv

namespace TauCeti

/-- On $`\mathbb{C}`, the canonical real orientation is Mathlib's standard orientation, given by the
basis $`(1, I)`. -/
theorem reindex_complexOrientation_complex :
    Orientation.reindex ℝ ℂ (finCongr (by simp)) (complexOrientation ℂ) = Complex.orientation := by
  set b : Basis (Fin (finrank ℂ ℂ)) ℂ ℂ :=
    (Basis.singleton (Fin 1) ℂ).reindex (finCongr (finrank_self ℂ).symm)
  rw [b.complexOrientation_eq, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
    Complex.orientation]
  congr 1
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ :=
    ((complexRealIndexEquiv (finrank ℂ ℂ)).trans (finCongr (by simp))).surjective j
  have hi : (i : ℕ) = 0 := by simpa using i.isLt
  have hk : finCongr (by simp) (complexRealIndexEquiv _ (i, k)) = k := Fin.ext (by simp [hi])
  rw [Equiv.trans_apply, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply, hk]
  simp [b]

end TauCeti

namespace Complex

/-- The real coordinates $`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)` carry the standard
orientation of $`\mathbb{C}`, given by the basis $`(1, I)`, to the orientation of
$`\mathbb{R} \times \mathbb{R}` given by its standard basis $`((1, 0), (0, 1))`. -/
@[simp]
theorem map_equivRealProdLm_orientation :
    Orientation.map (Fin 2) Complex.equivRealProdLm Complex.orientation =
      (Basis.finTwoProd ℝ).orientation := by
  rw [Complex.orientation, ← Basis.orientation_map]
  congr 1
  ext i : 1
  fin_cases i <;> simp

end Complex

namespace TauCeti

/-! ### Products -/

section Prod

-- `Module.Finite ℝ E` follows from the scalar tower, but `Orientation.prod` takes it as an
-- instance argument.
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [Module.Finite ℝ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [Module.Finite ℝ F]

/-- The ordered product of the canonical orientations of {lean}`E` and {lean}`F` is the canonical
orientation of $`E \times F`, after identifying the index types through
{lean}`finrank ℂ (E × F) = finrank ℂ E + finrank ℂ F`. -/
theorem prod_complexOrientation :
    (complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
        finrank_real_eq_two_mul_finrank_complex =
      Orientation.reindex ℝ (E × F) (finCongr (by rw [finrank_prod]; ring))
        (complexOrientation (E × F)) := by
  set b := finBasis ℂ E
  set c := finBasis ℂ F
  set d : Basis (Fin (finrank ℂ (E × F))) ℂ (E × F) :=
    (b.prod c).reindex (finSumFinEquiv.trans (finCongr finrank_prod.symm))
  rw [b.complexOrientation_eq, c.complexOrientation_eq, d.complexOrientation_eq,
    ← Basis.orientation_reindex, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
    ← Basis.orientation_reindex, Orientation.prod_basis_orientation]
  congr 1
  -- Both real bases list `(b₀, 0), (I • b₀, 0), …` and then `(0, c₀), (0, I • c₀), …`.
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv _).surjective j
    simp only [Basis.reindex_apply, Basis.prod_apply, finCongr_symm, finCongr_apply]
    rw [show (complexRealIndexEquiv _).symm _ = (Fin.cast finrank_prod.symm (Fin.castAdd _ i), k)
      from (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))]
    simp [d]
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv _).surjective j
    simp only [Basis.reindex_apply, Basis.prod_apply, finCongr_symm, finCongr_apply]
    rw [show (complexRealIndexEquiv _).symm _ = (Fin.cast finrank_prod.symm (Fin.natAdd _ i), k)
      from (Equiv.symm_apply_eq _).2 (Fin.ext (by simp; ring))]
    simp [d]

/-- Exchanging the factors carries the product of the canonical orientations of {lean}`E` and
{lean}`F` to the product of those of {lean}`F` and {lean}`E`, with no sign, since both real
dimensions are even. -/
theorem map_prodComm_prod_complexOrientation :
    Orientation.map _ (LinearEquiv.prodComm ℝ E F)
        ((complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) =
      Orientation.reindex ℝ (F × E) (finCongr (add_comm _ _))
        ((complexOrientation F).prod (complexOrientation E) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) :=
  Orientation.map_prodComm_prod_of_even _ _ _ _ ((even_two_mul _).mul_right _)

variable {G H K : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G] [Module.Finite ℝ G] [AddCommGroup H] [Module ℂ H] [Module ℝ H]
  [IsScalarTower ℝ ℂ H] [FiniteDimensional ℂ H] [Module.Finite ℝ H] [AddCommGroup K] [Module ℂ K]
  [Module ℝ K] [IsScalarTower ℝ ℂ K] [FiniteDimensional ℂ K] [Module.Finite ℝ K]

/-- A complex-linear equivalence $`E \times F \simeq G \times H` carries the product of the
canonical orientations of {lean}`E` and {lean}`F` to the product of those of {lean}`G` and
{lean}`H`, after identifying the index types through the equality of dimensions. -/
theorem _root_.LinearEquiv.map_prod_complexOrientation (f : (E × F) ≃ₗ[ℂ] (G × H)) :
    Orientation.map _ (f.restrictScalars ℝ)
        ((complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) =
      Orientation.reindex ℝ (G × H) (finCongr (by
          have := f.finrank_eq
          simp only [finrank_prod] at this
          omega))
        ((complexOrientation G).prod (complexOrientation H) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) := by
  rw [prod_complexOrientation, Orientation.map_reindex, f.map_complexOrientation,
    prod_complexOrientation]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

/-- A complex-linear equivalence $`E \times F \simeq G \times (H \times K)` carries the product of
the canonical orientations of {lean}`E` and {lean}`F` to the iterated product of those of {lean}`G`,
{lean}`H` and {lean}`K`, after identifying the index types through the equality of dimensions. -/
theorem _root_.LinearEquiv.map_prod_prod_complexOrientation (f : (E × F) ≃ₗ[ℂ] (G × (H × K))) :
    Orientation.map _ (f.restrictScalars ℝ)
        ((complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) =
      Orientation.reindex ℝ (G × (H × K)) (finCongr (by
          have := f.finrank_eq
          simp only [finrank_prod] at this
          omega))
        ((complexOrientation G).prod
          ((complexOrientation H).prod (complexOrientation K)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by simp only [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [f.map_prod_complexOrientation, prod_complexOrientation (E := H) (F := K),
    Orientation.prod_reindex_finCongr_right]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

omit [Module.Finite ℝ E] in
/-- A complex-linear equivalence $`E \simeq G \times (H \times K)` carries the canonical orientation
of {lean}`E` to the iterated product of those of {lean}`G`, {lean}`H` and {lean}`K`, after
identifying the index types through the equality of dimensions. -/
theorem _root_.LinearEquiv.map_complexOrientation_eq_prod_prod (f : E ≃ₗ[ℂ] (G × (H × K))) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) =
      Orientation.reindex ℝ (G × (H × K))
        (finCongr (by rw [f.finrank_eq, finrank_prod, finrank_prod]; ring))
        ((complexOrientation G).prod
          ((complexOrientation H).prod (complexOrientation K)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by simp only [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [f.map_complexOrientation, prod_complexOrientation (E := H) (F := K),
    Orientation.prod_reindex_finCongr_right, prod_complexOrientation]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

end Prod

end TauCeti
