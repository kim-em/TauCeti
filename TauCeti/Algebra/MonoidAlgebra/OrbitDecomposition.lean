/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.MonoidAlgebra.Face
import TauCeti.GroupTheory.Divisible.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of a semigroup algebra and their decomposition into orbits of faces

Let $`M` be a commutative monoid, written additively, and $`R[M]` its semigroup algebra over a
commutative semiring $`R`. A point of $`\operatorname{Spec} R[M]` with values in an $`R`-algebra
$`K` is an $`R`-algebra homomorphism $`\varphi` from $`R[M]` to $`K`, and it is determined by the
values $`\varphi(\operatorname{single}(a, 1))` on the monomials. When $`K` has no zero divisors, the
exponents $`a` whose monomial does not vanish at $`\varphi` form a face of $`M`
($`\operatorname{supportFace}(\varphi)`): a submonoid that contains $`a + b` only if it contains
$`a` and $`b`. A point lies on the zero locus of the face ideal of a submonoid $`F` exactly when its
support face is contained in $`F` ({forward}`AddMonoidAlgebra.faceIdeal_le_ker_iff`); for a face
$`F`, this zero locus is the closed face subscheme of $`F`.

Over a semifield $`K`, the points with a given support face $`F` are the characters of $`F` with
values in the units of $`K`: such a character $`\psi` extends by zero outside $`F` to the point
$`\operatorname{facePoint}(F, \psi)`, and every point is obtained in this way from its support face
({forward}`AddMonoidAlgebra.faceStratumEquiv`). So the points of $`\operatorname{Spec} R[M]` are the
disjoint union over the faces $`F` of $`M` of the character groups of the faces
({forward}`AddMonoidAlgebra.pointEquivSigma`).

The characters of $`M` with values in $`K^x`, the $`K`-points of the torus
$`\operatorname{Spec} R[\operatorname{gp} M]`, act on the points by multiplying the values on
monomials ({forward}`AddMonoidAlgebra.smul_algHom_apply_single`), and the action preserves support
faces. When $`M` is cancellative and $`K^x` is a divisible group, for instance when $`K` is an
algebraically closed field, every character of a face extends to a character of $`M`. So the torus
acts transitively on the points with a given support face, and these are exactly the torus orbits
({forward}`AddMonoidAlgebra.orbit_eq_faceStratum`). This is the decomposition of the geometric
points of an affine toric variety into torus orbits, one for each face, here with no normality or
finite generation hypothesis.

## Main definitions

* $`\operatorname{supportFace}(\varphi)`: the face of the exponents whose monomial does not vanish
  at $`\varphi`.
* $`\operatorname{facePoint}(F, \psi)`: the point extending a unit-valued character $`\psi` of the
  face $`F` by zero.
* {forward}`AddMonoidAlgebra.faceStratum` of $`R`, $`K` and $`F`: the points with support face $`F`.
* {forward}`AddMonoidAlgebra.faceStratumEquiv` of $`R`, $`K` and $`F`: the points with support face
  $`F` are the unit-valued characters of $`F`.
* $`\operatorname{pointEquivSigma}(R, M, K)`: the points are the pairs of a face and a unit-valued
  character of it.
* The action of the characters (monoid homomorphisms from $`\operatorname{Multiplicative} M` to
  $`K^x`) on the points.

## Main results

* {forward}`AddMonoidAlgebra.faceIdeal_le_ker_iff`: a point lies on the zero locus of the face ideal
  of $`F` exactly when its support face is contained in $`F`.
* {forward}`AddMonoidAlgebra.supportFace_smul`: the torus action preserves support faces.
* {forward}`AddMonoidAlgebra.exists_smul_eq_of_supportFace_eq` and
  {forward}`AddMonoidAlgebra.orbit_eq_faceStratum`: for cancellative $`M` and a semifield $`K` with
  divisible unit group, the torus orbit of a point is the set of points with the same support face.

## References

* B. Sturmfels, _Equations defining toric varieties_, Proposition 1.3.
* W. Fulton, _Introduction to Toric Varieties_, §3.1.
-/

public section

namespace AddMonoidAlgebra

open Multiplicative

variable {R M K : Type*} [CommSemiring R] [AddCommMonoid M]

/-! ### The support face of a point -/

section SupportFace

variable [CommSemiring K] [Algebra R K] [NoZeroDivisors K] [Nontrivial K]

/-- The *support face* of a point {lean}`φ` of $`\operatorname{Spec} R[M]` with values in a
commutative semiring {lean}`K` without zero divisors: the face of {lean}`M` of the exponents $`a`
whose monomial {forward_lean}`single a 1` does not vanish at {lean}`φ`. -/
def supportFace (φ : AddMonoidAlgebra R M →ₐ[R] K) : SaturatedAddSubmonoid M where
  carrier := {a | φ (single a 1) ≠ 0}
  zero_mem' := by simp [← one_def]
  add_mem' {a b} (ha : φ (single a 1) ≠ 0) (hb : φ (single b 1) ≠ 0) := by
    simpa [← map_mul, single_mul_single] using mul_ne_zero ha hb
  addSaturated := .of_left fun a b hab ha ↦ hab <| by
    rw [show single (a + b) (1 : R) = single a 1 * single b 1 by simp, map_mul, ha, zero_mul]

@[simp]
theorem mem_supportFace {φ : AddMonoidAlgebra R M →ₐ[R] K} {a : M} :
    a ∈ supportFace φ ↔ φ (single a 1) ≠ 0 :=
  Iff.rfl

/-- A monomial outside the support face of a point vanishes there. -/
theorem apply_single_eq_zero_of_notMem {φ : AddMonoidAlgebra R M →ₐ[R] K} {a : M} (r : R)
    (ha : a ∉ supportFace φ) : φ (single a r) = 0 := by
  have h0 : φ (single a 1) = 0 := by simpa using ha
  rw [← mul_one r, ← smul_single', map_smul, h0, smul_zero]

/-- A point lies on the zero locus of the face ideal of a submonoid {lean}`F` exactly when its
support face is contained in {lean}`F`: the closed face subscheme of a face {lean}`F` consists of
the points whose support face is a face contained in {lean}`F`. -/
theorem faceIdeal_le_ker_iff (φ : AddMonoidAlgebra R M →ₐ[R] K) (F : AddSubmonoid M) :
    F.faceIdeal R ≤ RingHom.ker (φ : _ →+* K) ↔ (supportFace φ).toAddSubmonoid ≤ F := by
  rw [AddSubmonoid.faceIdeal_le_iff]
  refine forall_congr' fun a ↦ ?_
  rw [RingHom.mem_ker, not_imp_comm]
  simp

end SupportFace

end AddMonoidAlgebra

/-! ### The point attached to a character of a face -/

namespace SaturatedAddSubmonoid

open AddMonoidAlgebra Multiplicative

variable {R M K : Type*} [CommSemiring R] [AddCommMonoid M] [CommSemiring K] [Algebra R K]

/-- The point of $`\operatorname{Spec} R[M]` extending a unit-valued character {lean}`ψ` of a face
{lean}`F` by zero: it sends $`\operatorname{single}(a, r)` to $`r \cdot \psi a` for $`a \in F` and
to $`0` otherwise. It is the restriction to the face followed by the point of
$`\operatorname{Spec} R[F]` given by {lean}`ψ`. -/
noncomputable def facePoint (F : SaturatedAddSubmonoid M) (ψ : Multiplicative F →* Kˣ) :
    AddMonoidAlgebra R M →ₐ[R] K :=
  (lift R K F ((Units.coeHom K).comp ψ)).comp (F.faceRestriction F.addSaturated R)

/-- The point attached to a character {lean}`ψ` of a face takes the value $`r \cdot \psi a` at
{lean}`single a r` for {lean}`a` in the face. -/
@[simp]
theorem facePoint_single_coe (F : SaturatedAddSubmonoid M) (ψ : Multiplicative F →* Kˣ) (a : F)
    (r : R) : F.facePoint ψ (single (a : M) r) = r • (ψ (ofAdd a) : K) := by
  simp [facePoint, F.faceRestriction_single_mem F.addSaturated a r, lift_single]

/-- The form of {name}`SaturatedAddSubmonoid.facePoint_single_coe` for an element {lean}`a` of
{lean}`M` with a proof that it lies in the face. -/
theorem facePoint_single_of_mem (F : SaturatedAddSubmonoid M) (ψ : Multiplicative F →* Kˣ)
    {a : M} (ha : a ∈ F) (r : R) :
    F.facePoint ψ (single a r) = r • (ψ (ofAdd ⟨a, ha⟩) : K) :=
  F.facePoint_single_coe ψ ⟨a, ha⟩ r

/-- The point attached to a character of a face vanishes on the monomials outside the face. -/
@[simp]
theorem facePoint_single_of_notMem (F : SaturatedAddSubmonoid M) (ψ : Multiplicative F →* Kˣ)
    {a : M} (ha : a ∉ F) (r : R) :
    F.facePoint ψ (single a r) = 0 := by
  rw [facePoint, AlgHom.comp_apply, F.faceRestriction_single_of_notMem F.addSaturated ha,
    map_zero]

/-- The support face of the point attached to a character of a face is that face. -/
@[simp]
theorem supportFace_facePoint [NoZeroDivisors K] [Nontrivial K] (F : SaturatedAddSubmonoid M)
    (ψ : Multiplicative F →* Kˣ) : supportFace (F.facePoint (R := R) ψ) = F := by
  refine SaturatedAddSubmonoid.ext' fun a ↦ ?_
  by_cases ha : a ∈ F
  · simp [F.facePoint_single_of_mem ψ ha, ha]
  · simp [F.facePoint_single_of_notMem ψ ha, ha]

end SaturatedAddSubmonoid

namespace AddMonoidAlgebra

open Multiplicative SaturatedAddSubmonoid

variable {R M K : Type*} [CommSemiring R] [AddCommMonoid M]

/-! ### The decomposition of the points by their support faces -/

section Stratum

variable [Semifield K] [Algebra R K]

variable (R K) in
/-- The points of $`\operatorname{Spec} R[M]` with values in {lean}`K` whose support face is
{lean}`F`. When {lean}`M` is cancellative and {lean}`K` is an algebraically closed field, this is
the orbit of the face {lean}`F` under the torus ({forward}`AddMonoidAlgebra.orbit_eq_faceStratum`).
-/
def faceStratum (F : SaturatedAddSubmonoid M) : Set (AddMonoidAlgebra R M →ₐ[R] K) :=
  {φ | supportFace φ = F}

@[simp]
theorem mem_faceStratum {F : SaturatedAddSubmonoid M} {φ : AddMonoidAlgebra R M →ₐ[R] K} :
    φ ∈ faceStratum R K F ↔ supportFace φ = F :=
  Iff.rfl

variable (R K) in
/-- The points with support face {lean}`F` are the characters of {lean}`F` with values in $`K^x`: a
point is sent to its values on the monomials of {lean}`F`, and a character to the point extending it
by zero. -/
noncomputable def faceStratumEquiv (F : SaturatedAddSubmonoid M) :
    faceStratum R K F ≃ (Multiplicative F →* Kˣ) where
  toFun φ :=
    { toFun a := Units.mk0 (φ.val (single (a.toAdd : M) 1)) <| by
        rw [← mem_supportFace, mem_faceStratum.mp φ.property]
        exact a.toAdd.property
      map_one' := Units.ext <| by simp [← one_def]
      map_mul' a b := Units.ext <| by
        simp [← map_mul, single_mul_single] }
  invFun ψ := ⟨F.facePoint ψ, F.supportFace_facePoint ψ⟩
  left_inv φ := Subtype.ext <| algHom_ext (fun a ↦ by
    by_cases ha : a ∈ F
    · simp [F.facePoint_single_of_mem _ ha]
    · rw [F.facePoint_single_of_notMem _ ha,
        apply_single_eq_zero_of_notMem _ (by rwa [mem_faceStratum.mp φ.property])])
    (Subsingleton.elim _ _)
  right_inv ψ := MonoidHom.ext fun a ↦ Units.ext <| by
    simp

/-- The character attached to a point with support face {lean}`F` is its value on the monomials of
{lean}`F`. -/
@[simp]
theorem coe_faceStratumEquiv_apply (F : SaturatedAddSubmonoid M) (φ : faceStratum R K F)
    (a : Multiplicative F) :
    (faceStratumEquiv R K F φ a : K) = φ.val (single (a.toAdd : M) 1) :=
  (rfl)

/-- The point attached to a character of {lean}`F` is the point extending it by zero. -/
@[simp]
theorem coe_faceStratumEquiv_symm_apply (F : SaturatedAddSubmonoid M)
    (ψ : Multiplicative F →* Kˣ) :
    ((faceStratumEquiv R K F).symm ψ : AddMonoidAlgebra R M →ₐ[R] K) = F.facePoint ψ :=
  (rfl)

variable (R M K) in
/-- *The decomposition of the points of a semigroup algebra by faces.* The {lean}`K`-points of
$`\operatorname{Spec} R[M]` are the disjoint union over the faces $`F` of {lean}`M` of the
characters of $`F` with values in $`K^x`: a point is sent to its support face and its values there.
-/
noncomputable def pointEquivSigma :
    (AddMonoidAlgebra R M →ₐ[R] K) ≃ Σ F : SaturatedAddSubmonoid M, (Multiplicative F →* Kˣ) :=
  (Equiv.sigmaFiberEquiv supportFace).symm.trans
    (Equiv.sigmaCongrRight fun F ↦ faceStratumEquiv R K F)

/-- The face component of the decomposition of a point is its support face. -/
@[simp]
theorem pointEquivSigma_apply_fst (φ : AddMonoidAlgebra R M →ₐ[R] K) :
    (pointEquivSigma R M K φ).fst = supportFace φ :=
  (rfl)

/-- A face and a character of it correspond to the point extending the character by zero. -/
@[simp]
theorem pointEquivSigma_symm_apply (F : SaturatedAddSubmonoid M) (ψ : Multiplicative F →* Kˣ) :
    (pointEquivSigma R M K).symm ⟨F, ψ⟩ = F.facePoint ψ :=
  (rfl)

end Stratum

/-! ### The torus action -/

section Torus

variable [CommSemiring K] [Algebra R K]

/-- The characters of {lean}`M` with values in $`K^x`, the {lean}`K`-points of the torus, act on the
{lean}`K`-points of $`\operatorname{Spec} R[M]` by multiplying the values on monomials:
$`(t \cdot \varphi)(\operatorname{single}(a, r)) = t(a) \cdot \varphi(\operatorname{single}(a, r))`.
-/
noncomputable instance instSMulAlgHom :
    SMul (Multiplicative M →* Kˣ) (AddMonoidAlgebra R M →ₐ[R] K) where
  smul t φ := lift R K M ((Units.coeHom K).comp t * (lift R K M).symm φ)

theorem smul_algHom_def (t : Multiplicative M →* Kˣ) (φ : AddMonoidAlgebra R M →ₐ[R] K) :
    t • φ = lift R K M ((Units.coeHom K).comp t * (lift R K M).symm φ) :=
  rfl

@[simp]
theorem smul_algHom_apply_single (t : Multiplicative M →* Kˣ) (φ : AddMonoidAlgebra R M →ₐ[R] K)
    (a : M) (r : R) : (t • φ) (single a r) = t (ofAdd a) * φ (single a r) := by
  rw [smul_algHom_def]
  simp [lift_single, ← mul_smul_comm, ← map_smul, smul_single]

noncomputable instance instMulActionAlgHom :
    MulAction (Multiplicative M →* Kˣ) (AddMonoidAlgebra R M →ₐ[R] K) where
  one_smul φ := algHom_ext (fun a ↦ by simp) (Subsingleton.elim _ _)
  mul_smul s t φ := algHom_ext (fun a ↦ by simp [mul_assoc]) (Subsingleton.elim _ _)

/-- The torus action preserves the support face of a point. -/
@[simp]
theorem supportFace_smul [NoZeroDivisors K] [Nontrivial K] (t : Multiplicative M →* Kˣ)
    (φ : AddMonoidAlgebra R M →ₐ[R] K) : supportFace (t • φ) = supportFace φ :=
  SaturatedAddSubmonoid.ext' fun a ↦ by simp

end Torus

/-! ### Transitivity of the torus action on the points with a given support face -/

section Orbit

variable [IsCancelAdd M] [Semifield K] [IsRootableBy Kˣ ℕ] [Algebra R K]

/-- When {lean}`M` is cancellative and the units of the semifield {lean}`K` form a divisible group,
as for an algebraically closed field
({name (scope := "TauCeti.FieldTheory.IsAlgClosed.Units")}`TauCeti.IsAlgClosed.unitsIsRootableByNat`),
the torus acts transitively on the points with a given support face: every character of the face
extends to a character of {lean}`M`. -/
theorem exists_smul_eq_of_supportFace_eq {φ φ' : AddMonoidAlgebra R M →ₐ[R] K}
    (h : supportFace φ = supportFace φ') : ∃ t : Multiplicative M →* Kˣ, t • φ = φ' := by
  set F := supportFace φ
  let c := faceStratumEquiv R K F ⟨φ, mem_faceStratum.mpr rfl⟩
  let c' := faceStratumEquiv R K F ⟨φ', mem_faceStratum.mpr h.symm⟩
  -- Extend the quotient of the characters of `φ'` and `φ` on `F` to a character of `M`.
  obtain ⟨t, ht⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (f := (F.toAddSubmonoid.subtype).toMultiplicative)
    (fun a b hab ↦ by simpa using hab) (c' / c)
  refine ⟨t, algHom_ext (fun a ↦ ?_) (Subsingleton.elim _ _)⟩
  rw [smul_algHom_apply_single]
  by_cases ha : a ∈ F
  · let b : Multiplicative F := ofAdd ⟨a, ha⟩
    have htb : t (ofAdd a) = c' b / c b := by simpa [b] using DFunLike.congr_fun ht b
    rw [htb, Units.val_div_eq_div_val, coe_faceStratumEquiv_apply, coe_faceStratumEquiv_apply]
    exact div_mul_cancel₀ _ (mem_supportFace.mp ha)
  · rw [apply_single_eq_zero_of_notMem _ ha, apply_single_eq_zero_of_notMem _ (by rwa [← h]),
      mul_zero]

/-- *The orbit decomposition.* When {lean}`M` is cancellative and the units of the semifield
{lean}`K` form a divisible group, as for an algebraically closed field, the torus orbit of a point
of $`\operatorname{Spec} R[M]` is the set of points with the same support face; so the orbits
correspond to the faces of {lean}`M`. -/
theorem orbit_eq_faceStratum (φ : AddMonoidAlgebra R M →ₐ[R] K) :
    MulAction.orbit (Multiplicative M →* Kˣ) φ = faceStratum R K (supportFace φ) := by
  ext φ'
  refine ⟨?_, fun h ↦ exists_smul_eq_of_supportFace_eq (Eq.symm h)⟩
  rintro ⟨t, rfl⟩
  exact supportFace_smul t φ

end Orbit

end AddMonoidAlgebra
