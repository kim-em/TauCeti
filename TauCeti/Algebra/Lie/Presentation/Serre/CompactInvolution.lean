/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Conjugate
public import TauCeti.Algebra.Lie.Presentation.Serre.Automorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugate-linear Chevalley involution of a Serre presentation

Over a commutative ring $`R` with an involution {name}`star` (complex conjugation for
$`R = \mathbb{C}`), the Lie algebra {name}`Matrix.ToLieAlgebra` (for $`R` and $`CM`) presented by
Serre's relations carries a _conjugate-linear_ involution $`\tau` with $`\tau H_i = -H_i`,
$`\tau E_i = -F_i`, $`\tau F_i = -E_i`, preserving brackets and satisfying
$`\tau(c \cdot x) = \operatorname{star}(c) \cdot \tau(x)`. For a complex semisimple Lie algebra this
is the conjugation whose fixed points form the compact real form (Knapp, Section VI.1; Helgason,
Chapter III, Section 6).

It is constructed through the universal property of the presentation, applied to the _conjugate_ Lie
algebra {name}`TauCeti.ConjLieAlgebra` of {name}`Matrix.ToLieAlgebra` (for $`R` and $`CM`): the same
Lie ring, with $`c` acting as $`\operatorname{star}(c)`. Serre's relations have integer
coefficients, so the signed exchange $`H_i \mapsto -H_i`, $`E_i \mapsto -F_i`, $`F_i \mapsto -E_i`
of the generators is still a Serre system there, and the $`R`-linear homomorphism it induces into
the conjugate algebra is a conjugate-linear map of {name}`Matrix.ToLieAlgebra` (for $`R` and $`CM`)
to itself.

Unlike {name}`TauCeti.serreChevalleyInvolution`, which is $`R`-linear, $`\tau` conjugates the
scalars. For $`R = \mathbb{C}` this is what makes $`(x, y) \mapsto -B(x, \tau y)` Hermitian, and the
fixed set of $`\tau` a real form rather than a complex subalgebra. When {name}`star` is trivial, as
for $`\mathbb{Z}`, $`\mathbb{Q}` or $`\mathbb{R}`, $`\tau` is the Chevalley involution
({forward}`TauCeti.serreCompactInvolution_eq_serreChevalleyInvolution`).

## Main definitions

* {forward}`TauCeti.serreCompactInvolution`: the conjugate-linear involution $`\tau` of
  {name}`Matrix.ToLieAlgebra` (for $`R` and $`CM`).

## Main results

* {forward}`TauCeti.IsSerreSystem.toConj`: a Serre system is a Serre system in the conjugate Lie
  algebra.
* {forward}`TauCeti.serreCompactInvolution_serreH` and its companions: the values on the generators.
* {forward}`TauCeti.serreCompactInvolution_lie`: $`\tau` preserves brackets.
* {forward}`TauCeti.serreCompactInvolution_serreCompactInvolution`: $`\tau \circ \tau = id`.
* {forward}`TauCeti.eq_serreCompactInvolution`: $`\tau` is the unique bracket-preserving
  conjugate-linear map with these values on the generators.
* {forward}`TauCeti.serreCompactInvolution_eq_serreChevalleyInvolution`: for a trivial star, $`\tau`
  is the Chevalley involution.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Birkhäuser, 2002, Section VI.1.
* S. Helgason, _Differential Geometry, Lie Groups, and Symmetric Spaces_, Academic Press, 1978,
  Chapter III, Section 6.
-/

public section

namespace TauCeti

variable {B : Type*} (R : Type*) [CommRing R] [StarRing R] (CM : Matrix B B ℤ)

open ConjLieAlgebra

variable {R CM} in
/-- A Serre system in {lean}`L` is a Serre system in the conjugate Lie algebra: Serre's relations
have integer coefficients, so they pass through the $`\mathbb{Z}`-linear identification
{name}`TauCeti.ConjLieAlgebra.toConj`. -/
theorem IsSerreSystem.toConj {L : Type*} [LieRing L] [LieAlgebra R L] {H E F : B → L}
    (h : IsSerreSystem R CM H E F) :
    IsSerreSystem R CM (toConj ∘ H) (toConj ∘ E) (toConj ∘ F) :=
  ((h.changeScalars (S := ℤ)).map ConjLieAlgebra.toConj.toLieHom).changeScalars

variable [DecidableEq B]

variable {R} in
/-- The homomorphism into the conjugate algebra inducing {forward}`TauCeti.serreCompactInvolution`.
-/
private noncomputable def serreCompactHom :
    Matrix.ToLieAlgebra R CM →ₗ⁅R⁆ ConjLieAlgebra (Matrix.ToLieAlgebra R CM) :=
  serreLift (isSerreSystem_serre R CM).neg_swap.toConj

/-- The *conjugate-linear Chevalley involution* $`\tau` of {lean}`Matrix.ToLieAlgebra R CM`: the
bracket-preserving map with $`\tau(c \cdot x) = \operatorname{star}(c) \cdot \tau(x)` and
$`H_i \mapsto -H_i`, $`E_i \mapsto -F_i`, $`F_i \mapsto -E_i`. For $`R = \mathbb{C}` and a Cartan
matrix {lean}`CM`, its fixed points are the compact real form. -/
noncomputable def serreCompactInvolution :
    Matrix.ToLieAlgebra R CM →ₛₗ[starRingEnd R] Matrix.ToLieAlgebra R CM :=
  semilinearOfLieHom (serreCompactHom CM)

variable {R CM}

private theorem serreCompactInvolution_apply (x : Matrix.ToLieAlgebra R CM) :
    serreCompactInvolution R CM x = toConj.symm (serreCompactHom CM x) :=
  rfl

variable (R CM) in
/-- $`\tau` sends $`H_i` to $`-H_i`. -/
@[simp]
theorem serreCompactInvolution_serreH (i : B) :
    serreCompactInvolution R CM (serreH R CM i) = -serreH R CM i := by
  rw [serreCompactInvolution_apply, serreCompactHom, serreLift_serreH, Function.comp_apply,
    LieEquiv.symm_apply_apply]

variable (R CM) in
/-- $`\tau` sends $`E_i` to $`-F_i`. -/
@[simp]
theorem serreCompactInvolution_serreE (i : B) :
    serreCompactInvolution R CM (serreE R CM i) = -serreF R CM i := by
  rw [serreCompactInvolution_apply, serreCompactHom, serreLift_serreE, Function.comp_apply,
    LieEquiv.symm_apply_apply]

variable (R CM) in
/-- $`\tau` sends $`F_i` to $`-E_i`. -/
@[simp]
theorem serreCompactInvolution_serreF (i : B) :
    serreCompactInvolution R CM (serreF R CM i) = -serreE R CM i := by
  rw [serreCompactInvolution_apply, serreCompactHom, serreLift_serreF, Function.comp_apply,
    LieEquiv.symm_apply_apply]

/-- $`\tau` preserves brackets. -/
@[simp]
theorem serreCompactInvolution_lie (x y : Matrix.ToLieAlgebra R CM) :
    serreCompactInvolution R CM ⁅x, y⁆ =
      ⁅serreCompactInvolution R CM x, serreCompactInvolution R CM y⁆ :=
  semilinearOfLieHom_lie (serreCompactHom CM) x y

/-- $`\tau` is the unique bracket-preserving conjugate-linear map of
{lean}`Matrix.ToLieAlgebra R CM` sending $`E_i` to $`-F_i` and $`F_i` to $`-E_i`; its value $`-H_i`
on $`H_i = [E_i, F_i]` is then forced. -/
theorem eq_serreCompactInvolution
    {f : Matrix.ToLieAlgebra R CM →ₛₗ[starRingEnd R] Matrix.ToLieAlgebra R CM}
    (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆)
    (hE : ∀ i, f (serreE R CM i) = -serreF R CM i)
    (hF : ∀ i, f (serreF R CM i) = -serreE R CM i) :
    f = serreCompactInvolution R CM := by
  have h : lieHomOfSemilinear f hf = serreCompactHom CM :=
    eq_serreLift (fun i => by rw [lieHomOfSemilinear_apply, hE, Function.comp_apply])
      fun i => by rw [lieHomOfSemilinear_apply, hF, Function.comp_apply]
  rw [serreCompactInvolution, ← h, semilinearOfLieHom_lieHomOfSemilinear]

/-- Applying $`\tau` twice returns the original element. -/
@[simp]
theorem serreCompactInvolution_serreCompactInvolution (x : Matrix.ToLieAlgebra R CM) :
    serreCompactInvolution R CM (serreCompactInvolution R CM x) = x := by
  let g : Matrix.ToLieAlgebra R CM →ₗ⁅R⁆ Matrix.ToLieAlgebra R CM :=
    { toFun y := serreCompactInvolution R CM (serreCompactInvolution R CM y)
      map_add' y z := by simp only [map_add]
      map_smul' c y := by simp only [map_smulₛₗ, starRingEnd_self_apply, RingHom.id_apply]
      map_lie' := by simp only [serreCompactInvolution_lie, implies_true] }
  have h : g = LieHom.id := serre_hom_ext (fun i => by simp [g]) fun i => by simp [g]
  exact DFunLike.congr_fun h x

variable (R CM) in
/-- $`\tau` is an involution. -/
theorem serreCompactInvolution_involutive :
    Function.Involutive (serreCompactInvolution R CM) :=
  serreCompactInvolution_serreCompactInvolution

/-- For a trivial star, as on $`\mathbb{Z}`, $`\mathbb{Q}` or $`\mathbb{R}`, $`\tau` is the
Chevalley involution. -/
theorem serreCompactInvolution_eq_serreChevalleyInvolution [TrivialStar R]
    (x : Matrix.ToLieAlgebra R CM) :
    serreCompactInvolution R CM x = serreChevalleyInvolution R CM x := by
  let g : Matrix.ToLieAlgebra R CM →ₗ⁅R⁆ Matrix.ToLieAlgebra R CM :=
    { toFun := serreCompactInvolution R CM
      map_add' := map_add _
      map_smul' c y := by simp only [map_smulₛₗ, starRingEnd_apply, star_trivial,
        RingHom.id_apply]
      map_lie' := serreCompactInvolution_lie _ _ }
  have h : g = (serreChevalleyInvolution R CM :
      Matrix.ToLieAlgebra R CM →ₗ⁅R⁆ Matrix.ToLieAlgebra R CM) :=
    eq_serreChevalleyInvolution R CM (fun i => by simp [g]) fun i => by simp [g]
  exact DFunLike.congr_fun h x

end TauCeti
