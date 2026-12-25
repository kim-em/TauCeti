/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Parabolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewAdjoint
import TauCeti.Algebra.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The modulus character of the Siegel parabolic of a doubled hermitian space

Let $`E / F` be a quadratic étale algebra with involution {name}`star` (formally: a commutative
$`F`-algebra whose {name}`star` has fixed ring $`F` and which has a unit $`t` with
{forward_lean}`star t = -t`), and let $`(V, h)` be a signed hermitian space over $`E` of rank $`n`.
The Siegel parabolic $`P = M N` of the doubled space $`V \oplus (-V)`
({name}`LinearMap.siegelParabolic`) has unipotent radical the maps $`n(X)` for the skew-adjoint
endomorphisms $`X` of $`V` ({name}`LinearMap.mem_siegelRadical_iff_exists_siegelUnipotentHom`), an
$`F`-vector space of dimension $`n^2` ({name}`TauCeti.SignedHermitianSpace.skewAdjointSubmodule`,
{name}`TauCeti.SignedHermitianSpace.finrank_skewAdjointSubmodule`). A Levi element $`m(a, d)`,
acting by $`d` on the diagonal, with multiplier $`c \in F`, $`h(a(x), d(y)) = c \cdot h(x, y)`, acts
on it by conjugation, $`m(a, d) n(X) m(a, d)^{-1} = n(d X a^{-1})`
({forward}`TauCeti.SignedHermitianSpace.siegelLeviConj`). More generally every $`p \in P` normalizes
$`N`, and conjugation by $`p` is an $`F`-linear action $`\operatorname{Ad}(p)` on these coordinates
({forward}`TauCeti.SignedHermitianSpace.siegelRadicalConj`), which for $`p = m(a, d) n(Z)` is
$`X \mapsto d X a^{-1}`. The modulus character of $`P` is the absolute value of the determinant of
this action ({forward}`TauCeti.SignedHermitianSpace.siegelModulus`), and this file computes the
determinant:

$`\det_F (X \mapsto d X a^{-1}) = c^{-n^2} \cdot N_{E/F}(\det d)^n`

({forward}`TauCeti.SignedHermitianSpace.det_siegelLeviConj`). On the unitary group, $`c = 1`, this
is $`N_{E/F}(\det \Delta(m))^n` for the restriction $`\Delta` to the diagonal. Here maps compose as
functions. With matrices acting on row vectors, as in Eischen–Harris–Li–Skinner, matrix products
compose maps in the opposite order, matrix conjugation $`n \mapsto m n m^{-1}` is the action of
$`m^{-1}`, and the determinant becomes $`c^{n^2} \cdot N_{E/F}(\det d)^{-n}`
({forward}`TauCeti.SignedHermitianSpace.det_siegelLeviConj_symm`): this is
$`\delta(m(B, \lambda)) = |\lambda|_F^{n^2} |\det B|_E^{-n}` before taking absolute values. Taking
them, $`\delta(p) = |\nu(p)|_F^{-n^2} |\det \Delta(p)|_E^n` for the multiplier $`\nu(p)` and the
restriction $`\Delta(p)` to the diagonal ({forward}`TauCeti.SignedHermitianSpace.siegelModulus_eq`);
on the unitary group this is $`\delta_{EHLS}(p) = |\det \Delta(p)|_E^n`, which becomes
$`\delta_{EHLS}^{-1}` in the row-vector convention.

The proof chooses a basis and passes to the coordinates $`X \mapsto U [X]`, where $`U` is the Gram
matrix of $`h` rescaled to be hermitian. They identify the skew-adjoint endomorphisms with the
skew-hermitian matrices ({name}`TauCeti.SignedHermitianSpace.exists_skewAdjointSubmodule_equiv`) and
the action with the scaled congruence $`Y \mapsto c^{-1} C Y C^H` for a matrix $`C` with
$`\det C = \det d`, whose determinant is {name}`Matrix.det_smul_skewAdjointConjugate`.

## Main definitions

* {forward}`TauCeti.SignedHermitianSpace.siegelLeviConj`: the action $`X \mapsto d X a^{-1}` of a
  Levi element $`m(a, d)` with multiplier $`c` on the skew-adjoint endomorphisms
  {name}`TauCeti.SignedHermitianSpace.skewAdjointSubmodule`, the coordinates of the unipotent
  radical.
* {forward}`TauCeti.SignedHermitianSpace.siegelRadicalConj`: the conjugation action of the Siegel
  parabolic on these coordinates, as a monoid homomorphism.
* {forward}`TauCeti.SignedHermitianSpace.siegelModulus`: the modulus character
  $`p \mapsto v(\det \operatorname{Ad}(p))` for a multiplicative map $`v`, such as the normalized
  absolute value of a local field.

## Main results

* {forward}`TauCeti.SignedHermitianSpace.siegelUnipotentHom_siegelLeviConj`: this action is
  conjugation in the Siegel parabolic.
* {forward}`TauCeti.SignedHermitianSpace.det_siegelLeviConj`: its determinant is
  $`c^{-n^2} \cdot N_{E/F}(\det d)^n`.
* {forward}`TauCeti.SignedHermitianSpace.det_siegelLeviConj_symm`: the determinant of the action of
  the inverse, $`c^{n^2} \cdot N_{E/F}(\det d)^{-n}`.
* {forward}`TauCeti.SignedHermitianSpace.siegelUnipotentHom_siegelRadicalConj`:
  $`p n(X) p^{-1} = n(\operatorname{Ad}(p) X)`.
* {forward}`TauCeti.SignedHermitianSpace.det_siegelRadicalConj`: the determinant of
  $`\operatorname{Ad}(p)` is $`\nu(p)^{-n^2} \cdot N_{E/F}(\det \Delta(p))^n`.
* {forward}`TauCeti.SignedHermitianSpace.siegelModulus_eq`,
  {forward}`TauCeti.SignedHermitianSpace.siegelModulus_inv`: the modulus character in the function
  and the row-vector conventions.
* {forward}`TauCeti.SignedHermitianSpace.siegelModulus_eq_of_snd_eq_one`: on the unitary group the
  modulus character is $`|\det \Delta(p)|_E^n`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, _p-adic L-functions for unitary groups_,
  Forum Math. Pi 8 (2020), §4.1.1–4.1.2.
* S. Gelbart, I. Piatetski-Shapiro and S. Rallis, *Explicit constructions of automorphic
  L-functions*, Lecture Notes in Math. 1254 (1987), Part A.
-/

public section

open Module Matrix

namespace TauCeti.SignedHermitianSpace

section LeviAction

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] {ε : ℤˣ} (H : SignedHermitianSpace E V (starRingEnd E) ε)

omit [Module F V] [IsScalarTower F E V] in
/-- If $`h(a(x), d(y)) = c \cdot h(x, y)` for a scalar $`c \in F`, then also
$`h(d(x), a(y)) = c \cdot h(x, y)`. -/
private theorem form_apply_apply_swap {a d : V ≃ₗ[E] V} {c : Fˣ}
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (x y : V) :
    H.form (d x) (a y) = c • H.form x y := by
  -- swap both sides with `form_swap`; `star` fixes the scalar `c ∈ F`
  rw [H.form_swap (a y), h, H.form_swap y x]
  simp [Units.smul_def, Algebra.smul_def, starRingEnd_apply, mul_left_comm]

omit [Module F V] [IsScalarTower F E V] [StarMul F] [TrivialStar F] [StarModule F E] in
/-- If $`m(a, d)` has multiplier {lean}`c`, $`h(a(x), d(y)) = c \cdot h(x, y)`, then
$`m(a^{-1}, d^{-1})` has multiplier $`c^{-1}`. -/
theorem form_symm_apply_symm_apply {a d : V ≃ₗ[E] V} {c : Fˣ}
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (x y : V) :
    H.form (a.symm x) (d.symm y) = c⁻¹ • H.form x y := by
  conv_rhs => rw [← a.apply_symm_apply x, ← d.apply_symm_apply y, h, inv_smul_smul]

variable (F) in
/-- The conjugation action $`X \mapsto d X a^{-1}` of a Levi element $`m(a, d)` of the Siegel
parabolic of $`V \oplus (-V)` with multiplier $`c \in F`, $`h(a(x), d(y)) = c \cdot h(x, y)`, on the
skew-adjoint endomorphisms of {lean}`V`. These are the coordinates $`X` of the unipotent radical
$`n(X)`, and $`m(a, d) n(X) m(a, d)^{-1} = n(d X a^{-1})`
({forward}`siegelUnipotentHom_siegelLeviConj`), so this is the adjoint action of the Levi factor on
the unipotent radical. -/
def siegelLeviConj (a d : V ≃ₗ[E] V) (c : Fˣ) (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    H.skewAdjointSubmodule F →ₗ[F] H.skewAdjointSubmodule F :=
  (LinearMap.mulLeft F (d : Module.End E V) ∘ₗ
    LinearMap.mulRight F (a.symm : Module.End E V)).restrict fun X hX ↦ by
    rw [mem_skewAdjointSubmodule_iff, LinearMap.mem_skewAdjointAddSubgroup_iff] at hX ⊢
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_apply_eq_comp, LinearEquiv.coe_toLinearMap]
    calc H.form (d (X (a.symm x))) y = H.form (d (X (a.symm x))) (a (a.symm y)) := by
          rw [a.apply_symm_apply]
      _ = c • H.form (X (a.symm x)) (a.symm y) := form_apply_apply_swap H h _ _
      _ = -(c • H.form (a.symm x) (X (a.symm y))) := by rw [hX, smul_neg]
      _ = -H.form x (d (X (a.symm y))) := by rw [← h, a.apply_symm_apply]

@[simp]
theorem coe_siegelLeviConj_apply (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (X : H.skewAdjointSubmodule F) :
    (H.siegelLeviConj F a d c h X : Module.End E V) =
      (d : Module.End E V) ∘ₗ (X : Module.End E V) ∘ₗ (a.symm : Module.End E V) :=
  (rfl)

/-- The action {name}`siegelLeviConj` is conjugation in the Siegel parabolic:
$`m(a, d) n(X) m(a, d)^{-1} = n(d X a^{-1})`. -/
theorem siegelUnipotentHom_siegelLeviConj [Invertible (2 : E)] (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (X : H.skewAdjointSubmodule F) :
    siegelUnipotentHom E V (.ofAdd (H.siegelLeviConj F a d c h X : Module.End E V)) =
      siegelLeviHom E V (a, d) * siegelUnipotentHom E V (.ofAdd (X : Module.End E V)) *
        (siegelLeviHom E V (a, d))⁻¹ := by
  rw [coe_siegelLeviConj_apply, siegelLeviHom_mul_siegelUnipotentHom_mul_inv]

end LeviAction

section Modulus

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Nontrivial E] [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : F)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

omit [Module.Free E V] [Module.Finite E V] in
/-- {forward}`det_siegelLeviConj` in a chosen basis. -/
private theorem det_siegelLeviConj_of_basis
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) {ι : Type*} [Fintype ι] (b : Basis ι E V)
    (a d : V ≃ₗ[E] V) (c : Fˣ) (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    LinearMap.det (H.siegelLeviConj F a d c h) =
      (c : F)⁻¹ ^ Fintype.card ι ^ 2 *
        Algebra.norm F (LinearMap.det (d : Module.End E V)) ^ Fintype.card ι := by
  classical
  have := isArtinianRing_of_mem_skewAdjoint hfix ht
  obtain ⟨u, U, e, hU, hUH, he⟩ := H.exists_skewAdjointSubmodule_equiv (F := F) ht b
  -- the Levi condition in coordinates: `[d]ᴴ U [a] = c U`
  have hD : (LinearMap.toMatrix b b d)ᴴ * (U : Matrix ι ι E) * LinearMap.toMatrix b b a =
      ((Units.map (algebraMap F E) c : Eˣ) : E) • (U : Matrix ι ι E) := by
    rw [hU, Matrix.mul_smul, smul_mul_assoc,
      LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix, smul_comm]
    congr 1
    ext i j
    simp [LinearMap.toMatrix₂_apply, form_apply_apply_swap H h, Units.smul_def, Algebra.smul_def]
  have hA : LinearMap.toMatrix b b a * LinearMap.toMatrix b b a.symm = 1 := by
    rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, LinearEquiv.comp_symm,
      LinearMap.toMatrix_id]
  set C : Matrix ι ι E :=
    (U : Matrix ι ι E) * LinearMap.toMatrix b b d * ((U⁻¹ : (Matrix ι ι E)ˣ) : Matrix ι ι E)
  -- in these coordinates the action is the scaled congruence by `C`
  have hconj : H.siegelLeviConj F a d c h =
      (e.symm : _ →ₗ[F] _) ∘ₗ ((c : F)⁻¹ • skewAdjointConjugate F C) ∘ₗ
        (e.symm.symm : _ →ₗ[F] _) := by
    refine LinearMap.ext fun X ↦ e.injective (Subtype.ext ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, LinearMap.smul_apply, Submodule.coe_smul,
      coe_skewAdjointConjugate_apply, he, coe_siegelLeviConj_apply]
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      ← Matrix.mul_assoc (LinearMap.toMatrix b b d),
      mul_mul_mul_eq_smul_mul_mul_conjTranspose U hUH hA _ hD, ← algebraMap_smul E]
    simp [C]
  rw [hconj, LinearMap.det_conj, det_smul_skewAdjointConjugate hfix ht, det_units_conj,
    LinearMap.det_toMatrix]

/-- *The determinant of the Levi action on the Siegel radical.* For a quadratic étale algebra
$`E / F` and a signed hermitian space {lean}`V` over {lean}`E` of rank $`n`, the conjugation
$`X \mapsto d X a^{-1}` of a Levi element $`m(a, d)` with multiplier {lean}`c` on the skew-adjoint
endomorphisms of {lean}`V` has {lean}`F`-determinant $`c^{-n^2} \cdot N_{E/F}(\det d)^n`. Its
absolute value is the modulus character of the Siegel parabolic of $`V \oplus (-V)` at $`m(a, d)`.
-/
theorem det_siegelLeviConj (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E))
    {t : Eˣ} (ht : (t : E) ∈ skewAdjoint E) (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    LinearMap.det (H.siegelLeviConj F a d c h) =
      (c : F)⁻¹ ^ finrank E V ^ 2 *
        Algebra.norm F (LinearMap.det (d : Module.End E V)) ^ finrank E V := by
  classical
  rw [Module.finrank_eq_card_chooseBasisIndex,
    H.det_siegelLeviConj_of_basis hfix ht (Module.Free.chooseBasis E V)]

/-- *The modulus in the row-vector convention.* For matrices acting on row vectors, products compose
maps in the opposite order, so the matrix conjugation $`n \mapsto m n m^{-1}` is
$`n \mapsto m^{-1} \circ n \circ m` on maps: the action of $`m(a, d)^{-1} = m(a^{-1}, d^{-1})`, of
multiplier $`c^{-1}`, on the radical. Its {lean}`F`-determinant is
$`c^{n^2} \cdot N(\det d{)^{-1}}^n`, which is
$`\delta(m(B, \lambda)) = |\lambda|^{n^2} |\det B|_E^{-n}` before absolute values. -/
theorem det_siegelLeviConj_symm
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    LinearMap.det (H.siegelLeviConj F a.symm d.symm c⁻¹ (H.form_symm_apply_symm_apply h)) =
      (c : F) ^ finrank E V ^ 2 *
        (Algebra.norm F (LinearMap.det (d : Module.End E V)))⁻¹ ^ finrank E V := by
  -- `det d⁻¹ = (det d)⁻¹`, through the unit-valued determinant `LinearEquiv.det`
  have hd : Algebra.norm F (LinearMap.det (d.symm : Module.End E V)) =
      (Algebra.norm F (LinearMap.det (d : Module.End E V)))⁻¹ := by
    rw [← LinearEquiv.coe_det, LinearEquiv.det_symm, map_inv, map_units_inv, LinearEquiv.coe_det]
  rw [det_siegelLeviConj H hfix ht, hd]
  simp

end Modulus

section RadicalConj

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

/-- In the coordinates $`p = m(a, d) n(Z)` of an element of the Siegel parabolic, conjugation by
{lean}`p` acts on the unipotent radical through {name}`siegelLeviConj`: as the $`n(X)` commute,
$`p n(X) p^{-1} = m(a, d) n(X) m(a, d)^{-1}`. -/
private theorem mul_siegelUnipotentHom_mul_inv_eq_siegelLeviConj
    (p : H.form.siegelParabolic F) {a d : V ≃ₗ[E] V} {Z : Module.End E V}
    (hp : siegelLeviHom E V (a, d) * siegelUnipotentHom E V (.ofAdd Z) =
      (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1)
    (h : ∀ x y, H.form (a x) (d y) = (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 • H.form x y)
    (X : H.skewAdjointSubmodule F) :
    (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 * siegelUnipotentHom E V (.ofAdd (X : Module.End E V)) *
        (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1⁻¹ =
      siegelUnipotentHom E V
        (.ofAdd (H.siegelLeviConj F a d (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 h X :
          Module.End E V)) := by
  have hc : Commute (siegelUnipotentHom E V (.ofAdd Z))
      (siegelUnipotentHom E V (.ofAdd (X : Module.End E V))) :=
    (Commute.all (Multiplicative.ofAdd Z) _).map _
  rw [siegelUnipotentHom_siegelLeviConj]
  conv_rhs => rw [← hc.mul_inv_cancel]
  simp only [← hp, _root_.mul_inv_rev, mul_assoc]

/-- An endomorphism of the coordinates of the unipotent radical is determined by the elements
$`n(L X)` of the radical. -/
private theorem ext_of_siegelUnipotentHom {L L' : Module.End F (H.skewAdjointSubmodule F)}
    (h : ∀ X : H.skewAdjointSubmodule F, siegelUnipotentHom E V (.ofAdd (L X : Module.End E V)) =
      siegelUnipotentHom E V (.ofAdd (L' X : Module.End E V))) :
    L = L' :=
  LinearMap.ext fun X ↦ Subtype.ext <| Multiplicative.ofAdd.injective <|
    siegelUnipotentHom_injective (h X)

private theorem exists_siegelRadicalConj (p : H.form.siegelParabolic F) :
    ∃ L : Module.End F (H.skewAdjointSubmodule F), ∀ X : H.skewAdjointSubmodule F,
      siegelUnipotentHom E V (.ofAdd (L X : Module.End E V)) =
        (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 *
          siegelUnipotentHom E V (.ofAdd (X : Module.End E V)) *
            (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1⁻¹ := by
  obtain ⟨a, d, Z, hp, h, -, -⟩ :=
    LinearMap.mem_siegelParabolic_iff_exists_siegelLeviHom_mul_siegelUnipotentHom.1 p.property
  exact ⟨H.siegelLeviConj F a d _ h, fun X ↦
    (H.mul_siegelUnipotentHom_mul_inv_eq_siegelLeviConj p hp h X).symm⟩

variable (F) in
/-- *The conjugation action of the Siegel parabolic on its unipotent radical.* An element $`p` of
the Siegel parabolic $`P` of $`V \oplus (-V)` normalizes the unipotent radical $`N`, the group of
the $`n(X)` for the skew-adjoint endomorphisms $`X` of {lean}`V`, and acts on these coordinates
{lean}`F`-linearly: $`p n(X) p^{-1} = n(\operatorname{Ad}(p) X)`
({forward}`siegelUnipotentHom_siegelRadicalConj`). For $`p = m(a, d) n(Z)` this is
$`X \mapsto d X a^{-1}` ({forward}`siegelRadicalConj_eq_siegelLeviConj`).
-/
noncomputable def siegelRadicalConj :
    H.form.siegelParabolic F →* Module.End F (H.skewAdjointSubmodule F) where
  toFun p := (H.exists_siegelRadicalConj p).choose
  map_one' := H.ext_of_siegelUnipotentHom fun X ↦ by
    rw [(H.exists_siegelRadicalConj 1).choose_spec]
    simp
  map_mul' p q := H.ext_of_siegelUnipotentHom fun X ↦ by
    rw [(H.exists_siegelRadicalConj (p * q)).choose_spec, mul_apply_eq_comp,
      (H.exists_siegelRadicalConj p).choose_spec, (H.exists_siegelRadicalConj q).choose_spec]
    simp [mul_assoc]

/-- The defining property of {name}`siegelRadicalConj`:
$`p n(X) p^{-1} = n(\operatorname{Ad}(p) X)`. -/
theorem siegelUnipotentHom_siegelRadicalConj (p : H.form.siegelParabolic F)
    (X : H.skewAdjointSubmodule F) :
    siegelUnipotentHom E V (.ofAdd (H.siegelRadicalConj F p X : Module.End E V)) =
      (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 *
        siegelUnipotentHom E V (.ofAdd (X : Module.End E V)) *
          (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1⁻¹ :=
  (H.exists_siegelRadicalConj p).choose_spec X

/-- {name}`siegelRadicalConj` is characterized by its defining property. -/
theorem siegelRadicalConj_eq_iff (p : H.form.siegelParabolic F)
    (L : Module.End F (H.skewAdjointSubmodule F)) :
    H.siegelRadicalConj F p = L ↔ ∀ X : H.skewAdjointSubmodule F,
      siegelUnipotentHom E V (.ofAdd (L X : Module.End E V)) =
        (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 *
          siegelUnipotentHom E V (.ofAdd (X : Module.End E V)) *
            (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1⁻¹ := by
  refine ⟨fun h X ↦ h ▸ H.siegelUnipotentHom_siegelRadicalConj p X, fun h ↦ ?_⟩
  refine H.ext_of_siegelUnipotentHom fun X ↦ ?_
  rw [H.siegelUnipotentHom_siegelRadicalConj, h]

/-- *The conjugation action in Levi coordinates.* For $`p = m(a, d) n(Z)` in the Siegel parabolic,
of multiplier $`c`, conjugation by {lean}`p` acts on the radical as $`X \mapsto d X a^{-1}`. -/
theorem siegelRadicalConj_eq_siegelLeviConj (p : H.form.siegelParabolic F)
    {a d : V ≃ₗ[E] V} {Z : Module.End E V}
    (hp : siegelLeviHom E V (a, d) * siegelUnipotentHom E V (.ofAdd Z) =
      (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).1)
    (h : ∀ x y, H.form (a x) (d y) = (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 • H.form x y) :
    H.siegelRadicalConj F p = H.siegelLeviConj F a d _ h :=
  (H.siegelRadicalConj_eq_iff p _).2 fun X ↦
    (H.mul_siegelUnipotentHom_mul_inv_eq_siegelLeviConj p hp h X).symm

/-- The unipotent radical, which is commutative, acts trivially on itself by conjugation. -/
theorem siegelRadicalConj_eq_one_of_mem_siegelRadical (p : H.form.siegelParabolic F)
    (hp : (p : ((V × V) ≃ₗ[E] V × V) × Fˣ) ∈ H.form.siegelRadical F) :
    H.siegelRadicalConj F p = 1 := by
  obtain ⟨-, Z, -, hZ⟩ := LinearMap.mem_siegelRadical_iff_exists_siegelUnipotentHom.1 hp
  refine (H.siegelRadicalConj_eq_iff p 1).2 fun X ↦ ?_
  rw [← hZ, ((Commute.all (Multiplicative.ofAdd Z) (.ofAdd (X : Module.End E V))).map
    (siegelUnipotentHom E V)).mul_inv_cancel, one_apply_eq_self]

variable {G₀ : Type*} [MonoidWithZero G₀]

variable (F) in
/-- *The modulus character of the Siegel parabolic.* For a multiplicative map $`v : F \to G_0`, the
character $`p \mapsto v(\det_F \operatorname{Ad}(p))` of the Siegel parabolic $`P = M N` of
$`V \oplus (-V)`, where $`\operatorname{Ad}(p)` is the conjugation action {name}`siegelRadicalConj`
of $`p` on the unipotent radical $`N`. For the normalized absolute value $`v = |\cdot|_F` of a local
field {lean}`F` this is the modulus character
$`\delta_P(p) = |\det \operatorname{Ad}(p)|_{\operatorname{Lie} N}|_F` of $`P`. -/
noncomputable def siegelModulus (v : F →*₀ G₀) : H.form.siegelParabolic F →* G₀ :=
  (v : F →* G₀).comp (LinearMap.det.comp (H.siegelRadicalConj F))

@[simp]
theorem siegelModulus_apply (v : F →*₀ G₀) (p : H.form.siegelParabolic F) :
    H.siegelModulus F v p = v (LinearMap.det (H.siegelRadicalConj F p)) :=
  (rfl)

/-- The modulus character is trivial on the unipotent radical. -/
theorem siegelModulus_eq_one_of_mem_siegelRadical (v : F →*₀ G₀) (p : H.form.siegelParabolic F)
    (hp : (p : ((V × V) ≃ₗ[E] V × V) × Fˣ) ∈ H.form.siegelRadical F) :
    H.siegelModulus F v p = 1 := by
  rw [siegelModulus_apply, H.siegelRadicalConj_eq_one_of_mem_siegelRadical p hp, map_one,
    map_one]

end RadicalConj

section ModulusCharacter

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Nontrivial E] [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

/-- *The determinant of the conjugation action of the Siegel parabolic.* For a quadratic étale
algebra $`E / F` and a signed hermitian space {lean}`V` over {lean}`E` of rank $`n`, an element
{lean}`p` of the Siegel parabolic of $`V \oplus (-V)` with multiplier $`\nu(p)` and restriction
$`\Delta(p)` to the diagonal acts on the unipotent radical with {lean}`F`-determinant
$`\nu(p)^{-n^2} \cdot N_{E/F}(\det \Delta(p))^n`. -/
theorem det_siegelRadicalConj
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (p : H.form.siegelParabolic F) :
    LinearMap.det (H.siegelRadicalConj F p) =
      ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F)⁻¹ ^ finrank E V ^ 2 *
        Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V)) ^
          finrank E V := by
  -- `2` is invertible in `F` since it is in the nontrivial `F`-algebra `E`
  have : Invertible (2 : F) := invertibleOfNonzero fun h2 ↦
    (isUnit_of_invertible (2 : E)).ne_zero <| by
      rw [← map_ofNat (algebraMap F E) 2, h2, map_zero]
  obtain ⟨a, d, Z, hp, h, -, -⟩ :=
    LinearMap.mem_siegelParabolic_iff_exists_siegelLeviHom_mul_siegelUnipotentHom.1 p.property
  rw [H.siegelRadicalConj_eq_siegelLeviConj p hp h, det_siegelLeviConj H hfix ht,
    LinearMap.siegelDiagHom_eq_of_eq_siegelLeviHom_mul_siegelUnipotentHom p hp]

/-- *The modulus character of the Siegel parabolic.* For a multiplicative $`v : F \to G_0`, such as
the normalized absolute value of a local field, and with $`|z|_E = v (N_{E/F} z)`, the modulus
character of the Siegel parabolic of $`V \oplus (-V)`, {lean}`V` of rank $`n`, is
$`\delta(p) = v(\nu(p))^{-n^2} \cdot |\det \Delta(p)|_E^n` in terms of the multiplier $`\nu(p)` and
the restriction $`\Delta(p)` to the diagonal. -/
theorem siegelModulus_eq {G₀ : Type*} [GroupWithZero G₀]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (v : F →*₀ G₀) (p : H.form.siegelParabolic F) :
    H.siegelModulus F v p =
      (v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F))⁻¹ ^ finrank E V ^ 2 *
        v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) ^
          finrank E V := by
  rw [siegelModulus_apply, H.det_siegelRadicalConj hfix ht, map_mul, map_pow, map_pow, map_inv₀]

/-- *The modulus character in the row-vector convention.* With matrices acting on row vectors, as in
Eischen–Harris–Li–Skinner, matrix products compose maps in the opposite order, so the matrix group
of $`V \oplus (-V)` is identified with the group of its automorphisms through $`M \mapsto p^{-1}`,
where {lean}`p` is the map $`x \mapsto x M`. The element $`m(B, \lambda)`, whose map {lean}`p` has
multiplier $`\lambda` and restriction $`x \mapsto x B` to the diagonal, thus has modulus
$`\delta(p^{-1}) = v(\lambda)^{n^2} \cdot |\det B|_E^{-n}`. -/
theorem siegelModulus_inv {G₀ : Type*} [GroupWithZero G₀]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (v : F →*₀ G₀) (p : H.form.siegelParabolic F) :
    H.siegelModulus F v p⁻¹ =
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) ^ finrank E V ^ 2 *
        (v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))))⁻¹ ^
          finrank E V := by
  rw [map_inv, H.siegelModulus_eq hfix ht, _root_.mul_inv_rev, inv_pow, inv_inv, inv_pow]
  exact (((Commute.all _ _).map v).pow_pow _ _).inv_left₀.eq

/-- *The modulus character on the unitary group.* On the elements of the Siegel parabolic of
multiplier $`1`, the modulus character is $`\delta(p) = |\det \Delta(p)|_E^n`, the character
$`\delta_{EHLS}` of Eischen–Harris–Li–Skinner. Their matrices act on row vectors, which replaces
{lean}`p` by $`p^{-1}` ({name}`siegelModulus_inv`), so in their convention the modulus is
$`\delta_{EHLS}^{-1}`. -/
theorem siegelModulus_eq_of_snd_eq_one {G₀ : Type*} [GroupWithZero G₀]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (v : F →*₀ G₀) (p : H.form.siegelParabolic F)
    (hp : (p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 = 1) :
    H.siegelModulus F v p =
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) ^
        finrank E V := by
  simp [H.siegelModulus_eq hfix ht, hp]

end ModulusCharacter

end TauCeti.SignedHermitianSpace
