/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic
public import TauCeti.RingTheory.Derivation.ExtDeriv

import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.ModuleValued
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Rham complex of a module with connection

Let $`d : A \to \Omega` be a derivation of a commutative $`R`-algebra $`A`, and let $`D` be an
exterior derivative on $`\bigwedge\Omega = \operatorname{ExteriorAlgebra}(A, \Omega)` extending it
({name}`Derivation.IsExtDeriv`), such as the algebraic exterior derivative on Kähler forms or the
exterior derivative on the universally finite forms of a dagger algebra. A connection
$`\nabla : M \to M \otimes \Omega` on an $`A`-module $`M` extends to the $`R`-linear map

$`d\nabla : M \otimes \bigwedge\Omega \to M \otimes \bigwedge\Omega`,
$`d\nabla (m \otimes \xi) = \nabla m \land \xi + m \otimes D \xi`

({forward}`TauCeti.ModuleConnection.extDeriv`), which raises the exterior degree by one and
satisfies the graded Leibniz rule for right multiplication by forms. The forms stand on the right of
the sections, matching the values $`M \otimes \Omega` of {name}`TauCeti.ModuleConnection`; under the
exchange $`\omega \otimes m \mapsto m \otimes \omega` this is the differential
$`\omega \otimes m \mapsto D \omega \otimes m + (-1)^j \omega \land \nabla m` of forms of degree
$`j` written on the left.

The _curvature_ of $`\nabla` is $`K = d\nabla \circ \nabla : M \to M \otimes \bigwedge^2\Omega`. It
is $`A`-linear, and $`d\nabla (d\nabla (m \otimes \xi)) = K m \land \xi`. So $`d\nabla` squares to
zero exactly when the curvature vanishes, that is, when $`\nabla` is _integrable_; then
$`(M \otimes \bigwedge^\bullet\Omega, d\nabla)` is the de Rham complex of $`(M, \nabla)`. The
connection $`d` on $`A` itself is integrable, and its exterior derivative is $`D`.

A descending filtration $`F` of $`M` satisfies _Griffiths transversality_ when
$`\nabla (F j) \subseteq F (j - 1) \otimes \Omega`. Then the forms
$`F(-n) \otimes \bigwedge^n\Omega` of degree $`n` form a subcomplex: $`d\nabla` maps them into
$`F(-(n + 1)) \otimes \bigwedge^{n+1}\Omega`. This is the filtered de Rham complex
$`n \mapsto \bigwedge^n\Omega \otimes F^{-n} M` through which filtered modules with integrable
connection, such as the de Rham realizations of filtered Frobenius modules with connection,
contribute to syntomic cohomology.

Maps of de Rham complexes come from horizontal maps. More generally, let $`g : A \to B` be a ring
homomorphism, $`\varphi : \Omega \to \Omega'` a $`g`-semilinear map of one-forms whose induced map
of forms {name}`ExteriorAlgebra.semilinearMap` φ intertwines the exterior derivatives, and
$`f : M \to N` a $`g`-semilinear map horizontal along $`\varphi`. Then
$`m \otimes \xi \mapsto f(m) \otimes \operatorname{semilinearMap}(\varphi)(\xi)` intertwines the
exterior derivatives of the connections, and it carries the filtered forms
$`F(-n) \otimes \bigwedge^n\Omega` into $`F'(-n) \otimes \bigwedge^n\Omega'` when $`f` carries
$`F(j)` into $`F'(j)` ({name}`ExteriorAlgebra.map_semilinearMapLinear_mem_range`). For $`g` a
Frobenius lift this says that a horizontal Frobenius structure acts on the de Rham complex; for $`g`
the map from an algebra to its weak completion, that a horizontal comparison map carries algebraic
forms to overconvergent forms.

## Main definitions

* {forward}`TauCeti.ModuleConnection.extDeriv` applied to c and hD: the exterior derivative
  $`d\nabla` of a connection $`c`.
* {forward}`TauCeti.ModuleConnection.curvature` applied to c and hD: the curvature
  $`d\nabla \circ \nabla`, an $`A`-linear map.
* {forward}`TauCeti.ModuleConnection.IsIntegrable` applied to c and hD: the curvature vanishes.
* {forward}`TauCeti.ModuleConnection.IsGriffithsTransversal` applied to c and F:
  $`\nabla (F j) \subseteq F (j - 1) \otimes \Omega`.

## Main results

* {forward}`TauCeti.ModuleConnection.extDeriv_mulRight`: the graded Leibniz rule for $`d\nabla`.
* {forward}`TauCeti.ModuleConnection.extDeriv_extDeriv_tmul`:
  $`d\nabla (d\nabla (m \otimes \xi)) = K m \land \xi`.
* {forward}`TauCeti.ModuleConnection.extDeriv_comp_extDeriv_eq_zero_iff`: $`d\nabla` squares to zero
  if and only if the connection is integrable.
* {forward}`TauCeti.ModuleConnection.extDeriv_mem_range_lTensor_exteriorPower`: $`d\nabla` raises
  the exterior degree by one.
* {forward}`TauCeti.ModuleConnection.curvature_mem_range_lTensor_exteriorPower`: the curvature takes
  values in forms of degree two.
* {forward}`TauCeti.ModuleConnection.extDeriv_mem_range_map_of_isGriffithsTransversal`: under
  Griffiths transversality, the forms $`F(-n) \otimes \bigwedge^n\Omega` form a subcomplex.
* {forward}`TauCeti.ModuleConnection.IsSemilinearHorizontal.map_extDeriv`: semilinear horizontal
  maps commute with the exterior derivatives.
* {forward}`TauCeti.ModuleConnection.IsHorizontal.rTensor_extDeriv`: horizontal maps commute with
  the exterior derivatives, and hence with the curvatures.
* {forward}`TauCeti.ModuleConnection.lid_extDeriv_moduleConnection`,
  {forward}`TauCeti.ModuleConnection.isIntegrable_moduleConnection`: the connection $`d` on $`A` has
  exterior derivative $`D` and is integrable.

## References

* N. M. Katz, _Nilpotent connections and the monodromy theorem_, Publ. Math. IHÉS 39 (1970),
  (1.0) and (1.2). {url}`https://www.numdam.org/item/PMIHES_1970__39__175_0/`
* M. Asakura and K. Miyatani, _Milnor K-theory, F-isocrystals and syntomic regulators_,
  arXiv:2007.14255, Definition 2.1 and (2.2).
-/

public section

open TensorProduct CliffordAlgebra

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- The value $`\nabla m \land \xi + m \otimes D \xi` of the exterior derivative of {lean}`c` on
$`m \otimes \xi`. -/
private def extDerivPair (c : ModuleConnection d M)
    (D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω) :
    M →+ ExteriorAlgebra A Ω →+ M ⊗[A] ExteriorAlgebra A Ω where
  toFun m :=
    { toFun := fun ξ ↦
        (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ
      map_zero' := by simp
      map_add' := fun ξ η ↦ by
        rw [LinearMap.mulRight_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add, tmul_add]
        abel }
  map_zero' := by ext; simp
  map_add' m m' := by
    ext
    simp only [map_add, add_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
    abel

private theorem extDerivPair_apply (c : ModuleConnection d M) (m : M) (ξ : ExteriorAlgebra A Ω) :
    extDerivPair c D m ξ =
      (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ :=
  (rfl)

/-- The pairing {name}`extDerivPair` is balanced over {lean}`A`, by the Leibniz rules of $`\nabla`
and {lean}`D`. -/
private theorem extDerivPair_smul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (a : A) (m : M)
    (ξ : ExteriorAlgebra A Ω) : extDerivPair c D (a • m) ξ = extDerivPair c D m (a • ξ) := by
  rw [extDerivPair_apply, extDerivPair_apply, LinearMap.mulRight_smul]
  simp only [c.leibniz, map_add, LinearMap.map_smul_of_tower, hD.leibniz_smul,
    LinearMap.lTensor_smul, LinearMap.smul_apply, tmul_add, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, smul_tmul', tmul_smul]
  abel

/-! ### Griffiths transversality -/

/-- A filtration {lean}`F` of {lean}`M`, usually descending, satisfies _Griffiths transversality_
for the connection {lean}`c` when $`\nabla (F j) \subseteq F (j - 1) \otimes \Omega`: the connection
of a section of $`F(j)` is a one-form with coefficients in $`F(j - 1)`. -/
def IsGriffithsTransversal (c : ModuleConnection d M) (F : ℤ → Submodule A M) : Prop :=
  ∀ j, ∀ m ∈ F j, c m ∈ LinearMap.range ((F (j - 1)).subtype.rTensor Ω)

omit [IsScalarTower R A Ω] in
theorem isGriffithsTransversal_iff (c : ModuleConnection d M) (F : ℤ → Submodule A M) :
    c.IsGriffithsTransversal F ↔
      ∀ j, ∀ m ∈ F j, c m ∈ LinearMap.range ((F (j - 1)).subtype.rTensor Ω) :=
  Iff.rfl

omit [IsScalarTower R A Ω] in
/-- Every connection is transversal to the filtration that is {lean}`M` up to {lean}`k` and $`0`
above {lean}`k`, the filtration of the twist $`O(-k)` of a module with connection. -/
theorem isGriffithsTransversal_ite (c : ModuleConnection d M) (k : ℤ) :
    c.IsGriffithsTransversal fun j ↦ if j ≤ k then ⊤ else ⊥ := by
  intro j m hm
  by_cases hj : j ≤ k
  · obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective Ω (g := (⊤ : Submodule A M).subtype)
      (fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩) (c m)
    have hle : (⊤ : Submodule A M) ≤ if j - 1 ≤ k then ⊤ else ⊥ := by simp [show j - 1 ≤ k by omega]
    refine ⟨(Submodule.inclusion hle).rTensor Ω z, ?_⟩
    rw [← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]
  · simp only [hj, ite_false, Submodule.mem_bot] at hm
    rw [hm, map_zero]
    exact zero_mem _

variable [Module R M] [IsScalarTower R A M]

/-- The _exterior derivative_ $`d\nabla : M \otimes \bigwedge\Omega \to M \otimes \bigwedge\Omega`
of a connection $`\nabla` with respect to an exterior derivative {lean}`D` extending {lean}`d`,
determined by $`d\nabla (m \otimes \xi) = \nabla m \land \xi + m \otimes D \xi`
({forward}`TauCeti.ModuleConnection.extDeriv_tmul`). It is {lean}`R`-linear but not
{lean}`A`-linear. -/
def extDeriv (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    M ⊗[A] ExteriorAlgebra A Ω →ₗ[R] M ⊗[A] ExteriorAlgebra A Ω where
  toFun := liftAddHom (extDerivPair c D) fun a m ξ ↦ extDerivPair_smul c hD a m ξ
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul m ξ =>
      simp only [smul_tmul', liftAddHom_tmul, extDerivPair_apply, RingHom.id_apply, smul_add,
        c.map_smul_of_tower, LinearMap.map_smul_of_tower]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The exterior derivative of a connection on $`m \otimes \xi` is
$`\nabla m \land \xi + m \otimes D \xi`. -/
@[simp]
theorem extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD (m ⊗ₜ ξ) =
      (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ :=
  (liftAddHom_tmul _ (extDerivPair_smul c hD) m ξ).trans (extDerivPair_apply c m ξ)

/-- In degree zero the exterior derivative of a connection is the connection itself. -/
theorem extDeriv_tmul_one (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M) :
    c.extDeriv hD (m ⊗ₜ 1) = (ExteriorAlgebra.ι A).lTensor M (c m) := by
  rw [extDeriv_tmul, hD.map_one_eq_zero, tmul_zero, add_zero, LinearMap.mulRight_one,
    LinearMap.lTensor_id, LinearMap.id_apply]

/-- *The graded Leibniz rule* for the exterior derivative of a connection:
$`d\nabla(x \land \xi) = d\nabla(x) \land \xi + (-1)^{|x|} x \land D\xi`, the sign given by the
grade involution. -/
theorem extDeriv_mulRight (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD ((LinearMap.mulRight A ξ).lTensor M x) =
      (LinearMap.mulRight A ξ).lTensor M (c.extDeriv hD x) +
        (LinearMap.mulRight A (D ξ)).lTensor M
          ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m η =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, extDeriv_tmul, hD.leibniz_involute,
      LinearMap.mulRight_mul, LinearMap.lTensor_comp, LinearMap.comp_apply, map_add, tmul_add,
      AlgHom.toLinearMap_apply]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The Leibniz rule for multiplication by a function:
$`d\nabla(a \cdot x) = a \cdot d\nabla(x) + (-1)^{|x|} x \land da`.
-/
theorem extDeriv_smul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (a : A)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (a • x) =
      a • c.extDeriv hD x +
        (LinearMap.mulRight A (ExteriorAlgebra.ι A (d a))).lTensor M
          ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M x) := by
  -- Multiplication by `a` is right multiplication by the central element `algebraMap A _ a`.
  have h (y : M ⊗[A] ExteriorAlgebra A Ω) :
      a • y = (LinearMap.mulRight A (algebraMap A (ExteriorAlgebra A Ω) a)).lTensor M y := by
    rw [Algebra.mulRight_algebraMap, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [h, extDeriv_mulRight, hD.map_algebraMap_eq_ι, ← h]

/-- The _curvature_ $`K = d\nabla \circ \nabla : M \to M \otimes \bigwedge\Omega` of a connection,
which takes values in forms of degree two. Unlike $`\nabla` and $`d\nabla`, it is {lean}`A`-linear.
-/
def curvature (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    M →ₗ[A] M ⊗[A] ExteriorAlgebra A Ω where
  toFun m := c.extDeriv hD ((ExteriorAlgebra.ι A).lTensor M (c m))
  map_add' m m' := by simp only [map_add]
  map_smul' a m := by
    -- `d∇ (a • ∇m) = a • K m - ∇m ∧ da` cancels against `d∇ (m ⊗ da) = ∇m ∧ da`.
    simp only [c.leibniz, map_add, LinearMap.map_smul, extDeriv_smul,
      ExteriorAlgebra.involute_lTensor_ι_lTensor, LinearMap.lTensor_tmul, extDeriv_tmul,
      hD.map_ι_d, tmul_zero, add_zero, map_neg, RingHom.id_apply]
    abel

theorem curvature_apply (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M) :
    c.curvature hD m = c.extDeriv hD ((ExteriorAlgebra.ι A).lTensor M (c m)) :=
  (rfl)

/-- The curvature of a connection is $`d\nabla \circ d\nabla` on sections:
$`K m = d\nabla (d\nabla (m \otimes 1))`. -/
theorem curvature_eq_extDeriv_extDeriv_tmul_one (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (m : M) : c.curvature hD m = c.extDeriv hD (c.extDeriv hD (m ⊗ₜ 1)) := by
  rw [extDeriv_tmul_one, curvature_apply]

/-- *The square of the exterior derivative of a connection is its curvature*:
$`d\nabla (d\nabla (m \otimes \xi)) = K m \land \xi`. -/
theorem extDeriv_extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD (c.extDeriv hD (m ⊗ₜ ξ)) =
      (LinearMap.mulRight A ξ).lTensor M (c.curvature hD m) := by
  simp only [extDeriv_tmul, map_add, extDeriv_mulRight,
    ExteriorAlgebra.involute_lTensor_ι_lTensor, hD.sq_zero, tmul_zero, add_zero, map_neg,
    curvature_apply]
  abel

/-- A connection is _integrable_ when its curvature vanishes. -/
def IsIntegrable (c : ModuleConnection d M) (hD : d.IsExtDeriv D) : Prop :=
  c.curvature hD = 0

theorem isIntegrable_iff (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.IsIntegrable hD ↔ ∀ m, c.curvature hD m = 0 := by
  simp only [IsIntegrable, LinearMap.ext_iff, LinearMap.zero_apply]

/-- *The exterior derivative of a connection squares to zero exactly when the connection is
integrable.* Then $`(M \otimes \bigwedge^\bullet\Omega, d\nabla)` is the de Rham complex of
$`(M, \nabla)`. -/
theorem extDeriv_comp_extDeriv_eq_zero_iff (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.extDeriv hD ∘ₗ c.extDeriv hD = 0 ↔ c.IsIntegrable hD := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [curvature_eq_extDeriv_extDeriv_tmul_one, ← LinearMap.comp_apply, h, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · induction x using TensorProduct.inductionOn with
    | tmul m ξ =>
      rw [LinearMap.comp_apply, extDeriv_extDeriv_tmul, h, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- For an integrable connection the exterior derivative squares to zero. -/
theorem IsIntegrable.extDeriv_extDeriv {c : ModuleConnection d M} {hD : d.IsExtDeriv D}
    (hc : c.IsIntegrable hD) (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (c.extDeriv hD x) = 0 :=
  LinearMap.congr_fun ((extDeriv_comp_extDeriv_eq_zero_iff c hD).mpr hc) x

/-! ### Exterior degree and the filtered de Rham complex -/

/-- The exterior derivative of a connection raises the exterior degree by one: it maps the image
of $`M \otimes \bigwedge^n\Omega` into the image of $`M \otimes \bigwedge^{n+1}\Omega`. -/
theorem extDeriv_mem_range_lTensor_exteriorPower (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    {n : ℕ} {x : M ⊗[A] ExteriorAlgebra A Ω}
    (hx : x ∈ LinearMap.range ((⋀[A]^n Ω).subtype.lTensor M)) :
    c.extDeriv hD x ∈ LinearMap.range ((⋀[A]^(n + 1) Ω).subtype.lTensor M) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul m ξ =>
    rw [LinearMap.lTensor_tmul, extDeriv_tmul, LinearMap.lTensor_def]
    refine add_mem
      (ExteriorAlgebra.mulRight_lTensor_ι_lTensor_mem_range LinearMap.id (by simp) ξ.property) ?_
    exact ⟨m ⊗ₜ ⟨_, hD.map_mem_exteriorPower ξ.property⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-- The curvature of a connection takes values in forms of degree two. -/
theorem curvature_mem_range_lTensor_exteriorPower (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (m : M) : c.curvature hD m ∈ LinearMap.range ((⋀[A]^2 Ω).subtype.lTensor M) := by
  rw [curvature_apply]
  refine extDeriv_mem_range_lTensor_exteriorPower c hD (n := 1) ?_
  induction c m using TensorProduct.inductionOn with
  | tmul m ω =>
    exact ⟨m ⊗ₜ ⟨_, ExteriorAlgebra.ι_mem_exteriorPower_one ω⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-- *The filtered de Rham complex*: if {lean}`F` is a descending filtration satisfying Griffiths
transversality, the exterior derivative maps the forms $`F(-n) \otimes \bigwedge^n\Omega` of degree
{lean}`n` into the forms $`F(-(n + 1)) \otimes \bigwedge^{n+1}\Omega` of degree $`n + 1`. -/
theorem extDeriv_mem_range_map_of_isGriffithsTransversal (c : ModuleConnection d M)
    (hD : d.IsExtDeriv D) {F : ℤ → Submodule A M} (hF : Antitone F)
    (hc : c.IsGriffithsTransversal F) {n : ℕ} {x : M ⊗[A] ExteriorAlgebra A Ω}
    (hx : x ∈ LinearMap.range (TensorProduct.map (F (-n)).subtype (⋀[A]^n Ω).subtype)) :
    c.extDeriv hD x ∈
      LinearMap.range (TensorProduct.map (F (-(n + 1))).subtype (⋀[A]^(n + 1) Ω).subtype) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul m ξ =>
    have hm := hc (-n) m m.property
    rw [show -(n : ℤ) - 1 = -(n + 1) by ring] at hm
    rw [TensorProduct.map_tmul, extDeriv_tmul]
    refine add_mem (ExteriorAlgebra.mulRight_lTensor_ι_lTensor_mem_range _ hm ξ.property) ?_
    exact ⟨⟨m, hF (by omega) m.property⟩ ⊗ₜ ⟨_, hD.map_mem_exteriorPower ξ.property⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-! ### Horizontal maps -/

section Semilinear

variable {S B Ω' Q : Type*} [CommRing S] [CommRing B] [Algebra S B]
  [AddCommGroup Ω'] [Module B Ω'] [Module S Ω'] [IsScalarTower S B Ω']
  [AddCommGroup Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
  {d' : Derivation S B Ω'} {D' : ExteriorAlgebra B Ω' →ₗ[S] ExteriorAlgebra B Ω'} {g : A →+* B}

/-- *Semilinear horizontal maps commute with the exterior derivatives.* Let $`f : M \to Q` be
horizontal along a {lean}`g`-semilinear map of one-forms {lean}`φ`, and suppose that the induced map
of forms {lean}`ExteriorAlgebra.semilinearMap φ` intertwines the exterior derivatives {lean}`D` and
{lean}`D'` (see {name}`Derivation.IsExtDeriv.apply_semilinearMap`). Then
$`m \otimes \xi \mapsto f(m) \otimes \operatorname{semilinearMap}(\varphi)(\xi)` intertwines
$`d\nabla` and $`d\nabla'`. Applied to a Frobenius structure, semilinear over a Frobenius lift, this
makes the Frobenius a map of de Rham complexes. -/
theorem IsSemilinearHorizontal.map_extDeriv {c : ModuleConnection d M}
    {c' : ModuleConnection d' Q} {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q}
    (hf : c.IsSemilinearHorizontal c' φ f) (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) (c.extDeriv hD x) =
      c'.extDeriv hD' (TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ =>
    simp only [extDeriv_tmul, map_add, TensorProduct.map_tmul,
      ExteriorAlgebra.map_semilinearMapLinear_mulRight_lTensor_ι_lTensor,
      ExteriorAlgebra.semilinearMapLinear_apply, hφD]
    rw [(isSemilinearHorizontal_iff c c' φ f).mp hf m]
  | add x y hx hy => simp only [map_add, hx, hy]

end Semilinear

variable [Module R N] [IsScalarTower R A N]

/-- Horizontal maps commute with the exterior derivatives of the connections. -/
theorem IsHorizontal.rTensor_extDeriv {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    f.rTensor (ExteriorAlgebra A Ω) (c.extDeriv hD x) =
      c'.extDeriv hD (f.rTensor (ExteriorAlgebra A Ω) x) := by
  have hF : ExteriorAlgebra.semilinearMapLinear (LinearMap.id : Ω →ₗ[A] Ω) = LinearMap.id :=
    LinearMap.ext fun ξ ↦ by simp
  have h := ((isSemilinearHorizontal_id_iff c c' f).mpr hf).map_extDeriv hD hD (by simp) x
  rwa [hF, ← LinearMap.rTensor_def] at h

/-- Horizontal maps commute with the curvatures of the connections. -/
theorem IsHorizontal.rTensor_curvature {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hD : d.IsExtDeriv D) (m : M) :
    f.rTensor (ExteriorAlgebra A Ω) (c.curvature hD m) = c'.curvature hD (f m) := by
  rw [curvature_apply, hf.rTensor_extDeriv, curvature_apply, (isHorizontal_iff c c' f).mp hf m,
    LinearMap.lTensor_rTensor_comm]

/-! ### The connection $`d` on $`A` -/

/-- Under $`A \otimes \bigwedge\Omega \simeq \bigwedge\Omega`, the exterior derivative of the
connection {lean}`d` on {lean}`A` is {lean}`D`. -/
theorem lid_extDeriv_moduleConnection (hD : d.IsExtDeriv D) (x : A ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.lid A (ExteriorAlgebra A Ω) (d.moduleConnection.extDeriv hD x) =
      D (TensorProduct.lid A (ExteriorAlgebra A Ω) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a ξ => simp [hD.leibniz_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The connection {lean}`d` on {lean}`A` is integrable. -/
theorem isIntegrable_moduleConnection (hD : d.IsExtDeriv D) :
    d.moduleConnection.IsIntegrable hD := by
  rw [isIntegrable_iff]
  intro a
  simp [curvature_apply, hD.map_ι_d]

end TauCeti.ModuleConnection
