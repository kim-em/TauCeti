/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Derivation
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.WeilDeligne.InertialType
public import TauCeti.RepresentationTheory.WeilDeligne.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric powers of raw Weil–Deligne parameters

For a raw Weil–Deligne parameter $`(V, r, N)` ({name}`TauCeti.WeilDeligneParameter`) and
$`m : \mathbb{N}`, the $`m`-th symmetric power $`\operatorname{Sym}^m \circ (r, N)` is the parameter
on Mathlib's symmetric tensor power $`\operatorname{Sym}[E]^m V` with Weil action
$`\operatorname{Sym}^m \circ r` ({name}`Representation.symmetricPower`) and monodromy the
differential $`d \operatorname{Sym}^m (N)` ({name}`SymmetricPower.differential`), which sends
$`v_1 \cdots v_m` to $`\sum_j v_1 \cdots N(v_j) \cdots v_m`. The differential of a nilpotent
endomorphism is nilpotent, and the conjugation relation follows from the naturality of the
differential ({name}`SymmetricPower.map_comp_differential`): $`\operatorname{Sym}^m (r(w))` carries
$`d \operatorname{Sym}^m (N)` to
$`d \operatorname{Sym}^m (r(w) N r(w)^{-1}) = q^{\operatorname{deg}(w)} \cdot d \operatorname{Sym}^m (N)`.

The construction is functorial on morphisms and isomorphisms of parameters; in particular it carries
the isomorphism $`D \cong \operatorname{transport}(D, e)`
({name}`TauCeti.WeilDeligneParameter.transportIso`) to an isomorphism of symmetric powers, so the
symmetric power of a transport is the transport of the symmetric power. The zeroth symmetric power
has trivial Weil action and zero monodromy, the first is isomorphic to the parameter itself, a twist
by $`\chi` becomes a twist by $`\chi^m`, zero monodromy stays zero, and the inertial type of the
symmetric power is the symmetric power of the inertial type.

## Main definitions

* {forward}`TauCeti.WeilDeligneParameter.sym` applied to $`D` and $`m`: the $`m`-th symmetric power
  of $`D`.
* {forward}`TauCeti.WeilDeligneParameter.Hom.sym`, {forward}`TauCeti.WeilDeligneParameter.Iso.sym`:
  symmetric powers of morphisms and isomorphisms.
* {forward}`TauCeti.WeilDeligneParameter.symOneIso`: $`\operatorname{Sym}^1 \circ D \cong D`.

## Main results

* {forward}`TauCeti.WeilDeligneParameter.Hom.sym_id`,
  {forward}`TauCeti.WeilDeligneParameter.Hom.sym_comp`, and their counterparts for isomorphisms: the
  symmetric power is functorial.
* {forward}`TauCeti.WeilDeligneParameter.sym_transport`: the symmetric power commutes with
  transport.
* {forward}`TauCeti.WeilDeligneParameter.sym_zero_r`,
  {forward}`TauCeti.WeilDeligneParameter.sym_zero_N`: the zeroth symmetric power is the trivial
  parameter.
* {forward}`TauCeti.WeilDeligneParameter.sym_twist`:
  $`\operatorname{Sym}^m (D \otimes \chi) = \operatorname{Sym}^m D \otimes \chi^m`.
* {forward}`TauCeti.WeilDeligneParameter.sym_N_eq_zero`: $`\operatorname{Sym}^m \circ (r, 0)` has
  zero monodromy.
* {forward}`TauCeti.WeilDeligneParameter.inertialType_sym`,
  {forward}`TauCeti.WeilDeligneParameter.Hom.inertialType_sym`: the inertial type commutes with
  symmetric powers.

## References

* P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
* J. Tate, _Number theoretic background_, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §4.1.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Module TensorProduct

namespace WeilDeligneParameter

variable {E : Type} [Field E] {W V V₁ V₂ V₃ : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [AddCommGroup V] [Module E V]
  [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂] [AddCommGroup V₃] [Module E V₃]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- The *{lean}`m`-th symmetric power*
$`(\operatorname{Sym}^m V, \operatorname{Sym}^m \circ r, d \operatorname{Sym}^m (N))` of a raw
Weil–Deligne parameter. -/
def sym (D : WeilDeligneParameter E W V deg q) (m : ℕ) :
    WeilDeligneParameter E W (Sym[E]^m V) deg q where
  r := D.r.symmetricPower m
  isOpen_ker := Subgroup.isOpen_mono (D.r.ker_le_ker_symmetricPower m) D.isOpen_ker
  N := SymmetricPower.differential E V m D.N
  isNilpotent_N := SymmetricPower.isNilpotent_differential m D.isNilpotent_N
  conj_N w := Representation.mul_mul_inv_eq_smul_of_mul_eq_smul_mul <| by
    simpa [Module.End.mul_eq_comp, LinearMap.smul_comp] using
      SymmetricPower.map_comp_differential m (f := D.r w) (Y := (q : E) ^ (deg w).toAdd • D.N)
        (by simpa [Module.End.mul_eq_comp, LinearMap.smul_comp] using D.r_mul_N w)

variable (D : WeilDeligneParameter E W V deg q) (m : ℕ)

@[simp]
theorem sym_r : (D.sym m).r = D.r.symmetricPower m :=
  (rfl)

@[simp]
theorem sym_N : (D.sym m).N = SymmetricPower.differential E V m D.N :=
  (rfl)

variable {D₁ : WeilDeligneParameter E W V₁ deg q} {D₂ : WeilDeligneParameter E W V₂ deg q}
  {D₃ : WeilDeligneParameter E W V₃ deg q}

/-- The {lean}`m`-th symmetric power of a morphism of parameters. -/
def Hom.sym (f : Hom D₁ D₂) : Hom (D₁.sym m) (D₂.sym m) where
  toIntertwiningMap := f.toIntertwiningMap.symmetricPower m
  comp_N := by
    rw [Representation.IntertwiningMap.symmetricPower_toLinearMap]
    exact SymmetricPower.map_comp_differential m f.comp_N

@[simp]
theorem Hom.sym_toLinearMap (f : Hom D₁ D₂) :
    (f.sym m).toLinearMap = SymmetricPower.map (ι := Fin m) f.toLinearMap :=
  Representation.IntertwiningMap.symmetricPower_toLinearMap ..

@[simp]
theorem Hom.sym_tprod (f : Hom D₁ D₂) (v : Fin m → V₁) :
    f.sym m (⨂ₛ[E] i, v i) = ⨂ₛ[E] i, f (v i) :=
  Representation.IntertwiningMap.symmetricPower_apply_tprod ..

@[simp]
theorem Hom.sym_id : (Hom.id D₁).sym m = Hom.id (D₁.sym m) := by
  ext1
  simp

@[simp]
theorem Hom.sym_comp (f : Hom D₂ D₃) (g : Hom D₁ D₂) :
    (f.comp g).sym m = (f.sym m).comp (g.sym m) := by
  ext1
  simp

/-- The {lean}`m`-th symmetric power of an isomorphism of parameters. -/
def Iso.sym (f : Iso D₁ D₂) : Iso (D₁.sym m) (D₂.sym m) where
  toRepresentationEquiv := f.toRepresentationEquiv.symmetricPower m
  comp_N := by
    have h := (f.toHom.sym m).comp_N
    rw [Hom.sym_toLinearMap, Iso.toHom_toLinearMap,
      ← Representation.Equiv.symmetricPower_toLinearMap] at h
    exact h

@[simp]
theorem Iso.sym_tprod (f : Iso D₁ D₂) (v : Fin m → V₁) :
    f.sym m (⨂ₛ[E] i, v i) = ⨂ₛ[E] i, f (v i) :=
  Representation.Equiv.symmetricPower_apply_tprod ..

@[simp]
theorem Iso.sym_toLinearEquiv (f : Iso D₁ D₂) :
    (f.sym m).toLinearEquiv = SymmetricPower.congr f.toLinearEquiv :=
  Representation.Equiv.symmetricPower_toLinearEquiv ..

@[simp]
theorem Iso.toHom_sym (f : Iso D₁ D₂) : (f.sym m).toHom = f.toHom.sym m := by
  ext1
  rw [Iso.toHom_toLinearMap, Hom.sym_toLinearMap, Iso.toHom_toLinearMap]
  exact Representation.Equiv.symmetricPower_toLinearMap ..

@[simp]
theorem Iso.sym_refl : (Iso.refl D₁).sym m = Iso.refl (D₁.sym m) :=
  Iso.ext <| LinearEquiv.toLinearMap_injective <| SymmetricPower.ext fun v ↦ by simp

@[simp]
theorem Iso.sym_trans (f : Iso D₁ D₂) (g : Iso D₂ D₃) :
    (f.trans g).sym m = (f.sym m).trans (g.sym m) :=
  Iso.ext <| LinearEquiv.toLinearMap_injective <| SymmetricPower.ext fun v ↦ by simp

@[simp]
theorem Iso.sym_symm (f : Iso D₁ D₂) : f.symm.sym m = (f.sym m).symm :=
  Iso.ext <| by simp

/-- *The symmetric power commutes with transport*:
$`\operatorname{Sym}^m (e_* D) = (\operatorname{Sym}^m e)_* (\operatorname{Sym}^m D)`, where
$`\operatorname{Sym}^m e =` {lean}`SymmetricPower.congr e` sends $`\bigotimes_s v` to
$`\bigotimes_s (e \circ v)`. -/
theorem sym_transport (e : V ≃ₗ[E] V₁) :
    (D.transport e).sym m = (D.sym m).transport (SymmetricPower.congr e) := by
  have h : ((D.transportIso e).sym m).toLinearEquiv = SymmetricPower.congr e := by simp
  exact h ▸ ((D.transportIso e).sym m).eq_transport

/-! ### Low symmetric powers, twists and zero monodromy -/

/-- The zeroth symmetric power has trivial Weil action. -/
theorem sym_zero_r (w : W) : (D.sym 0).r w = 1 := by
  simp

/-- The zeroth symmetric power has zero monodromy. -/
theorem sym_zero_N : (D.sym 0).N = 0 := by
  simp

/-- $`\operatorname{Sym}^m \circ (r, 0)` has zero monodromy. -/
theorem sym_N_eq_zero (h : D.N = 0) : (D.sym m).N = 0 := by
  rw [sym_N, h, map_zero]

/-- *The first symmetric power is the parameter itself*: $`\operatorname{Sym}^1 \circ D \cong D`,
through $`\operatorname{Sym}[E]^1 V \simeq V`, $`v \mapsto v`, the identification of
$`\operatorname{Sym}[E]^1 V` with the degree-one part of the symmetric algebra
({name}`SymmetricPower.equivHomogeneous`), which is {lean}`V`
({name}`TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv`). -/
def symOneIso : Iso (D.sym 1) D where
  toRepresentationEquiv := .mk ((SymmetricPower.equivHomogeneous 1).trans
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv E V)) fun w ↦
    SymmetricPower.ext fun v ↦ by simp [Representation.symmetricPower_apply]
  comp_N := SymmetricPower.ext fun v ↦ by simp

@[simp]
theorem symOneIso_tprod (v : Fin 1 → V) : D.symOneIso (⨂ₛ[E] i, v i) = v 0 :=
  by simp [symOneIso]

@[simp]
theorem symOneIso_symm_apply (v : V) : D.symOneIso.symm v = ⨂ₛ[E] _ : Fin 1, v :=
  D.symOneIso.injective <| by simp

/-- *Symmetric powers of twists*:
$`\operatorname{Sym}^m (D \otimes \chi) = \operatorname{Sym}^m D \otimes \chi^m`. -/
theorem sym_twist (χ : W →* Eˣ) (hχ : IsOpen (χ.ker : Set W)) :
    (D.twist χ hχ).sym m = (D.sym m).twist (χ ^ m)
      (Subgroup.isOpen_mono (fun w hw ↦ by simp_all [MonoidHom.mem_ker]) hχ) := by
  refine WeilDeligneParameter.ext ?_ (by simp)
  ext w : 1
  refine SymmetricPower.ext fun v ↦ ?_
  simp [Representation.symmetricPower_apply, MultilinearMap.map_smul_univ]

/-! ### Inertial types -/

/-- *The inertial type of a symmetric power* is the symmetric power of the inertial type. -/
@[simp]
theorem inertialType_sym : (D.sym m).inertialType = D.inertialType.symmetricPower m := by
  ext w : 1
  simp [Representation.symmetricPower_apply]

/-- The inertial type of the symmetric power of a morphism is the symmetric power of its inertial
type, read through {name}`TauCeti.WeilDeligneParameter.inertialType_sym`. -/
theorem Hom.inertialType_sym (f : Hom D₁ D₂) (x : Sym[E]^m V₁) :
    (f.sym m).inertialType x = f.inertialType.symmetricPower m x := by
  simp [← Representation.IntertwiningMap.toLinearMap_apply]

end WeilDeligneParameter

end TauCeti
