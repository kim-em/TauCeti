/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
import TauCeti.Algebra.Group.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates, maps and product equivalences for $`G / nG`

For a $`\mathbb{Z}`-basis $`b` of a free $`\mathbb{Z}`-module $`G` and $`n \ne 0`, Mathlib's
{name}`ModN.basis` applied to $`b` is the basis of {name}`ModN` applied to $`G` and $`n`, that is
$`G / nG` over $`\mathbb{Z} / n` formed by the classes of the vectors of $`b`. This file records
that the coordinates of the class of $`v` in this basis are the coordinates of $`v` in $`b`, reduced
modulo $`n`, and shows that {name}`ModN` applied to $`\cdot` and $`n` commutes
{forward_lean}`ZMod n`-linearly with binary and arbitrary indexed products of additive commutative
groups. An additive homomorphism $`f` from $`G` to $`H` induces a {forward_lean}`ZMod n`-linear map
$`\operatorname{ModN}(G, n) \to \operatorname{ModN}(H, n)`, and an additive equivalence a
{forward_lean}`ZMod n`-linear equivalence.

## Main definitions and statements

* {forward}`ModN.basis_repr_mkQ`, {forward}`ModN.basis_repr_mk`:
  $`\operatorname{repr}_{\operatorname{ModN.basis}(b)}([v])_i = (b.\operatorname{repr}(v)_i \bmod n)`.
* {forward}`LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom`,
  {forward}`ModN.quotientRangeNSMulAddEquiv`: identification of $`\operatorname{ModN}(G, n)` with
  the quotient of $`G` by the range of {name}`nsmulAddMonoidHom` at $`n`.
* {forward}`ModN.prodLinearEquiv`:
  $`\operatorname{ModN}(G \times H, n) \simeq_{\operatorname{ZMod}(n)} \operatorname{ModN}(G, n) \times \operatorname{ModN}(H, n)`.
* {forward}`ModN.piLinearEquiv`:
  $`\operatorname{ModN}(\prod_i G_i, n) \simeq_{\operatorname{ZMod}(n)} \prod_i \operatorname{ModN}(G_i, n)`.
* {forward}`ModN.map`, {forward}`ModN.map_mkQ`: the {forward_lean}`ZMod n`-linear map
  $`G / nG \to H / nH` induced by $`f` from $`G` to $`H`, sending the class of $`x` to the class of
  $`f(x)`.
* {forward}`ModN.congr`, {forward}`ModN.congr_mkQ`, {forward}`ModN.congr_symm_mkQ`: the
  {forward_lean}`ZMod n`-linear equivalence $`G / nG \simeq H / nH` induced by
  $`e : G \simeq_{+} H`.
* {forward}`ModN.mkQ_eq_zero_iff`: the class of $`x` vanishes exactly when $`x` is divisible by
  $`n`.
-/

@[expose] public section

open Module

namespace ModN

variable {G ι : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]

/-- The coordinates of the class of {lean}`v` in {name}`ModN.basis` applied to $`b` are the
coordinates of {lean}`v` in {lean}`b`, reduced modulo {lean}`n`. -/
@[simp]
theorem basis_repr_mkQ (b : Basis ι ℤ G) (v : G) (i : ι) :
    (basis b).repr (mkQ n v) i = (b.repr v i : ZMod n) := by
  -- Both sides are additive in `v` and agree on the vectors of `b`, by `basis_apply_eq_mkQ`.
  let f : G →+ ZMod n :=
    (FunLike.evalAddMonoidHom _ i).comp ((basis b).repr.toAddMonoidHom.comp (mkQ n))
  let g : G →+ ZMod n :=
    (Int.castAddHom _).comp ((FunLike.evalAddMonoidHom _ i).comp b.repr.toAddMonoidHom)
  refine DFunLike.congr_fun (AddMonoidHom.toIntLinearMap_injective
    (b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) fun j ↦ ?_)) v
  obtain rfl | hji := eq_or_ne j i <;> simp [f, g, ← basis_apply_eq_mkQ, *]

/-- The coordinates of the class of {lean}`v` in {name}`ModN.basis` applied to $`b` are the
coordinates of {lean}`v` in {lean}`b`, reduced modulo {lean}`n`: the form of
{name}`ModN.basis_repr_mkQ` for {name}`Submodule.Quotient.mk`. -/
@[simp]
theorem basis_repr_mk (b : Basis ι ℤ G) (v : G) (i : ι) :
    (basis b).repr (Submodule.Quotient.mk v : ModN G n) i = (b.repr v i : ZMod n) :=
  basis_repr_mkQ b v i

end ModN

end

public section

namespace LinearMap

/-- The $`\mathbb{Z}`-linear multiplication-by-{lean}`n` range equals the additive range of
$`\operatorname{nsmulAddMonoidHom}(n)`. -/
theorem range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom (G : Type*) [AddCommGroup G]
    (n : ℕ) :
    (LinearMap.range (LinearMap.lsmul ℤ G (n : ℤ))).toAddSubgroup =
      (nsmulAddMonoidHom (α := G) n).range := by
  ext x
  simp [natCast_zsmul]

end LinearMap

namespace ModN

/-- Every class modulo {lean}`n` has a representative in {lean}`G`. -/
theorem mkQ_surjective {G : Type*} [AddCommGroup G] (n : ℕ) :
    Function.Surjective (mkQ (G := G) n) :=
  -- `mkQ` is the additive homomorphism underlying the submodule quotient map.
  Submodule.mkQ_surjective _

/-- The lift of a homomorphism with {lean}`n`-torsion values computes on representatives. -/
@[simp]
theorem liftEquiv_symm_mkQ {G M : Type*} [AddCommGroup G] [AddMonoid M] {n : ℕ}
    (φ : {f : G →+ M // ∀ x, n • f x = 0}) (x : G) :
    ModN.liftEquiv.symm φ (mkQ n x) = φ.val x :=
  -- The submodule class `mkQ n x` is definitionally the additive quotient class
  -- on which the `QuotientAddGroup.lift` in `liftEquiv.symm` evaluates.
  (rfl)

/-- Canonical additive equivalence identifying {lean}`ModN G n` with
{lean}`G ⧸ (nsmulAddMonoidHom (α := G) n).range`. -/
noncomputable def quotientRangeNSMulAddEquiv (G : Type*) [AddCommGroup G] (n : ℕ) :
    ModN G n ≃+ G ⧸ (nsmulAddMonoidHom (α := G) n).range :=
  QuotientAddGroup.quotientAddEquivOfEq
    (LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom G n)

/-- {name}`ModN.quotientRangeNSMulAddEquiv` maps {lean}`mkQ n x` to the quotient class of {lean}`x`.
-/
@[simp]
theorem quotientRangeNSMulAddEquiv_mkQ (G : Type*) [AddCommGroup G] (n : ℕ) (x : G) :
    quotientRangeNSMulAddEquiv G n (mkQ n x) =
      (x : G ⧸ (nsmulAddMonoidHom (α := G) n).range) :=
  QuotientAddGroup.quotientAddEquivOfEq_mk
    (LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom G n) x

/-- The inverse of {name}`ModN.quotientRangeNSMulAddEquiv` maps the quotient class of {lean}`x` to
{lean}`mkQ n x`. -/
@[simp]
theorem quotientRangeNSMulAddEquiv_symm_mk (G : Type*) [AddCommGroup G] (n : ℕ) (x : G) :
    (quotientRangeNSMulAddEquiv G n).symm
        (x : G ⧸ (nsmulAddMonoidHom (α := G) n).range) =
      mkQ n x := by
  rw [AddEquiv.symm_apply_eq, quotientRangeNSMulAddEquiv_mkQ]

private noncomputable def prodAddEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    ModN (G × H) n ≃+ ModN G n × ModN H n :=
  (quotientRangeNSMulAddEquiv (G × H) n).trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (AddSubgroup.range_nsmulAddMonoidHom_prod (A := G) (B := H) n)).trans <|
      (QuotientAddGroup.prodAddEquiv _ _).trans
        ((quotientRangeNSMulAddEquiv G n).symm.prodCongr (quotientRangeNSMulAddEquiv H n).symm)

/-- {name}`ModN` applied to $`\cdot` and $`n` distributes {lean}`ZMod n`-linearly over binary
products of additive commutative groups. -/
noncomputable def prodLinearEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    ModN (G × H) n ≃ₗ[ZMod n] ModN G n × ModN H n :=
  (prodAddEquiv G H n).toLinearEquiv (ZMod.map_smul _)

/-- {name}`ModN.prodLinearEquiv` sends the class of {lean}`x` to {lean}`(mkQ n x.1, mkQ n x.2)`. -/
@[simp]
theorem prodLinearEquiv_mkQ (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) (x : G × H) :
    prodLinearEquiv G H n (mkQ n x) = (mkQ n x.1, mkQ n x.2) := by
  simp [prodLinearEquiv, prodAddEquiv, QuotientAddGroup.prodAddEquiv_apply]

/-- The inverse of {name}`ModN.prodLinearEquiv` sends {lean}`(mkQ n x, mkQ n y)` to
{lean}`mkQ n (x, y)`. -/
@[simp]
theorem prodLinearEquiv_symm_mkQ (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ)
    (x : G) (y : H) :
    (prodLinearEquiv G H n).symm (mkQ n x, mkQ n y) = mkQ n (x, y) := by
  rw [LinearEquiv.symm_apply_eq, prodLinearEquiv_mkQ]

private noncomputable def piAddEquiv {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (n : ℕ) :
    ModN (∀ i, G i) n ≃+ ∀ i, ModN (G i) n :=
  (quotientRangeNSMulAddEquiv (∀ i, G i) n).trans <|
    (QuotientAddGroup.addEquivPiModRangeNSMulAddMonoidHom G n).trans
      (AddEquiv.piCongrRight fun i ↦ (quotientRangeNSMulAddEquiv (G i) n).symm)

/-- {name}`ModN` applied to $`\cdot` and $`n` distributes {lean}`ZMod n`-linearly over indexed
products of additive commutative groups. -/
noncomputable def piLinearEquiv {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ) :
    ModN (∀ i, G i) n ≃ₗ[ZMod n] ∀ i, ModN (G i) n :=
  (piAddEquiv G n).toLinearEquiv (ZMod.map_smul _)

/-- {name}`ModN.piLinearEquiv` sends the class of {lean}`x` to {lean}`fun i ↦ mkQ n (x i)`. -/
@[simp]
theorem piLinearEquiv_mkQ {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ)
    (x : ∀ i, G i) :
    piLinearEquiv G n (mkQ n x) = fun i ↦ mkQ n (x i) := by
  ext i
  simp [piLinearEquiv, piAddEquiv]

/-- The inverse of {name}`ModN.piLinearEquiv` sends {lean}`fun i ↦ mkQ n (x i)` to {lean}`mkQ n x`.
-/
@[simp]
theorem piLinearEquiv_symm_mkQ {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ)
    (x : ∀ i, G i) :
    (piLinearEquiv G n).symm (fun i ↦ mkQ n (x i)) = mkQ n x := by
  rw [LinearEquiv.symm_apply_eq, piLinearEquiv_mkQ]

/-- The {lean}`ZMod n`-linear map $`G / nG \to H / nH` induced by an additive homomorphism
{lean}`f : G →+ H` ({forward}`ModN.map_mkQ`), given by the universal property
{name}`ModN.liftEquiv'`. -/
noncomputable def map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (n : ℕ) :
    ModN G n →ₗ[ZMod n] ModN H n :=
  ModN.liftEquiv'.symm ⟨(mkQ n).comp f, fun _ ↦ ZModModule.char_nsmul_eq_zero n _⟩

/-- {lean}`ModN.map f n` sends the class of {lean}`x` to the class of {lean}`f x`. -/
@[simp]
theorem map_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (n : ℕ) (x : G) :
    map f n (mkQ n x) = mkQ n (f x) :=
  -- Mathlib has no computation lemma for `ModN.liftEquiv'`: its inverse is a
  -- `QuotientAddGroup.lift`, which computes on classes by definition.
  (rfl)

/-- The {lean}`ZMod n`-linear equivalence $`G / nG \simeq H / nH` induced by an additive equivalence
{lean}`e : G ≃+ H` ({forward}`ModN.congr_mkQ`), with inverse induced by {lean}`e.symm`
({forward}`ModN.congr_symm_mkQ`). -/
noncomputable def congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) :
    ModN G n ≃ₗ[ZMod n] ModN H n :=
  LinearEquiv.ofLinearMap (map e.toAddMonoidHom n) (map e.symm.toAddMonoidHom n)
    (LinearMap.ext fun c ↦ by
      obtain ⟨y, rfl⟩ : ∃ y, mkQ n y = c := Submodule.mkQ_surjective _ c
      simp)
    (LinearMap.ext fun c ↦ by
      obtain ⟨x, rfl⟩ : ∃ x, mkQ n x = c := Submodule.mkQ_surjective _ c
      simp)

/-- {lean}`ModN.congr e n` sends the class of {lean}`x` to the class of {lean}`e x`. -/
@[simp]
theorem congr_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) (x : G) :
    congr e n (mkQ n x) = mkQ n (e x) := by
  simp [congr]

/-- The inverse of {lean}`ModN.congr e n` sends the class of {lean}`y` to the class of
{lean}`e.symm y`. -/
@[simp]
theorem congr_symm_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ)
    (y : H) : (congr e n).symm (mkQ n y) = mkQ n (e.symm y) := by
  simp [congr]

/-- The class of {lean}`x` in $`G / nG` vanishes exactly when {lean}`x` is divisible by {lean}`n`.
-/
theorem mkQ_eq_zero_iff {G : Type*} [AddCommGroup G] {n : ℕ} {x : G} :
    mkQ n x = 0 ↔ ∃ y, n • y = x := by
  simp [mkQ, Submodule.Quotient.mk_eq_zero]

end ModN

end
