/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Determinant.SMul
import TauCeti.LinearAlgebra.Basis.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of a commuting scalar action after base change

Let $`F` be a commutative ring, $`E` and $`k` commutative $`F`-algebras and $`V` an $`E`-module with
a commuting action of $`k`, both compatible with $`F`. For a commutative $`F`-algebra $`R`, the
$`E \otimes_F R`-module $`(E \otimes_F R) \otimes_E V` carries a commuting action of
$`k \otimes_F R`, in which $`a \otimes r` acts by $`(a | V) \otimes 1` followed by multiplication by
$`1 \otimes r`. Its determinant is a monoid homomorphism $`k \otimes_F R \to E \otimes_F R`
extending {name}`TauCeti.smulDet`, $`a \mapsto \det_E(a | V)`, to $`R`-points. For the reflex norm
of a CM type this is Milne's
$`N_{k,\Phi} : (k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times` (Milne,
_Complex Multiplication_, p.16).

## Main definitions

* {forward}`TauCeti.baseChangeSMulAlgHom` applied to $`F`, $`E`, $`k`, $`V`, $`R`: the action of
  $`k \otimes_F R` on $`(E \otimes_F R) \otimes_E V` by $`E \otimes_F R`-linear maps.
* {forward}`TauCeti.smulDetBaseChange` applied to $`F`, $`E`, $`k`, $`V`, $`R`: its determinant, a
  monoid homomorphism $`k \otimes_F R \to E \otimes_F R`.
* {forward}`TauCeti.smulMatrixEntry` applied to $`F`, $`E`, $`k`, $`V`, $`b`, $`i`, $`j`: the
  $`(i, j)` entry of the matrix of $`a | V` in a basis $`b` of $`V`, as an $`F`-linear map
  $`k \to E`.

## Main results

* {forward}`TauCeti.comm_smulDetBaseChange_comm_eq_det`: read on $`R \otimes_F k \to R \otimes_F E`
  by swapping the tensor factors, it is the determinant of the matrix of base changes of the
  {forward (full := TauCeti.smulMatrixEntry)}`smulMatrixEntry`.
* {forward}`TauCeti.smulDetBaseChange_congr`: it depends only on the isomorphism class of $`V`.
* {forward}`TauCeti.smulDetBaseChange_tmul_one`: on $`a \otimes 1` it is $`\det_E(a | V) \otimes 1`,
  for $`V` free of finite rank over $`E`.
* {forward}`TauCeti.smulDetBaseChange_map`: it is natural in $`R`, for $`V` free of finite rank over
  $`E`: an $`F`-algebra homomorphism $`R \to S` intertwines the determinants over $`R` and over
  $`S`.
* {forward}`TauCeti.map_smulDetBaseChange_of_map_smulMatrixEntry`: an $`F`-algebra homomorphism
  $`E \to E'` carrying the matrices of the action on $`V` to those on $`V'` carries the determinant
  on $`V` to that on $`V'`.
* {forward}`TauCeti.smulDetBaseChange_prod`: on a product $`V \times W` of free modules of finite
  rank it is the product of the determinants on $`V` and on $`W`.
* {forward}`TauCeti.smulDetBaseChange_eq_map_symm_of_map_smul`: twisting the action of $`E` by an
  automorphism $`\sigma` changes the determinant by $`\sigma^{-1} \otimes id`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (F : Type*) [CommRing F] (E : Type*) [CommRing E] [Algebra F E]
  (k : Type*) [CommRing k] [Algebra F k]
  (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
  [Module F V] [IsScalarTower F E V] [IsScalarTower F k V]
  (R : Type*) [CommRing R] [Algebra F R]

/-- The action of $`k \otimes_F R` on $`(E \otimes_F R) \otimes_E V` by $`E \otimes_F R`-linear
maps: $`a \otimes r` acts by the base change of $`a | V` followed by multiplication by
$`1 \otimes r`. -/
noncomputable def baseChangeSMulAlgHom :
    k ⊗[F] R →ₐ[F] Module.End (E ⊗[F] R) ((E ⊗[F] R) ⊗[E] V) :=
  haveI : SMulCommClass k E V := .symm E k V
  Algebra.TensorProduct.lift
    (((Module.End.baseChangeHom E (E ⊗[F] R) V).restrictScalars F).comp (Algebra.lsmul F E V))
    ((Algebra.ofId (E ⊗[F] R) _).restrictScalars F |>.comp
      Algebra.TensorProduct.includeRight)
    fun _ _ ↦ (Algebra.commutes _ _).symm

theorem baseChangeSMulAlgHom_tmul (a : k) (r : R) :
    haveI : SMulCommClass k E V := .symm E k V
    baseChangeSMulAlgHom F E k V R (a ⊗ₜ r) =
      (Algebra.lsmul F E V a).baseChange (E ⊗[F] R) * algebraMap (E ⊗[F] R) _ (1 ⊗ₜ r) := by
  rw [baseChangeSMulAlgHom]
  -- `Module.End.baseChangeHom E _ V f` is `f.baseChange _` by definition (Mathlib has no apply
  -- lemma for it), so `lift_tmul` gives the statement on the nose.
  exact Algebra.TensorProduct.lift_tmul _ _ _ a r

/-- $`a \otimes r` sends $`e \otimes v` to $`e (1 \otimes r) \otimes a v`. -/
@[simp]
theorem baseChangeSMulAlgHom_tmul_tmul (a : k) (r : R) (e : E ⊗[F] R) (v : V) :
    baseChangeSMulAlgHom F E k V R (a ⊗ₜ r) (e ⊗ₜ v) = (e * (1 ⊗ₜ r)) ⊗ₜ (a • v) := by
  simp [baseChangeSMulAlgHom_tmul, TensorProduct.smul_tmul', mul_comm]

/-- In the basis $`1 \otimes b_i` of $`(E \otimes_F R) \otimes_E V`, $`a \otimes r` acts by the
matrix of $`a | V` in the basis {lean}`b`, mapped to $`E \otimes_F R`, times the scalar
$`1 \otimes r`. -/
theorem toMatrix_baseChangeSMulAlgHom_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (a : k) (r : R) :
    haveI : SMulCommClass k E V := .symm E k V
    LinearMap.toMatrix (Algebra.TensorProduct.basis (E ⊗[F] R) b)
        (Algebra.TensorProduct.basis (E ⊗[F] R) b) (baseChangeSMulAlgHom F E k V R (a ⊗ₜ r)) =
      (LinearMap.toMatrix b b (Algebra.lsmul F E V a)).map (algebraMap E (E ⊗[F] R)) *
        Matrix.scalar ι (1 ⊗ₜ r : E ⊗[F] R) := by
  rw [baseChangeSMulAlgHom_tmul, LinearMap.toMatrix_mul, LinearMap.toMatrix_baseChange,
    LinearMap.toMatrix_algebraMap]

/-- *The determinant of the scalar action after base change.* For a commutative {lean}`F`-algebra
{lean}`R`, the map $`a \mapsto \det_{E \otimes_F R}(a | (E \otimes_F R) \otimes_E V)` from
$`k \otimes_F R` to $`E \otimes_F R`. -/
noncomputable def smulDetBaseChange : k ⊗[F] R →* E ⊗[F] R :=
  LinearMap.det.comp (baseChangeSMulAlgHom F E k V R).toMonoidHom

theorem smulDetBaseChange_apply (a : k ⊗[F] R) :
    smulDetBaseChange F E k V R a = LinearMap.det (baseChangeSMulAlgHom F E k V R a) :=
  (rfl)

/-- The $`(i, j)` entry of the matrix of $`a | V` in a basis {lean}`b` of {lean}`V` over {lean}`E`,
as an {lean}`F`-linear map $`k \to E`. -/
noncomputable def smulMatrixEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (i j : ι) : k →ₗ[F] E :=
  haveI : SMulCommClass k E V := .symm E k V
  Matrix.entryLinearMap F E i j ∘ₗ
    (((LinearMap.toMatrixAlgEquiv b).restrictScalars F).toAlgHom.comp
      (Algebra.lsmul F E V)).toLinearMap

variable {F E k V} in
/-- {name}`smulMatrixEntry` applied to {lean}`b`, {lean}`i`, {lean}`j`, {lean}`a` is the $`(i, j)`
entry of the matrix of $`a | V` in the basis {lean}`b`. -/
@[simp]
theorem smulMatrixEntry_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (i j : ι) (a : k) :
    haveI : SMulCommClass k E V := .symm E k V
    smulMatrixEntry F E k V b i j a = LinearMap.toMatrix b b (Algebra.lsmul F E V a) i j :=
  (rfl)

/-- *The swapped determinant in a basis.* For a basis {lean}`b` of {lean}`V` over {lean}`E` and
$`x \in R \otimes_F k`, the determinant {name}`smulDetBaseChange` at the swapped argument, swapped
back to $`R \otimes_F E`, is the determinant of the matrix with entries
{lean}`fun i j ↦ (smulMatrixEntry F E k V b i j).baseChange R x`.
-/
theorem comm_smulDetBaseChange_comm_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (x : R ⊗[F] k) :
    Algebra.TensorProduct.comm F E R
        (smulDetBaseChange F E k V R (Algebra.TensorProduct.comm F R k x)) =
      (Matrix.of fun i j ↦ (smulMatrixEntry F E k V b i j).baseChange R x).det := by
  have : SMulCommClass k E V := .symm E k V
  rw [smulDetBaseChange_apply,
    ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis (E ⊗[F] R) b)]
  refine (RingHom.map_det (Algebra.TensorProduct.comm F E R : E ⊗[F] R →+* R ⊗[F] E) _).trans ?_
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp [toMatrix_baseChangeSMulAlgHom_tmul]
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]

variable {F E k V R}

/-- *Independence of the module.* A {lean}`k`-linear isomorphism $`V \simeq W` intertwining the
actions of {lean}`E` gives the same determinant after base change. -/
theorem smulDetBaseChange_congr {W : Type*} [AddCommGroup W] [Module E W] [Module k W]
    [SMulCommClass E k W] [Module F W] [IsScalarTower F E W] [IsScalarTower F k W]
    (e : V ≃ₗ[k] W) (he : ∀ (c : E) (v : V), e (c • v) = c • e v) :
    smulDetBaseChange F E k V R = smulDetBaseChange F E k W R := by
  -- `e` is `E`-linear; conjugation by its base change intertwines the two actions.
  let eE : V ≃ₗ[E] W := { e.toAddEquiv with map_smul' := he }
  let eR := eE.baseChange E (E ⊗[F] R) V W
  ext a
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_conj _ eR]
  congr 1
  induction a with
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | tmul x r =>
    ext v
    simp [eR, eE]

/-- *Compatibility with the determinant on {lean}`V`.* For {lean}`V` free of finite rank over
{lean}`E`, the determinant of $`a \otimes 1` after base change is $`\det_E(a | V) \otimes 1`. -/
@[simp]
theorem smulDetBaseChange_tmul_one [Module.Free E V] [Module.Finite E V] (a : k) :
    smulDetBaseChange F E k V R (a ⊗ₜ 1) = smulDet E k V a ⊗ₜ 1 := by
  have : SMulCommClass k E V := .symm E k V
  -- `Algebra.lsmul F E V a` and `DistribSMul.toLinearMap E V a` are both `v ↦ a • v`.
  have ha : Algebra.lsmul F E V a = DistribSMul.toLinearMap E V a := LinearMap.ext fun _ ↦ rfl
  simp [smulDetBaseChange_apply, baseChangeSMulAlgHom_tmul, ← Algebra.TensorProduct.one_def,
    LinearMap.det_baseChange, ha, smulDet_apply]

/-- *Naturality in {lean}`R`.* For {lean}`V` free of finite rank over {lean}`E` and an
{lean}`F`-algebra homomorphism $`\varphi : R \to S`,
$`(id \otimes \varphi)(N_R(a)) = N_S((id \otimes \varphi)(a))`, where $`N_R` is the determinant of
the scalar action after base change to {lean}`R`. -/
theorem smulDetBaseChange_map [Module.Free E V] [Module.Finite E V]
    {S : Type*} [CommRing S] [Algebra F S] (φ : R →ₐ[F] S) (a : k ⊗[F] R) :
    Algebra.TensorProduct.map (AlgHom.id F E) φ (smulDetBaseChange F E k V R a) =
      smulDetBaseChange F E k V S (Algebra.TensorProduct.map (AlgHom.id F k) φ a) := by
  classical
  -- In the bases `1 ⊗ b_i`, `id ⊗ φ` sends the matrix of `a` over `R` to that of its image over
  -- `S`: both sides are additive in `a`, and they agree on `x ⊗ r` by the matrix formula.
  let b := Module.Free.chooseBasis E V
  let bR := Algebra.TensorProduct.basis (E ⊗[F] R) b
  let bS := Algebra.TensorProduct.basis (E ⊗[F] S) b
  let ψ := Algebra.TensorProduct.map (AlgHom.id F E) φ
  have hM : ψ.mapMatrix (LinearMap.toMatrix bR bR (baseChangeSMulAlgHom F E k V R a)) =
      LinearMap.toMatrix bS bS
        (baseChangeSMulAlgHom F E k V S (Algebra.TensorProduct.map (AlgHom.id F k) φ a)) := by
    induction a with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x r =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, toMatrix_baseChangeSMulAlgHom_tmul,
        toMatrix_baseChangeSMulAlgHom_tmul]
      ext i j
      simp [ψ, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    ← LinearMap.det_toMatrix bS, AlgHom.map_det, hM]

/-- *Change of the ring {lean}`E` through matrices.* Let $`\psi : E \to E'` be an {lean}`F`-algebra
homomorphism, {lean}`b` a basis of {lean}`V` over {lean}`E` and {lean}`b'` a basis of an
{lean}`E'`-module {lean}`V'` over {lean}`E'` with the same finite index type. If {lean}`ψ` sends the
matrix of every $`a \in k` on {lean}`V` in {lean}`b` to its matrix on {lean}`V'` in {lean}`b'`, then
$`(\psi \otimes id)(N_V(a)) = N_{V'}(a)` for every $`a \in k \otimes_F R`, where $`N` is the
determinant of the scalar action after base change to {lean}`R`. -/
theorem map_smulDetBaseChange_of_map_smulMatrixEntry {E' V' : Type*} [CommRing E'] [Algebra F E']
    [AddCommGroup V'] [Module E' V'] [Module k V'] [SMulCommClass E' k V'] [Module F V']
    [IsScalarTower F E' V'] [IsScalarTower F k V'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : E →ₐ[F] E') (b : Module.Basis ι E V) (b' : Module.Basis ι E' V')
    (hb : ∀ (x : k) (i j : ι),
      ψ (smulMatrixEntry F E k V b i j x) = smulMatrixEntry F E' k V' b' i j x)
    (a : k ⊗[F] R) :
    Algebra.TensorProduct.map ψ (AlgHom.id F R) (smulDetBaseChange F E k V R a) =
      smulDetBaseChange F E' k V' R a := by
  simp only [smulMatrixEntry_apply] at hb
  let bR := Algebra.TensorProduct.basis (E ⊗[F] R) b
  let bR' := Algebra.TensorProduct.basis (E' ⊗[F] R) b'
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    ← LinearMap.det_toMatrix bR', AlgHom.map_det]
  congr 1
  -- In the bases `1 ⊗ b_i` and `1 ⊗ b'_i`, both sides are additive in `a`, and they agree on
  -- `x ⊗ r` by the matrix formula.
  induction a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x r =>
    rw [toMatrix_baseChangeSMulAlgHom_tmul, toMatrix_baseChangeSMulAlgHom_tmul]
    ext i j
    simp [← hb, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Algebra.TensorProduct.algebraMap_apply]

/-- *The determinant after base change on a product.* For {lean}`V` and {lean}`W` free of finite
rank over {lean}`E`, the determinant of $`a \in k \otimes_F R` on
$`(E \otimes_F R) \otimes_E (V \times W)` is the product of its determinants on
$`(E \otimes_F R) \otimes_E V` and $`(E \otimes_F R) \otimes_E W`. -/
theorem smulDetBaseChange_prod {W : Type*} [AddCommGroup W] [Module E W] [Module k W]
    [SMulCommClass E k W] [Module F W] [IsScalarTower F E W] [IsScalarTower F k W]
    [Module.Free E V] [Module.Finite E V] [Module.Free E W] [Module.Finite E W]
    (a : k ⊗[F] R) :
    smulDetBaseChange F E k (V × W) R a =
      smulDetBaseChange F E k V R a * smulDetBaseChange F E k W R a := by
  -- Conjugating by `(E ⊗_F R) ⊗_E (V × W) ≃ ((E ⊗_F R) ⊗_E V) × ((E ⊗_F R) ⊗_E W)` turns the
  -- action of `a` into the product of its actions on the two factors.
  let e := TensorProduct.prodRight E (E ⊗[F] R) (E ⊗[F] R) V W
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, smulDetBaseChange_apply,
    ← LinearMap.det_prodMap, ← LinearMap.det_conj _ e]
  congr 1
  induction a with
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
    ext <;> simp
  | tmul x r =>
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    induction y with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul t v => simp [e]

/-- *A semilinear twist changes the determinant after base change by $`\sigma^{-1} \otimes id`.* If
{lean}`V` is free of finite rank over {lean}`E` and a {lean}`k`-linear isomorphism
$`e : V' \simeq V` satisfies $`e (c \cdot v) = \sigma c \cdot e v` for an {lean}`F`-algebra
automorphism {lean}`σ` of {lean}`E`, then the determinants after base change satisfy
$`N_{V'}(a) = (\sigma^{-1} \otimes id)(N_V(a))` for every $`a \in k \otimes_F R`. On $`R = F` this
is {name}`TauCeti.smulDet_eq_symm_apply_of_map_smul`. -/
theorem smulDetBaseChange_eq_map_symm_of_map_smul {V' : Type*} [AddCommGroup V'] [Module E V']
    [Module k V'] [SMulCommClass E k V'] [Module F V'] [IsScalarTower F E V']
    [IsScalarTower F k V'] [Module.Free E V] [Module.Finite E V] (σ : E ≃ₐ[F] E)
    (e : V' ≃ₗ[k] V) (he : ∀ (c : E) (v : V'), e (c • v) = σ c • e v) (a : k ⊗[F] R) :
    smulDetBaseChange F E k V' R a =
      Algebra.TensorProduct.map (σ.symm : E →ₐ[F] E) (AlgHom.id F R)
        (smulDetBaseChange F E k V R a) := by
  classical
  have : SMulCommClass k E V := .symm E k V
  have : SMulCommClass k E V' := .symm E k V'
  let τ : E ≃+* E := σ.toRingEquiv
  have := RingHomInvPair.of_ringEquiv τ
  have := RingHomInvPair.of_ringEquiv_symm τ
  -- `e⁻¹` is `σ⁻¹`-semilinear over `E`; it carries a basis `b` of `V` to a basis `b'` of `V'`.
  let eE : V ≃ₛₗ[(τ.symm : E →+* E)] V' :=
    { e.symm.toAddEquiv with
      map_smul' c v := e.injective (by simp [he, τ]) }
  have hk (x : k) (v : V) : eE (x • v) = x • eE v := e.symm.map_smul x v
  let b := Module.Free.chooseBasis E V
  let b' := b.mapₛₗ eE
  -- The matrix of `x ∈ k` on `V'` in `b'` is that on `V` in `b`, with `σ⁻¹` applied.
  refine (map_smulDetBaseChange_of_map_smulMatrixEntry _ b b' (fun x i j ↦ ?_) a).symm
  -- `b'_j = e⁻¹ (b_j)` and `e⁻¹` commutes with `x`, so the coordinates of `x • b'_j` in `b'` are
  -- `σ⁻¹` of those of `x • b_j` in `b`. The `mapₛₗ` lemmas go through `rw`, as `simp` does not
  -- fire them here; `simp [τ]` then identifies `σ⁻¹` with `τ⁻¹`.
  simp only [smulMatrixEntry_apply, LinearMap.toMatrix_apply, Algebra.lsmul_coe]
  rw [Module.Basis.mapₛₗ_apply, ← hk, Module.Basis.mapₛₗ_repr, LinearEquiv.symm_apply_apply]
  simp [τ]

end TauCeti
