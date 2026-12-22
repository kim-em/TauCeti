/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate module of the cokernel of a short exact sequence

Let $`0 \to M_1 \to M_2 \to M_3 \to 0` be a short exact sequence of abelian groups. The connecting
maps $`M_3[p^n] \to M_1 / p^nM_1` of the snake lemma ({name}`TauCeti.torsionByδ`) are compatible
with the transition maps: multiplication by $`p` on $`M_3[p^{n+1}] \to M_3[p^n]` corresponds to
reduction $`M_1 / p^{n+1}M_1 \to M_1 / p^nM_1` ({forward}`TauCeti.tateModuleLevelδ_transition`).
Passing to the inverse limit gives a map from the $`p`-adic Tate module $`T_p(M_3)`
({name}`TauCeti.TateModule`) to the $`p`-adic completion of $`M_1`. If multiplication by
$`p` is bijective on $`M_2`, every level map is bijective, and the Tate module of
$`M_3` is the $`p`-adic completion of $`M_1`
({forward}`TauCeti.tateModuleδEquiv`), and for finitely generated $`M_1` it is
$`\widehat{\mathbb{Z}}_p \otimes M_1`, $`\widehat{\mathbb{Z}}_p` the $`p`-adic completion of
$`\mathbb{Z}` ({forward}`TauCeti.tateModuleδEquivTensor`). For a lattice $`M_1` in a real vector
space $`M_2` this computes the Tate module of the torus $`M_3`.

Both identifications are additive equivalences, with targets Mathlib's {name}`AdicCompletion` for
the ideal $`(p)` of $`\mathbb{Z}`. For prime $`p` the map to the completion is semilinear along
$`\mathbb{Z}_p \simeq_{+*} \widehat{\mathbb{Z}}_p` ({forward}`TauCeti.tateModuleδ_smul`), and for
finitely generated $`M_1` the Tate module of $`M_3` is $`\mathbb{Z}_p \otimes M_1` as a
$`\mathbb{Z}_p`-module ({forward}`TauCeti.tateModuleδPadicEquiv`).

## Main definitions

* {forward}`TauCeti.tateModuleLevelδ`: the connecting map $`M_3[p^n] \to M_1 / (p)^nM_1`.
* {forward}`TauCeti.tateModuleδ`: the map $`T_p M_3 \to \lim M_1 / p^nM_1` assembled from the level
  maps by {name}`AdicCompletion.lift`.
* {forward}`TauCeti.tateModuleδEquiv`: $`T_p M_3 \simeq \lim M_1 / p^nM_1`, the $`p`-adic
  completion, when multiplication by $`p` is bijective on $`M_2`.
* {forward}`TauCeti.tateModuleδEquivTensor`:
  $`T_p M_3 \simeq_{+} \widehat{\mathbb{Z}}_p \otimes M_1` for finitely generated $`M_1`, when
  multiplication by $`p` is bijective on $`M_2`.
* {forward}`TauCeti.tateModuleδPadicEquiv`:
  $`T_p M_3 \simeq_{\mathbb{Z}_p} \mathbb{Z}_p \otimes M_1` for prime $`p` and finitely generated
  $`M_1`, when multiplication by $`p` is bijective on $`M_2`.

## Main statements

* {forward}`TauCeti.tateModuleLevelδ_eq`: if $`g(y) = x` and $`f z = p^n y`, the class of $`x` goes
  to the class of $`z`.
* {forward}`TauCeti.tateModuleLevelδ_transition`: multiplication by $`p` on torsion corresponds to
  reduction.
* {forward}`TauCeti.bijective_tateModuleLevelδ`: each level map is bijective when multiplication by
  $`p` is bijective on $`M_2`.
* {forward}`TauCeti.tateModuleδ_smul`: for prime $`p`, the map to the completion sends $`a \cdot x`
  to $`a \cdot \delta x`, with $`a \in \mathbb{Z}_p` acting on the completion through
  $`\mathbb{Z}_p \simeq_{+*} \widehat{\mathbb{Z}}_p`.
-/

public noncomputable section

open Function Submodule

open scoped Pointwise TensorProduct

namespace TauCeti

section Level

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- The connecting map $`M_3[p^n] \to M_1 / (p)^nM_1` of a short exact sequence
$`0 \to M_1 \to M_2 \to M_3 \to 0`, with the target written as the {lean}`n`-th level of the
{lean}`p`-adic completion of {lean}`M₁`. -/
def tateModuleLevelδ (n : ℕ) :
    TateModuleLevel p M₃ n →+ M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁) :=
  -- `(p)ⁿ M₁ = pⁿ M₁`
  (Submodule.quotEquivOfEq _ _ (by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Nat.cast_pow])).toAddMonoidHom.comp
    (torsionByδ ((p ^ n : ℕ) : ℤ) hfg hf hg).toAddMonoidHom

/-- The level map sends {lean}`g y` with $`p^n y = f z` to the class of {lean}`z`. -/
theorem tateModuleLevelδ_eq {n : ℕ} (x : TateModuleLevel p M₃ n) {y : M₂} (hy : g y = x)
    {z : M₁} (hz : f z = ((p ^ n : ℕ) : ℤ) • y) :
    tateModuleLevelδ p hfg hf hg n x = Submodule.Quotient.mk z := by
  simp only [tateModuleLevelδ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    torsionByδ_eq hfg hf hg x hy hz, LinearEquiv.coe_toLinearMap, Submodule.quotEquivOfEq_mk]

/-- *Compatibility with the transition maps.* Multiplication by {lean}`p` on
$`M_3[p^{n+1}] \to M_3[p^n]` corresponds to reduction $`M_1 / (p)^{n+1}M_1 \to M_1 / (p)^nM_1`. -/
theorem tateModuleLevelδ_transition (n : ℕ) (x : TateModuleLevel p M₃ (n + 1)) :
    tateModuleLevelδ p hfg hf hg n (tateModuleTransition p M₃ n x) =
      factorPow (Ideal.span {(p : ℤ)}) M₁ n.le_succ (tateModuleLevelδ p hfg hf hg (n + 1) x) := by
  -- lift `x` to `y ∈ M₂`; then `g (pⁿ⁺¹ y) = pⁿ⁺¹ x = 0`, so `pⁿ⁺¹ y = f z`
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z, hz⟩ := (hfg _).1 <| by
    rw [map_zsmul, hy]
    exact (mem_torsionBy_iff _ _).1 x.property
  have hz' : f z = ((p ^ n : ℕ) : ℤ) • p • y := by
    rw [hz, pow_succ, Nat.cast_mul, mul_smul, natCast_zsmul y p]
  rw [tateModuleLevelδ_eq p hfg hf hg x hy hz,
    tateModuleLevelδ_eq p hfg hf hg _ (by simp [hy]) hz']
  simp [factorPow]

/-- When multiplication by {lean}`p` is bijective on {lean}`M₂`, each level map
$`M_3[p^n] \to M_1 / (p)^nM_1` is bijective. -/
theorem bijective_tateModuleLevelδ (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (n : ℕ) :
    Bijective (tateModuleLevelδ p hfg hf hg n) := by
  have hn : Bijective fun x : M₂ ↦ ((p ^ n : ℕ) : ℤ) • x := by
    rw [Nat.cast_pow, ← smul_iterate]
    exact hp.iterate n
  -- the connecting map is the connecting isomorphism `torsionByδEquiv`
  have he : ⇑(torsionByδ ((p ^ n : ℕ) : ℤ) hfg hf hg) = torsionByδEquiv _ hfg hf hg hn :=
    funext fun x ↦ (torsionByδEquiv_apply hfg hf hg hn x).symm
  simp only [tateModuleLevelδ, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, he]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

/-- The map from the {lean}`p`-adic Tate module of {lean}`M₃` to the {lean}`p`-adic completion of
{lean}`M₁`, assembled from the level maps. -/
def tateModuleδ : TateModule p M₃ →+ AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (AdicCompletion.lift (Ideal.span {(p : ℤ)})
    (fun n ↦ ((tateModuleLevelδ p hfg hf hg n).comp (TateModule.proj n)).toIntLinearMap)
    fun {m n} hmn ↦ LinearMap.ext fun x ↦
      (Submodule.eq_factor_of_eq_factor_succ
        (fun _ _ h ↦ pow_smul_top_le _ M₁ h :
          Antitone fun n ↦ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁))
        (fun n ↦ tateModuleLevelδ p hfg hf hg n (TateModule.proj n x))
        (fun k ↦ by rw [← TateModule.proj_succ, tateModuleLevelδ_transition])
        hmn).symm).toAddMonoidHom

/-- The {lean}`n`-th component of the image of a Tate-module point is the image of its {lean}`n`-th
level. -/
@[simp]
theorem tateModuleδ_apply_val (x : TateModule p M₃) (n : ℕ) :
    (tateModuleδ p hfg hf hg x).val n = tateModuleLevelδ p hfg hf hg n (TateModule.proj n x) :=
  -- `AdicCompletion.eval_lift_apply`, through the definition by `AdicCompletion.lift`
  (rfl)

/-- When multiplication by {lean}`p` is bijective on {lean}`M₂`, the map from the Tate module of
{lean}`M₃` to the {lean}`p`-adic completion of {lean}`M₁` is bijective. -/
theorem bijective_tateModuleδ (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    Bijective (tateModuleδ p hfg hf hg) := by
  have hb := bijective_tateModuleLevelδ p hfg hf hg hp
  refine ⟨fun x y hxy ↦ TateModule.ext fun n ↦ (hb n).1 ?_, fun c ↦ ?_⟩
  · simpa using congrArg (fun z : AdicCompletion _ M₁ ↦ z.val n) hxy
  · choose u hu using fun n ↦ (hb n).2 (c.val n)
    refine ⟨TateModule.mk u fun n ↦ (hb n).1 ?_, AdicCompletion.ext fun n ↦ ?_⟩
    · rw [tateModuleLevelδ_transition, hu, hu]
      exact c.property n.le_succ
    · rw [tateModuleδ_apply_val, TateModule.proj_mk, hu]

/-- *The Tate module of a cokernel.* When multiplication by {lean}`p` is bijective on {lean}`M₂`,
the {lean}`p`-adic Tate module of {lean}`M₃` is the {lean}`p`-adic completion $`\lim M_1 / p^nM_1`
of {lean}`M₁`: a compatible family of torsion points $`g y_n` with $`p^n y_n = f z_n` goes to the
family of classes of the $`z_n`. -/
def tateModuleδEquiv (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ≃+ AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  AddEquiv.ofBijective (tateModuleδ p hfg hf hg) (bijective_tateModuleδ p hfg hf hg hp)

/-- The equivalence is the map assembled from the level maps. -/
@[simp]
theorem tateModuleδEquiv_apply (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (x : TateModule p M₃) :
    tateModuleδEquiv p hfg hf hg hp x = tateModuleδ p hfg hf hg x :=
  (rfl)

/-- The inverse equivalence sends a compatible family of classes to the Tate-module point whose
{lean}`n`-th level is sent to the {lean}`n`-th class. -/
@[simp]
theorem tateModuleLevelδ_proj_tateModuleδEquiv_symm (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (c : AdicCompletion (Ideal.span {(p : ℤ)}) M₁) (n : ℕ) :
    tateModuleLevelδ p hfg hf hg n (TateModule.proj n ((tateModuleδEquiv p hfg hf hg hp).symm c)) =
      c.val n := by
  rw [← tateModuleδ_apply_val, ← tateModuleδEquiv_apply p hfg hf hg hp, AddEquiv.apply_symm_apply]

/-- The {lean}`n`-th level of the inverse image of {lean}`c` is the torsion point that the level map
sends to the {lean}`n`-th class of {lean}`c`. -/
theorem proj_tateModuleδEquiv_symm_eq_of_tateModuleLevelδ_eq
    (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (c : AdicCompletion (Ideal.span {(p : ℤ)}) M₁)
    {n : ℕ} {y : TateModuleLevel p M₃ n} (hy : tateModuleLevelδ p hfg hf hg n y = c.val n) :
    TateModule.proj n ((tateModuleδEquiv p hfg hf hg hp).symm c) = y :=
  (bijective_tateModuleLevelδ p hfg hf hg hp n).1 <| by
    rw [tateModuleLevelδ_proj_tateModuleδEquiv_symm, hy]

end Level

section Finite

variable (p : ℕ) {M₁ : Type} {M₂ M₃ : Type*} [AddCommGroup M₁] [Module.Finite ℤ M₁]
  [AddCommGroup M₂] [AddCommGroup M₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g)
  (hf : Injective f) (hg : Surjective g)

/-- *The Tate module of a cokernel as $`\widehat{\mathbb{Z}}_p \otimes M_1`.* For finitely generated
{lean}`M₁`, when multiplication by {lean}`p` is bijective on {lean}`M₂`, the {lean}`p`-adic Tate
module of {lean}`M₃` is $`\widehat{\mathbb{Z}}_p \otimes M_1`, with $`\widehat{\mathbb{Z}}_p` the
{lean}`p`-adic completion of $`\mathbb{Z}`, through Mathlib's
{name}`AdicCompletion.ofTensorProductEquivOfFiniteNoetherian`. -/
def tateModuleδEquivTensor (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ≃+ AdicCompletion (Ideal.span {(p : ℤ)}) ℤ ⊗[ℤ] M₁ :=
  (tateModuleδEquiv p hfg hf hg hp).trans
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)})
      M₁).toAddEquiv.symm

/-- Mathlib's {name}`AdicCompletion.ofTensorProduct` turns the tensor form back into the
{lean}`p`-adic completion form of the equivalence. -/
@[simp]
theorem ofTensorProduct_tateModuleδEquivTensor (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (x : TateModule p M₃) :
    AdicCompletion.ofTensorProduct (Ideal.span {(p : ℤ)}) M₁
        (tateModuleδEquivTensor p hfg hf hg hp x) =
      tateModuleδEquiv p hfg hf hg hp x :=
  (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)})
    M₁).apply_symm_apply _

end Finite

section Padic

variable (p : ℕ) [Fact p.Prime] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup M₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f)
  (hg : Surjective g)

/-- *The map to the completion is $`\mathbb{Z}_p`-semilinear.* It sends $`a \cdot x` to
$`a \cdot \delta x`, where $`a \in \mathbb{Z}_p` acts on the {lean}`p`-adic completion of {lean}`M₁`
through $`\mathbb{Z}_p \simeq_{+*} \widehat{\mathbb{Z}}_p`
({name}`PadicInt.adicCompletionRingEquiv`). -/
@[simp]
theorem tateModuleδ_smul (a : ℤ_[p]) (x : TateModule p M₃) :
    tateModuleδ p hfg hf hg (a • x) =
      PadicInt.adicCompletionRingEquiv p a • tateModuleδ p hfg hf hg x := by
  refine AdicCompletion.ext fun n ↦ ?_
  simp only [tateModuleδ_apply_val, TateModule.proj_smul, AdicCompletion.smul_eval,
    AdicCompletion.val_smul_eq_evalₐ_smul, PadicInt.evalₐ_adicCompletionRingEquiv]
  generalize PadicInt.toZModPow n a = c
  rw [← ZMod.intCast_zmod_cast c, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul]
  -- the integer `c.cast` acts on `M₁ ⧸ (p)ⁿM₁` through its residue in `ℤ ⧸ (p)ⁿ`
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (tateModuleLevelδ p hfg hf hg n (TateModule.proj n x))
  rw [← hz, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(p : ℤ)} ^ n))]
  exact AdicCompletion.mk_smul_mk _ _ _

end Padic

section PadicFinite

variable (p : ℕ) [Fact p.Prime] {M₁ : Type} {M₂ M₃ : Type*} [AddCommGroup M₁]
  [Module.Finite ℤ M₁] [AddCommGroup M₂] [AddCommGroup M₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃}
  (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- *The Tate module of a cokernel as $`\mathbb{Z}_p \otimes M_1`, $`\mathbb{Z}_p`-linearly.* For
prime {lean}`p` and finitely generated {lean}`M₁`, when multiplication by {lean}`p` is bijective on
{lean}`M₂`, the {lean}`p`-adic Tate module of {lean}`M₃` is $`\mathbb{Z}_p \otimes M_1` as a
$`\mathbb{Z}_p`-module: {name}`TauCeti.tateModuleδEquiv` followed by the inverse of
{name}`PadicInt.tensorAdicCompletionEquiv`. -/
def tateModuleδPadicEquiv (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] M₁ :=
  ((tateModuleδEquiv p hfg hf hg hp).trans
      (PadicInt.tensorAdicCompletionEquiv p M₁).toAddEquiv.symm).toLinearEquiv
    fun a x ↦ (PadicInt.tensorAdicCompletionEquiv p M₁).injective <| by
      simp

/-- {name}`PadicInt.tensorAdicCompletionEquiv` turns the tensor form back into the {lean}`p`-adic
completion form of the equivalence. -/
@[simp]
theorem tensorAdicCompletionEquiv_tateModuleδPadicEquiv (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (x : TateModule p M₃) :
    PadicInt.tensorAdicCompletionEquiv p M₁ (tateModuleδPadicEquiv p hfg hf hg hp x) =
      tateModuleδEquiv p hfg hf hg hp x :=
  (PadicInt.tensorAdicCompletionEquiv p M₁).apply_symm_apply _

/-- The inverse equivalence is {name}`PadicInt.tensorAdicCompletionEquiv` followed by the inverse of
{name}`TauCeti.tateModuleδEquiv`. -/
theorem tateModuleδPadicEquiv_symm_apply (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (t : ℤ_[p] ⊗[ℤ] M₁) :
    (tateModuleδPadicEquiv p hfg hf hg hp).symm t =
      (tateModuleδEquiv p hfg hf hg hp).symm (PadicInt.tensorAdicCompletionEquiv p M₁ t) := by
  rw [LinearEquiv.symm_apply_eq]
  apply (PadicInt.tensorAdicCompletionEquiv p M₁).injective
  simp

end PadicFinite

end TauCeti
