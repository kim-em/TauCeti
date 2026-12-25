/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Basic
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeMul
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Lehner anti-involution of the $`\Gamma_1(N)` Hecke pair

The anti-involution $`\iota(g) = w \cdot g^T \cdot w^{-1}` with $`w = \operatorname{diag}(1, N)`,
which acts on entries by
$`\begin{pmatrix} a & b \\ N c & e \end{pmatrix} \mapsto \begin{pmatrix} a & c \\ N b & e \end{pmatrix}`,
preserves the image of $`\Gamma_0(N)` and the monoid $`\Delta_0(N)`
({name}`HeckeRing.GL2.atkinLehnerAntiInvolution`). It leaves both diagonal entries untouched, so it
also preserves the image of $`\Gamma_1(N)`, cut out inside $`\Gamma_0(N)` by the lower-right entry
being $`1` modulo $`N`. This file restricts it to an anti-involution of the $`\Gamma_1(N)` Hecke
pair $`(\Delta_0(N), \Gamma_1(N))` and proves that it fixes every double coset, so that Shimura's
commutativity criterion (Proposition 3.8) applies at level $`\Gamma_1(N)`, diamonds included.

At level $`\Gamma_0(N)` every double coset is already fixed
({name}`HeckeRing.GL2.atkinLehnerAntiInvolution_bar_mem_doubleCoset`). Inside a $`\Gamma_0(N)`
double coset, the $`\Gamma_1(N)` double coset of a primitive element is detected by its upper-left
entry modulo $`N`, which $`\iota` does not change. Concretely, for $`x \in \Delta_0(N)` primitive of
determinant $`m` with upper-left entry $`a`, choose $`\sigma \in \Gamma_0(N)` with upper-left entry
$`a^{-1}` modulo $`N`. Then $`\sigma x` and $`\sigma \iota(x)` both lie in
$`\Gamma_0(N) \cdot \operatorname{diag}(1, m) \cdot \Gamma_0(N)` with upper-left entry $`1` modulo
$`N`, hence in $`\Gamma_1(N) \cdot \operatorname{diag}(1, m) \cdot \Gamma_1(N)`
({name}`HeckeRing.GL2.mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0`). As $`\sigma` normalizes
$`\Gamma_1(N)`, this puts $`\iota(x)` in the $`\Gamma_1(N)` double coset of $`x`. A general element
of $`\Delta_0(N)` is a scalar multiple of a primitive one, and $`\iota` fixes scalars
({name}`HeckeRing.GL2.bar_mem_doubleCoset_of_forall_primitive`).

Since $`g \mapsto \iota(g^{-1})` is an automorphism of $`\operatorname{GL}_2(\mathbb{Q})` preserving
$`\Gamma_1(N)`, the symmetry of Shimura's multiplicity also holds at inverted arguments, which is
the form in which it arises for Hecke operators acting on the left, through right-coset
representatives.

## Main definitions

* {forward}`HeckeRing.GL2.atkinLehnerAntiInvolutionGamma1`: the anti-involution of the
  $`\Gamma_1(N)` Hecke pair.
* {forward}`HeckeRing.GL2.commSemiringHeckeRingGamma1`: the commutative-semiring structure on the
  Hecke ring $`R(\Gamma_1(N), \Delta_0(N))`.

## Main results

* {forward}`HeckeRing.GL2.atkinLehnerAntiInvolutionGamma1_bar_mem_doubleCoset`: the anti-involution
  fixes the $`\Gamma_1(N)` double coset of every element of $`\Delta_0(N)`.
* {forward}`HeckeRing.GL2.atkinLehnerAntiInvolutionGamma1_onHeckeCoset_eq_self`: equivalently, it
  acts trivially on $`\Gamma_1(N) \backslash \Delta_0(N) / \Gamma_1(N)`.
* {forward}`HeckeRing.GL2.atkinLehnerAutomorphism_map_Gamma1`: the automorphism
  $`g \mapsto \iota(g^{-1})` preserves the image of $`\Gamma_1(N)`.
* {forward}`HeckeRing.GL2.multiplicity_inv_comm_Gamma1`: Shimura's multiplicity at level
  $`\Gamma_1(N)` is symmetric at inverted arguments from $`\Delta_0(N)`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Proposition 3.8, and §3.3 for the double cosets of $`\Gamma_1(N)` inside those of
  $`\Gamma_0(N)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup DoubleCoset HeckeRing.GLn

open scoped MatrixGroups HeckeCosetModule

namespace HeckeRing.GL2

variable (N : ℕ) [NeZero N]

/-- $`\iota` preserves the image of $`\Gamma_1(N)`: the image of a $`\Gamma_1(N)` matrix lies in
$`\Gamma_0(N)`, and its lower-right entry is that of the original matrix. -/
private lemma atkinLehnerAntiInvolution_bar_mem_Gamma1 {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N)
    (h : x ∈ (Gamma1 N).map (mapGL ℚ)) :
    (atkinLehnerAntiInvolution N).bar x hx ∈ (Gamma1 N).map (mapGL ℚ) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨τ, hτ, hτeq⟩ := (atkinLehnerAntiInvolution N).bar_mem_H hx
    (Subgroup.mem_map_of_mem _ (Gamma1_le_Gamma0 N hγ))
  obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.mp (Gamma1_le_Gamma0 N hγ)
  have hmat : (τ : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, c; (N : ℤ) * γ 0 1, γ 1 1] :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) <|
      (coe_mapGL_int τ).symm.trans <| (congrArg Units.val hτeq).trans <|
        atkinLehnerAntiInvolution_bar_val N hx _ (coe_mapGL_int γ) c hc
  refine ⟨τ, mem_Gamma1_iff.mpr ⟨hτ, ?_⟩, hτeq⟩
  rw [hmat]
  simpa using (mem_Gamma1_iff.mp hγ).2

/-- The ambient Atkin–Lehner anti-involution $`\iota`, as a homomorphism to the opposite group. It
is written as $`g \mapsto \psi(g)^{-1}` through the automorphism $`\psi(g) = \iota(g^{-1})` of
{name}`HeckeRing.GL2.atkinLehnerAutomorphism`. -/
private noncomputable def atkinLehnerOpHom : GL (Fin 2) ℚ →* (GL (Fin 2) ℚ)ᵐᵒᵖ where
  toFun g := MulOpposite.op (atkinLehnerAutomorphism N g)⁻¹
  map_one' := by simp
  map_mul' a b := by simp

/-- On $`\Delta_0(N)` the ambient map is the anti-involution of the $`\Gamma_0(N)` Hecke pair. -/
private lemma atkinLehnerOpHom_unop {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) :
    (atkinLehnerOpHom N x).unop = (atkinLehnerAntiInvolution N).bar x hx := by
  rw [← atkinLehnerAutomorphism_inv_apply N hx, map_inv]
  simp only [atkinLehnerOpHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op]

/-- *The Atkin–Lehner anti-involution of the $`\Gamma_1(N)` Hecke pair*:
$`g \mapsto w \cdot g^T \cdot w^{-1}` with $`w = \operatorname{diag}(1, N)`, the map of
{name}`HeckeRing.GL2.atkinLehnerAntiInvolution`, which also preserves the image of $`\Gamma_1(N)`.
-/
noncomputable def atkinLehnerAntiInvolutionGamma1 :
    HeckeAntiInvolution (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) :=
  HeckeAntiInvolution.ofAmbient (atkinLehnerOpHom N)
    (fun g ↦ by simp [atkinLehnerOpHom])
    (fun g hg ↦ by
      have hgΔ := IsHeckeTriple.mem_of_mem_left (Δ := Delta0 N) ((Gamma1 N).map (mapGL ℚ)) hg
      rw [atkinLehnerOpHom_unop N hgΔ]
      exact atkinLehnerAntiInvolution_bar_mem_Gamma1 N hgΔ hg)
    (fun g hg ↦ by
      rw [atkinLehnerOpHom_unop N hg]
      exact (atkinLehnerAntiInvolution N).bar_mem_Δ g hg)

/-- The anti-involutions of the $`\Gamma_1(N)` and $`\Gamma_0(N)` Hecke pairs agree on
$`\Delta_0(N)`. -/
lemma atkinLehnerAntiInvolutionGamma1_bar_eq {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) :
    (atkinLehnerAntiInvolutionGamma1 N).bar x hx = (atkinLehnerAntiInvolution N).bar x hx :=
  (HeckeAntiInvolution.ofAmbient_bar _ _ _ _ x hx).trans (atkinLehnerOpHom_unop N hx)

/-- The anti-involution acts by conjugating the transpose by $`w = \operatorname{diag}(1, N)`. -/
@[simp] lemma atkinLehnerAntiInvolutionGamma1_bar {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) :
    (atkinLehnerAntiInvolutionGamma1 N).bar x hx =
      natDiagGL 2 ![1, N] * (GeneralLinearGroup.transposeMulEquiv (Fin 2) x).unop *
        (natDiagGL 2 ![1, N])⁻¹ := by
  rw [atkinLehnerAntiInvolutionGamma1_bar_eq, atkinLehnerAntiInvolution_bar]

/-- *The anti-involution fixes the $`\Gamma_1(N)` double coset of a primitive element of
$`\Delta_0(N)`.* A matrix $`\sigma \in \Gamma_0(N)` correcting the upper-left entry to $`1` modulo
{lean}`N` carries {lean}`x` and its image into the same $`\Gamma_1(N)` double coset of
$`\operatorname{diag}(1, m)`, and it normalizes $`\Gamma_1(N)`. -/
private lemma atkinLehnerAntiInvolutionGamma1_bar_mem_doubleCoset_of_primitive
    (x : GL (Fin 2) ℚ) (hx : x ∈ Delta0 N) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : (x : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ A 0 0 ∧ (p : ℤ) ∣ A 0 1 ∧ (p : ℤ) ∣ A 1 0 ∧
      (p : ℤ) ∣ A 1 1)) :
    (atkinLehnerAntiInvolutionGamma1 N).bar x hx ∈
      doubleCoset x ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
  rw [atkinLehnerAntiInvolutionGamma1_bar_eq]
  obtain ⟨A₀, hA₀, hxdet, ⟨c, hc⟩, hAunit⟩ := (mem_Delta0_iff N).mp hx
  obtain rfl : A = A₀ := Matrix.map_injective Int.cast_injective (hA.symm.trans hA₀)
  have hAco : Int.gcd (A 0 0) N = 1 := Int.isUnit_intCast_iff_gcd_eq_one.mp hAunit
  have hA_det_pos : 0 < A.det := by
    rw [← Int.cast_pos (R := ℚ), Int.cast_det, ← hA]
    exact hxdet
  obtain ⟨m, hm⟩ : ∃ m : ℕ, A.det = (m : ℤ) :=
    ⟨A.det.natAbs, (Int.natAbs_of_nonneg hA_det_pos.le).symm⟩
  have hdet_m : (x : Matrix (Fin 2) (Fin 2) ℚ).det = (m : ℚ) := by
    rw [hA, ← Int.cast_det A, hm]
    norm_cast
  -- `x` and its image lie in the `Γ₀(N)` double coset of `diag(1, m)`
  have hx₀ := mem_doubleCoset_natDiagGL_of_primitive N m x A hA ⟨c, hc⟩ hAco hdet_m hprim
  have hbar₀ : (atkinLehnerAntiInvolution N).bar x hx ∈ doubleCoset (natDiagGL 2 ![1, m])
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
    rw [← doubleCoset_eq_of_mem hx₀]
    exact atkinLehnerAntiInvolution_bar_mem_doubleCoset N x hx
  -- `σ ∈ Γ₀(N)` with upper-left entry inverse to that of `x` modulo `N`
  obtain ⟨σ, hσlabel⟩ := Gamma0Map_toHomUnits_surjective (N := N) hAunit.unit
  have hσ11 : (((σ : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) = A 0 0 := by
    simpa [Gamma0Map_apply] using congrArg Units.val hσlabel
  have hσ00 : (((σ : SL(2, ℤ)) 0 0 : ℤ) : ZMod N) * (A 0 0 : ZMod N) = 1 := by
    rw [← hσ11]
    exact intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 σ.property
  have hσ₀ : mapGL ℚ (σ : SL(2, ℤ)) ∈ (Gamma0 N).map (mapGL ℚ) :=
    Subgroup.mem_map_of_mem _ σ.property
  -- left multiplication by `σ` lands both in the `Γ₁(N)` double coset of `diag(1, m)`
  have hσx := mapGL_mul_mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0 hσ₀ hσ00 hA rfl
    ⟨c, hc⟩ hx₀
  have hσbar := mapGL_mul_mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0 hσ₀ hσ00
    (atkinLehnerAntiInvolution_bar_val N hx A hA c hc) (by simp) ⟨A 0 1, by simp⟩ hbar₀
  rw [← doubleCoset_eq_of_mem hσx] at hσbar
  -- cancel `σ`, which normalizes `Γ₁(N)`
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, heq⟩ := mem_doubleCoset.mp hσbar
  have hnorm := Subgroup.inv_mem _ (mapGL_mem_normalizer_Gamma1_map ℚ σ)
  refine mem_doubleCoset.mpr ⟨(mapGL ℚ (σ : SL(2, ℤ)))⁻¹ * γ₁ * mapGL ℚ (σ : SL(2, ℤ)), ?_,
    γ₂, hγ₂, ?_⟩
  · simpa using (Subgroup.mem_normalizer_iff.mp hnorm γ₁).mp hγ₁
  · calc (atkinLehnerAntiInvolution N).bar x hx
        = (mapGL ℚ (σ : SL(2, ℤ)))⁻¹ *
            (mapGL ℚ (σ : SL(2, ℤ)) * (atkinLehnerAntiInvolution N).bar x hx) := by group
      _ = _ := by rw [heq]; group

/-- *The Atkin–Lehner anti-involution fixes every $`\Gamma_1(N)` double coset in $`\Delta_0(N)`.* It
fixes the scalars, as at level $`\Gamma_0(N)`, so
{name}`HeckeRing.GL2.bar_mem_doubleCoset_of_forall_primitive` reduces to a primitive witness. -/
theorem atkinLehnerAntiInvolutionGamma1_bar_mem_doubleCoset (x : GL (Fin 2) ℚ)
    (hx : x ∈ Delta0 N) : (atkinLehnerAntiInvolutionGamma1 N).bar x hx ∈
      doubleCoset x ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) :=
  bar_mem_doubleCoset_of_forall_primitive N (atkinLehnerAntiInvolutionGamma1 N)
    (fun _ hd hs ↦ by
      rw [atkinLehnerAntiInvolutionGamma1_bar_eq]
      exact atkinLehnerAntiInvolution_bar_natDiagGL_const N hd hs)
    (atkinLehnerAntiInvolutionGamma1_bar_mem_doubleCoset_of_primitive N) x hx

/-- *The Atkin–Lehner anti-involution acts trivially on
$`\Gamma_1(N) \backslash \Delta_0(N) / \Gamma_1(N)`.* -/
@[simp] lemma atkinLehnerAntiInvolutionGamma1_onHeckeCoset_eq_self
    (D : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))) :
    (atkinLehnerAntiInvolutionGamma1 N).onHeckeCoset D = D := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [(atkinLehnerAntiInvolutionGamma1 N).onHeckeCoset_mk]
    exact HeckeCoset.mk_eq_mk_of_mem
      (atkinLehnerAntiInvolutionGamma1_bar_mem_doubleCoset N (g : GL (Fin 2) ℚ) g.property)

/-- *Shimura's Proposition 3.8 for $`\Gamma_1(N)`*: the Hecke ring $`R(\Gamma_1(N), \Delta_0(N))`
over any commutative semiring is commutative. It contains the diamond operators as well as the Hecke
operators $`T(1, n)`. Not an instance, since the anti-involution is data, as for
{name}`HeckeRing.GL2.commSemiringHeckeRingGamma0`. -/
@[instance_reducible]
noncomputable def commSemiringHeckeRingGamma1 (R : Type*) [CommSemiring R] :
    CommSemiring (𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R) :=
  HeckeCosetModule.commSemiringOfAntiInvolution R (atkinLehnerAntiInvolutionGamma1 N)
    (atkinLehnerAntiInvolutionGamma1_onHeckeCoset_eq_self N)

/-- The ambient automorphism $`g \mapsto \iota(g^{-1})` preserves the image of $`\Gamma_1(N)`. -/
@[simp] theorem atkinLehnerAutomorphism_map_Gamma1 :
    ((Gamma1 N).map (mapGL ℚ)).map (atkinLehnerAutomorphism N :
        GL (Fin 2) ℚ →* GL (Fin 2) ℚ) = (Gamma1 N).map (mapGL ℚ) := by
  have hmem {y : GL (Fin 2) ℚ} (hy : y ∈ (Gamma1 N).map (mapGL ℚ)) :
      atkinLehnerAutomorphism N y ∈ (Gamma1 N).map (mapGL ℚ) := by
    have hy' := inv_mem hy
    have hyΔ : y⁻¹ ∈ Delta0 N := IsHeckeTriple.mem_of_mem_left (Δ := Delta0 N)
      ((Gamma1 N).map (mapGL ℚ)) hy'
    rw [← inv_inv y, atkinLehnerAutomorphism_inv_apply N hyΔ,
      ← atkinLehnerAntiInvolutionGamma1_bar_eq]
    exact (atkinLehnerAntiInvolutionGamma1 N).bar_mem_H hyΔ hy'
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hmem hy, fun hx ↦ ?_⟩
  exact ⟨atkinLehnerAutomorphism N x, hmem hx, atkinLehnerAutomorphism_involutive N x⟩

/-- *Shimura's multiplicity at level $`\Gamma_1(N)` is symmetric at inverted arguments.* For
$`\delta_1, \delta_2, d \in \Delta_0(N)`,
$`m(\delta_2^{-1}, \delta_1^{-1}; d^{-1}) = m(\delta_1^{-1}, \delta_2^{-1}; d^{-1})`. These are the
coefficients of the composite of two Hecke operators acting through right-coset representatives. The
automorphism $`g \mapsto \iota(g^{-1})` carries them to multiplicities at
$`\iota(\delta_2), \iota(\delta_1), \iota(d) \in \Delta_0(N)`, where
{name}`HeckeAntiInvolution.multiplicity_comm` applies. -/
theorem multiplicity_inv_comm_Gamma1 {δ₁ δ₂ d : GL (Fin 2) ℚ} (h₁ : δ₁ ∈ Delta0 N)
    (h₂ : δ₂ ∈ Delta0 N) (hd : d ∈ Delta0 N) :
    multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) δ₂⁻¹ δ₁⁻¹ d⁻¹ =
      multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) δ₁⁻¹ δ₂⁻¹ d⁻¹ := by
  set ι := atkinLehnerAntiInvolutionGamma1 N
  have key (a b : GL (Fin 2) ℚ) (ha : a ∈ Delta0 N) (hb : b ∈ Delta0 N) :
      multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
          ((Gamma1 N).map (mapGL ℚ)) a⁻¹ b⁻¹ d⁻¹ =
        multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
          ((Gamma1 N).map (mapGL ℚ)) (ι.bar a ha) (ι.bar b hb) (ι.bar d hd) := by
    rw [← multiplicity_map_equiv (atkinLehnerAutomorphism N), atkinLehnerAutomorphism_map_Gamma1,
      atkinLehnerAutomorphism_inv_apply N ha, atkinLehnerAutomorphism_inv_apply N hb,
      atkinLehnerAutomorphism_inv_apply N hd, ← atkinLehnerAntiInvolutionGamma1_bar_eq,
      ← atkinLehnerAntiInvolutionGamma1_bar_eq, ← atkinLehnerAntiInvolutionGamma1_bar_eq]
  rw [key δ₂ δ₁ h₂ h₁, key δ₁ δ₂ h₁ h₂]
  exact ι.multiplicity_comm (atkinLehnerAntiInvolutionGamma1_onHeckeCoset_eq_self N)
    ⟨_, ι.bar_mem_Δ δ₂ h₂⟩ ⟨_, ι.bar_mem_Δ δ₁ h₁⟩ ⟨_, ι.bar_mem_Δ d hd⟩

end HeckeRing.GL2
