/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral level of the kernel modulo an ideal

For a CM field $`E` with Weil data $`W`, sign vectors $`s`, $`s'`, characters $`a`, $`b` of $`U(1)`
and a conjugation-free modulus $`\mathfrak{m}`, let $`\theta^{a,b}[\Psi, P]` be the kernel modulo
$`\mathfrak{m}` ({name}`TauCeti.WeilData.modKernel`), with $`\Psi` a function of residues modulo
$`\mathfrak{m} \hat{O}` on $`n' \times n`. For $`k \in K_0` write $`[k]` for its reduction modulo
$`\mathfrak{m} \hat{O}` ({name}`TauCeti.integralAdelicUnitaryReduction`).

Integral finite points act on the datum modulo $`\mathfrak{m}` through $`\Psi`: for $`k \in K_0(n)`,
$`k' \in K_0(n')`, the pair $`((1, k), (1, k'))` sends
$`v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac})` to $`a(\det k') b(\det k)^{-1}`
times $`v \otimes (\operatorname{lift} \Psi' \cdot \operatorname{vac})` with
$`\Psi'(x) = \Psi([k']^{-1} x [k])`. The pair $`x \mapsto k' x k^{-1}` is integral, so it preserves
the box above $`\mathfrak{m}`, commutes with reduction, and fixes the vacuum; no unramifiedness is
needed. Here $`x \mapsto [k']^{-1} x [k]` is the Kronecker matrix $`[k']^{-1} \otimes [k]^T`, as in
{name}`TauCeti.adelicUnitaryGroup.onHom`. Hence, by equivariance:

* $`\theta^{a,b}[\Psi, P](g (1, k), h) = \theta^{a,b}[b(\det k)^{-1} \Psi(\cdot [k]), P](g, h)` for
  $`k \in K_0(n)`;
* $`\theta^{a,b}[\Psi, P](g, h (1, k)) = \theta^{a,b}[a(\det k) \Psi([k]^{-1} \cdot), P](g, h)` for
  $`k \in K_0(n')`.

## Main results

* {forward}`TauCeti.WeilData.pairWeilRep_ofFinite_modDatum`: $`K_0` acts on the datum modulo
  $`\mathfrak{m}` through $`\Psi`.
* {forward}`TauCeti.WeilData.modKernel_mul_ofFinite_left`,
  {forward}`TauCeti.WeilData.modKernel_mul_ofFinite_right`: right translation by $`K_0` in either
  variable.

## Attribution

Adapted from the source's lemma on the pair Weil action on the datum modulo $`\mathfrak{m}` at
standard level, the source's left standard-level multiplication law for the kernel modulo
$`\mathfrak{m}` and the source's right standard-level multiplication law for the kernel modulo
$`\mathfrak{m}` in [grh/src/Lib/Weil/DualPair/KernelLaws.lean][KernelLaws] of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).

[KernelLaws]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/KernelLaws.lean
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

section Integral

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {𝔪 : Modulus E}

/-- For integral {lean}`k`, $`k'`, the inverse of $`x \mapsto k' x k^{-1}` is the integral matrix
whose reduction modulo $`\mathfrak{m} \hat{O}` is $`[k']^{-1} \otimes [k]^T`, that is
$`x \mapsto [k']^{-1} x [k]`. -/
private theorem adelicUnitaryGroup.exists_integralGL_eq_inv_finitePart_onHom
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n') :
    ∃ g : GL (n' × n) (integralAdeles (𝓞 E) E),
      integralGL E (n' × n) g =
        ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (onHom E s s' (ofFinite E s k, ofFinite E s' k')))⁻¹ :
            finiteAdelicUnitaryGroup E (n' × n)) ∧
      (g : Matrix _ _ _).map (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)) =
        (((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩)⁻¹ : GL n' _) :
          Matrix n' n' _) ⊗ₖ
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) : Matrix n n _)ᵀ := by
  obtain ⟨g, hg⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1
    (inv_mem (finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup (s := s) (s' := s') hk
      hk'))
  refine ⟨g, hg, Matrix.ext fun i j ↦ ?_⟩
  -- The entries of `g` are those of `k′⁻¹ ⊗ kᵀ`, the finite part of `onHom` at the inverse pair.
  have hgij : (g : Matrix _ _ (integralAdeles (𝓞 E) E)) i j =
      ⟨(((k'⁻¹ : finiteAdelicUnitaryGroup E n') : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) i.1 j.1,
        mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hk') _ _⟩ *
      ⟨((k : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) j.2 i.2,
        mem_integralAdelicUnitaryGroup_iff.1 hk _ _⟩ := by
    refine Subtype.ext ?_
    -- Move the inverse inside: `u⁻¹` is the finite part of `onHom` at `(k⁻¹, k′⁻¹)`.
    rw [← integralGL_apply, hg, ← map_inv, ← map_inv, Prod.inv_mk, ← map_inv, ← map_inv]
    simp only [coe_finitePart_onHom_ofFinite, inv_inv, kroneckerMap_apply, transpose_apply,
      MulMemClass.mk_mul_mk]
  rw [map_apply, hgij, map_mul, kronecker_apply, transpose_apply, ← map_inv,
    integralAdelicUnitaryReduction_apply_apply, integralAdelicUnitaryReduction_apply_apply]
  -- `↑(⟨k′, hk′⟩⁻¹) = k′⁻¹` inside the dependent residues.
  simp only [InvMemClass.coe_inv, coe_units_inv]

end Integral

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- *Integral finite points act on the datum modulo {lean}`𝔪` through {lean}`Ψ`*: for
$`k \in K_0(n)` and $`k' \in K_0(n')`,
$`\omega_{a,b}((1, k), (1, k'))(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}))` is
$`a(\det k') b(\det k)^{-1}` times
$`v \otimes (\operatorname{lift} \Psi' \cdot \operatorname{vac})`, with
$`\Psi'(x) = \Psi(([k']^{-1} \otimes [k]^T) x)`, that is $`\Psi([k']^{-1} x [k])`. -/
theorem pairWeilRep_ofFinite_modDatum {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ integralAdelicUnitaryGroup E n')
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ v) =
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) •
        W.modDatum (ε := pairSigns s' s) h𝔪 (fun r ↦ Ψ
          ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩)⁻¹ : GL n' _) :
            Matrix n' n' _) ⊗ₖ
            ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) :
              Matrix n n _)ᵀ *ᵥ r)) v := by
  set u := adelicUnitaryGroup.finitePart E (pairSigns s' s)
    (onHom E s s' (ofFinite E s k, ofFinite E s' k')) with hu_def
  set S := (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  obtain ⟨g, hg, hgbar⟩ :=
    adelicUnitaryGroup.exists_integralGL_eq_inv_finitePart_onHom (𝔪 := 𝔪) (s := s) (s' := s') hk hk'
  -- Integral matrices act on vectors through their entries.
  have hact (h : GL (n' × n) (integralAdeles (𝓞 E) E)) (y : n' × n → 𝔸ᶠ[E]) :
      integralGL E (n' × n) h • y =
        (h : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val.toRingHom *ᵥ y := by
    rw [Units.smul_def, coe_integralGL, Matrix.smul_eq_mulVec]
  have hsmul (y : n' × n → 𝔸ᶠ[E]) : u⁻¹ • y =
      (g : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val.toRingHom *ᵥ y := by
    rw [Subgroup.smul_def, ← hg, hact]
  -- `u` preserves the box above `𝔪`, by `indicator_integralBox_map_mulVec` at `g⁻¹`.
  have hbox (y : n' × n → 𝔸ᶠ[E]) :
      (integralBox (K := E) (ι := n' × n) S : Set (n' × n → 𝔸ᶠ[E])).indicator
        (fun _ ↦ (1 : ℂ)) (u • y) =
          (integralBox (K := E) (ι := n' × n) S : Set _).indicator (fun _ ↦ 1) y := by
    rw [← inv_inv u, Subgroup.smul_def, InvMemClass.coe_inv, ← hg, ← map_inv, hact]
    exact Matrix.GeneralLinearGroup.indicator_integralBox_map_mulVec g⁻¹ _ y
  -- `u` moves the lift of `Ψ` to the lift of `Ψ′`.
  have hlift (y : n' × n → 𝔸ᶠ[E]) : integralBoxResidueLift S 𝔪.finitePart Ψ (u⁻¹ • y) =
      integralBoxResidueLift S 𝔪.finitePart (fun r ↦ Ψ
          ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩)⁻¹ : GL n' _) :
            Matrix n' n' _) ⊗ₖ
            ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) :
              Matrix n n _)ᵀ *ᵥ r)) y := by
    rw [hsmul, integralBoxResidueLift_map_mulVec, hgbar]
  rw [modDatum_eq_realIntegrated, modDatum_eq_realIntegrated,
    pairWeilRep_ofFinite_realIntegrated, pairWeilRep_apply,
    W.dataWeilRep_schrodingerOp h₄ h₇ _
      (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ), map_smul, ← hu_def]
  -- The box indicator names the vacuum projection, and the lift of `Ψ` moves to that of `Ψ′`.
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  have hname {f₁ f₂ : (n' × n → 𝔸ᶠ[E]) → ℂ}
      (h₁ : f₁ ∈ LinearMap.range (W.schrodingerCombination S))
      (h₂ : f₂ ∈ LinearMap.range (W.schrodingerCombination S)) (h : f₁ = f₂) :
      W.schrodingerOp (pairSigns s' s) hc ⟨f₁, h₁⟩ = W.schrodingerOp (pairSigns s' s) hc ⟨f₂, h₂⟩ :=
    congrArg _ (Subtype.ext h)
  rw [hname _ (W.mem_range_schrodingerCombination hc (by
      simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S))
      (funext hbox), schrodingerOp_indicator, projOn_dataVacuum,
    ← ofFinite_finitePart_onHom_ofFinite,
    W.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇
      (finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hk hk'),
    hname _ (W.mem_range_schrodingerCombination hc
      (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot _)) (funext hlift)]

variable (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- *Right translation by $`K_0` in the first variable*: for $`k \in K_0(n)`,
$`\theta^{a,b}[\Psi, P](p \cdot ((1, k), 1)) = \theta^{a,b}[b(\det k)^{-1} \Psi', P](p)` with
$`\Psi'(x) = \Psi((1 \otimes [k]^T) x)`, that is $`\Psi(x [k])`. -/
theorem modKernel_mul_ofFinite_left {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * (ofFinite E s k, 1)) =
      W.modKernel a b h₄ h₇ θ h𝔪 ((b.val (det E s (ofFinite E s k)) : ℂ)⁻¹ • fun r ↦ Ψ
        (((1 : Matrix n' n' _) ⊗ₖ
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) : Matrix n n _)ᵀ) *ᵥ
            r)) P p := by
  rw [← map_one (ofFinite E s'), modKernel_mul,
    W.pairWeilRep_ofFinite_modDatum a b h₄ h₇ h𝔪 hk (one_mem _), pairTheta_smul,
    ← modKernel_apply, modKernel_smul_left, (Subgroup.mk_eq_one _).2 rfl,
    map_one (integralAdelicUnitaryReduction E n' 𝔪.finitePart), inv_one, pairCharacter_apply]
  -- The trivial factor contributes `a(det 1) = 1`, `b(det 1) = 1` and `[1] = 1`.
  simp only [map_one, Units.val_one, one_mul, Units.val_inv_eq_inv_val]

/-- *Right translation by $`K_0` in the second variable*: for $`k \in K_0(n')`,
$`\theta^{a,b}[\Psi, P](p \cdot (1, (1, k))) = \theta^{a,b}[a(\det k) \Psi', P](p)` with
$`\Psi'(x) = \Psi(([k]^{-1} \otimes 1) x)`, that is $`\Psi([k]^{-1} x)`. -/
theorem modKernel_mul_ofFinite_right {k : finiteAdelicUnitaryGroup E n'}
    (hk : k ∈ integralAdelicUnitaryGroup E n')
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * (1, ofFinite E s' k)) =
      W.modKernel a b h₄ h₇ θ h𝔪 ((a.val (det E s' (ofFinite E s' k)) : ℂ) • fun r ↦ Ψ
        ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k, hk⟩)⁻¹ : GL n' _) :
          Matrix n' n' _) ⊗ₖ (1 : Matrix n n _) *ᵥ r)) P p := by
  rw [← map_one (ofFinite E s), modKernel_mul,
    W.pairWeilRep_ofFinite_modDatum a b h₄ h₇ h𝔪 (one_mem _) hk, pairTheta_smul,
    ← modKernel_apply, modKernel_smul_left, (Subgroup.mk_eq_one _).2 rfl,
    map_one (integralAdelicUnitaryReduction E n 𝔪.finitePart), pairCharacter_apply]
  -- The trivial factor contributes `a(det 1) = 1`, `b(det 1) = 1` and `[1] = 1`.
  simp only [map_one, Units.val_one, inv_one, mul_one, transpose_one]

end WeilData

end TauCeti
