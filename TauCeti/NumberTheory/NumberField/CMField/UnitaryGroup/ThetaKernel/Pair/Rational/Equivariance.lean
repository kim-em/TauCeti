/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
import TauCeti.LinearAlgebra.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational equivariance of the kernel modulo an ideal

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`W`, $`S`, $`T` hermitian spaces with
adelic frames of signs $`s`, $`s'`, $`a`, $`b` automorphic characters of $`U(1)` of weights $`e`,
$`e'` (on norm-one ideles with trivial finite part they are the weight characters of $`e`, $`e'`),
and $`\theta` a bounded form on the space of data invariant under the rational vectors of
$`\operatorname{Hom}(S, T)`. Write $`\theta^{a,b}[\Psi, P]` for the kernel modulo $`\mathfrak{m}`
({name}`TauCeti.WeilData.modKernel`).

Moving the finite parts of finite points by rational points $`\gamma \in \Gamma_S`,
$`\gamma' \in \Gamma_T` is absorbed by the invariance of $`\theta`, up to the real points
$`(\gamma_{\infty}^{-1}, \gamma'^{-1}_{\infty})`; these act on the Fock vector alone, by the real
Weil action $`\omega_{\infty}` of weights $`e`, $`e'`:

$`\theta^{a,b}[\Psi, P]((1, \gamma_f k), (1, \gamma'_f k')) = \theta_{a,b}(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); (1, k), (1, k'))`
with $`v = \omega_{\infty}(\gamma_{\infty}^{-1}, \gamma'^{-1}_{\infty}) v_P`.

If the signs of $`S` and $`T` are all one sign $`\varepsilon`, then
$`\omega_{\infty}(\gamma_{\infty}^{-1}, \gamma'^{-1}_{\infty}) v_P` is $`c \cdot v_{P'}` with
$`c = \prod_{\tau} \det \tau(\gamma'^{-1})^{e(\tau)} \cdot \det \tau(\gamma^{-1})^{-e'(\tau)}`. Here
$`\tau` runs over the components at the infinite places read through $`\Phi`
({name}`TauCeti.fockUnitaryAt`), and $`P'` is $`P` with the variables $`x_{\tau}` (an $`n' \times n`
matrix at each infinite place) replaced by $`\tau(\gamma'^{-1})^T x_{\tau} \tau(\gamma)^T`
({forward}`TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`).
As $`\det \tau(\gamma'^{-1})^{e(\tau)} = (\det \tau(\gamma'))^{-e(\tau)}` and
$`\det \tau(\gamma^{-1})^{-e'(\tau)} = (\det \tau(\gamma))^{e'(\tau)}`, the scalar is
$`\prod_{\tau} (\det \tau(\gamma'))^{-e(\tau)} (\det \tau(\gamma))^{e'(\tau)}`. For a general frame
$`\tau(\gamma)` is the component of the adelic point $`\gamma`, that is, the rational element
conjugated by the frame; identifying $`\det \tau(\gamma)` with $`\Phi_w(\det \gamma)` for a rational
point is not proved here.

## Main results

* {forward}`TauCeti.WeilData.pairWeilRep_ofInfinite_modDatum`: real points act on the datum modulo
  $`\mathfrak{m}` through its Fock vector.
* {forward}`TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints`: the law
  above.
* {forward}`TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`:
  for signs all equal to one sign, rational points act on the polynomial by a two-sided substitution
  and a determinant scalar.

## Attribution

Adapted from the source's lemma on the kernel of the standard spaces in
[grh/src/New/UpperBound/Kernels/DefiniteKernelSize.lean][DefiniteKernelSize] of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the spaces are the standard definite spaces; here they are any
framed hermitian spaces, the form $`\theta` is any bounded form invariant under the rational
vectors, and the general law is stated before specialising to definite signs.

[DefiniteKernelSize]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/DefiniteKernelSize.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {a b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {e e' : InfinitePlace E → ℤ}

/-- *Real points act on the datum modulo {lean}`𝔪` through its Fock vector*: if {lean}`a`, {lean}`b`
have weights {lean}`e`, $`e'`, then
$`\omega_{a,b}((x, 1), (y, 1))(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac})) = (\omega_{\infty}(x, y) v) \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac})`.
-/
theorem pairWeilRep_ofInfinite_modDatum
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofInfinite E s x, ofInfinite E s' y)
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ v) =
      W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (realPairWeil Φ s s' e e' (x, y) v) := by
  rw [modDatum_def, modDatum_def, W.pairWeilRep_ofInfinite_realIntegrated a b h₄ h₇ ha hb]

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}

/-- *Rational equivariance of the kernel modulo {lean}`𝔪`*: for a bounded form {lean}`θ` invariant
under the rational vectors of $`\operatorname{Hom}(S, T)`, characters {lean}`a`, {lean}`b` of
weights {lean}`e`, $`e'`, rational points $`\gamma \in \Gamma_S`, $`\gamma' \in \Gamma_T` and finite
points {lean}`k`, $`k'`,
$`\theta^{a,b}[\Psi, P]((1, \gamma_f k), (1, \gamma'_f k')) = \theta_{a,b}(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); (1, k), (1, k'))`
with $`v = \omega_{\infty}(\gamma_{\infty}^{-1}, \gamma'^{-1}_{\infty}) v_P`. -/
theorem modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (ofFinite E s (adelicUnitaryGroup.finitePart E s γ * k),
        ofFinite E s' (adelicUnitaryGroup.finitePart E s' γ' * k')) =
      W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ
          (realPairWeil Φ s s' e e' ((infinitePart E s γ)⁻¹, (infinitePart E s' γ')⁻¹)
            (Fock.polyVector _ P)))
        (ofFinite E s k, ofFinite E s' k') := by
  -- `γ`, `γ′` are absorbed by `θ`; the real points left over act on the Fock vector alone.
  rw [modKernel_apply, pairTheta_apply, pairTheta_apply, ofFinite_finitePart_mul,
    ofFinite_finitePart_mul, mul_assoc γ, mul_assoc γ',
    W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ hγ hγ',
    ← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp, W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb]

/-- *Rational equivariance of definite kernels modulo {lean}`𝔪`*: if moreover all the signs of
{lean}`S` and {lean}`T` are one sign {lean}`ε`, then
$`\theta^{a,b}[\Psi, P]((1, \gamma_f k), (1, \gamma'_f k')) = c \cdot \theta^{a,b}[\Psi, P']((1, k), (1, k'))`
with $`c = \prod_{\tau} \det \tau(\gamma'^{-1})^{e(\tau)} \cdot \det \tau(\gamma^{-1})^{-e'(\tau)}`,
where $`\tau` reads the components through {lean}`Φ` and $`P'` is {lean}`P` with $`x_{\tau}`
replaced by $`\tau(\gamma'^{-1})^T x_{\tau} \tau(\gamma)^T`. -/
theorem modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    {ε : ℤˣ} (hs : ∀ i, s i = ε) (hs' : ∀ i, s' i = ε)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (ofFinite E s (adelicUnitaryGroup.finitePart E s γ * k),
        ofFinite E s' (adelicUnitaryGroup.finitePart E s' γ' * k')) =
      (∏ w, ((fockUnitaryAt Φ w s' (infinitePart E s' γ')⁻¹ : GL n' ℂ) : Matrix n' n' ℂ).det ^ e w *
        ((fockUnitaryAt Φ w s (infinitePart E s γ)⁻¹ : GL n ℂ) : Matrix n n ℂ).det ^ (-e' w)) *
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ (MvPolynomial.linearSubst
          (Matrix.of fun c d : InfinitePlace E × n' × n ↦
            if c.1 = d.1 then
              ((fockUnitaryAt Φ c.1 s' (infinitePart E s' γ')⁻¹ : GL n' ℂ) :
                Matrix n' n' ℂ) d.2.1 c.2.1 *
              (((fockUnitaryAt Φ c.1 s (infinitePart E s γ)⁻¹ : GL n ℂ)⁻¹ : GL n ℂ) :
                Matrix n n ℂ) c.2.2 d.2.2
            else 0) P)
        (ofFinite E s k, ofFinite E s' k') := by
  -- No component mixes the signs, so `ω_∞` substitutes in `P`.
  rw [W.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints h𝔪 hθ ha hb Ψ P hγ hγ',
    realPairWeil_polyVector_of_signBlocks Φ s s' e e' _ _
      (fun _ i j h ↦ absurd ((hs i).trans (hs j).symm) h)
      (fun _ i j h ↦ absurd ((hs' i).trans (hs' j).symm) h),
    modDatum_smul_right, pairTheta_smul, modKernel_apply]
  congr 1
  · -- Only the block of the sign `ε` is nonempty, and it is the whole matrix.
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Fintype.prod_eq_single ε fun σ hσ ↦ by
      simp only [det_toSquareBlock_of_forall_eq _ hs, det_toSquareBlock_of_forall_eq _ hs', hσ,
        ↓reduceIte, _root_.one_zpow, one_mul]]
    simp only [det_toSquareBlock_of_forall_eq _ hs, det_toSquareBlock_of_forall_eq _ hs',
      ↓reduceIte, (Fintype.card_eq_zero_iff (α := {i // s i = -ε})).2
        ⟨fun i ↦ units_ne_neg_self ε ((hs i).symm.trans i.property)⟩,
      (Fintype.card_eq_zero_iff (α := {i // s' i = -ε})).2
        ⟨fun i ↦ units_ne_neg_self ε ((hs' i).symm.trans i.property)⟩,
      Nat.cast_zero, sub_zero, zero_sub]
  · simp [hs, hs']

end WeilData

end TauCeti
