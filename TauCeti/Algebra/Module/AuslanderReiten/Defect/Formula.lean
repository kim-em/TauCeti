/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SnakeLemma
public import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
public import TauCeti.Algebra.Module.AuslanderReiten.Defect.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.Morphism
public import TauCeti.Algebra.Module.LinearMap.Defs
public import TauCeti.Algebra.Module.Injective.Hom
public import TauCeti.LinearAlgebra.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Auslander's defect formula

Let $`A` be an algebra over a commutative ring $`k`, let $`E` be an injective $`k`-module, and write
$`D = \operatorname{Hom}_k(-, E)`. For an exact sequence $`\delta : 0 \to M_1 \to M_2 \to M_3 \to 0`
of $`A`-modules, with maps $`\varphi : M_1 \to M_2` and $`\psi : M_2 \to M_3`, the *contravariant
defect* at $`X` and the *covariant defect* at $`Y` are the cokernels

* $`\delta^*(X) = \operatorname{coker}(\operatorname{Hom}_A(X, \psi) : \operatorname{Hom}_A(X, M_2) \to \operatorname{Hom}_A(X, M_3))`,
* $`\delta_*(Y) = \operatorname{coker}(\operatorname{Hom}_A(\varphi, Y) : \operatorname{Hom}_A(M_2, Y) \to \operatorname{Hom}_A(M_1, Y))`.

*Auslander's defect formula* says that for a module $`X` with a projective presentation
$`P_1 \to P_0 \to X \to 0` by finitely generated projectives,
$`D \delta^*(X) \cong \delta_*(D \operatorname{Tr} X)`, where $`\operatorname{Tr} X` is the
transpose of the presentation.

We follow Krause's short proof. For a module $`N`, let $`H(N)` be the cokernel of
$`\operatorname{Hom}_A(P_0, N) \to \operatorname{Hom}_A(P_1, N)`. The presentation gives exact rows
$`0 \to \operatorname{Hom}_A(X, N) \to \operatorname{Hom}_A(P_0, N) \to \operatorname{Hom}_A(P_1, N) \to H(N) \to 0`,
and $`\delta` gives left exact columns, right exact at $`P_0` since $`P_0` is projective. The snake
lemma identifies $`\delta^*(X)` with the kernel of $`H(\varphi) : H(M_1) \to H(M_2)`
({name}`LinearMap.homCokernelMap`); only projectivity of $`P_0` is used here. As $`E` is injective,
$`D` turns this kernel into the cokernel of $`D H(\varphi)`
({name}`LinearMap.cokernelEquivDualKer`). Finally
$`D H(N) \cong \operatorname{Hom}_A(N, D \operatorname{Tr} X)` naturally in $`N`
({name}`LinearMap.auslanderReitenHomCokernelDualEquiv`), so the cokernel of $`D H(\varphi)` is
$`\delta_*(D \operatorname{Tr} X)`.

No finiteness of $`k` or $`A`, and no minimality of the presentation, is needed. The snake lemma is
Mathlib's {name}`SnakeLemma.δ'`, in its module form.

The formula is natural in the exact sequence. A morphism $`(a_1, a_2, a_3)` of exact sequences
induces $`\delta^*(X) \to \delta'^*(X)` (postcomposition with $`a_3`) and
$`\delta'_*(Y) \to \delta_*(Y)` (precomposition with $`a_1`), and the defect formula carries the
dual of the first to the second. Each step of the proof is natural: the snake map, because a lift
for $`\delta` composed with $`a_2` and $`a_1` is a lift for $`\delta'`, and
$`D H(N) \cong \operatorname{Hom}_A(N, D \operatorname{Tr} X)`, by
{name}`LinearMap.auslanderReitenHomCokernelDualEquiv_map`.

The formula is also natural in the presented module. A map $`t : X \to X'` lifted to the
presentations by $`(t_0, t_1)` induces $`\delta^*(X') \to \delta^*(X)` (precomposition with $`t`)
and $`\delta_*(D \operatorname{Tr} X) \to \delta_*(D \operatorname{Tr} X')` (postcomposition with
$`D \operatorname{Tr}(t)`), and the defect formula carries the dual of the first to the second: the
snake map is natural because lifts for $`X'` composed with $`(t_0, t_1)` are lifts for $`X`, and
$`D H(N) \cong \operatorname{Hom}_A(N, D \operatorname{Tr} X)` is natural in the presentation.

The defects and the maps between them are defined in
{module}`TauCeti.Algebra.Module.AuslanderReiten.Defect.Basic`.

## Main definitions

* {forward}`Function.Exact.contravariantDefectEquivKer`: $`\delta^*(X) \cong \ker H(\varphi)`, from
  the snake lemma.
* {forward}`Function.Exact.dualContravariantDefectEquivCovariantDefect`: *Auslander's defect
  formula* $`D \delta^*(X) \cong \delta_*(D \operatorname{Tr} X)`.
* {forward}`Function.Exact.contravariantDefectEquivKer_mk`: the snake map on representatives.
* {forward}`Function.Exact.dualContravariantDefectEquivCovariantDefect_naturality`: naturality of
  the defect formula in the exact sequence.
* {forward}`Function.Exact.dualContravariantDefectEquivCovariantDefect_comap`: naturality of the
  defect formula in the presented module, from
  {forward}`Function.Exact.contravariantDefectEquivKer_comap` and
  {name}`LinearMap.auslanderReitenHomCokernelDualEquiv_comap`.

## References

* H. Krause, _A short proof for Auslander's defect formula_, Linear Algebra Appl. *365* (2003),
  267–270.
* M. Auslander, _Functors and morphisms determined by objects_, in: Representation Theory of
  Algebras (Philadelphia, 1976), Marcel Dekker (1978), 1–244, Theorem III.4.1.
-/

public section

universe w

namespace Function.Exact

open LinearMap TauCeti

section Defect

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {P₀ P₁ X : Type*} [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
  [AddCommGroup X] [Module A X]
  {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
  [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
  [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]

variable [Module.Projective A P₀]

/-- *The snake lemma for the defect.* For a cokernel presentation $`P_1 \to P_0 \to X \to 0` with
{lean}`P₀` projective and an exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0`, the contravariant
defect $`\delta^*(X)` is the kernel of $`H(\varphi) : H(M_1) \to H(M_2)`. -/
noncomputable def contravariantDefectEquivKer {f : P₁ →ₗ[A] P₀} {p : P₀ →ₗ[A] X}
    (hfp : Exact f p) (hp : Surjective p) {φ : M₁ →ₗ[A] M₂} {ψ : M₂ →ₗ[A] M₃}
    (hφ : Injective φ) (hψ : Surjective ψ) (hφψ : Exact φ ψ) :
    contravariantDefect k ψ X ≃ₗ[k] ker (homCokernelMap k f φ) :=
  let δ := SnakeLemma.δ' (f.lcomp k M₁) (f.lcomp k M₂) (f.lcomp k M₃)
    (φ.compRight k) (ψ.compRight k) (hφψ.compRight_of_injective (T := k) P₀ hφ)
    (φ.compRight k) (ψ.compRight k) (hφψ.compRight_of_injective (T := k) P₁ hφ) rfl rfl
    (p.lcomp k M₃) (hfp.lcomp_of_surjective (T := k) M₃ hp) (range (f.lcomp k M₁)).mkQ
    (exact_map_mkQ_range _)
    (fun g ↦ Module.projective_lifting_property ψ g hψ)
    (fun _ _ hgh ↦ LinearMap.ext fun x ↦ hφ (LinearMap.congr_fun hgh x))
  have h₁ : Exact (ψ.compRight k : (X →ₗ[A] M₂) →ₗ[k] (X →ₗ[A] M₃)) δ :=
    SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ (p.lcomp k M₂)
      (hfp.lcomp_of_surjective (T := k) M₂ hp) _ _ _ _ _ _ _ rfl
      (lcomp_injective_of_surjective p hp)
  have h₂ : Exact δ (homCokernelMap k f φ) :=
    SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (range (f.lcomp k M₂)).mkQ
      (exact_map_mkQ_range _) _ _ _ (homCokernelMap_comp_mkQ k f φ) (Submodule.mkQ_surjective _)
  Submodule.quotEquivOfEq _ _ h₁.linearMap_ker_eq.symm ≪≫ₗ δ.quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ h₂.linearMap_ker_eq.symm

variable {f : P₁ →ₗ[A] P₀} {p : P₀ →ₗ[A] X} {φ : M₁ →ₗ[A] M₂} {ψ : M₂ →ₗ[A] M₃}

/-- *The snake map on representatives.* If $`y : P_0 \to M_2` lifts $`g \circ p` along {lean}`ψ` and
$`z : P_1 \to M_1` lifts $`y \circ f` along {lean}`φ`, then $`\delta^*(X) \cong \ker H(\varphi)`
sends the class of {lean}`g` to the class of {lean}`z`. -/
theorem contravariantDefectEquivKer_mk (hfp : Exact f p) (hp : Surjective p) (hφ : Injective φ)
    (hψ : Surjective ψ) (hφψ : Exact φ ψ) (g : X →ₗ[A] M₃) (y : P₀ →ₗ[A] M₂)
    (hy : ψ ∘ₗ y = g ∘ₗ p) (z : P₁ →ₗ[A] M₁) (hz : φ ∘ₗ z = y ∘ₗ f) :
    (contravariantDefectEquivKer (k := k) hfp hp hφ hψ hφψ (Submodule.Quotient.mk g) :
      (P₁ →ₗ[A] M₁) ⧸ range (f.lcomp k M₁)) = Submodule.Quotient.mk z := by
  simp only [contravariantDefectEquivKer, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk]
  exact SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g y
    (by rw [compRight_apply, lcomp_apply']; exact hy) z
    (by rw [compRight_apply, lcomp_apply']; exact hz)

variable {M₁' M₂' M₃' : Type*}
  [AddCommGroup M₁'] [Module A M₁'] [Module k M₁'] [IsScalarTower k A M₁']
  [AddCommGroup M₂'] [Module A M₂'] [Module k M₂'] [IsScalarTower k A M₂']
  [AddCommGroup M₃'] [Module A M₃'] [Module k M₃'] [IsScalarTower k A M₃']
  {φ' : M₁' →ₗ[A] M₂'} {ψ' : M₂' →ₗ[A] M₃'} {a₁ : M₁ →ₗ[A] M₁'} {a₂ : M₂ →ₗ[A] M₂'}
  {a₃ : M₃ →ₗ[A] M₃'}

/-- *Naturality of the snake lemma for the defect.* A morphism $`(a_1, a_2, a_3)` of exact sequences
$`0 \to M_1 \to M_2 \to M_3 \to 0` carries $`\delta^*(X) \cong \ker H(\varphi)` to
$`\delta'^*(X) \cong \ker H(\varphi')`: postcomposition with {lean}`a₃` on the left corresponds to
$`H(a_1)` on the right. -/
theorem contravariantDefectEquivKer_naturality (hfp : Exact f p) (hp : Surjective p)
    (hφ : Injective φ) (hψ : Surjective ψ) (hφψ : Exact φ ψ) (hφ' : Injective φ')
    (hψ' : Surjective ψ') (hφψ' : Exact φ' ψ') (h₁ : a₂ ∘ₗ φ = φ' ∘ₗ a₁)
    (h₂ : a₃ ∘ₗ ψ = ψ' ∘ₗ a₂) (x : contravariantDefect k ψ X) :
    (contravariantDefectEquivKer hfp hp hφ' hψ' hφψ' (contravariantDefectMap k h₂ X x) :
      (P₁ →ₗ[A] M₁') ⧸ range (f.lcomp k M₁')) =
      homCokernelMap k f a₁ (contravariantDefectEquivKer hfp hp hφ hψ hφψ x) := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy⟩ := Module.projective_lifting_property ψ (g ∘ₗ p) hψ
  obtain ⟨z, hz⟩ := (hφψ.compRight_of_injective (T := k) P₁ hφ (y ∘ₗ f)).mp (by
    rw [compRight_apply, ← LinearMap.comp_assoc, hy, LinearMap.comp_assoc,
      hfp.linearMap_comp_eq_zero, LinearMap.comp_zero])
  rw [compRight_apply] at hz
  rw [contravariantDefectMap_mk, contravariantDefectEquivKer_mk hfp hp hφ hψ hφψ g y hy z hz,
    contravariantDefectEquivKer_mk hfp hp hφ' hψ' hφψ' (a₃ ∘ₗ g) (a₂ ∘ₗ y)
      (comp_comp_eq_comp_comp_of_comp_eq h₂ hy) (a₁ ∘ₗ z)
      (comp_comp_eq_comp_comp_of_comp_eq h₁ hz), homCokernelMap_mk]

variable {P₀' P₁' X' : Type*} [AddCommGroup P₀'] [Module A P₀'] [Module.Projective A P₀']
  [AddCommGroup P₁'] [Module A P₁'] [AddCommGroup X'] [Module A X'] {f' : P₁' →ₗ[A] P₀'}
  {p' : P₀' →ₗ[A] X'} {t : X →ₗ[A] X'} {t₀ : P₀ →ₗ[A] P₀'} {t₁ : P₁ →ₗ[A] P₁'}

/-- *Naturality of the snake lemma for the defect in the presented module.* For a map
$`t : X \to X'` lifted to presentations by $`(t_0, t_1)`, precomposition with {lean}`t` on
$`\delta^*` corresponds to the map of Hom cokernels induced by the lift. -/
theorem contravariantDefectEquivKer_comap (hfp : Exact f p) (hp : Surjective p)
    (hfp' : Exact f' p') (hp' : Surjective p') (hφ : Injective φ) (hψ : Surjective ψ)
    (hφψ : Exact φ ψ) (ht₀ : p' ∘ₗ t₀ = t ∘ₗ p) (ht₁ : t₀ ∘ₗ f = f' ∘ₗ t₁)
    (x : contravariantDefect k ψ X') :
    (contravariantDefectEquivKer hfp hp hφ hψ hφψ (contravariantDefectComap k ψ t x) :
      (P₁ →ₗ[A] M₁) ⧸ range (f.lcomp k M₁)) =
      covariantDefectMap k ht₁ M₁ (contravariantDefectEquivKer hfp' hp' hφ hψ hφψ x) := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy⟩ := Module.projective_lifting_property ψ (g ∘ₗ p') hψ
  obtain ⟨z, hz⟩ := (hφψ.compRight_of_injective (T := k) P₁' hφ (y ∘ₗ f')).mp (by
    rw [compRight_apply, ← LinearMap.comp_assoc, hy, LinearMap.comp_assoc,
      hfp'.linearMap_comp_eq_zero, LinearMap.comp_zero])
  rw [compRight_apply] at hz
  rw [contravariantDefectComap_mk, contravariantDefectEquivKer_mk hfp' hp' hφ hψ hφψ g y hy z hz,
    contravariantDefectEquivKer_mk hfp hp hφ hψ hφψ (g ∘ₗ t) (y ∘ₗ t₀)
      (by rw [← LinearMap.comp_assoc, hy, LinearMap.comp_assoc, ht₀, ← LinearMap.comp_assoc])
      (z ∘ₗ t₁)
      (by rw [← LinearMap.comp_assoc, hz, LinearMap.comp_assoc, ← ht₁, ← LinearMap.comp_assoc]),
    covariantDefectMap_mk]

variable [Module.Finite A P₀] [Module.Finite A P₁] [Module.Projective A P₁]
  {E : Type w} [AddCommGroup E] [Module k E] [Small.{w} k] [Module.Injective k E]

/-- *Auslander's defect formula.* Let {lean}`A` be a {lean}`k`-algebra, {lean}`E` an injective
{lean}`k`-module and $`D = \operatorname{Hom}_k(-, E)`. For an exact sequence
$`0 \to M_1 \to M_2 \to M_3 \to 0` of {lean}`A`-modules and a module {lean}`X` with a presentation
$`P_1 \to P_0 \to X \to 0` by finitely generated projectives,
$`D \delta^*(X) \cong \delta_*(D \operatorname{Tr} X)`, where $`\operatorname{Tr} X` is the
transpose of the presentation. -/
noncomputable def dualContravariantDefectEquivCovariantDefect {f : P₁ →ₗ[A] P₀} {p : P₀ →ₗ[A] X}
    (hfp : Exact f p) (hp : Surjective p) {φ : M₁ →ₗ[A] M₂} {ψ : M₂ →ₗ[A] M₃} (hφ : Injective φ)
    (hψ : Surjective ψ) (hφψ : Exact φ ψ) :
    (contravariantDefect k ψ X →ₗ[k] E) ≃ₗ[k]
      covariantDefect k φ (MatlisDual k E (AuslanderReitenTranspose f)) :=
  LinearEquiv.arrowCongr (contravariantDefectEquivKer hfp hp hφ hψ hφψ) (LinearEquiv.refl k E) ≪≫ₗ
    (cokernelEquivDualKer (homCokernelMap k f φ)).symm ≪≫ₗ
      Submodule.Quotient.equiv _ _ (auslanderReitenHomCokernelDualEquiv f) (by
        ext g
        simp only [Submodule.mem_map, mem_range, lcomp_apply']
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          exact ⟨auslanderReitenHomCokernelDualEquiv f u,
            (auslanderReitenHomCokernelDualEquiv_map f φ u).symm⟩
        · rintro ⟨v, rfl⟩
          obtain ⟨u, rfl⟩ := (auslanderReitenHomCokernelDualEquiv f).surjective v
          exact ⟨_, ⟨u, rfl⟩, auslanderReitenHomCokernelDualEquiv_map f φ u⟩)

/-- *Naturality of Auslander's defect formula* in the exact sequence. For a morphism
$`(a_1, a_2, a_3)` from $`0 \to M_1 \to M_2 \to M_3 \to 0` to $`0 \to M_1' \to M_2' \to M_3' \to 0`,
the isomorphisms $`D \delta^*(X) \cong \delta_*(D \operatorname{Tr} X)` and
$`D \delta'^*(X) \cong \delta'_*(D \operatorname{Tr} X)` commute with the dual of postcomposition by
{lean}`a₃` and with precomposition by {lean}`a₁`. -/
theorem dualContravariantDefectEquivCovariantDefect_naturality (hfp : Exact f p)
    (hp : Surjective p) (hφ : Injective φ) (hψ : Surjective ψ) (hφψ : Exact φ ψ)
    (hφ' : Injective φ') (hψ' : Surjective ψ') (hφψ' : Exact φ' ψ') (h₁ : a₂ ∘ₗ φ = φ' ∘ₗ a₁)
    (h₂ : a₃ ∘ₗ ψ = ψ' ∘ₗ a₂) (χ : contravariantDefect k ψ' X →ₗ[k] E) :
    dualContravariantDefectEquivCovariantDefect hfp hp hφ hψ hφψ
        (χ ∘ₗ contravariantDefectMap k h₂ X) =
      covariantDefectMap k h₁ _
        (dualContravariantDefectEquivCovariantDefect hfp hp hφ' hψ' hφψ' χ) := by
  simp only [dualContravariantDefectEquivCovariantDefect, LinearEquiv.trans_apply]
  -- Represent the class attached to `χ` by a functional `v` on `H(M₁')`.
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    ((cokernelEquivDualKer (S := k) (homCokernelMap k f φ')).symm
      ((contravariantDefectEquivKer hfp hp hφ' hψ' hφψ').arrowCongr (LinearEquiv.refl k E) χ))
  rw [cokernelEquivDualKer_symm_arrowCongr_comp _ _
    (contravariantDefectEquivKer_naturality hfp hp hφ hψ hφψ hφ' hψ' hφψ' h₁ h₂) hv, ← hv]
  simp [Submodule.Quotient.equiv_apply]

variable [Module.Finite A P₀'] [Module.Finite A P₁'] [Module.Projective A P₁']

/-- *Naturality of Auslander's defect formula in the presented module.* For a map $`t : X \to X'`
lifted by $`(t_0, t_1)` to the presentations, the isomorphisms
$`D \delta^*(X) \cong \delta_*(D \operatorname{Tr} X)` and
$`D \delta^*(X') \cong \delta_*(D \operatorname{Tr} X')` carry the dual of precomposition with
{lean}`t` to postcomposition with the dual
$`D \operatorname{Tr}(t) : D \operatorname{Tr} X \to D \operatorname{Tr} X'` of the map of
transposes. -/
theorem dualContravariantDefectEquivCovariantDefect_comap (hfp : Exact f p) (hp : Surjective p)
    (hfp' : Exact f' p') (hp' : Surjective p') (hφ : Injective φ) (hψ : Surjective ψ)
    (hφψ : Exact φ ψ) (ht₀ : p' ∘ₗ t₀ = t ∘ₗ p) (ht₁ : t₀ ∘ₗ f = f' ∘ₗ t₁)
    (χ : contravariantDefect k ψ X →ₗ[k] E) :
    dualContravariantDefectEquivCovariantDefect hfp' hp' hφ hψ hφψ
        (χ ∘ₗ contravariantDefectComap k ψ t) =
      homCokernelMap k φ (MatlisDual.mapOp (AuslanderReitenTranspose.map t₀ t₁ ht₁))
        (dualContravariantDefectEquivCovariantDefect hfp hp hφ hψ hφψ χ) := by
  simp only [dualContravariantDefectEquivCovariantDefect, LinearEquiv.trans_apply]
  -- Represent the class attached to `χ` by a functional `v` on `H(M₁)`.
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    ((cokernelEquivDualKer (S := k) (homCokernelMap k f φ)).symm
      ((contravariantDefectEquivKer hfp hp hφ hψ hφψ).arrowCongr (LinearEquiv.refl k E) χ))
  rw [cokernelEquivDualKer_symm_arrowCongr_comp _ _
    (contravariantDefectEquivKer_comap hfp hp hfp' hp' hφ hψ hφψ ht₀ ht₁) hv, ← hv]
  simp [Submodule.Quotient.equiv_apply, auslanderReitenHomCokernelDualEquiv_comap]

end Defect

end Function.Exact
