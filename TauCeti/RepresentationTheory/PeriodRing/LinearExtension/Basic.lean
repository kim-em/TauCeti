/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.PeriodRing.Restrict
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear extensions of operators on Fontaine's period invariants

When Fontaine's comparison map {name}`Representation.periodComparison` of $`\rho`, a $`B`-linear map
$`B \otimes_{E} D_B(V) \to B \otimes_{F} V`, is bijective, every $`E`-linear endomorphism $`T` of
$`D_B(V)` (the module {name}`Representation.periodInvariants` of $`\rho`) extends uniquely to a
$`B`-linear endomorphism of $`B \otimes_{F} V`, the image of $`T` under
{forward}`Representation.periodLinearExt`. This defines an injective $`E`-algebra homomorphism from
$`\operatorname{End}_E(D_B(V))` to $`\operatorname{End}_B(B \otimes_{F} V)`, which is
multiplicative, intertwines $`B`-linear maps preserving $`D_B` (and their polynomial evaluations),
and preserves annihilating polynomials. For a semilinear operator $`\varphi \otimes f` normalizing
the $`G`-action with $`\varphi` fixing $`E` pointwise (such as Fontaine's Weil–Deligne operators
$`\operatorname{sbar} \circ \varphi^m`), $`\varphi \otimes f` preserves $`D_B(V)` and restricts to
{forward}`Representation.periodInvariantsEnd`. Along a
compatible monoid homomorphism $`j` from $`G'` to $`G`, the linear extensions for $`\rho \circ j`
and $`\rho` agree when the operators agree on $`D_B(\rho)`
({forward}`Representation.periodLinearExt_comp_eq`), and in particular for the restrictions of
$`\varphi \otimes f` when $`\varphi \otimes f` preserves both $`D_B(\rho)` and $`D_B(\rho \circ j)`
({forward}`Representation.periodLinearExt_periodInvariantsEnd_comp_monoidHom`).

## References

* J.-M. Fontaine, _Représentations ℓ-adiques potentiellement semi-stables_, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009).
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC),
  src/Lib/PadicHodge/Crystalline/Regularity.lean (the source's lemma evaluating the linear
  Frobenius, its multiplicativity lemma, its lemma on powers, the base-change lemma for the linear
  Frobenius, the lemma that the tensor action preserves the crystalline period module, the lemma
  that the linear Frobenius is trivial for crystalline representations).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

universe uB uV

variable {F G : Type*} (B : Type uB) (E : Type*) {V : Type uV} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V)

/-- When Fontaine's comparison map {lean}`ρ.periodComparison B E` is bijective, extending an
{lean}`E`-linear endomorphism of $`D_B(V)` by {lean}`B`-linearity defines an {lean}`E`-algebra
homomorphism from $`\operatorname{End}_E(D_B(V))` to $`\operatorname{End}_B(B \otimes_{F} V)`. -/
noncomputable def periodLinearExt (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Module.End E (ρ.periodInvariants B E) →ₐ[E] Module.End B (B ⊗[F] V) :=
  ((LinearEquiv.ofBijective (ρ.periodComparison B E) hbij).conjAlgEquiv E).toAlgHom.comp
    (Module.End.baseChangeHom E B (ρ.periodInvariants B E))

variable {B E}

/-- On elements of $`D_B(V)`, {name}`periodLinearExt` agrees with the original endomorphism
{lean}`T`. -/
@[simp] theorem periodLinearExt_apply_coe (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) (x : ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij T x = T x := by
  let e := LinearEquiv.ofBijective (ρ.periodComparison B E) hbij
  have hsymm : e.symm (x : B ⊗[F] V) = 1 ⊗ₜ[E] x := e.injective (by simp [e])
  have hbc : Module.End.baseChangeHom E B (ρ.periodInvariants B E) T (1 ⊗ₜ[E] x) = 1 ⊗ₜ[E] T x :=
    LinearMap.baseChange_tmul T 1 x
  rw [periodLinearExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply]
  simp [hsymm, hbc, e]

/-- A {lean}`B`-linear endomorphism of $`B \otimes_{F} V` equals
{lean}`ρ.periodLinearExt B E hbij T` if and only if it agrees with {lean}`T` on $`D_B(V)`. -/
theorem eq_periodLinearExt_iff (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) (β : Module.End B (B ⊗[F] V)) :
    β = ρ.periodLinearExt B E hbij T ↔ ∀ x : ρ.periodInvariants B E, β x = T x :=
  ⟨fun h x ↦ by simp [h], fun h ↦
    ρ.ext_of_periodComparison_surjective hbij.surjective fun x ↦ by simp [h x]⟩

/-- The {lean}`B`-linear extension homomorphism {name}`periodLinearExt` is injective. -/
theorem periodLinearExt_injective (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Injective (ρ.periodLinearExt B E hbij) := fun _ _ h ↦
  LinearMap.ext fun x ↦ Subtype.ext <| by simpa using LinearMap.congr_fun h (x : B ⊗[F] V)

/-- The {lean}`B`-linear extension of {lean}`T` on $`B \otimes_{F} V` is the identity iff $`T = 1`.
-/
@[simp] theorem periodLinearExt_eq_one_iff (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) :
    ρ.periodLinearExt B E hbij T = 1 ↔ T = 1 :=
  map_eq_one_iff _ (ρ.periodLinearExt_injective hbij)

/-- If a {lean}`B`-linear map {lean}`ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'` preserves period invariants and
intertwines {lean}`T` with {lean}`T'` on $`D_B(V)`, then {lean}`ψ` intertwines their
{lean}`B`-linear extensions on $`B \otimes_{F} V`. -/
theorem comp_periodLinearExt_eq {V' : Type*} [AddCommGroup V'] [Module F V']
    {ρ' : Representation F G V'} (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    {T : Module.End E (ρ.periodInvariants B E)} {T' : Module.End E (ρ'.periodInvariants B E)}
    {ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'}
    (hψ : ∀ x : ρ.periodInvariants B E, ψ x ∈ ρ'.periodInvariants B E)
    (hT : ∀ x : ρ.periodInvariants B E, ψ (T x) = T' ⟨ψ x, hψ x⟩) :
    ψ ∘ₗ ρ.periodLinearExt B E hbij T = ρ'.periodLinearExt B E hbij' T' ∘ₗ ψ :=
  ρ.ext_of_periodComparison_surjective hbij.surjective fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, periodLinearExt_apply_coe, hT x,
      ← periodLinearExt_apply_coe ρ' hbij' T' ⟨ψ x, hψ x⟩]

/-- If {lean}`ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'` preserves $`D_B`, intertwines {lean}`T` with {lean}`T'`,
and intertwines coefficient actions {lean}`c` and {lean}`c'` along {lean}`φ : R →+* R'`, then
{lean}`ψ` intertwines {name}`Polynomial.eval₂` of {lean}`Q` and {lean}`Q.map φ` on the
{lean}`B`-linear extensions of {lean}`T` and {lean}`T'`. -/
theorem comp_eval₂_periodLinearExt {V' R R' : Type*} [AddCommGroup V'] [Module F V']
    [Semiring R] [Semiring R'] {ρ' : Representation F G V'}
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    {T : Module.End E (ρ.periodInvariants B E)} {T' : Module.End E (ρ'.periodInvariants B E)}
    {ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'}
    (hψ : ∀ x : ρ.periodInvariants B E, ψ x ∈ ρ'.periodInvariants B E)
    (hT : ∀ x : ρ.periodInvariants B E, ψ (T x) = T' ⟨ψ x, hψ x⟩)
    {φ : R →+* R'} {c : R →+* Module.End B (B ⊗[F] V)} {c' : R' →+* Module.End B (B ⊗[F] V')}
    (hc : ∀ r : R, ψ ∘ₗ c r = c' (φ r) ∘ₗ ψ) (Q : Polynomial R) :
    ψ ∘ₗ Polynomial.eval₂ c (ρ.periodLinearExt B E hbij T) Q =
      Polynomial.eval₂ c' (ρ'.periodLinearExt B E hbij' T') (Q.map φ) ∘ₗ ψ :=
  ψ.comp_eval₂_eq_eval₂_map_comp (ρ.comp_periodLinearExt_eq hbij hbij' hψ hT) hc Q

/-- A polynomial {lean}`P` over a semiring {lean}`R` annihilates the {lean}`B`-linear extension of
{lean}`T` on $`B \otimes_{F} V` if and only if it annihilates {lean}`T` on $`D_B(V)`. -/
theorem eval₂_periodLinearExt_eq_zero_iff {R : Type*} [Semiring R]
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (c : R →+* Module.End E (ρ.periodInvariants B E))
    (T : Module.End E (ρ.periodInvariants B E)) (P : Polynomial R) :
    Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).toRingHom.comp c)
        (ρ.periodLinearExt B E hbij T) P = 0 ↔ Polynomial.eval₂ c T P = 0 := by
  have heval : Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).toRingHom.comp c)
      (ρ.periodLinearExt B E hbij T) P =
      ρ.periodLinearExt B E hbij (Polynomial.eval₂ c T P) :=
    (Polynomial.hom_eval₂ P c (ρ.periodLinearExt B E hbij).toRingHom T).symm
  rw [heval, ← map_zero (ρ.periodLinearExt B E hbij), (ρ.periodLinearExt_injective hbij).eq_iff]

variable (B E) in
/-- Composing {name}`periodInvariantsLsmul` with {name}`periodLinearExt` recovers the
{lean}`R`-action on $`B \otimes_{F} V`. -/
theorem periodLinearExt_comp_periodInvariantsLsmul {R : Type*} [CommSemiring R] [Algebra F R]
    [Module R V] [IsScalarTower F R V] (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E)) :
    ((ρ.restrictScalars F).periodLinearExt B E hbij).toRingHom.comp
        (ρ.periodInvariantsLsmul B E) =
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom :=
  RingHom.ext fun r ↦
    (((ρ.restrictScalars F).eq_periodLinearExt_iff hbij _ _).mpr fun x ↦
      (coe_periodInvariantsLsmul_apply B E ρ r x).symm).symm

variable (B E) in
/-- A polynomial $`P \in R[X]` annihilates {forward_lean}`periodLinearExt T` on $`B \otimes_{F} V`
(with {lean}`R` acting through {lean}`V`) if and only if it annihilates {lean}`T` on $`D_B(\rho)`
(with {lean}`R` acting via {name}`periodInvariantsLsmul`). -/
theorem eval₂_lsmul_baseChange_periodLinearExt_eq_zero_iff {R : Type*} [CommSemiring R]
    [Algebra F R] [Module R V] [IsScalarTower F R V] (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E)) (P : Polynomial R) :
    Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P = 0 ↔
      Polynomial.eval₂ (ρ.periodInvariantsLsmul B E) T P = 0 := by
  rw [← ρ.periodLinearExt_comp_periodInvariantsLsmul B E hbij]
  exact (ρ.restrictScalars F).eval₂_periodLinearExt_eq_zero_iff hbij
    (ρ.periodInvariantsLsmul B E) T P

/-- If an {lean}`F`-algebra endomorphism {lean}`φ : B →ₐ[F] B` and an {lean}`F`-linear endomorphism
{lean}`f` of {lean}`V` normalize the {lean}`G`-actions on {lean}`B` and {lean}`V` compatibly, then
$`\varphi \otimes f` preserves $`D_B(V)`. -/
theorem tensorMap_mem_periodInvariants (φ : B →ₐ[F] B) (f : Module.End F V)
    (hnorm : ∀ g : G, ∃ g' : G,
      (∀ b : B, g • φ b = φ (g' • b)) ∧ (∀ v : V, ρ g (f v) = f (ρ g' v)))
    {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariants B E) :
    TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E := by
  rw [mem_periodInvariants_iff] at hx ⊢
  intro g
  obtain ⟨g', hφ, hf⟩ := hnorm g
  have hcomm : ∀ y : B ⊗[F] V, ρ.periodAction B g (TensorProduct.map φ.toLinearMap f y) =
      TensorProduct.map φ.toLinearMap f (ρ.periodAction B g' y) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul b v => simp [hφ b, hf v]
    | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]
  rw [hcomm x, hx g']

/-- For a normal subgroup $`H \trianglelefteq \Gamma` and $`s : \Gamma`, the diagonal operator
$`s \otimes \rho s` preserves the {lean}`H`-period invariants $`D_B(\rho|_H)`. -/
theorem tensorMap_mem_periodInvariants_of_normal {Γ : Type*} [Group Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ F B] [SMulCommClass Γ E B] (ρ : Representation F Γ V) (H : Subgroup Γ)
    [H.Normal] (s : Γ) {x : B ⊗[F] V}
    (hx : x ∈ Representation.periodInvariants B (ρ.comp H.subtype) E) :
    TensorProduct.map (MulSemiringAction.toAlgHom F B s).toLinearMap (ρ s) x ∈
      Representation.periodInvariants B (ρ.comp H.subtype) E := by
  refine Representation.tensorMap_mem_periodInvariants (ρ := ρ.comp H.subtype)
    (MulSemiringAction.toAlgHom F B s) (ρ s) (fun h ↦ ?_) hx
  refine ⟨⟨s⁻¹ * h.val * s, Subgroup.Normal.conj_mem' ‹H.Normal› h.val h.prop s⟩,
    fun b ↦ by simp [Subgroup.smul_def, mul_smul], fun v ↦ by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul,
        mul_assoc, mul_inv_cancel_left]⟩

/-- On any {lean}`G`-invariant period $`x \in D_B(\rho)`, composing $`\varphi \otimes id` with the
diagonal {lean}`G`-action $`g \otimes \rho g` leaves the value unchanged:
$`(\varphi \circ g) \otimes \rho g` agrees with $`\varphi \otimes id` on $`D_B(\rho)`. -/
theorem tensorMap_comp_toAlgHom_eq_of_mem_periodInvariants (φ : B →ₐ[F] B) (g : G) {x : B ⊗[F] V}
    (hx : x ∈ ρ.periodInvariants B E) :
    TensorProduct.map (φ.comp (MulSemiringAction.toAlgHom F B g)).toLinearMap (ρ g) x =
      TensorProduct.map φ.toLinearMap LinearMap.id x := by
  have hcomp :
      TensorProduct.map (φ.comp (MulSemiringAction.toAlgHom F B g)).toLinearMap (ρ g) x =
        TensorProduct.map φ.toLinearMap LinearMap.id (ρ.periodAction B g x) :=
    TensorProduct.inductionOn x (fun b v ↦ by simp) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [hcomp, ρ.mem_periodInvariants_iff.mp hx g]

variable (B E) in
/-- The {lean}`E`-linear endomorphism of $`D_B(V)` obtained by restricting $`\varphi \otimes f`,
where {lean}`φ : B →ₐ[F] B` fixes {lean}`E` pointwise and $`\varphi \otimes f` preserves $`D_B(V)`.
-/
def periodInvariantsEnd (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E) :
    Module.End E (ρ.periodInvariants B E) :=
  LinearMap.restrict
    { toFun := TensorProduct.map φ.toLinearMap f
      map_add' := map_add _
      map_smul' := fun e x ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul B e, ← algebraMap_smul B e,
          φ.tensorProduct_map_smul, hφE] }
    hmem

/-- Evaluation of {name}`periodInvariantsEnd` on a period invariant. -/
@[simp] theorem periodInvariantsEnd_apply_coe (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E) (x : ρ.periodInvariants B E) :
    (ρ.periodInvariantsEnd B E φ f hφE hmem x : B ⊗[F] V) =
      TensorProduct.map φ.toLinearMap f x :=
  LinearMap.coe_restrict_apply hmem x

/-- When $`\varphi` equals {lean}`AlgHom.id F B` and {lean}`f : Module.End F V` preserves $`D_B(V)`,
the {lean}`B`-linear extension of {lean}`ρ.periodInvariantsEnd B E (AlgHom.id F B) f` is
{lean}`f.baseChange B`. -/
theorem periodLinearExt_periodInvariantsEnd_id
    (hbij : Function.Bijective (ρ.periodComparison B E)) (f : Module.End F V)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map (AlgHom.id F B).toLinearMap f x ∈ ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij
        (ρ.periodInvariantsEnd B E (AlgHom.id F B) f (fun _ ↦ AlgHom.id_apply _) hmem) =
      f.baseChange B := by
  refine ((ρ.eq_periodLinearExt_iff hbij _ (f.baseChange B)).mpr fun x ↦ ?_).symm
  rw [periodInvariantsEnd_apply_coe]
  induction (x : B ⊗[F] V) using TensorProduct.inductionOn with
  | tmul b v => simp
  | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]

/-- If $`\varphi \otimes f` fixes every element of $`D_B(V)`, its {lean}`B`-linear extension is the
identity. -/
theorem periodLinearExt_periodInvariantsEnd_eq_one
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hfix : ∀ x : ρ.periodInvariants B E, TensorProduct.map φ.toLinearMap f x = x) :
    ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) = 1 :=
  (ρ.periodLinearExt_eq_one_iff hbij _).mpr <| LinearMap.ext fun x ↦
    Subtype.ext ((ρ.periodInvariantsEnd_apply_coe φ f hφE hmem x).trans (hfix x))

/-- If an intertwining map {lean}`p : ρ.IntertwiningMap ρ'` intertwines {lean}`f₁` with {lean}`f₂`,
then {lean}`p.toLinearMap.baseChange B` intertwines the {lean}`B`-linear extensions of
$`\varphi \otimes f_1` and $`\varphi \otimes f_2`. -/
theorem baseChange_comp_periodLinearExt {V' : Type*} [AddCommGroup V'] [Module F V']
    {ρ' : Representation F G V'} (p : ρ.IntertwiningMap ρ')
    (hbij₁ : Function.Bijective (ρ.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ'.periodComparison B E)) (φ : B →ₐ[F] B)
    (f₁ : Module.End F V) (f₂ : Module.End F V') (hf : ∀ v : V, p (f₁ v) = f₂ (p v))
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₁ x ∈ ρ.periodInvariants B E)
    (hmem₂ : ∀ y ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₂ y ∈ ρ'.periodInvariants B E) :
    p.toLinearMap.baseChange B ∘ₗ
        ρ.periodLinearExt B E hbij₁ (ρ.periodInvariantsEnd B E φ f₁ hφE hmem₁) =
      ρ'.periodLinearExt B E hbij₂ (ρ'.periodInvariantsEnd B E φ f₂ hφE hmem₂) ∘ₗ
        p.toLinearMap.baseChange B := by
  refine ρ.comp_periodLinearExt_eq hbij₁ hbij₂
    (fun x ↦ periodInvariants.baseChange_mem p x) fun x ↦ ?_
  have hf' : p.toLinearMap ∘ₗ f₁ = f₂ ∘ₗ p.toLinearMap := LinearMap.ext hf
  simp only [periodInvariantsEnd_apply_coe, LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_map,
    LinearMap.map_lTensor, hf']

/-- Along a compatible monoid homomorphism {lean}`φ : G' →* G`, if an endomorphism {lean}`T'` of
$`D_B(\rho \circ \varphi)` agrees with an endomorphism {lean}`T` of $`D_B(\rho)` on $`D_B(\rho)`,
then their {lean}`B`-linear extensions to $`B \otimes_{F} V` are equal. -/
theorem periodLinearExt_comp_eq {G' : Type*} [Monoid G'] [MulSemiringAction G' B]
    [SMulCommClass G' F B] [SMulCommClass G' E B] (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (periodComparison B (ρ.comp φ) E))
    (T : Module.End E (ρ.periodInvariants B E))
    (T' : Module.End E (periodInvariants B (ρ.comp φ) E))
    (hT : ∀ x : ρ.periodInvariants B E,
      (T' ⟨x.val, mem_periodInvariants_comp_of_mem ρ φ hφ E E x.prop⟩ : B ⊗[F] V) = T x) :
    periodLinearExt B E (ρ.comp φ) hbij' T' = ρ.periodLinearExt B E hbij T :=
  (ρ.eq_periodLinearExt_iff hbij T _).mpr fun x ↦ by
    rw [← hT x]
    exact periodLinearExt_apply_coe (ρ.comp φ) hbij' T'
      ⟨x.val, mem_periodInvariants_comp_of_mem ρ φ hφ E E x.prop⟩

/-- Along a compatible monoid homomorphism {lean}`φ : G' →* G`, the {lean}`B`-linear extension of
$`\psi \otimes f` on {lean}`ρ.comp φ` equals its {lean}`B`-linear extension on {lean}`ρ`. -/
theorem periodLinearExt_periodInvariantsEnd_comp_monoidHom {G' : Type*} [Monoid G']
    [MulSemiringAction G' B] [SMulCommClass G' F B] [SMulCommClass G' E B] (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (periodComparison B (ρ.comp φ) E))
    (ψ : B →ₐ[F] B) (f : Module.End F V)
    (hψE : ∀ e : E, ψ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map ψ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ periodInvariants B (ρ.comp φ) E,
      TensorProduct.map ψ.toLinearMap f x ∈ periodInvariants B (ρ.comp φ) E) :
    periodLinearExt B E (ρ.comp φ) hbij'
        (periodInvariantsEnd B E (ρ.comp φ) ψ f hψE hmem') =
      ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E ψ f hψE hmem) :=
  ρ.periodLinearExt_comp_eq φ hφ hbij hbij' _ _ fun _ ↦ by simp

end Representation
