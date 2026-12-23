/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.RingTheory.Trace.Dual
-- Private: used only inside the proof of `AddChar.sum_dual_apply_eq_ite`.
import TauCeti.LinearAlgebra.Dual.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite Fourier transform on a module and its dual

Let $`W` be a finite module over a commutative semiring $`R`, let $`\Lambda` be a commutative
semiring and let $`\varphi : \operatorname{AddChar}(R, \Lambda)` be an additive character. The
finite Fourier transform sends a function $`t : W \to \Lambda` to the function on the dual module
$`W^\vee`, i.e. {name}`Module.Dual` of $`R` and $`W` given by
$`(\mathfrak{F}_\varphi t)(w') = \sum_{w} t(w) \, \varphi(w'(w))`, without normalizing factor or
sign. Over a finite field $`k` of characteristic $`p` and an additive character $`\psi` of
{forward_lean}`ZMod p`, the character $`\varphi = \psi \circ \operatorname{Tr}_{k/\mathbb{F}_p}`
gives the transform which is the function-level shadow of the $`\mathcal{l}`-adic Fourier–Deligne
transform: the trace function of the Fourier–Deligne transform of a complex is, up to the sign
$`(-1)^r`, the finite Fourier transform of its trace function.

The identities which hold for every character are proved for a finite module over a commutative
semiring: translation, the convolution identity, compatibility with push-forward along a linear map
and the effect of inverting the character. Inversion, Plancherel and the transforms of indicators of
subspaces need orthogonality. Over a finite field $`k` we assume $`\sum_{r \in k} \varphi(r) = 0`,
which is exactly what they need: applied to the indicator of $`0` on $`W = k`, inversion forces it.
It holds for every nontrivial character into a domain ({name}`AddChar.sum_eq_zero_of_ne_one`), and
for $`\varphi = \psi \circ \operatorname{Tr}` whenever $`\psi 1 - 1` is a unit.

Over a finite extension $`L` of a finite field $`K`, for instance on $`L \otimes_{K} W` for a
$`K`-vector space $`W`, the transform uses the character $`\varphi \circ \operatorname{Tr}_{L/K}` of
$`L`; for $`\varphi = \psi \circ \operatorname{Tr}_{K/\mathbb{F}_p}` this is
$`\psi \circ \operatorname{Tr}_{L/\mathbb{F}_p}`, by transitivity of the trace
({name (scope := "TauCeti.NumberTheory.AddCharacter.Trace")}`AddChar.compAddMonoidHom_trace_compAddMonoidHom_trace`,
in {module -checked}`TauCeti.NumberTheory.AddCharacter.Trace`). The transform over $`L` is then the
transform of the underlying $`K`-vector space, the $`L`-linear forms being identified with the
$`K`-linear forms by composition with $`\operatorname{Tr}_{L/K}`, and the orthogonality hypothesis
passes from $`\varphi` to $`\varphi \circ \operatorname{Tr}_{L/K}`. The trace functions over
$`\mathbb{F}_{q^n}` of the Fourier–Deligne transform are finite transforms with respect to these
characters, for all $`n` at once.

## Main definitions

* {forward}`AddChar.fourierTransform` $`\varphi`: the $`\Lambda`-linear map
  $`(W \to \Lambda) \to (\operatorname{Dual}_R(W) \to \Lambda)`.
* {forward}`AddChar.fourierTransformEquiv`: over a finite field, the transform as a linear
  equivalence when $`\sum_{r} \varphi(r) = 0` and {name}`Fintype.card` of $`W` is a unit of
  $`\Lambda`.

## Main results

* {forward}`AddChar.fourierTransform_comp_sub_right`: translation by $`e` multiplies the transform
  by $`w' \mapsto \varphi (w' e)`.
* {forward}`AddChar.fourierTransform_convolution`: the transform of a convolution is the product of
  the transforms.
* {forward}`AddChar.fourierTransform_sum_fiberwise`: the transform of the push-forward of $`t` along
  a linear map $`f` is the transform of $`t` composed with the dual map $`f^\vee`.
* {forward}`AddChar.inv_fourierTransform`: transforming with $`\varphi^{-1}` composes the transform
  with $`w' \mapsto -w'`.
* {forward}`AddChar.sum_comp_eq_zero_of_ne_zero`: orthogonality, $`\sum_{v} \varphi(f(v)) = 0` for a
  nonzero linear form $`f` on a finite vector space.
* {forward}`AddChar.sum_comp_eq_ite`: orthogonality, $`\sum_{v} \varphi(f(v))` is $`|V|` at $`f = 0`
  and $`0` elsewhere.
* {forward}`AddChar.sum_dual_apply_eq_ite`: orthogonality on the dual, $`\sum_{w'} \varphi(w'(u))`
  is $`|W|` at $`u = 0` and $`0` elsewhere.
* {forward}`AddChar.fourierTransform_fourierTransform_eval`: inversion,
  $`\mathfrak{F}(\mathfrak{F}(t))(\operatorname{eval}(w)) = |W| \, t(-w)`.
* {forward}`AddChar.fourierTransform_fourierTransform_comp_eval_neg`: inversion from the dual side,
  $`\mathfrak{F}(w \mapsto \mathfrak{F}(t')(\operatorname{eval}(-w))) = |W| \, t'`.
* {forward}`AddChar.sum_fourierTransform_mul_fourierTransform`: Plancherel,
  $`\sum_{w'} \mathfrak{F}(t_1)(w') \, \mathfrak{F}(t_2)(w') = |W| \sum_{w} t_1(w) \, t_2(-w)`.
* {forward}`AddChar.fourierTransform_indicator_submodule`: the transform of the indicator of a
  subspace $`U` is $`|U|` times the indicator of its annihilator $`U^\perp`.
* {forward}`AddChar.fourierTransform_compAddMonoidHom_trace_apply`: the transform over $`L` with
  respect to $`\varphi \circ \operatorname{Tr}_{L/K}` at $`w'` is the transform over $`K` with
  respect to $`\varphi` at $`\operatorname{Tr}_{L/K} \circ w'`.
* {forward}`AddChar.fourierTransform_compAddMonoidHom_trace_dualTransferEquiv_symm`: the same
  identity read through the identification {name}`LinearMap.dualTransferEquiv` of the two duals.
* {forward}`AddChar.sum_compAddMonoidHom_trace_eq_zero`: the orthogonality hypothesis
  $`\sum_{r} \varphi(r) = 0` passes from a finite field $`K` to
  $`\varphi \circ \operatorname{Tr}_{L/K}` on a finite extension $`L`.
* {forward}`AddChar.fourierTransform_stdAddChar_mul`: for {name}`ZMod.stdAddChar` on
  {forward_lean}`ZMod N`, the transform is Mathlib's {name}`ZMod.dft` up to $`k \mapsto -k`.

## References

* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.2: the definition (1.2.1) of the finite transform and the
  function forms of the identities (1.2.2.1)–(1.2.2.8).
-/

public section

open Finset Module

namespace AddChar

section CommSemiring

variable {R Λ W : Type*} [CommSemiring R] [CommSemiring Λ] [AddCommMonoid W] [Module R W]
  [Fintype W] (φ : AddChar R Λ)

/-- The *finite Fourier transform* of functions on a finite {lean}`R`-module {lean}`W` with values
in {lean}`Λ`, with respect to the additive character {lean}`φ : AddChar R Λ`: the function
$`t : W \to \Lambda` goes to the function $`w' \mapsto \sum_{w} t(w) \, \varphi(w'(w))` on the dual
module {lean}`Module.Dual R W`. -/
def fourierTransform : (W → Λ) →ₗ[Λ] (Module.Dual R W → Λ) where
  toFun t w' := ∑ w, t w * φ (w' w)
  map_add' t₁ t₂ := by
    ext w'
    simp [add_mul, sum_add_distrib]
  map_smul' c t := by
    ext w'
    simp [mul_sum, mul_assoc]

/-- The defining formula $`(\mathfrak{F}_\varphi t)(w') = \sum_{w} t(w) \, \varphi(w'(w))`. -/
theorem fourierTransform_apply (t : W → Λ) (w' : Module.Dual R W) :
    φ.fourierTransform t w' = ∑ w, t w * φ (w' w) :=
  (rfl)

/-- The transform of the function supported at {lean}`e` with value {lean}`c` is
{lean}`fun w' : Module.Dual R W ↦ c * φ (w' e)`. -/
@[simp]
theorem fourierTransform_single [DecidableEq W] (e : W) (c : Λ) (w' : Module.Dual R W) :
    φ.fourierTransform (Pi.single e c) w' = c * φ (w' e) := by
  simp [fourierTransform_apply, Pi.single_apply]

/-- The transform of the indicator of $`0` is the constant function $`1`. -/
theorem fourierTransform_single_zero [DecidableEq W] :
    φ.fourierTransform (Pi.single (0 : W) (1 : Λ)) = 1 := by
  ext w'
  simp

/-- At the zero linear form, the transform is the sum of all values. -/
@[simp]
theorem fourierTransform_apply_zero (t : W → Λ) :
    φ.fourierTransform t 0 = ∑ w, t w := by
  simp [fourierTransform_apply]

/-- *Push-forward.* For a linear map $`f : W_1 \to W_2`, the transform of the push-forward
$`w_2 \mapsto \sum_{f w_1 = w_2} t w_1` is the transform of {lean}`t` composed with the dual map
$`f^\vee`. -/
theorem fourierTransform_sum_fiberwise {W₁ : Type*} [AddCommMonoid W₁] [Module R W₁] [Fintype W₁]
    [DecidableEq W] (f : W₁ →ₗ[R] W) (t : W₁ → Λ) (w' : Module.Dual R W) :
    φ.fourierTransform (fun w ↦ ∑ w₁ with f w₁ = w, t w₁) w' =
      φ.fourierTransform t (f.dualMap w') := by
  simp only [fourierTransform_apply, sum_mul, LinearMap.dualMap_apply]
  rw [← sum_fiberwise univ f fun w₁ ↦ t w₁ * φ (w' (f w₁))]
  refine sum_congr rfl fun w _ ↦ sum_congr rfl fun w₁ hw₁ ↦ ?_
  rw [(mem_filter.mp hw₁).2]

end CommSemiring

section AddCommGroup

variable {R Λ W : Type*} [CommSemiring R] [CommSemiring Λ] [AddCommGroup W] [Module R W]
  [Fintype W] (φ : AddChar R Λ)

/-- *Translation.* The transform of $`w \mapsto t (w - e)` is the transform of {lean}`t` multiplied
by $`w' \mapsto \varphi (w' e)`. -/
theorem fourierTransform_comp_sub_right (t : W → Λ) (e : W) :
    φ.fourierTransform (t ∘ fun w ↦ w - e) = fun w' ↦ φ (w' e) * φ.fourierTransform t w' := by
  ext w'
  simp only [fourierTransform_apply, Function.comp_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight e) _ _ fun w ↦ ?_
  rw [Equiv.subRight_apply, mul_left_comm, ← map_add_eq_mul, ← map_add, add_sub_cancel]

/-- *Convolution.* The transform of the convolution {lean}`fun w ↦ ∑ u, t₁ u * t₂ (w - u)` is the
product of the transforms. -/
theorem fourierTransform_convolution (t₁ t₂ : W → Λ) :
    φ.fourierTransform (fun w ↦ ∑ u, t₁ u * t₂ (w - u)) =
      φ.fourierTransform t₁ * φ.fourierTransform t₂ := by
  ext w'
  have h (u : W) : ∑ w, t₂ (w - u) * φ (w' w) = φ (w' u) * φ.fourierTransform t₂ w' :=
    congr_fun (φ.fourierTransform_comp_sub_right t₂ u) w'
  simp only [fourierTransform_apply, Pi.mul_apply, sum_mul] at h ⊢
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [mul_assoc, ← mul_sum, h]

end AddCommGroup

/-- *The inverse character.* Transforming with $`\varphi^{-1}` is transforming with {lean}`φ` and
then composing with $`w' \mapsto -w'`. -/
theorem inv_fourierTransform {R Λ W : Type*} [CommRing R] [CommSemiring Λ] [AddCommMonoid W]
    [Module R W] [Fintype W] (φ : AddChar R Λ) (t : W → Λ) (w' : Module.Dual R W) :
    φ⁻¹.fourierTransform t w' = φ.fourierTransform t (-w') := by
  simp [fourierTransform_apply]

section Field

variable {k Λ V W : Type*} [Field k] [Fintype k] [CommSemiring Λ] [AddCommGroup V] [Module k V]
  [Fintype V] [AddCommGroup W] [Module k W] [Fintype W] {φ : AddChar k Λ}

/-- *Orthogonality.* If {lean}`∑ r, φ r = 0`, then {lean}`∑ v, φ (f v) = 0` for every nonzero linear
form {lean}`f` on a finite vector space. -/
theorem sum_comp_eq_zero_of_ne_zero (hφ : ∑ r, φ r = 0) {f : Module.Dual k V}
    (hf : f ≠ 0) : ∑ v, φ (f v) = 0 := by
  classical
  have hsurj : Function.Surjective f := surjective_of_ne_zero_of_finrank_eq_one (finrank_self k) hf
  rw [sum_comp, image_univ_of_surjective hsurj]
  have hfib (r : k) : #{v | f v = r} = #{v | f v = 0} :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom (hsurj r) (hsurj 0)
  simp only [hfib, ← smul_sum, hφ, smul_zero]

/-- Orthogonality, {lean}`∑ v, φ (f v)` is $`|V|` at $`f = 0` and $`0` for every other linear form
{lean}`f`. -/
theorem sum_comp_eq_ite [DecidableEq (Module.Dual k V)] (hφ : ∑ r, φ r = 0)
    (f : Module.Dual k V) : ∑ v, φ (f v) = if f = 0 then (Fintype.card V : Λ) else 0 := by
  split_ifs with hf
  · simp [hf]
  · exact sum_comp_eq_zero_of_ne_zero hφ hf

omit [Fintype W] in
/-- Orthogonality on the dual: {lean}`∑ w' : Module.Dual k W, φ (w' u) = 0` for every nonzero vector
{lean}`u`. -/
theorem sum_dual_apply_eq_zero [Fintype (Module.Dual k W)] (hφ : ∑ r, φ r = 0) {u : W}
    (hu : u ≠ 0) : ∑ w' : Module.Dual k W, φ (w' u) = 0 := by
  simpa only [Module.Dual.eval_apply] using sum_comp_eq_zero_of_ne_zero hφ
    (f := Module.Dual.eval k W u) ((Module.eval_apply_eq_zero_iff k u).not.mpr hu)

/-- $`\sum_{w'} \varphi(w'(u))` is $`|W|` at $`u = 0` and $`0` elsewhere. -/
theorem sum_dual_apply_eq_ite [Fintype (Module.Dual k W)] [DecidableEq W] (hφ : ∑ r, φ r = 0)
    (u : W) : ∑ w' : Module.Dual k W, φ (w' u) = if u = 0 then (Fintype.card W : Λ) else 0 := by
  split_ifs with hu
  · rw [Fintype.card_eq_nat_card (α := W), ← TauCeti.Module.natCard_dual k W,
      Nat.card_eq_fintype_card]
    simp [hu]
  · exact sum_dual_apply_eq_zero hφ hu

/-- *Fourier inversion.* If {lean}`∑ r, φ r = 0`, transforming twice gives $`|W| \cdot t (-w)` at
the image of {lean}`w` under the canonical map $`W \to W^{\vee\vee}`. -/
theorem fourierTransform_fourierTransform_eval [Fintype (Module.Dual k W)] (hφ : ∑ r, φ r = 0)
    (t : W → Λ) (w : W) :
    φ.fourierTransform (φ.fourierTransform t) (Module.Dual.eval k W w) =
      Fintype.card W * t (-w) := by
  classical
  simp only [fourierTransform_apply, Module.Dual.eval_apply, sum_mul, mul_assoc,
    ← map_add_eq_mul, ← map_add]
  rw [sum_comm]
  simp only [← mul_sum, sum_dual_apply_eq_ite hφ, mul_ite, mul_zero, add_eq_zero_iff_eq_neg,
    sum_ite_eq', mem_univ, ite_true]
  ring

/-- *Fourier inversion from the dual side.* If {lean}`∑ r, φ r = 0`, transforming
$`w \mapsto \mathfrak{F}_{W^\vee}(t')(\operatorname{eval}(-w))` gives back $`|W| \cdot t'`. -/
theorem fourierTransform_fourierTransform_comp_eval_neg [Fintype (Module.Dual k W)]
    (hφ : ∑ r, φ r = 0) (t' : Module.Dual k W → Λ) (w' : Module.Dual k W) :
    φ.fourierTransform (fun w ↦ φ.fourierTransform t' (Module.Dual.eval k W (-w))) w' =
      Fintype.card W * t' w' := by
  classical
  simp only [fourierTransform_apply, Module.Dual.eval_apply, sum_mul, mul_assoc]
  rw [sum_comm]
  have h (x : Module.Dual k W) :
      ∑ w, φ (x (-w)) * φ (w' w) = if x = w' then (Fintype.card W : Λ) else 0 := by
    simp only [map_neg, ← map_add_eq_mul, neg_add_eq_sub, ← LinearMap.sub_apply,
      sum_comp_eq_ite hφ, sub_eq_zero, eq_comm]
  simp only [← mul_sum, h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- *Plancherel.* If {lean}`∑ r, φ r = 0`, then
$`\sum_{w'} \mathfrak{F}(t_1)(w') \, \mathfrak{F}(t_2)(w') = |W| \cdot \sum_{w} t_1(w) \, t_2(-w)`.
-/
theorem sum_fourierTransform_mul_fourierTransform [Fintype (Module.Dual k W)]
    (hφ : ∑ r, φ r = 0) (t₁ t₂ : W → Λ) :
    ∑ w', φ.fourierTransform t₁ w' * φ.fourierTransform t₂ w' =
      Fintype.card W * ∑ w, t₁ w * t₂ (-w) := by
  have h (v : W) :
      ∑ w', φ.fourierTransform t₁ w' * φ (w' v) = Fintype.card W * t₁ (-v) := by
    rw [← fourierTransform_fourierTransform_eval hφ,
      fourierTransform_apply φ (φ.fourierTransform t₁)]
    simp only [Module.Dual.eval_apply]
  simp only [fourierTransform_apply φ t₂, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm _ (t₂ _), ← mul_sum, h]
  rw [← Equiv.sum_comp (Equiv.neg W)]
  simp only [Equiv.neg_apply, neg_neg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The transform of the indicator of a subspace {lean}`U` is $`|U|` times the indicator of its
annihilator $`U^\perp \subseteq W^\vee`. -/
theorem fourierTransform_indicator_submodule (hφ : ∑ r, φ r = 0) (U : Submodule k W) :
    φ.fourierTransform ((U : Set W).indicator 1) =
      (Nat.card U : Λ) • (U.dualAnnihilator : Set (Module.Dual k W)).indicator 1 := by
  classical
  ext w'
  have hsum :
      φ.fourierTransform ((U : Set W).indicator 1) w' = ∑ u : U, φ (w'.domRestrict U u) := by
    simp only [fourierTransform_apply, Set.indicator_apply, SetLike.mem_coe, Pi.one_apply,
      ite_mul, one_mul, zero_mul, ← sum_filter, LinearMap.domRestrict_apply]
    exact sum_subtype _ (by simp) _
  rw [hsum, Pi.smul_apply, Set.indicator_apply, smul_eq_mul]
  split_ifs with hw'
  · have h0 : w'.domRestrict U = 0 := by
      ext u
      exact (Submodule.mem_dualAnnihilator w').mp hw' u u.property
    simp [h0, Nat.card_eq_fintype_card]
  · have h0 : w'.domRestrict U ≠ 0 := fun h ↦ hw' <| (Submodule.mem_dualAnnihilator w').mpr
      fun u hu ↦ by simpa using LinearMap.congr_fun h ⟨u, hu⟩
    rw [sum_comp_eq_zero_of_ne_zero hφ h0, mul_zero]

/-- The transform of the constant function $`1` is $`|W|` times the indicator of $`0`. -/
theorem fourierTransform_one [DecidableEq (Module.Dual k W)] (hφ : ∑ r, φ r = 0) :
    φ.fourierTransform (1 : W → Λ) = Pi.single 0 (Fintype.card W : Λ) := by
  ext w'
  simpa [Pi.single_apply, Nat.card_eq_fintype_card, Set.indicator_apply] using
    congr_fun (fourierTransform_indicator_submodule hφ (⊤ : Submodule k W)) w'

variable [Fintype (Module.Dual k W)]

/-- *The finite Fourier transform as a linear equivalence.* If {lean}`∑ r, φ r = 0` and $`|W|` is a
unit of {lean}`Λ`, the transform is invertible, with inverse
$`t' \mapsto (w \mapsto |W|^{-1} \cdot \mathfrak{F}_{W^\vee}(t')(\operatorname{eval}(-w)))`. -/
noncomputable def fourierTransformEquiv (hφ : ∑ r, φ r = 0) (hW : IsUnit (Fintype.card W : Λ)) :
    (W → Λ) ≃ₗ[Λ] (Module.Dual k W → Λ) where
  __ := φ.fourierTransform
  invFun t' := (↑hW.unit⁻¹ : Λ) • fun w ↦ φ.fourierTransform t' (Module.Dual.eval k W (-w))
  left_inv t := by
    ext w
    simp only [LinearMap.toFun_eq_coe, Pi.smul_apply, smul_eq_mul,
      fourierTransform_fourierTransform_eval hφ, neg_neg, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  right_inv t' := by
    ext w'
    rw [LinearMap.toFun_eq_coe, map_smul, Pi.smul_apply, smul_eq_mul,
      fourierTransform_fourierTransform_comp_eval_neg hφ, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

/-- The linear equivalence {name}`fourierTransformEquiv` is the finite Fourier transform. -/
@[simp]
theorem coe_fourierTransformEquiv (hφ : ∑ r, φ r = 0) (hW : IsUnit (Fintype.card W : Λ)) :
    ⇑(fourierTransformEquiv hφ hW) = φ.fourierTransform :=
  (rfl)

/-- The inverse of the finite Fourier transform is
$`t' \mapsto (w \mapsto |W|^{-1} \cdot \mathfrak{F}_{W^\vee}(t')(\operatorname{eval}(-w)))`. -/
@[simp]
theorem fourierTransformEquiv_symm_apply (hφ : ∑ r, φ r = 0) (hW : IsUnit (Fintype.card W : Λ))
    (t' : Module.Dual k W → Λ) (w : W) :
    (fourierTransformEquiv hφ hW).symm t' w =
      ↑hW.unit⁻¹ * φ.fourierTransform t' (Module.Dual.eval k W (-w)) :=
  (rfl)

end Field

section Trace

/-! ### Extension of the base field -/

variable {Λ W : Type*} [CommSemiring Λ] [AddCommMonoid W] [Fintype W]

/-- *Restriction of scalars.* The transform of an {lean}`L`-module with respect to the character
$`\varphi \circ \operatorname{Tr}_{L/K}` of {lean}`L`, at a linear form {lean}`w'`, is the transform
of the underlying {lean}`K`-module with respect to {lean}`φ`, at the {lean}`K`-linear form
$`\operatorname{Tr}_{L/K} \circ w'`. -/
theorem fourierTransform_compAddMonoidHom_trace_apply {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Module L W] [Module K W] [IsScalarTower K L W] (φ : AddChar K Λ) (t : W → Λ)
    (w' : Module.Dual L W) :
    (φ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom).fourierTransform t w' =
      φ.fourierTransform t (Algebra.trace K L ∘ₗ w'.restrictScalars K) := by
  simp [fourierTransform_apply]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (φ : AddChar K Λ)

/-- *Restriction of scalars, from the {lean}`K`-side.* For a finite separable extension $`L / K`,
the transform of the underlying {lean}`K`-module with respect to {lean}`φ`, at a {lean}`K`-linear
form {lean}`μ`, is the transform over {lean}`L` with respect to
$`\varphi \circ \operatorname{Tr}_{L/K}`, at the {lean}`L`-linear form whose trace is {lean}`μ`. -/
@[simp]
theorem fourierTransform_compAddMonoidHom_trace_dualTransferEquiv_symm [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Module L W] [Module K W] [IsScalarTower K L W] (t : W → Λ)
    (μ : Module.Dual K W) :
    (φ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom).fourierTransform t
        (((Algebra.trace K L).dualTransferEquiv (M := W)).symm μ) =
      φ.fourierTransform t μ := by
  simp [fourierTransform_apply]

/-- *Orthogonality after extension of the base field.* If {lean}`∑ r, φ r = 0` over a finite field
{lean}`K`, the character $`\varphi \circ \operatorname{Tr}_{L/K}` of a finite extension {lean}`L`
also sums to zero. Inversion, Plancherel and the transforms of indicators of subspaces therefore
hold over {lean}`L` for $`\varphi \circ \operatorname{Tr}_{L/K}`. -/
theorem sum_compAddMonoidHom_trace_eq_zero [Fintype K] [Fintype L] (hφ : ∑ r, φ r = 0) :
    ∑ x : L, φ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom x = 0 := by
  have : FiniteDimensional K L := .of_finite
  exact sum_comp_eq_zero_of_ne_zero hφ (Algebra.trace_ne_zero K L)

end Trace

/-- *Comparison with {name}`ZMod.dft`.* For the standard character of {lean}`ZMod N`, the finite
Fourier transform at the linear form $`x \mapsto k \cdot x` is Mathlib's discrete Fourier transform
at $`-k`. -/
theorem fourierTransform_stdAddChar_mul {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (k : ZMod N) :
    ZMod.stdAddChar.fourierTransform Φ (LinearMap.mul (ZMod N) (ZMod N) k) = ZMod.dft Φ (-k) := by
  simp [fourierTransform_apply, ZMod.dft_apply, mul_comm]

end AddChar
