/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Free
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Chirality
-- Private: the trace of a restriction and the orthogonality criterion for `Q` are used only
-- inside proofs.
import Mathlib.LinearAlgebra.PID
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford map from self-dual two-forms to trace-free endomorphisms of $`W^+`

Let $`V` be an oriented real inner product space of dimension four, $`Q(v) = -\|v\|^2`, and let $`W`
be a finite-dimensional complex inner product space carrying a real algebra map
$`\rho : \operatorname{CliffordAlgebra}(Q) \to \operatorname{End}_{\mathbb{C}}(W)` whose generators
act skew-adjointly, $`c(v)^* = -c(v)`: a Hermitian Clifford module, such as the spinors of a
$`\mathrm{Spin}^c` structure. The chirality element $`\Gamma` ({name}`CliffordAlgebra.chirality`)
splits off the positive half-spinors $`W^+ = \{\psi \mid \Gamma \psi = \psi\}`
({name}`CliffordAlgebra.positiveHalfSpinors`), and two-forms preserve $`W^+` because they commute
with $`\Gamma`.

The *Clifford map* sends an imaginary two-form $`i\alpha`, $`\alpha \in \bigwedge^2 V`, to the
endomorphism $`C(i\alpha) = i c_2(\alpha)` of $`W^+`, where $`c_2` =
{name}`CliffordAlgebra.bivectorExterior` applied to $`Q`. Here it is indexed by the real form
$`\alpha` ({forward}`TauCeti.SeibergWitten.cliffordRestriction`). Each $`C(i\alpha)` is self-adjoint
and trace free, anti-self-dual forms act by zero, and the $`C(i\alpha)` satisfy the Clifford
relation
$`C(i\alpha) C(i\beta) + C(i\beta) C(i\alpha) = 2 (\langle \alpha, \beta \rangle + \langle \star\alpha, \beta \rangle)`.
Taking traces gives the Hilbert–Schmidt normalization
$`\operatorname{tr}(C(i\alpha)^* C(i\beta)) = 4 \langle \alpha, \beta \rangle` for self-dual
$`\alpha` when $`W^+` has complex dimension two. As both spaces have real dimension three, $`C` is
then a real isomorphism from the self-dual two-forms $`\Lambda^+` onto the trace-free self-adjoint
endomorphisms of $`W^+` ({forward}`TauCeti.SeibergWitten.cliffordRestrictionEquiv`). This is the
identification through which the curvature equation $`F_A^+ = q(\psi) + \eta` of the Seiberg–Witten
equations compares a self-dual two-form with the quadratic endomorphism $`q(\psi)` of a positive
spinor.

The real Hilbert–Schmidt pairing $`\operatorname{Re} \operatorname{tr}(T^* U)` on all complex
endomorphisms of $`W^+` gives $`C` an adjoint $`\tau = C^*`
({forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint`), defined on every endomorphism. In
complex dimension two, {forward_lean}`C* C = 4` and $`C C^*` is $`4` times the orthogonal projection
onto the trace-free self-adjoint endomorphisms, so $`\tau / 4` inverts $`C` there. The operator norm
of $`C` is $`\|C(i\alpha)\| = \sqrt{2} \|\alpha\|` on self-dual forms.

## Main definitions

* {forward}`TauCeti.SeibergWitten.cliffordRestriction` applied to o and ρ: the real-linear map
  $`\alpha \mapsto C(i\alpha) = i c_2(\alpha)` from two-forms to endomorphisms of $`W^+`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionEquiv`: in complex dimension two, the
  restriction of $`C` to self-dual two-forms, as an isomorphism onto
  {name}`TauCeti.traceFreeSelfAdjoint` of $`W^+`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint` applied to o, ρ and hkl: the adjoint
  $`\tau = C^*`, a continuous real-linear map from the complex endomorphisms of $`W^+` to the
  self-dual two-forms.

## Main results

* {forward}`TauCeti.SeibergWitten.isSelfAdjoint_cliffordRestriction`,
  {forward}`TauCeti.SeibergWitten.trace_cliffordRestriction`,
  {forward}`TauCeti.SeibergWitten.cliffordRestriction_mem_traceFreeSelfAdjoint`: $`C(i\alpha)` is
  self-adjoint and trace free.
* {forward}`TauCeti.SeibergWitten.cliffordRestriction_hodgeStar`: $`C(i \star\alpha) = C(i\alpha)`,
  so anti-self-dual forms act by zero on $`W^+`
  ({forward}`TauCeti.SeibergWitten.cliffordRestriction_eq_zero_of_hodgeStar_eq_neg`).
* {forward}`TauCeti.SeibergWitten.coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero`:
  $`C(i (a \land b)) = i c(a) c(b)` on $`W^+` for orthogonal $`a` and $`b`.
* {forward}`TauCeti.SeibergWitten.cliffordRestriction_mul_add_swap`: the Clifford relation of $`C`.
* {forward}`TauCeti.SeibergWitten.trace_cliffordRestriction_mul`:
  $`\operatorname{tr}(C(i\alpha) C(i\beta)) = (\langle \alpha, \beta \rangle + \langle \star\alpha, \beta \rangle) \dim W^+`,
  and {forward}`TauCeti.SeibergWitten.trace_adjoint_cliffordRestriction_mul_of_hodgeStar_eq_self`:
  the Hilbert–Schmidt normalization
  $`\operatorname{tr}(C(i\alpha)^* C(i\beta)) = 4 \langle \alpha, \beta \rangle`.
* {forward}`TauCeti.SeibergWitten.cliffordRestriction_eq_zero_iff_of_hodgeStar_eq_self`: $`C` is
  faithful on self-dual forms when $`W^+ \ne 0`.
* {forward}`TauCeti.SeibergWitten.norm_cliffordRestriction_of_hodgeStar_eq_self`,
  {forward}`TauCeti.SeibergWitten.norm_cliffordRestriction_coe`:
  $`\|C(i\alpha)\| = \sqrt{2} \|\alpha\|` for self-dual $`\alpha` when $`W^+ \ne 0`.
* {forward}`TauCeti.SeibergWitten.inner_cliffordRestrictionAdjoint_left`,
  {forward}`TauCeti.SeibergWitten.re_trace_adjoint_mul_cliffordRestriction`: the adjunction
  $`\langle \tau T, \beta \rangle = \operatorname{Re} \operatorname{tr}(T C(i\beta)) = \operatorname{Re} \operatorname{tr}(T^* C(i\beta))`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint_smul_one`,
  {forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint_one`: $`\tau(c \operatorname{Id}) = 0`,
  in particular $`\tau(\operatorname{Id}) = 0`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint_cliffordRestriction`:
  {forward_lean}`C* C = 4`, and
  {forward}`TauCeti.SeibergWitten.cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart`:
  $`C(i \tau(T)) = 2 (T + T^*)_0`, so $`C C^* = 4` on trace-free self-adjoint endomorphisms
  ({forward (full := TauCeti.SeibergWitten.cliffordRestriction_cliffordRestrictionAdjoint_of_mem_traceFreeSelfAdjoint)}`cliffordRestriction_cliffordRestrictionAdjoint_of_mem_traceFreeSelfAdjoint`).

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§4.1.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5 and Chapter IV, §1.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module
open scoped RealInnerProductSpace InnerProductSpace

/-! ### The Clifford map -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The Clifford action of a two-form, restricted to the positive half-spinors. -/
private def restrictBivector (x : ⋀[ℝ]^2 V) : Module.End ℂ (positiveHalfSpinors o ρ) :=
  (ρ (bivectorExterior Q x)).restrict
    (mapsTo_positiveHalfSpinors o ρ (commute_chirality_bivectorExterior (Q := Q) o x))

private theorem coe_restrictBivector_apply (x : ⋀[ℝ]^2 V) (ψ : positiveHalfSpinors o ρ) :
    (restrictBivector o ρ x ψ : W) = ρ (bivectorExterior Q x) ψ := rfl

variable [FiniteDimensional ℂ W]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- *The Clifford map* $`C` of the positive half-spinors, indexed by real two-forms: it sends
$`\alpha` to $`C(i \alpha) = i c_2(\alpha)` restricted to $`W^+`. -/
def cliffordRestriction :
    ⋀[ℝ]^2 V →ₗ[ℝ] (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) where
  toFun x := Complex.I • LinearMap.toContinuousLinearMap (restrictBivector o ρ x)
  map_add' x y := by
    ext ψ
    simp [coe_restrictBivector_apply]
  map_smul' r x := by
    ext ψ
    simp [coe_restrictBivector_apply, smul_comm Complex.I]

/-- $`C(i\alpha) \psi = i c_2(\alpha) \psi` for a positive half-spinor {lean}`ψ`. -/
@[simp]
theorem coe_cliffordRestriction_apply (x : ⋀[ℝ]^2 V) (ψ : positiveHalfSpinors o ρ) :
    (cliffordRestriction o ρ x ψ : W) = Complex.I • ρ (bivectorExterior Q x) ψ :=
  (rfl)

private theorem coe_cliffordRestriction (x : ⋀[ℝ]^2 V) :
    (cliffordRestriction o ρ x : Module.End ℂ (positiveHalfSpinors o ρ)) =
      Complex.I • restrictBivector o ρ x := rfl

section SelfAdjoint

variable {ρ}
include hρ

/-- If the generators act skew-adjointly, $`c(v)^* = -c(v)`, then $`C(i\alpha)` is self-adjoint. -/
theorem isSelfAdjoint_cliffordRestriction (x : ⋀[ℝ]^2 V) :
    IsSelfAdjoint (cliffordRestriction o ρ x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  simp only [ContinuousLinearMap.coe_coe, Submodule.coe_inner, coe_cliffordRestriction_apply,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  rw [← LinearMap.adjoint_inner_left, adjoint_map_bivectorExterior hρ, LinearMap.neg_apply,
    inner_neg_left]
  ring

end SelfAdjoint

section Form

include hQ

/-- On the wedge of two orthogonal vectors the Clifford map is a product of Clifford
multiplications: $`C(i (a \land b)) \psi = i c(a) c(b) \psi` when {lean}`⟪a, b⟫ = 0`. -/
theorem coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero {a b : V} (h : ⟪a, b⟫ = 0)
    (ψ : positiveHalfSpinors o ρ) :
    (cliffordRestriction o ρ (exteriorPower.ιMulti ℝ 2 ![a, b]) ψ : W) =
      Complex.I • ρ (ι Q a * ι Q b) ψ := by
  rw [coe_cliffordRestriction_apply, bivectorExterior_apply_ιMulti,
    bivector_eq_ι_mul_ι_of_isOrtho Q ((QuadraticMap.isOrtho_iff_inner_eq_zero hQ).2 h)]

/-- *The Clifford relation of $`C`*:
$`C(i\alpha) C(i\beta) + C(i\beta) C(i\alpha) = 2 (\langle \alpha, \beta \rangle + \langle \star\alpha, \beta \rangle)`.
-/
theorem cliffordRestriction_mul_add_swap (hkl : 2 + 2 = finrank ℝ V) (x y : ⋀[ℝ]^2 V) :
    cliffordRestriction o ρ x * cliffordRestriction o ρ y +
        cliffordRestriction o ρ y * cliffordRestriction o ρ x =
      ((2 * (⟪x, y⟫ + ⟪o.hodgeStar hkl x, y⟫) : ℝ) : ℂ) • 1 := by
  ext ψ
  have hψ := mem_positiveHalfSpinors.1 ψ.property
  have h := congrArg (fun a ↦ ρ a (ψ : W))
    (bivectorExterior_mul_bivectorExterior_add_swap o hQ hkl x y)
  simp only [map_add, map_mul, map_sub, map_smul, AlgHom.commutes, LinearMap.add_apply,
    mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, hψ,
    Module.algebraMap_end_apply] at h
  simp only [add_apply, mul_apply_eq_comp, Submodule.coe_add,
    coe_cliffordRestriction_apply, map_smul, smul_smul, Complex.I_mul_I, ← smul_add, h,
    smul_apply, one_apply_eq_self, Submodule.coe_smul]
  module

private theorem trace_restrictBivector (x : ⋀[ℝ]^2 V) :
    LinearMap.trace ℂ _ (restrictBivector o ρ x) = 0 := by
  have hkl : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  -- `(c₂(α) + c₂(⋆α)) / 2 = (1 + Γ) c₂(α) / 2` maps `W` into `W⁺` and agrees with `c₂(α)` there, so
  -- the trace of `c₂(α)` on `W⁺` is that of `(c₂(α) + c₂(⋆α)) / 2` on `W`.
  set a := (2⁻¹ : ℝ) • (bivectorExterior Q x + bivectorExterior Q (o.hodgeStar hkl x))
  have ha : a = (2⁻¹ : ℝ) • (1 + chirality Q o) * bivectorExterior Q x := by
    simp only [a]
    rw [bivectorExterior_hodgeStar o hQ hkl, smul_mul_assoc, add_mul, one_mul]
  -- `Γ (1 + Γ) = 1 + Γ`, so `Γ a = a`.
  have hΓ : chirality Q o * a = a := by
    simp [ha, ← mul_assoc, mul_add, chirality_mul_self o hQ, add_comm]
  have hmem (w : W) : ρ a w ∈ positiveHalfSpinors o ρ := by
    rw [mem_positiveHalfSpinors, ← mul_apply_eq_comp, ← map_mul, hΓ]
  have hres : restrictBivector o ρ x = (ρ a).restrict (fun w _ ↦ hmem w) := by
    ext ψ
    have hψ := mem_positiveHalfSpinors.1 ψ.property
    simp [coe_restrictBivector_apply, ha, add_mul,
      (commute_chirality_bivectorExterior (Q := Q) o x).eq, hψ]
    module
  rw [hres, LinearMap.trace_restrict_eq_of_forall_mem _ (ρ a) hmem]
  simp [a, trace_map_bivectorExterior]

/-- *$`C(i\alpha)` is trace free* on $`W^+`. -/
@[simp]
theorem trace_cliffordRestriction (x : ⋀[ℝ]^2 V) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ) (cliffordRestriction o ρ x) = 0 := by
  rw [coe_cliffordRestriction, map_smul, trace_restrictBivector o ρ hQ, smul_zero]

/-- The trace pairing of the Clifford map:
$`\operatorname{tr}(C(i\alpha) C(i\beta)) = (\langle \alpha, \beta \rangle + \langle \star\alpha, \beta \rangle) \dim W^+`.
-/
theorem trace_cliffordRestriction_mul (hkl : 2 + 2 = finrank ℝ V) (x y : ⋀[ℝ]^2 V) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (cliffordRestriction o ρ x * cliffordRestriction o ρ y) =
      ((⟪x, y⟫ + ⟪o.hodgeStar hkl x, y⟫ : ℝ) : ℂ) * finrank ℂ (positiveHalfSpinors o ρ) := by
  -- By cyclicity, twice the trace is the trace of the anticommutator.
  have h := congrArg (LinearMap.trace ℂ (positiveHalfSpinors o ρ) ∘ ContinuousLinearMap.toLinearMap)
    (cliffordRestriction_mul_add_swap o ρ hQ hkl x y)
  simp only [Function.comp_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_mul, map_add, LinearMap.trace_mul_comm ℂ
      (cliffordRestriction o ρ y : Module.End ℂ (positiveHalfSpinors o ρ)),
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one, map_smul,
    LinearMap.trace_one, smul_eq_mul] at h
  push_cast at h ⊢
  linear_combination h / 2

/-- Only the self-dual part of a two-form acts on $`W^+`, so $`\alpha` and $`\star\alpha` act alike:
$`C(i \star\alpha) = C(i\alpha)`. -/
@[simp]
theorem cliffordRestriction_hodgeStar (hkl : 2 + 2 = finrank ℝ V) (x : ⋀[ℝ]^2 V) :
    cliffordRestriction o ρ (o.hodgeStar hkl x) = cliffordRestriction o ρ x := by
  -- `c₂(⋆α) = Γ c₂(α) = c₂(α) Γ`, and `Γ` fixes `W⁺`.
  ext ψ
  have hψ := mem_positiveHalfSpinors.1 ψ.property
  rw [coe_cliffordRestriction_apply, coe_cliffordRestriction_apply,
    bivectorExterior_hodgeStar o hQ hkl, (commute_chirality_bivectorExterior o x).eq, map_mul,
    mul_apply_eq_comp, hψ]

/-- Anti-self-dual two-forms act by zero on $`W^+`: $`C(i\alpha) = 0` when $`\star\alpha = -\alpha`.
-/
theorem cliffordRestriction_eq_zero_of_hodgeStar_eq_neg (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) : cliffordRestriction o ρ x = 0 := by
  have h := cliffordRestriction_hodgeStar o ρ hQ hkl x
  rw [hx, map_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- A self-dual two-form squares to $`2 \|\alpha\|^2` under the Clifford map:
$`C(i\alpha)^2 = 2 \|\alpha\|^2`. -/
theorem cliffordRestriction_mul_self_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) :
    cliffordRestriction o ρ x * cliffordRestriction o ρ x = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h := cliffordRestriction_mul_add_swap o ρ hQ hkl x x
  rw [hx, real_inner_self_eq_norm_sq, ← two_smul ℂ] at h
  rw [← smul_right_injective _ (two_ne_zero (α := ℂ)) |>.eq_iff, h, smul_smul]
  push_cast
  ring_nf

/-- The Clifford map is faithful on self-dual two-forms: if $`W^+ \ne 0` and
$`\star\alpha = \alpha`, then $`C(i\alpha) = 0` only for $`\alpha = 0`. -/
theorem cliffordRestriction_eq_zero_iff_of_hodgeStar_eq_self [Nontrivial (positiveHalfSpinors o ρ)]
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) :
    cliffordRestriction o ρ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hsq := cliffordRestriction_mul_self_of_hodgeStar_eq_self o ρ hQ hkl hx
  -- Evaluate `C(iα)² = 2 ‖α‖²` on a nonzero positive spinor.
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : positiveHalfSpinors o ρ)
  have hsqψ := congrArg (· ψ) hsq
  simp only [h, zero_mul, zero_apply, smul_apply, one_apply_eq_self] at hsqψ
  simpa [hψ] using hsqψ.symm

variable {ρ}
include hρ

/-- *The Hilbert–Schmidt normalization of the Clifford map*: on a positive half-spinor space of
complex dimension two,
$`\operatorname{tr}(C(i\alpha)^* C(i\beta)) = 4 \langle \alpha, \beta \rangle` for self-dual
$`\alpha`. -/
theorem trace_adjoint_cliffordRestriction_mul_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x)
    (y : ⋀[ℝ]^2 V) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint (cliffordRestriction o ρ x) *
          cliffordRestriction o ρ y) =
      4 * ⟪x, y⟫ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_cliffordRestriction o hρ x).star_eq,
    trace_cliffordRestriction_mul o ρ hQ hkl, hx, h₂]
  push_cast
  ring

/-- $`C(i\alpha)` is a trace-free self-adjoint endomorphism of $`W^+`. -/
theorem cliffordRestriction_mem_traceFreeSelfAdjoint (x : ⋀[ℝ]^2 V) :
    cliffordRestriction o ρ x ∈ traceFreeSelfAdjoint (positiveHalfSpinors o ρ) :=
  mem_traceFreeSelfAdjoint.2
    ⟨isSelfAdjoint_cliffordRestriction o hρ x, trace_cliffordRestriction o ρ hQ x⟩

/-- The Clifford map on self-dual two-forms, with values in the trace-free self-adjoint
endomorphisms of $`W^+`. -/
private def cliffordSelfDual (hkl : 2 + 2 = finrank ℝ V) :
    Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 →ₗ[ℝ]
      traceFreeSelfAdjoint (positiveHalfSpinors o ρ) :=
  ((cliffordRestriction o ρ).domRestrict _).codRestrict _ fun x ↦
    cliffordRestriction_mem_traceFreeSelfAdjoint o hQ hρ x

private theorem bijective_cliffordSelfDual (hkl : 2 + 2 = finrank ℝ V)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) :
    Function.Bijective (cliffordSelfDual o hQ hρ hkl) := by
  have : Nontrivial (positiveHalfSpinors o ρ) := Module.nontrivial_of_finrank_eq_succ h₂
  have : FiniteDimensional ℝ (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :=
    Module.Finite.trans ℂ _
  -- `C` is injective on `Λ⁺` by faithfulness, and both sides have real dimension three.
  have hinj : Function.Injective (cliffordSelfDual o hQ hρ hkl) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
    exact (cliffordRestriction_eq_zero_iff_of_hodgeStar_eq_self o ρ hQ hkl
      (o.hodgeStar_coe_of_mem_eigenspace_one hkl x)).1
      (congrArg Subtype.val hx)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [finrank_traceFreeSelfAdjoint, h₂, o.finrank_eigenspace_hodgeStar_one_of_finrank_eq_four hkl]
  rfl

/-- *The Clifford isomorphism*
$`C : i\Lambda^+ \simeq \{T : W^+ \to W^+ \mid T^* = T, \operatorname{tr} T = 0\}`, indexed by real
self-dual two-forms, on a positive half-spinor space of complex dimension two: it sends $`\alpha` to
$`C(i\alpha) = i c_2(\alpha)`. -/
def cliffordRestrictionEquiv (hkl : 2 + 2 = finrank ℝ V)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) :
    Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 ≃ₗ[ℝ]
      traceFreeSelfAdjoint (positiveHalfSpinors o ρ) :=
  LinearEquiv.ofBijective (cliffordSelfDual o hQ hρ hkl)
    (bijective_cliffordSelfDual o hQ hρ hkl h₂)

/-- The Clifford isomorphism sends a self-dual $`\alpha` to $`C(i\alpha)`. -/
@[simp]
theorem coe_cliffordRestrictionEquiv_apply (hkl : 2 + 2 = finrank ℝ V)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (x : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    (cliffordRestrictionEquiv o hQ hρ hkl h₂ x :
        positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) =
      cliffordRestriction o ρ x :=
  (rfl)

/-! ### The norm of the Clifford map -/

/-- $`C(i\alpha)` scales the norm of every positive half-spinor by $`\sqrt{2} \|\alpha\|` when
$`\alpha` is self-dual. -/
theorem norm_cliffordRestriction_apply_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) (ψ : positiveHalfSpinors o ρ) :
    ‖cliffordRestriction o ρ x ψ‖ = √2 * ‖x‖ * ‖ψ‖ := by
  set C := cliffordRestriction o ρ x
  have hsym : ⟪C ψ, C ψ⟫_ℂ = ⟪ψ, C (C ψ)⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_cliffordRestriction o hρ x) ψ (C ψ)
  have hsq : C (C ψ) = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) • ψ := by
    simpa using congrArg (· ψ) (cliffordRestriction_mul_self_of_hodgeStar_eq_self o ρ hQ hkl hx)
  -- `‖C ψ‖² = ⟪ψ, C² ψ⟫ = 2 ‖α‖² ‖ψ‖²`.
  have h : ‖C ψ‖ ^ 2 = (√2 * ‖x‖ * ‖ψ‖) ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, hsym, hsq]
    simp [inner_smul_right, mul_pow, ← Complex.ofReal_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- *The operator norm of the Clifford map*: $`\|C(i\alpha)\| = \sqrt{2} \|\alpha\|` for self-dual
$`\alpha`, when $`W^+ \ne 0`. -/
theorem norm_cliffordRestriction_of_hodgeStar_eq_self [Nontrivial (positiveHalfSpinors o ρ)]
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) :
    ‖cliffordRestriction o ρ x‖ = √2 * ‖x‖ := by
  have happly := norm_cliffordRestriction_apply_of_hodgeStar_eq_self o hQ hρ hkl hx
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦
    (happly ψ).le) ?_
  -- Test the operator norm against a nonzero positive half-spinor.
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : positiveHalfSpinors o ρ)
  have := (cliffordRestriction o ρ x).le_opNorm ψ
  rw [happly] at this
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 hψ)

/-- $`\|C(i\alpha)\| = \sqrt{2} \|\alpha\|` for every form $`\alpha` of the self-dual eigenspace,
when $`W^+ \ne 0`. -/
theorem norm_cliffordRestriction_coe [Nontrivial (positiveHalfSpinors o ρ)]
    (hkl : 2 + 2 = finrank ℝ V)
    (x : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ‖cliffordRestriction o ρ x‖ = √2 * ‖x‖ :=
  norm_cliffordRestriction_of_hodgeStar_eq_self o hQ hρ hkl
    (o.hodgeStar_coe_of_mem_eigenspace_one hkl x)

end Form

/-! ### The adjoint of the Clifford map -/

/-- Instance search does not find this instance for the endomorphisms of the submodule $`W^+`, so it
is obtained from the generic one. -/
private theorem continuousSMul_real_end (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : ContinuousSMul ℝ (E →L[ℂ] E) :=
  inferInstance

/-- The real trace pairing $`\beta \mapsto \operatorname{Re} \operatorname{tr}(T C(i\beta))` of an
endomorphism {lean}`T` of $`W^+` with the Clifford map on self-dual forms. -/
private def tracePairing (hkl : 2 + 2 = finrank ℝ V)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    StrongDual ℝ (Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :=
  LinearMap.toContinuousLinearMap <|
    Complex.reLm ∘ₗ (LinearMap.trace ℂ (positiveHalfSpinors o ρ)).restrictScalars ℝ ∘ₗ
      (ContinuousLinearMap.coeLM ℂ).restrictScalars ℝ ∘ₗ
      (ContinuousLinearMap.compL ℂ _ _ _ T).toLinearMap.restrictScalars ℝ ∘ₗ
      cliffordRestriction o ρ ∘ₗ
      (Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1).subtype

private theorem tracePairing_apply (hkl : 2 + 2 = finrank ℝ V)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (β : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    tracePairing o ρ hkl T β =
      (LinearMap.trace ℂ (positiveHalfSpinors o ρ) (T * cliffordRestriction o ρ β)).re :=
  rfl

/-- *The adjoint $`\tau = C^*` of the Clifford map* for the real Hilbert–Schmidt pairing
$`\operatorname{Re} \operatorname{tr}(T^* U)` on the complex endomorphisms of $`W^+`: the self-dual
form $`\tau T` is characterized by
$`\langle \tau T, \beta \rangle = \operatorname{Re} \operatorname{tr}(T C(i\beta))`
({forward}`inner_cliffordRestrictionAdjoint_left`), which is
$`\operatorname{Re} \operatorname{tr}(T^* C(i\beta))` when the generators act skew-adjointly
({forward}`re_trace_adjoint_mul_cliffordRestriction`). As for $`C`, the imaginary two-form
$`i \tau(T)` is indexed by the real form $`\tau(T)`. -/
def cliffordRestrictionAdjoint (hkl : 2 + 2 = finrank ℝ V) :
    (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →L[ℝ]
      Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  haveI : FiniteDimensional ℝ (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :=
    Module.Finite.trans ℂ _
  haveI := continuousSMul_real_end (positiveHalfSpinors o ρ)
  LinearMap.toContinuousLinearMap
    { toFun T := (InnerProductSpace.toDual ℝ _).symm (tracePairing o ρ hkl T)
      map_add' T U := ext_inner_right ℝ fun β ↦ by
        simp [InnerProductSpace.toDual_symm_apply, inner_add_left, tracePairing_apply, add_mul]
      map_smul' r T := ext_inner_right ℝ fun β ↦ by
        rw [real_inner_smul_left]
        simp [InnerProductSpace.toDual_symm_apply, tracePairing_apply] }

/-- The defining property of the adjoint of the Clifford map:
$`\langle \tau T, \beta \rangle = \operatorname{Re} \operatorname{tr}(T C(i\beta))`. -/
theorem inner_cliffordRestrictionAdjoint_left (hkl : 2 + 2 = finrank ℝ V)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (β : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ⟪cliffordRestrictionAdjoint o ρ hkl T, β⟫ =
      (LinearMap.trace ℂ (positiveHalfSpinors o ρ) (T * cliffordRestriction o ρ β)).re := by
  simp [cliffordRestrictionAdjoint, InnerProductSpace.toDual_symm_apply, tracePairing_apply]

section AdjointSelfAdjoint

variable {ρ}
include hρ

/-- $`\tau` is the adjoint of $`C` for the real Hilbert–Schmidt pairing:
$`\operatorname{Re} \operatorname{tr}(T^* C(i\beta)) = \langle \tau T, \beta \rangle`. -/
theorem re_trace_adjoint_mul_cliffordRestriction (hkl : 2 + 2 = finrank ℝ V)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (β : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    (LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint T * cliffordRestriction o ρ β)).re =
      ⟪cliffordRestrictionAdjoint o ρ hkl T, β⟫ := by
  -- `T* C(iβ) = (C(iβ) T)*`, as `C(iβ)` is self-adjoint.
  have h : ContinuousLinearMap.adjoint (cliffordRestriction o ρ β * T) =
      ContinuousLinearMap.adjoint T * cliffordRestriction o ρ β := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul,
      (isSelfAdjoint_cliffordRestriction o hρ β).star_eq, ContinuousLinearMap.star_eq_adjoint]
  rw [inner_cliffordRestrictionAdjoint_left, ← ContinuousLinearMap.toLinearMap_mul, ← h,
    ContinuousLinearMap.trace_adjoint]
  simp [LinearMap.trace_mul_comm]

end AdjointSelfAdjoint

section AdjointForm

include hQ

/-- $`\tau` kills the complex scalars: $`\tau(c \operatorname{Id}) = 0`. -/
@[simp]
theorem cliffordRestrictionAdjoint_smul_one (hkl : 2 + 2 = finrank ℝ V) (c : ℂ) :
    cliffordRestrictionAdjoint o ρ hkl (c • 1) = 0 :=
  ext_inner_right ℝ fun β ↦ by
    rw [inner_cliffordRestrictionAdjoint_left]
    simp [trace_cliffordRestriction o ρ hQ]

/-- $`\tau` kills the scalars: $`\tau(\operatorname{Id}) = 0`. -/
@[simp]
theorem cliffordRestrictionAdjoint_one (hkl : 2 + 2 = finrank ℝ V) :
    cliffordRestrictionAdjoint o ρ hkl 1 = 0 := by
  simpa using cliffordRestrictionAdjoint_smul_one o ρ hQ hkl 1

/-- {forward_lean}`C* C = 4`: on a positive half-spinor space of complex dimension two,
$`\tau(C(i\alpha)) = 4 \alpha` for self-dual {lean}`α`. -/
theorem cliffordRestrictionAdjoint_cliffordRestriction (hkl : 2 + 2 = finrank ℝ V)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (α : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionAdjoint o ρ hkl (cliffordRestriction o ρ α) = (4 : ℝ) • α :=
  ext_inner_right ℝ fun β ↦ by
    rw [inner_cliffordRestrictionAdjoint_left, trace_cliffordRestriction_mul o ρ hQ hkl,
      o.hodgeStar_coe_of_mem_eigenspace_one hkl α, h₂]
    simp [real_inner_smul_left]
    ring

variable {ρ}
include hρ

/-- $`C C^* = 4` on the trace-free self-adjoint endomorphisms: on a positive half-spinor space of
complex dimension two, $`C(i \tau(T)) = 4 T` when $`T^* = T` and $`\operatorname{tr} T = 0`. -/
theorem cliffordRestriction_cliffordRestrictionAdjoint_of_mem_traceFreeSelfAdjoint
    (hkl : 2 + 2 = finrank ℝ V) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    {T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ}
    (hT : T ∈ traceFreeSelfAdjoint (positiveHalfSpinors o ρ)) :
    cliffordRestriction o ρ (cliffordRestrictionAdjoint o ρ hkl T) = (4 : ℝ) • T := by
  obtain ⟨α, hα⟩ := (cliffordRestrictionEquiv o hQ hρ hkl h₂).surjective ⟨T, hT⟩
  have hT' : cliffordRestriction o ρ α = T :=
    (coe_cliffordRestrictionEquiv_apply o hQ hρ hkl h₂ α).symm.trans (congrArg Subtype.val hα)
  rw [← hT', cliffordRestrictionAdjoint_cliffordRestriction o ρ hQ hkl h₂, Submodule.coe_smul,
    map_smul]

/-- $`C C^*` is $`4` times the orthogonal projection onto the trace-free self-adjoint endomorphisms:
on a positive half-spinor space of complex dimension two,
$`C(i \tau(T)) = 2 (T + T^*)_0 = 4 ((T + T^*) / 2)_0`, where $`U_0` is the trace-free part of $`U`.
-/
theorem cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart
    (hkl : 2 + 2 = finrank ℝ V) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ (cliffordRestrictionAdjoint o ρ hkl T) =
      (2 : ℝ) • traceFreePart ℂ (positiveHalfSpinors o ρ) (T + ContinuousLinearMap.adjoint T) := by
  set P := traceFreePart ℂ (positiveHalfSpinors o ρ) (T + ContinuousLinearMap.adjoint T)
    with hPdef
  have hP : P ∈ traceFreeSelfAdjoint (positiveHalfSpinors o ρ) := by
    have := IsSelfAdjoint.add_star_self T
    rw [ContinuousLinearMap.star_eq_adjoint] at this
    exact this.traceFreePart_mem
  -- `P` pairs with every `C(iβ)` as `T + T*` does, hence as `2 T` does.
  have hτ : cliffordRestrictionAdjoint o ρ hkl P =
      cliffordRestrictionAdjoint o ρ hkl T + cliffordRestrictionAdjoint o ρ hkl T :=
    ext_inner_right ℝ fun β ↦ by
      rw [inner_cliffordRestrictionAdjoint_left, hPdef,
        trace_traceFreePart_mul (trace_cliffordRestriction o ρ hQ β)]
      -- `Re tr ((T + T*) C(iβ)) = Re tr (T C(iβ)) + Re tr (T* C(iβ)) = ⟪τ T, β⟫ + ⟪τ T, β⟫`.
      rw [ContinuousLinearMap.toLinearMap_add, add_mul, map_add, Complex.add_re,
        ← inner_cliffordRestrictionAdjoint_left,
        re_trace_adjoint_mul_cliffordRestriction o hρ hkl, inner_add_left]
  have h := congrArg (fun x : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 ↦
    cliffordRestriction o ρ x) hτ
  simp only [Submodule.coe_add, map_add,
    cliffordRestriction_cliffordRestrictionAdjoint_of_mem_traceFreeSelfAdjoint o hQ hρ hkl h₂ hP]
    at h
  calc _ = (2 : ℝ)⁻¹ • (cliffordRestriction o ρ (cliffordRestrictionAdjoint o ρ hkl T) +
        cliffordRestriction o ρ (cliffordRestrictionAdjoint o ρ hkl T)) := by module
    _ = (2 : ℝ) • P := by rw [← h]; module

end AdjointForm

end TauCeti.SeibergWitten
