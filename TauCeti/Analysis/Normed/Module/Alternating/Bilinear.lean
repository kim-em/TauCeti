/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Alternatization of a continuous bilinear map

A continuous bilinear map $`B \colon E \to_{L[\Bbbk]} E \to_{L[\Bbbk]} F` has the alternatization
$`(v_0, v_1) \mapsto B v_0 v_1 - B v_1 v_0`, a continuous alternating map in two arguments. This
file packages that operation as the continuous linear map
{forward}`TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM` applied to $`𝕜`, $`E` and $`F` from
bilinear maps to alternating two-forms: the space of continuous $`\Bbbk`-linear maps from $`E` to
$`F` is identified with the continuous alternating maps in one argument and Mathlib's
{name}`ContinuousAlternatingMap.alternatizeUncurryFinCLM` is applied. Being a continuous linear map,
the operator transports smoothness, so a smooth family of bilinear maps has a smooth
alternatization. As in Mathlib's {name}`ContinuousAlternatingMap.alternatizeUncurryFin`, no factor
$`2^{-1}` is built in, so the construction is available over every normed field.

## Main declarations

* {forward}`TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM`: the alternatization of continuous
  bilinear maps, as a continuous linear map into the continuous alternating two-forms.
* {forward}`TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply`: it evaluates to
  $`B(v(0))(v(1)) - B(v(1))(v(0))`.
* {forward}`TauCeti.ContinuousAlternatingMap.norm_alternatizeBilinCLM_apply_le`: the alternatization
  of $`B` has norm at most $`2 \|B\|`.
* {forward}`ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two`: the pullback of a
  two-form along a continuous linear map, evaluated on $`(u, w)`, is the form evaluated on
  $`(L(u), L(w))`.
* {forward}`ContinuousAlternatingMap.nondegenerate_compContinuousLinearEquiv`: a two-form with
  trivial left kernel keeps a trivial left kernel when pulled back along a continuous linear
  equivalence.
-/

public section

namespace TauCeti

namespace ContinuousAlternatingMap

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The alternatization $`B \mapsto ((v_0, v_1) \mapsto B v_0 v_1 - B v_1 v_0)` of a continuous
bilinear map, as a continuous linear map into the continuous alternating two-forms. It is Mathlib's
{name}`ContinuousAlternatingMap.alternatizeUncurryFinCLM` in one alternating argument, precomposed
with the identification of {lean}`E →L[𝕜] F` with the continuous alternating maps in one argument.
-/
noncomputable def alternatizeBilinCLM : (E →L[𝕜] E →L[𝕜] F) →L[𝕜] E [⋀^Fin 2]→L[𝕜] F :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F).comp
    (ContinuousLinearMap.compL 𝕜 E (E →L[𝕜] F) (E [⋀^Fin 1]→L[𝕜] F)
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F)
        (0 : Fin 1)).toContinuousLinearEquiv : (E →L[𝕜] F) →L[𝕜] E [⋀^Fin 1]→L[𝕜] F))

variable {𝕜 E F}

/-- The alternatization of a continuous bilinear map {lean}`B` evaluates on {lean}`v : Fin 2 → E` to
{lean}`B (v 0) (v 1) - B (v 1) (v 0)`. -/
@[simp]
lemma alternatizeBilinCLM_apply (B : E →L[𝕜] E →L[𝕜] F) (v : Fin 2 → E) :
    alternatizeBilinCLM 𝕜 E F B v = B (v 0) (v 1) - B (v 1) (v 0) := by
  simp [alternatizeBilinCLM, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth_apply, sub_eq_add_neg]

/-- Alternating the one-form induced by a bilinear map is its bilinear alternatization. -/
lemma alternatizeUncurryFin_ofSubsingletonLIE_comp (B : E →L[𝕜] E →L[𝕜] F) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F)
          (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp B) =
      alternatizeBilinCLM 𝕜 E F B := by
  rfl

/-- The alternatization of a continuous bilinear map {lean}`B` has norm at most $`2 \|B\|`. -/
lemma norm_alternatizeBilinCLM_apply_le (B : E →L[𝕜] E →L[𝕜] F) :
    ‖alternatizeBilinCLM 𝕜 E F B‖ ≤ 2 * ‖B‖ := by
  rw [← alternatizeUncurryFin_ofSubsingletonLIE_comp]
  refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans_eq ?_
  norm_num

end ContinuousAlternatingMap

end TauCeti

namespace ContinuousAlternatingMap

section Pullback

variable {R M M' N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M'] [AddCommMonoid N] [Module R N]
  [TopologicalSpace N]

/-- The pullback of a two-form along a continuous linear map, evaluated on $`(u, w)`, is the form
evaluated on {lean}`(L u, L w)`. -/
theorem compContinuousLinearMap_apply_vecCons_two (a : M [⋀^Fin 2]→L[R] N) (L : M' →L[R] M)
    (u w : M') : a.compContinuousLinearMap L ![u, w] = a ![L u, L w] := by
  rw [compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

end Pullback

variable {𝕜 F V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A two-form with trivial left kernel, pulled back along a continuous linear equivalence, still
has trivial left kernel. -/
theorem nondegenerate_compContinuousLinearEquiv (a : V [⋀^Fin 2]→L[𝕜] W) (e : F ≃L[𝕜] V)
    (hnd : ∀ v, (∀ w, a ![v, w] = 0) → v = 0) :
    ∀ v, (∀ w, a.compContinuousLinearMap (e : F →L[𝕜] V) ![v, w] = 0) → v = 0 := fun v hv ↦ by
  refine e.injective ((hnd (e v) fun w ↦ ?_).trans e.map_zero.symm)
  simpa [-compContinuousLinearMap_apply, compContinuousLinearMap_apply_vecCons_two] using
    hv (e.symm w)

end ContinuousAlternatingMap

end
