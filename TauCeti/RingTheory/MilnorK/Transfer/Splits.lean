/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer.BaseChange
import TauCeti.RingTheory.AdjoinRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The transfer restricted to a splitting field

Let $`\pi` be a monic irreducible polynomial over a field $`F`, and $`L / F` a field extension over
which $`\pi` splits, for instance a normal extension containing a root of $`\pi`. The base change
formula ({name}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`) expresses the image in
$`K_n^M(L)` of the transfer $`N_{\pi} : K_n^M(F[t]/(\pi)) \to K_n^M(F)` as a sum over the monic
irreducible factors of $`\pi` over $`L`. These factors are the $`t - c` for the roots $`c` of $`\pi`
in $`L`, and the roots correspond to the $`F`-algebra maps $`\tau : F[t]/(\pi) \to L`, by
$`c = \tau(t)`. The transfer at a place of degree one is the identity, read through the isomorphism
of its residue field with the base
({name}`TauCeti.MilnorK.ratFuncPlaceTransfer_eq_degreeMap_algHom`, in
{module}`TauCeti.RingTheory.MilnorK.Transfer`). So

$`\operatorname{res}_{L/F} \circ N_{\pi} = \sum_{\tau} m_{\tau} \cdot \tau_*`,

the sum over the $`F`-algebra maps $`\tau : F[t]/(\pi) \to L`, where $`m_{\tau}` is the multiplicity
of the root $`\tau(t)` of $`\pi`
({forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits`). For a separable
$`\pi` every $`m_{\tau}` is one, and for a purely inseparable $`F[t]/(\pi)` there is a single
$`\tau`, with $`m_{\tau} = \deg \pi`. This identity is the input, in Weibel's proof that the simple
transfer of a normal extension of prime degree does not depend on the generator, for the fact that
the difference of two such transfers vanishes in $`K_*^M(L)`.

## Main results

* {forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits`: if $`\pi` splits
  over $`L`, then $`\operatorname{res}_{L/F} \circ N_{\pi} = \sum_{\tau} m_{\tau} \cdot \tau_*`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.7 and the proof of Lemma III.7.6.2.
-/

public section

open Polynomial

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

/-! ### Restriction to a splitting field -/

section Splits

variable {L : Type*} [Field L] [Algebra F L]

/-- The transfer at the place $`t - c` of $`L(t)`, a factor of {lean}`π` with $`c = \tau(t)`,
applied to the image of a class of $`F[t]/(\pi)`, is the map induced by $`\tau : F[t]/(\pi) \to L`.
-/
private theorem ratFuncPlaceTransfer_X_sub_C {π : F[X]} (τ : (F[X] ⧸ Ideal.span {π}) →ₐ[F] L)
    {c : L} (hτ : τ (Ideal.Quotient.mk (Ideal.span {π}) X) = c)
    (h : X - C c ∣ π.map (algebraMap F L)) {n : ℕ} (x : degree (F[X] ⧸ Ideal.span {π}) n) :
    ratFuncPlaceTransfer L n ⟨X - C c, monic_X_sub_C c, irreducible_X_sub_C c⟩
      (degreeMap (Ideal.quotientMap (Ideal.span {X - C c}) (mapRingHom (algebraMap F L))
        (Ideal.span_singleton_le_comap_span_singleton_iff.2 h)) n x) =
      degreeMap (τ : (F[X] ⧸ Ideal.span {π}) →+* L) n x := by
  have hc : aeval c (X - C c) = 0 := by simp
  rw [ratFuncPlaceTransfer_eq_degreeMap_algHom
    ⟨X - C c, monic_X_sub_C c, irreducible_X_sub_C c⟩ ((quotientSpanAlgHomEquiv L _).symm ⟨c, hc⟩)]
  -- Both ring maps `F[t]/(π) → L` are `F`-linear and send `t` to `c`.
  rw [degreeMap_degreeMap, quotientSpanAlgHomEquiv_symm_comp_quotientMap h ⟨c, hc⟩ τ τ.commutes hτ]

/-- *The transfer restricted to a splitting field.* Let {lean}`π` be a monic irreducible polynomial
over {lean}`F` that splits over {lean}`L`. For $`x \in K_n^M(F[t]/(\pi))`, the image of
$`N_{\pi}(x)` in $`K_n^M(L)` is $`\sum_{\tau} m_{\tau} \tau_*(x)`, the sum over the
{lean}`F`-algebra maps $`\tau : F[t]/(\pi) \to L`, where $`m_{\tau}` is the multiplicity of
$`\tau(t)` as a root of {lean}`π`. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits
    (π : {π : F[X] // π.Monic ∧ Irreducible π})
    (hπ : ((π : F[X]).map (algebraMap F L)).Splits) {n : ℕ}
    (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F L) n (ratFuncPlaceTransfer F n π x) =
      ∑ᶠ τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L,
        ((π : F[X]).map (algebraMap F L)).rootMultiplicity
            (τ (Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X)) •
          degreeMap (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* L) n x := by
  classical
  set f := (π : F[X]).map (algebraMap F L) with hf
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F L).injective).2 π.property.2.ne_zero
  -- The image of the class of `t` under an `F`-algebra map `τ : F[t]/(π) → L` is a root of `π`.
  have hroot (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) :
      f.IsRoot (τ (Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X)) := by
    rw [IsRoot.def, hf, eval_map_algebraMap]
    exact aeval_algHom_quotientSpan_mk_X_eq_zero τ
  -- Every monic irreducible factor of the split polynomial `f` has degree one.
  have hq1 (q : f.Factors) : (q : L[X]).natDegree = 1 :=
    le_antisymm ((hπ.of_dvd hf0 q.dvd).natDegree_le_one_of_irreducible q.irreducible)
      q.irreducible.natDegree_pos
  -- The roots of `π` in `L` are the `τ(t)`, one for each `τ`, and they correspond to the linear
  -- factors of `f`, so the factors are the `t - τ(t)`.
  let e : ((F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) ≃ f.Factors :=
    ((quotientSpanAlgHomEquiv L _).trans (Equiv.subtypeEquivRight fun c ↦ by
      rw [hf, eval_map_algebraMap])).trans
      (Factors.linearEquivRoots.symm.trans (Equiv.subtypeUnivEquiv hq1))
  have he (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) : e τ =
      ⟨X - C (τ (Ideal.Quotient.mk _ X)), irreducible_X_sub_C _, monic_X_sub_C _,
        dvd_iff_isRoot.2 (hroot τ)⟩ :=
    Subtype.ext ((Factors.linearEquivRoots_symm_apply _).trans
      (congrArg (X - C ·) (coe_quotientSpanAlgHomEquiv_apply τ)))
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer]
  refine (finsum_eq_of_bijective e e.bijective fun τ ↦ ?_).symm
  rw [he]
  -- The multiplicity of the factor `t - τ(t)` is that of the root `τ(t)`, and the transfer at it
  -- is the map induced by `τ`.
  simp only [rootMultiplicity_eq_multiplicity, hf0, ↓reduceIte]
  exact congrArg _ (ratFuncPlaceTransfer_X_sub_C τ rfl (dvd_iff_isRoot.2 (hroot τ)) x).symm

end Splits

end TauCeti.MilnorK
