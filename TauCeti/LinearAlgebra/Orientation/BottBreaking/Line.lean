/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic
public import TauCeti.LinearAlgebra.Orientation.FiberProduct.Line
import TauCeti.Algebra.Ring.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient transports at broken Morse–Bott trajectories

The negative normal bundles $`\nu^-_C` of the critical submanifolds of a Morse–Bott function need
not be orientable, so the Morse–Bott complex has coefficients in their orientation lines
$`o(\nu^-_C)` ({name}`TauCeti.orientationLine`) rather than in chosen orientations. This file
restates the orientation identities of
{module}`TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic` at a trajectory broken at a critical
submanifold $`E` as identities of coefficient transports between orientation lines, built from the
transports of short exact sequences ({name}`TauCeti.orientationLineShortExact`,
{name}`TauCeti.orientationLineShortExactLeft`) and of transverse fibre products
({name}`TauCeti.orientationLineFiberProduct`).

The setting is that of {module}`TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic`. At a point of
a trajectory from $`C` to $`E`, the comparison map $`A : P \to K \times N \times T` reads the
tangent space $`P` of the unstable manifold of $`C` against the flow line $`K`, the negative normal
fibre $`N = \nu^-_E` and the tangent space $`T = TE`; its $`K \times N`-component has kernel
$`M_1 = T\mathcal{M}(C, E)`, and the $`T`-component restricts to the endpoint map
$`\tau : M_1 \to T`, with kernel $`\ker A`. At a point of a trajectory from $`E` to $`D` the
comparison map $`B = (B_1, B_2) : N \times T \to K \times Q`, $`Q = \nu^-_D`, has kernel
$`M_2 = T\mathcal{M}(E, D)`. The flow line $`K` carries the generator
{name}`TauCeti.orientationLineSelf` of its orientation line.

At a point, the coefficient form of the trajectory identification
$`\det T W^u(C) \simeq \det T\mathcal{M}(C, E) \otimes \mathbb{R}_{\mathrm{flow}} \otimes \det \nu^-_E`
is the transport $`o(P) \times o(K \times N) \to o(M_1)` of $`0 \to M_1 \to P \to K \times N \to 0`,
with $`o(P)` itself the transport $`o(\nu^-_C) \times o(TC) \to o(P)` of the fibre-first convention
$`[T W^u(C)] = [\nu^-_C][TC]`. With these transports:

* *The fibre of the endpoint map.* Transporting $`(\kappa, \tau)` from $`o(\ker A) \times o(T)` to
  $`o(M_1)` and then, with the coefficient of $`K \times N`, to $`o(P)` is
  $`(-1)^{\dim T \cdot (1 + \dim N)}` times the transport of $`\kappa` with the coefficient of
  $`K \times N \times T`
  ({forward}`TauCeti.orientationLineShortExact_orientationLineShortExact_endpointOfProdMapFst`, for
  any first factor $`L` in place of $`K`).
* *The limiting tangent space.* The coefficient of $`\ker G`, $`G = (id \times B_2) \circ A`, the
  limit of the tangent spaces of $`\mathcal{M}(C, D)` at the broken trajectory, is
  $`(-1)^{\dim M_2 + 1 + \dim T \cdot (1 + \dim N)}` times the coefficient built from the fibre
  $`\ker A` of the endpoint map and from $`M_2`
  ({forward}`TauCeti.smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact`).
* *The broken face.* Transported to the hyperplane $`H` of $`\ker G` spanned by the broken stratum
  along an outward vector, the coefficient of $`\ker G` is $`(-1)^{m_{CE} + e \lambda_E}` times the
  fibre product coefficient of $`\mathcal{M}(C, E) \times_E \mathcal{M}(E, D)`, with
  $`m_{CE} = \dim M_1`, $`e = \dim T` and $`\lambda_E = \dim N`
  ({forward}`TauCeti.smul_orientationLineCongrOfMap_transverse_eq_orientationLineFiberProduct`).
  This is the coefficient form of the outward-first sign of the broken face.

The coefficients of $`N` and $`T` enter the broken side twice, once in each trajectory space, and
the glued side not at all. So the last two identities hold up to the pairings
$`(n, n') \mapsto n(oN) \cdot n'(oN)` and $`(\tau, \tau') \mapsto \tau(oT) \cdot \tau'(oT)` of these
orientation lines with themselves, which do not depend on the orientations $`oN` and $`oT`. Each
identity is read off from the corresponding orientation identity by evaluating at one orientation.

## Main results

* {forward}`TauCeti.orientationLineShortExact_orientationLineShortExact_endpointOfProdMapFst`:
  the coefficient of the fibre of the endpoint map.
* {forward}`TauCeti.smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact`:
  the coefficient of the limiting tangent space at a broken trajectory.
* {forward}`TauCeti.smul_orientationLineCongrOfMap_transverse_eq_orientationLineFiberProduct`: the
  sign of the broken face for coefficients.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (the orientation local systems of the negative
  bundles of a Morse–Bott function, and the fibre products of its trajectory spaces).
-/

public section

open Module LinearMap

namespace TauCeti

section Endpoint

variable {R : Type*} [CommRing R] {K P L N T : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L]
  [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T] [FiniteDimensional K P]
  [FiniteDimensional K L] [FiniteDimensional K N] [FiniteDimensional K T]
  {A : P →ₗ[K] L × N × T} {k l ν e : ℕ}

/-- *The coefficient of the fibre of the endpoint map.* Let $`A : P \to L \times N \times T` be
onto, with $`M = \ker ((\operatorname{id} \times \operatorname{fst}) \circ A)` and endpoint map
$`\tau : M \to T`, whose kernel is {lean}`ker A`. Transporting $`(\kappa, \tau)` along
$`0 \to \ker A \to M \to T \to 0` and then, with the product coefficient of {lean}`ℓ` and {lean}`n`,
along $`0 \to M \to P \to L \times N \to 0` gives $`(-1)^{\dim T \cdot (\dim L + \dim N)}` times the
transport of {lean}`κ` with the product coefficient of {lean}`ℓ`, {lean}`n` and {lean}`τ` along
$`0 \to \ker A \to P \to L \times N \times T \to 0`, reindexed. This is the coefficient form of
{name}`Orientation.shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst`. -/
theorem orientationLineShortExact_orientationLineShortExact_endpointOfProdMapFst
    (hA : Function.Surjective A)
    (hk : finrank K (ker A) = k) (hl : finrank K L = l) (hν : finrank K N = ν)
    (he : finrank K T = e) (κ : orientationLine R K (ker A) (Fin k))
    (ℓ : orientationLine R K L (Fin l)) (n : orientationLine R K N (Fin ν))
    (τ : orientationLine R K T (Fin e)) :
    orientationLineShortExact R (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_prodMap_fst_comp A hA) (finrank_ker_prodMap_fst_comp_eq A hA hk he)
        (by rw [finrank_prod, hl, hν])
        (orientationLineShortExact R (Submodule.inclusion_injective _)
          (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
          κ τ)
        (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := L) (M₂ := N))
          Function.Exact.inl_snd LinearMap.snd_surjective hl hν ℓ n) =
      (-1 : R) ^ (e * (l + ν)) •
        orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
          (Orientation.reindex_neg _)
          ((Fintype.card_fin _).trans (finrank_eq_of_surjective_prod_prod A hA hk hl hν he).symm)
          ((Fintype.card_fin _).trans (by
            rw [finrank_eq_of_surjective_prod_prod A hA hk hl hν he]; omega))
          (orientationLineShortExact R (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA
            hk (by rw [finrank_prod, finrank_prod, hl, hν, he]) κ
            (orientationLineShortExact R
              (LinearMap.inl_injective (R := K) (M := L) (M₂ := N × T))
              Function.Exact.inl_snd LinearMap.snd_surjective hl
              (by rw [finrank_prod, hν, he]) ℓ
              (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := N) (M₂ := T))
                Function.Exact.inl_snd LinearMap.snd_surjective hν he n τ))) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin k).trans hk.symm)
  obtain ⟨oL⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin l).trans hl.symm)
  obtain ⟨oN⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin ν).trans hν.symm)
  obtain ⟨oT⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin e).trans he.symm)
  refine orientationLine_ext ((Fintype.card_fin _).trans (by
      rw [finrank_eq_of_surjective_prod_prod A hA hk hl hν he]; omega))
    (Orientation.shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
      (surjective_prodMap_fst_comp A hA)
      (Orientation.shortExact (Submodule.inclusion_injective _)
        (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) o oT hk he)
      (Orientation.prod oL oN hl hν) (finrank_ker_prodMap_fst_comp_eq A hA hk he)
      (by rw [finrank_prod, hl, hν])) ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    orientationLineShortExact_apply_shortExact, orientationLineShortExact_inl_snd_apply_prod]
  rw [Orientation.shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst hA o oL oN oT hk hl hν
    he]
  simp only [orientationLine_apply_neg_one_pow_smul, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_apply_shortExact, orientationLineShortExact_inl_snd_apply_prod,
    neg_one_pow_mul_neg_one_pow_mul]
  ring

end Endpoint

section Broken

variable {R : Type*} [CommRing R] {K P N T Q : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup P] [Module K P] [AddCommGroup N] [Module K N]
  [AddCommGroup T] [Module K T] [AddCommGroup Q] [Module K Q] [FiniteDimensional K P]
  [FiniteDimensional K N] [FiniteDimensional K T] [FiniteDimensional K Q]
  {A : P →ₗ[K] K × N × T} {B₁ : N × T →ₗ[K] K} {B₂ : N × T →ₗ[K] Q} {k m₂ ν e c : ℕ}

/-- *The coefficient of the limiting tangent space at a broken trajectory.* Let
$`A : P \to K \times N \times T` and $`B = (B_1, B_2) : N \times T \to K \times Q` be onto. The
coefficient of $`\ker G`, $`G = (id \times B_2) \circ A`, transported from $`g \in o(P)` and
$`q \in o(Q)` along $`0 \to \ker G \to P \to K \times Q \to 0`, is, up to the pairings of the
coefficients $`n, n'` of {lean}`N` and $`\tau, \tau'` of {lean}`T`,
$`(-1)^{\dim M_2 + 1 + \dim T \cdot (1 + \dim N)}` times the coefficient built along
$`0 \to \ker A \to \ker G \to \ker B_2 \to 0` from:

* the coefficient of the fibre {lean}`ker A` of the endpoint map, transported from {lean}`g` and
  {lean}`n` to $`o(M_1)` and then with {lean}`τ` to $`o(\ker A)`;
* the coefficient of $`\ker B_2 \simeq \ker (id \times B_2)` built along
  $`0 \to M_2 \to \ker B_2 \to K \to 0` from the coefficient of $`M_2 = \ker B`, transported from
  {lean}`n'`, {lean}`τ'` and {lean}`q`.

The flow line {lean}`K` carries the generator {name}`TauCeti.orientationLineSelf`. This is the
coefficient form of
{name}`Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`. -/
theorem smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact
    (hA : Function.Surjective A) (hB : Function.Surjective (B₁.prod B₂))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c))
    (g : orientationLine R K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (n n' : orientationLine R K N (Fin ν)) (τ τ' : orientationLine R K T (Fin e))
    (q : orientationLine R K Q (Fin c)) (oN : Orientation K N (Fin ν))
    (oT : Orientation K T (Fin e)) :
    (((n : Orientation K N (Fin ν) → R) oN * (n' : Orientation K N (Fin ν) → R) oN) *
      ((τ : Orientation K T (Fin e) → R) oT * (τ' : Orientation K T (Fin e) → R) oT)) •
      orientationLineShortExactLeft R (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        ((finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂).trans
          (Nat.add_assoc _ _ _))
        (by rw [finrank_prod, finrank_self, hc])
        (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
          (Orientation.reindex_neg _)
          ((Fintype.card_fin _).trans (by
            rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega))
          ((Fintype.card_fin _).trans (by
            rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega)) g)
        (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
          Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
          (orientationLineSelf R K) q) =
      (-1 : R) ^ (m₂ + 1 + e * (1 + ν)) •
        orientationLineShortExact R
          (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap B₂)))
          (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA) hk
          ((kerEquivKerIdProdMap K B₂).finrank_eq.symm.trans (by
            rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self]))
          (orientationLineShortExactLeft R (Submodule.inclusion_injective _)
            (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
            (orientationLineShortExactLeft R (Submodule.injective_subtype _)
              (exact_subtype_ker_map _) (surjective_prodMap_fst_comp A hA)
              (finrank_ker_prodMap_fst_comp_eq A hA hk he)
              (by rw [finrank_prod, finrank_self, hν])
              (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
                (Orientation.reindex_neg _)
                ((Fintype.card_fin _).trans (by
                  rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega))
                ((Fintype.card_fin _).trans (by
                  rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega)) g)
              (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := N))
                Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hν
                (orientationLineSelf R K) n))
            τ)
          ((kerEquivKerIdProdMap K B₂).orientationLineCongr R
            (orientationLineShortExact R
              (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
              (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB) hm₂
              (finrank_self K)
              (orientationLineShortExactLeft R (Submodule.injective_subtype _)
                (exact_subtype_ker_map _) hB hm₂ (by rw [finrank_prod, finrank_self, hc])
                (orientationLineCongrOfMap R (Orientation.reindex K (N × T) (finCongr hR))
                  (Orientation.reindex_neg _)
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he]))
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he, hR]))
                  (orientationLineShortExact R
                    (LinearMap.inl_injective (R := K) (M := N) (M₂ := T))
                    Function.Exact.inl_snd LinearMap.snd_surjective hν he n' τ'))
                (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
                  Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
                  (orientationLineSelf R K) q))
              (orientationLineSelf R K))) := by
  have hP : finrank K P = k + (1 + (m₂ + (1 + c))) := by
    rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega
  obtain ⟨op⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin _).trans hP.symm)
  obtain ⟨oq⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  refine orientationLine_ext ((Fintype.card_fin _).trans
      ((finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂).trans
        (Nat.add_assoc _ _ _)).symm)
    (Orientation.shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
      (surjective_comp (surjective_prodMap Function.surjective_id
        (surjective_of_surjective_prod_right hB)) hA)
      ((finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂).trans
        (Nat.add_assoc _ _ _))
      (by rw [finrank_prod, finrank_self, hc])
      (Orientation.reindex K P (finCongr (by omega)) op)
      ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)) ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    orientationLineShortExactLeft_apply_shortExactLeft, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_inl_snd_apply_prod]
  rw [Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst hA hB
    op oN oT oq hk hm₂ hν he hc hR]
  simp only [orientationLine_apply_neg_one_pow_smul, orientationLineShortExact_apply_shortExact,
    orientationLineShortExactLeft_apply_shortExactLeft, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_inl_snd_apply_prod, LinearEquiv.orientationLineCongr_apply_map,
    orientationLineSelf_apply_singleton, neg_one_pow_mul_neg_one_pow_mul]
  ring

/-- *The sign of the broken face, for coefficients.* In the setting of
{name}`TauCeti.smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact`,
let $`\varphi : M_1 \times_T M_2 \simeq H` identify the fibre product of the endpoint map
$`M_1 \to T` and the source map $`M_2 \to T` with the hyperplane $`H = \ker ((id \times B) \circ A)`
of $`\ker G`, compatibly with the two extensions of $`M_2` by {lean}`ker A`, and let $`v \in \ker G`
satisfy $`B_1 (A v)_{N \times T} < 0`. Transport the coefficient of $`\ker G`, built from
$`g \in o(P)` and $`q \in o(Q)`, to $`H` along the orientation induced by {lean}`v`, outward first.
Up to the pairings of the coefficients $`n, n'` of {lean}`N` and $`\tau, \tau'` of {lean}`T`, this
is $`(-1)^{m_{CE} + e \lambda_E}` times the image under {lean}`φ` of the fibre product coefficient
of the coefficient of $`M_1` (from {lean}`g` and {lean}`n`), of {lean}`τ`, and of the coefficient of
$`M_2` (from {lean}`n'`, {lean}`τ'` and {lean}`q`), where
$`m_{CE} = \dim M_1 = \dim \ker A + \dim T`, $`e = \dim T` and $`\lambda_E = \dim N`.

This is the coefficient form of
{name}`Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct`. For a broken
Morse–Bott trajectory through $`E`, with the flow line oriented by the flow, it is the outward-first
summand $`m_{CE} + e \lambda_E` of the sign of the face
$`\mathcal{M}(C, E) \times_E \mathcal{M}(E, D)` of the compactified trajectory space on coefficients
in the orientation lines of the negative bundles, conditionally on the comparisons described there.
-/
theorem smul_orientationLineCongrOfMap_transverse_eq_orientationLineFiberProduct
    (hA : Function.Surjective A) (hB : Function.Surjective (B₁.prod B₂))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c))
    (φ : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))) ≃ₗ[K]
      ker ((LinearMap.id : K →ₗ[K] K).prodMap (B₁.prod B₂) ∘ₗ A))
    (hφ₁ : ∀ x : ker A, (φ (fiberProductInlOfComp (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
      (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero x) : P) = x)
    (hφ₂ : ∀ z, (A (φ z)).2 = (z.val.2 : N × T))
    {v : ker ((LinearMap.id : K →ₗ[K] K).prodMap B₂ ∘ₗ A)} (hv : B₁ (A v).2 < 0)
    (g : orientationLine R K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (n n' : orientationLine R K N (Fin ν)) (τ τ' : orientationLine R K T (Fin e))
    (q : orientationLine R K Q (Fin c)) (oN : Orientation K N (Fin ν))
    (oT : Orientation K T (Fin e)) :
    (((n : Orientation K N (Fin ν) → R) oN * (n' : Orientation K N (Fin ν) → R) oN) *
      ((τ : Orientation K T (Fin e) → R) oT * (τ' : Orientation K T (Fin e) → R) oT)) •
      orientationLineCongrOfMap R
        (·.transverse (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
          (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
            ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
          (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne))
        (Orientation.transverse_neg · _ _ _)
        ((Fintype.card_fin _).trans (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk
          hm₂).symm)
        ((Fintype.card_fin _).trans (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
            ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂).symm)
        (orientationLineShortExactLeft R (Submodule.injective_subtype _) (exact_subtype_ker_map _)
          (surjective_comp (surjective_prodMap Function.surjective_id
            (surjective_of_surjective_prod_right hB)) hA)
          (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
          (by rw [finrank_prod, finrank_self, hc])
          (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
            (Orientation.reindex_neg _)
            ((Fintype.card_fin _).trans (by
              rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega))
            ((Fintype.card_fin _).trans (by
              rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega)) g)
          (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
            Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
            (orientationLineSelf R K) q)) =
      (-1 : R) ^ (k + e + e * ν) •
        (LinearEquiv.ofInjective _ (Submodule.inclusion_injective (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right)))).orientationLineCongr
          (N := range (Submodule.inclusion (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right)))) R
          (LinearEquiv.orientationLineCongr
            (M := ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))))
            (ι := Fin (k + m₂)) φ R
            (orientationLineFiberProduct R (surjective_coprod_of_surjective_left
                (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))
                (surjective_endpointOfProdMapFst A hA))
              (finrank_ker_prodMap_fst_comp_eq A hA hk he) hm₂ he (add_right_comm k m₂ e)
              (orientationLineShortExactLeft R (Submodule.injective_subtype _)
                (exact_subtype_ker_map _) (surjective_prodMap_fst_comp A hA)
                (finrank_ker_prodMap_fst_comp_eq A hA hk he)
                (by rw [finrank_prod, finrank_self, hν])
                (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
                  (Orientation.reindex_neg _)
                  ((Fintype.card_fin _).trans (by
                    rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega))
                  ((Fintype.card_fin _).trans (by
                    rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega))
                  g)
                (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := N))
                  Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hν
                  (orientationLineSelf R K) n))
              τ
              (orientationLineShortExactLeft R (Submodule.injective_subtype _)
                (exact_subtype_ker_map _) hB hm₂ (by rw [finrank_prod, finrank_self, hc])
                (orientationLineCongrOfMap R (Orientation.reindex K (N × T) (finCongr hR))
                  (Orientation.reindex_neg _)
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he]))
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he, hR]))
                  (orientationLineShortExact R
                    (LinearMap.inl_injective (R := K) (M := N) (M₂ := T))
                    Function.Exact.inl_snd LinearMap.snd_surjective hν he n' τ'))
                (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
                  Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
                  (orientationLineSelf R K) q)))) := by
  have hP : finrank K P = k + (1 + (m₂ + (1 + c))) := by
    rw [finrank_eq_of_surjective_prod_prod A hA hk (finrank_self K) hν he]; omega
  obtain ⟨op⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin _).trans hP.symm)
  obtain ⟨oq⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  refine orientationLine_ext ((Fintype.card_fin _).trans
    (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
      ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂).symm)
    ((Orientation.shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (by rw [finrank_prod, finrank_self, hc])
        (Orientation.reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)).transverse
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
          ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
        (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne)) ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, orientationLineCongrOfMap_apply_map,
    orientationLineShortExactLeft_apply_shortExactLeft,
    orientationLineShortExact_inl_snd_apply_prod]
  rw [Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct hA hB op oN oT oq
    hk hm₂ hν he hc hR φ hφ₁ hφ₂ hv]
  simp only [orientationLine_apply_neg_one_pow_smul, LinearEquiv.orientationLineCongr_apply_map,
    orientationLineFiberProduct_apply_fiberProduct,
    orientationLineShortExactLeft_apply_shortExactLeft, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_inl_snd_apply_prod, orientationLineSelf_apply_singleton,
    neg_one_pow_mul_neg_one_pow_mul]
  ring

end Broken

end TauCeti
