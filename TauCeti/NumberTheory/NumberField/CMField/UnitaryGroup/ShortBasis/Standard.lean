/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Short integral bases and effective approximation of adeles

Let $`E` be a CM field with $`f` infinite places, so $`[E : \mathbb{Q}] = 2f`, and let $`G_f` be the
finite adelic unitary group of the standard form $`\langle1, \ldots, 1\rangle` on $`E^n`.

* If a positive integer $`N` lies in the different of $`E`, then for every $`g \in G_f` there is
  $`Y \in \operatorname{GL}_n(E)` with $`g^{-1} Y` integral and $`|\varphi(Y_{ij})| \le f n N` for
  every complex embedding $`\varphi`
  ({forward}`TauCeti.finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le`).
* If a nonzero $`d` lies in the different of $`E`, then for every adele $`(z, y)` there is
  $`a \in E` with $`y - a` integral and $`|z_w - a| \le 2 f^2 |d|_w` at every infinite place $`w`
  ({forward}`TauCeti.NumberField.exists_sub_mem_integralAdeles_norm_sub_embedding_le`).

The first is the short basis of the lattice $`E^n \cap g \hat{O}^n` of the standard space moved by
$`g`, which is definite and so has first minimum one
({name}`TauCeti.FramedHermitianSpace.firstMinimum_eq_one_of_definite`). The second is the covering
of {name}`TauCeti.FramedHermitianSpace.exists_mem_lattice_norm_sub_archCoords_inv_smul_le` for the
lattice $`\mathcal{O}_E` of the standard space of rank one.

These are the source's lemma on short bases of the standard space in
[src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean][FirstMinimumShortBases] and the source's
lemma on principal elements near a point, for elements of the different ideal in
[src/Lib/Adelic/Adeles/SemilocalProducts.lean][SemilocalProducts] of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6)
at [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from lsernau/grh-lean). There the
bounds are $`6 N (f n)^2` and $`(2f)^2 |d|_w`.

[FirstMinimumShortBases]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
[SemilocalProducts]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Adeles/SemilocalProducts.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

open FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

namespace finiteAdelicUnitaryGroup

variable {N : ℕ}

/-- *Short integral bases at a finite adelic point.* If a positive integer {lean}`N` lies in the
different of {lean}`E`, then for every {lean}`g` in the finite adelic unitary group there is
$`Y \in \operatorname{GL}_n(E)` with $`g^{-1} Y` integral and
$`|\varphi(Y_{ij})| \le [E : \mathbb{Q}] \cdot n \cdot N / 2` for every complex embedding $`\varphi`
of {lean}`E` and all $`i, j`, where $`n` is the rank. -/
theorem exists_inv_mul_mem_integralAdeles_norm_le (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : finiteAdelicUnitaryGroup E ι) :
    ∃ Y : GL ι E,
      (∀ i j, ((↑(g⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * (Y : Matrix ι ι E).map
        (algebraMap E 𝔸ᶠ[E])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      ∀ (φ : E →+* ℂ) (i j : ι), ‖φ (Y i j)‖ ≤ finrank ℚ E * Fintype.card ι * N / 2 := by
  -- Take a short basis of the standard space moved by `(1, g)`, which is definite.
  let W := MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι
  have hframe : W.frame = (1, (g : GL ι 𝔸ᶠ[E])) := by
    simp [W, frame_smul, frame_standard, adelicUnitaryGroup.coe_ofFinite]
  obtain ⟨b, hb⟩ := W.exists_basis_mem_lattice_vectorLength_le hN hNd
  rw [firstMinimum_eq_one_of_definite, mul_one] at hb
  let Y : GL ι E := ⟨(Pi.basisFun E ι).toMatrix b, b.toMatrix (Pi.basisFun E ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hY (i j : ι) : Y i j = b j i := by simp [Y, Basis.toMatrix_apply]
  refine ⟨Y, fun i j ↦ ?_, fun φ i j ↦ ?_⟩
  · -- An entry of `g⁻¹ Y` is a coordinate of `g⁻¹ b_j`, integral as `b_j ∈ Λ_W`.
    have hj := (mem_lattice_iff _).1 (hb j).1 i
    rw [hframe] at hj
    convert hj using 1
    simp [Matrix.mul_apply, mulVec, dotProduct, hY]
  · -- The coordinate of `b_j` at `φ` is bounded by the length of `b_j`.
    have h := ((PiLp.norm_apply_le (W.archCoords (b j)) (i, InfinitePlace.mk φ)).trans_eq
      (W.vectorLength_def _).symm).trans (hb j).2
    rwa [archCoords_apply_eq_embedding _ (congrArg Prod.fst hframe),
      InfinitePlace.norm_embedding_eq, InfinitePlace.apply, ← hY] at h

end finiteAdelicUnitaryGroup

namespace NumberField

/-- *Effective approximation of adeles.* If a nonzero {lean}`d` lies in the different of {lean}`E`,
then for every {lean}`z : InfinitePlace E → ℂ` and every finite adele {lean}`y` there is $`a \in E`
with $`y - a` integral and
$`|z_w - \operatorname{embedding}_w(a)| \le [E : \mathbb{Q}]^2 / 2 \cdot |\operatorname{embedding}_w(d)|`
at every infinite place $`w`.
-/
theorem exists_sub_mem_integralAdeles_norm_sub_embedding_le {d : E} (hd₀ : d ≠ 0)
    (hd : d ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))
    (z : InfinitePlace E → ℂ) (y : 𝔸ᶠ[E]) :
    ∃ a : E, y - algebraMap E 𝔸ᶠ[E] a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
      ∀ w : InfinitePlace E, ‖z w - w.embedding a‖ ≤ finrank ℚ E ^ 2 / 2 * ‖w.embedding d‖ := by
  obtain ⟨r, -, hr⟩ :=
    FiniteAdeleRing.exists_algebraMap_mem_and_sub_mem_integralAdeles y Filter.univ_mem
  -- Cover `(z - r) / d` by `d⁻¹ 𝓞_E` in the standard space of rank one.
  let W := standard E Unit
  have hW : W.frame.1 = 1 := by rw [frame_standard, Prod.fst_one]
  let u : EuclideanSpace ℂ (Unit × InfinitePlace E) :=
    WithLp.toLp 2 fun p ↦ (z p.2 - p.2.embedding r) / p.2.embedding d
  obtain ⟨a, ha, hu⟩ := W.exists_mem_lattice_norm_sub_archCoords_inv_smul_le hd₀ hd u
  rw [firstMinimum_standard, Fintype.card_unit, Nat.cast_one, mul_one, mul_one] at hu
  obtain ⟨c, hc⟩ := mem_lattice_standard_iff.mp ha ()
  refine ⟨r + a (), ?_, fun w ↦ ?_⟩
  · have hc' : algebraMap E 𝔸ᶠ[E] (a ()) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
      (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).mpr ⟨c, hc⟩
    have heq : y - algebraMap E 𝔸ᶠ[E] (r + a ()) =
        -(algebraMap E 𝔸ᶠ[E] r - y) - algebraMap E 𝔸ᶠ[E] (a ()) := by
      rw [map_add]
      ring
    rw [heq]
    exact sub_mem (neg_mem hr) hc'
  · have hw := (PiLp.norm_apply_le (u - W.archCoords (d⁻¹ • a)) ((), w)).trans hu
    have hd' : w.embedding d ≠ 0 := (map_ne_zero _).mpr hd₀
    rw [PiLp.sub_apply, archCoords_apply_eq_embedding _ hW] at hw
    simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀] at hw
    rw [← div_le_iff₀ (norm_pos_iff.mpr hd'), ← norm_div]
    convert hw using 2
    rw [map_add]
    field_simp
    ring

end NumberField

end TauCeti
