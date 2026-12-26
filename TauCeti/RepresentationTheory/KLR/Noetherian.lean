/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Scalars
public import TauCeti.RepresentationTheory.KLR.Spanning
public import TauCeti.RingTheory.Idempotents.Corner.Opposite
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# Quiver Hecke algebras are finite over their central symmetric polynomials

The symmetric polynomials in the dots are central in the finite-colour quiver Hecke algebra $`R_n`,
which is therefore an algebra over $`\Lambda_n = k[y_1, \ldots, y_n]^{S_n}`. This file shows that
$`R_n` is a finite $`\Lambda_n`-module, and hence a finite module over the invariant polynomial
families (the product of the rings $`Z(\nu)` over all contents $`\nu`), which act centrally on
$`R_n`.

When $`k` is Noetherian, so is $`\Lambda_n`, being a polynomial ring in the elementary symmetric
polynomials. Since $`\Lambda_n` is central, left and right ideals of $`R_n` are
$`\Lambda_n`-submodules, so $`R_n` is left and right Noetherian, and so is each fixed-content
algebra $`R(\nu) = e(\nu) R_n e(\nu)`, a quotient of $`R_n` by a central idempotent.

The proof uses only the spanning half of the basis theorem: the elements
$`\psi_{\omega w} p(y) e(i)`, for $`\omega w` a fixed reduced expression of a permutation $`w`, span
$`R_n`, and polynomials are finite over symmetric polynomials. No polynomial representation, field
or homogeneity assumption is used, so the results hold over every commutative ring and for all
parameters.

## Main results

* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.instFiniteSymmetricSubalgebra`: $`R_n` is a finite module
  over the symmetric polynomials in the dots.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.instFiniteInvariantPolynomialFamilies`: $`R_n` is a
  finite module over the invariant polynomial families.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.instIsNoetherianRing` and
  {forward}`TauCeti.KLR.QuiverHeckeAlgebra.instIsNoetherianRingMulOpposite`: over a Noetherian ring,
  $`R_n` is left and right Noetherian; the same holds for every fixed-content algebra.

## References

* R. Rouquier, _Quiver Hecke algebras and 2-Lie algebras_, §3.2, for the central symmetric
  polynomials and the finiteness of the algebra over its centre.
* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- Evaluation at the dots, as a linear map over the symmetric polynomials. -/
private def dotEval :
    MvPolynomial (Fin n) k →ₗ[symmetricSubalgebra (Fin n) k] QuiverHeckeAlgebra P n where
  toFun := orderedProdEval y
  map_add' := map_add _
  map_smul' c p := by
    rw [Subalgebra.smul_def, smul_eq_mul, orderedProdEval_y_mul, RingHom.id_apply,
      Algebra.smul_def, algebraMap_symmetricSubalgebra_apply]

/-- The map $`p \mapsto \psi_{\omega} p(y) e(i)`, linear over the symmetric polynomials. -/
private def crossingDotMap (ω : List (Fin (n - 1))) (i : Fin n → I) :
    MvPolynomial (Fin n) k →ₗ[symmetricSubalgebra (Fin n) k] QuiverHeckeAlgebra P n :=
  (LinearMap.mulRight _ (e i)).comp
    ((LinearMap.mulLeft _ ((ω.map psi).prod)).comp (dotEval (P := P)))

private theorem iSup_range_crossingDotMap_eq_top
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    (⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I),
      (crossingDotMap (P := P) (ω w) i).range) = ⊤ := by
  let S := ⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I), (crossingDotMap (P := P) (ω w) i).range
  rw [Submodule.eq_top_iff']
  intro a
  have hmem : a ∈ Submodule.span k (Set.range fun x :
      Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.1).map (psi (P := P))).prod * orderedProdEval (y (P := P)) (monomial x.2.1 (1 : k)) *
        e x.2.2) :=
    span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω hprod ▸ Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨w, d, i⟩, rfl⟩ := ha
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem i
      ⟨monomial d 1, by simp [crossingDotMap, dotEval, mul_assoc]⟩)
  | zero => exact S.zero_mem
  | add a b _ _ ha hb => exact S.add_mem ha hb
  | smul r a _ ha => exact S.smul_of_tower_mem r ha

variable (P n)

/-- The quiver Hecke algebra is a finite module over the symmetric polynomials in its dots. -/
instance instFiniteSymmetricSubalgebra :
    Module.Finite (symmetricSubalgebra (Fin n) k) (QuiverHeckeAlgebra P n) := by
  classical
  choose ω hω hprod using (permCoxeterSystem n).exists_isReduced
  apply Module.Finite.of_fg_top
  rw [← iSup_range_crossingDotMap_eq_top ω hω (fun w => (hprod w).symm)]
  exact Submodule.fg_iSup _ fun w => Submodule.fg_iSup _ fun i => Submodule.fg_range _

/-- The quiver Hecke algebra is a finite module over the invariant polynomial families, which
act centrally on it. -/
instance instFiniteInvariantPolynomialFamilies :
    Module.Finite (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) :=
  .of_restrictScalars_finite (symmetricSubalgebra (Fin n) k) _ _

/-- Over a Noetherian ring, the quiver Hecke algebra is left Noetherian. -/
instance instIsNoetherianRing [IsNoetherianRing k] : IsNoetherianRing (QuiverHeckeAlgebra P n) :=
  .of_finite (symmetricSubalgebra (Fin n) k) _

/-- Over a Noetherian ring, the quiver Hecke algebra is right Noetherian. -/
instance instIsNoetherianRingMulOpposite [IsNoetherianRing k] :
    IsNoetherianRing (QuiverHeckeAlgebra P n)ᵐᵒᵖ :=
  .of_finite (symmetricSubalgebra (Fin n) k) _

variable {P n}

/-- Over a Noetherian ring, each fixed-content quiver Hecke algebra is left Noetherian. -/
instance [IsNoetherianRing k] (ν : I →₀ ℕ) :
    IsNoetherianRing (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  (isIdempotentElem_contentIdempotent ν).isNoetherianRing_corner

/-- Over a Noetherian ring, each fixed-content quiver Hecke algebra is right Noetherian. -/
instance [IsNoetherianRing k] (ν : I →₀ ℕ) :
    IsNoetherianRing (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Cornerᵐᵒᵖ :=
  (isIdempotentElem_contentIdempotent ν).isNoetherianRing_corner_mulOpposite

end TauCeti.KLR.QuiverHeckeAlgebra
