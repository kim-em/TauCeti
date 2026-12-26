/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.LabelTorus
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus character of a label descends to the base-changed label character

Let $`k \subseteq k'` be finite fields, $`K` a field containing $`k'`, $`T` a {name}`MulChar` from
$`K` to $`\mathbb{C}`, and $`P \in k[X]` irreducible of degree $`r` with $`P(0) \ne 0` and a root
$`x \in K`. Put $`\theta_x = \operatorname{thetaChar}(T, |k|^r - 1, x)`, the character with which
Green's function $`\tau_P` is formed.

The main result, {forward}`TauCeti.HallAlgebra.exists_character_descendsTo_greenCuspidal_labelChar`,
is a character $`\Phi` of $`E_r = \operatorname{GL}_r(k') \rtimes \operatorname{Gal}(k'/k)` that
descends over $`k` to $`C_{\theta_x} \cdot \mu` and over $`k'` to $`(-1)^r \Xi_{P'} \cdot \mu`,
where $`\Xi_{P'}` is the label character of the image $`P'` of $`P` in $`k'[X]` and $`\mu` is the
Möbius function of the Hall algebra.

$`\Phi` is the character induced from the norm character of the torus
$`(k' \otimes_k L)^\times \rtimes \operatorname{Gal}(k'/k)`, $`L = k[X]/(P)`, along the evaluation
$`\varphi : k' \otimes_k L \to K`, $`c \otimes b \mapsto c \cdot b(x)`
({name}`TauCeti.HallAlgebra.exists_torus_induced_descendsTo`). It descends over $`k` to
$`C_{\theta_x} \cdot \mu`, and it descends over $`k'` to every class function whose inner products
are the torus means of the norm character. The torus identity for the base-changed label character
({name}`TauCeti.HallAlgebra.rankInner_labelChar_map_fun_mul_moebius_eq_expect`) shows that
$`(-1)^r \Xi_{P'} \cdot \mu` is such a class function.

In Shintani lifting of Green's characters of labels in prime degree, this produces, for each
irreducible factor $`P` of a label, a true character of $`E_r` lifting $`C_{\theta_x} \cdot \mu`
from $`k` to $`(-1)^r \Xi_{P'} \cdot \mu` over $`k'`.

## Main results

* {forward}`TauCeti.HallAlgebra.exists_character_descendsTo_greenCuspidal_labelChar`: the character
  of $`E_r` descending to $`C_{\theta_x} \cdot \mu` over $`k` and to $`(-1)^r \Xi_{P'} \cdot \mu`
  over $`k'`.

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan *28* (1976), 396–414.
* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. *80*
  (1955), 402–447.
* The statement follows the source's theorem lifting the label character in
  [src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean][LiftingGreenCharacters] of the folder grh
  of https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic
  PBC); here it is assembled from the torus-induced character and the torus identity for the
  base-changed label character already in Tau Ceti.

[LiftingGreenCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.HallAlgebra

open scoped TensorProduct
open Polynomial

/-- *The torus character descends to the label character.* Let $`P \in k[X]` be irreducible of
degree $`r` with $`P(0) \ne 0` and a root $`x \in K`, and let $`\theta_x` the value of
{name}`MulChar.thetaChar` for $`T` at $`|k|^r - 1` and $`x`. There is a character $`\Phi` of
$`\operatorname{GL}_r(k') \rtimes \operatorname{Gal}(k'/k)` that descends over {lean}`k` to
$`C_{\theta_x} \cdot \mu` and over {lean}`k'` to $`(-1)^r \Xi_{P'} \cdot \mu`, where $`P'` is the
image of {lean}`P` in $`k'[X]`. -/
theorem exists_character_descendsTo_greenCuspidal_labelChar {k k' K : Type*} [Field k] [Finite k]
    [Field k'] [Finite k'] [Algebra k k'] [Field K] [Algebra k K] [Algebra k' K]
    [IsScalarTower k k' K] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) :
    ∃ Φ ∈ Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin P.natDegree)) → _),
      DescendsTo Φ (fun c ↦ greenCuspidal (k := k) K
        (T.thetaChar (Nat.card k ^ P.natDegree - 1) x) c * moebius c) ∧
      DescendsTo Φ (fun c ↦
        (-1) ^ P.natDegree * labelChar (k := k') T (P.map (algebraMap k k')) c * moebius c) := by
  have := Fintype.ofFinite k'
  have : DecidableEq k' := Classical.decEq _
  have : Fact (Irreducible P) := ⟨hP⟩
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k
  have : Finite (k' ⊗[k] AdjoinRoot P) := Module.finite_of_finite k'
  have := Fintype.ofFinite (k' ⊗[k] AdjoinRoot P)ˣ
  have hrank : Module.finrank k (AdjoinRoot P) = P.natDegree := by
    rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  -- The evaluation `k' ⊗_k k[X]/(P) → K`, `c ⊗ b ↦ c · b(x)`.
  let φ : k' ⊗[k] AdjoinRoot P →ₐ[k'] K := Algebra.TensorProduct.lift (Algebra.ofId k' K)
    (AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x (by rwa [aeval_def] at hx))
    fun _ _ ↦ Commute.all _ _
  have hφ : φ (1 ⊗ₜ AdjoinRoot.root P) = x := by
    simpa [φ] using AdjoinRoot.liftAlgHom_root (p := P) (Algebra.ofId k K) x _
  obtain ⟨Φ, hΦ, hdesc, hX⟩ := exists_torus_induced_descendsTo (ι := Fin P.natDegree)
    (by rw [hrank, Fintype.card_fin]) (T.thetaChar (Nat.card k ^ P.natDegree - 1) x) φ
  refine ⟨Φ, hΦ, hdesc, hX _ fun Y ↦ ?_⟩
  rw [Fintype.card_fin, rankInner_labelChar_map_fun_mul_moebius_eq_expect T hP hP0 hrank φ
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) Y, hφ]

end TauCeti.HallAlgebra
