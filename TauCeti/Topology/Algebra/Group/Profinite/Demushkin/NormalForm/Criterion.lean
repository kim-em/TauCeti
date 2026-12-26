/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Criterion
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.DegreeOneForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Labute's normal forms modulo $`\lambda_2` for the relator of a Demushkin group

Let {forward_lean (ns := TauCeti.IsDemushkin)}`F = freeProP p (Fin n)` be the free pro-$`p` group on
$`n` generators, let $`r \in \Phi(F)`, and let $`G \cong \langle x_1, \ldots, x_n \mid r\rangle` be
a Demushkin group. By Labute's criterion ({name}`TauCeti.IsDemushkin.nondegenerate_degreeOneForm`),
the degree-one form of the class of $`r` in $`gr_1(F)` is nondegenerate, and it is alternating
exactly when every cup square $`a \smile a` on $`H^1(G, \mathbb{F}_p)` vanishes
({name}`TauCeti.freeProP.isAlt_degreeOneForm_iff_forall_cupFp_self_eq_zero`). Feeding the relator
through the normal forms of
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.DegreeOneForm` gives Labute's
normal forms modulo $`\lambda_2(F)`: when every cup square on $`H^1(G, \mathbb{F}_p)` vanishes, a
change of basis of $`F` brings $`r` to $`x_1^q (x_1, x_2) \cdots (x_{n-1}, x_n)` modulo
$`\lambda_2(F)` with $`q \in \{0, p\}`, and $`n` is even; when some cup square does not vanish,
which forces $`p = 2`, it brings $`r` to $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` for any
$`f \ge 2`, equivalently to $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)` (for $`f \ge 2` the factor
$`x_2^{2^f}` is a fourth power, so the two words have the same class in $`gr_1(F)`), for odd $`n`
and to $`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` for even $`n`.

## Main results

* {forward}`TauCeti.IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordNeTwo`,
  {forward}`TauCeti.IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoOdd`,
  {forward}`TauCeti.IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoOddTop`,
  {forward}`TauCeti.IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoEven`:
  *Labute's normal forms modulo $`\lambda_2(F)` for the relator of a Demushkin group*, according to
  whether the cup form on $`H^1(G, \mathbb{F}_p)` is alternating or not.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Propositions 3 and 4.
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.5.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter III, §9.
-/

public section

namespace TauCeti

universe v

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the
-- nondegeneracy hypotheses below are stated over the module structure of `ZMod p` on itself.
attribute [local instance 2000] Ring.toAddCommGroup

section NormalForm

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r : freeProP p (Fin n)}
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (hr : r ∈ proPFrattini p (freeProP p (Fin n))) (e : presentedProP p (Fin n) {r} ≃ₜ* G)
  (hG : IsDemushkin p G)
include hr e hG

/-- *Labute's normal form modulo $`\lambda_2` for a Demushkin relator, the alternating case.* Let
$`G \cong \langle x_1, \ldots, x_n \mid r\rangle` with $`r \in \Phi(F)` be a Demushkin group on
which every cup square $`a \smile a` vanishes, which for odd {lean}`p` is automatic. Then {lean}`n`
is even, and a continuous automorphism of $`F` carries the class of {lean}`r` in $`gr_1(F)` to the
class of $`(x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` or to the class of
$`x_1^p (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`: after a change of basis,
$`r \equiv x_1^q (x_1, x_2) \cdots (x_{n-1}, x_n) \bmod \lambda_2(F)` with $`q = 0` or $`q = p`. -/
theorem IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordNeTwo
    (halt : ∀ a : cohomFp p G 1, cupFp p G a a = 0) :
    Even n ∧ ∃ e' : freeProP p (Fin n) ≃ₜ* freeProP p (Fin n),
      gradedMap p e'.toContinuousMonoidHom.toMonoidHom
          e'.toContinuousMonoidHom.continuous 1
          (gradedMk p (freeProP p (Fin n)) 1
            ⟨r, (pLowerCentralSeries_one_eq_proPFrattini Fact.out).symm.le hr⟩) =
        gradedMk p (freeProP p (Fin n)) 1 ⟨demushkinWordNeTwo 0 n (freeProPGen p n),
          demushkinWordNeTwo_mem_pLowerCentralSeries_one (dvd_zero p) n _⟩ ∨
      gradedMap p e'.toContinuousMonoidHom.toMonoidHom
          e'.toContinuousMonoidHom.continuous 1
          (gradedMk p (freeProP p (Fin n)) 1
            ⟨r, (pLowerCentralSeries_one_eq_proPFrattini Fact.out).symm.le hr⟩) =
        gradedMk p (freeProP p (Fin n)) 1 ⟨demushkinWordNeTwo p n (freeProPGen p n),
          demushkinWordNeTwo_mem_pLowerCentralSeries_one dvd_rfl n _⟩ :=
  freeProP.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordNeTwo _
    (hG.nondegenerate_degreeOneForm hr e)
    ((freeProP.isAlt_degreeOneForm_iff_forall_cupFp_self_eq_zero hr e).2 halt)

end NormalForm

section Dyadic

variable {n : ℕ} {r : freeProP 2 (Fin n)}
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (hr : r ∈ proPFrattini 2 (freeProP 2 (Fin n))) (e : presentedProP 2 (Fin n) {r} ≃ₜ* G)
  (hG : IsDemushkin 2 G) (hnalt : ∃ a : cohomFp 2 G 1, cupFp 2 G a a ≠ 0)
include hr e hG hnalt

omit hnalt in
/-- *Labute's normal form modulo $`\lambda_2` for a Demushkin relator, the nonalternating case of
odd rank.* Let $`G \cong \langle x_1, \ldots, x_n \mid r\rangle` with $`r \in \Phi(F)` be a
Demushkin group at $`p = 2` with {lean}`n` odd (so that the cup form is automatically not
alternating). Then for every $`f \ge 2` a continuous automorphism of $`F` carries the class of
{lean}`r` in $`gr_1(F)` to the class of $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)`. -/
theorem IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoOdd
    (hn : Odd n) {f : ℕ} (hf : 2 ≤ f) :
    ∃ e' : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n),
      gradedMap 2 e'.toContinuousMonoidHom.toMonoidHom
          e'.toContinuousMonoidHom.continuous 1
          (gradedMk 2 (freeProP 2 (Fin n)) 1
            ⟨r, (pLowerCentralSeries_one_eq_proPFrattini Nat.prime_two).symm.le hr⟩) =
        gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoOdd f n (freeProPGen 2 n),
          demushkinWordTwoOdd_mem_pLowerCentralSeries_one (zero_lt_two.trans_le hf) n _⟩ :=
  freeProP.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoOdd _
    (hG.nondegenerate_degreeOneForm hr e)
    hn hf

omit hnalt in
/-- *Labute's normal form modulo $`\lambda_2` for a Demushkin relator, the nonalternating case of
odd rank, at level $`f = \infty`.* Let $`G \cong \langle x_1, \ldots, x_n \mid r\rangle` with
$`r \in \Phi(F)` be a Demushkin group at $`p = 2` with {lean}`n` odd (so that the cup form is
automatically not alternating). Then a continuous automorphism of $`F` carries the class of
{lean}`r` in $`gr_1(F)` to the class of $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`. -/
theorem IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoOddTop
    (hn : Odd n) :
    ∃ e' : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n),
      gradedMap 2 e'.toContinuousMonoidHom.toMonoidHom
          e'.toContinuousMonoidHom.continuous 1
          (gradedMk 2 (freeProP 2 (Fin n)) 1
            ⟨r, (pLowerCentralSeries_one_eq_proPFrattini Nat.prime_two).symm.le hr⟩) =
        gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoOddTop n (freeProPGen 2 n),
          demushkinWordTwoOddTop_mem_pLowerCentralSeries_one n _⟩ :=
  freeProP.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoOddTop _
    (hG.nondegenerate_degreeOneForm hr e)
    hn

/-- *Labute's normal form modulo $`\lambda_2` for a Demushkin relator, the nonalternating case of
even rank.* Let $`G \cong \langle x_1, \ldots, x_n \mid r\rangle` with $`r \in \Phi(F)` be a
Demushkin group at $`p = 2` on which some cup square $`a \smile a` does not vanish, with {lean}`n`
even. Then for every {lean}`a` divisible by $`4` and every $`f \ge 2` a continuous automorphism of
$`F` carries the class of {lean}`r` in $`gr_1(F)` to the class of
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)`. -/
theorem IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoEven
    (hn : Even n) {a f : ℕ} (ha : 4 ∣ a) (hf : 2 ≤ f) :
    ∃ e' : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n),
      gradedMap 2 e'.toContinuousMonoidHom.toMonoidHom
          e'.toContinuousMonoidHom.continuous 1
          (gradedMk 2 (freeProP 2 (Fin n)) 1
            ⟨r, (pLowerCentralSeries_one_eq_proPFrattini Nat.prime_two).symm.le hr⟩) =
        gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoEven a f n (freeProPGen 2 n),
          demushkinWordTwoEven_mem_pLowerCentralSeries_one (dvd_trans (Dvd.intro 2 rfl) ha)
            (zero_lt_two.trans_le hf) n _⟩ :=
  freeProP.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoEven _
    (hG.nondegenerate_degreeOneForm hr e)
    (fun h ↦ hnalt.elim fun a ha ↦
      ha ((freeProP.isAlt_degreeOneForm_iff_forall_cupFp_self_eq_zero hr e).1 h a))
    hn ha hf

end Dyadic

end TauCeti
