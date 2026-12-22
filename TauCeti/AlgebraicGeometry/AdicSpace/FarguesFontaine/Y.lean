/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
import scripts.DocRoles

set_option doc.verso true

/-!
# The open subset $`\mathcal{Y} = D(p) \cap D([\varpi])` of
$`\operatorname{Spa}(A_{\inf}, A_{\inf})`

Let $`p` be a prime, $`R` a commutative ring and $`\varpi : R`, and give the Witt vectors
$`\mathbb{W} R` the $`(p, [\varpi])`-adic topology, where $`[\varpi]` is the Teichmüller
representative of $`\varpi`. When $`R = \mathcal{O}_F` is the ring of integers of a complete perfect
nonarchimedean field $`F` of characteristic $`p` and $`\varpi` is a pseudouniformiser, this is the
Huber ring $`A_{\inf} = W(\mathcal{O}_F)`. The adic Fargues–Fontaine curve is the quotient
$`\mathcal{Y} / \varphi^{\mathbb{Z}}` of the open subset

```
𝒴 = {v ∈ Spa(A_inf, A_inf) : v(p [ϖ]) ≠ 0} = D(p) ∩ D([ϖ])
```

of its adic spectrum by the Witt-vector Frobenius $`\varphi`, which acts on points by
$`v \mapsto v \circ \varphi`.

This file defines $`\mathcal{Y}` and proves its first properties.

* $`\mathcal{Y}` is open in $`\operatorname{Spa}(A_{\inf}, A_{\inf})`, being cut out by
  $`v(p [\varpi]) \ne 0`.
* The analytic locus of $`\operatorname{Spa}(A_{\inf}, A^+)` is $`D(p) \cup D([\varpi])`, for every
  plus ring $`A^+`. In particular $`\mathcal{Y}` consists of analytic points.
* Pulling back along $`\varphi` preserves $`\mathcal{Y}`, and when $`R` is perfect of characteristic
  $`p` a point lies in $`\mathcal{Y}` exactly when its pullback does, so the group
  $`\varphi^{\mathbb{Z}}` acts on $`\mathcal{Y}`.
* At a point $`v \in \mathcal{Y}` the values $`v(p)` and $`v([\varpi])` are power-comparable: every
  power of either one strictly dominates some power of the other.
* Writing $`\kappa(v) \ge a / b` for $`v([\varpi])^b \le v(p)^a` (and $`\kappa(v) \le a / b` for the
  reverse inequality), which assigns no real number to a higher-rank valuation, Frobenius multiplies
  the radius: $`\kappa(\varphi v) \ge a / b` exactly when $`\kappa(v) \ge a / (p b)`, and likewise
  for $`\le`. Since $`\varphi [\varpi] = [\varpi]^p` and $`\varphi p = p`, this holds at every point
  of $`\operatorname{Spv}(\mathbb{W} R)`.

## Main definitions

* {forward}`TauCeti.FarguesFontaine.frobeniusHomeomorph` : Frobenius as a self-homeomorphism of
  $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.spaY` : the subset $`\mathcal{Y} = D(p) \cap D([\varpi])` of
  $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`.

## Main results

* {forward}`TauCeti.FarguesFontaine.isOpen_val_preimage_spaY` : $`\mathcal{Y}` is open in
  $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`.
* {forward}`TauCeti.FarguesFontaine.mem_spaAnalytic_iff_of_isAdic` : the analytic locus is
  $`D(p) \cup D([\varpi])`.
* {forward}`TauCeti.FarguesFontaine.spaY_subset_spaAnalytic` : $`\mathcal{Y}` lies in the analytic
  locus.
* {forward}`TauCeti.FarguesFontaine.comap_frobenius_mem_spaY_iff` : $`\mathcal{Y}` is stable under
  Frobenius and its inverse.
* {forward}`TauCeti.FarguesFontaine.exists_pow_vlt_of_mem_spaY` : power comparison of $`v(p)` and
  $`v([\varpi])`.
* {forward}`TauCeti.FarguesFontaine.comap_frobenius_teichmuller_pow_vle_natCast_pow_iff` and
  {forward}`TauCeti.FarguesFontaine.comap_frobenius_natCast_pow_vle_teichmuller_pow_iff` : Frobenius
  multiplies the radius $`\kappa` by $`p`.

## References

* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  Astérisque 406 (2018).
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, lecture notes, Arizona Winter School 2017,
  §§3.1–3.2.
* P. Scholze and J. Weinstein, _Berkeley lectures on p-adic geometry_, Lecture 12.
-/

public section

namespace TauCeti.FarguesFontaine

open TauCeti.ValuationSpectrum _root_.WittVector

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]

section CharP

variable {p} [CharP R p] {ϖ : R}

/-- Pulling back along Frobenius does not change whether {lean}`p` and $`[\varpi]` vanish:
$`\varphi p = p`, and $`\varphi [\varpi] = [\varpi]^p` vanishes exactly when $`[\varpi]` does,
supports being prime. -/
private theorem notMem_supp_comap_frobenius_iff (v : Spv (WittVector p R)) :
    ((p : WittVector p R) ∉ (comap frobenius v).supp ∧
        teichmuller p ϖ ∉ (comap frobenius v).supp) ↔
      (p : WittVector p R) ∉ v.supp ∧ teichmuller p ϖ ∉ v.supp := by
  rw [supp_comap, Ideal.mem_comap, Ideal.mem_comap, map_natCast, frobenius_teichmuller,
    Ideal.IsPrime.pow_mem_iff_mem inferInstance p (Fact.out : p.Prime).pos]

/-- *Frobenius multiplies the radius by {lean}`p`, from below.* Read $`\kappa(v) \ge a / b` as
$`v([\varpi])^b \le v(p)^a`. Then $`\kappa(\varphi v) \ge a / b` exactly when
$`\kappa(v) \ge a / (p b)`, since $`\varphi [\varpi] = [\varpi]^p` and $`\varphi p = p`. -/
theorem comap_frobenius_teichmuller_pow_vle_natCast_pow_iff (v : Spv (WittVector p R))
    (a b : ℕ) :
    (comap frobenius v).toValuativeRel.vle (teichmuller p ϖ ^ b) ((p : WittVector p R) ^ a) ↔
      v.toValuativeRel.vle (teichmuller p ϖ ^ (p * b)) ((p : WittVector p R) ^ a) := by
  rw [comap_vle, map_pow, map_pow, frobenius_teichmuller, map_natCast, ← pow_mul]

/-- *Frobenius multiplies the radius by {lean}`p`, from above.* Read $`\kappa(v) \le a / b` as
$`v(p)^a \le v([\varpi])^b`. Then $`\kappa(\varphi v) \le a / b` exactly when
$`\kappa(v) \le a / (p b)`, since $`\varphi [\varpi] = [\varpi]^p` and $`\varphi p = p`. -/
theorem comap_frobenius_natCast_pow_vle_teichmuller_pow_iff (v : Spv (WittVector p R))
    (a b : ℕ) :
    (comap frobenius v).toValuativeRel.vle ((p : WittVector p R) ^ a) (teichmuller p ϖ ^ b) ↔
      v.toValuativeRel.vle ((p : WittVector p R) ^ a) (teichmuller p ϖ ^ (p * b)) := by
  rw [comap_vle, map_pow, map_pow, frobenius_teichmuller, map_natCast, ← pow_mul]

end CharP

variable [TopologicalSpace (WittVector p R)]

/-- *The open subset $`\mathcal{Y} = D(p) \cap D([\varpi])` of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`*: the points of the adic spectrum, with plus ring
all of $`\mathbb{W} R`, at which neither {lean}`p` nor the Teichmüller representative $`[\varpi]`
vanishes. For $`A_{\inf} = W(\mathcal{O}_F)` with its $`(p, [\varpi])`-adic topology, this is the
space whose quotient by Frobenius is the adic Fargues–Fontaine curve. -/
noncomputable def spaY (ϖ : R) : Set (Spv (WittVector p R)) :=
  spa (⊤ : Subring (WittVector p R)) ∩
    {v | (p : WittVector p R) ∉ v.supp ∧ teichmuller p ϖ ∉ v.supp}

/-- Membership in $`\mathcal{Y}`: a point of $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` at
which {lean}`p` and $`[\varpi]` do not vanish. -/
@[simp]
theorem mem_spaY_iff (ϖ : R) (v : Spv (WittVector p R)) :
    v ∈ spaY p ϖ ↔
      v ∈ spa (⊤ : Subring (WittVector p R)) ∧
        (p : WittVector p R) ∉ v.supp ∧ teichmuller p ϖ ∉ v.supp :=
  Iff.rfl

/-- $`\mathcal{Y}` is the locus of $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` where the
single element $`p [\varpi]` does not vanish, the basic open subset
$`\operatorname{Spv}(\mathbb{W} R)(p [\varpi] / p [\varpi])`, since supports are prime. -/
theorem spaY_eq_spa_inter_basicOpen (ϖ : R) :
    spaY p ϖ = spa (⊤ : Subring (WittVector p R)) ∩
      basicOpen ((p : WittVector p R) * teichmuller p ϖ)
        ((p : WittVector p R) * teichmuller p ϖ) := by
  ext v
  rw [basicOpen_self, mem_spaY_iff, Set.mem_inter_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Set.mem_ofPred_eq, ← mem_supp_iff, Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance,
    not_or]

/-- *$`\mathcal{Y}` is open in $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`.* -/
theorem isOpen_val_preimage_spaY (ϖ : R) :
    IsOpen (Subtype.val ⁻¹' spaY p ϖ : Set (spa (⊤ : Subring (WittVector p R)))) := by
  rw [spaY_eq_spa_inter_basicOpen, Set.preimage_inter, Subtype.coe_preimage_self, Set.univ_inter]
  exact (isOpen_basicOpen _ _).preimage continuous_subtypeVal

variable {p} {ϖ : R}

/-- *The analytic locus of $`\operatorname{Spa}(\mathbb{W} R, A^+)` is $`D(p) \cup D([\varpi])`*,
for the $`(p, [\varpi])`-adic topology and any plus ring $`A^+`: a point is analytic exactly when
{lean}`p` or $`[\varpi]` does not vanish at it. -/
theorem mem_spaAnalytic_iff_of_isAdic
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (Aplus : Subring (WittVector p R)) (v : Spv (WittVector p R)) :
    v ∈ spaAnalytic Aplus ↔
      v ∈ spa Aplus ∧ ((p : WittVector p R) ∉ v.supp ∨ teichmuller p ϖ ∉ v.supp) := by
  rw [ValuationSpectrum.mem_spaAnalytic_iff, isAnalyticPoint_iff_not_le_supp_of_isAdic hI,
    Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, not_and_or, SetLike.mem_coe,
    SetLike.mem_coe]

/-- *$`\mathcal{Y}` consists of analytic points* of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, for the $`(p, [\varpi])`-adic topology. -/
theorem spaY_subset_spaAnalytic
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) :
    spaY p ϖ ⊆ spaAnalytic (⊤ : Subring (WittVector p R)) := fun v hv ↦
  (mem_spaAnalytic_iff_of_isAdic hI ⊤ v).mpr ⟨hv.1, Or.inl hv.2.1⟩

/-- *Power comparison on $`\mathcal{Y}`.* At a point $`v \in \mathcal{Y}` of the
$`(p, [\varpi])`-adic Witt vectors, every power $`v(p)^a` strictly dominates some power
$`v([\varpi])^b`, and every power $`v([\varpi])^a` strictly dominates some power $`v(p)^b`. Both
{lean}`p` and $`[\varpi]` are topologically nilpotent, and {lean}`v` is continuous and nonvanishing
at both. The exponent $`b` is necessarily positive, since $`v(p)` and $`v([\varpi])` are at most
$`1`. -/
theorem exists_pow_vlt_of_mem_spaY
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    {v : Spv (WittVector p R)} (hv : v ∈ spaY p ϖ) (a : ℕ) :
    (∃ b : ℕ, v.toValuativeRel.vlt (teichmuller p ϖ ^ b) ((p : WittVector p R) ^ a)) ∧
      ∃ b : ℕ, v.toValuativeRel.vlt ((p : WittVector p R) ^ b) (teichmuller p ϖ ^ a) := by
  obtain ⟨hspa, hp, hϖ⟩ := (mem_spaY_iff p ϖ v).mp hv
  have hcont : v.IsContinuous := ((mem_spa_iff _ v).mp hspa).1
  exact ⟨hcont.exists_pow_vlt_of_isTopologicallyNilpotent
      (IsAdic.isTopologicallyNilpotent_of_mem hI (Ideal.subset_span (by simp)))
      fun h ↦ hp (Ideal.IsPrime.mem_of_pow_mem inferInstance a h),
    hcont.exists_pow_vlt_of_isTopologicallyNilpotent
      (IsAdic.isTopologicallyNilpotent_of_mem hI (Ideal.subset_span (by simp)))
      fun h ↦ hϖ (Ideal.IsPrime.mem_of_pow_mem inferInstance a h)⟩

section CharP

variable [CharP R p]

/-- *Frobenius preserves $`\mathcal{Y}`*: pulling a point of $`\mathcal{Y}` back along the
Witt-vector Frobenius gives a point of $`\mathcal{Y}`, for the $`(p, [\varpi])`-adic topology in
characteristic {lean}`p`. -/
theorem comap_frobenius_mem_spaY
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    {v : Spv (WittVector p R)} (hv : v ∈ spaY p ϖ) : comap frobenius v ∈ spaY p ϖ := by
  rw [mem_spaY_iff] at hv ⊢
  exact ⟨comap_mem_spa (TauCeti.WittVector.continuous_frobenius hI)
    (fun _ _ ↦ Subring.mem_top _) hv.1, (notMem_supp_comap_frobenius_iff v).mpr hv.2⟩

/-- *$`\mathcal{Y}` is stable under Frobenius and its inverse.* For a perfect ring {lean}`R` of
characteristic {lean}`p` and the $`(p, [\varpi])`-adic topology, a point of
$`\operatorname{Spv}(\mathbb{W} R)` lies in $`\mathcal{Y}` exactly when its pullback along the
Witt-vector Frobenius does, so the group $`\varphi^{\mathbb{Z}}` acts on $`\mathcal{Y}`. -/
theorem comap_frobenius_mem_spaY_iff [PerfectRing R p]
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (v : Spv (WittVector p R)) : comap frobenius v ∈ spaY p ϖ ↔ v ∈ spaY p ϖ := by
  refine ⟨fun h ↦ ?_, comap_frobenius_mem_spaY hI⟩
  -- `v` is the pullback of `comap φ v` along the continuous inverse `φ⁻¹`
  have hcomp : (frobenius : WittVector p R →+* WittVector p R).comp
      ((frobeniusEquiv p R).symm : WittVector p R →+* WittVector p R) = RingHom.id _ :=
    RingHom.ext fun x ↦ by simpa using (frobeniusEquiv p R).apply_symm_apply x
  have hv : comap ((frobeniusEquiv p R).symm : WittVector p R →+* WittVector p R)
      (comap frobenius v) = v := by
    rw [← Function.comp_apply (f := comap _), ← comap_comp, hcomp, comap_id, id]
  rw [mem_spaY_iff] at h ⊢
  exact ⟨hv ▸ comap_mem_spa (TauCeti.WittVector.continuous_frobeniusEquiv_symm hI)
    (fun _ _ ↦ Subring.mem_top _) h.1, (notMem_supp_comap_frobenius_iff v).mp h.2⟩

variable [PerfectRing R p]

noncomputable section

/-- Pullback along Witt Frobenius, as a homeomorphism of $`\mathcal{Y}`. -/
def frobeniusHomeomorph
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) :
    spaY p ϖ ≃ₜ spaY p ϖ := by
  let e := frobeniusEquiv p R
  let h : Spv (WittVector p R) ≃ₜ Spv (WittVector p R) :=
    { toFun := comap (e : WittVector p R →+* WittVector p R)
      invFun := comap (e.symm : WittVector p R →+* WittVector p R)
      left_inv := fun v ↦ by
        rw [← Function.comp_apply (f := comap _) (g := comap _), ← comap_comp]
        simp
      right_inv := fun v ↦ by
        rw [← Function.comp_apply (f := comap _) (g := comap _), ← comap_comp]
        simp
      continuous_toFun := continuous_comap _
      continuous_invFun := continuous_comap _ }
  exact h.subtype fun v ↦ (comap_frobenius_mem_spaY_iff hI v).symm

/-- On underlying valuations, the Frobenius homeomorphism is pullback along Frobenius. -/
@[simp]
theorem frobeniusHomeomorph_apply_val
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) (v : spaY p ϖ) :
    (frobeniusHomeomorph hI v).val = comap frobenius v.val := (rfl)

/-- The inverse Frobenius homeomorphism is pullback along inverse Witt Frobenius. -/
@[simp]
theorem frobeniusHomeomorph_symm_apply_val
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) (v : spaY p ϖ) :
    ((frobeniusHomeomorph hI).symm v).val =
      comap ((frobeniusEquiv p R).symm : WittVector p R →+* WittVector p R) v.val := (rfl)

/-- Positive powers of the Frobenius homeomorphism are the usual Frobenius iterates. -/
theorem frobeniusHomeomorph_pow_apply_val
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) (k : ℕ)
    (v : spaY p ϖ) :
    ((frobeniusHomeomorph hI ^ k) v).val = (comap frobenius)^[k] v.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    exact congrArg (comap frobenius) ih

end

end CharP

end TauCeti.FarguesFontaine
