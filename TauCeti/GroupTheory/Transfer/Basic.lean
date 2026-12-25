/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.GroupTheory.TransversalWord
public import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitivity of the transfer homomorphism

Let $`H` be a subgroup of finite index of a group $`G` and let $`\phi` from $`H` to $`A` be a
homomorphism to a commutative group. This file complements Mathlib's {name}`MonoidHom.transfer` with
the three structural properties of the transfer $`V_\phi`, from $`G` to $`A`,:

* it can be computed from any family of coset representatives indexed by a finite type, with any
  compatible labelling of the permutation action of $`g`:
  $`V_\phi(g) = \prod_i \phi(t_{\pi i}^{-1} g t_i)` whenever $`g t_i H = t_{\pi i} H`;
* it is natural in the commutative target and invariant under isomorphisms of the ambient group;
* it is *transitive*: for subgroups $`K \le H \le G` with $`K` of finite index, the transfer from
  $`G` to $`K` is the transfer from $`G` to $`H` followed by the transfer from $`H` to $`K`.

Finite indices that follow from the other hypotheses are not assumed: in the first property the
index of $`H` is finite because the family is finite, an isomorphism carries a subgroup of finite
index to one of finite index, and in a tower $`K \le H` the index of $`H` divides that of $`K`.

## Main results

* {forward}`MonoidHom.transfer_eq_prod_of_bijective`: the transfer computed from an arbitrary
  indexed family of coset representatives.
* {forward}`MonoidHom.transfer_eq_prod_mul_out`: for a normal subgroup, computation by right
  multiplication of quotient representatives, matching the factor-set convention.
* {forward}`MonoidHom.transfer_eq_prod_out`: computation with the chosen representatives
  {name}`Quotient.out` of $`q`, as a product of the values at the cocycle
  {name}`QuotientGroup.outCocycle`.
* {forward}`MonoidHom.transfer_comp`: the transfer is natural in the commutative target, and
  {forward}`MonoidHom.transfer_one`: the transfer of the trivial homomorphism is trivial.
* {forward}`MonoidHom.transfer_apply_of_mulEquiv`: the transfer is invariant under an isomorphism of
  ambient groups carrying one subgroup onto the other.
* {forward}`MonoidHom.apply_transfer_eq_self_of_conj`: for a normal subgroup, an endomorphism of the
  target intertwining $`\phi` with a conjugation fixes the values of the transfer, and
  {forward}`MonoidHom.transfer_apply_of_mem`: on the subgroup, the transfer is the product of
  $`\phi` over the conjugates by quotient representatives.
* {forward}`MonoidHom.transfer_top`: the transfer to the improper subgroup $`\top` is $`\phi`
  itself.
* {forward}`MonoidHom.transfer_comp_subtype`: the transfer of the restriction of a homomorphism
  $`\psi : G \to A` to $`H` is $`g \mapsto \psi(g)^{[G : H]}`.
* {forward}`MonoidHom.transfer_transfer`: transitivity of the transfer along a tower
  $`K \le H \le G`.
* {forward}`TauCeti.transfer_eq_prod_lWord`: computation with the transversal words used by
  cohomological corestriction.

## References

* K. S. Brown, _Cohomology of Groups_, Chapter III, §9.
-/

public section

namespace MonoidHom

open Subgroup Subgroup.leftTransversals
open QuotientGroup (mk_out_smul mk_mul_out_smul outCocycle)

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [CommGroup A]

section

variable (ϕ : H →* A)

/-- The transfer computed from coset representatives indexed by a finite type: if $`i \mapsto f i H`
is a bijection onto $`G / H` and {lean}`π` labels the action of {lean}`g`, in the sense that
{lean}`∀ i, ((g * f i : G) : G ⧸ H) = (f (π i) : G ⧸ H)`, then
$`\operatorname{transfer}(\phi, g) = \prod_i \phi(f(\pi(i))^{-1} g f(i))`. Unlike
{name}`transfer_def`, which is phrased with a {name}`LeftTransversal` indexed by $`G / H` itself,
the index type {lean}`ι` here is arbitrary; such a {lean}`π` is automatically a permutation of
{lean}`ι`. The index of {lean}`H` is finite because {lean}`ι` is. -/
theorem transfer_eq_prod_of_bijective {ι : Type*} [Fintype ι] (f : ι → G)
    (hf : Function.Bijective fun i ↦ (f i : G ⧸ H)) (g : G) (π : ι → ι)
    (hπ : ∀ i, (f (π i) : G ⧸ H) = (g * f i : G)) :
    haveI : H.FiniteIndex := @finiteIndex_of_finite_quotient _ _ H (.of_surjective _ hf.2)
    transfer ϕ g = ∏ i, ϕ ⟨(f (π i))⁻¹ * (g * f i), QuotientGroup.eq.mp (hπ i)⟩ := by
  have : H.FiniteIndex := @finiteIndex_of_finite_quotient _ _ H (.of_surjective _ hf.2)
  let σ := Equiv.ofBijective _ hf
  have hσ : ∀ q, ((f (σ.symm q) : G) : G ⧸ H) = q := Equiv.ofBijective_apply_symm_apply _ hf
  let _ := H.fintypeQuotientOfFiniteIndex
  have hgσ : ∀ i, σ (π i) = g • σ i := fun i ↦ by
    simpa [σ, Equiv.ofBijective_apply, MulAction.Quotient.smul_mk] using hπ i
  rw [transfer_def ϕ ⟨_, isComplement_range_left hσ⟩, diff]
  -- Reindex the product over `G ⧸ H` along the bijection `(g • ·) ∘ σ : ι → G ⧸ H`; the factor
  -- at `g • σ i` is matched with the one at `i` using `σ⁻¹ (g • σ i) = π i`.
  refine (Fintype.prod_bijective _ ((MulAction.bijective g).comp σ.bijective) _ _ fun i ↦ ?_).symm
  simp [smul_apply_eq_smul_apply_inv_smul, IsComplement.leftQuotientEquiv_apply hσ,
    σ.symm_apply_eq.mpr (hgσ i).symm]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- For a normal finite-index subgroup, the transfer may be computed by multiplying on the
right of quotient representatives. This convention makes the transfer of a representative the
product of the corresponding factor-set values. -/
theorem transfer_eq_prod_mul_out [H.Normal] [H.FiniteIndex] (g : G) :
    transfer ϕ g = ∏ q : G ⧸ H,
      ϕ ⟨q.out * g * (q * (g : G ⧸ H)).out⁻¹, by
        apply (QuotientGroup.eq_one_iff _).mp
        simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩ := by
  have hf : Function.Bijective fun q : G ⧸ H => (q.out⁻¹ : G ⧸ H) := by
    simpa using (Equiv.inv (G ⧸ H)).bijective
  have hπ : ∀ q : G ⧸ H,
      (((q * (g : G ⧸ H)⁻¹).out⁻¹ : G) : G ⧸ H) = (g * q.out⁻¹ : G) := by
    intro q
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  -- Use the inverse representatives as a left transversal, then reindex by right multiplication.
  rw [transfer_eq_prod_of_bijective ϕ (fun q : G ⧸ H => q.out⁻¹) hf g
    (fun q => q * (g : G ⧸ H)⁻¹) hπ]
  refine (Fintype.prod_equiv (Equiv.mulRight (g : G ⧸ H)) _ _ ?_).symm
  intro q
  congr 1
  apply Subtype.ext
  simp [mul_assoc]

/-- The transfer of {lean}`ϕ` at {lean}`g` is the product of {lean}`ϕ` at the cocycle
$`\operatorname{outCocycle}(g, q)`, the element of {lean}`H` with
{lean}`∀ q : G ⧸ H, g * q.out = (g • q).out * outCocycle g q`, over the cosets $`q`. -/
theorem transfer_eq_prod_out [H.FiniteIndex] [Fintype (G ⧸ H)] (g : G) :
    transfer ϕ g = ∏ q : G ⧸ H, ϕ (outCocycle g q) := by
  rw [transfer_eq_prod_of_bijective ϕ _ (by simp) g _ (mk_out_smul g)]
  exact Fintype.prod_congr _ _ fun q ↦ congrArg ϕ (Subtype.ext (by simp [mul_assoc]))

/-- The transfer is natural in the commutative target. -/
@[simp]
theorem transfer_comp [H.FiniteIndex] {B : Type*} [CommGroup B] (χ : A →* B) :
    transfer (χ.comp ϕ) = χ.comp (transfer ϕ) := by
  -- Compute both sides with the same transversal; `χ` then commutes with the product.
  ext
  simp [transfer_eq_prod_out]

/-- The transfer is invariant under an isomorphism {lean}`e : G ≃* G'` carrying {lean}`H` onto
{lean}`H'` (which then also has finite index): if {lean}`ϕ' : H' →* A` corresponds to
{lean}`ϕ : H →* A` along {lean}`e`, then
$`\operatorname{transfer}(\phi', e(g)) = \operatorname{transfer}(\phi, g)`. -/
theorem transfer_apply_of_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') {H' : Subgroup G'}
    [H.FiniteIndex] (he : H.map (e : G →* G') = H') (ϕ' : H' →* A)
    (hϕ : ∀ h : H, ϕ' ⟨e h, he ▸ mem_map_of_mem _ h.property⟩ = ϕ h) (g : G) :
    haveI := (he ▸ Subgroup.FiniteIndex.map_of_surjective (f := (e : G →* G')) H
        e.surjective : H'.FiniteIndex)
    transfer ϕ' (e g) = transfer ϕ g := by
  let _ := H.fintypeQuotientOfFiniteIndex
  have he : ∀ g, e g ∈ H' ↔ g ∈ H := fun _ ↦ he ▸ mem_map_iff_mem e.injective
  -- `e` carries the `Quotient.out` transversal of `H` to a transversal of `H'`, though not to
  -- the one `Quotient.out` picks there.
  rw [transfer_eq_prod_of_bijective ϕ' _ (mk_mulEquiv_out_bijective e he) (e g) (g • ·)
    (fun q ↦ by simpa [QuotientGroup.eq, ← he] using QuotientGroup.eq.mp (mk_out_smul g q)),
    transfer_eq_prod_out]
  simp [← hϕ, mul_assoc]

/-- The transfer of the trivial homomorphism is trivial. -/
@[simp]
theorem transfer_one [H.FiniteIndex] : transfer (1 : H →* A) = 1 := by
  ext
  simp [transfer_eq_prod_out]

/-- *Conjugation invariance of the transfer.* For a normal subgroup {lean}`H` and $`a : G`, an
endomorphism {lean}`χ` of {lean}`A` that intertwines {lean}`ϕ` with conjugation by {lean}`a` on
{lean}`H` fixes every value of the transfer of {lean}`ϕ`. -/
theorem apply_transfer_eq_self_of_conj [H.Normal] [H.FiniteIndex] (a : G) (χ : A →* A)
    (hχ : ∀ h : H, χ (ϕ h) = ϕ (MulAut.conjNormal a h)) (g : G) :
    χ (transfer ϕ g) = transfer ϕ g := by
  have he : H.map (MulAut.conj a⁻¹).toMonoidHom = H := Subgroup.Normal.map_conj_eq H a⁻¹
  -- `χ ∘ ϕ` corresponds to `ϕ` along conjugation by `a⁻¹`, and the transfer to the commutative
  -- group `A` takes the same value on `g` and on its conjugates.
  have key := transfer_apply_of_mulEquiv ϕ (MulAut.conj a⁻¹) he (χ.comp ϕ) (fun h ↦ ?_) g
  · simpa only [transfer_comp, comp_apply, map_inv, MulAut.conj_inv_apply, map_mul,
      inv_mul_cancel_comm] using key
  · rw [comp_apply, hχ]
    exact congrArg ϕ (Subtype.ext (by simp [MulAut.conjNormal_apply, mul_assoc]))

/-- *On a normal subgroup the transfer is the norm.* For a normal subgroup {lean}`H` and $`h \in H`,
the transfer of {lean}`ϕ` at {lean}`h` is the product of {lean}`ϕ` at the conjugates of {lean}`h` by
the chosen representatives ({name}`Quotient.out`) of the cosets $`q \in G / H`. -/
theorem transfer_apply_of_mem [H.Normal] [H.FiniteIndex] (h : H) :
    transfer ϕ h = ∏ q : G ⧸ H, ϕ (MulAut.conjNormal q.out h) := by
  rw [transfer_eq_prod_mul_out]
  refine Finset.prod_congr rfl fun q _ ↦ congrArg ϕ (Subtype.ext ?_)
  simp [MulAut.conjNormal_apply, (QuotientGroup.eq_one_iff (h : G)).mpr h.property]

/-- The transfer to the improper subgroup $`\top \le G` is {lean}`ϕ` itself, read on {lean}`G`. -/
@[simp]
theorem transfer_top (ϕ : (⊤ : Subgroup G) →* A) (g : G) : transfer ϕ g = ϕ ⟨g, mem_top g⟩ := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have hbij : Function.Bijective fun _ : Unit ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun q ↦ ⟨(), Subsingleton.elim _ _⟩⟩
  rw [transfer_eq_prod_of_bijective ϕ (fun _ : Unit ↦ (1 : G)) hbij g _root_.id
    (fun _ ↦ Subsingleton.elim _ _)]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, inv_one, one_mul, mul_one,
    Finset.prod_singleton]

end

/-- *The transfer of a restriction is a power.* For a homomorphism {lean}`ψ : G →* A`, the transfer
of its restriction to a finite-index subgroup {lean}`H` sends {lean}`g` to $`\psi(g)^{[G : H]}`. -/
@[simp]
theorem transfer_comp_subtype [H.FiniteIndex] (ψ : G →* A) (g : G) :
    transfer (ψ.comp H.subtype) g = ψ g ^ H.index := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  rw [transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  simp only [comp_apply, coe_subtype, map_mul, map_inv, map_pow, inv_mul_cancel_comm,
    Finset.prod_pow_eq_pow_sum, ← index_eq_sum_minimalPeriod H g]

/-- *Transitivity of the transfer.* For subgroups $`K \le H \le G` with {lean}`K` of finite index
(so that {lean}`H` has finite index too), the transfer from {lean}`G` to {lean}`K` is the transfer
from {lean}`G` to {lean}`H` of the transfer from {lean}`H` to {lean}`K`; the inner transfer is that
of {lean}`ϕ` viewed on {lean}`K.subgroupOf H` via {name}`subgroupOfEquivOfLe`. -/
@[simp]
theorem transfer_transfer {K : Subgroup G} (hKH : K ≤ H) [K.FiniteIndex] (ϕ : K →* A) :
    haveI := finiteIndex_of_le hKH
    transfer (transfer (ϕ.comp (subgroupOfEquivOfLe hKH : K.subgroupOf H →* K))) =
      transfer ϕ := by
  have := finiteIndex_of_le hKH
  let _ := H.fintypeQuotientOfFiniteIndex
  let _ := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  ext g
  -- Compute the transfer to `K` with the representatives `p.out * k.out`, on which `g` acts by
  -- `(p, k) ↦ (g • p, outCocycle g p • k)`.
  rw [transfer_eq_prod_out, transfer_eq_prod_of_bijective ϕ _ (mk_out_mul_out_bijective hKH) g
    (fun i ↦ (g • i.1, outCocycle g i.1 • i.2)) fun _ ↦ by simp [mk_mul_out_smul, mul_assoc],
    Fintype.prod_prod_type]
  -- Expanding each inner transfer, the two double products agree term by term.
  simp only [transfer_eq_prod_out, MonoidHom.comp_apply]
  refine Fintype.prod_congr _ _ fun p ↦ Fintype.prod_congr _ _ fun k ↦ congrArg ϕ (Subtype.ext ?_)
  -- `subgroupOfEquivOfLe_apply_coe` reads off the underlying element of `G`.
  simp [mul_assoc]

end MonoidHom

namespace TauCeti

variable {G A : Type*} [Group G] [CommGroup A] {U : Subgroup G} [U.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The transfer is the product of the images of the transversal words, for any transversal.
The index convention is the one used by cohomological corestriction. -/
theorem transfer_eq_prod_lWord (t : G ⧸ U → G)
    (ht : ∀ q : G ⧸ U, (QuotientGroup.mk (t q) : G ⧸ U) = q)
    (φ : U →* A) (g : G) :
    MonoidHom.transfer φ g = ∏ q : G ⧸ U, φ ⟨lWord U t q g, lWord_mem U t ht q g⟩ := by
  have htbij : Function.Bijective fun q : G ⧸ U => (t q : G ⧸ U) :=
    ⟨fun _ _ h => by simpa only [ht] using h, fun q => ⟨q, ht q⟩⟩
  have hπ : ∀ q : G ⧸ U, (t (g • q) : G ⧸ U) = (g * t q : G) := by
    intro q
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ht, ht]
  rw [MonoidHom.transfer_eq_prod_of_bijective φ t htbij g (g • ·) hπ]
  calc
    _ = ∏ q : G ⧸ U, φ ⟨lWord U t (g • q) g, lWord_mem U t ht (g • q) g⟩ := by
      apply Finset.prod_congr rfl
      intro q _
      congr 1
      apply Subtype.ext
      simp [lWord_def, mul_assoc]
    _ = ∏ q : G ⧸ U, φ ⟨lWord U t q g, lWord_mem U t ht q g⟩ :=
      Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)

end TauCeti
