/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithful quotient representations and factorization along surjections

Mathlib's {name}`Representation.ofQuotient` descends a representation through a normal subgroup
acting trivially. The kernel always acts trivially, and quotienting by it gives a faithful
representation on the original module, with the caller's scalar and additive structures. Likewise, a
normal subgroup $`N` acts trivially on the coset permutation module $`R[G / N]`
({forward}`Representation.instIsTrivialOfMulActionQuotientCompSubtype`). More generally, when the
kernel of a surjective group homomorphism $`\varphi` from $`G` to $`H` acts trivially, transporting
{name}`Representation.ofQuotient` across the first isomorphism theorem factors the representation
through $`\varphi` ({forward}`Representation.ofSurjective`).

Factoring through a quotient also extends representations across a normal subgroup: a representation
of $`H_1 \le G_1 \le G` trivial on the elements of $`H_1` in a normal subgroup $`N` of $`G` with
$`N \cap G_1 \le H_1` extends to $`H = N H_1`, trivially on $`N`
({forward}`Representation.exists_extension_of_forall_mem_trivial`).

The kernel of the trivial representation is the whole group ({forward}`Representation.ker_trivial`),
and the kernel of a product is the intersection of the kernels ({forward}`Representation.ker_prod`).

## Main declarations

* {forward}`Representation.ker_trivial` and {forward}`Representation.ker_prod`: kernels of trivial
  and product representations.
* {forward}`Representation.isTrivial_comp_ker`: restriction to the kernel is trivial.
* {forward}`Representation.instIsTrivialOfMulActionQuotientCompSubtype`: a normal subgroup $`N` acts
  trivially on $`R[G / N]`.
* {forward}`Representation.ofQuotient_comp_mk'`: restricting {name}`Representation.ofQuotient` along
  the quotient map recovers the original representation.
* {forward}`Representation.injective_ofQuotient_iff`: {name}`Representation.ofQuotient` is faithful
  iff the subgroup is the entire kernel.
* {forward}`Representation.ofSurjective`: factor a representation through a surjective group
  homomorphism whose kernel acts trivially, with characteristic lemmas
  {forward}`Representation.ofSurjective_apply` and {forward}`Representation.ofSurjective_comp`.
* {forward}`Representation.exists_extension_of_forall_mem_trivial`: a representation of
  $`H_1 \le G_1` trivial on $`H_1 \cap N`, for $`N` normal with $`N \cap G_1 \le H_1`, extends to
  $`N H_1`, trivially on $`N`.
-/

public section

namespace Representation

variable {R G M : Type*} [Semiring R] [Group G] [AddCommMonoid M] [Module R M]
    (ρ : Representation R G M)

/-- The trivial representation has kernel the whole group. -/
@[simp]
theorem ker_trivial : (trivial R G M).ker = ⊤ :=
  MonoidHom.ker_one

/-- The kernel of a product is the intersection of the kernels. -/
@[simp]
theorem ker_prod {N : Type*} [AddCommMonoid N] [Module R N] (σ : Representation R G N) :
    (ρ.prod σ).ker = ρ.ker ⊓ σ.ker := by
  ext g
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker]
  refine ⟨fun h ↦ ⟨LinearMap.ext fun x ↦ congr_arg Prod.fst (LinearMap.congr_fun h (x, 0)),
    LinearMap.ext fun y ↦ congr_arg Prod.snd (LinearMap.congr_fun h (0, y))⟩,
    fun h ↦ LinearMap.ext fun x ↦ by simp [h.1, h.2]⟩

/-- Restriction to the kernel is a trivial representation. -/
instance isTrivial_comp_ker : IsTrivial (ρ.comp ρ.ker.subtype) where
  out g := MonoidHom.mem_ker.mp g.property

/-- For a normal subgroup {lean}`N` of {lean}`G`, the restriction of the coset permutation
representation $`R[G / N]` to {lean}`N` is trivial. -/
instance instIsTrivialOfMulActionQuotientCompSubtype (N : Subgroup G) [N.Normal] :
    IsTrivial ((ofMulAction R G (G ⧸ N)).comp N.subtype) where
  out n := by
    ext x
    simp [TauCeti.smul_quotient_eq_self_of_mem n.property]

/-- Restricting a quotient representation along the quotient map recovers the original
representation, on the same module with the caller's scalar and additive structures. -/
@[simp]
theorem ofQuotient_comp_mk' (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] :
    (ρ.ofQuotient S).comp (QuotientGroup.mk' S) = ρ :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ρ.ofQuotient_coe_apply S g v

/-- A quotient representation is faithful exactly when the subgroup removed is the entire
kernel. -/
theorem injective_ofQuotient_iff (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] :
    Function.Injective (ρ.ofQuotient S) ↔ S = ρ.ker := by
  have hS : S ≤ ρ.ker := fun g hg ↦
    MonoidHom.mem_ker.mpr (isTrivial_def (ρ.comp S.subtype) ⟨g, hg⟩)
  have h : ρ.ofQuotient S = QuotientGroup.lift S ρ hS := by
    ext q x
    simp
  rw [h, QuotientGroup.injective_lift_iff]

/-- Factor a representation through a surjective group homomorphism whose kernel acts
trivially. -/
noncomputable def ofSurjective {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    [IsTrivial (ρ.comp φ.ker.subtype)] :
    Representation R H M :=
  (ρ.ofQuotient φ.ker).comp (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom

/-- Evaluating {lean}`ρ.ofSurjective φ hφ` on {lean}`φ g` recovers the action of {lean}`g`. -/
@[simp]
theorem ofSurjective_apply {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    [IsTrivial (ρ.comp φ.ker.subtype)] (g : G) :
    ρ.ofSurjective φ hφ (φ g) = ρ g := by
  ext v
  simp [ofSurjective]

/-- Restricting {lean}`ρ.ofSurjective φ hφ` along {lean}`φ` recovers {lean}`ρ`. -/
@[simp]
theorem ofSurjective_comp {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    [IsTrivial (ρ.comp φ.ker.subtype)] :
    (ρ.ofSurjective φ hφ).comp φ = ρ :=
  MonoidHom.ext (ρ.ofSurjective_apply φ hφ)

/-- *Extending a representation across a normal subgroup.* Let {lean}`N` be a normal subgroup of
{lean}`G` and {lean}`H₁` a subgroup of a subgroup {lean}`G₁` with $`N \cap G_1 \le H_1`. A
representation {lean}`σ` of {lean}`H₁` trivial on the elements of {lean}`H₁` lying in {lean}`N`
extends to $`H = N H_1`: there is a subgroup $`H \ge N` with $`H \cap G_1 = H_1` and a
representation of $`H` trivial on {lean}`N` and restricting to {lean}`σ`. Here $`H` is the preimage
of the image of {lean}`H₁` in $`G / N`, and it acts through that image
({name}`Representation.ofSurjective`). -/
theorem exists_extension_of_forall_mem_trivial {G₁ : Subgroup G} {H₁ : Subgroup G₁}
    {N : Subgroup G} [N.Normal] (hN : ∀ g₁ : G₁, (g₁ : G) ∈ N → g₁ ∈ H₁)
    (σ : Representation R H₁ M) (hσ : ∀ h : H₁, ((h : G₁) : G) ∈ N → σ h = 1) :
    ∃ (H : Subgroup G) (hH₁ : ∀ g₁ : G₁, g₁ ∈ H₁ ↔ (g₁ : G) ∈ H) (hNH : N ≤ H)
      (τ : Representation R H M), (∀ h : H₁, σ h = τ ⟨h, (hH₁ h).mp h.property⟩) ∧
        ∀ n (hn : n ∈ N), τ ⟨n, hNH hn⟩ = 1 := by
  let π := QuotientGroup.mk' N
  let f : H₁ →* G ⧸ N := π.comp (G₁.subtype.comp H₁.subtype)
  -- `σ` factors through the image `f.range` of `H₁` in `G ⧸ N`.
  have : IsTrivial (σ.comp f.rangeRestrict.ker.subtype) := ⟨fun h ↦ hσ h <| by
    simpa [f, π, MonoidHom.ker_rangeRestrict, QuotientGroup.eq_one_iff] using h.property⟩
  let σ' := σ.ofSurjective f.rangeRestrict f.rangeRestrict_surjective
  let H := f.range.comap π
  have hmem (g : G) : g ∈ H ↔ ∃ h : H₁, π ((h : G₁) : G) = π g := by
    simp [H, f]
  have hH₁ (g₁ : G₁) : g₁ ∈ H₁ ↔ (g₁ : G) ∈ H := by
    refine ⟨fun hg ↦ (hmem _).mpr ⟨⟨g₁, hg⟩, rfl⟩, fun hg ↦ ?_⟩
    obtain ⟨h, hh⟩ := (hmem _).mp hg
    have hn : ((h⁻¹ * g₁ : G₁) : G) ∈ N := by
      simpa [π, QuotientGroup.eq] using hh
    simpa using H₁.mul_mem h.property (hN _ hn)
  have hNH : N ≤ H := fun n hn ↦ (hmem n).mpr
    ⟨1, by simp [π, (QuotientGroup.eq_one_iff n).mpr hn]⟩
  let π' : H →* f.range := (π.comp H.subtype).codRestrict f.range fun h ↦ h.property
  have hπ' (x : H) : (π' x : G ⧸ N) = π x := congrArg Subtype.val (MonoidHom.codRestrict_apply ..)
  refine ⟨H, hH₁, hNH, σ'.comp π', fun h ↦ ?_, fun n hn ↦ ?_⟩
  · have : π' ⟨h, (hH₁ h).mp h.property⟩ = f.rangeRestrict h := Subtype.ext (by simp [hπ', f])
    rw [MonoidHom.comp_apply, this, ofSurjective_apply]
  · have : π' ⟨n, hNH hn⟩ = 1 := Subtype.ext (by simpa [hπ', π] using hn)
    rw [MonoidHom.comp_apply, this, map_one]

end Representation
