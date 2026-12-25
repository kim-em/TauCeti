/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.GroupExtension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling a group extension back along a homomorphism

For an extension $`1 \to N \to E \to Q \to 1` and a homomorphism $`q : G \to Q`, the fibre product
$`G \times_Q E = \{(g, e) \mid q(g) = \pi(e)\}` is an extension of $`G` by the same kernel $`N`
({forward}`GroupExtension.pullback`). Its splittings are exactly the lifts of $`q` through $`E`
({forward}`GroupExtension.pullbackSplittingEquiv`), so the pullback turns the question whether $`q`
lifts into the question whether an extension of $`G` splits. If $`S` is central, so is its pullback
({forward}`GroupExtension.range_pullback_inl_le_center`).

## Main definitions

* {forward}`GroupExtension.pullbackSubgroup` of $`S` and $`q`: the fibre product of $`q` and
  {name}`GroupExtension.rightHom` of $`S`, a subgroup of $`G \times E`.
* {forward}`GroupExtension.pullback` of $`S` along $`q`: the pulled-back extension
  $`1 \to N \to G \times_Q E \to G \to 1`.
* {forward}`GroupExtension.pullbackSnd` of $`S` and $`q`: the projection of the fibre product to
  $`E`, covering $`q`.
* {forward}`GroupExtension.pullbackSubgroupProdInl`: for a second extension $`T` of $`Q`, the
  inclusion of the product of the two kernels into the fibre product of the two projections.
* {forward}`GroupExtension.pullbackSectionComap`: a section of the pullback along $`q`, read along
  $`f : G' \to G`, as a section of the pullback along {name}`MonoidHom.comp` of $`q` and $`f`.

## Main results

* {forward}`GroupExtension.equivPullback`: a map of extensions inducing an isomorphism on kernels
  identifies its source with the pullback over its base.
* {forward}`GroupExtension.pullbackSplittingEquiv`: splittings of the pullback are the homomorphisms
  $`\ell : G \to E` with $`\operatorname{rightHom}_S \circ \ell = q`.
* {forward}`GroupExtension.nonempty_splitting_pullback_iff`: the pullback splits exactly when $`q`
  lifts.
* {forward}`GroupExtension.range_pullback_inl_le_center`: the pullback of a central extension is
  central.
-/

public section

namespace GroupExtension

variable {N E Q G : Type*} [Group N] [Group E] [Group Q] [Group G]
  (S : GroupExtension N E Q) (q : G →* Q)

/-- The fibre product of {lean}`q : G →* Q` and the projection of the extension {lean}`S`, as the
subgroup of pairs $`(g, e)` of $`G \times E` with {lean}`fun (g : G) (e : E) => q g = S.rightHom e`:
the equalizer of {lean}`q ∘ (Prod.fst : G × E → G)` and {lean}`S.rightHom ∘ (Prod.snd : G × E → E)`.
-/
def pullbackSubgroup : Subgroup (G × E) :=
  (q.comp (MonoidHom.fst G E)).eqLocus (S.rightHom.comp (MonoidHom.snd G E))

@[simp]
theorem mem_pullbackSubgroup {p : G × E} :
    p ∈ S.pullbackSubgroup q ↔ q p.1 = S.rightHom p.2 :=
  Iff.rfl

/-- *The pullback of an extension along a homomorphism.* For {lean}`q : G →* Q`, the extension
$`1 \to N \to G \times_Q E \to G \to 1` whose kernel map is {lean}`fun n => ((1 : G), S.inl n)` and
whose projection is the first coordinate. -/
def pullback : GroupExtension N (S.pullbackSubgroup q) G where
  inl :=
    { toFun n := ⟨(1, S.inl n), by simp [mem_pullbackSubgroup, rightHom_inl]⟩
      map_one' := by ext <;> simp
      map_mul' n n' := by ext <;> simp }
  rightHom := (MonoidHom.fst G E).comp (S.pullbackSubgroup q).subtype
  inl_injective n n' h :=
    S.inl_injective (congrArg (fun x : S.pullbackSubgroup q => (x : G × E).2) h)
  range_inl_eq_ker_rightHom := by
    ext ⟨⟨g, e⟩, hge⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.coe_comp, MonoidHom.coe_mk,
      OneHom.coe_mk, Subgroup.coe_subtype, Function.comp_apply, MonoidHom.coe_fst]
    constructor
    · rintro ⟨n, hn⟩
      exact (congrArg (fun x : S.pullbackSubgroup q => (x : G × E).1) hn).symm
    · rintro rfl
      have he : e ∈ S.rightHom.ker := by
        rw [MonoidHom.mem_ker, ← (S.mem_pullbackSubgroup q).1 hge, map_one]
      rw [← S.range_inl_eq_ker_rightHom] at he
      obtain ⟨n, rfl⟩ := he
      exact ⟨n, rfl⟩
  rightHom_surjective g := by
    obtain ⟨e, he⟩ := S.rightHom_surjective (q g)
    exact ⟨⟨(g, e), (S.mem_pullbackSubgroup q).2 he.symm⟩, rfl⟩

@[simp]
theorem coe_pullback_inl (n : N) : ((S.pullback q).inl n : G × E) = (1, S.inl n) :=
  (rfl)

@[simp]
theorem pullback_rightHom_apply (x : S.pullbackSubgroup q) :
    (S.pullback q).rightHom x = (x : G × E).1 :=
  (rfl)

/-- The projection of the fibre product to the middle group {lean}`E` of {lean}`S`. -/
def pullbackSnd : S.pullbackSubgroup q →* E :=
  (MonoidHom.snd G E).comp (S.pullbackSubgroup q).subtype

@[simp]
theorem pullbackSnd_apply (x : S.pullbackSubgroup q) : S.pullbackSnd q x = (x : G × E).2 :=
  (rfl)

/-- The projection to {lean}`E` covers {lean}`q`. -/
theorem rightHom_comp_pullbackSnd :
    S.rightHom.comp (S.pullbackSnd q) = q.comp (S.pullback q).rightHom := by
  ext x
  exact ((S.mem_pullbackSubgroup q).1 x.property).symm

/-- The projection to {lean}`E` restricts to the kernel map of {lean}`S` on the kernel. -/
theorem pullbackSnd_comp_inl : (S.pullbackSnd q).comp (S.pullback q).inl = S.inl := by
  ext n
  rfl

/-- For a second extension {lean}`T : GroupExtension N' E' Q`, the inclusion
{lean}`fun ((n', n) : N' × N) => (T.inl n', S.inl n)` of the product of the two kernels into the
fibre product $`E' \times_Q E` of the two projections. -/
def pullbackSubgroupProdInl {N' E' : Type*} [Group N'] [Group E'] (T : GroupExtension N' E' Q) :
    N' × N →* S.pullbackSubgroup T.rightHom :=
  (T.inl.prodMap S.inl).codRestrict _ fun p => by simp [rightHom_inl]

@[simp]
theorem coe_pullbackSubgroupProdInl {N' E' : Type*} [Group N'] [Group E']
    (T : GroupExtension N' E' Q) (p : N' × N) :
    (S.pullbackSubgroupProdInl T p : E' × E) = (T.inl p.1, S.inl p.2) :=
  (rfl)

section Comparison

variable {N' E' : Type*} [Group N'] [Group E'] (T : GroupExtension N' E' G)
  (φ : E' →* E) (e : N' ≃* N) (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom)

/-- A morphism of group extensions inducing an isomorphism on kernels identifies the source
extension with the pullback of the target. The comparison sends $`x` to
{lean}`fun x => (T.rightHom x, φ x)`. The kernel of the pullback is labelled by the source kernel
using {lean}`e`. -/
noncomputable def equivPullback : T.Equiv ((S.pullback q).relabelKer e) := by
  let f := (T.rightHom.prod φ).codRestrict (S.pullbackSubgroup q)
    fun x ↦ (S.mem_pullbackSubgroup q).2 (DFunLike.congr_fun hπ x).symm
  refine Equiv.ofMonoidHom f (MonoidHom.ext fun n ↦ Subtype.ext ?_) ?_
  · simp only [relabelKer_inl, MonoidHom.comp_apply, coe_pullback_inl]
    exact Prod.ext (T.rightHom_inl n) (DFunLike.congr_fun hinl n)
  · rw [relabelKer_rightHom]
    exact MonoidHom.ext fun _ ↦ rfl

/-- The coordinates of the comparison are the source projection and the given morphism. -/
@[simp]
theorem coe_equivPullback_apply (x : E') :
    (S.equivPullback q T φ e hinl hπ x : G × E) = (T.rightHom x, φ x) := (rfl)

end Comparison

/-- *Splittings of the pullback are lifts of {lean}`q`.* A splitting $`g \mapsto (g, \mathcal{l} g)`
of the pullback is the same as a homomorphism $`\ell : G \to E` with
$`\operatorname{rightHom}_S \circ \ell = q`. -/
def pullbackSplittingEquiv :
    (S.pullback q).Splitting ≃ {ℓ : G →* E // S.rightHom.comp ℓ = q} where
  toFun s := ⟨(S.pullbackSnd q).comp s.toMonoidHom, by
    rw [← MonoidHom.comp_assoc, rightHom_comp_pullbackSnd, MonoidHom.comp_assoc]
    ext g
    exact congrArg q (Splitting.rightHom_splitting s g)⟩
  invFun ℓ := ⟨
    { toFun g := ⟨(g, ℓ.val g), by
        rw [mem_pullbackSubgroup, ← MonoidHom.comp_apply, ℓ.property]⟩
      map_one' := by ext <;> simp
      map_mul' g g' := by ext <;> simp }, fun _ => rfl⟩
  left_inv s := by
    refine DFunLike.coe_injective (funext fun g => Subtype.ext (Prod.ext ?_ rfl))
    exact (Splitting.rightHom_splitting s g).symm
  right_inv ℓ := by
    ext g
    rfl

@[simp]
theorem coe_pullbackSplittingEquiv_apply (s : (S.pullback q).Splitting) (g : G) :
    (S.pullbackSplittingEquiv q s : G →* E) g = (s g : G × E).2 :=
  (rfl)

@[simp]
theorem coe_pullbackSplittingEquiv_symm_apply (ℓ : {ℓ : G →* E // S.rightHom.comp ℓ = q}) (g : G) :
    ((S.pullbackSplittingEquiv q).symm ℓ g : G × E) = (g, ℓ.val g) :=
  (rfl)

section Comap

variable {G' : Type*} [Group G'] (f : G' →* G)

/-- A section of the pullback of {lean}`S` along {lean}`q`, read at {lean}`fun (g' : G') => f g'`,
as a section of the pullback of {lean}`S` along {lean}`q.comp f`. -/
def pullbackSectionComap (σ : (S.pullback q).Section) : (S.pullback (q.comp f)).Section where
  toFun g := ⟨(g, S.pullbackSnd q (σ (f g))), by
    rw [mem_pullbackSubgroup, MonoidHom.comp_apply, ← MonoidHom.comp_apply S.rightHom,
      rightHom_comp_pullbackSnd, MonoidHom.comp_apply, σ.rightHom_section]⟩
  rightInverse_rightHom _ := S.pullback_rightHom_apply _ _

@[simp]
theorem coe_pullbackSectionComap_apply (σ : (S.pullback q).Section) (g : G') :
    (S.pullbackSectionComap q f σ g : G' × E) = (g, S.pullbackSnd q (σ (f g))) :=
  (rfl)

/-- {name}`GroupExtension.pullbackSectionComap` sends a normalized section to a normalized section.
-/
theorem pullbackSectionComap_apply_one {σ : (S.pullback q).Section} (hσ : σ 1 = 1) :
    S.pullbackSectionComap q f σ 1 = 1 :=
  Subtype.ext (Prod.ext (by simp) (by simp [hσ]))

end Comap

/-- *The pullback splits exactly when {lean}`q` lifts through {lean}`S`.* -/
theorem nonempty_splitting_pullback_iff :
    Nonempty (S.pullback q).Splitting ↔ ∃ ℓ : G →* E, S.rightHom.comp ℓ = q :=
  ⟨fun ⟨s⟩ => ⟨_, (S.pullbackSplittingEquiv q s).property⟩,
    fun ⟨ℓ, hℓ⟩ => ⟨(S.pullbackSplittingEquiv q).symm ⟨ℓ, hℓ⟩⟩⟩

/-- *The pullback of a central extension is central.* -/
theorem range_pullback_inl_le_center (hS : S.inl.range ≤ Subgroup.center E) :
    (S.pullback q).inl.range ≤ Subgroup.center (S.pullbackSubgroup q) := by
  rintro _ ⟨n, rfl⟩
  refine Subgroup.mem_center_iff.2 fun x => Subtype.ext (Prod.ext ?_ ?_)
  · simp
  · exact Subgroup.mem_center_iff.1 (hS ⟨n, rfl⟩) (x : G × E).2

end GroupExtension
