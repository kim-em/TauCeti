/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Semisimple.Restriction
public import TauCeti.RepresentationTheory.Semisimplification
import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Semisimplicity of induced representations

Let $`N \le H \le G` with $`N` normal in $`G`, and let $`\rho` be a finite-dimensional semisimple
representation of $`H` over a field $`k`. If the index $`[G : N]` is invertible in $`k` (so finite),
the induced representation $`\operatorname{Ind}_H^G \rho` is semisimple
({forward}`Representation.isSemisimpleRepresentation_ind`). Neither $`G` nor $`H` need be finite,
and $`\rho` need not factor through a finite quotient of $`H`.

The proof restricts to $`N` and then ascends by the relative Maschke theorem
({name}`Representation.isSemisimpleRepresentation_of_comp_subtype`). For $`s \in G`, the generators
$`[\![s \otimes a]\!]` of $`\operatorname{Ind}_H^G \rho` span an $`N`-stable subspace, the image of
the $`N`-equivariant map $`a \mapsto [\![s \otimes a]\!]` out of $`\rho` restricted along
$`n \mapsto s n s^{-1}` ({name}`Representation.indV_mk_comp_conjNormal`). That restriction is
semisimple because the restriction of $`\rho` to the normal subgroup $`N` of $`H` is
({name}`Representation.isSemisimpleRepresentation_comp_subtype`), and these images span
$`\operatorname{Ind}_H^G \rho` ({name}`Representation.iSup_range_indV_mk_eq_top`). This step, that
$`\operatorname{Res}_N \operatorname{Ind}_H^G \rho` is semisimple whenever
$`\operatorname{Res}_N \rho` is, needs neither finite index nor finite dimension and is stated
separately ({forward}`Representation.isSemisimpleRepresentation_ind_comp_subtype`). This is the
averaging argument run over $`G / N` after Mackey's formula
$`\operatorname{Res}_N \operatorname{Ind}_H^G \rho = \bigoplus_{s \in G/H} {}^s (\operatorname{Res}_N \rho)`,
in the form that needs only the spanning images rather than the direct sum. The two facts about the
generator maps hold over any commutative ring and live with the rest of the generator API in
{module}`TauCeti.RepresentationTheory.Induction.Basic`.

Over any field and for any finite-index $`H`, the semisimplification of
$`\operatorname{Ind}_H^G \rho` depends only on that of $`\rho`:
$`(\operatorname{Ind}_H^G \rho)^{ss} \cong (\operatorname{Ind}_H^G (\rho^{ss}))^{ss}`
({forward}`Representation.nonempty_equiv_semisimplification_ind_semisimplification`). Induction from
a finite-index subgroup is exact, so $`\operatorname{Ind}_H^G` of a composition series of $`\rho` is
a filtration of $`\operatorname{Ind}_H^G \rho` whose subquotients are induced from the composition
factors. Under the hypotheses on $`N \le H` above, $`\operatorname{Ind}_H^G (\rho^{ss})` is
semisimple, so induction commutes with semisimplification:
$`(\operatorname{Ind}_H^G \rho)^{ss} \cong \operatorname{Ind}_H^G (\rho^{ss})`
({forward}`Representation.nonempty_equiv_semisimplification_ind`).

## Main results

* {forward}`Representation.isSemisimpleRepresentation_ind_comp_subtype`: if the restriction of
  $`\rho` to $`N` is semisimple, so is the restriction of $`\operatorname{Ind}_H^G \rho` to $`N`,
  with no finiteness assumption.
* {forward}`Representation.isSemisimpleRepresentation_ind`: induction from a subgroup containing a
  normal subgroup of invertible index preserves semisimplicity.
* {forward}`Representation.nonempty_equiv_semisimplification_ind_semisimplification`: for any
  finite-index $`H`,
  $`(\operatorname{Ind}_H^G \rho)^{ss} \cong (\operatorname{Ind}_H^G (\rho^{ss}))^{ss}`.
* {forward}`Representation.nonempty_equiv_semisimplification_ind`: when $`H` contains a normal
  subgroup $`N` of $`G` with $`[G : N]` invertible in $`k`, the semisimplification of
  $`\operatorname{Ind}_H^G \rho` is $`\operatorname{Ind}_H^G` of the semisimplification of $`\rho`.
-/

public section

namespace Representation

variable {k G U : Type*} [Field k] [Group G] [AddCommGroup U] [Module k U]
  {H N : Subgroup G} [N.Normal]

/-- *Restricting an induced representation to a normal subgroup preserves semisimplicity.* Let
$`N \le H \le G` with {lean}`N` normal in {lean}`G`. If the restriction of {lean}`ρ` to {lean}`N` is
semisimple, then so is the restriction of $`\operatorname{Ind}_H^G \rho` to {lean}`N`. No finiteness
of the index or of the dimension is needed. -/
theorem isSemisimpleRepresentation_ind_comp_subtype (ρ : Representation k H U) (hNH : N ≤ H)
    [hres : IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hNH))] :
    IsSemisimpleRepresentation ((ind H.subtype ρ).comp N.subtype) := by
  -- The conjugate of `Res_N ρ` by `s` is semisimple, and the generator map at `s` intertwines it
  -- into `Res_N Ind ρ`.
  let f (s : G) : IntertwiningMap
      (ρ.comp ((Subgroup.inclusion hNH).comp (MulAut.conjNormal s).toMonoidHom))
      ((ind H.subtype ρ).comp N.subtype) :=
    ⟨IndV.mk H.subtype ρ s, fun n ↦ indV_mk_comp_conjNormal ρ hNH s n⟩
  have hf (s : G) : ((f s).range).toRepresentation.IsSemisimpleRepresentation := by
    have : IsSemisimpleRepresentation (ρ.comp ((Subgroup.inclusion hNH).comp
        (MulAut.conjNormal s).toMonoidHom)) := by
      rw [← MonoidHom.comp_assoc]
      exact (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff
        (MulAut.conjNormal s).toMonoidHom (MulAut.conjNormal s).surjective _).mpr hres
    exact (f s).isSemisimpleRepresentation_range
  exact isSemisimpleRepresentation_of_iSup_eq_top hf (iSup_range_indV_mk_eq_top _ ρ)

/-- *Induction preserves semisimplicity when a normal subgroup of invertible index is contained in
the inducing subgroup.* Let $`N \le H \le G` with {lean}`N` normal in {lean}`G` and $`[G : N]`
invertible in {lean}`k` (so finite). The induced representation of a finite-dimensional semisimple
representation of {lean}`H` is semisimple. -/
theorem isSemisimpleRepresentation_ind (ρ : Representation k H U) (hNH : N ≤ H)
    [NeZero (N.index : k)] [FiniteDimensional k U] [ρ.IsSemisimpleRepresentation] :
    (ind H.subtype ρ).IsSemisimpleRepresentation := by
  -- The restriction of `ρ` to `N`, along the inclusion `N → H`, is semisimple.
  have hres : IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hNH)) := by
    have := isSemisimpleRepresentation_comp_subtype ρ (N.subgroupOf H)
    have e : ρ.comp (Subgroup.inclusion hNH) =
        (ρ.comp (N.subgroupOf H).subtype).comp
          (Subgroup.subgroupOfEquivOfLe hNH).symm.toMonoidHom :=
      MonoidHom.ext fun _ ↦ rfl
    rw [e, MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      (Subgroup.subgroupOfEquivOfLe hNH).symm.surjective]
    infer_instance
  have := isSemisimpleRepresentation_ind_comp_subtype ρ hNH
  exact isSemisimpleRepresentation_of_comp_subtype _ N

/-- *The semisimplification of an induced representation depends only on the semisimplification of
the inducing one.* For a finite-index subgroup {lean}`H` and a finite-dimensional representation
{lean}`ρ` of {lean}`H`, over any field,
$`(\operatorname{Ind}_H^G \rho)^{ss} \cong (\operatorname{Ind}_H^G (\rho^{ss}))^{ss}`. Induction
from a finite-index subgroup is exact, so $`\operatorname{Ind}_H^G` of a composition series of
{lean}`ρ` is a filtration of $`\operatorname{Ind}_H^G \rho` whose subquotients are induced from the
composition factors of {lean}`ρ`. -/
theorem nonempty_equiv_semisimplification_ind_semisimplification (ρ : Representation k H U)
    [H.FiniteIndex] [FiniteDimensional k U] :
    Nonempty ((ind H.subtype ρ).semisimplification.Equiv
      (ind H.subtype ρ.semisimplification).semisimplification) := by
  induction hn : Module.finrank k U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  by_cases hρ : ρ.IsSemisimpleRepresentation
  · -- A semisimple `ρ` is equivalent to `ρ^ss`, and so are the induced representations.
    obtain ⟨e⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr hρ
    exact nonempty_equiv_semisimplification_of_equiv (Equiv.ind H.subtype e.symm)
  -- Otherwise `ρ` has a subrepresentation `X` other than `⊥` and `⊤`.
  obtain ⟨X, hX₀, hX₁⟩ : ∃ X : Subrepresentation ρ, X ≠ ⊥ ∧ X ≠ ⊤ := by
    by_contra! h
    exact hρ ⟨fun X ↦ (eq_or_ne X ⊥).elim (fun hX ↦ ⟨⊤, hX ▸ isCompl_bot_top⟩)
      fun hX ↦ ⟨⊥, h X hX ▸ isCompl_top_bot⟩⟩
  -- Both `X` and `U / X` have smaller dimension, so the statement holds for them.
  have hX₀' : X.toSubmodule ≠ ⊥ := fun h ↦ hX₀ (Subrepresentation.toSubmodule_injective h)
  have hX₁' : X.toSubmodule ≠ ⊤ := fun h ↦ hX₁ (Subrepresentation.toSubmodule_injective h)
  have hsum := Submodule.finrank_quotient_add_finrank X.toSubmodule
  have hpos := Submodule.one_le_finrank_iff.mpr hX₀'
  obtain ⟨eX⟩ := ih _ (hn ▸ Submodule.finrank_lt hX₁') X.toRepresentation rfl
  obtain ⟨eQ⟩ := ih _ (by omega) X.quotient rfl
  -- Induce the short exact sequence `0 → X → U → U / X → 0` and split its semisimplification.
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_prod_of_exact (X.subtype.ind H.subtype)
    (X.mkQ.ind H.subtype) (X.subtype.ind_injective H.subtype_injective X.subtype_injective)
    (X.mkQ.ind_surjective H.subtype X.mkQ_surjective)
    (X.subtype.ind_exact H.subtype_injective X.mkQ X.exact_subtype_mkQ)
  -- On the other side, `U^ss ≅ X^ss ⊕ Q^ss`, so `(Ind U^ss)^ss ≅ (Ind X^ss ⊕ Ind Q^ss)^ss`, which
  -- splits along the product.
  obtain ⟨e₂⟩ := X.nonempty_equiv_semisimplification_prod_quotient
  obtain ⟨e₃⟩ := nonempty_equiv_semisimplification_of_equiv
    ((Equiv.ind H.subtype e₂).trans (indProdEquiv _ _ _))
  obtain ⟨e₄⟩ := nonempty_equiv_semisimplification_prod_of_exact
    (IntertwiningMap.inl k (ind H.subtype X.toRepresentation.semisimplification)
      (ind H.subtype X.quotient.semisimplification))
    (IntertwiningMap.snd k _ _) LinearMap.inl_injective (IntertwiningMap.snd_surjective _ _)
    -- The underlying maps of `IntertwiningMap.inl` and `IntertwiningMap.snd` are `LinearMap.inl`
    -- and `LinearMap.snd`.
    Function.Exact.inl_snd
  exact ⟨e₁.trans ((eX.prodCongr eQ).trans (e₄.symm.trans e₃.symm))⟩

/-- *Induction commutes with semisimplification* when a normal subgroup of invertible index is
contained in the inducing subgroup. Let $`N \le H \le G` with {lean}`N` normal in {lean}`G` and
$`[G : N]` invertible in {lean}`k`. For a finite-dimensional representation {lean}`ρ` of {lean}`H`,
the semisimplification of $`\operatorname{Ind}_H^G \rho` is equivalent to $`\operatorname{Ind}_H^G`
of the semisimplification of {lean}`ρ`. -/
theorem nonempty_equiv_semisimplification_ind (ρ : Representation k H U) (hNH : N ≤ H)
    [H.FiniteIndex] [NeZero (N.index : k)] [FiniteDimensional k U] :
    Nonempty ((ind H.subtype ρ).semisimplification.Equiv
      (ind H.subtype ρ.semisimplification)) := by
  -- `Ind_H^G (ρ^ss)` is semisimple, so it is its own semisimplification.
  have := isSemisimpleRepresentation_ind ρ.semisimplification hNH
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_ind_semisimplification ρ
  obtain ⟨e₂⟩ := (ind H.subtype ρ.semisimplification).nonempty_equiv_semisimplification_iff.mpr this
  exact ⟨e₁.trans e₂⟩

end Representation
