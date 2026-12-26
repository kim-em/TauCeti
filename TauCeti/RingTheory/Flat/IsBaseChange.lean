/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity of base-change maps along flat ring maps

Let $`S` be a flat $`R`-algebra. Mathlib's {name}`IsBaseChange.of_left_exact` says that kernels
commute with base change from $`R` to $`S`: in a commutative diagram with left exact rows

```
0 → M₁ --f--> M₂ --g--> M₃
    |h₁       |h₂       |h₃
    v         v         v
0 → N₁ --f'-> N₂ --g'-> N₃
```

of $`R`-modules $`M_i` and $`S`-modules $`N_i`, if $`h_2` and $`h_3` are base changes, so is $`h_1`.
This file records the weaker hypotheses that suffice, in the form used to compare sections of
sheaves over covers whose overlaps are only partially controlled:

* if $`f` is injective and $`h_2` is a base change, the induced map $`S \otimes_{R} M_1 \to N_1` is
  injective;
* if $`h_2` is a base change and the induced map $`S \otimes_{R} M_3 \to N_3` is only injective,
  then $`h_1` is still a base change.

Flatness of $`S` can also be traded for flatness of $`M_3`: if the top row is a short exact sequence
$`0 \to M_1 \to M_2 \to M_3 \to 0` with $`M_3` flat, then it stays exact after tensoring with any
$`S`, so $`h_1` is a base change for every $`R`-algebra $`S`. This is the form in which the kernel
of a surjective Čech differential onto flat modules commutes with arbitrary base change.

For compatible pairs $`\ker(\operatorname{coprod}(f, -g))`, projection to the second factor also has
an injective scalar-extension comparison if the comparisons for $`f` and for multiplication on
$`\ker g` are injective. Dually, that comparison is surjective if the comparison for $`f` is
surjective and multiplication on the cokernel of $`g` is injective. These are the linear-algebra
steps in formal gluing ([Stacks, Proposition 15.91.16](https://stacks.math.columbia.edu/tag/05ER)).

For a finitely generated $`R`-module $`M`, the first criterion compares
$`\operatorname{Hom}_R(M, N)` with $`\operatorname{Hom}_R(R^n, N)` along a surjection $`R^n \to M`,
and shows that the comparison map
$`S \otimes_{R} \operatorname{Hom}_R(M, N) \to \operatorname{Hom}_S(S \otimes_{R} M, S \otimes_{R} N)`
is injective. Mathlib's {name}`Module.FinitePresentation.isBaseChange_map` shows that it is
bijective when $`M` is finitely presented; injectivity needs only finite generation ([Stacks, Lemma
10.10.2](https://stacks.math.columbia.edu/tag/087R)). Applied to endomorphisms, it shows that an
algebra acting faithfully on a finitely generated module still acts faithfully after flat base
change.

Mathlib's {name}`Module.Flat.eqLocus_lTensor_eq` says that equalizers commute with flat base change.
In the language of base change maps: if $`i : M \to M'` and $`j : N \to N'` are base changes along a
flat $`R \to S` and the $`S`-linear maps $`f' g' : M' \to N'` restrict along $`i` to $`j \circ f`
and $`j \circ g`, then the equalizer of $`f'` and $`g'` is the $`S`-span of the image under $`i` of
the equalizer of $`f` and $`g`. This is the form in which faithfully flat descent produces invariant
elements.

## Main results

* {forward}`LinearMap.liftBaseChange_injective_of_isBaseChange`: injectivity of
  $`S \otimes_{R} M_1 \to N_1`.
* {forward}`LinearMap.injective_liftBaseChange_snd_ker_coprod`: injectivity of the comparison from
  compatible pairs to the second factor.
* {forward}`LinearMap.surjective_liftBaseChange_snd_ker_coprod`: surjectivity of that comparison.
* {forward}`LinearMap.tensorProduct_injective`: for flat $`S` and finitely generated $`M`, the
  comparison map
  $`S \otimes_{R} \operatorname{Hom}_R(M, N) \to \operatorname{Hom}_S(S \otimes_{R} M, S \otimes_{R} N)`
  is injective.
* {forward}`IsBaseChange.of_left_exact_of_lTensor`: the five-lemma criterion for an arbitrary
  $`R`-algebra $`S`, assuming that tensoring the top row with $`S` keeps it left exact.
* {forward}`IsBaseChange.of_left_exact_of_injective`: the variant of
  {name}`IsBaseChange.of_left_exact` with an injective right base-change map.
* {forward}`IsBaseChange.of_left_exact_of_surjective`: the variant for an arbitrary $`R`-algebra
  $`S`, when the top row is short exact with flat right term.
* {forward}`IsBaseChange.span_image_inf_of_flat`: along a flat ring map, spans of images under a
  base change map commute with intersections.
* {forward}`IsBaseChange.eqLocus_eq_span_image_of_flat`: along a flat ring map, the equalizer of two
  maps between base changes is spanned by the image of the equalizer of the maps they extend.
-/

public section

open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

section LeftExact

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [Module R M₁] [Module R M₂] [Module R M₃]
  [Module R N₁] [Module R N₂] [Module R N₃] [Module S N₁] [Module S N₂] [Module S N₃]
  [IsScalarTower R S N₁] [IsScalarTower R S N₂] [IsScalarTower R S N₃]
  {h₁ : M₁ →ₗ[R] N₁} {h₂ : M₂ →ₗ[R] N₂} {h₃ : M₃ →ₗ[R] N₃}
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {f' : N₁ →ₗ[S] N₂} {g' : N₂ →ₗ[S] N₃}

/-- Let {lean}`S` be flat over {lean}`R` and let $`f : M_1 \to M_2` be injective. If
$`h_2 : M_2 \to N_2` is a base change and $`h_2 \circ f = f' \circ h_1`, then the map
$`S \otimes_{R} M_1 \to N_1` induced by {lean}`h₁` is injective. -/
theorem LinearMap.liftBaseChange_injective_of_isBaseChange [Module.Flat R S]
    (comm : h₂.comp f = (f'.restrictScalars R).comp h₁) (isb₂ : IsBaseChange S h₂)
    (inj : Function.Injective f) : Function.Injective (h₁.liftBaseChange S) := by
  refine Function.Injective.of_comp (f := f') ?_
  rw [← LinearMap.coe_comp, ← LinearMap.liftBaseChange_comp_baseChange S comm,
    LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
  exact isb₂.liftBaseChange_injective.comp (Module.Flat.lTensor_preserves_injective_linearMap f inj)

/-- *Kernels commute with base change when tensoring keeps the top row left exact.* Let {lean}`S` be
any {lean}`R`-algebra, and consider a commutative diagram with rows $`M_1 \to M_2 \to M_3` of
{lean}`R`-modules and a left exact row $`0 \to N_1 \to N_2 \to N_3` of {lean}`S`-modules. If the
tensored row $`0 \to S \otimes_{R} M_1 \to S \otimes_{R} M_2 \to S \otimes_{R} M_3` is left exact,
$`h_2 : M_2 \to N_2` is a base change and the map $`S \otimes_{R} M_3 \to N_3` induced by {lean}`h₃`
is injective, then $`h_1 : M_1 \to N_1` is a base change. The variants
{forward}`IsBaseChange.of_left_exact_of_injective` and
{forward}`IsBaseChange.of_left_exact_of_surjective` supply the exactness of the tensored row from
flatness of {lean}`S` or of {lean}`M₃`. -/
theorem IsBaseChange.of_left_exact_of_lTensor
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₂ : IsBaseChange S h₂) (inj₃ : Function.Injective (h₃.liftBaseChange S))
    (exactS : Function.Exact (f.lTensor S) (g.lTensor S))
    (injS : Function.Injective (f.lTensor S))
    (exact₂ : Function.Exact f' g') (inj₂ : Function.Injective f') : IsBaseChange S h₁ := by
  have hb : Function.Bijective (h₁.liftBaseChange S) := by
    refine LinearMap.bijective_of_bijective_of_injective_of_left_exact
      ((f.baseChange S).restrictScalars R) ((g.baseChange S).restrictScalars R)
      (f'.restrictScalars R) (g'.restrictScalars R) ((h₁.liftBaseChange S).restrictScalars R)
      ((h₂.liftBaseChange S).restrictScalars R) ((h₃.liftBaseChange S).restrictScalars R)
      ?_ ?_ exactS exact₂ ?_ inj₃ injS inj₂
    · exact congrArg (LinearMap.restrictScalars R)
        (LinearMap.liftBaseChange_comp_baseChange S comm₁).symm
    · exact congrArg (LinearMap.restrictScalars R)
        (LinearMap.liftBaseChange_comp_baseChange S comm₂).symm
    · exact isb₂.liftBaseChange_bijective
  exact IsBaseChange.iff_liftBaseChange_bijective.2 hb

/-- *Kernels commute with flat base change*, with an injective comparison on the right. Let
{lean}`S` be flat over {lean}`R`, and consider a commutative diagram with left exact rows
$`0 \to M_1 \to M_2 \to M_3` of {lean}`R`-modules and $`0 \to N_1 \to N_2 \to N_3` of
{lean}`S`-modules. If $`h_2 : M_2 \to N_2` is a base change and the map $`S \otimes_{R} M_3 \to N_3`
induced by {lean}`h₃` is injective, then $`h_1 : M_1 \to N_1` is a base change. Compare
{name}`IsBaseChange.of_left_exact`, which assumes that {lean}`h₃` is a base change. -/
theorem IsBaseChange.of_left_exact_of_injective [Module.Flat R S]
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₂ : IsBaseChange S h₂) (inj₃ : Function.Injective (h₃.liftBaseChange S))
    (exact₁ : Function.Exact f g) (inj₁ : Function.Injective f)
    (exact₂ : Function.Exact f' g') (inj₂ : Function.Injective f') : IsBaseChange S h₁ :=
  IsBaseChange.of_left_exact_of_lTensor S comm₁ comm₂ isb₂ inj₃
    (Module.Flat.lTensor_exact S exact₁)
    (Module.Flat.lTensor_preserves_injective_linearMap f inj₁) exact₂ inj₂

/-- *Kernels of surjections onto flat modules commute with base change.* Let {lean}`S` be any
{lean}`R`-algebra, and consider a commutative diagram whose top row
$`0 \to M_1 \to M_2 \to M_3 \to 0` is a short exact sequence of {lean}`R`-modules with {lean}`M₃`
flat, and whose bottom row $`0 \to N_1 \to N_2 \to N_3` is a left exact sequence of
{lean}`S`-modules. If $`h_2 : M_2 \to N_2` is a base change and the map $`S \otimes_{R} M_3 \to N_3`
induced by {lean}`h₃` is injective, then $`h_1 : M_1 \to N_1` is a base change. Compare
{name}`IsBaseChange.of_left_exact_of_injective`, which assumes {lean}`S` flat instead. -/
theorem IsBaseChange.of_left_exact_of_surjective [Module.Flat R M₃]
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₂ : IsBaseChange S h₂) (inj₃ : Function.Injective (h₃.liftBaseChange S))
    (exact₁ : Function.Exact f g) (inj₁ : Function.Injective f) (surj₁ : Function.Surjective g)
    (exact₂ : Function.Exact f' g') (inj₂ : Function.Injective f') : IsBaseChange S h₁ :=
  -- Tensoring with `S` keeps `f` injective because the cokernel `M₃` of `f` is flat.
  IsBaseChange.of_left_exact_of_lTensor S comm₁ comm₂ isb₂ inj₃ (lTensor_exact S exact₁ surj₁)
    (LinearMap.lTensor_injective_of_exact_of_flat g surj₁ f inj₁ exact₁ S) exact₂ inj₂

end LeftExact

namespace LinearMap

open Function

variable {S} {M N P : Type*} [Module.Flat R S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

/-- Scalar extension of the projection from compatible pairs to the second factor is
injective if the comparison for the first map and multiplication on the kernel of the
second map are injective. No finiteness or faithful flatness is required. -/
theorem injective_liftBaseChange_snd_ker_coprod (f : M →ₗ[R] P) (g : N →ₗ[S] P)
    (hf : Injective (f.liftBaseChange S))
    (hg : Injective (((LinearMap.id : g.ker →ₗ[S] g.ker).restrictScalars R).liftBaseChange S)) :
    Injective (((LinearMap.snd R M N).domRestrict
      (f.coprod (-g.restrictScalars R)).ker).liftBaseChange S) := by
  let K := (f.coprod (-g.restrictScalars R)).ker
  let a : g.ker →ₗ[R] K :=
    ((LinearMap.inr R M N).comp (g.ker.subtype.restrictScalars R)).codRestrict K
      (fun n ↦ by simp [K, LinearMap.mem_ker])
  let b : K →ₗ[R] M := (LinearMap.fst R M N).domRestrict K
  let c : K →ₗ[R] N := (LinearMap.snd R M N).domRestrict K
  have hK (k : K) : f k.val.1 = g k.val.2 := by
    simpa only [K, LinearMap.mem_ker, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.coe_restrictScalars, sub_eq_zero, ← sub_eq_add_neg]
      using k.property
  have ha : Injective a := by
    intro n n' h
    exact Subtype.ext (congrArg (fun k : K ↦ k.val.2) h)
  have hab : Exact a b := by
    intro k
    constructor
    · intro hk
      refine ⟨⟨k.val.2, ?_⟩, ?_⟩
      · have hk0 : k.val.1 = 0 := by simpa [b] using hk
        simpa [hk0] using (hK k).symm
      · apply Subtype.ext
        exact Prod.ext hk.symm rfl
    · rintro ⟨n, rfl⟩
      simp [a, b, LinearMap.codRestrict]
  have hfc : (f.liftBaseChange S).restrictScalars R ∘ₗ b.lTensor S =
      (g.restrictScalars R) ∘ₗ (c.liftBaseChange S).restrictScalars R := by
    ext s k
    simp [b, c, hK k]
  let μ := ((LinearMap.id : g.ker →ₗ[S] g.ker).restrictScalars R).liftBaseChange S
  have hca : (c.liftBaseChange S).restrictScalars R ∘ₗ a.lTensor S =
      (g.ker.subtype.restrictScalars R) ∘ₗ μ.restrictScalars R := by
    ext s n
    simp [a, c, μ, LinearMap.codRestrict]
  -- Apply the four lemma to the exact rows starting in zero, with vertical maps
  -- multiplication, the compatible-pairs comparison, and the comparison for `f`.
  exact LinearMap.injective_of_surjective_of_injective_of_injective
    (0 : Unit →ₗ[R] S ⊗[R] g.ker) (a.lTensor S) (b.lTensor S)
    (0 : Unit →ₗ[R] g.ker) (g.ker.subtype.restrictScalars R) (g.restrictScalars R)
    (0 : Unit →ₗ[R] Unit) (μ.restrictScalars R) ((c.liftBaseChange S).restrictScalars R)
    ((f.liftBaseChange S).restrictScalars R) (by simp) hca.symm hfc.symm
    ((LinearMap.exact_zero_iff_injective Unit _).mpr
      (Module.Flat.lTensor_preserves_injective_linearMap a ha))
    (Module.Flat.lTensor_exact S hab)
    ((LinearMap.exact_zero_iff_injective Unit _).mpr g.ker.subtype_injective)
    (fun _ ↦ ⟨(), rfl⟩) hg hf

/-- Scalar extension of the projection from compatible pairs to the second factor is
surjective if the comparison for the first map is surjective and multiplication on the
cokernel of the second map is injective. No finiteness or faithful flatness is required. -/
theorem surjective_liftBaseChange_snd_ker_coprod (f : M →ₗ[R] P) (g : N →ₗ[S] P)
    (hf : Surjective (f.liftBaseChange S))
    (hg : Injective (((LinearMap.id : (P ⧸ g.range) →ₗ[S] (P ⧸ g.range)).restrictScalars
      R).liftBaseChange S)) :
    Surjective (((LinearMap.snd R M N).domRestrict
      (f.coprod (-g.restrictScalars R)).ker).liftBaseChange S) := by
  let K := (f.coprod (-g.restrictScalars R)).ker
  let c : K →ₗ[R] N := (LinearMap.snd R M N).domRestrict K
  have hK (k : K) : f k.val.1 = g k.val.2 := by
    simpa only [K, LinearMap.mem_ker, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.coe_restrictScalars, sub_eq_zero, ← sub_eq_add_neg]
      using k.property
  -- The first factor modulo the image of `g`, and the elements of `M` it kills.
  let ψ : M →ₗ[R] P ⧸ g.range := (g.range.mkQ.restrictScalars R) ∘ₗ f
  let μ := ((LinearMap.id : (P ⧸ g.range) →ₗ[S] (P ⧸ g.range)).restrictScalars R).liftBaseChange S
  have hμ (t : S ⊗[R] M) : μ (ψ.lTensor S t) = g.range.mkQ (f.liftBaseChange S t) := by
    induction t with
    | tmul s m => simp [μ, ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- Projection to the first factor maps the compatible pairs onto `ker ψ`.
  let b : K →ₗ[R] ψ.ker := ((LinearMap.fst R M N).domRestrict K).codRestrict ψ.ker
    fun k ↦ by simp [ψ, hK k]
  have hb : Surjective b := by
    rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ : f m ∈ g.range := by
      simpa [ψ, Submodule.Quotient.mk_eq_zero] using hm
    refine ⟨⟨(m, n), ?_⟩, rfl⟩
    simp [K, hn]
  have hbk (k : K) : (b k : M) = k.val.1 := rfl
  have hcb (v : S ⊗[R] K) :
      g (c.liftBaseChange S v) =
        f.liftBaseChange S ((ψ.ker.subtype.lTensor S) (b.lTensor S v)) := by
    induction v with
    | tmul s k => simp [c, hbk, hK k]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro n
  -- Lift `g n` to `S ⊗[R] ker ψ` by flatness, then to `S ⊗[R] K`; the error lies in `ker g`.
  obtain ⟨t, ht⟩ := hf (g n)
  have hψt : ψ.lTensor S t = 0 :=
    hg (((hμ t).trans (by simp [ht])).trans (map_zero μ).symm)
  obtain ⟨u, hu⟩ := (Module.Flat.lTensor_exact S ψ.exact_subtype_ker_map t).mp hψt
  obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective S hb u
  have hk : (0, n - c.liftBaseChange S v) ∈ K := by
    simp [K, hcb, hu, ht]
  refine ⟨v + (1 : S) ⊗ₜ[R] ⟨_, hk⟩, ?_⟩
  simpa only [map_add, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.domRestrict_apply,
    LinearMap.snd_apply] using add_sub_cancel (c.liftBaseChange S v) n

end LinearMap

section Hom

variable (R) (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- *Flat base change of $`\operatorname{Hom}` out of a finitely generated module.* For a flat
{lean}`R`-algebra {lean}`S` and a finitely generated {lean}`R`-module {lean}`M`, the comparison map
$`S \otimes_{R} \operatorname{Hom}_R(M, N) \to \operatorname{Hom}_S(S \otimes_{R} M, S \otimes_{R} N)`,
$`s \otimes \varphi \mapsto s \cdot \operatorname{baseChange}_S(\varphi)`, is injective. When
{lean}`M` is finitely presented it is bijective
({name}`Module.FinitePresentation.isBaseChange_map`). -/
theorem LinearMap.tensorProduct_injective [Module.Flat R S] [Module.Finite R M] :
    Function.Injective (LinearMap.tensorProduct R S M N) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  -- Precomposition with the surjection `g : Rⁿ → M` embeds `Hom_R(M, N)` into `Hom_R(Rⁿ, N)`,
  -- and the comparison map for the free module `Rⁿ` is bijective.
  have hc : (LinearMap.baseChangeHom R S (Fin n → R) N).comp (g.lcomp R N) =
      (((g.baseChange S).lcomp S (S ⊗[R] N)).restrictScalars R).comp
        (LinearMap.baseChangeHom R S M N) :=
    LinearMap.ext fun φ ↦ LinearMap.baseChange_comp g φ
  have he : LinearMap.tensorProduct R S M N =
      (LinearMap.baseChangeHom R S M N).liftBaseChange S := by
    ext φ m
    simp
  rw [he]
  -- The targets are named: inferring them from the comparison maps is very slow.
  exact LinearMap.liftBaseChange_injective_of_isBaseChange S
    (N₁ := S ⊗[R] M →ₗ[S] S ⊗[R] N) (N₂ := S ⊗[R] (Fin n → R) →ₗ[S] S ⊗[R] N) hc
    (Module.isBaseChange_map_of_finite_free N S (Fin n))
    (LinearMap.lcomp_injective_of_surjective g hg)

end Hom

section Inf

variable {S} {M N : Type*} [Module.Flat R S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module S N] [IsScalarTower R S N] {ρ : M →ₗ[R] N}

/-- Along a flat ring map $`R \to S`, spans of images under a base change map $`\rho : M \to N`
commute with intersections:
$`\operatorname{span}(S, \rho(P_1 \sqcap P_2)) = \operatorname{span}(S, \rho(P_1)) \sqcap \operatorname{span}(S, \rho(P_2))`.
-/
theorem IsBaseChange.span_image_inf_of_flat (hρ : IsBaseChange S ρ) (P₁ P₂ : Submodule R M) :
    Submodule.span S (ρ '' ↑(P₁ ⊓ P₂)) =
      Submodule.span S (ρ '' P₁) ⊓ Submodule.span S (ρ '' P₂) := by
  rw [hρ.span_image_eq_map_baseChange, hρ.span_image_eq_map_baseChange,
    hρ.span_image_eq_map_baseChange, Submodule.baseChange_inf_of_flat]
  exact Submodule.map_inf _ hρ.equiv.injective

end Inf

section Equalizer

variable {S} {M N M' N' : Type*} [Module.Flat R S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  {i : M →ₗ[R] M'} {j : N →ₗ[R] N'}

/-- *Equalizers commute with flat base change.* Let {lean}`S` be a flat {lean}`R`-algebra,
$`i : M \to M'` and $`j : N \to N'` base changes along $`R \to S`, and $`f g : M \to N` and
$`f' g' : M' \to N'` linear maps with $`f' \circ i = j \circ f` and $`g' \circ i = j \circ g`. Then
the equalizer of {lean}`f'` and {lean}`g'` is the {lean}`S`-span of the image under {lean}`i` of the
equalizer of {lean}`f` and {lean}`g`. This is the form of Mathlib's
{name}`Module.Flat.eqLocus_lTensor_eq` for maps that are only known to be base changes. -/
theorem IsBaseChange.eqLocus_eq_span_image_of_flat (hi : IsBaseChange S i)
    (hj : IsBaseChange S j) {f g : M →ₗ[R] N} {f' g' : M' →ₗ[S] N'}
    (hf : ∀ m, f' (i m) = j (f m)) (hg : ∀ m, g' (i m) = j (g m)) :
    LinearMap.eqLocus f' g' = Submodule.span S (i '' LinearMap.eqLocus f g) := by
  -- Under the identifications `S ⊗[R] M ≃ M'` and `S ⊗[R] N ≃ N'`, `f' - g'` is the base change
  -- of `f - g`.
  have h : hj.equiv.toLinearMap ∘ₗ (f - g).baseChange S = (f' - g') ∘ₗ hi.equiv.toLinearMap := by
    rw [hi.equiv_toLinearMap, hj.equiv_toLinearMap]
    exact LinearMap.liftBaseChange_comp_baseChange S (LinearMap.ext fun m ↦ by simp [hf, hg])
  -- So the kernel of `f' - g'` is the image under `S ⊗[R] M ≃ M'` of that of the base change.
  have hker : (LinearMap.ker ((f - g).baseChange S)).map hi.equiv.toLinearMap =
      LinearMap.ker (f' - g') := by
    rw [← LinearEquiv.ker_comp hj.equiv, h, LinearMap.ker_comp]
    exact Submodule.map_comap_eq_of_surjective hi.equiv.surjective _
  rw [LinearMap.eqLocus_eq_ker_sub, LinearMap.eqLocus_eq_ker_sub, hi.span_image_eq_map_baseChange,
    ← LinearMap.ker_baseChange, hker]

end Equalizer
