/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RepresentationTheory.Coboundary
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RepresentationTheory.PeriodRing.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Period-trivialized cocycles and admissible extensions

For a representation $`\rho` of a monoid $`G` on a vector space $`V` over a field $`F` and a
commutative $`F`-algebra $`B` equipped with a $`G`-action by $`F`-algebra endomorphisms, a
$`B`-trivialized cocycle (generalizing Bloch–Kato crystalline cocycles $`Z_f(T)`) is a map
$`c : G \to V` such that $`1 \otimes c g` is a coboundary
$`\operatorname{periodAction}(\rho, B, g, y) - y` for a single period $`y \in B \otimes_{F} V`. When
$`B` is nontrivial, every such map satisfies the $`1`-cocycle identities, so any $`F`-linear family
$`a`, an $`F`-linear map from $`W` to the space {forward}`Representation.periodCocycles` of $`\rho`
and $`B`, defines an extension $`\operatorname{cocycleExtension}(\rho, a)` of the trivial
representation $`W` by $`\rho`, preserving surjectivity of $`\operatorname{periodComparison}(B, E)`.

## Main definitions and results

* {forward}`Representation.periodCocycles`, {forward}`Representation.mem_periodCocycles_iff`: the
  $`F`-submodule of maps $`G \to V` becoming coboundaries in $`B \otimes_{F} V`.
* {forward}`Representation.periodCocyclesQuot`: the quotient of
  $`\operatorname{periodCocycles}(\rho, B)` by coboundaries (when $`v \mapsto 1 \otimes v` is
  injective, the abstract non-continuous $`B`-trivialized first cohomology $`H^1_B`, an
  abstract-cocycle analogue of Bloch–Kato's $`H^1_f` when $`B = B_{\mathrm{cris}}`).
* {forward}`Representation.coboundary_mem_periodCocycles`,
  {forward}`Representation.comp_mem_periodCocycles`,
  {forward}`Representation.mem_periodCocycles_comp_of_mem`,
  {forward}`Representation.mem_periodCocycles_comp_iff_exists_comp_of_tmul_injective`,
  {forward}`Representation.mem_periodCocycles_comp_iff_exists_comp`: inclusion of coboundaries,
  functoriality under $`G`-equivariant linear maps, pullback along compatible monoid homomorphisms,
  and characterization of the cocycles of $`\rho \circ \varphi` as such pullbacks along surjective
  compatible $`\varphi` (over any commutative ring when $`v \mapsto 1 \otimes v` is injective, and
  in particular for flat $`F`-modules with faithful $`F`-action on $`B`).
* {forward}`Representation.map_mul_of_mem_periodCocycles`,
  {forward}`Representation.map_one_of_mem_periodCocycles`: the $`1`-cocycle identities when $`B` is
  nontrivial.
* {forward}`Representation.cocycleExtension`, {forward}`Representation.cocycleExtension_apply`: the
  extension representation on $`V \times W` attached to an $`F`-linear map
  $`a : W \to \operatorname{periodCocycles}(\rho, B)`.
* {forward}`Representation.periodComparison_surjective_cocycleExtension`: surjectivity of
  $`\operatorname{periodComparison}(B, E)` passes from $`\rho` to the representation
  {forward}`Representation.cocycleExtension` of $`\rho` along $`a`.

## References

* S. Bloch and K. Kato, _L-functions and Tamagawa numbers of motives_, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. *86* (1990), 333–400.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [src/Lib/PadicHodge/Crystalline/Basic.lean][Basic] (the source's definition of
crystalline cocycles) and [src/Lib/PadicHodge/BlochKato.lean][BlochKato] (the source's lemma on
composition with equivariant maps, the source's lemma that coboundaries are cocycles, the source's
cocycle multiplicativity lemma, the source's extension representation, the source's admissibility
lemma for the extension representation), in the {name}`Representation.periodInvariants` and
{name}`Representation.periodComparison` framework.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Basic.lean
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section CommRing

variable {F G : Type*} (B : Type*) {V : Type*} [CommRing F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

/-- The {lean}`F`-submodule of {lean}`B`-trivialized cocycles of {lean}`ρ`: maps $`c : G \to V` such
that {lean}`fun (c : G → V) (g : G) (y : B ⊗[F] V) => (1 : B) ⊗ₜ[F] c g = ρ.periodAction B g y - y`
for some $`y : B \otimes_{F} V` and all $`g : G`. -/
def periodCocycles (ρ : Representation F G V) : Submodule F (G → V) where
  carrier := {c | ∃ y : B ⊗[F] V, ∀ g, (1 : B) ⊗ₜ[F] c g = ρ.periodAction B g y - y}
  zero_mem' := ⟨0, fun g ↦ by simp⟩
  add_mem' := by
    rintro c₁ c₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    refine ⟨y₁ + y₂, fun g ↦ ?_⟩
    simp only [Pi.add_apply, tmul_add, hy₁ g, hy₂ g, map_add]
    abel
  smul_mem' := by
    rintro r c ⟨y, hy⟩
    refine ⟨algebraMap F B r • y, fun g ↦ ?_⟩
    simp only [Pi.smul_apply, tmul_smul, ← algebraMap_smul B r, hy g, map_smulₛₗ,
      MulSemiringAction.toRingHom_apply, smul_algebraMap, smul_sub]

/-- The quotient of {lean}`ρ.periodCocycles B` by the submodule of coboundaries. When
{lean}`fun v : V => (1 : B) ⊗ₜ[F] v` is injective, every element of {lean}`ρ.periodCocycles B`
satisfies the $`1`-cocycle law, so this quotient is the abstract (non-continuous)
{lean}`B`-trivialized first cohomology $`H^1_B(G, V)` (the kernel of
$`H^1(G, V) \to H^1(G, B \otimes V)` on abstract cocycles; no continuity is imposed), which for
$`B = B_{\mathrm{cris}}` is the abstract-cocycle analogue of Bloch–Kato's $`H^1_f(G, V)`. -/
abbrev periodCocyclesQuot (ρ : Representation F G V) : Type _ :=
  ρ.periodCocycles B ⧸ (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype

variable {B}

/-- A map $`c : G \to V` lies in {lean}`ρ.periodCocycles B` if and only if $`1 \otimes c` is a
coboundary in $`B \otimes_{F} V`. -/
@[simp]
theorem mem_periodCocycles_iff {ρ : Representation F G V} {c : G → V} :
    c ∈ ρ.periodCocycles B ↔ ∃ y : B ⊗[F] V, ∀ g, (1 : B) ⊗ₜ[F] c g = ρ.periodAction B g y - y :=
  Iff.rfl

/-- Every coboundary {lean}`ρ.coboundary v` lies in {lean}`ρ.periodCocycles B`. -/
theorem coboundary_mem_periodCocycles (ρ : Representation F G V) (v : V) :
    ρ.coboundary v ∈ ρ.periodCocycles B :=
  ⟨(1 : B) ⊗ₜ[F] v, fun g ↦ by simp [coboundary_apply, tmul_sub]⟩

/-- The range of {lean}`ρ.coboundary` is contained in {lean}`ρ.periodCocycles B`. -/
theorem range_coboundary_le_periodCocycles (B : Type*) [CommRing B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] (ρ : Representation F G V) :
    LinearMap.range ρ.coboundary ≤ ρ.periodCocycles B :=
  fun _ ⟨v, hv⟩ ↦ hv ▸ ρ.coboundary_mem_periodCocycles v

/-- Functoriality of {name}`periodCocycles`: a {lean}`G`-equivariant linear map
{lean}`f : V →ₗ[F] W` sends {lean}`B`-trivialized cocycles of {lean}`ρ` to {lean}`B`-trivialized
cocycles of {lean}`σ`. -/
theorem comp_mem_periodCocycles {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (f : V →ₗ[F] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) :
    f ∘ c ∈ σ.periodCocycles B := by
  obtain ⟨y, hy⟩ := hc
  refine ⟨f.baseChange B y, fun g ↦ ?_⟩
  have h := congrArg (f.baseChange B) (hy g)
  have hfB : σ.periodAction B g (f.baseChange B y) = f.baseChange B (ρ.periodAction B g y) :=
    periodAction_baseChange (f.intertwiningMap_of_isIntertwiningMap ρ σ hf) g y
  simpa only [Function.comp_apply, LinearMap.baseChange_tmul, map_sub, hfB] using h

/-- Pulling back a {lean}`B`-trivialized cocycle of {lean}`ρ` along a compatible monoid homomorphism
{lean}`φ : G' →* G` gives a {lean}`B`-trivialized cocycle of {lean}`ρ.comp φ`. -/
theorem mem_periodCocycles_comp_of_mem {G' : Type*} [Monoid G'] [MulSemiringAction G' B]
    [SMulCommClass G' F B] {ρ : Representation F G V} (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) {c : G → V} (hc : c ∈ ρ.periodCocycles B) :
    c ∘ φ ∈ periodCocycles B (ρ.comp φ) := by
  obtain ⟨y, hy⟩ := hc
  exact ⟨y, fun g' ↦ by simp [periodAction_comp ρ φ hφ, ← hy (φ g')]⟩

/-- When {lean}`fun v : V => (1 : B) ⊗ₜ[F] v` is injective on {lean}`V` and {lean}`φ : G' →* G` is a
surjective compatible monoid homomorphism, the {lean}`B`-trivialized cocycles of {lean}`ρ.comp φ`
are precisely the pullbacks $`c \circ \varphi` of {lean}`B`-trivialized cocycles of {lean}`ρ`.
Injectivity of $`v \mapsto 1 \otimes v` cannot be dropped in general when {lean}`φ` is not
injective: if a nonzero $`v : V` lies in its kernel (for instance, {lean}`F`-torsion in {lean}`V`
when {lean}`B` is divisible over {lean}`F`, e.g. $`F = \mathbb{Z}`, $`B = \mathbb{Q}`,
$`V = \mathbb{Z}/p\mathbb{Z}`), any map $`G' \to \{0, v\}` lies in
{lean}`periodCocycles B (ρ.comp φ)` with $`y = 0` even when it does not factor through {lean}`φ`. -/
theorem mem_periodCocycles_comp_iff_exists_comp_of_tmul_injective {G' : Type*} [Monoid G']
    [MulSemiringAction G' B] [SMulCommClass G' F B] {ρ : Representation F G V} (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) {c' : G' → V} :
    c' ∈ periodCocycles B (ρ.comp φ) ↔ ∃ c ∈ ρ.periodCocycles B, c ∘ φ = c' := by
  refine ⟨fun hc' ↦ ?_, fun ⟨c, hc, hcc'⟩ ↦ hcc' ▸ mem_periodCocycles_comp_of_mem φ hφ hc⟩
  obtain ⟨y, hy⟩ := hc'
  have hdesc : ∀ g₁ g₂, φ g₁ = φ g₂ → c' g₁ = c' g₂ := fun g₁ g₂ h ↦ hinj <| by
    dsimp only
    rw [hy g₁, hy g₂, periodAction_comp ρ φ hφ, periodAction_comp ρ φ hφ, h]
  refine ⟨fun g ↦ c' (hφ_surj g).choose, ⟨y, fun g ↦ ?_⟩, funext fun g' ↦
    hdesc _ g' (hφ_surj (φ g')).choose_spec⟩
  rw [hy (hφ_surj g).choose, periodAction_comp ρ φ hφ, (hφ_surj g).choose_spec]

/-- When {lean}`V` is flat over {lean}`F` (such as a free $`\mathbb{Z}_p`-lattice or a vector space
over a field) and {lean}`F` acts faithfully on {lean}`B`, the {lean}`B`-trivialized cocycles of
{lean}`ρ.comp φ` along a surjective compatible monoid homomorphism {lean}`φ : G' →* G` are precisely
the pullbacks $`c \circ \varphi` of {lean}`B`-trivialized cocycles of {lean}`ρ`. -/
theorem mem_periodCocycles_comp_iff_exists_comp {G' : Type*} [Monoid G']
    [MulSemiringAction G' B] [SMulCommClass G' F B] [Module.Flat F V] [FaithfulSMul F B]
    {ρ : Representation F G V} (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    {c' : G' → V} :
    c' ∈ periodCocycles B (ρ.comp φ) ↔ ∃ c ∈ ρ.periodCocycles B, c ∘ φ = c' :=
  mem_periodCocycles_comp_iff_exists_comp_of_tmul_injective φ hφ hφ_surj
    (Module.Flat.tensorProduct_mk_injective F V B)

end CommRing

section Nontrivial

variable {F G : Type*} {B : Type*} {V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V] [Nontrivial B]

/-- When {lean}`B` is nontrivial, every {lean}`B`-trivialized cocycle satisfies
{lean}`c (g * h) = c g + ρ g (c h)`. -/
theorem map_mul_of_mem_periodCocycles {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (g h : G) : c (g * h) = c g + ρ g (c h) := by
  obtain ⟨y, hy⟩ := hc
  have h_tmul : (1 : B) ⊗ₜ[F] c (g * h) = (1 : B) ⊗ₜ[F] (c g + ρ g (c h)) := by
    calc (1 : B) ⊗ₜ[F] c (g * h) = ρ.periodAction B (g * h) y - y := hy (g * h)
      _ = (ρ.periodAction B g y - y) + ρ.periodAction B g (ρ.periodAction B h y - y) := by
            rw [map_sub, ← periodAction_mul_apply]; abel
      _ = (1 : B) ⊗ₜ[F] c g + ρ.periodAction B g ((1 : B) ⊗ₜ[F] c h) := by rw [hy g, hy h]
      _ = (1 : B) ⊗ₜ[F] (c g + ρ g (c h)) := by simp [tmul_add]
  have : FaithfulSMul F B :=
    (faithfulSMul_iff_algebraMap_injective F B).mpr (algebraMap F B).injective
  exact Module.Flat.tensorProduct_mk_injective F V B h_tmul

/-- When {lean}`B` is nontrivial, every {lean}`B`-trivialized cocycle vanishes at $`1`. -/
theorem map_one_of_mem_periodCocycles {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) : c 1 = 0 := by
  simpa using map_mul_of_mem_periodCocycles hc 1 1

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The extension of the trivial representation on {lean}`W` by {lean}`ρ` defined by an
{lean}`F`-linear family {lean}`a : W →ₗ[F] ρ.periodCocycles B`, acting on $`V \times W` by
$`g (v, w) = (\rho g v + a w g, w)`. -/
def cocycleExtension (ρ : Representation F G V) (a : W →ₗ[F] ρ.periodCocycles B) :
    Representation F G (V × W) where
  toFun g :=
    ((ρ g).coprod ((LinearMap.proj g).comp ((ρ.periodCocycles B).subtype.comp a))).prod
      (LinearMap.snd F V W)
  map_one' := by ext x <;> simp [map_one_of_mem_periodCocycles (a _).property]
  map_mul' g h := by ext x <;> simp [map_mul_of_mem_periodCocycles (a _).property, add_comm]

/-- Evaluating {name}`cocycleExtension` on a pair $`(v, w)`. -/
@[simp]
theorem cocycleExtension_apply (ρ : Representation F G V) (a : W →ₗ[F] ρ.periodCocycles B)
    (g : G) (x : V × W) :
    ρ.cocycleExtension a g x = (ρ g x.fst + (a x.snd : G → V) g, x.snd) := by
  rfl

/-- Surjectivity of Fontaine's comparison map $`\operatorname{periodComparison}(B, E)` passes from
{lean}`ρ` to any cocycle extension {lean}`ρ.cocycleExtension a` defined by {lean}`B`-trivialized
cocycles. -/
theorem periodComparison_surjective_cocycleExtension {E : Type*} [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V)
    (a : W →ₗ[F] ρ.periodCocycles B) (hρ : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective ((ρ.cocycleExtension a).periodComparison B E) := by
  let i : B ⊗[F] V →ₗ[B] B ⊗[F] (V × W) := (LinearMap.inl F V W).baseChange B
  have hi (g : G) (z : B ⊗[F] V) :
      (ρ.cocycleExtension a).periodAction B g (i z) = i (ρ.periodAction B g z) :=
    periodAction_baseChange ((LinearMap.inl F V W).intertwiningMap_of_isIntertwiningMap ρ
      (ρ.cocycleExtension a) fun g v ↦ by simp) g z
  have himg (x : B ⊗[F] V) :
      i x ∈ LinearMap.range ((ρ.cocycleExtension a).periodComparison B E) := by
    obtain ⟨u, rfl⟩ := hρ x
    induction u using TensorProduct.inductionOn with
    | add _ _ hu₁ hu₂ => simpa only [map_add] using add_mem hu₁ hu₂
    | tmul b d =>
      have hd : i d.val ∈ (ρ.cocycleExtension a).periodInvariants B E :=
        (ρ.cocycleExtension a).mem_periodInvariants_iff.mpr fun g ↦ by
          rw [hi, ρ.mem_periodInvariants_iff.mp d.property g]
      exact ⟨b ⊗ₜ ⟨i d.val, hd⟩, by simp only [periodComparison_tmul, map_smul]⟩
  refine LinearMap.surjective_of_one_tmul_mem_range
    ((ρ.cocycleExtension a).periodComparison B E) fun x ↦ ?_
  obtain ⟨y, hy⟩ := (a x.snd).property
  have hfix : (1 : B) ⊗ₜ[F] ((0 : V), x.snd) - i y ∈
      (ρ.cocycleExtension a).periodInvariants B E :=
    (ρ.cocycleExtension a).mem_periodInvariants_iff.mpr fun g ↦ by
      rw [map_sub, hi, ← add_eq_of_eq_sub (hy g), map_add]
      simp [i, ← sub_sub, ← tmul_sub]
  have hsplit : (1 : B) ⊗ₜ[F] x =
      i ((1 : B) ⊗ₜ[F] x.fst + y) + ((1 : B) ⊗ₜ[F] ((0 : V), x.snd) - i y) := by
    simp [i, ← tmul_add]
  rw [hsplit]
  exact add_mem (himg _) ⟨(1 : B) ⊗ₜ ⟨_, hfix⟩, by simp only [periodComparison_tmul, one_smul]⟩

end Nontrivial

end Representation
