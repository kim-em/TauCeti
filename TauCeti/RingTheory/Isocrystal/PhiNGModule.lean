/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Group.Submonoid.MulAction
import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import TauCeti.RepresentationTheory.Coinduced.Semilinear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`(\varphi, N, G)`-modules and their endomorphism algebras

Let $`L` be a field with an automorphism $`\sigma` fixing a subring $`F`, let $`c \in L`, and let a
monoid $`G` act on $`L` by ring automorphisms. A _$`(\varphi, N, G)`-module_ is an $`L`-vector space
$`D` with

* a bijective $`\sigma`-semilinear map $`\varphi : D \to D`, the Frobenius;
* an $`L`-linear map $`N : D \to D`, the monodromy, satisfying $`N \varphi = c \varphi N`;
* a $`G`-action on $`D` that is semilinear ($`g \cdot (a \cdot x) = (g \cdot a) \cdot (g \cdot x)`)
  and commutes with $`\varphi` and $`N`.

The motivating case is Fontaine's category of $`(\varphi, N, G_K)`-modules: $`K` is a finite
extension of $`\mathbb{Q}_p`, $`L = \mathbb{Q}_p^{\mathrm{nr}}` is the maximal unramified extension
of $`\mathbb{Q}_p` inside an algebraic closure of $`K`, $`\sigma` its arithmetic Frobenius,
$`F = \mathbb{Q}_p`, $`c = p` and $`G = G_K` is the absolute Galois group of $`K`, acting on $`L` by
restriction. The potentially semistable Dieudonné module $`D_{\mathrm{pst}}(V)` of a potentially
semistable representation $`V` of $`G` is such a module. There one also asks that $`D` be
finite-dimensional and that the action of $`G` be _discrete_, that is, every vector has an open
stabilizer; the latter is the smoothness
{name (scope := "TauCeti.RepresentationTheory.Smooth.Basic")}`Representation.IsSmooth` of the
$`F`-linear representation of $`G` on $`D`. Neither condition enters the definition here: the
dimension results below assume finite-dimensionality, and none of them uses discreteness.

The morphisms from $`D` to $`D'` are the $`L`-linear maps commuting with $`\varphi`, $`N` and the
action of $`G`. Since $`\sigma` and $`G` fix $`F` but not $`L`, they form an $`F`-submodule
{forward}`TauCeti.PhiNGModule.homSubmodule` of $`M` and $`M'` of $`\operatorname{Hom}_L(D, D')`,
not an $`L`-submodule; the endomorphisms form an $`F`-subalgebra
{forward}`TauCeti.PhiNGModule.endSubalgebra` of $`M` of $`\operatorname{End}_L(D)`, whose unit
group is the group of automorphisms of $`D`. The main result is that
$`\operatorname{Hom}(D, D')` descends from $`L`: if every element of $`L` fixed by $`\sigma` lies
in $`F`, then the natural map
$`L \otimes_{F} \operatorname{Hom}(D, D') \to \operatorname{Hom}_L(D, D')` is injective
({forward}`TauCeti.PhiNGModule.liftBaseChange_subtype_homSubmodule_injective`). Consequently
$`\dim_F \operatorname{Hom}(D, D') \le \dim_L D \cdot \dim_L D'`
({forward}`TauCeti.PhiNGModule.finrank_homSubmodule_le`) and
$`\dim_F \operatorname{End}(D) \le (\dim_L D)^2`
({forward}`TauCeti.PhiNGModule.finrank_endSubalgebra_le`). The proof uses only the Frobenius, and
the action of $`G` alone would not suffice. On the unit module $`L`, with $`\varphi = \sigma` and
$`N = 0`, multiplication by $`a` is an endomorphism exactly when $`a` is fixed by $`\sigma` and by
$`G` ({forward}`TauCeti.PhiNGModule.mulLeft_mem_endSubalgebra_tensorUnit_iff`). For $`K` a quadratic
unramified extension of $`\mathbb{Q}_p`, the elements of $`\mathbb{Q}_p^{\mathrm{nr}}` fixed by
$`G_K` form $`K`, of dimension $`2` over $`\mathbb{Q}_p`, and only the condition with $`\sigma` cuts
them down to $`\mathbb{Q}_p`. When every element of $`L` fixed by $`\sigma` lies in $`F`, the unit
module has endomorphism algebra $`F`
({forward}`TauCeti.PhiNGModule.endSubalgebra_tensorUnit_eq_bot`).

A $`(\varphi, N, G)`-module restricts along any monoid homomorphism from $`H` to $`G`, for instance
to a subgroup of $`G`, keeping its Frobenius and monodromy
({forward}`TauCeti.PhiNGModule.restrict`); morphisms restrict to morphisms. Conversely, a
$`(\varphi, N, H)`-module $`M` on $`W` for a submonoid $`H` of $`G` coinduces to the
$`(\varphi, N, G)`-module {forward}`TauCeti.PhiNGModule.coind` on the semilinear coinduced module
$`\operatorname{SemilinearCoind}(L, H, W)` of functions $`\psi : G \to W` with
$`\psi(h \cdot g) = h \cdot \psi(g)`, with Frobenius and monodromy applied pointwise. This needs
$`\sigma` to commute with the action of $`G` on $`L` and $`c` to be fixed by $`G`, as for
$`\mathbb{Q}_p^{\mathrm{nr}}`, its Frobenius and $`c = p`. For a finite extension $`L_w / K_v` of
$`p`-adic fields this is the induction $`\operatorname{Ind}_{G_w}^{G_v}` of Betts–Stix on the
$`D_{\mathrm{pst}}` component. Coinduction is right adjoint to restriction (Frobenius reciprocity,
{forward}`TauCeti.PhiNGModule.homSubmoduleRestrictEquivCoind`):
$`\operatorname{Hom}(E|_H, M) \simeq \operatorname{Hom}(E, \operatorname{coind}(M))` as
$`F`-modules.

## Main definitions

* {forward}`TauCeti.PhiNGModule` with parameters σ, $`c`, $`G` and $`D`: a $`(\varphi, N, G)`-module
  structure on the $`L`-vector space $`D`.
* {forward}`TauCeti.PhiNGModule.homSubmodule` of $`M` and $`M'`: the $`F`-submodule of morphisms in
  $`\operatorname{Hom}_L(D, D')`.
* {forward}`TauCeti.PhiNGModule.endSubalgebra` of $`M`: the $`F`-subalgebra of endomorphisms in
  {name}`Module.End` of $`L` and $`D`.
* {forward}`TauCeti.PhiNGModule.restrict` of $`M`, $`f` and a proof $`hD` that $`H` acts on $`D`
  through $`f`: the restriction of $`M` along $`f`, a monoid homomorphism from $`H` to $`G`, and
  {forward}`TauCeti.PhiNGModule.restrictSubmonoid` of $`H` and $`M` its special case for a
  submonoid $`H` of $`G`.
* {forward}`TauCeti.PhiNGModule.coind` of $`M` and proofs $`h\sigma` and $`hc` that $`\sigma`
  commutes with $`G` and $`c` is fixed by $`G`: the coinduction of a $`(\varphi, N, H)`-module to
  $`G`.
* {forward}`TauCeti.PhiNGModule.tensorUnit`: the unit object $`L`, with $`\varphi = \sigma`,
  $`N = 0` and the given action.

## Main results

* {forward}`TauCeti.PhiNGModule.endSubalgebra_le_semilinearCentralizer`: endomorphisms commute with
  $`\varphi`.
* {forward}`TauCeti.PhiNGModule.linearIndependent_of_homSubmodule`: morphisms that are linearly
  independent over $`F` are linearly independent over $`L`.
* {forward}`TauCeti.PhiNGModule.liftBaseChange_subtype_homSubmodule_injective`: the natural map
  $`L \otimes_{F} \operatorname{Hom}(D, D') \to \operatorname{Hom}_L(D, D')` is injective; for
  $`D' = D` this is the map $`L \otimes_{F} \operatorname{End}(D) \to \operatorname{End}_L(D)`, by
  {forward}`TauCeti.PhiNGModule.endSubalgebra_toSubmodule`.
* {forward}`TauCeti.PhiNGModule.finrank_homSubmodule_le`,
  {forward}`TauCeti.PhiNGModule.finrank_endSubalgebra_le`:
  $`\dim_F \operatorname{Hom}(D, D') \le \dim_L D \cdot \dim_L D'` and
  $`\dim_F \operatorname{End}(D) \le (\dim_L D)^2`.
* {forward}`TauCeti.PhiNGModule.endSubalgebra_tensorUnit_eq_bot`: if every element of $`L` fixed by
  $`\sigma` lies in $`F`, the unit object has endomorphism algebra $`F`.
* {forward}`TauCeti.PhiNGModule.homSubmoduleRestrictEquivCoind`: Frobenius reciprocity, an
  $`F`-linear equivalence
  $`\operatorname{Hom}(E|_H, M) \simeq \operatorname{Hom}(E, \operatorname{coind}(M))`.
* {forward}`TauCeti.PhiNGModule.coindHom`, {forward}`TauCeti.PhiNGModule.coindHom_id`,
  {forward}`TauCeti.PhiNGModule.coindHom_comp`: coinduction is a functor on morphisms.

## References

* J.-M. Fontaine, _Représentations ℓ-adiques potentiellement semi-stables_, Astérisque 223
  (1994), 321–347.
* L. A. Betts and J. Stix, _Galois sections and p-adic period mappings_, Definitions 2.6 and
  2.13, §2.2.3 (induction), Proposition 2.16 and its proof.
* B. Lawrence and A. Venkatesh, _Diophantine problems and p-adic period mappings_, Invent. Math.
  221 (2020), §2.1, Lemma 2.1, whose descent argument is
  {name}`TauCeti.linearIndependent_of_intertwining`.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

/-- A *$`(\varphi, N, G)`-module* structure on an {lean}`L`-vector space {lean}`D`, for a field
automorphism {lean}`σ : L ≃ₐ[F] L`, a scalar $`c : L` and a semilinear action of a monoid {lean}`G`
on {lean}`D`: a bijective {lean}`σ`-semilinear Frobenius $`\varphi` and a linear monodromy $`N` with
$`N \varphi = c \varphi N`, both commuting with the action of {lean}`G`. For
$`L = \mathbb{Q}_p^{\mathrm{nr}}`, $`c = p` and {lean}`G` the absolute Galois group of a finite
extension of $`\mathbb{Q}_p`, these are Fontaine's $`(\varphi, N, G)`-modules, up to
finite-dimensionality and discreteness of the action.
-/
@[ext]
structure PhiNGModule {F L : Type*} [CommRing F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (c : L) (G : Type*) [Monoid G] [MulSemiringAction G L]
    (D : Type*) [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D] where
  /-- The Frobenius, a {lean}`σ`-semilinear map. -/
  frobenius : D →ₛₗ[(σ : L →+* L)] D
  /-- The Frobenius is bijective. -/
  frobenius_bijective : Function.Bijective frobenius
  /-- The monodromy operator. -/
  monodromy : Module.End L D
  /-- The Frobenius–monodromy relation $`N \varphi = c \varphi N`. -/
  monodromy_frobenius (x : D) : monodromy (frobenius x) = c • frobenius (monodromy x)
  /-- The action of {lean}`G` commutes with the Frobenius. -/
  smul_frobenius (g : G) (x : D) : g • frobenius x = frobenius (g • x)
  /-- The action of {lean}`G` commutes with the monodromy. -/
  smul_monodromy (g : G) (x : D) : g • monodromy x = monodromy (g • x)

namespace PhiNGModule

variable {L : Type*} [Field L] {c : L} {G : Type*} [Monoid G] [MulSemiringAction G L]
  {D D' : Type*} [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
  [AddCommGroup D'] [Module L D'] [DistribMulAction G D'] [SMulDistribClass G L D']

section CommRing

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L}
  [Module F D'] [IsScalarTower F L D']

section Hom

variable [SMulCommClass G F L] (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D')

/-- The *morphisms* of $`(\varphi, N, G)`-modules from {lean}`M` to {lean}`M'`: the {lean}`L`-linear
maps commuting with the Frobenii, the monodromies and the actions of {lean}`G`, as an
{lean}`F`-submodule of {lean}`D →ₗ[L] D'`. -/
def homSubmodule : Submodule F (D →ₗ[L] D') where
  carrier := {f | (∀ x, f (M.frobenius x) = M'.frobenius (f x)) ∧
    (∀ x, f (M.monodromy x) = M'.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x}
  add_mem' {f f'} hf hf' := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun g x ↦ ?_⟩
    · simp [hf.1 x, hf'.1 x]
    · simp [hf.2.1 x, hf'.2.1 x]
    · simp [hf.2.2 g x, hf'.2.2 g x]
  zero_mem' := ⟨fun x ↦ by simp, fun x ↦ by simp, fun g x ↦ by simp⟩
  smul_mem' a f hf := by
    have := MulSemiringAction.smulCommClass_of_smulDistribClass F L G D'
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun g x ↦ ?_⟩
    · simp [hf.1 x, M'.frobenius.map_smul_of_tower_of_map_algebraMap (F := F) (by simp)]
    · simp [hf.2.1 x]
    · simp [hf.2.2 g x, smul_comm g a]

variable {M M'}

@[simp]
theorem mem_homSubmodule_iff {f : D →ₗ[L] D'} :
    f ∈ M.homSubmodule M' ↔ (∀ x, f (M.frobenius x) = M'.frobenius (f x)) ∧
      (∀ x, f (M.monodromy x) = M'.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x :=
  Iff.rfl

variable (M) in
/-- The identity is a morphism of $`(\varphi, N, G)`-modules. -/
theorem id_mem_homSubmodule [Module F D] [IsScalarTower F L D] : LinearMap.id ∈ M.homSubmodule M :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Morphisms of $`(\varphi, N, G)`-modules compose. -/
theorem comp_mem_homSubmodule {D'' : Type*} [AddCommGroup D''] [Module L D'']
    [DistribMulAction G D''] [SMulDistribClass G L D''] [Module F D''] [IsScalarTower F L D'']
    {M'' : PhiNGModule σ c G D''} {f : D →ₗ[L] D'} {f' : D' →ₗ[L] D''}
    (hf : f ∈ M.homSubmodule M') (hf' : f' ∈ M'.homSubmodule M'') :
    f' ∘ₗ f ∈ M.homSubmodule M'' :=
  ⟨fun x ↦ by simp [hf.1, hf'.1], fun x ↦ by simp [hf.2.1, hf'.2.1],
    fun g x ↦ by simp [hf.2.2, hf'.2.2]⟩

variable (M M')

/-- *Descent for morphisms.* If every element of {lean}`L` fixed by {lean}`σ` comes from {lean}`F`,
a family of morphisms of $`(\varphi, N, G)`-modules that is linearly independent over {lean}`F` is
linearly independent over {lean}`L` in {lean}`D →ₗ[L] D'`. -/
theorem linearIndependent_of_homSubmodule
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range)
    {ι : Type*} {f : ι → M.homSubmodule M'} (hf : LinearIndependent F f) :
    LinearIndependent L fun i ↦ (f i : D →ₗ[L] D') :=
  linearIndependent_of_intertwining hfix M.frobenius_bijective.surjective (ψ := M'.frobenius)
    (fun i ↦ (f i).property.1) <| hf.map' (M.homSubmodule M').subtype (Submodule.ker_subtype _)

/-- If every element of {lean}`L` fixed by {lean}`σ` comes from {lean}`F`, then
$`\dim_F \operatorname{Hom}(D, D') \le \dim_L D \cdot \dim_L D'`, as a bound on the rank. -/
theorem rank_homSubmodule_le [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    Module.rank F (M.homSubmodule M') ≤ (finrank L D * finrank L D' : ℕ) :=
  rank_le_of_intertwining hfix M.frobenius_bijective.surjective fun _ hf ↦ hf.1

end Hom

section Endomorphism

variable [SMulCommClass G F L] [Module F D] [IsScalarTower F L D] (M : PhiNGModule σ c G D)

/-- The *endomorphisms* of a $`(\varphi, N, G)`-module: the {lean}`L`-linear maps commuting with the
Frobenius, the monodromy and the action of {lean}`G`, as an {lean}`F`-subalgebra of
{lean}`Module.End L D`. Its unit group is the group of automorphisms of the module. -/
def endSubalgebra : Subalgebra F (Module.End L D) :=
  (M.homSubmodule M).toSubalgebra (id_mem_homSubmodule M) fun _ _ hf hf' ↦
    comp_mem_homSubmodule hf' hf

@[simp]
theorem endSubalgebra_toSubmodule : Subalgebra.toSubmodule M.endSubalgebra = M.homSubmodule M :=
  Submodule.toSubalgebra_toSubmodule _ _ _

variable {M} in
@[simp]
theorem mem_endSubalgebra_iff {f : Module.End L D} :
    f ∈ M.endSubalgebra ↔ (∀ x, f (M.frobenius x) = M.frobenius (f x)) ∧
      (∀ x, f (M.monodromy x) = M.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x :=
  Iff.rfl

/-- Every endomorphism of a $`(\varphi, N, G)`-module lies in the centralizer of its Frobenius. -/
theorem endSubalgebra_le_semilinearCentralizer :
    M.endSubalgebra ≤ semilinearCentralizer F (σ : L →+* L) (by simp) M.frobenius :=
  fun _ hf ↦ mem_semilinearCentralizer_iff.2 hf.1

end Endomorphism

end CommRing

section Field

variable {F : Type*} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} [SMulCommClass G F L]
  [Module F D'] [IsScalarTower F L D'] (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D')

/-- If every element of {lean}`L` fixed by {lean}`σ` comes from {lean}`F`, the natural map
$`L \otimes_{F} \operatorname{Hom}(D, D') \to \operatorname{Hom}_L(D, D')` is injective. -/
theorem liftBaseChange_subtype_homSubmodule_injective
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    Function.Injective ((M.homSubmodule M').subtype.liftBaseChange L) := by
  let b := Basis.ofVectorSpace F (M.homSubmodule M')
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis L b).span_eq ?_
  convert M.linearIndependent_of_homSubmodule M' hfix b.linearIndependent with i
  simp

/-- The morphisms between finite-dimensional $`(\varphi, N, G)`-modules form a finite-dimensional
{lean}`F`-vector space when every element of {lean}`L` fixed by {lean}`σ` comes from {lean}`F`. -/
theorem finiteDimensional_homSubmodule [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    FiniteDimensional F (M.homSubmodule M') :=
  Module.rank_lt_aleph0_iff.1 <|
    (M.rank_homSubmodule_le M' hfix).trans_lt Cardinal.natCast_lt_aleph0

/-- *Dimension of the morphism space.* If every element of {lean}`L` fixed by {lean}`σ` comes from
{lean}`F`, then $`\dim_F \operatorname{Hom}(D, D') \le \dim_L D \cdot \dim_L D'`. -/
theorem finrank_homSubmodule_le [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    finrank F (M.homSubmodule M') ≤ finrank L D * finrank L D' :=
  Module.finrank_le_of_rank_le (M.rank_homSubmodule_le M' hfix)

/-- The endomorphism algebra of a finite-dimensional $`(\varphi, N, G)`-module is finite-dimensional
over {lean}`F` when every element of {lean}`L` fixed by {lean}`σ` comes from {lean}`F`. -/
theorem finiteDimensional_endSubalgebra [Module F D] [IsScalarTower F L D] [FiniteDimensional L D]
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    FiniteDimensional F M.endSubalgebra := by
  have := M.finiteDimensional_homSubmodule M hfix
  rw [← endSubalgebra_toSubmodule] at this
  exact Subalgebra.finiteDimensional_toSubmodule.1 this

/-- *Dimension of the endomorphism algebra* (Betts–Stix, Proposition 2.16): if every element of
{lean}`L` fixed by {lean}`σ` comes from {lean}`F`, then
$`\dim_F \operatorname{End}(D) \le (\dim_L D)^2`. -/
theorem finrank_endSubalgebra_le [Module F D] [IsScalarTower F L D] [FiniteDimensional L D]
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    finrank F M.endSubalgebra ≤ finrank L D ^ 2 := by
  rw [← Subalgebra.finrank_toSubmodule, endSubalgebra_toSubmodule, sq]
  exact M.finrank_homSubmodule_le M hfix

end Field

section Restrict

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L} {H : Type*} [Monoid H]
  [MulSemiringAction H L] [DistribMulAction H D] [SMulDistribClass H L D]
  [DistribMulAction H D'] [SMulDistribClass H L D']

/-- The *restriction* of a $`(\varphi, N, G)`-module along a monoid homomorphism {lean}`f : H →* G`,
for an action of {lean}`H` on {lean}`D` through {lean}`f`, such as the action of a subgroup of
{lean}`G`: the same Frobenius and monodromy, regarded as a $`(\varphi, N, H)`-module. -/
def restrict (M : PhiNGModule σ c G D) (f : H →* G) (hD : ∀ (h : H) (x : D), h • x = f h • x) :
    PhiNGModule σ c H D where
  frobenius := M.frobenius
  frobenius_bijective := M.frobenius_bijective
  monodromy := M.monodromy
  monodromy_frobenius := M.monodromy_frobenius
  smul_frobenius h x := by rw [hD, hD, M.smul_frobenius]
  smul_monodromy h x := by rw [hD, hD, M.smul_monodromy]

variable (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D') (f : H →* G)
  (hD : ∀ (h : H) (x : D), h • x = f h • x) (hD' : ∀ (h : H) (x : D'), h • x = f h • x)

@[simp]
theorem restrict_frobenius : (M.restrict f hD).frobenius = M.frobenius := (rfl)

@[simp]
theorem restrict_monodromy : (M.restrict f hD).monodromy = M.monodromy := (rfl)

/-- Restricting along the identity does nothing. -/
@[simp]
theorem restrict_id : M.restrict (MonoidHom.id G) (fun _ _ ↦ rfl) = M := by
  ext <;> simp

/-- Every morphism of $`(\varphi, N, G)`-modules is a morphism of their restrictions. -/
theorem homSubmodule_le_homSubmodule_restrict [SMulCommClass G F L] [SMulCommClass H F L]
    [Module F D'] [IsScalarTower F L D'] :
    M.homSubmodule M' ≤ (M.restrict f hD).homSubmodule (M'.restrict f hD') :=
  fun _ hφ ↦ ⟨hφ.1, hφ.2.1, fun h x ↦ by rw [hD, hD', hφ.2.2]⟩

end Restrict

section Coind

/-! ### Coinduction from a submonoid -/

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L} {S : Type*} [SetLike S G]
  [SubmonoidClass S G] {H : S} {W W' : Type*} [AddCommGroup W] [Module L W]
  [DistribMulAction H W] [SMulDistribClass H L W] [AddCommGroup W'] [Module L W']
  [DistribMulAction H W'] [SMulDistribClass H L W']

variable (H) in
/-- The *restriction* of a $`(\varphi, N, G)`-module to a submonoid {lean}`H` of {lean}`G`, such as
the restriction $`D|G_w` from the absolute Galois group of a $`p`-adic field to that of a finite
extension. -/
abbrev restrictSubmonoid (E : PhiNGModule σ c G D) : PhiNGModule σ c H D :=
  E.restrict (SubmonoidClass.subtype H) fun h x ↦ by
    rw [SubmonoidClass.coe_subtype, setLike_smul_def H h x]

/-- The *coinduction* of a $`(\varphi, N, H)`-module {lean}`M` on {lean}`W` from a submonoid
{lean}`H` of {lean}`G` to {lean}`G`: the coinduced semilinear module
{lean}`TauCeti.SemilinearCoind L H W` of functions $`\psi : G \to W` with
$`\psi(h \cdot g) = h \cdot \psi(g)`, with the Frobenius and monodromy of {lean}`M` applied
pointwise. This needs {lean}`σ` to commute with the action of {lean}`G` on {lean}`L`, and {lean}`c`
to be fixed by {lean}`G`. For a finite extension $`L_w / K_v` of $`p`-adic fields it is the
induction $`\operatorname{Ind}_{G_w}^{G_v}` of Betts–Stix, §2.2.3. -/
def coind (M : PhiNGModule σ c H W) (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))
    (hc : ∀ g : G, g • c = c) : PhiNGModule σ c G (SemilinearCoind L H W) where
  frobenius := SemilinearCoind.map (σ := (σ : L →+* L)) (fun g a ↦ by simpa using hσ g a)
    M.frobenius fun h x ↦ (M.smul_frobenius h x).symm
  frobenius_bijective := SemilinearCoind.map_bijective _ _ _ M.frobenius_bijective
  monodromy := SemilinearCoind.map (σ := RingHom.id L) (fun _ _ ↦ rfl) M.monodromy
    fun h x ↦ (M.smul_monodromy h x).symm
  monodromy_frobenius ψ := by ext g; simp [M.monodromy_frobenius, hc]
  smul_frobenius k ψ := (SemilinearCoind.map_monoid_smul _ _ _ k ψ).symm
  smul_monodromy k ψ := (SemilinearCoind.map_monoid_smul _ _ _ k ψ).symm

variable (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) (hc : ∀ g : G, g • c = c)
  (M : PhiNGModule σ c H W) (M' : PhiNGModule σ c H W')

@[simp]
theorem coind_frobenius_apply_apply (ψ : SemilinearCoind L H W) (g : G) :
    (M.coind hσ hc).frobenius ψ g = M.frobenius (ψ g) :=
  SemilinearCoind.map_apply_apply ..

@[simp]
theorem coind_monodromy_apply_apply (ψ : SemilinearCoind L H W) (g : G) :
    (M.coind hσ hc).monodromy ψ g = M.monodromy (ψ g) :=
  SemilinearCoind.map_apply_apply ..

variable [SMulCommClass G F L] [Module F W] [IsScalarTower F L W] [Module F W']
  [IsScalarTower F L W']

omit [Module F W] [IsScalarTower F L W] in
variable {M M'} in
/-- Coinduction is functorial: a morphism of $`(\varphi, N, H)`-modules, applied pointwise, is a
morphism of their coinductions. -/
theorem map_mem_homSubmodule_coind {f : W →ₗ[L] W'} (hf : f ∈ M.homSubmodule M') :
    SemilinearCoind.map (σ := RingHom.id L) (fun _ _ ↦ rfl) f (mem_homSubmodule_iff.1 hf).2.2 ∈
      (M.coind hσ hc).homSubmodule (M'.coind hσ hc) :=
  ⟨fun ψ ↦ by ext g; simp [hf.1], fun ψ ↦ by ext g; simp [hf.2.1],
    fun k ψ ↦ SemilinearCoind.map_monoid_smul _ _ _ k ψ⟩

omit [Module F W] [IsScalarTower F L W] in
/-- *Coinduction on morphisms*: a morphism of $`(\varphi, N, H)`-modules, applied pointwise, as a
morphism of their coinductions. -/
def coindHom : M.homSubmodule M' →ₗ[F] (M.coind hσ hc).homSubmodule (M'.coind hσ hc) where
  toFun f := ⟨_, map_mem_homSubmodule_coind hσ hc f.property⟩
  map_add' f f' := by ext ψ g; simp
  map_smul' r f := by ext ψ g; simp

omit [Module F W] [IsScalarTower F L W] in
@[simp]
theorem coindHom_apply_apply_apply (f : M.homSubmodule M') (ψ : SemilinearCoind L H W) (g : G) :
    (coindHom hσ hc M M' f : SemilinearCoind L H W →ₗ[L] SemilinearCoind L H W') ψ g =
      (f : W →ₗ[L] W') (ψ g) :=
  SemilinearCoind.map_apply_apply ..

/-- Coinduction sends the identity morphism to the identity morphism. -/
@[simp]
theorem coindHom_id :
    coindHom hσ hc M M ⟨LinearMap.id, id_mem_homSubmodule M⟩ =
      ⟨LinearMap.id, id_mem_homSubmodule (M.coind hσ hc)⟩ := by
  ext; simp

omit [Module F W] [IsScalarTower F L W] in
/-- Coinduction is compatible with composition of morphisms. -/
theorem coindHom_comp {W'' : Type*} [AddCommGroup W''] [Module L W''] [DistribMulAction H W'']
    [SMulDistribClass H L W''] [Module F W''] [IsScalarTower F L W'']
    {M'' : PhiNGModule σ c H W''} (f : M.homSubmodule M') (f' : M'.homSubmodule M'') :
    coindHom hσ hc M M'' ⟨_, comp_mem_homSubmodule f.property f'.property⟩ =
      ⟨_, comp_mem_homSubmodule (coindHom hσ hc M M' f).property
        (coindHom hσ hc M' M'' f').property⟩ := by
  ext; simp

variable (E : PhiNGModule σ c G D)

/-- *Frobenius reciprocity*: coinduction from {lean}`H` to {lean}`G` is right adjoint to restriction
from {lean}`G` to {lean}`H`. A morphism $`f` from the restriction of {lean}`E` to {lean}`M`
corresponds to the morphism $`x \mapsto (g \mapsto f (g \cdot x))` from {lean}`E` to the coinduction
of {lean}`M`; conversely a morphism to the coinduction gives a morphism to {lean}`M` by evaluation
at $`1`. -/
def homSubmoduleRestrictEquivCoind :
    (E.restrictSubmonoid H).homSubmodule M ≃ₗ[F]
      E.homSubmodule (M.coind hσ hc) where
  toFun f :=
    have hf := mem_homSubmodule_iff.1 f.property
    ⟨SemilinearCoind.lift f.val hf.2.2,
      fun x ↦ by ext g; simpa [E.smul_frobenius] using hf.1 (g • x),
      fun x ↦ by ext g; simpa [E.smul_monodromy] using hf.2.1 (g • x),
      SemilinearCoind.lift_smul _ _⟩
  invFun Φ :=
    have hΦ := mem_homSubmodule_iff.1 Φ.property
    ⟨SemilinearCoind.evalOne L H W ∘ₗ Φ.val, fun x ↦ by simp [hΦ.1 x],
      fun x ↦ by simp [hΦ.2.1 x], SemilinearCoind.evalOne_comp_map_smul hΦ.2.2⟩
  map_add' f f' := by ext x g; simp
  map_smul' r f := by ext x g; simp
  left_inv f := Subtype.ext <| SemilinearCoind.evalOne_comp_lift _ _
  right_inv Φ := Subtype.ext <|
    SemilinearCoind.lift_evalOne_comp (mem_homSubmodule_iff.1 Φ.property).2.2

@[simp]
theorem homSubmoduleRestrictEquivCoind_apply_apply_apply
    (f : (E.restrictSubmonoid H).homSubmodule M) (x : D) (g : G) :
    (homSubmoduleRestrictEquivCoind hσ hc M E f : D →ₗ[L] SemilinearCoind L H W) x g =
      (f : D →ₗ[L] W) (g • x) :=
  SemilinearCoind.lift_apply_apply ..

@[simp]
theorem homSubmoduleRestrictEquivCoind_symm_apply_apply
    (Φ : E.homSubmodule (M.coind hσ hc)) (x : D) :
    ((homSubmoduleRestrictEquivCoind hσ hc M E).symm Φ : D →ₗ[L] W) x =
      (Φ : D →ₗ[L] SemilinearCoind L H W) x 1 :=
  SemilinearCoind.evalOne_apply _

end Coind

section TensorUnit

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L}
variable (c)

/-- The *unit* $`(\varphi, N, G)`-module: {lean}`L` itself with Frobenius {lean}`σ`, monodromy $`0`
and the given action of {lean}`G`, which has to commute with {lean}`σ`. -/
def tensorUnit (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) : PhiNGModule σ c G L where
  frobenius := (σ : L →+* L).toSemilinearMap
  frobenius_bijective := σ.bijective
  monodromy := 0
  monodromy_frobenius x := by simp
  smul_frobenius := hσ
  smul_monodromy g x := by simp

variable {c} (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))

@[simp]
theorem tensorUnit_frobenius_apply (a : L) : (tensorUnit c hσ).frobenius a = σ a := (rfl)

@[simp]
theorem tensorUnit_monodromy : (tensorUnit c hσ).monodromy = 0 := (rfl)

/-- The unit module restricted to a submonoid {lean}`H` of {lean}`G` is the unit module of
{lean}`H`. -/
@[simp]
theorem restrictSubmonoid_tensorUnit {S : Type*} [SetLike S G] [SubmonoidClass S G] (H : S) :
    (tensorUnit c hσ).restrictSubmonoid H = tensorUnit c fun (h : H) a ↦ hσ h a := by
  ext <;> simp

variable [SMulCommClass G F L]

/-- Multiplication by {lean}`a` is an endomorphism of the unit $`(\varphi, N, G)`-module exactly
when {lean}`a` is fixed by {lean}`σ` and by {lean}`G`. -/
theorem mulLeft_mem_endSubalgebra_tensorUnit_iff (a : L) :
    LinearMap.mulLeft L a ∈ (tensorUnit c hσ).endSubalgebra ↔ σ a = a ∧ ∀ g : G, g • a = a := by
  simp only [mem_endSubalgebra_iff, LinearMap.mulLeft_apply, tensorUnit_frobenius_apply, map_mul,
    tensorUnit_monodromy, LinearMap.zero_apply, mul_zero, implies_true, smul_mul', true_and]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, fun g ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ by rw [h₁], fun g x ↦ ?_⟩⟩
  · simpa using (h₁ 1).symm
  · simpa using (h₂ g 1).symm
  · rw [h₂]

/-- *The unit object has endomorphism algebra {lean}`F`.* If every element of {lean}`L` fixed by
{lean}`σ` comes from {lean}`F`, the endomorphisms of the unit $`(\varphi, N, G)`-module are the
multiplications by elements of {lean}`F`. -/
theorem endSubalgebra_tensorUnit_eq_bot (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    (tensorUnit c hσ).endSubalgebra = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  have hf₁ : σ (f 1) = f 1 := by simpa using ((mem_endSubalgebra_iff.1 hf).1 1).symm
  obtain ⟨a, ha⟩ := hfix _ hf₁
  exact Algebra.mem_bot.2 ⟨a, LinearMap.ext_ring (by simp [← ha, Algebra.smul_def])⟩

end TensorUnit

end PhiNGModule

end TauCeti
