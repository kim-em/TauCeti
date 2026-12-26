/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Cap
public import TauCeti.Topology.VectorBundle.Thom.Sign.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology Thom map with coefficients in the orientation system

Let $`E \to B` be a real vector bundle of rank $`r` with Thom pair $`(E, E_0)` and projection
$`\pi`, let $`R` be a commutative ring, and let $`o(E)` be the orientation local system of $`E`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`), pulled back to the total space as
$`\pi^*o(E)` ({name}`TauCeti.thomPairSignLocalSystem`). No orientation of $`E` is chosen. For a
local system $`L` on $`B` and a relative class $`u \in H^n(E, E_0; \pi^*o(E), R)` this file defines
the *homology Thom map with orientation-twisted coefficients*

$`H_m(E, E_0; \pi^*L) \longrightarrow H_p(B; o(E) \otimes L)`, $`x \mapsto \pi_*(x \frown u)`,
$`n + p = m`

({forward}`TauCeti.twistedHomologyThomMap`), $`R`-linear in $`u`. A chain twisted by $`\pi^*L` is
read as a chain twisted by $`\pi^*o(E) \otimes \pi^*(o(E) \otimes L)` through the inverse of the
canonical pairing $`o(E) \otimes o(E) \cong R`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystemTensorIso`), which evaluates both
factors at either orientation of a fibre and multiplies, so it needs no orientation of the bundle.
The relative cap product with $`u` consumes the first factor and leaves homology twisted by
$`\pi^*(o(E) \otimes L)`, which the projection pushes forward to $`H_p(B; o(E) \otimes L)`. This is
{name}`TopPair.twistedPushforwardCap` for the Thom pair, its projection, $`o(E)` and the pairing
tensored with $`L`. For the constant system with fibre an $`R`-module $`A`, the source is the
singular homology $`H_m(E, E_0; A)` ({name}`TopPair.twistedHomologyConstantIso`).

When $`u` is a Thom class of $`E` with coefficients in its orientation system, taking the value $`1`
on the fibre class over every point, the Thom isomorphism with local coefficients asserts that this
map is bijective for $`n = r`, giving $`H_{p+r}(E, E_0; \pi^*L) \cong H_p(B; o(E) \otimes L)` over
every commutative ring, $`\mathbb{Z}` included (Spanier, Chapter 5, Section 7). For the negative
normal bundle $`\nu^-` of a Morse–Bott critical submanifold $`C`, whose Thom pair carries the
relative homology across the critical level, this is the map to
$`H_{j-\lambda}(C; o(\nu^-) \otimes A)` for constant coefficients $`A`. Over a ring in which $`2` is
invertible the same groups are identified through the orientation double cover instead
({name (scope := "TauCeti.Topology.VectorBundle.Thom.TwistedHomology")}`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyEquivTwistedHomology`).

The homology Thom map is natural in isomorphisms of bundles. Let $`\varphi b : E'_b \simeq E_b` be a
fibrewise isomorphism over $`B` with continuous total-space map, with map of Thom pairs
$`\Phi : (E', E'_0) \longrightarrow (E, E_0)` ({name}`TauCeti.thomPairMapOfFiberwise`) and
isomorphism $`\psi : o(E) \cong o(E')` of orientation local systems
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). Since $`\Phi` lies
over the identity of $`B`, the systems $`\Phi^*\pi^*L` and $`\pi'^*L` agree
({name}`TauCeti.thomPairPullbackIsoOfFiberwise`), and $`\Phi^*\pi^*o(E) \cong \pi'^*o(E')`
({name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`), through which the pull-back of a class $`u`
of $`E` is a class $`u'` of $`E'`. Then $`\psi_*(\pi_*(\Phi_*x \frown u)) = \pi'_*(x \frown u')`
({forward}`TauCeti.twistedHomologyThomMap_thomPairMapOfFiberwise`): the cap product commutes with
$`\Phi` by the projection formula ({name}`TopPair.twistedPushforwardCap_naturality`), and
$`\psi \otimes \psi` carries the pairing of $`o(E)` to that of $`o(E')`
({name (full := TauCeti.VectorBundleOrientationCover.signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom)}`signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom`,
in the namespace {name}`TauCeti.VectorBundleOrientationCover`), so it commutes with the change of
coefficients along $`\psi` ({name}`TopPair.twistedPushforwardCap_coefficient_naturality`). For the
Thom classes with coefficients in the orientation systems ({name}`TauCeti.twistedThomClass`), which
correspond under $`\Phi`
({name}`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`), this says that the
Thom maps of $`E` and $`E'` correspond
({forward}`TauCeti.twistedHomologyThomMap_twistedThomClass_thomPairMapOfFiberwise`). No orientation
of $`E` or $`E'` is involved, and $`R` is any commutative ring. For instance, the negative normal
bundles of a Morse–Bott critical submanifold for two choices of data, such as two fibre metrics, or
$`f \circ \sigma` and $`f` for a diffeomorphism $`\sigma`, are identified by such a fibrewise
isomorphism.

At the chain level, a relative cocycle $`\psi` of degree $`n` of $`(E, E_0)` twisted by $`\pi^*o(E)`
gives a chain map $`C(E, E_0; \pi^*L) \longrightarrow C(B; o(E) \otimes L)[n]`,
$`x \mapsto (-1)^{n p} \pi_*(x \frown \psi)` in degree $`n + p`
({forward}`TauCeti.twistedThomCapChainMap`), the twisted push-forward cap product
{name}`TopPair.twistedPushforwardCapChainMap` of the Thom pair. On homology it is the homology Thom
map of the class of $`\psi`, up to sign
({forward}`TauCeti.homologyMap_twistedThomCapChainMap_comp_extendHomologyIso_hom`). The Thom
isomorphism with orientation-twisted constant coefficients over every commutative ring is induced by
a chain map as well
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent")}`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap`),
built on the orientation double cover, so the two can be compared as chain maps.

## Main definitions

* {forward}`TauCeti.twistedHomologyThomMap`: the homology Thom map $`x \mapsto \pi_*(x \frown u)`
  with coefficients in a local system $`L` on the base twisted by the orientation system,
  $`R`-linear in $`u`.
* {forward}`TauCeti.twistedThomCapChainMap`: the same at the chain level, for a relative cocycle
  $`\psi`.

## Main results

* {forward}`TauCeti.homologyMap_twistedThomCapChainMap_comp_extendHomologyIso_hom`: the chain-level
  Thom map induces the homology Thom map of the class of the cocycle, up to sign.
* {forward}`TauCeti.twistedHomologyThomMap_thomPairMapOfFiberwise`: the homology Thom map is natural
  in fibrewise isomorphisms of bundles.
* {forward}`TauCeti.twistedHomologyThomMap_twistedThomClass_thomPairMapOfFiberwise`: the same for
  the Thom classes with coefficients in the orientation systems.

## References

* E. H. Spanier, _Algebraic Topology_, Chapter 5, Section 7 (the Thom isomorphism with local
  coefficients).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* A. Hatcher, _Algebraic Topology_, Section 3.H (local coefficients and the orientation double
  cover).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module
open TauCeti.LocalCoefficientSystem (constantFunctor constantTensorIso)
open TauCeti.VectorBundleOrientationCover (signLocalSystem signLocalSystemIsoOfFiberwise
  signLocalSystemTensorIso signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom)

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type} [Fintype ι] {R : Type w} [CommRing R]
  (hι : Fintype.card ι = finrank ℝ F)

variable (F E R) in
/-- *The homology Thom map with coefficients twisted by the orientation system.* For a real vector
bundle $`E \to B` with Thom pair $`(E, E_0)`, projection $`\pi` and orientation local system
$`o(E)`, a local system {lean}`L` on {lean}`B`, and a class $`u \in H^n(E, E_0; \pi^*o(E), R)`, the
morphism $`H_m(E, E_0; \pi^*L) \longrightarrow H_p(B; o(E) \otimes L)`,
$`x \mapsto \pi_*(x \frown u)` ($`n + p = m`), {lean}`R`-linear in $`u`. A chain twisted by
$`\pi^*L` is read as a chain twisted by $`\pi^*o(E) \otimes \pi^*(o(E) \otimes L)` through the
inverse of the canonical pairing $`o(E) \otimes o(E) \cong R`, so no orientation of {lean}`E` is
needed. For the constant system with fibre an {lean}`R`-module $`A`, the source is the singular
homology $`H_m(E, E_0; A)` ({name}`TopPair.twistedHomologyConstantIso`,
{name}`TauCeti.LocalCoefficientSystem.pullbackConstantIso`). -/
def twistedHomologyThomMap (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) (n p m : ℕ)
    (h : n + p = m) :
    (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R (ModuleCat.of R R) n
      →ₗ[R] ((thomPair F E).twistedHomology
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) m ⟶
        (signLocalSystem F E R hι ⊗ L).twistedHomology p) :=
  (thomPair F E).twistedPushforwardCap (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩)
      (signLocalSystem F E R hι)
      ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso hι).inv) ▷ L) ≫
        (α_ _ _ _).hom) n p m h ∘ₗ
    ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
      (eqToHom (thomPairSignLocalSystem_def hι).symm) n).hom

/-- {name}`TauCeti.twistedHomologyThomMap` is the twisted push-forward cap product of the Thom pair,
its projection and the orientation system. -/
lemma twistedHomologyThomMap_apply (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B))
    {n p m : ℕ} (h : n + p = m)
    (u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R) n) :
    twistedHomologyThomMap F E R hι L n p m h u =
      (thomPair F E).twistedPushforwardCap
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso hι).inv) ▷ L) ≫
          (α_ _ _ _).hom) n p m h
        ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          (eqToHom (thomPairSignLocalSystem_def hι).symm) n u) :=
  (rfl)

section ChainMap

open ComplexShape

variable (F E R) in
/-- *The homology Thom map with orientation-twisted coefficients at the chain level.* For a real
vector bundle $`E \to B` with Thom pair $`(E, E_0)`, projection {name}`π` and orientation local
system $`o(E)`, a local system {lean}`L` on {lean}`B` and a relative cocycle {lean}`ψ` of degree
{lean}`n` of $`(E, E_0)` twisted by $`\pi^*o(E)` with values in {lean}`R`, the chain map
$`C(E, E_0; \pi^*L) \longrightarrow C(B; o(E) \otimes L)[n]` from the relative chains twisted by
$`\pi^*L` to the chains of {lean}`B` twisted by $`o(E) \otimes L`, placed {lean}`n` degrees higher,
which sends a relative chain $`x` of degree $`n + p` to $`(-1)^{n p} \pi_*(x \frown \psi)`. A chain
twisted by $`\pi^*L` is read as a chain twisted by $`\pi^*o(E) \otimes \pi^*(o(E) \otimes L)`
through the inverse of the pairing $`o(E) \otimes o(E) \cong R`, as for
{name}`TauCeti.twistedHomologyThomMap`. It is {name}`TopPair.twistedPushforwardCapChainMap` for the
Thom pair, its projection and $`o(E)` ({forward}`TauCeti.twistedThomCapChainMap_def`), and on
homology it is {name}`TauCeti.twistedHomologyThomMap` of the class of {lean}`ψ`, up to sign
({forward}`TauCeti.homologyMap_twistedThomCapChainMap_comp_extendHomologyIso_hom`). -/
def twistedThomCapChainMap (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) (n : ℕ)
    (ψ : ((thomPair F E).twistedChainComplex (thomPairSignLocalSystem F E R hι)).X n ⟶
      ModuleCat.of R R)
    (hψ : ((thomPair F E).twistedChainComplex (thomPairSignLocalSystem F E R hι)).d (n + 1) n ≫
      ψ = 0) :
    (thomPair F E).twistedChainComplex
        ((LocalCoefficientSystem.pullback
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) ⟶
      (signLocalSystem F E R hι ⊗ L).twistedChainComplex.extend (embeddingDownNatAdd n) :=
  (thomPair F E).twistedPushforwardCapChainMap
    (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
    ((constantTensorIso L).inv ≫
      (((constantFunctor (TopCat.of B)).map
          (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
        (signLocalSystemTensorIso hι).inv) ▷ L) ≫
      (α_ _ _ _).hom) n
    (((thomPair F E).twistedChainComplexCoefficientMap
      (eqToHom (thomPairSignLocalSystem_def hι).symm)).f n ≫ ψ)
    (HomologicalComplex.d_comp_f_comp_eq_zero _ hψ)

/-- {name}`TauCeti.twistedThomCapChainMap` is the twisted push-forward cap product with the cocycle,
read with coefficients in $`\pi^*o(E)`, along the copairing
$`L \longrightarrow o(E) \otimes (o(E) \otimes L)`. -/
lemma twistedThomCapChainMap_def (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) (n : ℕ)
    (ψ : ((thomPair F E).twistedChainComplex (thomPairSignLocalSystem F E R hι)).X n ⟶
      ModuleCat.of R R)
    (hψ : ((thomPair F E).twistedChainComplex (thomPairSignLocalSystem F E R hι)).d (n + 1) n ≫
      ψ = 0) :
    twistedThomCapChainMap F E R hι L n ψ hψ =
      (thomPair F E).twistedPushforwardCapChainMap
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso hι).inv) ▷ L) ≫
          (α_ _ _ _).hom) n
        (((thomPair F E).twistedChainComplexCoefficientMap
          (eqToHom (thomPairSignLocalSystem_def hι).symm)).f n ≫ ψ)
        (HomologicalComplex.d_comp_f_comp_eq_zero _ hψ) :=
  (rfl)

/-- *The chain-level Thom map computes {name}`TauCeti.twistedHomologyThomMap`*: for a relative
cocycle {lean}`ψ` of degree {lean}`n` of the Thom pair twisted by $`\pi^*o(E)`, the map induced by
{name}`TauCeti.twistedThomCapChainMap` on homology in degree $`m = n + p`, read in
$`H_p(B; o(E) \otimes L)`, is $`(-1)^{n p}` times the homology Thom map
$`x \mapsto \pi_*(x \frown u)` of the class $`u` of {lean}`ψ`. -/
theorem homologyMap_twistedThomCapChainMap_comp_extendHomologyIso_hom
    (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) {n p m : ℕ} (h : n + p = m)
    (ψ : ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R)).cycles n) :
    HomologicalComplex.homologyMap (twistedThomCapChainMap F E R hι L n
          (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E R hι) R
            (ModuleCat.of R R)).iCycles n ψ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) ψ)) m ≫
        ((signLocalSystem F E R hι ⊗ L).twistedChainComplex.extendHomologyIso
          (embeddingDownNatAdd n) ((embeddingDownNatAdd_f n p).trans (by omega))).hom =
      ((-1 : ℤ) ^ (n * p)) • twistedHomologyThomMap F E R hι L n p m h
        (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E R hι) R
          (ModuleCat.of R R)).homologyπ n ψ) := by
  -- The cocycle read with coefficients in `π^*o(E)`, a cycle of the cochains twisted by `π^*o(E)`.
  have hi : ((thomPair F E).twistedCochainComplex
        ((LocalCoefficientSystem.pullback
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
          (signLocalSystem F E R hι)) R (ModuleCat.of R R)).iCycles n
        (HomologicalComplex.cyclesMap ((thomPair F E).twistedCochainComplexCoefficientMap R
          (ModuleCat.of R R) (eqToHom (thomPairSignLocalSystem_def hι).symm)) n ψ) =
      ((thomPair F E).twistedChainComplexCoefficientMap
        (eqToHom (thomPairSignLocalSystem_def hι).symm)).f n ≫
        ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E R hι) R
          (ModuleCat.of R R)).iCycles n ψ :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ n) ψ
  have hπ : ((thomPair F E).twistedCochainComplex
        ((LocalCoefficientSystem.pullback
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
          (signLocalSystem F E R hι)) R (ModuleCat.of R R)).homologyπ n
        (HomologicalComplex.cyclesMap ((thomPair F E).twistedCochainComplexCoefficientMap R
          (ModuleCat.of R R) (eqToHom (thomPairSignLocalSystem_def hι).symm)) n ψ) =
      (thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (eqToHom (thomPairSignLocalSystem_def hι).symm) n
        (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E R hι) R
          (ModuleCat.of R R)).homologyπ n ψ) :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality _ n) ψ).symm
  have hmap : twistedThomCapChainMap F E R hι L n
      (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E R hι) R
        (ModuleCat.of R R)).iCycles n ψ)
      (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) ψ) =
      (thomPair F E).twistedPushforwardCapChainMap
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso hι).inv) ▷ L) ≫
          (α_ _ _ _).hom) n
        (((thomPair F E).twistedCochainComplex
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
            (signLocalSystem F E R hι)) R (ModuleCat.of R R)).iCycles n
          (HomologicalComplex.cyclesMap ((thomPair F E).twistedCochainComplexCoefficientMap R
            (ModuleCat.of R R) (eqToHom (thomPairSignLocalSystem_def hι).symm)) n ψ))
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) _) := by
    refine (twistedThomCapChainMap_def hι L n _ _).trans ?_
    congr 1
    exact hi.symm
  rw [hmap, twistedHomologyThomMap_apply, ← hπ]
  exact (thomPair F E).homologyMap_twistedPushforwardCapChainMap_comp_extendHomologyIso_hom _ _ _
    h _

end ChainMap

section Fiberwise

variable {E' : B → Type w} [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

variable (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B))

/-- The copairing $`L \longrightarrow o(E) \otimes (o(E) \otimes L)` through which
{name}`TauCeti.twistedHomologyThomMap` reads its input, followed by the tensor square of the
isomorphism $`o(E) \cong o(E')` of a fibrewise isomorphism (tensored with {lean}`L`), is the
copairing of {lean}`E'`. -/
private theorem copairing_comp_signLocalSystemIsoOfFiberwise :
    ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso hι).inv) ▷ L) ≫ (α_ _ _ _).hom) ≫
        ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ⊗ₘ
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L)) =
      𝟙 L ≫ ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso (E := E') hι).inv) ▷ L) ≫ (α_ _ _ _).hom) := by
  rw [Category.id_comp,
    ← signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom (S := R) hι hι hφ]
  simp only [Category.assoc, ← tensorHom_id]
  rw [← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]

/-- On the total space of {lean}`E'`, capping along the copairing of {lean}`E` and then changing
coefficients along $`o(E) \cong o(E')` is capping along the copairing of {lean}`E'`, with the class
read through $`o(E) \cong o(E')`. -/
private theorem twistedPushforwardCap_comp_signLocalSystemIsoOfFiberwise {n p m : ℕ}
    (h : n + p = m)
    (v : (thomPair F E').twistedCohomology ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
          (signLocalSystem F E R hι)) R (ModuleCat.of R R) n) :
    TopPair.twistedPushforwardCap.{w, w}
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
          TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso hι).inv) ▷ L) ≫ (α_ _ _ _).hom) n p m h v ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L) p =
      TopPair.twistedPushforwardCap.{w, w}
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
          TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E' R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso (E := E') hι).inv) ▷ L) ≫ (α_ _ _ _).hom) n p m h
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          ((LocalCoefficientSystem.pullback
            (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
              TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
            (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) n v) := by
  have := TopPair.twistedPushforwardCap_coefficient_naturality.{w, w} (P := thomPair F E')
    (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
      TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩)
    (copairing_comp_signLocalSystemIsoOfFiberwise hι hφ L) h
    ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
            TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) n v)
  rwa [← ConcreteCategory.comp_apply, ← TopPair.twistedCohomologyCoefficientMap_comp,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    TopPair.twistedCohomologyCoefficientMap_id, ConcreteCategory.id_apply,
    CategoryTheory.Functor.map_id, TopPair.twistedHomologyCoefficientMap_id,
    Category.id_comp] at this

/-- Read through $`\pi' = \Phi \gg \pi`, the inverse of
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` is the pull-back along $`\Phi \gg \pi` of the
inverse of $`o(E) \cong o(E')`, followed by the identification
$`(\pi \circ \Phi)^*o(E) \cong \Phi^*\pi^*o(E)`, as morphisms of coefficient systems on the total
space of {lean}`E'`. -/
private theorem eqToHom_comp_thomPairSignLocalSystemIsoOfFiberwise_inv
    (hp : TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩ =
      TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) :
    CategoryStruct.comp (obj := LocalCoefficientSystem.{w, w, w} R (thomPair F E').fst)
        (eqToHom (congrArg (fun q : (thomPair F E').fst ⟶ TopCat.of B ↦
          (LocalCoefficientSystem.pullback q.hom).obj (signLocalSystem F E' R hι)) hp.symm))
        (CategoryStruct.comp (obj := LocalCoefficientSystem.{w, w, w} R (thomPair F E').fst)
          (eqToHom (thomPairSignLocalSystem_def (E := E') hι).symm)
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv) =
      (LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
            TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv ≫
        (LocalCoefficientSystem.pullbackCompIso
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).hom.app
          (signLocalSystem F E R hι) ≫
        (LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (E := E) hι).symm) := by
  -- Both sides pull back the inverse of `o(E) ≅ o(E')`, along `π'` and along `Φ ≫ π = π'`
  -- (`Functor.congr_hom`); the remaining factors are transports.
  rw [thomPairSignLocalSystemIsoOfFiberwise_inv, thomPairPullbackIsoOfFiberwise_inv,
    Functor.congr_hom (congrArg (fun q : (thomPair F E').fst ⟶ TopCat.of B ↦
      LocalCoefficientSystem.pullback (R := R) q.hom) hp.symm)
      (signLocalSystemIsoOfFiberwise R hι hι hφ).inv]
  -- What remains is a comparison of composites of transports `eqToHom`. `rw` and `simp` cannot
  -- reassociate them in place: `Φ` is `thomPairMapOfFiberwise` over `ContinuousMap.id B`, whose
  -- argument `φ` has the expected type only after unfolding `ContinuousMap.id`, so the rewritten
  -- goal is not type-correct at reducible transparency. The general statement `key` is applied
  -- instead.
  have key {a b c d e f g h : LocalCoefficientSystem.{w, w, w} R (thomPair F E').fst}
      (p₁ : a = b) (p₂ : b = c) (p₃ : c = d) (M : d ⟶ e) (p₄ q₄ : e = f) (N : f ⟶ g)
      (Y : g ⟶ h) (q₁ : a = d) :
      eqToHom p₁ ≫ eqToHom p₂ ≫ ((eqToHom p₃ ≫ M) ≫ eqToHom p₄ ≫ N) ≫ Y =
        eqToHom q₁ ≫ M ≫ eqToHom q₄ ≫ N ≫ Y := by
    subst p₁ p₂ p₃ p₄
    simp
  exact key _ _ _ _ _ _ _ _ _

/-- The two ways of reading the pull-back $`\Phi^*u` of a class $`u \in H^n(E, E_0; \pi^*o(E), R)`
as a class with coefficients in $`(\pi \circ \Phi)^*o(E')` agree: through
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` and $`\pi' = \pi \circ \Phi`, or through
$`\Phi^*\pi^*o(E) \cong (\pi \circ \Phi)^*o(E)` and $`o(E) \cong o(E')`. -/
private theorem twistedCohomologyCoefficientMap_thomPairSignLocalSystemIsoOfFiberwise_inv
    (hp : TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩ =
      TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) {n : ℕ}
    (u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R) n) :
    (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (eqToHom (congrArg (fun q : (thomPair F E').fst ⟶ TopCat.of B ↦
          (LocalCoefficientSystem.pullback q.hom).obj (signLocalSystem F E' R hι)) hp.symm)) n
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          (eqToHom (thomPairSignLocalSystem_def (E := E') hι).symm) n
          ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
            (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n
            (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
              (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
              (thomPairSignLocalSystem F E R hι) n u))) =
      (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
            TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) n
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          ((LocalCoefficientSystem.pullbackCompIso
            (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).hom.app
            (signLocalSystem F E R hι)) n
          (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            ((LocalCoefficientSystem.pullback
              (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
              (signLocalSystem F E R hι)) n
            ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
              (eqToHom (thomPairSignLocalSystem_def hι).symm) n u))) := by
  -- The two composite coefficient changes agree
  -- (`eqToHom_comp_thomPairSignLocalSystemIsoOfFiberwise_inv`). They are formed in the coefficient
  -- systems on `(thomPair F E').fst`, so that `twistedCohomologyCoefficientMap_comp` applies.
  have hcl := ConcreteCategory.congr_hom (congrArg (fun η ↦
      (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R) η n)
      (eqToHom_comp_thomPairSignLocalSystemIsoOfFiberwise_inv hι hφ hp))
    (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E R hι) n u)
  have hnat := ConcreteCategory.congr_hom (TopPair.twistedCohomologyMap_naturality R
    (ModuleCat.of R R) (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
    ((LocalCoefficientSystem.pullback
      (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj (signLocalSystem F E R hι))
    (eqToHom (thomPairSignLocalSystem_def hι).symm) n) u
  simp only [TopPair.twistedCohomologyCoefficientMap_comp, ConcreteCategory.comp_apply]
    at hnat hcl
  rw [hnat]
  exact hcl

/-- *Naturality of the homology Thom map with orientation-twisted coefficients.* Let
$`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real vector bundles over {lean}`B` with
model fibre {lean}`F`, whose total-space map is continuous, with map of Thom pairs
$`\Phi : (E', E'_0) \longrightarrow (E, E_0)` and isomorphism $`\psi : o(E) \cong o(E')` of
orientation local systems. For a local system {lean}`L` on {lean}`B` and a class
$`u \in H^n(E, E_0; \pi^*o(E), R)`, let $`u' \in H^n(E', E'_0; \pi'^*o(E'), R)` be its pull-back
along $`\Phi`, read through {name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`. Then for
$`x \in H_m(E', E'_0; \Phi^*\pi^*L)`, $`\psi_*(\pi_*(\Phi_*x \frown u)) = \pi'_*(x \frown u')` in
$`H_p(B; o(E') \otimes L)`, the coefficients of $`x` being read in $`\pi'^*L` through
{name}`TauCeti.thomPairPullbackIsoOfFiberwise` on the right. -/
@[reassoc]
theorem twistedHomologyThomMap_thomPairMapOfFiberwise {n p m : ℕ} (h : n + p = m)
    (u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R) n) :
    (thomPair F E').twistedHomologyCoefficientMap (thomPairPullbackIsoOfFiberwise R hφ L).hom m ≫
      twistedHomologyThomMap F E' R hι L n p m h
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n
          (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (thomPairSignLocalSystem F E R hι) n u)) =
      TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) m ≫
        twistedHomologyThomMap F E R hι L n p m h u ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L) p := by
  -- The projection of `E'` is that of `E` after `Φ`.
  have hp : TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩ =
      TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩ :=
    TopCat.ext fun v ↦ (congrArg TotalSpace.proj
      (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v)).symm
  rw [twistedHomologyThomMap_apply, twistedHomologyThomMap_apply]
  -- Push the cap product of `E` forward along `Φ` and change coefficients along `ψ`. `erw`: the
  -- goal mentions `thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ`, whose argument `φ` has
  -- the expected type `∀ b, E' b ≃L[ℝ] E (ContinuousMap.id B b)` only after unfolding the
  -- coercion of `ContinuousMap.id`, so `rw` cannot abstract its patterns.
  erw [TopPair.twistedPushforwardCap_congr.{w, w} hp,
    ← reassoc_of% TopPair.twistedPushforwardCap_naturality.{w, w}
      (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
      ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso hι).inv) ▷ L) ≫ (α_ _ _ _).hom)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) h
      ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (eqToHom (thomPairSignLocalSystem_def hι).symm) n u),
    twistedPushforwardCap_comp_signLocalSystemIsoOfFiberwise hι hφ L h,
    ← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  -- Compare the classes, then the coefficient changes of the sources: these differ by the
  -- transport along `π ∘ Φ = Φ ≫ π`, an identity.
  rw [twistedCohomologyCoefficientMap_thomPairSignLocalSystemIsoOfFiberwise_inv hι hφ hp u,
    thomPairPullbackIsoOfFiberwise_hom]
  refine congrArg (fun f ↦ (thomPair F E').twistedHomologyCoefficientMap f m ≫ _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))

/-- *Naturality of the homology Thom map of the Thom class with orientation-twisted coefficients.*
For a fibrewise isomorphism $`\varphi b : E'_b \simeq E_b` with continuous total-space map, map of
Thom pairs $`\Phi` and isomorphism $`\psi : o(E) \cong o(E')`, and an orientation {lean}`ω` of the
model fibre {lean}`F` of dimension $`r`, the homology Thom maps $`x \mapsto \pi_*(x \frown U)` of
the twisted Thom classes ({name}`TauCeti.twistedThomClass`) of {lean}`E` and {lean}`E'` satisfy
$`\psi_*(\pi_*(\Phi_*x \frown U)) = \pi'_*(x \frown U')` in $`H_p(B; o(E') \otimes L)` for
$`x \in H_{r+p}(E', E'_0; \Phi^*\pi^*L)`, read in $`\pi'^*L` on the right. -/
@[reassoc]
theorem twistedHomologyThomMap_twistedThomClass_thomPairMapOfFiberwise (ω : Orientation ℝ F ι)
    {p m : ℕ} (h : finrank ℝ F + p = m) :
    (thomPair F E').twistedHomologyCoefficientMap (thomPairPullbackIsoOfFiberwise R hφ L).hom m ≫
      twistedHomologyThomMap F E' R hι L (finrank ℝ F) p m h (twistedThomClass F E' R hι ω) =
      TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) m ≫
        twistedHomologyThomMap F E R hι L (finrank ℝ F) p m h (twistedThomClass F E R hι ω) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L) p := by
  rw [← twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass R hι hφ ω]
  exact twistedHomologyThomMap_thomPairMapOfFiberwise hι hφ L h _

end Fiberwise

end TauCeti
