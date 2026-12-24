/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import TauCeti.CategoryTheory.Monoidal.Mono
public import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Balance of $`\operatorname{Tor}_1`

Mathlib's {name}`CategoryTheory.Tor` (for $`C` and $`n`) derives the tensor product in its second
variable, so $`\operatorname{Tor}(C, 1)(X)(M)` is $`L_1(X \otimes -)(M)`, and
$`\operatorname{Tor}'(C, n)` derives it in its first variable, so $`\operatorname{Tor}'(C, 1)(X)(M)`
is $`L_1(- \otimes M)(X)`. This file proves that the two agree,
$`\operatorname{Tor}_1(X, M) \cong \operatorname{Tor}'_1(X, M)`, when both variables have projective
presentations of length one and tensoring is right exact and keeps the relevant monomorphisms of
projectives.

Let $`S : 0 \longrightarrow Q_1 \longrightarrow Q_0 \longrightarrow X \longrightarrow 0` and
$`T : 0 \longrightarrow P_1 \longrightarrow P_0 \longrightarrow M \longrightarrow 0` be such
presentations. The kernel descriptions of {module}`TauCeti.CategoryTheory.Monoidal.Tor.Basic`
identify $`\operatorname{Tor}_1(X, M)` with the kernel of
$`X \triangleleft (P_1 \longrightarrow P_0)`
({name}`CategoryTheory.ShortComplex.ShortExact.torOneIsoKernel`) and $`\operatorname{Tor}'_1(X, M)`
with the kernel of $`(Q_1 \longrightarrow Q_0) \triangleright M`
({name}`CategoryTheory.ShortComplex.ShortExact.tor'OneIsoKernel`). The snake lemma applied to the
map $`S \otimes P_1 \longrightarrow S \otimes P_0` induced by the first map
$`P_1 \longrightarrow P_0` of $`T`
({forward}`CategoryTheory.ShortComplex.ShortExact.tensorSnakeInput`), whose cokernel is
$`S \otimes M`, gives an exact sequence
$`\ker(Q_0 \triangleleft (P_1 \longrightarrow P_0)) \longrightarrow \ker(X \triangleleft (P_1 \longrightarrow P_0)) \longrightarrow Q_1 \otimes M \longrightarrow Q_0 \otimes M`.
Its first term vanishes when $`Q_0 \triangleleft (P_1 \longrightarrow P_0)` is a monomorphism, which
identifies the two kernels
({forward}`CategoryTheory.ShortComplex.ShortExact.kernelWhiskerLeftIsoKernelWhiskerRight`) and so
gives $`\operatorname{Tor}_1(X, M) \cong \operatorname{Tor}'_1(X, M)`
({forward}`CategoryTheory.ShortComplex.ShortExact.torOneIsoTor'One`).

This applies to all $`X` and $`M` of projective dimension at most one whose chosen projective covers
keep monomorphisms under tensoring, through their chosen projective presentations
({forward}`CategoryTheory.torOneIsoTor'OneOfHasProjectiveDimensionLEOne`), for instance to all
modules over a principal ideal domain, where projective modules are flat.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 2.7.2 and Section 3.1.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [∀ Y : C, PreservesFiniteColimits ((tensoringLeft C).obj Y)]
  [∀ Y : C, PreservesFiniteColimits ((tensoringRight C).obj Y)] {S T : ShortComplex C}

namespace ShortComplex.ShortExact

variable (hS : S.ShortExact) (hT : T.ShortExact)

include hS hT in
/-- The snake diagram of the map from $`S` tensored with {lean}`T.X₁` to $`S` tensored with
{lean}`T.X₂` induced by {lean}`T.f`, for short exact {lean}`S` and {lean}`T`: its rows are the
kernels of {lean}`S.X₁ ◁ T.f`, {lean}`S.X₂ ◁ T.f` and {lean}`S.X₃ ◁ T.f`, the complexes $`S`
tensored with {lean}`T.X₁` and $`S` tensored with {lean}`T.X₂`, and their cokernel $`S` tensored
with {lean}`T.X₃`. -/
@[expose, simps]
def tensorSnakeInput [Mono (S.f ▷ T.X₂)] : SnakeInput C where
  L₀ := ShortComplex.mk
    (kernel.map (S.X₁ ◁ T.f) (S.X₂ ◁ T.f) (S.f ▷ T.X₁) (S.f ▷ T.X₂) (whisker_exchange S.f T.f))
    (kernel.map (S.X₂ ◁ T.f) (S.X₃ ◁ T.f) (S.g ▷ T.X₁) (S.g ▷ T.X₂) (whisker_exchange S.g T.f))
    (by ext; simp [← comp_whiskerRight])
  L₁ := S.map ((tensoringRight C).obj T.X₁)
  L₂ := S.map ((tensoringRight C).obj T.X₂)
  L₃ := S.map ((tensoringRight C).obj T.X₃)
  v₀₁ := { τ₁ := kernel.ι _, τ₂ := kernel.ι _, τ₃ := kernel.ι _ }
  v₁₂ := S.mapNatTrans ((tensoringRight C).map T.f)
  v₂₃ := S.mapNatTrans ((tensoringRight C).map T.g)
  w₀₂ := by ext <;> simp
  w₁₃ := by ext <;> simp [← whiskerLeft_comp]
  h₀ := by
    apply isLimitOfIsLimitπ
    all_goals exact (KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel _)
  h₃ := by
    apply isColimitOfIsColimitπ
    all_goals
      exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (CokernelCofork.mapIsColimit _ hT.gIsCokernel ((tensoringLeft C).obj _))
  L₁_exact := hS.exact.map_of_epi_of_preservesCokernel _ hS.epi_g inferInstance
  epi_L₁_g := by
    have := hS.epi_g
    rw [ShortComplex.map_g]
    infer_instance
  L₂_exact := hS.exact.map_of_epi_of_preservesCokernel _ hS.epi_g inferInstance
  mono_L₂_f := by
    rw [ShortComplex.map_f, Functor.flip_obj_map, curriedTensor_map_app]
    infer_instance

/-- For short exact {lean}`S` and {lean}`T` with {lean}`S.X₂ ◁ T.f` and {lean}`S.f ▷ T.X₂`
monomorphisms, the kernels of {lean}`S.X₃ ◁ T.f` and of {lean}`S.f ▷ T.X₃` agree, through the
connecting map of the snake lemma. -/
def kernelWhiskerLeftIsoKernelWhiskerRight [Mono (S.X₂ ◁ T.f)] [Mono (S.f ▷ T.X₂)] :
    kernel (S.X₃ ◁ T.f) ≅ kernel (S.f ▷ T.X₃) :=
  have : Mono (hS.tensorSnakeInput hT).L₂'.f :=
    (hS.tensorSnakeInput hT).mono_δ (isZero_kernel_of_mono (S.X₂ ◁ T.f))
  (hS.tensorSnakeInput hT).L₂'_exact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- The identification of the kernels of {lean}`S.X₃ ◁ T.f` and of {lean}`S.f ▷ T.X₃` is the
connecting map of the snake lemma. -/
@[reassoc (attr := simp)]
lemma kernelWhiskerLeftIsoKernelWhiskerRight_hom_comp_ι [Mono (S.X₂ ◁ T.f)]
    [Mono (S.f ▷ T.X₂)] :
    (hS.kernelWhiskerLeftIsoKernelWhiskerRight hT).hom ≫ kernel.ι (S.f ▷ T.X₃) =
      (hS.tensorSnakeInput hT).δ :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

variable [HasProjectiveResolutions C] [Projective S.X₁] [Projective S.X₂] [Projective T.X₁]
  [Projective T.X₂]

/-- *Balance of $`\operatorname{Tor}_1`.* For projective presentations
$`0 \longrightarrow Q_1 \longrightarrow Q_0 \longrightarrow X \longrightarrow 0` and
$`0 \longrightarrow P_1 \longrightarrow P_0 \longrightarrow M \longrightarrow 0` such that
$`Q_0 \triangleleft (P_1 \longrightarrow P_0)` and $`(Q_1 \longrightarrow Q_0) \triangleright P_0`
are monomorphisms, $`\operatorname{Tor}_1(X, M)`, derived in $`M`, agrees with
$`\operatorname{Tor}'_1(X, M)`, derived in $`X`. -/
def torOneIsoTor'One [Mono (S.X₂ ◁ T.f)] [Mono (S.f ▷ T.X₂)] :
    ((Tor C 1).obj S.X₃).obj T.X₃ ≅ ((Tor' C 1).obj S.X₃).obj T.X₃ :=
  hT.torOneIsoKernel S.X₃ ≪≫ hS.kernelWhiskerLeftIsoKernelWhiskerRight hT ≪≫
    (hS.tor'OneIsoKernel T.X₃).symm

/-- Under the kernel descriptions of $`\operatorname{Tor}_1(X, M)` and
$`\operatorname{Tor}'_1(X, M)`, the balance isomorphism is the connecting map of the snake lemma. -/
@[reassoc]
lemma torOneIsoTor'One_hom_comp_tor'OneIsoKernel_hom_comp_ι [Mono (S.X₂ ◁ T.f)]
    [Mono (S.f ▷ T.X₂)] :
    (hS.torOneIsoTor'One hT).hom ≫ (hS.tor'OneIsoKernel T.X₃).hom ≫ kernel.ι (S.f ▷ T.X₃) =
      (hT.torOneIsoKernel S.X₃).hom ≫ (hS.tensorSnakeInput hT).δ := by
  simp only [torOneIsoTor'One, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact congrArg _ (hS.kernelWhiskerLeftIsoKernelWhiskerRight_hom_comp_ι hT)

end ShortComplex.ShortExact

/-- *Balance of $`\operatorname{Tor}_1` in projective dimension at most one.* Let {lean}`X` and
{lean}`Y` have projective dimension at most one, with chosen epimorphisms $`P_X \longrightarrow X`
and $`P_Y \longrightarrow Y` from projectives. If $`P_X \otimes -` and $`- \otimes P_Y` preserve
monomorphisms, then $`\operatorname{Tor}_1(X, Y) \cong \operatorname{Tor}'_1(X, Y)`, computed on the
projective presentations
$`0 \longrightarrow \ker \pi \longrightarrow P \longrightarrow X \longrightarrow 0`. -/
def torOneIsoTor'OneOfHasProjectiveDimensionLEOne [EnoughProjectives C] (X Y : C)
    [HasProjectiveDimensionLE X 1] [HasProjectiveDimensionLE Y 1]
    [((tensoringLeft C).obj (Projective.over X)).PreservesMonomorphisms]
    [((tensoringRight C).obj (Projective.over Y)).PreservesMonomorphisms] :
    ((Tor C 1).obj X).obj Y ≅ ((Tor' C 1).obj X).obj Y :=
  (Projective.kernelShortComplex_shortExact X).torOneIsoTor'One
    (Projective.kernelShortComplex_shortExact Y)

/-- The balance isomorphism in projective dimension at most one is
{name (full := CategoryTheory.ShortComplex.ShortExact.torOneIsoTor'One)}`torOneIsoTor'One` for the
projective presentations
$`0 \longrightarrow \ker \pi \longrightarrow P \longrightarrow X \longrightarrow 0` of {lean}`X` and
{lean}`Y`. -/
lemma torOneIsoTor'OneOfHasProjectiveDimensionLEOne_def [EnoughProjectives C] (X Y : C)
    [HasProjectiveDimensionLE X 1] [HasProjectiveDimensionLE Y 1]
    [((tensoringLeft C).obj (Projective.over X)).PreservesMonomorphisms]
    [((tensoringRight C).obj (Projective.over Y)).PreservesMonomorphisms] :
    torOneIsoTor'OneOfHasProjectiveDimensionLEOne X Y =
      (Projective.kernelShortComplex_shortExact X).torOneIsoTor'One
        (Projective.kernelShortComplex_shortExact Y) := by
  rw [torOneIsoTor'OneOfHasProjectiveDimensionLEOne]

end CategoryTheory
