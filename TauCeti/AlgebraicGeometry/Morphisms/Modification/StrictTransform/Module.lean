/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.StrictTransform.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.SupportedKernel.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict transforms of modules along modifications

Let $`f : X \longrightarrow S` and $`\varphi : S' \longrightarrow S` be morphisms of schemes and
$`U \subseteq S` an open, typically a modification witness of $`\varphi`. Put $`Y = X \times_S S'`,
let $`V = X \times_S \varphi^{-1}(U)` be the open over $`U`
({forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransformOpen f φ U`) and
$`j : V \longrightarrow Y` its inclusion. For an $`\mathcal{O}_X`-module $`M`, the _strict
transform_ of $`M` is the quotient of $`N = \operatorname{pr}_X^* M` by its sections vanishing on
$`V`, the kernel of $`N \longrightarrow j_*(N|_V)`
({forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransformModule f φ U M`, built from
{name}`AlgebraicGeometry.Scheme.Modules.supportedQuotient`). For the blowup of $`S` along a closed
subscheme and $`U` its complement, this is the strict transform of Stacks 080D.

For quasi-compact $`j` and quasi-coherent $`M`, the strict transform of $`M` is quasi-coherent. For
$`N = \mathcal{O}_Y`, the kernel cuts out the strict transform of $`f`, the scheme-theoretic closure
of $`V` ({name}`AlgebraicGeometry.Scheme.Modules.mem_range_supportedKernelι_app_iff_mem_ker_ideal`
with {name}`AlgebraicGeometry.Scheme.Hom.strictTransform_def`), whose support is the closure of $`V`
({name}`AlgebraicGeometry.Scheme.Hom.support_strictTransform`). When $`Y \setminus V` is cut out on
a quasi-compact open $`W` by finitely many sections $`a_1, \ldots, a_r` of $`\mathcal{O}_Y`, a
section of $`N` over $`W` dies in the strict transform of $`M` exactly when it is killed by a power
of $`(a_1, \ldots, a_r)`.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransformModule f φ U M`: the strict transform
  of $`M`, with projection
  {forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransformModuleπ f φ U M` from
  $`\operatorname{pr}_X^* M` and factorization
  {forward}`AlgebraicGeometry.Scheme.Hom.strictTransformModuleDesc`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isQuasicoherent_strictTransformModule`: for quasi-compact
  $`j` and quasi-coherent $`M`, the strict transform of $`M` is quasi-coherent.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransformModuleπ_app_eq_zero_iff`: the sections of
  $`\operatorname{pr}_X^* M` dying in the strict transform of $`M` are those vanishing on $`V`.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransformModuleπ_app_eq_zero_iff_mem_primaryComponent`:
  they are the power torsion for an ideal cutting out $`Y \setminus V`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isZero_strictTransformModule_of_isZero_restrict`: if $`M`
  vanishes on $`f^{-1}(U)`, its strict transform is zero.

## References

* [Stacks, Definition 31.34.1 (080D)](https://stacks.math.columbia.edu/tag/080D): the strict
  transform of a module along a blowup, which
  {forward (full := AlgebraicGeometry.Scheme.Hom.strictTransformModule)}`strictTransformModule`
  generalises to modifications.
* [Stacks, Lemma 26.24.1 (01LC)](https://stacks.math.columbia.edu/tag/01LC) and
  [Stacks, Lemma 29.6.3 (01R8)](https://stacks.math.columbia.edu/tag/01R8).
* [Stacks, Lemma 47.9.1 (0A6R)](https://stacks.math.columbia.edu/tag/0A6R).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (φ : S' ⟶ S) (U : S.Opens) (M : X.Modules)

/-- The *strict transform of a module* {lean}`M` on {lean}`X` along
$`\varphi : S' \longrightarrow S` with respect to the open $`U \subseteq S`: the quotient of
$`\operatorname{pr}_X^* M` on $`X \times_S S'` by its sections vanishing on the open
$`X \times_S \varphi^{-1}(U)` lying over {lean}`U`. This generalises the strict transform along a
blowup. -/
@[stacks 080D "generalised from blowups to modifications"]
def strictTransformModule : (pullback f φ).Modules :=
  ((Modules.pullback (pullback.fst f φ)).obj M).supportedQuotient (strictTransformOpen f φ U).ι

/-- The strict transform of {lean}`M` is the supported quotient of $`\operatorname{pr}_X^* M` along
the open over {lean}`U`. -/
theorem strictTransformModule_def :
    strictTransformModule f φ U M =
      ((Modules.pullback (pullback.fst f φ)).obj M).supportedQuotient
        (strictTransformOpen f φ U).ι :=
  (rfl)

/-- The projection of $`\operatorname{pr}_X^* M` onto the strict transform of {lean}`M`. -/
def strictTransformModuleπ :
    (Modules.pullback (pullback.fst f φ)).obj M ⟶ strictTransformModule f φ U M :=
  ((Modules.pullback (pullback.fst f φ)).obj M).supportedQuotientπ (strictTransformOpen f φ U).ι

/-- The projection onto the strict transform of {lean}`M` is the projection onto the supported
quotient of $`\operatorname{pr}_X^* M` along the open over {lean}`U`, transported along
{name}`strictTransformModule_def`. -/
theorem strictTransformModuleπ_def :
    strictTransformModuleπ f φ U M =
      ((Modules.pullback (pullback.fst f φ)).obj M).supportedQuotientπ
        (strictTransformOpen f φ U).ι ≫ eqToHom (strictTransformModule_def f φ U M).symm :=
  (rfl)

instance epi_strictTransformModuleπ :
    Epi (strictTransformModuleπ f φ U M) :=
  inferInstanceAs (Epi (Modules.supportedQuotientπ _ _))

/-- The sections of $`\operatorname{pr}_X^* M` vanishing on the open over {lean}`U` die in the
strict transform of {lean}`M`. -/
@[reassoc (attr := simp)]
theorem supportedKernelι_comp_strictTransformModuleπ :
    ((Modules.pullback (pullback.fst f φ)).obj M).supportedKernelι (strictTransformOpen f φ U).ι ≫
      strictTransformModuleπ f φ U M = 0 :=
  Modules.supportedKernelι_comp_supportedQuotientπ _ _

/-- A morphism out of $`\operatorname{pr}_X^* M` killing the sections that vanish on the open over
{lean}`U` factors through the strict transform of {lean}`M`. -/
def strictTransformModuleDesc {P : (pullback f φ).Modules}
    (g : (Modules.pullback (pullback.fst f φ)).obj M ⟶ P)
    (hg : ((Modules.pullback (pullback.fst f φ)).obj M).supportedKernelι
      (strictTransformOpen f φ U).ι ≫ g = 0) :
    strictTransformModule f φ U M ⟶ P :=
  Modules.supportedQuotientDesc _ _ g hg

/-- The factorization through the strict transform of {lean}`M` recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem strictTransformModuleπ_desc {P : (pullback f φ).Modules}
    (g : (Modules.pullback (pullback.fst f φ)).obj M ⟶ P)
    (hg : ((Modules.pullback (pullback.fst f φ)).obj M).supportedKernelι
      (strictTransformOpen f φ U).ι ≫ g = 0) :
    strictTransformModuleπ f φ U M ≫ strictTransformModuleDesc f φ U M g hg = g :=
  Modules.supportedQuotientπ_desc _ _ g hg

/-- *The strict transform of a quasi-coherent module is quasi-coherent* when the inclusion of
the open over {lean}`U` is quasi-compact. -/
instance isQuasicoherent_strictTransformModule [M.IsQuasicoherent]
    [QuasiCompact (strictTransformOpen f φ U).ι] :
    (strictTransformModule f φ U M).IsQuasicoherent :=
  Modules.isQuasicoherent_supportedQuotient _ _

/-- *The sections dying in the strict transform.* Over an open {lean}`W` of $`Y = X \times_S S'`, a
section of $`\operatorname{pr}_X^* M` maps to zero in the strict transform of {lean}`M` exactly when
it vanishes on the open over {lean}`U`, that is, comes from the supported kernel. -/
theorem strictTransformModuleπ_app_eq_zero_iff {W : (pullback f φ).Opens}
    (s : Γ((Modules.pullback (pullback.fst f φ)).obj M, W)) :
    (strictTransformModuleπ f φ U M).app W s = 0 ↔
      s ∈ Set.range ((((Modules.pullback (pullback.fst f φ)).obj M).supportedKernelι
        (strictTransformOpen f φ U).ι).app W) :=
  Modules.supportedQuotientπ_app_eq_zero_iff _ _ s

/-- *The kernel of the strict transform of {lean}`M` is power torsion.* Let {lean}`W` be a
quasi-compact open of $`Y = X \times_S S'` and {lean}`G` a finite set of sections of
$`\mathcal{O}_Y` over {lean}`W` whose basic opens cover exactly the part of {lean}`W` over
{lean}`U`. For quasi-coherent {lean}`M`, a section of $`\operatorname{pr}_X^* M` over {lean}`W` dies
in the strict transform of {lean}`M` exactly when it is killed by a power of the ideal generated by
{lean}`G`. -/
theorem strictTransformModuleπ_app_eq_zero_iff_mem_primaryComponent [M.IsQuasicoherent]
    {W : (pullback f φ).Opens} (hW : IsCompact (SetLike.coe W))
    (G : Finset ((pullback f φ).presheaf.obj (.op W)))
    (hG : W ⊓ strictTransformOpen f φ U = ⨆ g : G, (pullback f φ).basicOpen g.val)
    (s : Γ((Modules.pullback (pullback.fst f φ)).obj M, W)) :
    (strictTransformModuleπ f φ U M).app W s = 0 ↔
      s ∈ (Ideal.span (G : Set ((pullback f φ).presheaf.obj (.op W)))).primaryComponent
        Γ((Modules.pullback (pullback.fst f φ)).obj M, W) := by
  rw [strictTransformModuleπ_app_eq_zero_iff]
  exact Modules.mem_range_supportedKernelι_app_iff_mem_primaryComponent_of_inf_eq _ _ hW G
    (by rwa [Scheme.Opens.opensRange_ι]) s

/-- *The strict transform only sees {lean}`M` over $`f^{-1}(U)`.* If {lean}`M` restricts to zero on
$`f^{-1}(U)`, the strict transform of {lean}`M` is zero: the open $`V` over {lean}`U` maps into
$`f^{-1}(U)`, so $`\operatorname{pr}_X^* M` vanishes on $`V`. -/
theorem isZero_strictTransformModule_of_isZero_restrict (h : IsZero (M.restrict (f ⁻¹ᵁ U).ι)) :
    IsZero (strictTransformModule f φ U M) := by
  rw [strictTransformModule_def]
  refine Modules.isZero_supportedQuotient_of_isZero_restrict _ _ ?_
  refine (Modules.isZero_pullback_of_isZero_restrict M h _ ?_).of_iso
    (((Modules.restrictFunctorIsoPullback _).app _) ≪≫
      (Modules.pullbackComp (strictTransformOpen f φ U).ι (pullback.fst f φ)).app M)
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact (mem_strictTransformOpen f φ U).1 x.property

end AlgebraicGeometry.Scheme.Hom
