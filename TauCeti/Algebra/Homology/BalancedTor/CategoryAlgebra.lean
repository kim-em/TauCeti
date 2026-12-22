/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Linear
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.CategoryAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Tor over the category algebra of a category with finitely many objects

Let $`C` be an essentially small preadditive category with finitely many objects, linear over a
commutative ring $`R`, and let $`\Lambda = \operatorname{CategoryAlgebra}(C)` be its category
algebra, an $`R`-algebra. By Mitchell's theorem, left $`\Lambda`-modules $`N` are left $`C`-modules
$`x \mapsto e_x N` ({name}`TauCeti.CategoryAlgebra.moduleCatEquivModCat`) and right
$`\Lambda`-modules $`M` are right $`C`-modules $`x \mapsto M e_x`
({name}`TauCeti.CategoryAlgebra.moduleCatMulOppositeEquivModCatOp`), where
$`e_x = \operatorname{single}(x, x, \mathbb{1}_x)`. These equivalences carry the coend tensor
product over $`C` to the balanced tensor product over $`\Lambda`
({name}`TauCeti.CategoryAlgebra.functorForgetIso`). Deriving both in the left module shows that they
also carry $`\operatorname{Tor}` over $`C` to $`\operatorname{Tor}` over $`\Lambda`: forgetting the
$`R`-module structure,

  $`\operatorname{Tor}_n^{\Lambda}(M, N) \cong \operatorname{Tor}_n^C(x \mapsto M e_x, x \mapsto e_x N)`,

naturally in both modules ({forward}`TauCeti.CategoryAlgebra.balancedTorForgetIso`). As a
consequence, there exist equivalences
$`\operatorname{ModCat}(C) \simeq \operatorname{ModuleCat}(\Lambda)` and
$`\operatorname{ModCat}(C^{\mathrm{op}}) \simeq \operatorname{ModuleCat}(\Lambda^{\mathrm{mop}})`,
fixed for all degrees, under which {name (full := TauCeti.ModCat.tor)}`ModCat.tor` in degree $`n`
matches $`\operatorname{BalancedTor}(R, \Lambda, n)` valued in abelian groups
({forward}`TauCeti.exists_torCategoryAlgebraIso`); the proof takes the inverses of Mitchell's
equivalences, $`F \mapsto \bigoplus_x F(x)`. Since the comparison of tensor products is $`R`-linear,
so is the comparison of $`\operatorname{Tor}`: as $`R`-modules,
$`\operatorname{Tor}_n^{\Lambda}(M, N)` is the $`R`-linear
{name (full := TauCeti.ModCat.linearTor)}`ModCat.linearTor` in degree $`n` over $`C`
({forward}`TauCeti.CategoryAlgebra.balancedTorLinearIso` and
{forward}`TauCeti.exists_linearTorCategoryAlgebraIso`). Homological statements about modules over
$`C` therefore transfer to modules over the ring $`\Lambda`, and conversely.

## Main definitions and results

* {forward}`TauCeti.CategoryAlgebra.balancedTorForgetIso` for $`R`, $`C` and $`n`: the comparison of
  $`\operatorname{BalancedTor}(R, \Lambda, n)`, valued in abelian groups, with
  {name (full := TauCeti.ModCat.tor)}`ModCat.tor` in degree $`n` over $`C`.
* {forward}`TauCeti.exists_torCategoryAlgebraIso`: there exist equivalences
  $`\operatorname{ModCat}(C) \simeq \operatorname{ModuleCat}(\Lambda)` and
  $`\operatorname{ModCat}(C^{\mathrm{op}}) \simeq \operatorname{ModuleCat}(\Lambda^{\mathrm{mop}})`,
  fixed for all degrees, under which $`\operatorname{Tor}` over $`C` matches $`\operatorname{Tor}`
  over $`\Lambda` in every degree. The explicit statement about Mitchell's equivalences is
  {forward}`TauCeti.CategoryAlgebra.balancedTorForgetIso`.
* {forward}`TauCeti.CategoryAlgebra.balancedTorLinearIso` for $`R`, $`C` and $`n`: the comparison of
  the $`R`-modules $`\operatorname{BalancedTor}(R, \Lambda, n)` with
  {name (full := TauCeti.ModCat.linearTor)}`ModCat.linearTor` in degree $`n` over $`C`.
* {forward}`TauCeti.exists_linearTorCategoryAlgebraIso`: the same existence statement for the
  $`R`-linear $`\operatorname{Tor}` over $`C` and $`\operatorname{Tor}` over $`\Lambda` as
  $`R`-modules.

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), 1–161, §7: Theorem 7.1, pp. 33–36
  (modules over the ring $`[C]` of a small preadditive category are modules over $`C`, equivalently
  so when $`C` has finitely many objects), and p. 37, formula (1)
  ($`\operatorname{Tor}^{[C]}_n(S(F), S\cdot(G)) \cong \operatorname{Tor}^C_n(F, G)`, obtained from
  the comparison of tensor products and the exactness of $`S^*`, which therefore preserves
  projective resolutions; stated there for covariant functors); §11, pp. 50–52 (the same
  constructions for a category linear over a commutative ring).
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace TauCeti

variable (R : Type*) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Finite C]
  [Linear R C] [EssentiallySmall.{w} C]

namespace CategoryAlgebra

/-- *$`\operatorname{Tor}` over the category algebra is $`\operatorname{Tor}` over the category.*
Forgetting the {lean}`R`-module structure on $`\operatorname{Tor}_n^{\Lambda}(M, N)` over the
category algebra $`\Lambda` of {lean}`C` recovers {name}`ModCat.tor` in degree $`n` over {lean}`C`
at the right {lean}`C`-module $`x \mapsto M e_x` and the left {lean}`C`-module $`x \mapsto e_x N`,
naturally in both modules. -/
def balancedTorForgetIso (n : ℕ) :
    BalancedTor.{w} R (CategoryAlgebra C) n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
      (moduleCatMulOppositeEquivModCatOp.{w} C).functor ⋙ ModCat.tor (C := C) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{w} C).functor :=
  balancedTorForgetIsoOfFunctorForgetIso R _ (functorForgetIso R C) n

/-- The component of {name}`balancedTorForgetIso` at a right module {lean}`M` compares the left
derived functors through
{name (full := CategoryTheory.Functor.leftDerivedCompIso)}`leftDerivedCompIso` for the forgetful
functor and {name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso` for
the equivalence {name}`moduleCatEquivModCat`. -/
@[simp]
theorem balancedTorForgetIso_hom_app (n : ℕ) (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ) :
    (balancedTorForgetIso R C n).hom.app M =
      (((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M).leftDerivedCompIso _
          ((moduleCatEquivModCat.{w} C).functor ⋙
            ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M))
          ((functorForgetIso R C).app M) n).hom ≫
        (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).inv :=
  balancedTorForgetIsoOfFunctorForgetIso_hom_app (functorForgetIso R C) n M

/-- *$`\operatorname{Tor}` over the category algebra is {lean}`R`-linear $`\operatorname{Tor}` over
the category.* The {lean}`R`-module $`\operatorname{Tor}_n^{\Lambda}(M, N)` over the category
algebra $`\Lambda` of {lean}`C` is {lean}`ModCat.linearTor (C := C) R n` over {lean}`C` at the right
{lean}`C`-module $`x \mapsto M e_x` and the left {lean}`C`-module $`x \mapsto e_x N`, as
{lean}`R`-modules and naturally in both modules. -/
def balancedTorLinearIso (n : ℕ) :
    BalancedTor.{w} R (CategoryAlgebra C) n ≅
      (moduleCatMulOppositeEquivModCatOp.{w} C).functor ⋙ ModCat.linearTor R n ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{w} C).functor :=
  balancedTorLinearIsoOfFunctorLinearIso R _ (functorLinearIso R C) n

end CategoryAlgebra

/-- *$`\operatorname{Tor}` over {lean}`C` is $`\operatorname{Tor}` over the category algebra.* For a
preadditive category {lean}`C` with finitely many objects, there exist equivalences
$`E_1 \colon \operatorname{ModCat}(C) \simeq \operatorname{ModuleCat}(\Lambda)` and
$`E_2 \colon \operatorname{ModCat}(C^{\mathrm{op}}) \simeq \operatorname{ModuleCat}(\Lambda^{\mathrm{mop}})`,
where $`\Lambda = \operatorname{CategoryAlgebra}(C)`, fixed for all degrees, under which
{name}`ModCat.tor` in degree $`n` over {lean}`C` matches
$`\operatorname{BalancedTor}(R, \Lambda, n)`, formed over {lean}`R` and valued in abelian groups, in
every degree $`n`. The witnesses are the inverses of Mitchell's equivalences,
$`F \mapsto \bigoplus_x F(x)`; see {name}`CategoryAlgebra.balancedTorForgetIso` for the explicit
natural isomorphism. -/
theorem exists_torCategoryAlgebraIso :
    ∃ (E₁ : ModCat.{w} C ≌ ModuleCat.{w} (CategoryAlgebra C))
      (E₂ : ModCat.{w} Cᵒᵖ ≌ ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ), ∀ n : ℕ,
        Nonempty ((ModCat.tor (C := C) n : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}) ≅
          E₂.functor ⋙
            (BalancedTor.{w} R (CategoryAlgebra C) n ⋙
              (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})) ⋙
            (Functor.whiskeringLeft _ _ _).obj E₁.functor) := by
  let e₁ := CategoryAlgebra.moduleCatEquivModCat.{w} C
  let e₂ := CategoryAlgebra.moduleCatMulOppositeEquivModCatOp.{w} C
  refine ⟨e₁.symm, e₂.symm, fun n ↦ ⟨?_⟩⟩
  -- Conjugate `balancedTorForgetIso` by the counit of `e₂` and by the unit of the equivalence
  -- `e₁.symm.congrLeft`, which precomposes functors on `ModCat C` with `e₁.functor`.
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight e₂.counitIso.symm (ModCat.tor n) ≪≫
    Functor.isoWhiskerLeft e₂.inverse
      (Functor.isoWhiskerLeft e₂.functor
          ((Functor.rightUnitor (ModCat.tor n)).symm ≪≫
            Functor.isoWhiskerLeft (ModCat.tor n) e₁.symm.congrLeft.unitIso) ≪≫
        Functor.isoWhiskerRight (CategoryAlgebra.balancedTorForgetIso R C n).symm
          ((Functor.whiskeringLeft _ _ _).obj e₁.inverse))

/-- *{lean}`R`-linear $`\operatorname{Tor}` over {lean}`C` is $`\operatorname{Tor}` over the
category algebra.* For an {lean}`R`-linear preadditive category {lean}`C` with finitely many
objects, there exist equivalences
$`E_1 \colon \operatorname{ModCat}(C) \simeq \operatorname{ModuleCat}(\Lambda)` and
$`E_2 \colon \operatorname{ModCat}(C^{\mathrm{op}}) \simeq \operatorname{ModuleCat}(\Lambda^{\mathrm{mop}})`,
where $`\Lambda = \operatorname{CategoryAlgebra}(C)`, fixed for all degrees, under which
{name (full := TauCeti.ModCat.linearTor)}`ModCat.linearTor` over {lean}`C` matches
$`\operatorname{BalancedTor}(R, \Lambda, n)` as {lean}`R`-modules, in every degree $`n`. The
witnesses are the inverses of Mitchell's equivalences; see
{name}`CategoryAlgebra.balancedTorLinearIso` for the explicit natural isomorphism. -/
theorem exists_linearTorCategoryAlgebraIso :
    ∃ (E₁ : ModCat.{w} C ≌ ModuleCat.{w} (CategoryAlgebra C))
      (E₂ : ModCat.{w} Cᵒᵖ ≌ ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ), ∀ n : ℕ,
        Nonempty ((ModCat.linearTor (C := C) R n :
            ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R) ≅
          E₂.functor ⋙ BalancedTor.{w} R (CategoryAlgebra C) n ⋙
            (Functor.whiskeringLeft _ _ _).obj E₁.functor) := by
  let e₁ := CategoryAlgebra.moduleCatEquivModCat.{w} C
  let e₂ := CategoryAlgebra.moduleCatMulOppositeEquivModCatOp.{w} C
  refine ⟨e₁.symm, e₂.symm, fun n ↦ ⟨?_⟩⟩
  -- Conjugate `balancedTorLinearIso` by the counit of `e₂` and by the unit of the equivalence
  -- `e₁.symm.congrLeft`, which precomposes functors on `ModCat C` with `e₁.functor`.
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight e₂.counitIso.symm (ModCat.linearTor R n) ≪≫
    Functor.isoWhiskerLeft e₂.inverse
      (Functor.isoWhiskerLeft e₂.functor
          ((Functor.rightUnitor (ModCat.linearTor R n)).symm ≪≫
            Functor.isoWhiskerLeft (ModCat.linearTor R n) e₁.symm.congrLeft.unitIso) ≪≫
        Functor.isoWhiskerRight (CategoryAlgebra.balancedTorLinearIso R C n).symm
          ((Functor.whiskeringLeft _ _ _).obj e₁.inverse))

end TauCeti
