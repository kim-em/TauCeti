/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GorensteinProjective.Transpose
public import TauCeti.Algebra.Homology.Ext.Syzygy
public import TauCeti.Algebra.Module.AuslanderReiten.Equivalence
public import TauCeti.Algebra.Module.AuslanderReiten.RightTorsionfree
public import TauCeti.CategoryTheory.Exact.Stable.Ext
public import TauCeti.RingTheory.IwanagaGorenstein
public import TauCeti.Algebra.Homology.TotallyAcyclic.FGModuleCat
import scripts.DocRoles

set_option doc.verso true

/-!
# Gorenstein-projective modules over Iwanaga–Gorenstein rings

Over an Iwanaga–Gorenstein ring $`A`, a finitely generated module $`M` is Gorenstein-projective
exactly when $`\operatorname{Ext}^i(M, A) = 0` for all $`i > 0`. Gorenstein-projective modules
always have this property; the content is the converse, which goes through Auslander–Bridger theory.

* *Auslander–Bridger, Proposition (3.8)*: $`M` is totally reflexive exactly when
  $`\operatorname{Ext}^{>0}(M, A) = 0` and $`\operatorname{Ext}^{>0}(\operatorname{Tr} M, A) = 0`
  ({name}`TauCeti.isTotallyReflexive_iff_ext_eq_zero_and_ext_transpose_eq_zero`).
* If $`\operatorname{Ext}^{>0}(M, A) = 0`, then the transpose $`\operatorname{Tr} M` is
  $`k`-torsionfree for every $`k`: its own transpose $`\operatorname{Tr} \operatorname{Tr} M` is
  stably isomorphic to $`M` ({name}`TauCeti.stableTransposeEquivalence`), and
  $`\operatorname{Ext}^{>0}(-, A)` is invariant under stable isomorphism
  ({name}`TauCeti.ext_eq_zero_of_projectiveStableFunctor_iso`).
* So $`\operatorname{Tr} M` is a $`k`-th syzygy for every $`k`
  ({name}`TauCeti.FiniteProjectivePresentation.isSyzygy_of_ext_rightTranspose_eq_zero`). Taking $`k`
  to be a bound $`d` on the injective dimension of the right module $`A`, a $`d`-th syzygy has no
  higher extensions by $`A`
  ({name}`CategoryTheory.ObjectProperty.IsSyzygy.ext_eq_zero_of_hasInjectiveDimensionLE`). Hence
  $`\operatorname{Ext}^{>0}(\operatorname{Tr} M, A) = 0`, $`M` is totally reflexive, and so
  Gorenstein-projective ({name}`TauCeti.IsTotallyReflexive.isGorensteinProjective`).

## Main results

* {forward}`TauCeti.isGorensteinProjective_iff_ext_eq_zero`: over an Iwanaga–Gorenstein ring, the
  Gorenstein-projective modules are the finitely generated modules $`M` with
  $`\operatorname{Ext}^{>0}(M, A) = 0`.
* {forward}`FGModuleCat.isGorensteinProjective_of_isSyzygy`: over an Iwanaga–Gorenstein ring with
  $`\operatorname{injdim}(A) \le d`, a $`d`-th syzygy of finitely generated modules is a
  Gorenstein-projective object of $`\operatorname{FGModuleCat}(A)`.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969),
  Proposition (3.8) and Theorem (2.17).
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace TauCeti

variable {A : Type u} [Ring A]

/-- *Over an Iwanaga–Gorenstein ring, $`\bot A` consists of Gorenstein-projective modules*: a
finitely generated module {lean}`M` with $`\operatorname{Ext}^{n+1}(M, A) = 0` for all $`n` is
Gorenstein-projective. -/
theorem isGorensteinProjective_of_ext_eq_zero [IsIwanagaGorenstein A] (M : ModuleCat.{u} A)
    [Module.Finite A M] (hM : ∀ (n : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (n + 1)), e = 0) :
    IsGorensteinProjective A M := by
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  -- The Auslander–Bridger stable duality, with chosen presentations.
  let PP : ∀ X : FinitelyPresentedStableModule.{u, u} A, FiniteProjectivePresentation X.obj.as :=
    fun X ↦ letI := X.property; FiniteProjectivePresentation.ofFinitePresentation
  let QQ : ∀ X : FinitelyPresentedStableModule.{u, u} Aᵐᵒᵖ,
      FiniteProjectivePresentation X.obj.as :=
    fun X ↦ letI := X.property; FiniteProjectivePresentation.ofFinitePresentation
  let M' : FinitelyPresentedStableModule.{u, u} A :=
    ⟨(ExactStructure.abelian (ModuleCat A)).projectiveStableFunctor.obj M, this⟩
  let P : FiniteProjectivePresentation M := PP M'
  let N := ((stableTransposeFunctor PP).obj M').unop
  have hN : N.obj.as = ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose P.p) := by
    simp only [N, stableTransposeFunctor_obj, Opposite.unop_op,
      FiniteProjectivePresentation.stableTransposeObj_obj]
    -- The quotient functor to the stable category is the identity on underlying objects.
    rfl
  let Q : FiniteProjectivePresentation N.obj.as := QQ N
  -- `M` is stably isomorphic to the double transpose `Tr Tr M`, the right transpose of `Q`.
  have e : (ExactStructure.abelian (ModuleCat A)).projectiveStableFunctor.obj M ≅
      (ExactStructure.abelian (ModuleCat A)).projectiveStableFunctor.obj Q.rightTranspose := by
    have e₀ := (ObjectProperty.ι _).mapIso ((stableTransposeUnitIso PP QQ).app M')
    dsimp only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj] at e₀
    exact e₀ ≪≫ eqToIso (congrArg ObjectProperty.FullSubcategory.obj
      (stableTransposeInverse_obj.{u, u} PP QQ ((stableTransposeFunctor PP).obj M')))
  have hTT : ∀ (n : ℕ) (x : Ext.{u} Q.rightTranspose (ModuleCat.of A A) (n + 1)), x = 0 :=
    fun n ↦ ext_eq_zero_of_projectiveStableFunctor_iso e.symm (hM n)
  -- So `Tr M` is a `d`-th syzygy of right modules, hence has no higher extensions by `A`.
  obtain ⟨d, hd⟩ := IsIwanagaGorenstein.exists_hasInjectiveDimensionLE_op (A := A)
  have hsyz := Q.isSyzygy_of_ext_rightTranspose_eq_zero d fun i hi _ ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by lia⟩
    exact hTT n
  have hT : ∀ (n : ℕ) (x : Ext.{u} N.obj.as (ModuleCat.of Aᵐᵒᵖ A) (n + 1)), x = 0 :=
    fun n ↦ hsyz.ext_eq_zero_of_hasInjectiveDimensionLE
      (fun X hX ↦ (IsProjective.iff_projective (R := Aᵐᵒᵖ) X).1 hX.2) (ModuleCat.of Aᵐᵒᵖ A) n
  rw [hN] at hT
  exact (isTotallyReflexive_of_ext_transpose_eq_zero P hM hT).isGorensteinProjective

/-- *Over an Iwanaga–Gorenstein ring, the Gorenstein-projective modules are $`\bot A`*: a module is
Gorenstein-projective exactly when it is finitely generated with
$`\operatorname{Ext}^{n+1}(M, A) = 0` for all $`n`. -/
theorem isGorensteinProjective_iff_ext_eq_zero [IsIwanagaGorenstein A] (M : ModuleCat.{u} A) :
    IsGorensteinProjective A M ↔
      Module.Finite A M ∧ ∀ (n : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (n + 1)), e = 0 :=
  ⟨fun hM ↦ ⟨hM.finite, fun _ e ↦ hM.ext_eq_zero _ e⟩, fun ⟨_, hM⟩ ↦
    isGorensteinProjective_of_ext_eq_zero M hM⟩

/-- *Syzygies over an Iwanaga–Gorenstein ring are Gorenstein-projective*: if {lean}`A` has injective
dimension at most {lean}`d` as a left module, every {lean}`d`-th syzygy of finitely generated
modules is a Gorenstein-projective object of {lean}`FGModuleCat A`. -/
theorem _root_.FGModuleCat.isGorensteinProjective_of_isSyzygy [IsIwanagaGorenstein A] {d : ℕ}
    [HasInjectiveDimensionLE (ModuleCat.of A A) d] {M : FGModuleCat.{u} A}
    (hM : (isProjective (FGModuleCat.{u} A)).IsSyzygy d M) :
    isGorensteinProjective (FGModuleCat.{u} A) M := by
  -- Among all modules `M` is still a `d`-th syzygy, so it has no higher extensions by `A`.
  let F := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  have hM' : (isProjective (ModuleCat.{u} A)).IsSyzygy d (F.obj M) :=
    hM.map F (fun S hS ↦ hS.map_of_exact F) fun Q (_ : Projective Q) ↦
      -- Instance search does not see the carrier of `Q` through `forget₂`.
      @ModuleCat.projective_of_categoryTheory_projective A _ (F.obj Q)
        (FGModuleCat.moduleProjective_of_projective Q)
  have : Module.Finite A (F.obj M) := inferInstanceAs (Module.Finite A M)
  exact (FGModuleCat.isGorensteinProjective_iff M).2
    ((isGorensteinProjective_iff_ext_eq_zero (F.obj M)).2 ⟨inferInstance, fun n e ↦
      hM'.ext_eq_zero_of_hasInjectiveDimensionLE (fun _ h ↦ h) (ModuleCat.of A A) n e⟩)

end TauCeti
