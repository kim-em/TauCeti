/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# The equalizer of two natural maps between corepresentable functors

For two natural maps $`u v : F \longrightarrow G` of functors
$`C \rightsquigarrow \operatorname{Type}_w`, the subfunctor
{name (full := CategoryTheory.Subfunctor.equalizer)}`Subfunctor.equalizer` of
$`\top.\iota \gg u` and $`\top.\iota \gg v` of $`F` consists of the elements $`x \in F(A)` with
$`u_A(x) = v_A(x)`. Suppose that $`F` is corepresented by $`X` and $`G` by $`Y`. The maps $`u` and
$`v` then correspond to two morphisms $`p q : Y \longrightarrow X`, and a colimit cofork of $`p` and
$`q` corepresents this subfunctor. The coequalizer of $`p` and $`q` is the special case of the
coequalizer cofork.

## Main results

* {forward}`CategoryTheory.Subfunctor.mem_equalizer_top_iff`: the elements of the equalizer
  subfunctor.
* {forward}`CategoryTheory.Functor.CorepresentableBy.equalizerOfIsColimit`: if $`p` and $`q`
  classify $`u` and $`v` through the universal element of $`F`, then a colimit cofork of $`p` and
  $`q` corepresents the equalizer subfunctor of $`u` and $`v`. The lemmas
  {forward (full := CategoryTheory.Functor.CorepresentableBy.equalizerOfIsColimit_homEquiv_coe)}`equalizerOfIsColimit_homEquiv_coe`
  and
  {forward (full := CategoryTheory.Functor.CorepresentableBy.π_comp_equalizerOfIsColimit_homEquiv_symm)}`π_comp_equalizerOfIsColimit_homEquiv_symm`
  describe the bijection and its inverse.
* {forward}`CategoryTheory.Functor.CorepresentableBy.equalizer`: the corollary for the coequalizer
  of $`p` and $`q`, with the lemmas
  {forward (full := CategoryTheory.Functor.CorepresentableBy.equalizer_homEquiv_coe)}`equalizer_homEquiv_coe`
  and
  {forward (full := CategoryTheory.Functor.CorepresentableBy.π_comp_equalizer_homEquiv_symm)}`π_comp_equalizer_homEquiv_symm`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe t

namespace CategoryTheory

namespace Subfunctor

variable {C : Type*} [Category* C] {F G : C ⥤ Type t} {u v : F ⟶ G}

/-- An element of {lean}`F` lies in the equalizer subfunctor of {lean}`u` and {lean}`v` if and only
if {lean}`u` and {lean}`v` agree on it. -/
@[simp]
theorem mem_equalizer_top_iff {A : C} (x : F.obj A) :
    x ∈ (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u) ((⊤ : Subfunctor F).ι ≫ v)).obj A ↔
      u.app A x = v.app A x := by
  simpa using mem_equalizer_iff ((⊤ : Subfunctor F).ι ≫ u)
    ((⊤ : Subfunctor F).ι ≫ v) ⟨x, trivial⟩

end Subfunctor

namespace Functor.CorepresentableBy

variable {C : Type*} [Category* C] {F G : C ⥤ Type t} {X Y : C}
  (e : F.CorepresentableBy X) (e' : G.CorepresentableBy Y) {u v : F ⟶ G} {p q : Y ⟶ X}
  (hp : e'.homEquiv p = u.app X (e.homEquiv (𝟙 X)))
  (hq : e'.homEquiv q = v.app X (e.homEquiv (𝟙 X)))
  {c : Cofork p q} (hc : IsColimit c)

/-- Let {lean}`F` be corepresented by {lean}`X` and {lean}`G` by {lean}`Y`, and let
$`p q : Y \longrightarrow X` classify $`u v : F \longrightarrow G` at the universal element of
{lean}`F`. Then a colimit cofork of {lean}`p` and {lean}`q` corepresents the subfunctor of {lean}`F`
where {lean}`u` and {lean}`v` agree. -/
def equalizerOfIsColimit :
    (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).toFunctor.CorepresentableBy c.pt where
  homEquiv {A} := (Cofork.IsColimit.homIso hc A).trans
    (Equiv.subtypeEquiv e.homEquiv fun k => by
      refine Iff.trans ?_ (Subfunctor.mem_equalizer_top_iff (u := u) (v := v) _).symm
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [← homEquiv_comp_eq_app e e' hp, ← homEquiv_comp_eq_app e e' hq, hk]
      · apply e'.homEquiv.injective
        rw [homEquiv_comp_eq_app e e' hp, homEquiv_comp_eq_app e e' hq]
        exact hk)
  -- The equalizer subfunctor maps by the map of `F`, and Lean unfolds this and the bijection
  -- `Cofork.IsColimit.homIso` definitionally.
  homEquiv_comp {A B} g f := by
    apply Subtype.ext
    exact (congrArg e.homEquiv (Category.assoc _ _ _).symm).trans (e.homEquiv_comp g (c.π ≫ f))

/-- The element of {lean}`F` that a morphism {lean}`f` out of the point of the cofork classifies is
the element that {lean}`f` composed with the cofork map classifies under the corepresentation of
{lean}`F`. -/
@[simp]
theorem equalizerOfIsColimit_homEquiv_coe {A : C} (f : c.pt ⟶ A) :
    Subtype.val (DFunLike.coe (F := (c.pt ⟶ A) ≃ (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).obj A) (equalizerOfIsColimit e e' hp hq hc).homEquiv f) =
      e.homEquiv (c.π ≫ f) := by
  simp [equalizerOfIsColimit]

/-- The inverse of the bijection of {name}`equalizerOfIsColimit` sends an element {lean}`x` of the
equalizer subfunctor to the morphism that classifies the underlying element of {lean}`F` and that
factors through the cofork map. -/
@[reassoc (attr := simp)]
theorem π_comp_equalizerOfIsColimit_homEquiv_symm {A : C}
    (x : (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u) ((⊤ : Subfunctor F).ι ≫ v)).obj A) :
    c.π ≫ DFunLike.coe (F := (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).obj A ≃ (c.pt ⟶ A))
      (equalizerOfIsColimit e e' hp hq hc).homEquiv.symm x = e.homEquiv.symm x.val := by
  apply e.homEquiv.injective
  rw [Equiv.apply_symm_apply, ← equalizerOfIsColimit_homEquiv_coe e e' hp hq hc,
    Equiv.apply_symm_apply]

/-- Let {lean}`F` be corepresented by {lean}`X` and {lean}`G` by {lean}`Y`, and let
$`p q : Y \longrightarrow X` classify $`u v : F \longrightarrow G` at the universal element of
{lean}`F`. If {lean}`p` and {lean}`q` have a coequalizer, then it corepresents the subfunctor of
{lean}`F` where {lean}`u` and {lean}`v` agree. -/
noncomputable def equalizer [HasCoequalizer p q] :
    (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).toFunctor.CorepresentableBy (Limits.coequalizer p q) :=
  equalizerOfIsColimit e e' hp hq
    (c := Cofork.ofπ (Limits.coequalizer.π p q) (Limits.coequalizer.condition p q))
    (coequalizerIsCoequalizer p q)

/-- The element of {lean}`F` that a morphism {lean}`f` out of the coequalizer classifies is the
element that {lean}`f` composed with the coequalizer map classifies under the corepresentation of
{lean}`F`. -/
@[simp]
theorem equalizer_homEquiv_coe [HasCoequalizer p q] {A : C} (f : Limits.coequalizer p q ⟶ A) :
    Subtype.val (DFunLike.coe (F := (Limits.coequalizer p q ⟶ A) ≃
      (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u) ((⊤ : Subfunctor F).ι ≫ v)).obj A)
      (equalizer e e' hp hq).homEquiv f) =
      e.homEquiv (Limits.coequalizer.π p q ≫ f) :=
  equalizerOfIsColimit_homEquiv_coe e e' hp hq (coequalizerIsCoequalizer p q) f

/-- The inverse of the bijection of {name}`equalizer` sends an element {lean}`x` of the equalizer
subfunctor to the morphism out of the coequalizer that classifies the underlying element of
{lean}`F` and that factors through the coequalizer map. -/
@[reassoc (attr := simp)]
theorem π_comp_equalizer_homEquiv_symm [HasCoequalizer p q] {A : C}
    (x : (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u) ((⊤ : Subfunctor F).ι ≫ v)).obj A) :
    Limits.coequalizer.π p q ≫ DFunLike.coe (F := (Subfunctor.equalizer
      ((⊤ : Subfunctor F).ι ≫ u) ((⊤ : Subfunctor F).ι ≫ v)).obj A ≃ (Limits.coequalizer p q ⟶ A))
      (equalizer e e' hp hq).homEquiv.symm x = e.homEquiv.symm x.val :=
  π_comp_equalizerOfIsColimit_homEquiv_symm e e' hp hq (coequalizerIsCoequalizer p q) x

end Functor.CorepresentableBy

end CategoryTheory
