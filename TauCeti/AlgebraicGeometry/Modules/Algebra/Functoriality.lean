/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the algebra of regular functions

A scheme $`p : V \longrightarrow X` over $`X` has a commutative $`\mathcal{O}_x`-algebra of regular
functions, carried by the actual pushforward $`p_* \mathcal{O}_V`
({name}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra`). This file makes that algebra
contravariantly functorial in schemes over $`X`: a morphism $`g : V \longrightarrow W` over $`X`
pulls back regular functions, giving a morphism of $`\mathcal{O}_x`-algebras
$`q_* \mathcal{O}_W \longrightarrow p_* \mathcal{O}_V`.

The morphism of algebras is the pushforward along $`q` of the unit
$`\mathcal{O}_W \longrightarrow g_* \mathcal{O}_V` of the function algebra of $`g`, transported
along the identification $`q_* g_* \cong (g \gg q)_* = p_*` of lax monoidal functors, using
Mathlib's {name (full := CategoryTheory.Functor.mapCommMon)}`Functor.mapCommMon` and
{name (full := CategoryTheory.Functor.mapCommMonNatTrans)}`Functor.mapCommMonNatTrans`. The
comparison $`f_* (q_* \mathcal{O}_T) \cong (q \gg f)_* \mathcal{O}_T` of function algebras over two
bases, through which relative spectra over $`Y` and over $`X` are related under base change, is
natural in $`T`.

## Main declarations

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap g h`: the morphism of
  function algebras $`q_* \mathcal{O}_W \longrightarrow p_* \mathcal{O}_V` induced by
  $`g : V \longrightarrow W` with $`h : g \gg q = p`;
* {forward}`AlgebraicGeometry.Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply`: on
  sections over $`U`, it is the map $`\Gamma(W, q^{-1} U) \longrightarrow \Gamma(V, p^{-1} U)`
  induced by $`g`;
* {forward}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom`:
  on global sections, it is {name (full := AlgebraicGeometry.Scheme.Hom.appTop)}`appTop` of $`g`,
  the map $`\Gamma(W, \top) \longrightarrow \Gamma(V, \top)`;
* {forward}`AlgebraicGeometry.Scheme.Hom.freeHomPushforwardEquiv_comp`: the description of module
  maps from a free sheaf to $`q_* \mathcal{O}_W` as families of global functions on $`W` is natural
  in $`W`;
* {forward}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_id` and
  {forward}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_comp`: functoriality;
* {forward}`AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map`: under
  the pullback-pushforward adjunction, pulling back a linear functional
  $`q^* M \longrightarrow \mathcal{O}_W` along $`g` corresponds to composing its transpose
  $`M \longrightarrow q_* \mathcal{O}_W` with pullback of regular functions;
* {forward}`AlgebraicGeometry.Scheme.Hom.globalSectionsSmul_pushforwardStructureAlgebraMap`: it is
  linear over global functions, multiplication by $`c` on $`q_* \mathcal{O}_W` matching
  multiplication by $`g^\sharp(c)` on $`p_* \mathcal{O}_V`;
* {forward}`AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_tensorHom_mul`: the
  multiplication of $`q_* \mathcal{O}_W` is bilinear over the global functions of $`W`, and
  {forward}`AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_one` and
  {forward}`AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_zero` push forward
  multiplication by $`1` and by $`0`;
* {forward}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_naturality`: the
  comparison $`f_* (q_* \mathcal{O}_T) \cong (q \gg f)_* \mathcal{O}_T` of function algebras is
  natural in $`T`;
* {forward_lean}`TauCeti.AlgebraicGeometry.overFunctions X`: the function-algebra functor
  $`q \mapsto q_* \mathcal{O}_T` on all schemes over $`X`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative
  spectrum).
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §1.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti

universe u

noncomputable section

variable {X V W : Scheme.{u}} {p : V ⟶ X} {q : W ⟶ X}

/-- The morphism of function algebras $`q_* \mathcal{O}_W \longrightarrow p_* \mathcal{O}_V` induced
by a morphism $`g : V \longrightarrow W` of schemes over {lean}`X`: pullback of regular functions
along {lean}`g`. It is the pushforward along {lean}`q` of the unit
$`\mathcal{O}_W \longrightarrow g_* \mathcal{O}_V` of the function algebra of {lean}`g`, followed by
the identification $`q_* g_* \cong (g \gg q)_* = p_*` of lax monoidal functors. -/
def _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap (g : V ⟶ W)
    (h : g ≫ q = p) : q.pushforwardStructureAlgebra ⟶ p.pushforwardStructureAlgebra :=
  (Scheme.Modules.pushforward q).mapCommMon.map
      (default : CommMon.trivial W.Modules ⟶ g.pushforwardStructureAlgebra) ≫
    Functor.mapCommMonCompIso.inv.app (CommMon.trivial V.Modules) ≫
    (Functor.mapCommMonNatTrans (Scheme.Modules.pushforwardComp g q).hom).app _ ≫
    (Functor.mapCommMonNatTrans (Scheme.Modules.pushforwardCongr h).hom).app _

/-- As a morphism of modules, the morphism of function algebras induced by {lean}`g` is the
pushforward along {lean}`q` of the map $`\mathcal{O}_W \longrightarrow g_* \mathcal{O}_V` given by
{lean}`g` on sections, followed by the identification $`q_* g_* \cong (g \gg q)_* = p_*`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_hom (g : V ⟶ W)
    (h : g ≫ q = p) :
    (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom =
      (Scheme.Modules.pushforward q).map
          (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp g q).hom.app _ ≫
          (Scheme.Modules.pushforwardCongr h).hom.app _ := by
  unfold Scheme.Hom.pushforwardStructureAlgebraMap Scheme.Hom.pushforwardStructureAlgebra
  simp only [CommMon.comp_hom, Functor.mapCommMonNatTrans_app_hom_hom,
    Functor.mapCommMonCompIso_inv_app_hom_hom]
  exact congrArg (· ≫ _)
    ((Scheme.Modules.pushforward q).congr_map (Scheme.Hom.pushforwardStructureAlgebra_one g))

/-- On sections over an open {lean}`U` of the base, the morphism of function algebras induced by
{lean}`g` is the pullback $`\Gamma(W, q^{-1} U) \longrightarrow \Gamma(V, p^{-1} U)` of regular
functions along {lean}`g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply
    (g : V ⟶ W) (h : g ≫ q = p) (U : X.Opens) (x : Γ(q.pushforwardStructureAlgebra.X, U)) :
    CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g h) U x =
      (p.pushforwardStructureAlgebraSectionsRingEquiv U).symm
        (g.appLE (q ⁻¹ᵁ U) (p ⁻¹ᵁ U) (by subst h; exact le_rfl)
          (q.pushforwardStructureAlgebraSectionsRingEquiv U x)) := by
  rw [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply,
    CommMon.sectionsAlgHom_apply, Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  -- On sections over `U`, `pushforwardComp` is the identity, `pushforwardCongr` is the
  -- restriction `Γ(V, (g ≫ q)⁻¹ U) ⟶ Γ(V, p⁻¹ U)` of the structure sheaf, and
  -- `unitToPushforwardObjUnit` is `g.app (q⁻¹ U)`; their composite is `appLE` by definition.
  rfl

/-- On global sections, the morphism of function algebras induced by $`g : V \longrightarrow W` over
{lean}`X` is the pullback $`\Gamma(W, \top) \longrightarrow \Gamma(V, \top)` of global functions
along {lean}`g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom
    (g : V ⟶ W) (h : g ≫ q = p) (x : Γ(q.pushforwardStructureAlgebra.X, ⊤)) :
    p.pushforwardStructureAlgebraΓRingEquiv.symm
        (CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g h) ⊤ x) =
      g.appTop (q.pushforwardStructureAlgebraΓRingEquiv.symm x) := by
  subst h
  rw [Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact (ConcreteCategory.congr_hom
    (g.naturality (homOfLE (by simp : (⊤ : W.Opens) ≤ q ⁻¹ᵁ ⊤)).op) _).symm

/-- The bijection {name}`Scheme.Hom.freeHomPushforwardEquiv` is natural in the scheme over
{lean}`X`: composing a module map with pullback of regular functions along
$`g : V \longrightarrow W` pulls back its family of global functions along {lean}`g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.freeHomPushforwardEquiv_comp (g : V ⟶ W)
    (h : g ≫ q = p) (I : Type u) (φ : SheafOfModules.free (R := X.ringCatSheaf) I ⟶
      (Scheme.Modules.pushforward q).obj (𝟙_ W.Modules)) :
    p.freeHomPushforwardEquiv I (φ ≫ (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom) =
      g.appTop ∘ q.freeHomPushforwardEquiv I φ :=
  -- By `SheafOfModules.freeHomEquiv_comp_apply`, the global section of `φ ≫ ψ` at a basis
  -- element is the image under `ψ` of that of `φ`.
  funext fun i ↦ (p.freeHomPushforwardEquiv_apply I _ i).trans <|
    ((congrArg (Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv p).symm
      (CommMon.sectionsAlgHom_apply (Scheme.Hom.pushforwardStructureAlgebraMap g h) ⊤
        ((SheafOfModules.freeHomEquiv _ φ i).val (Opposite.op ⊤))).symm).trans
      (Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom g h _)).trans
    (congrArg g.appTop (q.freeHomPushforwardEquiv_apply I φ i).symm)

/-- The identity of a scheme over {lean}`X` induces the identity of its function algebra. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_id :
    Scheme.Hom.pushforwardStructureAlgebraMap (𝟙 V) (Category.id_comp p) = 𝟙 _ := by
  refine CommMon.hom_ext_of_sectionsAlgHom fun U ↦ AlgHom.ext fun x ↦ ?_
  have hid : Scheme.Hom.appLE (𝟙 V) (p ⁻¹ᵁ U) (p ⁻¹ᵁ U) le_rfl = 𝟙 _ :=
    (Scheme.Hom.appLE_eq_app (𝟙 V)).trans (Scheme.Hom.id_app (p ⁻¹ᵁ U))
  simp only [Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, hid,
    CommMon.sectionsAlgHom_id, AlgHom.id_apply, CommRingCat.id_apply, RingEquiv.symm_apply_apply]

/-- *Pulling back a linear functional transposes to pulling back regular functions.* For a morphism
$`g : V \longrightarrow W` over {lean}`X` and a linear functional
$`\varphi : q^* M \longrightarrow \mathcal{O}_W`, the transpose
$`M \longrightarrow p_* \mathcal{O}_V` of its pullback
$`p^* M \cong g^* q^* M \longrightarrow g^* \mathcal{O}_W \cong \mathcal{O}_V` along {lean}`g` is
the transpose $`M \longrightarrow q_* \mathcal{O}_W` of {lean}`φ` followed by pullback of regular
functions along {lean}`g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map
    (g : V ⟶ W) (h : g ≫ q = p) (M : X.Modules)
    (φ : (Scheme.Modules.pullback q).obj M ⟶ 𝟙_ W.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
        ((Scheme.Modules.pullbackCongr h).inv.app M ≫
          (Scheme.Modules.pullbackComp g q).inv.app M ≫ (Scheme.Modules.pullback g).map φ ≫
            (Scheme.Modules.pullbackObjUnitIso g).hom) =
      (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ φ ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  -- The composition isomorphism of pullback is conjugate to that of pushforward, and the
  -- transpose of `g^* 𝒪_W ≅ 𝒪_V` is the map `𝒪_W ⟶ g_* 𝒪_V` given by `g` on sections.
  rw [← Adjunction.homEquiv_conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction q).comp
        (Scheme.Modules.pullbackPushforwardAdjunction g)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_homEquiv,
    Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  -- `rw` cannot rewrite `homEquiv_naturality_right` here, as in
  -- `Scheme.Modules.pullbackObjUnitIso_comp`: `SheafOfModules.unitToPushforwardObjUnit` is
  -- stated for the unfolded structure sheaf, so the step and the identification of
  -- `pushforwardCongr` for `g ≫ q = g ≫ q`, the identity on sections, are applied as terms.
  refine (congrArg (· ≫ (Scheme.Modules.pushforwardComp g q).hom.app _)
    ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv_naturality_right
      _ _)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ _ ≫ ·)
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))))
  ext U x
  exact congrArg (fun f ↦ f.hom x) ((𝟙_ V.Modules).presheaf.map_id _).symm

variable {V' : Scheme.{u}} {p' : V' ⟶ X}

/-- Pullback of regular functions is contravariantly functorial in morphisms over {lean}`X`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_comp (g : V' ⟶ V)
    (g' : V ⟶ W) (h : g ≫ p = p') (h' : g' ≫ q = p) :
    Scheme.Hom.pushforwardStructureAlgebraMap (g ≫ g') (by rw [Category.assoc, h', h]) =
      Scheme.Hom.pushforwardStructureAlgebraMap g' h' ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g h := by
  refine CommMon.hom_ext_of_sectionsAlgHom fun U ↦ AlgHom.ext fun x ↦ ?_
  simp only [CommMon.sectionsAlgHom_comp, AlgHom.comp_apply,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- Pullback of regular functions along $`g : V \longrightarrow W` over {lean}`X` is linear over the
global functions of {lean}`W`: multiplying a function on {lean}`W` by {lean}`c` and then pulling
back is pulling back and then multiplying by $`g^\sharp(c)`. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.globalSectionsSmul_pushforwardStructureAlgebraMap
    (g : V ⟶ W) (h : g ≫ q = p) (c : Γ(W, ⊤)) :
    (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c) ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom =
      (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom ≫
        (Scheme.Modules.pushforward p).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c)) := by
  -- `g^♯ : 𝒪_W ⟶ g_* 𝒪_V` is linear over `Γ(W, ⊤)`, where `c` acts on `g_* 𝒪_V` through
  -- `g^♯ c`; `u` types `g^♯` in `W.Modules`, whose unit `𝟙_` is `SheafOfModules.unit`, so that
  -- the composites below are formed there rather than in the category of sheaves of modules
  let u : 𝟙_ W.Modules ⟶ (Scheme.Modules.pushforward g).obj (𝟙_ V.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  have h₁ : (Scheme.Modules.pushforward q).map
        (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c) ≫
          (Scheme.Modules.pushforward q).map u =
      (Scheme.Modules.pushforward q).map u ≫
        (Scheme.Modules.pushforward q).map ((Scheme.Modules.pushforward g).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Scheme.Modules.pushforward_map_globalSectionsSmul,
      Scheme.Modules.globalSectionsSmul_naturality]
  -- then `q_* g_* ≅ (g ≫ q)_* = p_*` is natural
  have h₂ := (Scheme.Modules.pushforwardComp g q).hom.naturality
    (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c))
  have h₃ := (Scheme.Modules.pushforwardCongr h).hom.naturality
    (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c))
  rw [Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  exact ((reassoc_of% h₁) _).trans (congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans
    (congrArg (_ ≫ ·) h₃)))

open MonObj in
variable (q) in
/-- The multiplication of the function algebra $`q_* \mathcal{O}_W` is bilinear over the global
functions of {lean}`W`: multiplying the two factors by {lean}`c` and {lean}`c'` and then multiplying
them is multiplying them and then multiplying by $`c \cdot c'`. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_tensorHom_mul
    (c c' : Γ(W, ⊤)) :
    ((Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c) ⊗ₘ
        (Scheme.Modules.pushforward q).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c')) ≫
        μ[q.pushforwardStructureAlgebra.X] =
      μ[q.pushforwardStructureAlgebra.X] ≫ (Scheme.Modules.pushforward q).map
        (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (c * c')) := by
  -- on `𝒪_W`, whose multiplication is the left unitor, multiplications by global functions
  -- commute with the unitors
  have h : (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c ⊗ₘ
      Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c') ≫ (λ_ (𝟙_ W.Modules)).hom =
        (λ_ (𝟙_ W.Modules)).hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (c * c') := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, unitors_equal,
      rightUnitor_naturality, Category.assoc, ← unitors_equal, mul_comm,
      Scheme.Modules.globalSectionsSmul_mul]
  have h' : (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul _ c ⊗ₘ
      Scheme.Modules.globalSectionsSmul _ c') ≫
        (Scheme.Modules.pushforward q).map (λ_ (𝟙_ W.Modules)).hom =
      (Scheme.Modules.pushforward q).map (λ_ (𝟙_ W.Modules)).hom ≫
        (Scheme.Modules.pushforward q).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (c * c')) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  -- The function algebra is the image of the trivial algebra `𝒪_W` under the lax monoidal
  -- pushforward, so its multiplication is by definition the lax structure map followed by the
  -- pushforward of the left unitor; `rw` cannot unfold it, since its codomain is the carrier
  -- `q.pushforwardStructureAlgebra.X`, so the naturality of the lax structure map is applied as a
  -- term.
  exact (Functor.LaxMonoidal.μ_natural_assoc (Scheme.Modules.pushforward q) _ _ _).trans
    ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)

variable (q) in
/-- Pushing forward along {lean}`q` the multiplication by a global function equal to $`1` gives the
identity. Not a {tactic}`simp` lemma: {tactic}`simp` proves it from
{name (full := AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_one)}`globalSectionsSmul_one` and
{name}`Functor.map_id`; it is stated for a function $`c = 1` so that it applies to powers such as
$`c^0` without rewriting under the pushforward. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_one
    (M : W.Modules) {c : Γ(W, ⊤)} (hc : c = 1) :
    (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul M c) = 𝟙 _ := by
  rw [hc, Scheme.Modules.globalSectionsSmul_one]
  exact (Scheme.Modules.pushforward q).map_id _

variable (q) in
/-- Pushing forward along {lean}`q` the multiplication by a global function equal to $`0` gives the
zero morphism. Not a {tactic}`simp` lemma, for the same reason as
{name}`Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_one`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_zero
    (M : W.Modules) {c : Γ(W, ⊤)} (hc : c = 0) :
    (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul M c) = 0 := by
  rw [hc, Scheme.Modules.globalSectionsSmul_zero, Functor.map_zero]

variable {Y T T' : Scheme.{u}}

/-- The comparison $`f_* (q_* \mathcal{O}_T) \cong (q \gg f)_* \mathcal{O}_T` is natural in the
scheme {lean}`T` over {lean}`Y`: it intertwines the pushforward along {lean}`f` of pullback of
regular functions along $`g : T' \longrightarrow T` with pullback of regular functions along
{lean}`g` over {lean}`X`. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_naturality
    {q : T ⟶ Y} {q' : T' ⟶ Y} (f : Y ⟶ X) (g : T' ⟶ T) (hg : g ≫ q = q') :
    (Scheme.Modules.pushforward f).mapCommMon.map
          (Scheme.Hom.pushforwardStructureAlgebraMap g hg) ≫
        (q'.pushforwardStructureAlgebraCompIso f).hom =
      (q.pushforwardStructureAlgebraCompIso f).hom ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g (by rw [← Category.assoc, hg]) := by
  subst hg
  apply CommMon.hom_ext
  apply Scheme.Modules.hom_ext
  intro U
  simp only [CommMon.comp_hom, Functor.mapCommMon_map_hom_hom,
    Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_hom_hom,
    Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  -- On sections over `U`, `pushforwardComp` and `pushforwardCongr` are identities and both
  -- sides are `g.app` on `(g ≫ q ≫ f)⁻¹ U`; `simp` cannot split the composites because they
  -- mix the `X.Modules` and underlying sheaf category instances.
  rfl

end

end TauCeti

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- The function-algebra functor on all schemes over {lean}`X`: $`q : T \longrightarrow X` goes to
its algebra of regular functions $`q_* \mathcal{O}_T`, and a morphism over {lean}`X` goes to
pullback of regular functions along it. -/
@[expose]
def overFunctions (X : Scheme.{u}) : (Over X)ᵒᵖ ⥤ CommMon X.Modules where
  obj T := T.unop.hom.pushforwardStructureAlgebra
  map g := Scheme.Hom.pushforwardStructureAlgebraMap g.unop.left (Over.w g.unop)
  map_id _ := Scheme.Hom.pushforwardStructureAlgebraMap_id
  map_comp g g' := Scheme.Hom.pushforwardStructureAlgebraMap_comp g'.unop.left g.unop.left
    (Over.w g'.unop) (Over.w g.unop)

/-- The function algebra of $`q : T \longrightarrow X` is $`q_* \mathcal{O}_T`. -/
@[simp]
lemma overFunctions_obj {X : Scheme.{u}} (T : (Over X)ᵒᵖ) :
    (overFunctions X).obj T = T.unop.hom.pushforwardStructureAlgebra :=
  (rfl)

/-- A morphism over {lean}`X` acts on function algebras by pullback of regular functions. -/
@[simp]
lemma overFunctions_map {X : Scheme.{u}} {T T' : (Over X)ᵒᵖ} (g : T ⟶ T') :
    (overFunctions X).map g =
      Scheme.Hom.pushforwardStructureAlgebraMap g.unop.left (Over.w g.unop) :=
  (rfl)

end

end TauCeti.AlgebraicGeometry
