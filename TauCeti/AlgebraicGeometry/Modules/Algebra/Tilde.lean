/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Module maps from $`\widetilde{M}` to a function algebra

For a commutative ring $`R`, an $`R`-module $`M` and a scheme
$`q : T \longrightarrow \operatorname{Spec} R`, module maps
$`\widetilde{M} \longrightarrow q_* \mathcal{O}_T` from the associated sheaf of $`M` to the function
algebra of $`q` are the $`R`-linear maps $`M \to \Gamma(T, \top)`, where $`R` acts on
$`\Gamma(T, \top)` through
$`R \cong \Gamma(\operatorname{Spec} R, \top) \longrightarrow \Gamma(T, \top)`
({forward}`AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv`). This is Mathlib's adjunction
{name}`AlgebraicGeometry.tilde.adjunction` between {name}`AlgebraicGeometry.tilde` and global
sections, followed by the identification
{name (full := AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv)}`Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv`
of global sections of $`q_* \mathcal{O}_T` with global functions on $`T`. The description is natural
in $`T` ({forward}`AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv_comp`) and in $`M`
({forward}`AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv_tilde_map_comp`).

It is the analogue for $`\widetilde{M}` of
{name}`AlgebraicGeometry.Scheme.Hom.freeHomPushforwardEquiv`, which describes module maps out of a
free sheaf, and it computes the points of relative spectra of symmetric algebras over an affine
base.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_smul`: the
  $`R`-module structure of $`\Gamma(q_* \mathcal{O}_T, \top)` is multiplication by the image of $`R`
  in $`\Gamma(T, \top)`;
* {forward}`AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv`: module maps
  $`\widetilde{M} \longrightarrow q_* \mathcal{O}_T` are the $`R`-linear maps
  $`M \to \Gamma(T, \top)`;
* {forward}`AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv_comp`: naturality in $`T`;
* {forward}`AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv_tilde_map_comp`: naturality in
  $`M`.

## References

* R. Hartshorne, _Algebraic Geometry_, Proposition II.5.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

variable {R : CommRingCat.{u}} {T : Scheme.{u}}

/-- Under the identification of global sections of $`q_* \mathcal{O}_T` with global functions on
{lean}`T`, the {lean}`R`-module structure of $`\Gamma(q_* \mathcal{O}_T, \top)` is multiplication
through $`R \cong \Gamma(\operatorname{Spec} R, \top) \longrightarrow \Gamma(T, \top)`. -/
lemma pushforwardStructureAlgebraΓRingEquiv_symm_smul
    (q : T ⟶ Spec R) (r : R)
    (x : moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward q).obj (𝟙_ T.Modules))) :
    q.pushforwardStructureAlgebraΓRingEquiv.symm (r • x) =
      ((Scheme.ΓSpecIso R).inv ≫ q.appTop) r * q.pushforwardStructureAlgebraΓRingEquiv.symm x := by
  -- By definition of `moduleSpecΓFunctor` and of the pushforward, `r` acts on
  -- `Γ(q_* 𝒪_T, ⊤) = Γ(T, q⁻¹ ⊤)` as multiplication by `q^♯` of the restriction of `r` from `⊤`
  -- to `⊤`; this is stated with `show` because the two module structures are only definitionally
  -- equal.
  have h : (r • x : moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward q).obj (𝟙_ T.Modules))) =
      ((show Γ(T, q ⁻¹ᵁ ⊤) from q.app ⊤ ((Spec R).presheaf.map (⊤ : (Spec R).Opens).leTop.op
        ((Scheme.ΓSpecIso R).inv r))) * (show Γ(T, q ⁻¹ᵁ ⊤) from x) : Γ(T, q ⁻¹ᵁ ⊤)) := rfl
  have h₁ : (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
  have h₂ : (homOfLE (by simp : (⊤ : T.Opens) ≤ q ⁻¹ᵁ ⊤)).op = 𝟙 (op (q ⁻¹ᵁ ⊤)) :=
    Subsingleton.elim _ _
  rw [h₁, (Spec R).presheaf.map_id] at h
  rw [h]
  -- The section-ring identifications are restrictions along `⊤ ≤ q⁻¹ ⊤`, the identity. Their
  -- arguments are typed in `moduleSpecΓFunctor.obj _`, so the rewrites need `erw`.
  erw [Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
  rw [h₂]
  erw [T.presheaf.map_id]
  rfl

/-- Module maps from the sheaf $`\widetilde{M}` on {lean}`Spec R` to the function algebra
$`q_* \mathcal{O}_T` of {lean}`q : T ⟶ Spec R` are the {lean}`R`-linear maps
$`M \to \Gamma(T, \top)`, where {lean}`R` acts on $`\Gamma(T, \top)` through
$`R \cong \Gamma(\operatorname{Spec} R, \top) \longrightarrow \Gamma(T, \top)`. It is the adjunction
between {name}`AlgebraicGeometry.tilde` and global sections, followed by the identification of
global sections of $`q_* \mathcal{O}_T` with global functions on {lean}`T`. -/
def tildeHomPushforwardEquiv (q : T ⟶ Spec R)
    (M : ModuleCat.{u} R) :
    (tilde M ⟶ (Scheme.Modules.pushforward q).obj (𝟙_ T.Modules)) ≃
      (M →ₛₗ[((Scheme.ΓSpecIso R).inv ≫ q.appTop).hom] Γ(T, ⊤)) :=
  (tilde.adjunction.homEquiv _ _).trans
    { toFun f :=
        { toFun m := q.pushforwardStructureAlgebraΓRingEquiv.symm (f m)
          map_add' m n := by rw [map_add]; exact map_add _ _ _
          map_smul' r m := by
            rw [map_smul]; exact q.pushforwardStructureAlgebraΓRingEquiv_symm_smul r (f m) }
      -- The `show` and the explicit target give the linear map the `R`-module structure of
      -- `moduleSpecΓFunctor.obj _`, which elaboration does not find on its carrier.
      invFun g :=
        show M ⟶ moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward q).obj (𝟙_ T.Modules)) from
          ModuleCat.ofHom (X := M)
            (Y := moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward q).obj (𝟙_ T.Modules)))
          { toFun m := q.pushforwardStructureAlgebraΓRingEquiv (g m)
            map_add' m n := by rw [map_add]; exact map_add _ _ _
            map_smul' r m := q.pushforwardStructureAlgebraΓRingEquiv.symm.injective <|
              (RingEquiv.symm_apply_apply _ _).trans <| ((g.map_smulₛₗ r m).trans
                (congrArg (_ * ·) (RingEquiv.symm_apply_apply _ _).symm)).trans
                  (q.pushforwardStructureAlgebraΓRingEquiv_symm_smul r
                    (show moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward q).obj (𝟙_ T.Modules))
                      from q.pushforwardStructureAlgebraΓRingEquiv (g m))).symm }
      left_inv f := by
        ext m
        exact q.pushforwardStructureAlgebraΓRingEquiv.apply_symm_apply
          (show Γ(q.pushforwardStructureAlgebra.X, ⊤) from f m)
      right_inv g := by ext m; exact RingEquiv.symm_apply_apply _ _ }

/-- The linear map of a module map $`\varphi : \widetilde{M} \longrightarrow q_* \mathcal{O}_T`
sends {lean}`m` to the global function on {lean}`T` given by the global section of {lean}`φ` at the
section of $`\widetilde{M}` associated with {lean}`m`.
-/
lemma tildeHomPushforwardEquiv_apply (q : T ⟶ Spec R)
    (M : ModuleCat.{u} R) (φ : tilde M ⟶ (Scheme.Modules.pushforward q).obj (𝟙_ T.Modules))
    (m : M) :
    q.tildeHomPushforwardEquiv M φ m =
      q.pushforwardStructureAlgebraΓRingEquiv.symm (φ.val.app (op ⊤) (tilde.toOpen M ⊤ m)) :=
  (rfl)

/-- Multiplication by a function on the test scheme multiplies the associated linear
functional by that function. -/
-- Apply before simp normalizes the semilinear map's scalar homomorphism.
@[simp↓]
lemma tildeHomPushforwardEquiv_globalSectionsSmul
    (q : T ⟶ Spec R) (M : ModuleCat.{u} R)
    (φ : tilde M ⟶ (Scheme.Modules.pushforward q).obj (𝟙_ T.Modules))
    (c : Γ(T, ⊤)) (m : M) :
    q.tildeHomPushforwardEquiv M
        (φ ≫ (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul _ c)) m =
      c * q.tildeHomPushforwardEquiv M φ m := by
  rw [Scheme.Hom.tildeHomPushforwardEquiv_apply,
    Scheme.Hom.tildeHomPushforwardEquiv_apply]
  -- The section maps use the underlying sheaf of modules of the affine pushforward.
  erw [Scheme.Modules.Hom.comp_val_app_apply,
    Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
  -- A section of the pushforward is a function on the inverse-image open; the `show`
  -- below gives multiplication that function-ring carrier instead of the module carrier.
  have hc (x : Γ((Scheme.Modules.pushforward q).obj (𝟙_ T.Modules), ⊤)) :
      ((Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul _ c)).val.app
          (op ⊤) x = T.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op c *
            (show Γ(T, q ⁻¹ᵁ ⊤) from x) := by
    exact ConcreteCategory.congr_hom
      ((Scheme.Modules.pushforward_map_app q _ ⊤).trans
        (Scheme.Modules.globalSectionsSmul_app _ c (q ⁻¹ᵁ ⊤))) x
  erw [hc]
  rw [map_mul]
  have hr : T.presheaf.map (homOfLE (by simp : ⊤ ≤ q ⁻¹ᵁ ⊤)).op
      (T.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op c) = c := by
    rw [← Functor.map_comp_apply]
    have hi : (q ⁻¹ᵁ ⊤).leTop.op ≫ (homOfLE (by simp : ⊤ ≤ q ⁻¹ᵁ ⊤)).op =
        𝟙 (op (⊤ : T.Opens)) := Subsingleton.elim _ _
    rw [hi, T.presheaf.map_id]
    rfl
  exact congrArg (fun z ↦ z * _) hr

/-- The bijection {name}`Scheme.Hom.tildeHomPushforwardEquiv` is natural in the scheme over
{lean}`Spec R`: composing a module map with pullback of regular functions along
$`g : V \longrightarrow T` composes its linear map with pullback of global functions along
{lean}`g`. -/
lemma tildeHomPushforwardEquiv_comp {V : Scheme.{u}}
    {p : V ⟶ Spec R} {q : T ⟶ Spec R} (g : V ⟶ T) (h : g ≫ q = p) (M : ModuleCat.{u} R)
    (φ : tilde M ⟶ (Scheme.Modules.pushforward q).obj (𝟙_ T.Modules)) (m : M) :
    p.tildeHomPushforwardEquiv M (φ ≫ (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom) m =
      g.appTop (q.tildeHomPushforwardEquiv M φ m) :=
  (congrArg p.pushforwardStructureAlgebraΓRingEquiv.symm
      (CommMon.sectionsAlgHom_apply (Scheme.Hom.pushforwardStructureAlgebraMap g h) ⊤ _).symm).trans
    (Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom g h _)

/-- The bijection {name}`Scheme.Hom.tildeHomPushforwardEquiv` is natural in the module: precomposing
a module map with $`\widetilde{f} : \widetilde{N} \longrightarrow \widetilde{M}` precomposes its
linear map with $`f : N \longrightarrow M`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv_tilde_map_comp
    (q : T ⟶ Spec R) {M N : ModuleCat.{u} R} (f : N ⟶ M)
    (φ : tilde M ⟶ (Scheme.Modules.pushforward q).obj (𝟙_ T.Modules)) (n : N) :
    q.tildeHomPushforwardEquiv N (tilde.map f ≫ φ) n = q.tildeHomPushforwardEquiv M φ (f n) :=
  congrArg (fun g ↦ q.pushforwardStructureAlgebraΓRingEquiv.symm (g.hom n))
    (tilde.adjunction.homEquiv_naturality_left f φ)

end

end AlgebraicGeometry.Scheme.Hom
