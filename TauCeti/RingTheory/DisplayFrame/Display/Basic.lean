/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DisplayFrame.Relative.Window
public import TauCeti.RingTheory.DisplayFrame.Tilde
import scripts.DocRoles

set_option doc.verso true

/-!
# Displays over a frame

Let $`(S, I, \varphi, \varphi_1)` be a frame ({name}`TauCeti.DisplayFrame`) with frame constant
$`\theta`. A _display_ over it ({forward}`TauCeti.DisplayFrame.Display`) is a normal pair
$`(M, M_1)` ({name}`TauCeti.NormalPair`) together with an isomorphism $`\Psi : \tau M_1 \cong M`
from its tilde module ({name}`TauCeti.DisplayFrame.Tilde`). Over the Dieudonné frame of a complete
Noetherian local ring with perfect residue field of characteristic $`p` they are the Dieudonné
displays, which classify $`p`-divisible groups over that ring (Lau, Theorem A).

Composing $`\Psi` with the generators $`[y]` and $`[x]_1` of $`\tau M_1` gives $`\varphi`-semilinear
maps $`\Phi : M \to M` and $`\Phi_1 : M_1 \to M` ({forward}`TauCeti.DisplayFrame.Display.frobenius`,
{forward}`TauCeti.DisplayFrame.Display.divFrobenius`), with
$`\Phi_1 (a \cdot y) = \varphi_1 a \cdot \Phi y` for $`a \in I`, $`\Phi x = \theta \cdot \Phi_1 x`
on $`M_1`, and the image of $`\Phi_1` generating $`M`. Conversely such a pair of maps comes from a
unique display ({forward}`TauCeti.DisplayFrame.Display.ofDivFrobenius`): by the universal property
of $`\tau M_1` it induces a map $`\tau M_1 \to M`, which is onto because the image of $`\Phi_1`
generates $`M`, hence an isomorphism because $`\tau M_1` and $`M` are isomorphic finite modules over
a commutative ring ({name}`TauCeti.NormalPair.bijective_tildeLift_iff`). In other words, displays
are the windows ({name}`TauCeti.RelativeDisplayFrame.Window`) over the frame on normal pairs
({forward}`TauCeti.DisplayFrame.Display.toWindow`,
{forward}`TauCeti.DisplayFrame.Display.ofWindow`).

A morphism of displays ({forward}`TauCeti.DisplayFrame.Display.Hom`) is a morphism $`f` of normal
pairs with $`f \circ \Psi = \Psi' \circ \tau(f)`. Equivalently $`f` commutes with the divided
Frobenius ({forward}`TauCeti.DisplayFrame.Display.comp_tildeEquiv_eq_iff`), and then also with the
Frobenius ({forward}`TauCeti.DisplayFrame.Display.Hom.map_frobenius`), so morphisms of displays are
the homomorphisms of the associated windows ({forward}`TauCeti.DisplayFrame.Display.homEquiv`).
Displays form a category with a faithful functor to normal pairs that reflects isomorphisms
({forward}`TauCeti.DisplayFrame.Display.forget`): a morphism of displays that is invertible as a map
of normal pairs is an isomorphism of displays.

Every frame carries two rank-one displays on $`S`: $`(S, I, \varphi, \varphi_1)` itself
({forward}`TauCeti.DisplayFrame.etaleDisplay`) and $`M_1 = S` with $`\Phi_1 = \varphi` and
$`\Phi = \theta \varphi` ({forward}`TauCeti.DisplayFrame.multiplicativeDisplay`). In the
contravariant normalization over the Dieudonné frame they are the displays of
$`\mathbb{Q}_p/\mathbb{Z}_p` and of $`\mu_{p^{\infty}}`.

## Main definitions

* {forward}`TauCeti.DisplayFrame.Display` of $`F`: displays over a frame $`F`.
* {forward}`TauCeti.DisplayFrame.Display.frobenius`,
  {forward}`TauCeti.DisplayFrame.Display.divFrobenius`: the maps $`\Phi` and $`\Phi_1`.
* {forward}`TauCeti.DisplayFrame.Display.ofDivFrobenius`: the display with given $`\Phi_1` and
  $`\Phi`.
* {forward}`TauCeti.DisplayFrame.Display.toWindow`,
  {forward}`TauCeti.DisplayFrame.Display.ofWindow`: displays as windows over the frame.
* {forward}`TauCeti.DisplayFrame.Display.Hom`: morphisms of displays, and the category of displays.
* {forward}`TauCeti.DisplayFrame.Display.forget`: the forgetful functor to normal pairs.
* {forward}`TauCeti.DisplayFrame.Display.isoMk`: an isomorphism of displays from an isomorphism of
  normal pairs commuting with $`\Psi`.

## Main results

* {forward}`TauCeti.DisplayFrame.Display.divFrobenius_smul`,
  {forward}`TauCeti.DisplayFrame.Display.frobenius_eq_constant_smul`,
  {forward}`TauCeti.DisplayFrame.Display.span_range_divFrobenius`: the relations satisfied by
  $`\Phi` and $`\Phi_1`.
* {forward}`TauCeti.DisplayFrame.Display.ofWindow_toWindow`,
  {forward}`TauCeti.DisplayFrame.Display.toWindow_ofWindow`: the two descriptions are inverse.
* {forward}`TauCeti.DisplayFrame.Display.comp_tildeEquiv_eq_iff`: a map of normal pairs is a
  morphism of displays exactly when it commutes with $`\Phi_1`.

## References

* E. Lau, _Relations between Dieudonné displays and crystalline Dieudonné theory_, Algebra Number
  Theory 8 (2014), §2A, p. 2214, and Definition 2.6, p. 2217.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §5.1.
-/

public noncomputable section

universe u

open CategoryTheory

namespace TauCeti

namespace DisplayFrame

variable {p : ℕ} {S : Type u} [CommRing S] {I : Ideal S} (F : DisplayFrame p I)

/-- A _display_ over a frame $`(S, I, \varphi, \varphi_1)`: a normal pair $`(M, M_1)` together with
an isomorphism $`\Psi : \tau M_1 \cong M` from its tilde module (Lau, §2A and Definition 2.6). -/
structure Display extends NormalPair.{u, u} I where
  /-- The isomorphism $`\Psi : \tau M_1 \cong M`. -/
  tildeEquiv : F.Tilde submodule ≃ₗ[S] carrier

namespace Display

variable {F}

instance : CoeSort F.Display (Type u) :=
  ⟨fun D ↦ D.carrier⟩

variable (D : F.Display)

/-- The Frobenius $`\Phi : M \to M` of a display, $`y \mapsto \Psi [y]`; it is
$`\varphi`-semilinear. -/
def frobenius : D →ₛₗ[F.frobenius] D :=
  D.tildeEquiv.toLinearMap ∘ₛₗ Tilde.mk F D.submodule

/-- The divided Frobenius $`\Phi_1 : M_1 \to M` of a display, $`x \mapsto \Psi [x]_1`; it is
$`\varphi`-semilinear. -/
def divFrobenius : D.submodule →ₛₗ[F.frobenius] D :=
  D.tildeEquiv.toLinearMap ∘ₛₗ Tilde.mk₁ F D.submodule

@[simp]
theorem tildeEquiv_mk (y : D) : D.tildeEquiv (Tilde.mk F D.submodule y) = D.frobenius y :=
  (rfl)

@[simp]
theorem tildeEquiv_mk₁ (x : D.submodule) :
    D.tildeEquiv (Tilde.mk₁ F D.submodule x) = D.divFrobenius x :=
  (rfl)

/-- $`\Phi_1 (a \cdot y) = \varphi_1 a \cdot \Phi y` for $`a \in I`. -/
theorem divFrobenius_smul (a : I) (y : D) (h : (a : S) • y ∈ D.submodule) :
    D.divFrobenius ⟨(a : S) • y, h⟩ = F.divFrobenius a • D.frobenius y := by
  rw [← tildeEquiv_mk₁, Tilde.mk₁_smul, map_smul, tildeEquiv_mk]

/-- On $`M_1` the Frobenius is the frame constant times the divided Frobenius:
$`\Phi x = \theta \cdot \Phi_1 x`. -/
theorem frobenius_eq_constant_smul (x : D.submodule) :
    D.frobenius x = F.constant • D.divFrobenius x := by
  rw [← tildeEquiv_mk, Tilde.mk_coe, map_smul, tildeEquiv_mk₁]

/-- $`\Psi` is the map $`\tau M_1 \to M` induced by $`\Phi_1` and $`\Phi`. -/
theorem tildeEquiv_eq_lift :
    D.tildeEquiv.toLinearMap =
      Tilde.lift F D.submodule D.divFrobenius D.frobenius D.divFrobenius_smul :=
  Tilde.hom_ext F _ (fun x ↦ by simp) (fun y ↦ by simp)

/-- The image of the divided Frobenius generates $`M`. -/
theorem span_range_divFrobenius : Submodule.span S (Set.range D.divFrobenius) = ⊤ :=
  (D.bijective_tildeLift_iff F D.divFrobenius D.frobenius D.divFrobenius_smul).mp <| by
    rw [← D.tildeEquiv_eq_lift]
    exact D.tildeEquiv.bijective

/-! ### Displays from the divided Frobenius -/

/-- The display on a normal pair $`(M, M_1)` with given $`\varphi`-semilinear maps
$`\Phi_1 : M_1 \to M` and $`\Phi : M \to M` satisfying
$`\Phi_1 (a \cdot y) = \varphi_1 a \cdot \Phi y` for $`a \in I`, when the image of {lean}`Φ₁`
generates $`M`: $`\Psi` is the induced map $`[x]_1 \mapsto \Phi_1 x`, $`[y] \mapsto \Phi y`. Its
body is exposed so that the display's underlying module is $`M` by definition. -/
@[expose]
def ofDivFrobenius (X : NormalPair.{u, u} I) (Φ₁ : X.submodule →ₛₗ[F.frobenius] X)
    (Φ : X →ₛₗ[F.frobenius] X)
    (h : ∀ (a : I) (y : X) (hy : (a : S) • y ∈ X.submodule),
      Φ₁ ⟨(a : S) • y, hy⟩ = F.divFrobenius a • Φ y)
    (hspan : Submodule.span S (Set.range Φ₁) = ⊤) : F.Display where
  toNormalPair := X
  tildeEquiv := .ofBijective (Tilde.lift F X.submodule Φ₁ Φ h)
    ((X.bijective_tildeLift_iff F Φ₁ Φ h).mpr hspan)

section ofDivFrobenius

variable (X : NormalPair.{u, u} I) (Φ₁ : X.submodule →ₛₗ[F.frobenius] X)
  (Φ : X →ₛₗ[F.frobenius] X) (h) (hspan : Submodule.span S (Set.range Φ₁) = ⊤)

@[simp]
theorem ofDivFrobenius_toNormalPair : (ofDivFrobenius X Φ₁ Φ h hspan).toNormalPair = X :=
  (rfl)

@[simp]
theorem ofDivFrobenius_frobenius (y : X) : (ofDivFrobenius X Φ₁ Φ h hspan).frobenius y = Φ y :=
  Tilde.lift_mk F X.submodule Φ₁ Φ h y

@[simp]
theorem ofDivFrobenius_divFrobenius (x : X.submodule) :
    (ofDivFrobenius X Φ₁ Φ h hspan).divFrobenius x = Φ₁ x :=
  Tilde.lift_mk₁ F X.submodule Φ₁ Φ h x

end ofDivFrobenius

/-- A display is the display of its divided Frobenius and Frobenius. -/
@[simp]
theorem ofDivFrobenius_divFrobenius_frobenius :
    ofDivFrobenius D.toNormalPair D.divFrobenius D.frobenius D.divFrobenius_smul
      D.span_range_divFrobenius = D := by
  obtain ⟨X, Ψ⟩ := D
  simp only [ofDivFrobenius, mk.injEq, heq_eq_eq, true_and]
  exact LinearEquiv.toLinearMap_injective (Tilde.hom_ext F _ (fun x ↦ by simp [divFrobenius])
    (fun y ↦ by simp [frobenius]))

/-! ### Displays as windows -/

/-- A $`\varphi`-semilinear map is semilinear over the Frobenius of the $`\mathbb{Z}`-frame
{name}`TauCeti.DisplayFrame.toRelativeDisplayFrame`, which is the same ring endomorphism. -/
private def toRelativeSemilinearMap {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] (g : M →ₛₗ[F.frobenius] N) :
    M →ₛₗ[(F.toRelativeDisplayFrame.frobenius : S →+* S)] N where
  toFun := g
  map_add' := map_add g
  map_smul' s y := by simp

/-- The window $`(M, M_1, \Phi, \Phi_1)` over the frame attached to a display. -/
def toWindow : F.toRelativeDisplayFrame.Window D where
  submodule := D.submodule
  nonempty_normalDecomposition := ⟨D.exists_normalDecomposition.choose⟩
  finite := inferInstance
  projective := inferInstance
  frobenius := toRelativeSemilinearMap D.frobenius
  divFrobenius := toRelativeSemilinearMap D.divFrobenius
  divFrobenius_smul a y h := by simpa [toRelativeSemilinearMap] using D.divFrobenius_smul a y h
  span_range_divFrobenius := D.span_range_divFrobenius

@[simp]
theorem toWindow_submodule : D.toWindow.submodule = D.submodule :=
  (rfl)

@[simp]
theorem toWindow_frobenius (y : D) : D.toWindow.frobenius y = D.frobenius y :=
  (rfl)

@[simp]
theorem toWindow_divFrobenius (x : D) (hx : x ∈ D.toWindow.submodule) :
    D.toWindow.divFrobenius ⟨x, hx⟩ = D.divFrobenius ⟨x, D.toWindow_submodule ▸ hx⟩ :=
  (rfl)

/-- The display attached to a window over the frame whose submodule is that of a normal pair. Its
body is exposed so that the display's underlying module is $`M` by definition. -/
@[expose]
def ofWindow (X : NormalPair.{u, u} I) (W : F.toRelativeDisplayFrame.Window X)
    (hW : W.submodule = X.submodule) : F.Display :=
  ofDivFrobenius X
    { toFun x := W.divFrobenius (Submodule.inclusion hW.ge x)
      map_add' x y := by simp
      map_smul' s x := by simp }
    { toFun := W.frobenius
      map_add' := map_add W.frobenius
      map_smul' s y := by simp }
    (fun a y hy ↦ (W.divFrobenius_smul a y (hW.ge hy)).trans (by simp))
    (by
      have hinc : Function.Surjective (Submodule.inclusion hW.ge) := fun x ↦
        ⟨⟨x, hW ▸ x.property⟩, rfl⟩
      rw [← W.span_range_divFrobenius]
      exact congrArg (Submodule.span S) (hinc.range_comp W.divFrobenius))

section ofWindow

variable (X : NormalPair.{u, u} I) (W : F.toRelativeDisplayFrame.Window X)
  (hW : W.submodule = X.submodule)

@[simp]
theorem ofWindow_toNormalPair : (ofWindow X W hW).toNormalPair = X :=
  (rfl)

@[simp]
theorem ofWindow_frobenius (y : X) : (ofWindow X W hW).frobenius y = W.frobenius y :=
  ofDivFrobenius_frobenius X _ _ _ _ y

@[simp]
theorem ofWindow_divFrobenius (x : X.submodule) :
    (ofWindow X W hW).divFrobenius x = W.divFrobenius ⟨x, hW.ge x.property⟩ :=
  ofDivFrobenius_divFrobenius X _ _ _ _ x

/-- The window of the display of a window is the window. -/
@[simp]
theorem toWindow_ofWindow : (ofWindow X W hW).toWindow = W :=
  RelativeDisplayFrame.Window.ext ((toWindow_submodule _).trans hW.symm) fun x hx ↦
    (toWindow_divFrobenius _ x hx).trans (ofWindow_divFrobenius X W hW ⟨x, _⟩)

end ofWindow

/-- The display of the window of a display is the display. -/
@[simp]
theorem ofWindow_toWindow : ofWindow D.toNormalPair D.toWindow D.toWindow_submodule = D := by
  refine Eq.trans ?_ D.ofDivFrobenius_divFrobenius_frobenius
  unfold ofWindow
  -- The divided Frobenius and Frobenius of `D.toWindow` are those of `D` by definition.
  congr 1

/-! ### Morphisms of displays -/

/-- A _morphism of displays_ $`(M, M_1, \Psi) \to (M', M_1', \Psi')`: a morphism $`f` of normal
pairs with $`f \circ \Psi = \Psi' \circ \tau(f)`. -/
structure Hom (D D' : F.Display) extends NormalPair.Hom D.toNormalPair D'.toNormalPair where
  /-- $`f \circ \Psi = \Psi' \circ \tau(f)`. -/
  comp_tildeEquiv : toLinearMap ∘ₗ D.tildeEquiv.toLinearMap =
    D'.tildeEquiv.toLinearMap ∘ₗ Tilde.map F toLinearMap le_comap

variable {D} {D' D'' : F.Display}

/-- Two morphisms of displays with the same underlying linear map are equal. -/
@[ext]
theorem Hom.ext {f g : Hom D D'} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  obtain ⟨⟨f, _⟩, _⟩ := f
  obtain ⟨⟨g, _⟩, _⟩ := g
  obtain rfl : f = g := h
  rfl

/-- A linear map $`f : M \to M'` carrying $`M_1` into $`M_1'` commutes with $`\Psi` exactly when it
commutes with the divided Frobenius: $`\Phi_1'(f(x)) = f(\Phi_1(x))` for $`x \in M_1`. Such a map
then also commutes with $`\Phi` ({forward}`TauCeti.DisplayFrame.Display.Hom.map_frobenius`). -/
theorem comp_tildeEquiv_eq_iff (f : D →ₗ[S] D') (hf : D.submodule ≤ D'.submodule.comap f) :
    f ∘ₗ D.tildeEquiv.toLinearMap = D'.tildeEquiv.toLinearMap ∘ₗ Tilde.map F f hf ↔
      ∀ x : D.submodule, D'.divFrobenius ⟨f x, hf x.property⟩ = f (D.divFrobenius x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ Tilde.hom_ext F _ (fun x ↦ by simp [h]) (fun y ↦ ?_)⟩
  · simpa using (LinearMap.congr_fun h (Tilde.mk₁ F D.submodule x)).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tildeEquiv_mk, Tilde.map_mk]
  refine F.eq_of_forall_divFrobenius_smul_eq fun a ↦ ?_
  have hy := D.smul_top_le (Submodule.smul_mem_smul a.property (Submodule.mem_top (x := y)))
  have hfy := D'.smul_top_le (Submodule.smul_mem_smul a.property (Submodule.mem_top (x := f y)))
  rw [← map_smul, ← D.divFrobenius_smul a y hy, ← h, ← D'.divFrobenius_smul a _ hfy]
  simp

namespace Hom

/-- A morphism of displays commutes with the divided Frobenius. -/
@[simp]
theorem map_divFrobenius (f : Hom D D') (x : D.submodule) :
    f.toLinearMap (D.divFrobenius x) = D'.divFrobenius ⟨f.toLinearMap x, f.le_comap x.property⟩ :=
  ((comp_tildeEquiv_eq_iff _ f.le_comap).mp f.comp_tildeEquiv x).symm

/-- A morphism of displays commutes with the Frobenius. -/
@[simp]
theorem map_frobenius (f : Hom D D') (y : D) :
    f.toLinearMap (D.frobenius y) = D'.frobenius (f.toLinearMap y) := by
  simpa using LinearMap.congr_fun f.comp_tildeEquiv (Tilde.mk F D.submodule y)

variable (D) in
/-- The identity morphism of a display. -/
protected def id : Hom D D where
  toLinearMap := LinearMap.id
  le_comap _ hx := hx
  comp_tildeEquiv := by
    rw [comp_tildeEquiv_eq_iff]
    simp

/-- The composite of two morphisms of displays. -/
def comp (g : Hom D' D'') (f : Hom D D') : Hom D D'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  le_comap _ hx := g.le_comap (f.le_comap hx)
  comp_tildeEquiv := by
    rw [comp_tildeEquiv_eq_iff]
    intro x
    simp only [LinearMap.comp_apply, map_divFrobenius]

/-- A morphism of displays whose underlying linear map has a two-sided inverse {lean}`g` that is a
morphism of normal pairs has {lean}`g` as an inverse morphism of displays: {lean}`g` commutes with
the divided Frobenius. -/
def inv (f : Hom D D') (g : NormalPair.Hom D'.toNormalPair D.toNormalPair)
    (hgf : g.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id)
    (hfg : f.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id) : Hom D' D where
  toHom := g
  comp_tildeEquiv := (comp_tildeEquiv_eq_iff _ _).mpr fun x ↦ by
    let y : D.submodule := ⟨g.toLinearMap x, g.le_comap x.property⟩
    have hy : (⟨f.toLinearMap y, f.le_comap y.property⟩ : D'.submodule) = x :=
      Subtype.ext (LinearMap.congr_fun hfg x)
    calc D.divFrobenius y = g.toLinearMap (f.toLinearMap (D.divFrobenius y)) :=
          (LinearMap.congr_fun hgf _).symm
      _ = g.toLinearMap (D'.divFrobenius x) := by rw [map_divFrobenius f y, hy]

@[simp]
theorem inv_toLinearMap (f : Hom D D') (g : NormalPair.Hom D'.toNormalPair D.toNormalPair)
    (hgf : g.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id)
    (hfg : f.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id) :
    (f.inv g hgf hfg).toLinearMap = g.toLinearMap :=
  (rfl)

variable (D) in
@[simp]
theorem id_toLinearMap : (Hom.id D).toLinearMap = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_toLinearMap (g : Hom D' D'') (f : Hom D D') :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  (rfl)

end Hom

instance : Category F.Display where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := Hom.ext (by simp)
  comp_id _ := Hom.ext (by simp)
  assoc _ _ _ := Hom.ext (by simp [LinearMap.comp_assoc])

/-- Two morphisms of displays with the same underlying linear map are equal. -/
@[ext]
theorem hom_ext {f g : D ⟶ D'} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h

@[simp]
theorem id_toLinearMap (D : F.Display) : (𝟙 D : D ⟶ D).toLinearMap = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_toLinearMap (f : D ⟶ D') (g : D' ⟶ D'') :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  (rfl)

variable (D D') in
/-- Morphisms of displays are the homomorphisms of the associated windows. -/
def homEquiv : (D ⟶ D') ≃ RelativeDisplayFrame.Window.Hom D.toWindow D'.toWindow where
  toFun f := ⟨f.toLinearMap, f.le_comap, fun x ↦ (f.map_divFrobenius x).symm⟩
  invFun g := ⟨⟨g.toLinearMap, g.map_mem'⟩, (comp_tildeEquiv_eq_iff _ _).mpr g.map_divFrobenius⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem homEquiv_apply (f : D ⟶ D') (y : D) : homEquiv D D' f y = f.toLinearMap y :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply_toLinearMap
    (g : RelativeDisplayFrame.Window.Hom D.toWindow D'.toWindow) :
    ((homEquiv D D').symm g).toLinearMap = g.toLinearMap :=
  (rfl)

variable (D) in
/-- {name}`TauCeti.DisplayFrame.Display.homEquiv` sends the identity of a display to the identity of
its window. -/
@[simp]
theorem homEquiv_id : homEquiv D D (𝟙 D) = RelativeDisplayFrame.Window.Hom.id D.toWindow :=
  RelativeDisplayFrame.Window.Hom.ext fun _ ↦ by simp

/-- {name}`TauCeti.DisplayFrame.Display.homEquiv` sends a composite of displays to the composite of
the window homomorphisms. -/
@[simp]
theorem homEquiv_comp (f : D ⟶ D') (g : D' ⟶ D'') :
    homEquiv D D'' (f ≫ g) = (homEquiv D' D'' g).comp (homEquiv D D' f) :=
  RelativeDisplayFrame.Window.Hom.ext fun _ ↦ by simp

variable (F) in
/-- The forgetful functor $`(M, M_1, \Psi) \mapsto (M, M_1)` from displays to normal pairs. -/
@[expose, simps]
def forget : F.Display ⥤ NormalPair.{u, u} I where
  obj D := D.toNormalPair
  map f := f.toHom

instance : (forget F).Faithful where
  map_injective h := hom_ext (congrArg NormalPair.Hom.toLinearMap h)

/-- A morphism of displays that is an isomorphism of normal pairs is an isomorphism of displays,
with inverse {name}`TauCeti.DisplayFrame.Display.Hom.inv`. -/
instance : (forget F).ReflectsIsomorphisms where
  reflects {D D'} f hf := by
    obtain ⟨g, hgf, hfg⟩ := hf.out
    have hgf' := congrArg NormalPair.Hom.toLinearMap hgf
    have hfg' := congrArg NormalPair.Hom.toLinearMap hfg
    simp only [NormalPair.id_toLinearMap, forget_map] at hgf' hfg'
    exact ⟨f.inv g hgf' hfg', hom_ext hgf', hom_ext hfg'⟩

/-- The isomorphism of displays given by an isomorphism {lean}`e` of the underlying normal pairs
with $`e \circ \Psi = \Psi' \circ \tau(e)`. -/
def isoMk (e : D.toNormalPair ≅ D'.toNormalPair)
    (he : e.hom.toLinearMap ∘ₗ D.tildeEquiv.toLinearMap =
      D'.tildeEquiv.toLinearMap ∘ₗ Tilde.map F e.hom.toLinearMap e.hom.le_comap) :
    D ≅ D' where
  hom := ⟨e.hom, he⟩
  inv := Hom.inv ⟨e.hom, he⟩ e.inv (congrArg NormalPair.Hom.toLinearMap e.hom_inv_id)
    (congrArg NormalPair.Hom.toLinearMap e.inv_hom_id)
  hom_inv_id := hom_ext (congrArg NormalPair.Hom.toLinearMap e.hom_inv_id)
  inv_hom_id := hom_ext (congrArg NormalPair.Hom.toLinearMap e.inv_hom_id)

@[simp]
theorem isoMk_hom_toLinearMap (e : D.toNormalPair ≅ D'.toNormalPair) (he) :
    (isoMk e he).hom.toLinearMap = e.hom.toLinearMap :=
  (rfl)

@[simp]
theorem isoMk_inv_toLinearMap (e : D.toNormalPair ≅ D'.toNormalPair) (he) :
    (isoMk e he).inv.toLinearMap = e.inv.toLinearMap :=
  (rfl)

end Display

/-! ### The rank-one displays -/

/-- The _étale display_ of a frame: the frame $`(S, I, \varphi, \varphi_1)` itself, with $`M = S`,
$`M_1 = I`, $`\Phi = \varphi` and $`\Phi_1 = \varphi_1`, on the normal pair $`(S, I)` with normal
decomposition $`S = 0 \oplus S`. In the contravariant normalization over the Dieudonné frame of a
complete Noetherian local ring with perfect residue field of characteristic {lean}`p` it is the
display of $`\mathbb{Q}_p/\mathbb{Z}_p`. Its body is exposed so that the underlying module is
{lean}`S` by definition. -/
@[expose]
def etaleDisplay : F.Display :=
  .ofWindow
    { carrier := S
      submodule := I
      exists_normalDecomposition := by
        refine ⟨.ofIsCompl isCompl_bot_top ?_, ?_⟩
        · rw [bot_sup_eq, Ideal.smul_eq_mul, Ideal.mul_top]
        rw [Submodule.NormalDecomposition.ofIsCompl_L, Submodule.NormalDecomposition.ofIsCompl_T]
        exact ⟨inferInstance, inferInstance, .of_equiv Submodule.topEquiv.symm, inferInstance⟩ }
    F.toRelativeDisplayFrame.toWindow F.toRelativeDisplayFrame.toWindow_submodule

@[simp]
theorem etaleDisplay_submodule : F.etaleDisplay.submodule = I :=
  (rfl)

@[simp]
theorem etaleDisplay_frobenius (s : S) : F.etaleDisplay.frobenius s = F.frobenius s := by
  refine (Display.ofWindow_frobenius _ _ _ _).trans ?_
  exact (F.toRelativeDisplayFrame.toWindow_frobenius s).trans
    (DFunLike.congr_fun F.toRelativeDisplayFrame_frobenius s)

@[simp]
theorem etaleDisplay_divFrobenius (a : I) : F.etaleDisplay.divFrobenius a = F.divFrobenius a := by
  refine (Display.ofWindow_divFrobenius _ _ _ _).trans ?_
  exact (F.toRelativeDisplayFrame.toWindow_divFrobenius a _).trans
    (F.toRelativeDisplayFrame_divFrobenius a)

/-- The _multiplicative display_ of a frame: $`M = M_1 = S` with $`\Phi_1 = \varphi` and
$`\Phi = \theta \varphi`, for $`\theta` the frame constant, on the normal pair $`(S, S)` with normal
decomposition $`S = S \oplus 0`. The relation $`\Phi_1 (a \cdot y) = \varphi_1 a \cdot \Phi y` is
the frame relation $`\varphi a = \theta \varphi_1 a`. In the contravariant normalization over the
Dieudonné frame of a complete Noetherian local ring with perfect residue field of characteristic
{lean}`p` it is the display of $`\mu_{p^{\infty}}`. Its body is exposed so that the underlying
module is {lean}`S` by definition. -/
@[expose]
def multiplicativeDisplay : F.Display :=
  .ofDivFrobenius
    { carrier := S
      submodule := ⊤
      exists_normalDecomposition := by
        refine ⟨.top, ?_⟩
        rw [Submodule.NormalDecomposition.top_L, Submodule.NormalDecomposition.top_T]
        exact ⟨.of_equiv Submodule.topEquiv.symm, inferInstance, inferInstance, inferInstance⟩ }
    (F.frobenius.toSemilinearMap ∘ₛₗ (⊤ : Submodule S S).subtype)
    (F.constant • F.frobenius.toSemilinearMap)
    (fun a y _ ↦ by simp [F.frobenius_eq_constant_mul, mul_left_comm, mul_assoc])
    (eq_top_iff.mpr fun s _ ↦ by
      have h1 : (1 : S) ∈ Set.range (F.frobenius.toSemilinearMap ∘ₛₗ (⊤ : Submodule S S).subtype) :=
        ⟨⟨1, trivial⟩, by simp⟩
      simpa using Submodule.smul_mem _ s (Submodule.subset_span h1))

@[simp]
theorem multiplicativeDisplay_submodule : F.multiplicativeDisplay.submodule = ⊤ :=
  (rfl)

@[simp]
theorem multiplicativeDisplay_frobenius (s : S) :
    F.multiplicativeDisplay.frobenius s = F.constant * F.frobenius s := by
  refine (Display.ofDivFrobenius_frobenius _ _ _ _ _ _).trans ?_
  -- `(θ • φ) s` is `θ * φ s` by definition.
  rfl

@[simp]
theorem multiplicativeDisplay_divFrobenius (x : F.multiplicativeDisplay.submodule) :
    F.multiplicativeDisplay.divFrobenius x = F.frobenius x.val := by
  -- `φ ∘ (⊤ ↪ S)` applied to `x` is `φ x` by definition.
  exact Display.ofDivFrobenius_divFrobenius _ _ _ _ _ _

end DisplayFrame

end TauCeti
