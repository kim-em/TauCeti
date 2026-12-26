/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Cup
public import Mathlib.Topology.Category.TopCat.Limits.Products
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology with constant coefficients: pullback and the cross product

For a topological space $`X` and a commutative ring $`R`, the Čech cohomology $`H^n(X; R)` with
constant coefficients is the Čech cohomology {name}`TauCeti.Topology.cechCohomology` of the sheaf
$`R_X` of locally constant $`R`-valued functions ({forward}`TauCeti.Topology.constCechCohomology`).
A continuous map $`f : X \longrightarrow Y` pulls classes back,
$`f^* : H^n(Y; R) \longrightarrow H^n(X; R)`, through the morphism $`R_Y \longrightarrow f_* R_X`
that composes a locally constant function with $`f` ({forward}`TopCat.Hom.constCechPullback`).
Pullback is contravariantly functorial, $`(\mathbb{1}_X)^* = \mathbb{1}` and
$`(f \gg g)^* = g^* \gg f^*` ({forward}`TopCat.Hom.constCechPullback_id`,
{forward}`TopCat.Hom.constCechPullback_comp`, {forward}`TopCat.Hom.constCechPullback_comp_apply`),
and a homomorphism of graded algebras for the cup product
({forward}`TopCat.Hom.constCechPullback_cechCohomologyCup`,
{forward}`TopCat.Hom.constCechPullback_cechCohomologyOne`).

The _cross product_ of classes $`a \in H^p(X_1; R)` and $`b \in H^q(X_2; R)` is

$`a \times b = \operatorname{pr}_1^* a \smile \operatorname{pr}_2^* b \in H^{p+q}(X_1 \times X_2; R)`

({forward}`TauCeti.Topology.cechCohomologyCross`), an $`R`-bilinear map. It satisfies the following
laws.

* *Naturality.* $`(f_1 \times f_2)^* (a \times b) = f_1^* a \times f_2^* b` for continuous maps
  $`f_1 : Z_1 \longrightarrow X_1` and $`f_2 : Z_2 \longrightarrow X_2`
  ({forward}`TauCeti.Topology.constCechPullback_prodMap_cechCohomologyCross`).
* *The cup product is the diagonal pullback.* For classes $`a`, $`b` on one space $`X` and the
  diagonal $`\Delta : X \longrightarrow X \times X`, $`\Delta^* (a \times b) = a \smile b`
  ({forward}`TauCeti.Topology.constCechPullback_diag_cechCohomologyCross`).
* *Unit.* $`a \times 1 = \operatorname{pr}_1^* a` and $`1 \times b = \operatorname{pr}_2^* b`
  ({forward}`TauCeti.Topology.cechCohomologyCross_cechCohomologyOne`,
  {forward}`TauCeti.Topology.cechCohomologyOne_cechCohomologyCross`).
* *Cup products.* $`(a \times b) \smile (c \times d) = (-1)^{q r} (a \smile c) \times (b \smile d)`
  for $`b` of degree $`q` and $`c` of degree $`r`
  ({forward}`TauCeti.Topology.cechCohomologyCup_cechCohomologyCross`).
* *Exchange of the factors.* For the factor exchange
  $`\tau : X_1 \times X_2 \longrightarrow X_2 \times X_1`,
  $`\tau^* (b \times a) = (-1)^{p q} a \times b`
  ({forward}`TauCeti.Topology.constCechPullback_prodSwap_cechCohomologyCross`).

These hold for arbitrary topological spaces: no separation, compactness or comparison with singular
cohomology is used.

## Main definitions

* {forward}`TauCeti.Topology.constCechCohomology` applied to $`X`, $`R` and $`n`: the Čech
  cohomology $`H^n(X; R)` with constant coefficients.
* {forward}`TopCat.Hom.constCechPullback` applied to $`f`, $`R` and $`n`: pullback along a
  continuous map.
* {forward}`TauCeti.Topology.cechCohomologyCross` applied to $`R`, $`p`, $`q`, $`n` and $`h`: the
  cross product.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.25 (tag 01FP), for the cup product on Čech
  cohomology.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.2, for the cross
  product $`a \times b = p_1^* a \smile p_2^* b` and the identity
  $`a \smile b = \Delta^* (a \times b)`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti.CategoryTheory
open TauCeti.Topology (PointOpenCover)

universe u

namespace TauCeti.Topology

/-- The Čech cohomology $`H^n(X; R)` of {lean}`X` with constant coefficients in a commutative ring
{lean}`R`: the Čech cohomology of the sheaf of locally constant {lean}`R`-valued functions, as an
{lean}`R`-module. -/
abbrev constCechCohomology (X : TopCat.{u}) (R : Type u) [CommRing R] (n : ℕ) : ModuleCat.{u} R :=
  (cechCohomology X (ModuleCat.{u} R) n).obj
    (TopCat.locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))

end TauCeti.Topology

open TauCeti.Topology (constCechCohomology)

namespace TopCat.Hom

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]

/-- Pullback $`f^* : H^n(Y; R) \longrightarrow H^n(X; R)` along a continuous map
$`f : X \longrightarrow Y` on Čech cohomology with constant coefficients, induced by composing
locally constant functions with {lean}`f`. -/
def constCechPullback (n : ℕ) : constCechCohomology Y R n ⟶ constCechCohomology X R n :=
  cechCohomologyPullback f n
    (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
      (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))

/-- The pullback with constant coefficients is the general pullback on Čech cohomology for the
morphism $`R_Y \longrightarrow f_* R_X` composing locally constant functions with {lean}`f`. -/
theorem constCechPullback_eq (n : ℕ) :
    f.constCechPullback R n = cechCohomologyPullback f n
      (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
        (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :=
  (rfl)

/-- *Pullback along the identity* is the identity. -/
@[simp]
theorem constCechPullback_id (n : ℕ) : constCechPullback (𝟙 X) R n = 𝟙 _ := by
  rw [constCechPullback_eq, locallyConstantAlgCatComap_id]
  exact cechCohomologyPullback_id n _

/-- *Pullback along a composite* is the composite of the pullbacks:
$`(f \gg g)^* = g^* \gg f^*`. -/
theorem constCechPullback_comp (g : Y ⟶ Z) (n : ℕ) :
    constCechPullback (f ≫ g) R n = g.constCechPullback R n ≫ f.constCechPullback R n := by
  rw [constCechPullback_eq, constCechPullback_eq, constCechPullback_eq,
    ← cechCohomologyPullback_comp, locallyConstantAlgCatComap_comp]
  refine congrArg (cechCohomologyPullback (f ≫ g) n) (NatTrans.ext (funext fun U ↦ ?_))
  simp

/-- *Pullback along a composite*, on elements: $`(f \gg g)^* x = f^* (g^* x)`. -/
@[simp]
theorem constCechPullback_comp_apply (g : Y ⟶ Z) (n : ℕ) (x : constCechCohomology Z R n) :
    (constCechPullback (f ≫ g) R n).hom x =
      (f.constCechPullback R n).hom ((g.constCechPullback R n).hom x) := by
  rw [constCechPullback_comp, ModuleCat.comp_apply]

/-- Pullback with constant coefficients preserves cup products:
$`f^* (x \smile y) = f^* x \smile f^* y`. -/
@[simp]
theorem constCechPullback_cechCohomologyCup {p q n : ℕ} (h : p + q = n)
    (x : constCechCohomology Y R p) (y : constCechCohomology Y R q) :
    (f.constCechPullback R n).hom
        (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (locallyConstantAlgCatPresheaf Y R) p q n h x y) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (locallyConstantAlgCatPresheaf X R) p q n h
        ((f.constCechPullback R p).hom x) ((f.constCechPullback R q).hom y) :=
  cechCohomologyPullback_cechCohomologyCup f _ h x y

/-- Pullback with constant coefficients preserves the unit class: $`f^* 1 = 1`. -/
@[simp]
theorem constCechPullback_cechCohomologyOne :
    (f.constCechPullback R 0).hom
        (cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (locallyConstantAlgCatPresheaf Y R)) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (locallyConstantAlgCatPresheaf X R) :=
  cechCohomologyPullback_cechCohomologyOne f _

end TopCat.Hom

namespace TauCeti.Topology

open TopCat.Hom

variable (R : Type u) [CommRing R]

variable {X₁ X₂ Z₁ Z₂ : TopCat.{u}}

/-- The *cross product*
$`a \times b = \operatorname{pr}_1^* a \smile \operatorname{pr}_2^* b \in H^n(X_1 \times X_2; R)` of
classes $`a \in H^p(X_1; R)` and $`b \in H^q(X_2; R)`, for $`p + q = n`, as an {lean}`R`-bilinear
map. -/
def cechCohomologyCross (p q n : ℕ) (h : p + q = n) :
    constCechCohomology X₁ R p →ₗ[R] constCechCohomology X₂ R q →ₗ[R]
      constCechCohomology (TopCat.of (X₁ × X₂)) R n :=
  (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) p q n h).compl₁₂
    (TopCat.prodFst.constCechPullback R p).hom (TopCat.prodSnd.constCechPullback R q).hom

/-- The cross product is the cup product of the pullbacks along the two projections. -/
theorem cechCohomologyCross_apply {p q n : ℕ} (h : p + q = n) (a : constCechCohomology X₁ R p)
    (b : constCechCohomology X₂ R q) :
    cechCohomologyCross R p q n h a b =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) p q n h
        ((TopCat.prodFst.constCechPullback R p).hom a)
        ((TopCat.prodSnd.constCechPullback R q).hom b) :=
  (rfl)

/-- *Naturality of the cross product.* For continuous maps $`f_1 : Z_1 \longrightarrow X_1` and
$`f_2 : Z_2 \longrightarrow X_2`, $`(f_1 \times f_2)^* (a \times b) = f_1^* a \times f_2^* b`. -/
@[simp]
theorem constCechPullback_prodMap_cechCohomologyCross (f₁ : Z₁ ⟶ X₁) (f₂ : Z₂ ⟶ X₂) {p q n : ℕ}
    (h : p + q = n) (a : constCechCohomology X₁ R p) (b : constCechCohomology X₂ R q) :
    ((TopCat.ofHom (f₁.hom.prodMap f₂.hom)).constCechPullback R n).hom
        (cechCohomologyCross R p q n h a b) =
      cechCohomologyCross R p q n h ((f₁.constCechPullback R p).hom a)
        ((f₂.constCechPullback R q).hom b) := by
  have h₁ : TopCat.ofHom (f₁.hom.prodMap f₂.hom) ≫ TopCat.prodFst = TopCat.prodFst ≫ f₁ := rfl
  have h₂ : TopCat.ofHom (f₁.hom.prodMap f₂.hom) ≫ TopCat.prodSnd = TopCat.prodSnd ≫ f₂ := rfl
  rw [cechCohomologyCross_apply, cechCohomologyCross_apply, constCechPullback_cechCohomologyCup,
    ← constCechPullback_comp_apply, ← constCechPullback_comp_apply, h₁, h₂,
    constCechPullback_comp_apply, constCechPullback_comp_apply]

/-- *The cup product is the diagonal pullback of the cross product.* For classes {lean}`a` and
{lean}`b` on one space {lean}`X` and the diagonal $`\Delta : X \longrightarrow X \times X`,
$`\Delta^* (a \times b) = a \smile b`. -/
@[simp]
theorem constCechPullback_diag_cechCohomologyCross {X : TopCat.{u}} {p q n : ℕ} (h : p + q = n)
    (a : constCechCohomology X R p) (b : constCechCohomology X R q) :
    ((TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.id X))).constCechPullback R n).hom
        (cechCohomologyCross R p q n h a b) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q n h a b := by
  have h₁ : TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.id X)) ≫ TopCat.prodFst =
      𝟙 X := rfl
  have h₂ : TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.id X)) ≫ TopCat.prodSnd =
      𝟙 X := rfl
  rw [cechCohomologyCross_apply, constCechPullback_cechCohomologyCup,
    ← constCechPullback_comp_apply, ← constCechPullback_comp_apply, h₁, h₂, constCechPullback_id,
    constCechPullback_id, ModuleCat.id_apply, ModuleCat.id_apply]

/-- *The unit is a right unit for the cross product.* $`a \times 1 = \operatorname{pr}_1^* a`. -/
@[simp]
theorem cechCohomologyCross_cechCohomologyOne {p : ℕ} (a : constCechCohomology X₁ R p) :
    cechCohomologyCross R p 0 p (add_zero p) a
        (cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (TopCat.locallyConstantAlgCatPresheaf X₂ R)) =
      (TopCat.prodFst.constCechPullback R p).hom a := by
  rw [cechCohomologyCross_apply, constCechPullback_cechCohomologyOne]
  exact cechCohomologyCup_cechCohomologyOne _ _ _ _

/-- *The unit is a left unit for the cross product.* $`1 \times b = \operatorname{pr}_2^* b`. -/
@[simp]
theorem cechCohomologyOne_cechCohomologyCross {q : ℕ} (b : constCechCohomology X₂ R q) :
    cechCohomologyCross R 0 q q (zero_add q)
        (cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (TopCat.locallyConstantAlgCatPresheaf X₁ R)) b =
      (TopCat.prodSnd.constCechPullback R q).hom b := by
  rw [cechCohomologyCross_apply, constCechPullback_cechCohomologyOne]
  exact cechCohomologyOne_cechCohomologyCup _ _ _ _

/-- *Cup products of cross products.* For $`a \in H^p(X_1; R)`, $`b \in H^q(X_2; R)`,
$`c \in H^r(X_1; R)` and $`d \in H^s(X_2; R)`,
$`(a \times b) \smile (c \times d) = (-1)^{q r} (a \smile c) \times (b \smile d)`. -/
theorem cechCohomologyCup_cechCohomologyCross {p q r s m k i j n : ℕ} (h₁ : p + q = m)
    (h₂ : r + s = k) (h₃ : m + k = n) (h₄ : p + r = i) (h₅ : q + s = j) (h₆ : i + j = n)
    (a : constCechCohomology X₁ R p) (b : constCechCohomology X₂ R q)
    (c : constCechCohomology X₁ R r) (d : constCechCohomology X₂ R s) :
    cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) m k n h₃
        (cechCohomologyCross R p q m h₁ a b) (cechCohomologyCross R r s k h₂ c d) =
      (-1 : ℤ) ^ (q * r) • cechCohomologyCross R i j n h₆
        (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (TopCat.locallyConstantAlgCatPresheaf X₁ R) p r i h₄ a c)
        (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (TopCat.locallyConstantAlgCatPresheaf X₂ R) q s j h₅ b d) := by
  rw [cechCohomologyCross_apply, cechCohomologyCross_apply, cechCohomologyCross_apply,
    constCechPullback_cechCohomologyCup, constCechPullback_cechCohomologyCup]
  generalize (TopCat.prodFst.constCechPullback R p).hom a = A
  generalize (TopCat.prodSnd.constCechPullback R q).hom b = B
  generalize (TopCat.prodFst.constCechPullback R r).hom c = C
  generalize (TopCat.prodSnd.constCechPullback R s).hom d = D
  -- `(A ⌣ B) ⌣ (C ⌣ D) = A ⌣ ((B ⌣ C) ⌣ D)`, then exchange `B` and `C`, then reassociate to
  -- `(A ⌣ C) ⌣ (B ⌣ D)`
  rw [cechCohomologyCup_assoc _ _ _ h₁ h₃ rfl (by omega : p + (q + k) = n),
    ← cechCohomologyCup_assoc _ _ _ rfl (by omega : q + r + s = q + k) h₂ rfl,
    cechCohomologyCup_locallyConstantAlgCatPresheaf_comm _ R (add_comm r q) rfl C B, map_zsmul,
    LinearMap.smul_apply, map_zsmul,
    cechCohomologyCup_assoc _ _ _ (add_comm r q) (by omega : q + r + s = q + k) h₅
      (by omega : r + j = q + k),
    ← cechCohomologyCup_assoc _ _ _ h₄ h₆ (by omega : r + j = q + k) (by omega : p + (q + k) = n),
    mul_comm r q]

/-- *Exchange of the factors.* For the factor exchange
$`\tau : X_1 \times X_2 \longrightarrow X_2 \times X_1` and classes $`a \in H^p(X_1; R)`,
$`b \in H^q(X_2; R)`, $`\tau^* (b \times a) = (-1)^{p q} a \times b`. -/
theorem constCechPullback_prodSwap_cechCohomologyCross {p q n : ℕ} (h : p + q = n)
    (h' : q + p = n) (a : constCechCohomology X₁ R p) (b : constCechCohomology X₂ R q) :
    ((TopCat.ofHom ContinuousMap.prodSwap :
        TopCat.of (X₁ × X₂) ⟶ TopCat.of (X₂ × X₁)).constCechPullback R n).hom
        (cechCohomologyCross R q p n h' b a) =
      (-1 : ℤ) ^ (p * q) • cechCohomologyCross R p q n h a b := by
  have h₁ : (TopCat.ofHom ContinuousMap.prodSwap : TopCat.of (X₁ × X₂) ⟶ TopCat.of (X₂ × X₁)) ≫
      TopCat.prodFst = TopCat.prodSnd := rfl
  have h₂ : (TopCat.ofHom ContinuousMap.prodSwap : TopCat.of (X₁ × X₂) ⟶ TopCat.of (X₂ × X₁)) ≫
      TopCat.prodSnd = TopCat.prodFst := rfl
  rw [cechCohomologyCross_apply, cechCohomologyCross_apply, constCechPullback_cechCohomologyCup,
    ← constCechPullback_comp_apply, ← constCechPullback_comp_apply, h₁, h₂]
  exact cechCohomologyCup_locallyConstantAlgCatPresheaf_comm _ R h h' _ _

end TauCeti.Topology
