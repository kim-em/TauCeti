/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullbacks of C⋆-algebras

For $`\star`-homomorphisms $`\varphi \colon A \to C` and $`\psi \colon B \to C` of complex
C⋆-algebras, the pullback {forward_lean}`TauCeti.CStarPullback φ ψ` is the closed
$`\star`-subalgebra $`\{(a, b) \in A \times B \mid \varphi(a) = \psi(b)\}` of the product,
with the supremum norm $`\|(a, b)\| = \max \|a\| \|b\|`.
It is the C⋆-algebra underlying mapping cones (where $`B` is the
cone of $`C` and $`\psi : B \to C` is evaluation at $`1`) and the pullback Mayer–Vietoris sequence
of operator $`K`-theory.

The carrier, {forward (full := TauCeti.CStarPullback.lift)}`lift`,
{forward (full := TauCeti.CStarPullback.map)}`map` and the kernel identification generalize, from
evaluation at $`1` on the cone to an arbitrary second leg, the mapping-cone construction of the Tau
Ceti contributors in https://github.com/TauCetiProject/TauCeti/pull/41355 (paths, cones,
suspensions, mapping cones and homotopies of C⋆-algebras).

## Main declarations

* {forward}`TauCeti.CStarPullback`: the pullback C⋆-algebra, with coordinates
  {forward (full := TauCeti.CStarPullback.fst)}`fst`,
  {forward (full := TauCeti.CStarPullback.snd)}`snd`, the defining equation
  {forward (full := TauCeti.CStarPullback.condition)}`CStarPullback.condition`, projections
  {forward (full := TauCeti.CStarPullback.fstHom)}`CStarPullback.fstHom`,
  {forward (full := TauCeti.CStarPullback.sndHom)}`sndHom`, and its C⋆-algebra order.
* {forward}`TauCeti.CStarPullback.lift`,
  {forward (full := TauCeti.CStarPullback.lift_unique)}`lift_unique`,
  {forward (full := TauCeti.CStarPullback.hom_ext)}`hom_ext`: the universal property of the pullback
  among non-unital $`\star`-algebras over $`\mathbb{C}`.
* {forward}`TauCeti.CStarPullback.map`, {forward (full := TauCeti.CStarPullback.map_id)}`map_id`,
  {forward (full := TauCeti.CStarPullback.map_comp)}`map_comp`: functoriality for commuting
  diagrams.
* {forward}`TauCeti.CStarPullback.swap`: the $`\star`-isomorphism exchanging the two legs.
* {forward}`TauCeti.CStarPullback.inr`,
  {forward (full := TauCeti.CStarPullback.mem_range_inr_iff)}`mem_range_inr_iff`,
  {forward (full := TauCeti.CStarPullback.equivKerFstHom)}`equivKerFstHom`: the kernel of the first
  projection is $`\ker \psi`, embedded by $`b \mapsto (0, b)`.
* {forward}`TauCeti.CStarPullback.fstHom_surjective`,
  {forward (full := TauCeti.CStarPullback.quotientKerFstHomEquiv)}`quotientKerFstHomEquiv`: when
  $`\psi` is surjective, the first projection is surjective, which gives the extension
  $`0 \to \ker \psi \to A \times_C B \to A \to 0`.
-/

public section

noncomputable section

open scoped CStarAlgebra

namespace NonUnitalStarAlgHom

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
  [NonUnitalNonAssocSemiring C] [Module R C] [Star C]

/-- The $`\star`-subalgebra $`\{(a, b) \in A \times B \mid \varphi(a) = \psi(b)\}` underlying the
pullback of {lean}`φ : A →⋆ₙₐ[R] C` and {lean}`ψ : B →⋆ₙₐ[R] C`. -/
def pullbackSubalgebra (φ : A →⋆ₙₐ[R] C) (ψ : B →⋆ₙₐ[R] C) :
    NonUnitalStarSubalgebra R (A × B) :=
  equalizer (φ.comp (fst R A B)) (ψ.comp (snd R A B))

@[simp]
theorem mem_pullbackSubalgebra (φ : A →⋆ₙₐ[R] C) (ψ : B →⋆ₙₐ[R] C) (p : A × B) :
    p ∈ pullbackSubalgebra φ ψ ↔ φ p.1 = ψ p.2 := Iff.rfl

/-- The pullback $`\star`-subalgebra of continuous maps into a Hausdorff space is closed. -/
theorem isClosed_pullbackSubalgebra [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space C] {φ : A →⋆ₙₐ[R] C} {ψ : B →⋆ₙₐ[R] C} (hφ : Continuous φ)
    (hψ : Continuous ψ) : IsClosed (pullbackSubalgebra φ ψ : Set (A × B)) :=
  isClosed_eq (hφ.comp continuous_fst) (hψ.comp continuous_snd)

end NonUnitalStarAlgHom

namespace TauCeti

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The pullback C⋆-algebra $`\{(a, b) \in A \times B \mid \varphi(a) = \psi(b)\}` of
{lean}`φ : A →⋆ₙₐ[ℂ] C` and {lean}`ψ : B →⋆ₙₐ[ℂ] C`. -/
@[expose] def CStarPullback (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) : Type _ :=
  NonUnitalStarAlgHom.pullbackSubalgebra φ ψ

namespace CStarPullback

instance instNonUnitalCStarAlgebra (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) :
    NonUnitalCStarAlgebra (CStarPullback φ ψ) :=
  haveI := NonUnitalStarAlgHom.isClosed_pullbackSubalgebra (map_continuous φ) (map_continuous ψ)
  inferInstanceAs (NonUnitalCStarAlgebra (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

instance instNonUnitalCommCStarAlgebra {A B C : Type*} [NonUnitalCommCStarAlgebra A]
    [NonUnitalCommCStarAlgebra B] [NonUnitalCommCStarAlgebra C] (φ : A →⋆ₙₐ[ℂ] C)
    (ψ : B →⋆ₙₐ[ℂ] C) : NonUnitalCommCStarAlgebra (CStarPullback φ ψ) :=
  haveI := NonUnitalStarAlgHom.isClosed_pullbackSubalgebra (map_continuous φ) (map_continuous ψ)
  inferInstanceAs (NonUnitalCommCStarAlgebra (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

/-- The C⋆-algebra order on {lean}`CStarPullback φ ψ`: an element is nonnegative if and only if it
is self-adjoint with nonnegative spectrum, equivalently of the form
$`\operatorname{star}(x) \cdot x`. -/
instance instPartialOrder (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) :
    PartialOrder (CStarPullback φ ψ) :=
  CStarAlgebra.spectralOrder _

/-- {lean}`CStarPullback φ ψ` is a star-ordered ring for its C⋆-algebra order. -/
instance instStarOrderedRing (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) :
    StarOrderedRing (CStarPullback φ ψ) :=
  CStarAlgebra.spectralOrderedRing _

section Basic

variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}

/-- The first coordinate of an element of the pullback. -/
def fst (x : CStarPullback φ ψ) : A := x.val.1

/-- The second coordinate of an element of the pullback. -/
def snd (x : CStarPullback φ ψ) : B := x.val.2

/-- The defining equation {lean}`φ x.fst = ψ x.snd` of the pullback. -/
theorem condition (x : CStarPullback φ ψ) : φ x.fst = ψ x.snd := x.property

@[ext]
theorem ext {x y : CStarPullback φ ψ} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

variable (φ ψ) in
/-- The element $`(a, b)` of the pullback, for {lean}`φ a = ψ b`. -/
def mk (a : A) (b : B) (h : φ a = ψ b) : CStarPullback φ ψ := ⟨(a, b), h⟩

@[simp] theorem fst_mk (a : A) (b : B) (h : φ a = ψ b) : (mk φ ψ a b h).fst = a := (rfl)

@[simp] theorem snd_mk (a : A) (b : B) (h : φ a = ψ b) : (mk φ ψ a b h).snd = b := (rfl)

@[simp] theorem mk_fst_snd (x : CStarPullback φ ψ) : mk φ ψ x.fst x.snd x.condition = x := (rfl)

@[simp] theorem fst_zero : (0 : CStarPullback φ ψ).fst = 0 := (rfl)
@[simp] theorem snd_zero : (0 : CStarPullback φ ψ).snd = 0 := (rfl)
@[simp] theorem fst_add (x y : CStarPullback φ ψ) : (x + y).fst = x.fst + y.fst := (rfl)
@[simp] theorem snd_add (x y : CStarPullback φ ψ) : (x + y).snd = x.snd + y.snd := (rfl)
@[simp] theorem fst_neg (x : CStarPullback φ ψ) : (-x).fst = -x.fst := (rfl)
@[simp] theorem snd_neg (x : CStarPullback φ ψ) : (-x).snd = -x.snd := (rfl)
@[simp] theorem fst_sub (x y : CStarPullback φ ψ) : (x - y).fst = x.fst - y.fst := (rfl)
@[simp] theorem snd_sub (x y : CStarPullback φ ψ) : (x - y).snd = x.snd - y.snd := (rfl)
@[simp] theorem fst_mul (x y : CStarPullback φ ψ) : (x * y).fst = x.fst * y.fst := (rfl)
@[simp] theorem snd_mul (x y : CStarPullback φ ψ) : (x * y).snd = x.snd * y.snd := (rfl)
@[simp] theorem fst_smul (c : ℂ) (x : CStarPullback φ ψ) : (c • x).fst = c • x.fst := (rfl)
@[simp] theorem snd_smul (c : ℂ) (x : CStarPullback φ ψ) : (c • x).snd = c • x.snd := (rfl)
@[simp] theorem fst_star (x : CStarPullback φ ψ) : (star x).fst = star x.fst := (rfl)
@[simp] theorem snd_star (x : CStarPullback φ ψ) : (star x).snd = star x.snd := (rfl)

/-- The norm of the pullback is the supremum norm of the two coordinates. -/
theorem norm_eq (x : CStarPullback φ ψ) : ‖x‖ = max ‖x.fst‖ ‖x.snd‖ := Prod.norm_def _

theorem continuous_fst : Continuous (fst : CStarPullback φ ψ → A) :=
  _root_.continuous_fst.comp continuous_subtypeVal

theorem continuous_snd : Continuous (snd : CStarPullback φ ψ → B) :=
  _root_.continuous_snd.comp continuous_subtypeVal

/-- A map into the pullback is continuous if and only if both coordinates are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → CStarPullback φ ψ} :
    Continuous g ↔ Continuous (fun x => (g x).fst) ∧ Continuous (fun x => (g x).snd) :=
  Topology.IsInducing.subtypeVal.continuous_iff.trans continuous_prodMk

variable (φ ψ)

/-- The first projection $`A \times_C B \to A`, a non-unital $`\star`-homomorphism over
$`\mathbb{C}`. -/
def fstHom : CStarPullback φ ψ →⋆ₙₐ[ℂ] A :=
  (NonUnitalStarAlgHom.fst ℂ A B).comp
    (NonUnitalStarSubalgebraClass.subtype (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

/-- The second projection $`A \times_C B \to B`, a non-unital $`\star`-homomorphism over
$`\mathbb{C}`. -/
def sndHom : CStarPullback φ ψ →⋆ₙₐ[ℂ] B :=
  (NonUnitalStarAlgHom.snd ℂ A B).comp
    (NonUnitalStarSubalgebraClass.subtype (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

@[simp] theorem fstHom_apply (x : CStarPullback φ ψ) : fstHom φ ψ x = x.fst := (rfl)

@[simp] theorem sndHom_apply (x : CStarPullback φ ψ) : sndHom φ ψ x = x.snd := (rfl)

/-- The pullback square commutes: {lean}`φ.comp (fstHom φ ψ) = ψ.comp (sndHom φ ψ)`. -/
theorem comp_fstHom_eq : φ.comp (fstHom φ ψ) = ψ.comp (sndHom φ ψ) :=
  NonUnitalStarAlgHom.ext condition

variable {φ ψ} in
@[simp] theorem fst_sum {ι : Type*} (s : Finset ι) (f : ι → CStarPullback φ ψ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (fstHom φ ψ) f s

variable {φ ψ} in
@[simp] theorem snd_sum {ι : Type*} (s : Finset ι) (f : ι → CStarPullback φ ψ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (sndHom φ ψ) f s

end Basic

section Lift

variable {D : Type*} [NonUnitalNonAssocSemiring D] [Module ℂ D] [Star D]
variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}

variable (φ ψ) in
/-- The universal property of the pullback: $`\star`-homomorphisms {lean}`α : D →⋆ₙₐ[ℂ] A` and
{lean}`β : D →⋆ₙₐ[ℂ] B` with $`\varphi \circ \alpha = \psi \circ \beta` factor through
{lean}`CStarPullback φ ψ`. -/
def lift (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B) (h : φ.comp α = ψ.comp β) :
    D →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  (α.prod β).codRestrict (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ) (DFunLike.congr_fun h)

@[simp] theorem fst_lift_apply (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B) (h : φ.comp α = ψ.comp β)
    (d : D) : (lift φ ψ α β h d).fst = α d := (rfl)

@[simp] theorem snd_lift_apply (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B) (h : φ.comp α = ψ.comp β)
    (d : D) : (lift φ ψ α β h d).snd = β d := (rfl)

@[simp] theorem fstHom_comp_lift (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B)
    (h : φ.comp α = ψ.comp β) : (fstHom φ ψ).comp (lift φ ψ α β h) = α := (rfl)

@[simp] theorem sndHom_comp_lift (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B)
    (h : φ.comp α = ψ.comp β) : (sndHom φ ψ).comp (lift φ ψ α β h) = β := (rfl)

/-- Two $`\star`-homomorphisms into the pullback agreeing after both projections are equal. -/
theorem hom_ext {f g : D →⋆ₙₐ[ℂ] CStarPullback φ ψ}
    (h₁ : (fstHom φ ψ).comp f = (fstHom φ ψ).comp g)
    (h₂ : (sndHom φ ψ).comp f = (sndHom φ ψ).comp g) : f = g :=
  NonUnitalStarAlgHom.ext fun d => ext (DFunLike.congr_fun h₁ d) (DFunLike.congr_fun h₂ d)

/-- Uniqueness in the universal property: a $`\star`-homomorphism with projections {lean}`α` and
{lean}`β` is {lean}`lift φ ψ α β h`. -/
theorem lift_unique {α : D →⋆ₙₐ[ℂ] A} {β : D →⋆ₙₐ[ℂ] B} (h : φ.comp α = ψ.comp β)
    {f : D →⋆ₙₐ[ℂ] CStarPullback φ ψ} (h₁ : (fstHom φ ψ).comp f = α)
    (h₂ : (sndHom φ ψ).comp f = β) : f = lift φ ψ α β h :=
  hom_ext h₁ h₂

@[simp] theorem lift_fstHom_sndHom :
    lift φ ψ (fstHom φ ψ) (sndHom φ ψ) (comp_fstHom_eq φ ψ) = .id ℂ (CStarPullback φ ψ) := (rfl)

end Lift

section Map

variable {A' B' C' : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  [NonUnitalCStarAlgebra C']
variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C} {φ' : A' →⋆ₙₐ[ℂ] C'} {ψ' : B' →⋆ₙₐ[ℂ] C'}

/-- The $`\star`-homomorphism of pullbacks induced by $`\alpha : A \to A'` and $`\beta : B \to B'`
over $`\gamma : C \to C'`, when $`\varphi' \circ \alpha = \gamma \circ \varphi` and
$`\psi' \circ \beta = \gamma \circ \psi`. -/
def map (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    CStarPullback φ ψ →⋆ₙₐ[ℂ] CStarPullback φ' ψ' :=
  lift φ' ψ' (α.comp (fstHom φ ψ)) (β.comp (sndHom φ ψ)) <| NonUnitalStarAlgHom.ext fun x =>
    (DFunLike.congr_fun hφ x.fst).trans <|
      (congrArg γ x.condition).trans (DFunLike.congr_fun hψ x.snd).symm

@[simp] theorem fst_map_apply (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) (x : CStarPullback φ ψ) :
    (map α β γ hφ hψ x).fst = α x.fst := (rfl)

@[simp] theorem snd_map_apply (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) (x : CStarPullback φ ψ) :
    (map α β γ hφ hψ x).snd = β x.snd := (rfl)

@[simp] theorem fstHom_comp_map (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    (fstHom φ' ψ').comp (map α β γ hφ hψ) = α.comp (fstHom φ ψ) := (rfl)

@[simp] theorem sndHom_comp_map (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    (sndHom φ' ψ').comp (map α β γ hφ hψ) = β.comp (sndHom φ ψ) := (rfl)

@[simp] theorem map_id :
    map (φ := φ) (ψ := ψ) (.id ℂ A) (.id ℂ B) (.id ℂ C) rfl rfl = .id ℂ (CStarPullback φ ψ) :=
  (rfl)

theorem map_comp {A'' B'' C'' : Type*} [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra B'']
    [NonUnitalCStarAlgebra C''] {φ'' : A'' →⋆ₙₐ[ℂ] C''} {ψ'' : B'' →⋆ₙₐ[ℂ] C''}
    (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (α' : A' →⋆ₙₐ[ℂ] A'') (β' : B' →⋆ₙₐ[ℂ] B'') (γ' : C' →⋆ₙₐ[ℂ] C'')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ)
    (hφ' : φ''.comp α' = γ'.comp φ') (hψ' : ψ''.comp β' = γ'.comp ψ') :
    map (α'.comp α) (β'.comp β) (γ'.comp γ)
        (NonUnitalStarAlgHom.ext fun a =>
          (DFunLike.congr_fun hφ' (α a)).trans (congrArg γ' (DFunLike.congr_fun hφ a)))
        (NonUnitalStarAlgHom.ext fun b =>
          (DFunLike.congr_fun hψ' (β b)).trans (congrArg γ' (DFunLike.congr_fun hψ b))) =
      (map α' β' γ' hφ' hψ').comp (map α β γ hφ hψ) :=
  (rfl)

end Map

section Swap

variable (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)

/-- Exchanging the two legs identifies $`A \times_C B` with $`B \times_C A`. -/
def swap : CStarPullback φ ψ ≃⋆ₐ[ℂ] CStarPullback ψ φ where
  toFun x := mk ψ φ x.snd x.fst x.condition.symm
  invFun x := mk φ ψ x.snd x.fst x.condition.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem fst_swap_apply (x : CStarPullback φ ψ) : (swap φ ψ x).fst = x.snd := (rfl)

@[simp] theorem snd_swap_apply (x : CStarPullback φ ψ) : (swap φ ψ x).snd = x.fst := (rfl)

@[simp] theorem swap_symm : (swap φ ψ).symm = swap ψ φ := (rfl)

@[simp] theorem fstHom_comp_swap :
    (fstHom ψ φ).comp (swap φ ψ).toNonUnitalStarAlgHom = sndHom φ ψ := (rfl)

@[simp] theorem sndHom_comp_swap :
    (sndHom ψ φ).comp (swap φ ψ).toNonUnitalStarAlgHom = fstHom φ ψ := (rfl)

end Swap

section Extension

variable (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)

/-- The inclusion $`b \mapsto (0, b)` of $`\ker \psi` into the pullback. -/
def inr : TwoSidedIdeal.ker ψ →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  lift φ ψ 0 (TwoSidedIdeal.ker ψ).starAlgHom <| by
    ext b
    simpa using ((TwoSidedIdeal.mem_ker ψ).mp b.property).symm

@[simp] theorem fst_inr_apply (b : TwoSidedIdeal.ker ψ) : (inr φ ψ b).fst = 0 := (rfl)

@[simp] theorem snd_inr_apply (b : TwoSidedIdeal.ker ψ) : (inr φ ψ b).snd = b := by
  simp [inr]

@[simp] theorem fstHom_comp_inr : (fstHom φ ψ).comp (inr φ ψ) = 0 := (rfl)

theorem inr_injective : Function.Injective (inr φ ψ) := fun _ _ h =>
  Subtype.ext (by simpa using congrArg snd h)

variable {φ ψ} in
/-- If the first coordinate of an element of the pullback vanishes, its second coordinate lies in
the kernel of {lean}`ψ`. -/
theorem apply_snd_eq_zero_of_fst_eq_zero {x : CStarPullback φ ψ} (hx : x.fst = 0) :
    ψ x.snd = 0 := by
  rw [← x.condition, hx, map_zero]

/-- The range of {name}`inr` is the kernel of the first projection. -/
theorem mem_range_inr_iff {x : CStarPullback φ ψ} : x ∈ Set.range (inr φ ψ) ↔ x.fst = 0 :=
  ⟨fun ⟨b, hb⟩ => hb ▸ fst_inr_apply φ ψ b, fun hx =>
    ⟨⟨x.snd, (TwoSidedIdeal.mem_ker ψ).mpr (apply_snd_eq_zero_of_fst_eq_zero hx)⟩,
      ext hx.symm (by simp)⟩⟩

/-- The kernel of the first projection of the pullback is $`\star`-isomorphic to $`\ker \psi`. -/
def equivKerFstHom : TwoSidedIdeal.ker ψ ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (fstHom φ ψ) where
  toFun b := ⟨inr φ ψ b, (TwoSidedIdeal.mem_ker _).mpr rfl⟩
  invFun x := ⟨(x : CStarPullback φ ψ).snd, (TwoSidedIdeal.mem_ker ψ).mpr <|
    apply_snd_eq_zero_of_fst_eq_zero ((TwoSidedIdeal.mem_ker _).mp x.property)⟩
  left_inv b := Subtype.ext (by simp)
  right_inv x := Subtype.ext <| ext ((TwoSidedIdeal.mem_ker _).mp x.property).symm (by simp)
  map_mul' b₁ b₂ := Subtype.ext (map_mul (inr φ ψ) b₁ b₂)
  map_add' b₁ b₂ := Subtype.ext (map_add (inr φ ψ) b₁ b₂)
  map_smul' c b := Subtype.ext (map_smul (inr φ ψ) c b)
  map_star' b := Subtype.ext (map_star (inr φ ψ) b)

@[simp] theorem coe_equivKerFstHom_apply (b : TwoSidedIdeal.ker ψ) :
    (equivKerFstHom φ ψ b : CStarPullback φ ψ) = inr φ ψ b := (rfl)

@[simp] theorem coe_equivKerFstHom_symm_apply (x : TwoSidedIdeal.ker (fstHom φ ψ)) :
    ((equivKerFstHom φ ψ).symm x : B) = (x : CStarPullback φ ψ).snd := (rfl)

variable {ψ}

/-- When {lean}`ψ` is surjective, so is the first projection of the pullback. -/
theorem fstHom_surjective (hψ : Function.Surjective ψ) : Function.Surjective (fstHom φ ψ) :=
  fun a => let ⟨b, hb⟩ := hψ (φ a); ⟨mk φ ψ a b hb.symm, rfl⟩

/-- When {lean}`ψ` is surjective, the quotient of the pullback by the kernel of the first projection
is $`\star`-isomorphic to {lean}`A`. -/
def quotientKerFstHomEquiv (hψ : Function.Surjective ψ) :
    CStarPullback φ ψ ⧸ TwoSidedIdeal.ker (fstHom φ ψ) ≃⋆ₐ[ℂ] A :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective (fstHom_surjective φ hψ)

@[simp] theorem quotientKerFstHomEquiv_mk (hψ : Function.Surjective ψ) (x : CStarPullback φ ψ) :
    quotientKerFstHomEquiv φ hψ (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (fstHom φ ψ)) x) =
      x.fst :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk _ x

end Extension

end CStarPullback

end TauCeti

end
