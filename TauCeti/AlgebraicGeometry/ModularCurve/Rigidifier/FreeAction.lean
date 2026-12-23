/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
public import TauCeti.CategoryTheory.Aut.Representable
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import scripts.DocRoles

set_option doc.verso true

/-!
# Free actions on simultaneous moduli schemes

Let $`\mathcal{P}` and $`\mathcal{Q}` be moduli problems over $`\operatorname{Ell}/B`, and let a
group $`G` act on $`\mathcal{Q}`. If an object $`V = (E_V/\mathbb{M})` of $`\operatorname{Ell}/B`
represents the simultaneous problem $`(\mathcal{P}, \mathcal{Q})`, then $`G` acts on $`V` through
its action on the second factor
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.simultaneousAction)}`ModuliProblem.simultaneousAction`):
by the Yoneda lemma ({name}`CategoryTheory.Functor.RepresentableBy.autMulEquiv`), $`g` acts as the
automorphism $`\sigma_g` of $`V` such that pulling back the universal pair $`(\alpha, \beta)` along
$`\sigma_g` gives $`(\alpha, g \cdot \beta)`.

In Katz and Mazur's proof that a relatively representable, affine, rigid moduli problem
$`\mathcal{P}` is representable (KM 4.7.0), $`\mathcal{Q}` is a rigidifying problem, for instance
the naive full level-three problem $`[\Gamma(3)]` with its action of
$`\operatorname{GL}_2(\mathbb{F}_3)`, and $`\mathcal{P}` is recovered as the quotient of the moduli
scheme $`\mathbb{M}(\mathcal{P}, \mathcal{Q})`, the base of $`V`, by $`G`. The key input is that
this action is *free*: if $`\mathcal{P}` is rigid and $`G` acts freely on $`\mathcal{Q}` over
nonempty bases, then for $`g \ne 1` the automorphism of $`\mathbb{M}(\mathcal{P}, \mathcal{Q})`
induced by $`\sigma_g` fixes no point with values in a nonempty scheme
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_base_eq)}`ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_base_eq`).
Indeed, a point $`x : T \longrightarrow \mathbb{M}(\mathcal{P}, \mathcal{Q})` fixed by $`g` gives an
automorphism $`\tau` of the pulled-back curve $`E_T` over $`T` which carries the pulled-back
structure $`(\alpha_T, \beta_T)` to $`(\alpha_T, g \cdot \beta_T)`. Rigidity of $`\mathcal{P}`
forces $`\tau = 1`, so $`g \cdot \beta_T = \beta_T`, and freeness of the action on $`\mathcal{Q}`
gives $`g = 1`.

Rigidity of $`\mathcal{P}` cannot be dropped. For the trivial problem $`\mathcal{P} = [\Gamma(1)]`
and $`\mathcal{Q} = [\Gamma(3)]`, the automorphism $`[-1]` of every elliptic curve carries a
level-three basis $`(P, Q)` to $`(-P, -Q)`, so the matrix $`-1` of
$`\operatorname{GL}_2(\mathbb{F}_3)` acts trivially on $`\mathbb{M}([\Gamma(3)])`, although it acts
freely on level-three bases.

When $`\mathbb{M}(\mathcal{P}, \mathcal{Q})` is affine, freeness says equivalently that for
$`g \ne 1` the elements $`\sigma_g^*(a) - a` generate the unit ideal of its ring of functions
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.span_range_appTop_simultaneousAction_sub_eq_top)}`ModuliProblem.IsRigid.span_range_appTop_simultaneousAction_sub_eq_top`,
through {name}`AlgebraicGeometry.Scheme.Hom.span_range_appTop_sub_eq_top_iff`). Pullback reverses
composition, so a group $`G` acts on this ring by $`g \cdot a = \sigma_{g^{-1}}^*(a)`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.simultaneousSectionsAction)}`ModuliProblem.simultaneousSectionsAction`),
and for $`g \ne 1` the elements $`g \cdot a - a` generate the unit ideal
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.span_range_smul_sub_eq_top)}`ModuliProblem.IsRigid.span_range_smul_sub_eq_top`).
For a finite group this is the hypothesis under which the projection to the invariant quotient is a
finite étale torsor
({name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free")}`TauCeti.AffineInvariantQuotient.etale_projection`,
{name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Torsor")}`TauCeti.AffineInvariantQuotient.isPullback_of_free`).

For the naive full level-$`N` problem $`[\Gamma(N)]`, on which
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acts freely over nonempty bases
({name (full := TauCeti.AlgebraicGeometry.ModuliProblem.eq_one_of_gammaNaiveAction_hom_app_eq_self)}`ModuliProblem.eq_one_of_gammaNaiveAction_hom_app_eq_self`),
this gives the freeness of the action of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on
$`\mathbb{M}(\mathcal{P}, [\Gamma(N)])` for every rigid $`\mathcal{P}`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_gammaNaiveAction_base_eq)}`ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_gammaNaiveAction_base_eq`),
and its form for functions on an affine $`\mathbb{M}(\mathcal{P}, [\Gamma(N)])`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.span_range_gammaNaiveAction_smul_sub_eq_top)}`ModuliProblem.IsRigid.span_range_gammaNaiveAction_smul_sub_eq_top`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.simultaneousAction`: the action of $`G` on an
  object representing $`(\mathcal{P}, \mathcal{Q})`, induced by an action of $`G` on $`\mathcal{Q}`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.simultaneousSectionsAction`: for a group $`G`,
  the induced action on the ring of functions $`\Gamma(\mathbb{M}(\mathcal{P}, \mathcal{Q}), \top)`,
  by pullback along inverses.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homEquiv_comp_simultaneousAction_hom`:
  $`\sigma_g` pulls the universal pair $`(\alpha, \beta)` back to $`(\alpha, g \cdot \beta)`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_base_eq`:
  for rigid $`\mathcal{P}` and a free action on $`\mathcal{Q}`, the action on
  $`\mathbb{M}(\mathcal{P}, \mathcal{Q})` has no fixed points with values in nonempty schemes.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.span_range_appTop_simultaneousAction_sub_eq_top`:
  when $`\mathbb{M}(\mathcal{P}, \mathcal{Q})` is affine, the same freeness in terms of its ring of
  functions.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.span_range_smul_sub_eq_top`: for a
  group, the same freeness for the action
  {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.simultaneousSectionsAction)}`simultaneousSectionsAction`,
  in the form taken by
  {name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free")}`TauCeti.AffineInvariantQuotient.etale_projection`.
* {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_gammaNaiveAction_base_eq)}`ModuliProblem.IsRigid.eq_one_of_comp_simultaneousAction_gammaNaiveAction_base_eq`,
  {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.span_range_gammaNaiveAction_smul_sub_eq_top)}`ModuliProblem.IsRigid.span_range_gammaNaiveAction_smul_sub_eq_top`:
  the case of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acting on naive full level-$`N`
  structures.

## References

* N. M. Katz, B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.7.2 and Chapter 4, proof of Theorem 4.7.0.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B} {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)

section Monoid

variable {G : Type*} [Monoid G] (ρ : G →* Aut Q)

/-- *The action on the object representing a simultaneous problem.* If {lean}`G` acts on
$`\mathcal{Q}` and {lean}`V` represents the simultaneous problem $`(\mathcal{P}, \mathcal{Q})`, then
{lean}`G` acts on {lean}`V` through its action on the second factor: $`g` acts as the automorphism
$`\sigma_g` of {lean}`V` along which the universal pair $`(\alpha, \beta)` pulls back to
$`(\alpha, g \cdot \beta)` ({forward}`homEquiv_comp_simultaneousAction_hom`). -/
noncomputable def simultaneousAction : G →* Aut V :=
  R.autMulEquiv.toMonoidHom.comp (((tensorLeft P).mapAut Q).comp ρ)

/-- The automorphism $`\sigma_g` of the object {lean}`V` representing $`(\mathcal{P}, \mathcal{Q})`
acts on the pair of level structures classified by an arrow $`f : X \longrightarrow V` through the
action of {lean}`g` on the second factor. -/
theorem homEquiv_comp_simultaneousAction_hom (g : G) {X : EllObj B} (f : X ⟶ V) :
    R.homEquiv (f ≫ (simultaneousAction R ρ g).asIso.hom) =
      ((R.homEquiv f).1, (ρ g).asIso.hom.app (op X) (R.homEquiv f).2) := by
  rw [simultaneousAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    R.homEquiv_comp_autMulEquiv_hom]
  -- `(tensorLeft P).mapAut Q` acts on `𝒫 ⊗ 𝒬` by whiskering, `P ◁ -`
  exact Prod.ext (Functor.Monoidal.whiskerLeft_app_apply_fst _ _)
    (Functor.Monoidal.whiskerLeft_app_apply_snd _ _)

/-- The inverse of the automorphism $`\sigma_g` of the object {lean}`V` representing
$`(\mathcal{P}, \mathcal{Q})` acts on the pair of level structures classified by an arrow
$`f : X \longrightarrow V` through the inverse of the action of {lean}`g` on the second factor. -/
theorem homEquiv_comp_simultaneousAction_inv (g : G) {X : EllObj B} (f : X ⟶ V) :
    R.homEquiv (f ≫ (simultaneousAction R ρ g).asIso.inv) =
      ((R.homEquiv f).1, (ρ g).asIso.inv.app (op X) (R.homEquiv f).2) := by
  rw [simultaneousAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    R.homEquiv_comp_autMulEquiv_inv]
  -- `(tensorLeft P).mapAut Q` acts on `𝒫 ⊗ 𝒬` by whiskering, `P ◁ -`
  exact Prod.ext (Functor.Monoidal.whiskerLeft_app_apply_fst _ _)
    (Functor.Monoidal.whiskerLeft_app_apply_snd _ _)

/-- *A rigid problem makes a free action on a rigidifier free on the simultaneous moduli scheme*
(the freeness step in Katz and Mazur's proof of Theorem 4.7.0). Let $`\mathcal{P}` be rigid, let
{lean}`G` act on $`\mathcal{Q}` freely over nonempty bases, and let {lean}`V` represent
$`(\mathcal{P}, \mathcal{Q})`. If a point {lean}`x : T ⟶ V.base` with values in a nonempty scheme
{lean}`T` is fixed by the automorphism of $`\mathbb{M}(\mathcal{P}, \mathcal{Q})`, that is of
{lean}`V.base`, induced by {lean}`g`, then $`g = 1`. -/
theorem IsRigid.eq_one_of_comp_simultaneousAction_base_eq (hP : P.IsRigid)
    (hρ : ∀ (X : EllObj B), Nonempty X.base → ∀ (g : G) (β : Q.obj (op X)),
      (ρ g).asIso.hom.app (op X) β = β → g = 1)
    {T : Scheme.{u}} [Nonempty T] {x : T ⟶ V.base} {g : G}
    (hx : x ≫ (simultaneousAction R ρ g).asIso.hom.base = x) : g = 1 := by
  -- Pull `V` back along `x` to `X = (E_T/T)`, with its arrow `e : X ⟶ V` over `x`. The arrows
  -- `e` and `e ≫ σ_g` both lie over `x`, so they differ by an automorphism `τ` of `X` over `T`.
  let e := V.baseChangeFunctorHom (Over.mk x)
  let s := (simultaneousAction R ρ g).asIso.hom
  let τ := EllObj.Hom.lift e (e ≫ s) (𝟙 _) (by
    simp only [e, s, EllObj.comp_base, EllObj.baseChangeFunctorHom_base, Over.mk_hom]
    exact (Category.id_comp x).trans hx.symm)
  have h := R.homEquiv_comp τ e
  rw [show τ ≫ e = e ≫ s from EllObj.Hom.lift_comp _ _ _ _,
    homEquiv_comp_simultaneousAction_hom] at h
  obtain ⟨hα, hβ⟩ := Prod.ext_iff.1 h
  simp only [Functor.Monoidal.tensorObj_map_apply_fst,
    Functor.Monoidal.tensorObj_map_apply_snd] at hα hβ
  -- `τ` fixes the `𝒫`-structure, so it is the identity by rigidity; then `g` fixes the
  -- `𝒬`-structure over the nonempty base `T`.
  have hτ : τ = 𝟙 _ := P.isRigid_iff.1 hP τ (EllObj.Hom.lift_base _ _ _ _) _ hα.symm
  rw [hτ, op_id, Functor.map_id_apply] at hβ
  exact hρ (V.baseChangeFunctor.obj (Over.mk x)) ‹Nonempty T› g _ hβ

/-- *Freeness on an affine simultaneous moduli scheme, in terms of functions.* Let $`\mathcal{P}` be
rigid, let {lean}`G` act on $`\mathcal{Q}` freely over nonempty bases, and let {lean}`V` represent
$`(\mathcal{P}, \mathcal{Q})` with $`\mathbb{M}(\mathcal{P}, \mathcal{Q})`, the base of $`V`,
affine. For $`g \ne 1`, the elements $`\sigma_g^*(a) - a` of
$`\Gamma(\mathbb{M}(\mathcal{P}, \mathcal{Q}), \top)` generate the unit ideal. For a group,
{forward}`IsRigid.span_range_smul_sub_eq_top` restates this for the action
$`g \cdot a = \sigma_{g^{-1}}^*(a)`, in the form taken by the invariant quotient by a finite group
({name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free")}`TauCeti.AffineInvariantQuotient.etale_projection`).
-/
theorem IsRigid.span_range_appTop_simultaneousAction_sub_eq_top (hP : P.IsRigid)
    (hρ : ∀ (X : EllObj B), Nonempty X.base → ∀ (g : G) (β : Q.obj (op X)),
      (ρ g).asIso.hom.app (op X) β = β → g = 1)
    [IsAffine V.base] {g : G} (hg : g ≠ 1) :
    Ideal.span (Set.range fun a : Γ(V.base, ⊤) ↦
      (simultaneousAction R ρ g).asIso.hom.base.appTop a - a) = ⊤ :=
  (Scheme.Hom.span_range_appTop_sub_eq_top_iff _).2 fun _ _ hx ↦
    not_nonempty_iff.1 fun _ ↦ hg (hP.eq_one_of_comp_simultaneousAction_base_eq R ρ hρ hx)

/-- *$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acts freely on
$`\mathbb{M}(\mathcal{P}, [\Gamma(N)])`* for every rigid $`\mathcal{P}`. Let {lean}`V` represent the
simultaneous problem $`(\mathcal{P}, [\Gamma(N)])` with the naive full level-{lean}`N` problem, on
which $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acts by change of basis. If a point of
{lean}`V.base` with values in a nonempty scheme is fixed by a matrix {lean}`g`, then $`g = 1`. For
$`N = 3` this is the freeness of the action of $`\operatorname{GL}_2(\mathbb{F}_3)` on the moduli
scheme of $`\mathcal{P}` rigidified by naive level-three structures. -/
theorem IsRigid.eq_one_of_comp_simultaneousAction_gammaNaiveAction_base_eq {N : ℕ}
    (hP : P.IsRigid) (R : (P ⊗ gammaNaive B N).RepresentableBy V) {T : Scheme.{u}} [Nonempty T]
    {x : T ⟶ V.base} {g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ}
    (hx : x ≫ (simultaneousAction R (gammaNaiveAction B N) g).asIso.hom.base = x) : g = 1 :=
  hP.eq_one_of_comp_simultaneousAction_base_eq R _
    (fun _ _ _ _ h ↦ eq_one_of_gammaNaiveAction_hom_app_eq_self h) hx

end Monoid

section Group

variable {G : Type*} [Group G] (ρ : G →* Aut Q)

/-- *The action on the functions of the simultaneous moduli scheme.* If a group {lean}`G` acts on
$`\mathcal{Q}` and {lean}`V` represents $`(\mathcal{P}, \mathcal{Q})`, then {lean}`G` acts on the
ring of functions $`\Gamma(\mathbb{M}(\mathcal{P}, \mathcal{Q}), \top)` by pullback along inverses,
$`g \cdot a = \sigma_{g^{-1}}^*(a)` ({forward}`simultaneousSectionsAction_smul_def`). For finite
{lean}`G` and affine $`\mathbb{M}(\mathcal{P}, \mathcal{Q})`,
{name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free")}`TauCeti.AffineInvariantQuotient`
forms the quotient by this action. -/
@[instance_reducible]
noncomputable def simultaneousSectionsAction : MulSemiringAction G Γ(V.base, ⊤) :=
  Scheme.globalSectionsMulSemiringAction
    (((EllObj.forget B ⋙ Over.forget B).mapAut V).comp (simultaneousAction R ρ))

/-- Under {lean}`simultaneousSectionsAction R ρ`, {lean}`g` acts on a function on
$`\mathbb{M}(\mathcal{P}, \mathcal{Q})` by pullback along the automorphism of
$`\mathbb{M}(\mathcal{P}, \mathcal{Q})` induced by $`\sigma_{g^{-1}}`. -/
@[simp]
theorem simultaneousSectionsAction_smul_def (g : G) (a : Γ(V.base, ⊤)) :
    letI := simultaneousSectionsAction R ρ
    g • a = (simultaneousAction R ρ g⁻¹).asIso.hom.base.appTop a :=
  Scheme.globalSectionsMulSemiringAction_smul_def _ g a

/-- *Freeness on an affine simultaneous moduli scheme, for the action on functions.* Let
$`\mathcal{P}` be rigid, let a group {lean}`G` act on $`\mathcal{Q}` freely over nonempty bases, and
let {lean}`V` represent $`(\mathcal{P}, \mathcal{Q})` with $`\mathbb{M}(\mathcal{P}, \mathcal{Q})`,
the base of $`V`, affine. For $`g \ne 1`, the elements $`g \cdot a - a` of
$`\Gamma(\mathbb{M}(\mathcal{P}, \mathcal{Q}), \top)` generate the unit ideal, for the action
{name}`simultaneousSectionsAction`. For finite {lean}`G` this is the freeness hypothesis of
{name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free")}`TauCeti.AffineInvariantQuotient.etale_projection`
and
{name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Torsor")}`TauCeti.AffineInvariantQuotient.isPullback_of_free`.
-/
theorem IsRigid.span_range_smul_sub_eq_top (hP : P.IsRigid)
    (hρ : ∀ (X : EllObj B), Nonempty X.base → ∀ (g : G) (β : Q.obj (op X)),
      (ρ g).asIso.hom.app (op X) β = β → g = 1)
    [IsAffine V.base] {g : G} (hg : g ≠ 1) :
    letI := simultaneousSectionsAction R ρ
    Ideal.span (Set.range fun a : Γ(V.base, ⊤) ↦ g • a - a) = ⊤ := by
  simpa only [simultaneousSectionsAction_smul_def] using
    hP.span_range_appTop_simultaneousAction_sub_eq_top R ρ hρ (inv_ne_one.2 hg)

/-- *$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acts freely on the functions of an affine
$`\mathbb{M}(\mathcal{P}, [\Gamma(N)])`* for every rigid $`\mathcal{P}`. Let {lean}`V` represent the
simultaneous problem $`(\mathcal{P}, [\Gamma(N)])` with {lean}`V.base` affine. For a matrix
$`g \ne 1`, the elements $`g \cdot a - a` of {lean}`Γ(V.base, ⊤)` generate the unit ideal, for the
action {name}`simultaneousSectionsAction`. For $`N = 3` this is the freeness hypothesis of the
invariant quotient of the moduli scheme of $`\mathcal{P}` rigidified by naive level-three structures
by $`\operatorname{GL}_2(\mathbb{F}_3)`. -/
theorem IsRigid.span_range_gammaNaiveAction_smul_sub_eq_top {N : ℕ} (hP : P.IsRigid)
    (R : (P ⊗ gammaNaive B N).RepresentableBy V) [IsAffine V.base]
    {g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ} (hg : g ≠ 1) :
    letI := simultaneousSectionsAction R (gammaNaiveAction B N)
    Ideal.span (Set.range fun a : Γ(V.base, ⊤) ↦ g • a - a) = ⊤ :=
  hP.span_range_smul_sub_eq_top R _
    (fun _ _ _ _ h ↦ eq_one_of_gammaNaiveAction_hom_app_eq_self h) hg

end Group

end ModuliProblem

end TauCeti.AlgebraicGeometry
