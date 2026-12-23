/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.HomExt
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.RingTheory.Flat.IsBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent data on sheaves of modules over a descent datum

Let $`p : S' \longrightarrow S` be a morphism of schemes and $`D` a descent datum relative to $`p`
on a scheme $`\pi : X \longrightarrow S'`, in action form
$`\operatorname{act}_D : S' \times_S X \longrightarrow X`, $`(s, x) \mapsto s \cdot x`, with second
projection $`pr_2 : S' \times_S X \longrightarrow X`. A descent datum on a sheaf of modules $`M` on
$`X`, compatible with $`D` ({forward}`TauCeti.DescentDatum.ModuleDatum`), is an isomorphism
$`\varphi : \operatorname{act}_D^* M \cong pr_2^* M`, identifying the fibre of $`M` at $`s \cdot x`
with its fibre at $`x`, subject to

* the cocycle condition on $`S' \times_S (S' \times_S X)`: at $`(s_1, (s_2, x))`, the composite
  $`M(s_1 \cdot (s_2 \cdot x)) \cong M(s_2 \cdot x) \cong M(x)` is the identification
  $`M(s_1 \cdot x) \cong M(x)`, the two source points agreeing by the cocycle condition of $`D`;
* the unit condition: along $`x \mapsto (\pi x, x)`, where both {name}`TauCeti.DescentDatum.act` of
  $`D` and $`pr_2` restrict to the identity of $`X`, the isomorphism $`\varphi` restricts to the
  identity of $`M`.

As for linearisations
({name (scope := "TauCeti.AlgebraicGeometry.GroupAction.Linearization")}`TauCeti.SchemeAction.Linearization`),
the restrictions of $`\varphi` are Mathlib's
{name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`Pseudofunctor.LocallyDiscreteOpToCat.pullHom`
for the pseudofunctor of sheaves of modules, so both conditions are plain equations of morphisms of
sheaves of modules. The structure sheaf carries the trivial datum
$`\operatorname{act}_D^* \mathcal{O}_X \cong \mathcal{O} \cong pr_2^* \mathcal{O}_X`
({forward}`TauCeti.DescentDatum.ModuleDatum.trivial`). Tensor products and tensor powers preserve
compatible descent data ({forward}`TauCeti.DescentDatum.ModuleDatum.tensor`,
{forward}`TauCeti.DescentDatum.ModuleDatum.tensorPow`), including both the cocycle and unit
conditions.

A global section $`s` of $`M` is _invariant_ under $`\varphi` when
$`\varphi(\operatorname{act}_D^* s) = pr_2^* s`
({forward}`TauCeti.DescentDatum.ModuleDatum.invariants`). The main result is that invariant sections
exist in abundance when the bases are affine: if $`S` and $`S'` are affine, $`p` is flat, $`X` is
quasi-compact and quasi-separated and $`M` is quasi-coherent, then the invariant global sections
span $`\Gamma(X, M)` over $`\Gamma(X, \mathcal{O}_X)`
({forward}`TauCeti.DescentDatum.ModuleDatum.span_invariants_eq_top`). This is the input that
produces, from a compatibly descended line bundle, the invariant sections along which a polarised
scheme descends (SGA 1, Exposé VIII, §7).

The proof is faithfully flat descent for the module $`\Gamma(X, M)` over $`\Gamma(S', \mathcal{O})`.
Write $`\alpha(s) = \varphi(\operatorname{act}_D^* s)` and $`\beta(s) = pr_2^* s`, two maps
$`\Gamma(X, M) \longrightarrow \Gamma(S' \times_S X, pr_2^* M)` whose equalizer is the module of
invariant sections. Since $`S' \times_S X \longrightarrow X` and
$`S' \times_S (S' \times_S X) \longrightarrow S' \times_S X` are base changes of $`p`, flat base
change of sections
({name}`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated`)
identifies the base changes of $`\alpha` and $`\beta` along
$`\Gamma(S, \mathcal{O}) \longrightarrow \Gamma(S', \mathcal{O})` with maps defined by pulling back
along $`(s_1, (s_2, x)) \mapsto (s_1, s_2 \cdot x)` and $`(s_1, (s_2, x)) \mapsto (s_1, x)`.
Equalizers commute with flat base change ({name}`IsBaseChange.eqLocus_eq_span_image_of_flat`), and
the cocycle condition says that $`\alpha t` is equalised by these maps for every global section
$`t`. So $`\alpha t` is a $`\Gamma(S', \mathcal{O})`-linear combination of pullbacks $`pr_2^* m` of
invariant sections $`m`. Restricting along $`x \mapsto (\pi x, x)` and using the unit condition
writes $`t` as a combination of the $`m`.

## Main declarations

* {forward_lean}`TauCeti.DescentDatum.ModuleDatum D M`: a descent datum on the sheaf of modules
  $`M`, compatible with the descent datum $`D` on $`X`.
* {forward}`TauCeti.DescentDatum.ModuleDatum.trivial`: the trivial descent datum on the structure
  sheaf.
* {forward}`TauCeti.DescentDatum.ModuleDatum.tensor` and
  {forward}`TauCeti.DescentDatum.ModuleDatum.tensorPow`: compatible descent data on tensor products
  and powers.
* {forward}`TauCeti.DescentDatum.ModuleDatum.invariants`: its invariant global sections.
* {forward}`TauCeti.DescentDatum.ModuleDatum.span_invariants_eq_top`: over affine bases with $`p`
  flat, the invariant global sections of a quasi-coherent sheaf on a quasi-compact quasi-separated
  $`X` span its global sections.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter _Descent_, Sections _Descent of quasi-coherent sheaves_ and
  _Descent data for schemes over schemes_.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- The first projection `S' ×_S X ⟶ S'`, `(s, x) ↦ s`. -/
local notation "pr₁" => pullback.fst p (X.hom ≫ p)
/-- The second projection `S' ×_S X ⟶ X`, `(s, x) ↦ x`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
/-- The first projection `S' ×_S (S' ×_S X) ⟶ S'`, `(s₁, (s₂, x)) ↦ s₁`. -/
local notation "q₁" => pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The second projection `S' ×_S (S' ×_S X) ⟶ S' ×_S X`, `(s₁, (s₂, x)) ↦ (s₂, x)`. -/
local notation "q₂" => pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- On $`S' \times_S (S' \times_S X)`, the points $`s_1` and $`s_2 \cdot x` lie over the same point
of {lean}`S`. -/
theorem fst_comp_eq_snd_act_comp (D : DescentDatum p X) : q₁ ≫ p = (q₂ ≫ D.act) ≫ X.hom ≫ p := by
  rw [Category.assoc, D.act_hom_assoc]
  exact pullback.condition

variable (p X) in
/-- On $`S' \times_S (S' \times_S X)`, the points $`s_1` and $`x` lie over the same point of
{lean}`S`. -/
theorem fst_comp_eq_snd_snd_comp : q₁ ≫ p = (q₂ ≫ pr₂) ≫ X.hom ≫ p := by
  rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
  exact pullback.condition

/-- The face map `S' ×_S (S' ×_S X) ⟶ S' ×_S X`, `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`. -/
local notation "μ[" D "]" => pullback.lift q₁ (q₂ ≫ DescentDatum.act D)
  (DescentDatum.fst_comp_eq_snd_act_comp D)
/-- The face map `S' ×_S (S' ×_S X) ⟶ S' ×_S X`, `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
local notation "ρ" => pullback.lift q₁ (q₂ ≫ pr₂) (DescentDatum.fst_comp_eq_snd_snd_comp p X)
/-- The section `X ⟶ S' ×_S X`, `x ↦ (π x, x)`. -/
local notation "ε" => pullback.lift X.hom (𝟙 X.left) (Eq.symm (Category.id_comp (X.hom ≫ p)))

/-- A descent datum on a sheaf of modules {lean}`M` on {lean}`X`, compatible with a descent datum
{lean}`D` on {lean}`X` relative to $`p : S' \longrightarrow S`: an isomorphism
$`\varphi : \operatorname{act}_D^* M \cong pr_2^* M` of sheaves of modules on $`S' \times_S X`,
identifying the fibre of {lean}`M` at $`s \cdot x` with its fibre at $`x`, satisfying the cocycle
condition on $`S' \times_S (S' \times_S X)` and the unit condition along the section
$`x \mapsto (\pi x, x)` of $`pr_2`.

The restrictions of $`\varphi` are {name}`Pseudofunctor.LocallyDiscreteOpToCat.pullHom` for the
pseudofunctor of sheaves of modules: the restriction of $`\varphi` along
$`d : T \longrightarrow S' \times_S X` is a morphism
$`(\operatorname{act}_D \circ d)^* M \longrightarrow (pr_2 \circ d)^* M`. The cocycle condition says
that at $`(s_1, (s_2, x))` the restriction along $`(s_1, (s_2, x)) \mapsto (s_1, s_2 \cdot x)`
followed by the restriction along $`(s_1, (s_2, x)) \mapsto (s_2, x)` is the restriction along
$`(s_1, (s_2, x)) \mapsto (s_1, x)`. -/
structure ModuleDatum (D : DescentDatum p X) (M : X.left.Modules) where
  /-- The isomorphism $`\operatorname{act}_D^* M \cong pr_2^* M` on $`S' \times_S X`. -/
  iso : (Scheme.Modules.pullback D.act).obj M ≅ (Scheme.Modules.pullback pr₂).obj M
  /-- The cocycle condition on $`S' \times_S (S' \times_S X)`. -/
  cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom μ[D]
        (μ[D] ≫ D.act) (μ[D] ≫ pr₂) rfl rfl ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom q₂
        (μ[D] ≫ pr₂) (q₂ ≫ pr₂) (pullback.lift_snd _ _ _).symm rfl =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom ρ
      (μ[D] ≫ D.act) (q₂ ≫ pr₂) D.act_assoc.symm (pullback.lift_snd _ _ _)
  /-- The unit condition along $`x \mapsto (\pi x, x)`. -/
  unit :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom ε (𝟙 X.left)
      (𝟙 X.left) D.lift_act (pullback.lift_snd _ _ _) = 𝟙 _

section RestrictSection

variable {Y Z T : Scheme.{u}}

/-- {name}`Scheme.Modules.bigSectionsRestrictLE` on global sections
({forward}`TauCeti.DescentDatum.restrictSection_apply`), bundled as a map semilinear over
$`g^\sharp : \Gamma(Y, \top) \longrightarrow \Gamma(T, \top)`: the pullback along
$`g : T \longrightarrow Y` of a global section of $`f^* M`, read as a global section of $`gf^* M`
through $`g^* f^* M \cong (f \circ g)^* M`. -/
private def restrictSection (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y) (gf : T ⟶ Z)
    (h : g ≫ f = gf) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) →ₛₗ[(g.appLE ⊤ ⊤ g.preimage_top.ge).hom]
      Γ((Scheme.Modules.pullback gf).obj M, ⊤) :=
  (((Scheme.Modules.pullbackComp g f).hom.app M ≫
    (Scheme.Modules.pullbackCongr h).hom.app M).appₗ ⊤).comp
      (g.pullbackSectionsLE _ ⊤ ⊤ g.preimage_top.ge)

/-- The values of {name}`restrictSection` are those of {name}`Scheme.Modules.bigSectionsRestrictLE`.
-/
private theorem restrictSection_apply (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y) (gf : T ⟶ Z)
    (h : g ≫ f = gf) (u : Γ((Scheme.Modules.pullback f).obj M, ⊤)) :
    restrictSection f M g gf h u =
      Scheme.Modules.bigSectionsRestrictLE M g h ⊤ ⊤ g.preimage_top.ge u := by
  simp only [restrictSection, LinearMap.coe_comp, Function.comp_apply,
    Scheme.Modules.Hom.coe_appₗ, Scheme.Modules.bigSectionsRestrictLE_apply]

/-- {name}`Scheme.Modules.bigSectionsRestrictLE_pullbackSectionsLE` for {name}`restrictSection`. -/
private theorem restrictSection_pullbackSectionsLE (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y)
    (gf : T ⟶ Z) (h : g ≫ f = gf) (s : Γ(M, ⊤)) :
    restrictSection f M g gf h (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) =
      gf.pullbackSectionsLE M ⊤ ⊤ gf.preimage_top.ge s := by
  rw [restrictSection_apply]
  exact Scheme.Modules.bigSectionsRestrictLE_pullbackSectionsLE M g h ⊤ ⊤ ⊤ _ _ _ s

/-- {name}`Scheme.Modules.bigSectionsRestrictLE_app` for {name}`restrictSection`. -/
private theorem restrictSection_app {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M ⟶ (Scheme.Modules.pullback f₂).obj M) (g : T ⟶ Y)
    (gf₁ gf₂ : T ⟶ Z) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (u : Γ((Scheme.Modules.pullback f₁).obj M, ⊤)) :
    restrictSection f₂ M g gf₂ h₂ (φ.app ⊤ u) =
      (modulesPullHom φ g gf₁ gf₂ h₁ h₂).app ⊤ (restrictSection f₁ M g gf₁ h₁ u) := by
  rw [restrictSection_apply, restrictSection_apply]
  exact Scheme.Modules.bigSectionsRestrictLE_app g h₁ h₂ φ ⊤ ⊤ _ u

/-- {name}`Scheme.Modules.pullbackComp_inv_app_bigSectionsRestrictLE` for {name}`restrictSection`.
-/
private theorem pullbackComp_inv_restrictSection (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y)
    (u : Γ((Scheme.Modules.pullback f).obj M, ⊤)) :
    ((Scheme.Modules.pullbackComp g f).inv.app M).app ⊤ (restrictSection f M g (g ≫ f) rfl u) =
      g.pullbackSectionsLE _ ⊤ ⊤ g.preimage_top.ge u := by
  rw [restrictSection_apply]
  exact Scheme.Modules.pullbackComp_inv_app_bigSectionsRestrictLE M f g ⊤ ⊤ _ u

end RestrictSection

namespace ModuleDatum

variable {D : DescentDatum p X} {M : X.left.Modules}

/-- A descent datum on a sheaf of modules is determined by its isomorphism. -/
@[ext]
theorem ext {φ ψ : D.ModuleDatum M} (h : φ.iso.hom = ψ.iso.hom) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := Iso.ext h
  rfl

variable (D) in
/-- The trivial descent datum on the structure sheaf,
$`\operatorname{act}_D^* \mathcal{O}_X \cong \mathcal{O} \cong pr_2^* \mathcal{O}_X`. -/
def trivial : D.ModuleDatum (𝟙_ X.left.Modules) where
  iso := Scheme.Modules.pullbackObjUnitIso D.act ≪≫ (Scheme.Modules.pullbackObjUnitIso pr₂).symm
  cocycle := Scheme.Modules.pullHom_pullbackObjUnitIso_comp_pullHom _ _ _ _ _ _ _ _ _ _ _ _ _ _
  unit := (Scheme.Modules.pullHom_pullbackObjUnitIso _ _ _ _ _ _ _).trans (Iso.hom_inv_id _)

variable (D) in
/-- The isomorphism of the trivial descent datum is
$`\operatorname{act}_D^* \mathcal{O}_X \cong \mathcal{O} \cong pr_2^* \mathcal{O}_X`. -/
@[simp]
lemma trivial_iso :
    (trivial D).iso =
      Scheme.Modules.pullbackObjUnitIso D.act ≪≫ (Scheme.Modules.pullbackObjUnitIso pr₂).symm :=
  (rfl)

variable {N : X.left.Modules}

/-- The tensor product of compatible descent data, read through the tensor comparisons of
pullback. No flatness or quasi-coherence hypothesis is needed. -/
def tensor (φ : D.ModuleDatum M) (ψ : D.ModuleDatum N) : D.ModuleDatum (M ⊗ N) where
  iso := (Functor.Monoidal.μIso (Scheme.Modules.pullback D.act) M N).symm ≪≫
    (φ.iso ⊗ᵢ ψ.iso) ≪≫
      Functor.Monoidal.μIso (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))) M N
  cocycle := Scheme.Modules.pullHom_tensor_comp_pullHom_tensor φ.iso.hom ψ.iso.hom
    _ _ _ _ _ _ _ _ _ _ _ _ φ.cocycle ψ.cocycle
  unit := Scheme.Modules.pullHom_tensor_eq_id φ.iso.hom ψ.iso.hom _ _ _ _ φ.unit ψ.unit

/-- The descent isomorphism of a tensor product is the tensor product of the descent
isomorphisms, transported through the pullback comparisons. -/
@[simp]
theorem tensor_iso (φ : D.ModuleDatum M) (ψ : D.ModuleDatum N) :
    (φ.tensor ψ).iso =
      (Functor.Monoidal.μIso (Scheme.Modules.pullback D.act) M N).symm ≪≫
        (φ.iso ⊗ᵢ ψ.iso) ≪≫
          Functor.Monoidal.μIso (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))) M N :=
  (rfl)

/-- The compatible descent datum on a tensor power. The zeroth power has the trivial datum,
and the successor step tensors with the original datum on the left. -/
def tensorPow (φ : D.ModuleDatum M) : (n : ℕ) → D.ModuleDatum (TauCeti.tensorPow M n)
  | 0 => trivial D
  | n + 1 => φ.tensor (φ.tensorPow n)

/-- The zeroth tensor power has the trivial descent datum. -/
@[simp]
theorem tensorPow_zero (φ : D.ModuleDatum M) : φ.tensorPow 0 = trivial D :=
  (rfl)

/-- The datum on a successor tensor power tensors the original datum with the preceding
power. -/
theorem tensorPow_succ (φ : D.ModuleDatum M) (n : ℕ) :
    φ.tensorPow (n + 1) = φ.tensor (φ.tensorPow n) :=
  (rfl)

/-- The global sections of {lean}`M` invariant under a descent datum {lean}`φ` on {lean}`M`: those
$`s` with $`\varphi(\operatorname{act}_D^* s) = pr_2^* s`, that is, whose value at $`s \cdot x` is
identified by {lean}`φ` with their value at $`x`. -/
def invariants (φ : D.ModuleDatum M) : AddSubgroup Γ(M, ⊤) :=
  AddMonoidHom.eqLocus
    ((φ.iso.hom.app ⊤).hom.comp (D.act.pullbackSections M ⊤).toAddMonoidHom)
    (Scheme.Hom.pullbackSections pr₂ M ⊤).toAddMonoidHom

@[simp]
theorem mem_invariants_iff {φ : D.ModuleDatum M} {s : Γ(M, ⊤)} :
    s ∈ φ.invariants ↔
      φ.iso.hom.app ⊤ (D.act.pullbackSections M ⊤ s) = Scheme.Hom.pullbackSections pr₂ M ⊤ s :=
  Iff.rfl

end ModuleDatum

section Sections

variable {D : DescentDatum p X} {M : X.left.Modules} (φ : D.ModuleDatum M)

/-- The cocycle condition on sections: restricting $`\varphi(\operatorname{act}_D^* t)` along
$`(s_1, (s_2, x)) \mapsto (s_1, s_2 \cdot x)` and then applying the restriction of {lean}`φ` along
$`(s_1, (s_2, x)) \mapsto (s_2, x)` is restricting $`\varphi(\operatorname{act}_D^* t)` along
$`(s_1, (s_2, x)) \mapsto (s_1, x)`. -/
private theorem pullHom_restrictSection_app_pullbackSectionsLE (t : Γ(M, ⊤)) :
    (modulesPullHom φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂) (pullback.lift_snd _ _ _).symm rfl).app ⊤
      (restrictSection pr₂ M μ[D] (μ[D] ≫ pr₂) rfl
        (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t))) =
    restrictSection pr₂ M ρ (q₂ ≫ pr₂) (pullback.lift_snd _ _ _)
      (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t)) := by
  rw [restrictSection_app φ.iso.hom μ[D] (μ[D] ≫ D.act) (μ[D] ≫ pr₂) rfl rfl,
    restrictSection_app φ.iso.hom ρ (μ[D] ≫ D.act) (q₂ ≫ pr₂) D.act_assoc.symm
      (pullback.lift_snd _ _ _),
    restrictSection_pullbackSectionsLE, restrictSection_pullbackSectionsLE]
  rw [Scheme.Modules.modulesPullHom_app_modulesPullHom_app_of_comp_eq φ.iso.hom φ.cocycle]

/-- Restricting $`pr_2^* s` along $`(s_1, (s_2, x)) \mapsto (s_1, s_2 \cdot x)` and applying the
restriction of {lean}`φ` along $`(s_1, (s_2, x)) \mapsto (s_2, x)` is restricting
$`\varphi(\operatorname{act}_D^* s)` along $`(s_1, (s_2, x)) \mapsto (s_2, x)`. -/
private theorem pullHom_restrictSection_pullbackSectionsLE (s : Γ(M, ⊤)) :
    (modulesPullHom φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂) (pullback.lift_snd _ _ _).symm rfl).app ⊤
      (restrictSection pr₂ M μ[D] (μ[D] ≫ pr₂) rfl
        (Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge s)) =
    restrictSection pr₂ M q₂ (q₂ ≫ pr₂) rfl
      (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge s)) := by
  rw [restrictSection_app φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂)
      (pullback.lift_snd _ _ _).symm rfl,
    restrictSection_pullbackSectionsLE, restrictSection_pullbackSectionsLE]

/-- The unit condition on sections: restricting $`\varphi(\operatorname{act}_D^* t)` along
$`x \mapsto (\pi x, x)` gives back {lean}`t`. -/
private theorem pullbackId_restrictSection_app_pullbackSectionsLE (t : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackId X.left).hom.app M).app ⊤
      (restrictSection pr₂ M ε (𝟙 X.left) (pullback.lift_snd _ _ _)
        (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t))) = t := by
  rw [restrictSection_app φ.iso.hom ε (𝟙 X.left) (𝟙 X.left) D.lift_act (pullback.lift_snd _ _ _),
    restrictSection_pullbackSectionsLE]
  rw [Scheme.Modules.modulesPullHom_app_of_eq_id φ.iso.hom φ.unit,
    Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Hom.pullbackSections_id]

/-- If $`\varphi(\operatorname{act}_D^* t)` is a combination of pullbacks $`pr_2^* m` of invariant
sections $`m`, then {lean}`t` is a combination of the $`m`: restrict along $`x \mapsto (\pi x, x)`.
-/
private theorem mem_span_invariants_of_mem_span (t : Γ(M, ⊤))
    (h : φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t) ∈
      Submodule.span Γ(pullback p (X.hom ≫ p), ⊤)
        (Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge ''
          φ.invariants)) :
    t ∈ Submodule.span Γ(X.left, ⊤) (φ.invariants : Set Γ(M, ⊤)) := by
  let e := (((Scheme.Modules.pullbackId X.left).hom.app M).appₗ ⊤).comp
    (restrictSection pr₂ M ε (𝟙 X.left) (pullback.lift_snd _ _ _))
  have he (v : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤)) : e v =
      ((Scheme.Modules.pullbackId X.left).hom.app M).app ⊤
        (restrictSection pr₂ M ε (𝟙 X.left) (pullback.lift_snd _ _ _) v) := by
    simp only [e, LinearMap.coe_comp, Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
  rw [← pullbackId_restrictSection_app_pullbackSectionsLE φ t, ← he]
  refine Submodule.span_induction
    (p := fun v _ ↦ e v ∈ Submodule.span Γ(X.left, ⊤) (φ.invariants : Set Γ(M, ⊤)))
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy) ?_ h
  · rintro _ ⟨m, hm, rfl⟩
    rw [he, restrictSection_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_top,
      Scheme.Hom.pullbackSections_id]
    exact Submodule.subset_span hm
  · intro c v _ hv
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hv

end Sections

section Span

variable [IsAffine S] [IsAffine S'] [Flat p] [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  {D : DescentDatum p X} {M : X.left.Modules} [M.IsQuasicoherent]

/-- *Invariant sections span.* Let $`p : S' \longrightarrow S` be a flat morphism of affine schemes,
{lean}`D` a descent datum relative to {lean}`p` on a quasi-compact quasi-separated scheme {lean}`X`
over {lean}`S'`, and {lean}`φ` a compatible descent datum on a quasi-coherent sheaf {lean}`M` on
{lean}`X`. Then the global sections of {lean}`M` invariant under {lean}`φ` span $`\Gamma(X, M)` over
$`\Gamma(X, \mathcal{O}_X)`. -/
theorem ModuleDatum.span_invariants_eq_top (φ : D.ModuleDatum M) :
    Submodule.span Γ(X.left, ⊤) (φ.invariants : Set Γ(M, ⊤)) = ⊤ := by
  -- `S' ×_S X ⟶ X` and `S' ×_S (S' ×_S X) ⟶ S' ×_S X` are base changes of `p`.
  have H₁ : IsPullback pr₂ pr₁ (X.hom ≫ p) p := (IsPullback.of_hasPullback p (X.hom ≫ p)).flip
  have H₂ : IsPullback q₂ q₁ (pr₁ ≫ p) p := (IsPullback.of_hasPullback p (pr₁ ≫ p)).flip
  have hS := isAffineOpen_top S
  have hS' := isAffineOpen_top S'
  -- The rings of functions and the modules of sections, as modules over `Γ(S)` and `Γ(S')`.
  let : Algebra Γ(S, ⊤) Γ(S', ⊤) := (p.appLE ⊤ ⊤ p.preimage_top.ge).hom.toAlgebra
  have : Module.Flat Γ(S, ⊤) Γ(S', ⊤) := p.flat_appLE hS hS' _
  let : Algebra Γ(S, ⊤) Γ(X.left, ⊤) :=
    ((X.hom ≫ p).appLE ⊤ ⊤ (X.hom ≫ p).preimage_top.ge).hom.toAlgebra
  let : Algebra Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤) :=
    (Scheme.Hom.appLE pr₁ ⊤ ⊤ (Scheme.Hom.preimage_top pr₁).ge).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(pullback p (X.hom ≫ p), ⊤) :=
    ((pr₁ ≫ p).appLE ⊤ ⊤ (pr₁ ≫ p).preimage_top.ge).hom.toAlgebra
  let : Algebra Γ(S', ⊤) Γ(pullback p (pr₁ ≫ p), ⊤) :=
    (Scheme.Hom.appLE q₁ ⊤ ⊤ (Scheme.Hom.preimage_top q₁).ge).hom.toAlgebra
  let : Module Γ(S, ⊤) Γ(M, ⊤) := Module.compHom _ (algebraMap Γ(S, ⊤) Γ(X.left, ⊤))
  let : Module Γ(S', ⊤) Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤))
  let : Module Γ(S, ⊤) Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(S, ⊤) Γ(S', ⊤))
  let : Module Γ(S', ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    Module.compHom _ (algebraMap Γ(S', ⊤) Γ(pullback p (pr₁ ≫ p), ⊤))
  let : Module Γ(S, ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    Module.compHom _ (algebraMap Γ(S, ⊤) Γ(S', ⊤))
  have : IsScalarTower Γ(S, ⊤) Γ(X.left, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤)
      Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(S', ⊤) Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(pullback p (X.hom ≫ p), ⊤)
      Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) := .of_algebraMap_smul fun r x ↦ by
    rw [← IsScalarTower.algebraMap_smul Γ(S', ⊤) r x,
      ← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) (algebraMap _ Γ(S', ⊤) r) x]
    exact congrArg (· • x) (Scheme.Hom.appLE_appLE_of_comp_eq rfl _ _ _ r).symm
  have : IsScalarTower Γ(S', ⊤) Γ(pullback p (pr₁ ≫ p), ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(S', ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  -- Flat base change of global sections along the two squares.
  have hi := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated pr₂ M H₁
    hS hS' p.preimage_top.ge (X.hom ≫ p).preimage_top.ge (by simpa using isCompact_univ)
    (by simpa using isQuasiSeparated_univ) (UY := ⊤) (by simp)
  have := quasiSeparatedSpace_of_quasiSeparated pr₂
  have hj := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated q₂
    ((Scheme.Modules.pullback pr₂).obj M) H₂ hS hS' p.preimage_top.ge
    (pr₁ ≫ p).preimage_top.ge (by simpa using isCompact_univ)
    (by simpa using isQuasiSeparated_univ) (UY := ⊤) (by simp)
  obtain ⟨i, hi, hiv⟩ : ∃ i : Γ(M, ⊤) →ₗ[Γ(S, ⊤)] Γ((Scheme.Modules.pullback pr₂).obj M, ⊤),
      IsBaseChange Γ(S', ⊤) i ∧ ∀ s,
        i s = Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge s :=
    ⟨_, hi, Scheme.Hom.pullbackSectionsLEBaseLinear_apply _ _ _ _ _ _ _⟩
  obtain ⟨j, hj, hjv⟩ : ∃ j : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) →ₗ[Γ(S, ⊤)]
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤),
      IsBaseChange Γ(S', ⊤) j ∧ ∀ u,
        j u = Scheme.Hom.pullbackSectionsLE q₂ _ ⊤ ⊤ (Scheme.Hom.preimage_top q₂).ge u :=
    ⟨_, hj, Scheme.Hom.pullbackSectionsLEBaseLinear_apply _ _ _ _ _ _ _⟩
  -- The invariant sections are the equalizer of `α = φ ∘ D.act^*` and `i = pr₂^*`.
  let α : Γ(M, ⊤) →ₗ[Γ(S, ⊤)] Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    { toFun t := φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t)
      map_add' _ _ := by simp only [map_add]
      map_smul' r t := by
        rw [← IsScalarTower.algebraMap_smul Γ(X.left, ⊤) r t, map_smulₛₗ,
          Scheme.Modules.Hom.app_smul, RingHom.id_apply,
          ← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) r]
        exact congrArg (· • _) (Scheme.Hom.appLE_appLE_of_comp_eq (D.act_hom_assoc p) _ _ _ r) }
  -- Their base changes along `Γ(S) ⟶ Γ(S')`, read on `S' ×_S (S' ×_S X)`. Both pull sections
  -- back along a map `a` over `S'`, so they are `Γ(S')`-linear.
  let toLin {a : pullback p (pr₁ ≫ p) ⟶ pullback p (X.hom ≫ p)} (ha : a ≫ pr₁ = q₁)
      (Φ : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) →ₛₗ[(a.appLE ⊤ ⊤ a.preimage_top.ge).hom]
        Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤)) :
      Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) →ₗ[Γ(S', ⊤)]
        Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    { toFun := Φ
      map_add' := Φ.map_add
      map_smul' c u := by
        rw [← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) c u, map_smulₛₗ,
          RingHom.id_apply, ← IsScalarTower.algebraMap_smul Γ(pullback p (pr₁ ≫ p), ⊤) c]
        exact congrArg (· • _) (Scheme.Hom.appLE_appLE_of_comp_eq ha _ _ _ c) }
  let ψ₁ := toLin (pullback.lift_fst _ _ _)
    ((((Scheme.Modules.pullbackComp q₂ pr₂).inv.app M).appₗ ⊤).comp
      (((modulesPullHom φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂)
        (pullback.lift_snd _ _ _).symm rfl).appₗ ⊤).comp
        (restrictSection pr₂ M μ[D] (μ[D] ≫ pr₂) rfl)))
  let ψ₂ := toLin (pullback.lift_fst _ _ _)
    ((((Scheme.Modules.pullbackComp q₂ pr₂).inv.app M).appₗ ⊤).comp
      (restrictSection pr₂ M ρ (q₂ ≫ pr₂) (pullback.lift_snd _ _ _)))
  -- `ψ₁` and `ψ₂` restrict along `i` to `j ∘ α` and `j ∘ i`, and the cocycle condition says that
  -- they agree on the image of `α`.
  have hf (s : Γ(M, ⊤)) : ψ₁ (i s) = j (α s) := by
    rw [hiv, hjv, ← pullbackComp_inv_restrictSection]
    simp only [ψ₁, toLin, α, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
    rw [← pullHom_restrictSection_pullbackSectionsLE φ s]
  have hg (s : Γ(M, ⊤)) : ψ₂ (i s) = j (i s) := by
    rw [hiv, hjv, ← pullbackComp_inv_restrictSection]
    simp only [ψ₂, toLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
    rw [restrictSection_pullbackSectionsLE, restrictSection_pullbackSectionsLE]
  have hspan (t : Γ(M, ⊤)) : α t ∈ Submodule.span Γ(S', ⊤) (i '' LinearMap.eqLocus α i) := by
    rw [← hi.eqLocus_eq_span_image_of_flat hj hf hg, LinearMap.mem_eqLocus]
    simp only [ψ₁, ψ₂, toLin, α, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
    rw [pullHom_restrictSection_app_pullbackSectionsLE φ t]
  -- So `α t` is a combination of pullbacks of invariant sections, and so `t` is a combination of
  -- invariant sections.
  refine eq_top_iff.mpr fun t _ ↦ mem_span_invariants_of_mem_span φ t ?_
  refine Submodule.span_le_restrictScalars Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤) _
    (Submodule.span_mono ?_ (hspan t))
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_eqLocus, hiv] at hm
  refine ⟨m, ?_, (hiv m).symm⟩
  simpa only [SetLike.mem_coe, ModuleDatum.mem_invariants_iff, α, LinearMap.coe_mk,
    AddHom.coe_mk, Scheme.Hom.pullbackSectionsLE_top] using hm

end Span

end TauCeti.DescentDatum
