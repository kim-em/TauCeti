/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import TauCeti.Geometry.Manifold.NonabelianCechH1
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Pullback
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Basic
public import TauCeti.Topology.Sheaves.Cech.Pullback
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cocycles of an abelian Lie group as Čech cocycles

Let $`G` be a commutative $`C^n` Lie group, written multiplicatively, and let
$`U : \iota \to \operatorname{Opens}(B)` be a family of opens of a manifold $`B`. The $`C^n`
functions from the opens of $`B` to $`G`, under pointwise multiplication and read additively, form a
presheaf of $`\mathbb{Z}`-modules {forward}`TauCeti.contMDiffAdditivePresheaf` applied to $`IB`,
$`IG`, $`n`, $`B` and $`G`, whose sections over $`W` are {name}`Additive` applied to the $`C^n` maps
$`W \to G` for the models $`IB` and $`IG`. Its Čech complex, the object of
{name (full := CategoryTheory.cechComplexFunctor)}`cechComplexFunctor` $`U`
at this presheaf, is Mathlib's native complex on ordered tuples of indices.

For commutative $`G`, the cocycle condition $`c(j, k) \cdot c(i, j) = c(i, k)` of a $`C^n` group
cocycle ({name}`TauCeti.IsContMDiffGroupCocycle`) is, additively, the Čech cocycle condition
$`c(j, k) - c(i, k) + c(i, j) = 0`, and a change $`c'(i, j) = h(j)^{-1} \cdot c(i, j) \cdot h(i)` of
the trivializations ({name}`TauCeti.IsContMDiffCohomologous`) changes $`c` by the Čech coboundary of
$`h`. Hence restricting each $`c(i, j)` to $`U i \cap U j` gives a Čech one-cocycle
({forward}`TauCeti.IsContMDiffGroupCocycle.cechCocycle`), and taking its class identifies the
nonabelian Čech $`H^1` of the cover with the degree one cohomology of the Čech complex
({forward}`TauCeti.NonabelianCechH1.cechHomologyEquiv`). The identification sends the base point to
zero and commutes with refinement of covers
({forward}`TauCeti.NonabelianCechH1.toCechHomology_refine`), and its inverse extends a Čech cocycle
by $`1` outside the overlaps
({forward}`TauCeti.NonabelianCechH1.cechHomologyEquiv_symm_toHomology`). It is an isomorphism of
groups for the pointwise product of cocycles ({name}`TauCeti.NonabelianCechH1.instCommGroup`): the
class of the tensor product of two bundles is the sum of their classes, and the class of the dual
bundle is the negative ({forward}`TauCeti.NonabelianCechH1.toCechHomology_mul`,
{forward}`TauCeti.NonabelianCechH1.toCechHomology_inv`).

For an open cover $`U` of $`B`, two principal $`G`-bundles with trivializations of their atlases
over the $`U(i)` are isomorphic exactly when their transition cocycles have the same class in
{name}`TauCeti.NonabelianCechH1`
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Classification")}`TauCeti.NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant`),
hence exactly when {forward}`TauCeti.NonabelianCechH1.toCechHomology` sends them to the same degree
one Čech class with coefficients in the $`C^n` functions to $`G`. For $`n = \infty`, forgetting the
$`\mathbb{Z}`-module structure identifies this cohomology with the Čech cohomology for the cover
$`U` of Mathlib's sheaf {name}`smoothSheafCommGroup`, read additively
({forward}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv`), compatibly with
refinement and coordinatewise on representatives
({forward}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_homologyπ`), so the class
of a smooth cocycle lands there ({forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv`,
{forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_mk`,
{forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_refine`). It also commutes with pullback
along a smooth map $`f : B' \to B`: the class of $`c \circ f` for the inverse-image family is the
image of the class of $`c` under the pullback map of Čech complexes whose coefficient map composes
smooth functions with $`f` ({forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_comap`). For
$`G` the circle, the classical Čech description of the first Chern class of a circle bundle applies
the connecting map of the smooth exponential sequence
$`0 \to \mathbb{Z} \to C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle}) \to 0` to the
class of its transition functions.

The construction of a global function from a section over an open set, needed to go back from Čech
cochains to {name}`TauCeti.IsContMDiffGroupCocycle`, extends the section by $`1` outside the open
set ({name}`ContMDiffMap.contMDiffOn_extend`); the extension is irrelevant, since the cocycle
conditions only constrain the values on the overlaps.

## Main definitions

* {forward}`TauCeti.contMDiffAdditivePresheaf` applied to $`IB`, $`IG`, $`n`, $`B` and $`G`: the
  presheaf of $`\mathbb{Z}`-modules of $`C^n` functions to $`G`, written additively.
* {forward}`TauCeti.IsContMDiffGroupCocycle.cechCocycle`: a $`C^n` cocycle as a Čech one-cocycle.
* {forward}`TauCeti.NonabelianCechH1.toCechHomology`: the class of a $`C^n` cocycle in degree one
  Čech cohomology.
* {forward}`TauCeti.NonabelianCechH1.cechHomologyEquiv`: the bijection between the nonabelian Čech
  $`H^1` and degree one Čech cohomology.
* {forward}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv`: for $`n = \infty`, the
  Čech cohomology for the cover $`U` of the presheaf of $`\mathbb{Z}`-modules is that of
  {name}`smoothSheafCommGroup`, read additively.
* {forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv`: the bijection between the nonabelian
  Čech $`H^1` of smooth cocycles and degree one Čech cohomology for the cover $`U` of
  {name}`smoothSheafCommGroup`.

## Main results

* {forward}`TauCeti.NonabelianCechH1.toCechHomology_bijective`: the class map is a bijection.
* {forward}`TauCeti.NonabelianCechH1.toCechHomology_eq_zero_iff`: a class maps to zero exactly when
  it is the base point.
* {forward}`TauCeti.NonabelianCechH1.toCechHomology_refine`: the class map commutes with refinement.
* {forward}`TauCeti.NonabelianCechH1.toCechHomology_mul`,
  {forward}`TauCeti.NonabelianCechH1.toCechHomology_inv`: the class map is a group homomorphism, and
  so is {forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv`
  ({forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_mul`,
  {forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_inv`).
* {forward}`TauCeti.NonabelianCechH1.cechHomologyEquiv_symm_toHomology`: the inverse bijection
  extends a Čech cocycle by $`1`.
* {forward}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_homologyπ`: the comparison
  with the Čech cohomology for the cover $`U` of {name}`smoothSheafCommGroup` sends a class to the
  class with the same coordinates.
* {forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_mk`: the class of a smooth cocycle in
  the Čech cohomology for the cover $`U` of {name}`smoothSheafCommGroup` is represented by its
  restrictions to the overlaps.
* {forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_refine`: the class in the Čech
  cohomology for the cover $`U` of {name}`smoothSheafCommGroup` commutes with refinement.
* {forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_comap`: it commutes with pullback along
  smooth maps.

## References

* F. Hirzebruch, _Topological Methods in Algebraic Geometry_, Springer, 1966, §3.1 (the first
  cohomology set of a covering with coefficients in a sheaf of groups, which for a sheaf of
  abelian groups is the first Čech cohomology group).
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace
open TauCeti.Topology.CechOne
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {n : ℕ∞ω}
  {B : Type u} [TopologicalSpace B] [ChartedSpace HB B]
  {G : Type u} [CommGroup G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG n G]

/-! ### The presheaf of $`C^n` functions to $`G` -/

variable (IB IG n B G) in
/-- *The presheaf of $`C^n` functions to a commutative Lie group {lean}`G`, as
$`\mathbb{Z}`-modules.* Its sections over an open $`W` are the $`C^n` functions $`W \to G` under
pointwise multiplication, written additively (the sections functor is
{lean}`fun W : Opens B => Additive C^n⟮IB, W; IG, G⟯`), and its restriction maps restrict
functions. -/
@[expose] def contMDiffAdditivePresheaf : (Opens (TopCat.of B))ᵒᵖ ⥤ ModuleCat.{u} ℤ where
  obj W := ModuleCat.of ℤ (Additive C^n⟮IB, (unop W : Opens B); IG, G⟯)
  map h := ModuleCat.ofHom
    (MonoidHom.toAdditive (ContMDiffMap.restrictMonoidHom IB IG G (leOfHom h.unop))).toIntLinearMap

namespace contMDiffAdditivePresheaf

variable {W : Opens (TopCat.of B)}

/-- The value at a point of a section of {name}`TauCeti.contMDiffAdditivePresheaf`. -/
def eval (f : (contMDiffAdditivePresheaf IB IG n B G).obj (op W)) (x : W) : G :=
  Additive.toMul (α := C^n⟮IB, (W : Opens B); IG, G⟯) f x

/-- Sections of {name}`TauCeti.contMDiffAdditivePresheaf` are determined by their values. -/
@[ext]
theorem ext {f g : (contMDiffAdditivePresheaf IB IG n B G).obj (op W)}
    (h : ∀ x, eval f x = eval g x) : f = g :=
  Additive.toMul.injective (ContMDiffMap.ext h)

@[simp]
theorem eval_zero (x : W) : eval (0 : (contMDiffAdditivePresheaf IB IG n B G).obj (op W)) x = 1 :=
  (rfl)

/-! The next lemmas take {lean}`(W : Opens B)` and write its section type with
{lean}`op (α := Opens B) W`: {tactic}`simp` indexes {lean}`Opens (TopCat.of B)` in a goal as
{lean}`Opens B`, while the key of a lemma stated over {lean}`(W : Opens (TopCat.of B))` keeps the
projection {lean}`(TopCat.of B).carrier`, so it would never match. -/

@[simp]
theorem eval_add {W : Opens B}
    (f g : (contMDiffAdditivePresheaf IB IG n B G).obj (op (α := Opens B) W)) (x : W) :
    eval (f + g) x = eval f x * eval g x :=
  (rfl)

@[simp]
theorem eval_neg {W : Opens B}
    (f : (contMDiffAdditivePresheaf IB IG n B G).obj (op (α := Opens B) W)) (x : W) :
    eval (-f) x = (eval f x)⁻¹ :=
  (rfl)

@[simp]
theorem eval_sub {W : Opens B}
    (f g : (contMDiffAdditivePresheaf IB IG n B G).obj (op (α := Opens B) W)) (x : W) :
    eval (f - g) x = eval f x / eval g x :=
  (rfl)

/-- Restriction of sections is restriction of functions. -/
@[simp]
theorem eval_map {W W' : Opens B} (h : W' ⟶ W)
    (f : (contMDiffAdditivePresheaf IB IG n B G).obj (op (α := Opens B) W)) (x : W') :
    eval ((contMDiffAdditivePresheaf IB IG n B G).map h.op f) x =
      eval f (inclusion (leOfHom h) x) :=
  (rfl)

/-- A section, extended by $`1` outside its domain, is a function which is $`C^n` on the domain. -/
theorem contMDiffOn_extend_eval (f : (contMDiffAdditivePresheaf IB IG n B G).obj (op W)) :
    ContMDiffOn IB IG n (Function.extend Subtype.val (eval f) 1) W :=
  ContMDiffMap.contMDiffOn_extend (W : Opens B) (Additive.toMul f) 1

/-- The section over an open {lean}`W` given by a function which is $`C^n` on {lean}`W`. -/
def ofContMDiffOn (W : Opens (TopCat.of B)) (f : B → G) (hf : ContMDiffOn IB IG n f W) :
    (contMDiffAdditivePresheaf IB IG n B G).obj (op W) :=
  Additive.ofMul ⟨fun x ↦ f x, hf.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩

@[simp]
theorem eval_ofContMDiffOn (f : B → G) (hf : ContMDiffOn IB IG n f W) (x : W) :
    eval (ofContMDiffOn W f hf) x = f x :=
  (rfl)

/-- Every section is the section given by its extension by $`1` outside its domain. -/
theorem ofContMDiffOn_extend_eval (f : (contMDiffAdditivePresheaf IB IG n B G).obj (op W)) :
    ofContMDiffOn W (Function.extend Subtype.val (eval f) 1) (contMDiffOn_extend_eval f) = f := by
  ext x
  rw [eval_ofContMDiffOn, Subtype.val_injective.extend_apply]

end contMDiffAdditivePresheaf

open contMDiffAdditivePresheaf

/-! ### $`C^n` cocycles as Čech cocycles -/

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {c c' : ι → ι → B → G}

/-- The Čech coboundary $`(d_{01} b) i j = b j - b i` of a zero-cochain, pointwise. -/
theorem contMDiffAdditivePresheaf.eval_d₀₁
    (b : ∀ i, (contMDiffAdditivePresheaf IB IG n B G).obj (op (U i))) (i j : ι)
    (x : ↥(U i ⊓ U j)) :
    eval (d₀₁ _ U b i j) x = eval (b j) ⟨x, x.property.2⟩ / eval (b i) ⟨x, x.property.1⟩ := by
  simp only [d₀₁_apply, eval_sub, eval_map]

/-- *The Čech cocycle condition, pointwise.* A one-cochain of the presheaf of $`C^n` functions to
{lean}`G` is a Čech cocycle exactly when its components satisfy the multiplicative cocycle identity
$`c(j, k) \cdot c(i, j) = c(i, k)` at every point of the triple overlaps: the additive Čech identity
$`c(j, k) - c(i, k) + c(i, j) = 0`, read in {lean}`G`. -/
theorem contMDiffAdditivePresheaf.mem_cocycles₁_iff_eval
    {c : ∀ i j : ι, (contMDiffAdditivePresheaf IB IG n B G).obj (op (U i ⊓ U j))} :
    c ∈ cocycles₁ _ U ↔ ∀ i j k b (hb : b ∈ U i ⊓ U j ⊓ U k),
      eval (c j k) ⟨b, hb.1.2, hb.2⟩ * eval (c i j) ⟨b, hb.1⟩ = eval (c i k) ⟨b, hb.1.1, hb.2⟩ := by
  rw [mem_cocycles₁_iff]
  refine forall₃_congr fun i j k ↦ ?_
  rw [contMDiffAdditivePresheaf.ext_iff, Subtype.forall]
  refine forall₂_congr fun b hb ↦ ?_
  simp only [eval_add, eval_sub, eval_zero, eval_map, inclusion_mk, div_mul_eq_mul_div, div_eq_one]

/-- *A $`C^n` cocycle of a commutative Lie group is a Čech cocycle.* The restrictions of the
$`c(i, j)` to the overlaps $`U i \cap U j` form a one-cocycle of the presheaf of $`C^n` functions to
{lean}`G`: the multiplicative cocycle identity $`c(j, k) \cdot c(i, j) = c(i, k)` is the additive
Čech identity $`c(j, k) - c(i, k) + c(i, j) = 0`. -/
def IsContMDiffGroupCocycle.cechCocycle
    (hc : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c) :
    cocycles₁ (contMDiffAdditivePresheaf IB IG n B G) U :=
  ⟨fun i j ↦ ofContMDiffOn (U i ⊓ U j) (c i j) (hc.contMDiffOn i j),
    mem_cocycles₁_iff_eval.2 hc.mul_eq⟩

@[simp]
theorem IsContMDiffGroupCocycle.eval_cechCocycle
    (hc : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c) (i j : ι) (x : ↥(U i ⊓ U j)) :
    eval (hc.cechCocycle.val i j) x = c i j x :=
  (rfl)

/-- *A Čech one-cocycle is a $`C^n` cocycle.* The sections of a Čech one-cocycle of the presheaf
of $`C^n` functions to {lean}`G`, extended by $`1` outside the overlaps, form a $`C^n` cocycle. -/
theorem isContMDiffGroupCocycle_extend (c : cocycles₁ (contMDiffAdditivePresheaf IB IG n B G) U) :
    IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B))
      fun i j ↦ Function.extend Subtype.val (eval (c.val i j)) 1 where
  mul_eq i j k b hb := by
    rw [Subtype.val_injective.extend_apply (eval (c.val j k)) 1 ⟨b, hb.1.2, hb.2⟩,
      Subtype.val_injective.extend_apply (eval (c.val i j)) 1 ⟨b, hb.1⟩,
      Subtype.val_injective.extend_apply (eval (c.val i k)) 1 ⟨b, hb.1.1, hb.2⟩]
    exact mem_cocycles₁_iff_eval.1 c.property i j k b hb
  contMDiffOn i j := contMDiffOn_extend_eval _

/-- The Čech cocycle of the $`C^n` cocycle obtained from a Čech cocycle by extension by $`1` is the
Čech cocycle itself. -/
@[simp]
theorem cechCocycle_isContMDiffGroupCocycle_extend
    (c : cocycles₁ (contMDiffAdditivePresheaf IB IG n B G) U) :
    (isContMDiffGroupCocycle_extend c).cechCocycle = c :=
  Subtype.ext <| funext fun _ ↦ funext fun _ ↦ ofContMDiffOn_extend_eval _

/-- The Čech cocycle of the pointwise product of two cocycles is the sum of their Čech cocycles. -/
@[simp]
theorem IsContMDiffGroupCocycle.cechCocycle_mul
    (hc : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c)
    (hc' : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c') :
    (hc.mul hc').cechCocycle = hc.cechCocycle + hc'.cechCocycle := by
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  ext x
  simp only [Submodule.coe_add, Pi.add_apply, eval_add, eval_cechCocycle, Pi.mul_apply]

/-- The Čech cocycle of the pointwise inverse of a cocycle is the negative of its Čech cocycle. -/
@[simp]
theorem IsContMDiffGroupCocycle.cechCocycle_inv
    (hc : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c) :
    hc.inv.cechCocycle = -hc.cechCocycle := by
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  ext x
  simp only [NegMemClass.coe_neg, Pi.neg_apply, eval_neg, eval_cechCocycle, Pi.inv_apply]

/-- *Cohomologous cocycles are Čech-cohomologous.* Two $`C^n` cocycles of a commutative Lie group
are $`C^n`-cohomologous exactly when their Čech cocycles differ by the Čech coboundary of a
zero-cochain: $`c'(i, j) = h(j)^{-1} \cdot c(i, j) \cdot h(i)` reads $`c - c' = d_{01} h`
additively. -/
theorem isContMDiffCohomologous_iff_exists_d₀₁_eq
    (hc : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c)
    (hc' : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c') :
    IsContMDiffCohomologous IB IG n (fun i ↦ (U i : Set B)) c c' ↔
      ∃ b, d₀₁ (contMDiffAdditivePresheaf IB IG n B G) U b =
        hc.cechCocycle.val - hc'.cechCocycle.val := by
  rw [isContMDiffCohomologous_iff]
  constructor
  · rintro ⟨h, hh, hcc'⟩
    refine ⟨fun i ↦ ofContMDiffOn (U i) (h i) (hh i), funext fun i ↦ funext fun j ↦ ?_⟩
    ext x
    simp only [eval_d₀₁, Pi.sub_apply, eval_sub]
    simp [hcc' i j x x.property, div_eq_div_iff_mul_eq_mul, mul_assoc]
  · rintro ⟨b, hb⟩
    refine ⟨fun i ↦ Function.extend Subtype.val (eval (b i)) 1,
      fun i ↦ contMDiffOn_extend_eval (b i), fun i j x hx ↦ ?_⟩
    have h := congrArg (eval · ⟨x, hx⟩) (congrFun (congrFun hb i) j)
    simp only [eval_d₀₁, Pi.sub_apply, eval_sub, IsContMDiffGroupCocycle.eval_cechCocycle,
      div_eq_div_iff_mul_eq_mul] at h
    simp [Subtype.val_injective.extend_apply (eval (b j)) 1 ⟨x, hx.2⟩,
      Subtype.val_injective.extend_apply (eval (b i)) 1 ⟨x, hx.1⟩, mul_assoc, ← h]

/-! ### The class map -/

namespace NonabelianCechH1

variable (U) in
/-- *The class of a $`C^n` cocycle of a commutative Lie group in degree one Čech cohomology* of
the presheaf of $`C^n` functions to {lean}`G`. -/
def toCechHomology :
    NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B)) →
      ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG n B G)).homology 1 :=
  lift (fun _ hc ↦ toHomology _ U hc.cechCocycle) fun _ _ hc hc' h ↦
    (toHomology_eq_iff _ U _ _).2 ((isContMDiffCohomologous_iff_exists_d₀₁_eq hc hc').1 h)

@[simp]
theorem toCechHomology_mk (hc : IsContMDiffGroupCocycle IB IG n (fun i ↦ (U i : Set B)) c) :
    toCechHomology U (mk c hc) = toHomology _ U hc.cechCocycle :=
  lift_mk _ _ c hc

variable (IB IG n G U)

theorem toCechHomology_injective : Function.Injective (toCechHomology (IB := IB) (IG := IG)
    (n := n) (G := G) U) := by
  intro x y
  induction x using ind with | mk c hc => ?_
  induction y using ind with | mk c' hc' => ?_
  rw [toCechHomology_mk, toCechHomology_mk, toHomology_eq_iff, mk_eq_mk_iff]
  exact (isContMDiffCohomologous_iff_exists_d₀₁_eq hc hc').2

theorem toCechHomology_surjective : Function.Surjective (toCechHomology (IB := IB) (IG := IG)
    (n := n) (G := G) U) := by
  intro z
  obtain ⟨c, rfl⟩ := toHomology_surjective _ U z
  exact ⟨mk _ (isContMDiffGroupCocycle_extend c), by
    rw [toCechHomology_mk, cechCocycle_isContMDiffGroupCocycle_extend]⟩

/-- *The nonabelian Čech $`H^1` of a commutative Lie group is degree one Čech cohomology*: the
class map {name}`TauCeti.NonabelianCechH1.toCechHomology` is a bijection. -/
theorem toCechHomology_bijective : Function.Bijective (toCechHomology (IB := IB) (IG := IG)
    (n := n) (G := G) U) :=
  ⟨toCechHomology_injective IB IG n G U, toCechHomology_surjective IB IG n G U⟩

variable {IB IG n G U}

/-- The base point maps to zero. -/
@[simp]
theorem toCechHomology_one :
    toCechHomology U (1 : NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B))) = 0 := by
  rw [one_def, toCechHomology_mk, ← (toHomology _ U).map_zero]
  refine congrArg _ <| Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  ext x
  simp only [IsContMDiffGroupCocycle.eval_cechCocycle, ZeroMemClass.coe_zero, Pi.zero_apply,
    eval_zero]

/-- A class maps to zero exactly when it is the base point. -/
@[simp]
theorem toCechHomology_eq_zero_iff {x : NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B))} :
    toCechHomology U x = 0 ↔ x = 1 := by
  rw [← toCechHomology_one, (toCechHomology_injective IB IG n G U).eq_iff]

variable (U) in
/-- *The nonabelian Čech $`H^1` of a commutative Lie group as degree one Čech cohomology.* For a
commutative $`C^n` Lie group {lean}`G`, taking Čech cocycles identifies the $`C^n` cocycles modulo
$`C^n` coboundaries with the degree one cohomology of the Čech complex of the presheaf of $`C^n`
functions to {lean}`G`. -/
def cechHomologyEquiv :
    NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B)) ≃
      ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG n B G)).homology 1 :=
  Equiv.ofBijective _ (toCechHomology_bijective IB IG n G U)

@[simp]
theorem cechHomologyEquiv_apply (x : NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B))) :
    cechHomologyEquiv U x = toCechHomology U x :=
  (rfl)

/-- The inverse of {name}`TauCeti.NonabelianCechH1.cechHomologyEquiv` sends the class of a Čech
cocycle to the class of its extension by $`1` outside the overlaps. -/
@[simp]
theorem cechHomologyEquiv_symm_toHomology
    (c : cocycles₁ (contMDiffAdditivePresheaf IB IG n B G) U) :
    (cechHomologyEquiv U).symm (toHomology _ U c) = mk _ (isContMDiffGroupCocycle_extend c) :=
  (cechHomologyEquiv U).symm_apply_eq.2 <| by
    rw [cechHomologyEquiv_apply, toCechHomology_mk, cechCocycle_isContMDiffGroupCocycle_extend]

/-- *The class map commutes with refinement.* For a refinement {lean}`φ` of {lean}`U` by {lean}`V`,
the class of the refined cocycle is the image of the class under the map on Čech cohomology induced
by {lean}`φ`. -/
theorem toCechHomology_refine {κ : Type u} {V : κ → Opens (TopCat.of B)}
    (φ : Limits.FormalCoproduct.mk _ V ⟶ Limits.FormalCoproduct.mk _ U)
    (x : NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B))) :
    toCechHomology V (refine φ.f (fun k ↦ leOfHom (φ.φ k)) x) =
      HomologicalComplex.homologyMap
        (TauCeti.CategoryTheory.cechComplexMap (contMDiffAdditivePresheaf IB IG n B G) φ) 1
        (toCechHomology U x) := by
  induction x using ind with | mk c hc => ?_
  rw [refine_mk, toCechHomology_mk, toCechHomology_mk, ← toHomology_cocyclesMap₁]
  congr 1
  refine Subtype.ext <| funext fun k ↦ funext fun l ↦ ?_
  rw [cocyclesMap₁_apply_coe, cochainsMap₁_apply]
  ext x
  simp only [eval_map, IsContMDiffGroupCocycle.eval_cechCocycle, Opens.coe_inf]

/-- *The class map is additive.* The class of the product of two classes, the tensor product
of the corresponding bundles, is the sum of their classes. -/
@[simp]
theorem toCechHomology_mul (x y : NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B))) :
    toCechHomology U (x * y) = toCechHomology U x + toCechHomology U y := by
  induction x using ind with | mk c hc => ?_
  induction y using ind with | mk c' hc' => ?_
  rw [mk_mul, toCechHomology_mk, toCechHomology_mk, toCechHomology_mk,
    IsContMDiffGroupCocycle.cechCocycle_mul, map_add]

/-- The class map sends the inverse of a class, the dual of the corresponding bundle, to the
negative of its class. -/
@[simp]
theorem toCechHomology_inv (x : NonabelianCechH1 IB IG n G (fun i ↦ (U i : Set B))) :
    toCechHomology U x⁻¹ = -toCechHomology U x := by
  induction x using ind with | mk c hc => ?_
  rw [mk_inv, toCechHomology_mk, toCechHomology_mk, IsContMDiffGroupCocycle.cechCocycle_inv,
    map_neg]

end NonabelianCechH1

/-! ### The sheaf of smooth functions as a sheaf of abelian groups

Forgetting the $`\mathbb{Z}`-module structure, the presheaf of smooth functions to $`G` is the
underlying presheaf of Mathlib's {name}`smoothSheafCommGroup`, read additively through
{name}`commGroupAddCommGroupEquivalence`. Its Čech cohomology for the family $`U`, as an abelian
group, is therefore the Čech cohomology for $`U` of the sheaf of smooth functions to $`G`, read
additively. -/

section Smooth

variable [LieGroup IG ∞ G]

variable (IB IG B G) in
/-- The presheaf of smooth functions to {lean}`G`, with its $`\mathbb{Z}`-module structure
forgotten, is the underlying presheaf of {name}`smoothSheafCommGroup`, read additively. -/
def contMDiffAdditivePresheaf.forget₂Iso :
    contMDiffAdditivePresheaf IB IG ∞ B G ⋙ forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u} ≅
      (smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor :=
  -- Intended definitional identification: over `W`, both sides are the abelian group
  -- `Additive C^∞⟮IB, W; IG, G⟯` (`forget₂` keeps the carrier and addition of `ModuleCat.of`, and
  -- `commGroupAddCommGroupEquivalence.functor` sends `CommGrpCat.of C^∞⟮IB, W; IG, G⟯` to
  -- `AddCommGrpCat.of (Additive _)`), and both restriction maps are restriction of functions
  -- (`ContMDiffMap.restrictMonoidHom`), so the components are identities and naturality is `rfl`.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

variable (U) in
/-- *Čech cohomology of the smooth functions to {lean}`G`, as an abelian group.* The Čech cohomology
for the family {lean}`U` of the presheaf of $`\mathbb{Z}`-modules of smooth functions to {lean}`G`
is, as an abelian group, the Čech cohomology for {lean}`U` of {name}`smoothSheafCommGroup` read
additively. -/
def contMDiffAdditivePresheaf.homologyCechComplexAddEquiv (q : ℕ) :
    ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).homology q ≃+
      ((cechComplexFunctor U).obj
        ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).homology
        q :=
  (TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso U
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}) (contMDiffAdditivePresheaf IB IG ∞ B G) q ≪≫
    HomologicalComplex.homologyMapIso
      ((cechComplexFunctor U).mapIso (contMDiffAdditivePresheaf.forget₂Iso IB IG B G)) q
    ).addCommGroupIsoToAddEquiv

/-- *{name}`homologyCechComplexAddEquiv` commutes with refinement.* For a refinement {lean}`φ` of
{lean}`U` by {lean}`V`, identifying the Čech cohomology for {lean}`V` after restricting along
{lean}`φ` is identifying it for {lean}`U` and then restricting along {lean}`φ`. -/
theorem contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_homologyMap_cechComplexMap
    {κ : Type u} {V : κ → Opens (TopCat.of B)}
    (φ : Limits.FormalCoproduct.mk _ V ⟶ Limits.FormalCoproduct.mk _ U) (q : ℕ)
    (x : ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).homology q) :
    homologyCechComplexAddEquiv V q (HomologicalComplex.homologyMap
        (TauCeti.CategoryTheory.cechComplexMap (contMDiffAdditivePresheaf IB IG ∞ B G) φ) q x) =
      HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap
        ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor) φ) q
        (homologyCechComplexAddEquiv U q x) := by
  -- naturality of `forget₂Iso` with respect to `φ`, on cohomology
  have h := congrArg (HomologicalComplex.homologyMap · q)
    (TauCeti.CategoryTheory.cechComplexMap_naturality _
      (contMDiffAdditivePresheaf.forget₂Iso IB IG B G).hom φ)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom
    ((CategoryTheory.cechComplexFunctorMapHomologyIso_hom_comp_homologyMap_cechComplexMap_assoc
      V (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}) (contMDiffAdditivePresheaf IB IG ∞ B G) φ q
      _).trans (_ ≫= h.symm)) x

/-- The components of {name}`TauCeti.contMDiffAdditivePresheaf.forget₂Iso` are identities. -/
@[simp]
theorem contMDiffAdditivePresheaf.forget₂Iso_hom_app (W : (Opens (TopCat.of B))ᵒᵖ) :
    (contMDiffAdditivePresheaf.forget₂Iso IB IG B G).hom.app W = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of {name}`TauCeti.contMDiffAdditivePresheaf.forget₂Iso` are
identities. -/
@[simp]
theorem contMDiffAdditivePresheaf.forget₂Iso_inv_app (W : (Opens (TopCat.of B))ᵒᵖ) :
    (contMDiffAdditivePresheaf.forget₂Iso IB IG B G).inv.app W = 𝟙 _ :=
  (rfl)

/-- *{name}`forget₂Iso` pointwise.* The section of {name}`smoothSheafCommGroup`, read additively,
that {name}`TauCeti.contMDiffAdditivePresheaf.forget₂Iso` assigns to a section {lean}`f` takes the
values of {lean}`f`. Not a simp lemma: {tactic}`simp` cannot index its left-hand side, so use it
with {tactic}`rw`. -/
theorem contMDiffAdditivePresheaf.toMul_forget₂Iso_hom_app_apply {W : Opens (TopCat.of B)}
    (f : (contMDiffAdditivePresheaf IB IG ∞ B G).obj (op W)) (x : W) :
    Additive.toMul (α := C^∞⟮IB, (W : Opens B); IG, G⟯)
        ((contMDiffAdditivePresheaf.forget₂Iso IB IG B G).hom.app (op W) f) x =
      eval f x :=
  (rfl)

/-- *The inverse of {name}`forget₂Iso` pointwise.* The section of the presheaf of
$`\mathbb{Z}`-modules of smooth functions that the inverse of
{name}`TauCeti.contMDiffAdditivePresheaf.forget₂Iso` assigns to a section {lean}`g` of
{name}`smoothSheafCommGroup`, read additively, takes the values of {lean}`g`. Not a simp lemma:
{tactic}`simp` cannot index its left-hand side, so use it with {tactic}`rw`. -/
theorem contMDiffAdditivePresheaf.eval_forget₂Iso_inv_app {W : Opens (TopCat.of B)}
    (g : ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor).obj
      (op W)) (x : W) :
    eval ((contMDiffAdditivePresheaf.forget₂Iso IB IG B G).inv.app (op W) g) x =
      Additive.toMul (α := C^∞⟮IB, (W : Opens B); IG, G⟯) g x :=
  (rfl)

/-- A section {lean}`g` of {name}`smoothSheafCommGroup`, read additively, is the image under
{name}`TauCeti.contMDiffAdditivePresheaf.forget₂Iso` of a section {lean}`f` exactly when they take
the same values. This discharges the coordinate hypotheses of
{forward}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_toHomology` and
{forward}`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv_mk` pointwise. -/
theorem contMDiffAdditivePresheaf.eq_forget₂Iso_hom_app_iff {W : Opens (TopCat.of B)}
    (g : ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor).obj
      (op W))
    (f : (contMDiffAdditivePresheaf IB IG ∞ B G).obj (op W)) :
    g = (contMDiffAdditivePresheaf.forget₂Iso IB IG B G).hom.app (op W) f ↔
      ∀ x, Additive.toMul (α := C^∞⟮IB, (W : Opens B); IG, G⟯) g x = eval f x :=
  ⟨fun h x ↦ h ▸ toMul_forget₂Iso_hom_app_apply f x, fun h ↦
    Additive.toMul.injective (α := C^∞⟮IB, (W : Opens B); IG, G⟯)
      (ContMDiffMap.ext fun x ↦ (h x).trans (toMul_forget₂Iso_hom_app_apply f x).symm)⟩

variable (U) in
/-- The isomorphism of Čech cycles underlying
{name}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv`. -/
private def contMDiffAdditivePresheaf.cyclesIso (q : ℕ) :
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).obj
        (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).cycles q) ≅
      ((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor)).cycles q :=
  ((((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).sc q).mapCyclesIso
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})).symm ≪≫
    HomologicalComplex.cyclesMapIso ((CategoryTheory.cechComplexFunctorMapIso U
        (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})).app
          (contMDiffAdditivePresheaf IB IG ∞ B G) ≪≫
      (cechComplexFunctor U).mapIso (forget₂Iso IB IG B G)) q

variable (U) in
/-- {name}`TauCeti.contMDiffAdditivePresheaf.homologyCechComplexAddEquiv` sends the class of a cycle
to the class of its image under {name}`cyclesIso`. -/
private theorem contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_homologyπ_cyclesIso (q : ℕ)
    (y : ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).cycles q) :
    homologyCechComplexAddEquiv U q
        (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).homologyπ q y) =
      ((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor)).homologyπ q ((cyclesIso U q).hom y) := by
  have hπ : (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).map
      (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).homologyπ q) ≫
      (CategoryTheory.cechComplexFunctorMapHomologyIso U
        (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
        (contMDiffAdditivePresheaf IB IG ∞ B G) q).hom ≫
      HomologicalComplex.homologyMap ((cechComplexFunctor U).map (forget₂Iso IB IG B G).hom) q =
        (cyclesIso U q).hom ≫ ((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
          commGroupAddCommGroupEquivalence.functor)).homologyπ q := by
    rw [CategoryTheory.cechComplexFunctorMapHomologyIso_hom, Category.assoc,
      Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
      HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.homologyπ_naturality]
    simp only [cyclesIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.cyclesMapIso_hom,
      Iso.app_hom, Functor.mapIso_hom, HomologicalComplex.cyclesMap_comp, Category.assoc]
  exact (ConcreteCategory.congr_hom hπ y).trans (ConcreteCategory.comp_apply _ _ _)

variable (U) in
/-- {name}`cyclesIso` acts on each coordinate of a Čech cycle as the identity. -/
private theorem contMDiffAdditivePresheaf.π_iCycles_cyclesIso_hom (q : ℕ)
    (y : ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).cycles q)
    (a : Fin (q + 1) → ι) :
    Limits.Pi.π (fun a : Fin (q + 1) → ι ↦ ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor).obj (op (∏ᶜ fun j ↦ U (a j)))) a
        (((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
          commGroupAddCommGroupEquivalence.functor)).iCycles q ((cyclesIso U q).hom y)) =
      (forget₂Iso IB IG B G).hom.app _
        (Limits.Pi.π (fun a : Fin (q + 1) → ι ↦
            (contMDiffAdditivePresheaf IB IG ∞ B G).obj (op (∏ᶜ fun j ↦ U (a j)))) a
          (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).iCycles q y)) := by
  -- the comparison of Čech complexes underlying `cyclesIso`
  let g := (CategoryTheory.cechComplexFunctorMapIso U
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})).hom.app
        (contMDiffAdditivePresheaf IB IG ∞ B G) ≫
    (cechComplexFunctor U).map (forget₂Iso IB IG B G).hom
  have hc : (cyclesIso U q).hom =
      ((((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).sc q).mapCyclesIso
        (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})).inv ≫ HomologicalComplex.cyclesMap g q :=
    rfl
  -- `cyclesIso` is `g` on the underlying chains; the domain of `cyclesIso` is only defeq to the
  -- cycles of the mapped complex, so the steps are composed as terms rather than rewrites
  have hi : (cyclesIso U q).hom ≫ ((cechComplexFunctor U).obj
      ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).iCycles q =
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).map
        (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).iCycles q) ≫ g.f q :=
    (hc =≫ _).trans <| (Category.assoc _ _ _).trans ((_ ≫= HomologicalComplex.cyclesMap_i g q).trans
      ((Category.assoc _ _ _).symm.trans (Functor.mapCyclesIso_inv_comp_iCycles _ _ _ _ =≫ _)))
  -- `g` acts on each factor of the Čech terms as the component of `forget₂Iso`
  have hg : g.f q ≫
      Limits.Pi.π (fun a : Fin (q + 1) → ι ↦ ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor).obj (op (∏ᶜ fun j ↦ U (a j)))) a =
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).map (Limits.Pi.π (fun a : Fin (q + 1) → ι ↦
        (contMDiffAdditivePresheaf IB IG ∞ B G).obj (op (∏ᶜ fun j ↦ U (a j)))) a) ≫
      (forget₂Iso IB IG B G).hom.app _ := by
    dsimp only [g, HomologicalComplex.comp_f]
    rw [CategoryTheory.cechComplexFunctorMapIso_hom]
    exact (Category.assoc _ _ _).trans
      ((_ ≫= CategoryTheory.cechComplexFunctor_map_f_π U _ (forget₂Iso IB IG B G).hom q a).trans
        ((Category.assoc _ _ _).symm.trans
          (CategoryTheory.cechComplexFunctorMap_app_f_π U
            (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
            (contMDiffAdditivePresheaf IB IG ∞ B G) q a =≫ _)))
  exact ConcreteCategory.congr_hom ((Category.assoc _ _ _).symm.trans
    ((hi =≫ _).trans ((Category.assoc _ _ _).trans (_ ≫= hg)))) y

variable (U) in
/-- *{name}`homologyCechComplexAddEquiv` on representatives.* It sends the class of a Čech cycle
{lean}`y` of the presheaf of $`\mathbb{Z}`-modules of smooth functions to the class of the Čech
cycle {lean}`z` of {name}`smoothSheafCommGroup`, read additively, with the same coordinates. -/
theorem contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_homologyπ (q : ℕ)
    (y : ((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).cycles q)
    (z : ((cechComplexFunctor U).obj
      ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).cycles q)
    (h : ∀ a : Fin (q + 1) → ι,
      Limits.Pi.π (fun a : Fin (q + 1) → ι ↦ ((smoothSheafCommGroup IB IG B G).obj ⋙
          commGroupAddCommGroupEquivalence.functor).obj (op (∏ᶜ fun j ↦ U (a j)))) a
          (((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
            commGroupAddCommGroupEquivalence.functor)).iCycles q z) =
        (forget₂Iso IB IG B G).hom.app _
          (Limits.Pi.π (fun a : Fin (q + 1) → ι ↦
              (contMDiffAdditivePresheaf IB IG ∞ B G).obj (op (∏ᶜ fun j ↦ U (a j)))) a
            (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).iCycles q y))) :
    homologyCechComplexAddEquiv U q
        (((cechComplexFunctor U).obj (contMDiffAdditivePresheaf IB IG ∞ B G)).homologyπ q y) =
      ((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor)).homologyπ q z := by
  rw [homologyCechComplexAddEquiv_homologyπ_cyclesIso]
  congr 1
  exact HomologicalComplex.addCommGrpCat_iCycles_injective _ q <|
    Limits.Concrete.Pi.map_ext _ (𝟭 _) _ _ fun a ↦
      (π_iCycles_cyclesIso_hom U q y a).trans (h a).symm

variable (U) in
/-- *{name}`homologyCechComplexAddEquiv` on the class of a cocycle.* It sends the class of a Čech
one-cocycle {lean}`c` of the presheaf of $`\mathbb{Z}`-modules of smooth functions to the class of
any Čech cycle {lean}`z` of {name}`smoothSheafCommGroup`, read additively, whose coordinate indexed
by $`a` of type {lean}`Fin 2 → ι` is the restriction of $`c(a(0), a(1))`. -/
theorem contMDiffAdditivePresheaf.homologyCechComplexAddEquiv_toHomology
    (c : cocycles₁ (contMDiffAdditivePresheaf IB IG ∞ B G) U)
    (z : ((cechComplexFunctor U).obj
      ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).cycles 1)
    (hz : ∀ a : Fin 2 → ι,
      Limits.Pi.π (fun a : Fin 2 → ι ↦ ((smoothSheafCommGroup IB IG B G).obj ⋙
          commGroupAddCommGroupEquivalence.functor).obj (op (∏ᶜ fun j ↦ U (a j)))) a
          (((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
            commGroupAddCommGroupEquivalence.functor)).iCycles 1 z) =
        (forget₂Iso IB IG B G).hom.app _
          ((contMDiffAdditivePresheaf IB IG ∞ B G).map
            (homOfLE (le_inf (leOfHom (Limits.Pi.π _ 0)) (leOfHom (Limits.Pi.π _ 1)))).op
            (c.val (a 0) (a 1)))) :
    homologyCechComplexAddEquiv U 1 (toHomology _ U c) =
      ((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor)).homologyπ 1 z := by
  have h (a : Fin 2 → ι) := π_iCycles_cyclesIso_hom U 1 ((cyclesIso U 1).inv z) a
  rw [Iso.inv_hom_id_apply] at h
  -- the components of `forget₂Iso` are identities
  rw [toHomology_eq_homologyπ _ U c ((cyclesIso U 1).inv z) fun a ↦ (h a).symm.trans (hz a),
    homologyCechComplexAddEquiv_homologyπ_cyclesIso, Iso.inv_hom_id_apply]

variable (U) in
/-- *The transition class in the Čech cohomology for {lean}`U` of the sheaf of smooth functions.*
For a commutative Lie group {lean}`G`, the nonabelian Čech $`H^1` of smooth cocycles on {lean}`U` is
in bijection with the degree one Čech cohomology for the cover {lean}`U` of the sheaf
{name}`smoothSheafCommGroup` of smooth functions to {lean}`G`, read additively. -/
def NonabelianCechH1.smoothCechHomologyEquiv :
    NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B)) ≃
      ((cechComplexFunctor U).obj
        ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).homology
        1 :=
  (NonabelianCechH1.cechHomologyEquiv U).trans (homologyCechComplexAddEquiv U 1).toEquiv

@[simp]
theorem NonabelianCechH1.smoothCechHomologyEquiv_apply
    (x : NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B))) :
    smoothCechHomologyEquiv U x = homologyCechComplexAddEquiv U 1 (toCechHomology U x) :=
  (rfl)

@[simp]
theorem NonabelianCechH1.smoothCechHomologyEquiv_symm_apply
    (y : ((cechComplexFunctor U).obj
      ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).homology
      1) :
    (smoothCechHomologyEquiv U).symm y =
      (cechHomologyEquiv U).symm ((homologyCechComplexAddEquiv U 1).symm y) :=
  (rfl)

/-- *The smooth transition class on representatives.* The class of a smooth cocycle {lean}`c` in the
Čech cohomology for the cover {lean}`U` of {name}`smoothSheafCommGroup` is the class of any Čech
cycle whose coordinate indexed by $`a` of type {lean}`Fin 2 → ι` is the restriction of
$`c(a(0), a(1))`. -/
theorem NonabelianCechH1.smoothCechHomologyEquiv_mk
    (hc : IsContMDiffGroupCocycle IB IG ∞ (fun i ↦ (U i : Set B)) c)
    (z : ((cechComplexFunctor U).obj
      ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor)).cycles 1)
    (hz : ∀ a : Fin 2 → ι,
      Limits.Pi.π (fun a : Fin 2 → ι ↦ ((smoothSheafCommGroup IB IG B G).obj ⋙
          commGroupAddCommGroupEquivalence.functor).obj (op (∏ᶜ fun j ↦ U (a j)))) a
          (((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
            commGroupAddCommGroupEquivalence.functor)).iCycles 1 z) =
        (contMDiffAdditivePresheaf.forget₂Iso IB IG B G).hom.app _
          ((contMDiffAdditivePresheaf IB IG ∞ B G).map
            (homOfLE (le_inf (leOfHom (Limits.Pi.π _ 0)) (leOfHom (Limits.Pi.π _ 1)))).op
            (hc.cechCocycle.val (a 0) (a 1)))) :
    smoothCechHomologyEquiv U (mk c hc) =
      ((cechComplexFunctor U).obj ((smoothSheafCommGroup IB IG B G).obj ⋙
        commGroupAddCommGroupEquivalence.functor)).homologyπ 1 z := by
  rw [smoothCechHomologyEquiv_apply, toCechHomology_mk]
  exact homologyCechComplexAddEquiv_toHomology U _ z hz

/-- The base point maps to zero. -/
@[simp]
theorem NonabelianCechH1.smoothCechHomologyEquiv_one :
    smoothCechHomologyEquiv U (1 : NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B))) = 0 := by
  rw [smoothCechHomologyEquiv_apply, toCechHomology_one, map_zero]

/-- *The smooth transition class commutes with refinement.* For a refinement {lean}`φ` of {lean}`U`
by {lean}`V`, the class of the refined cocycle in the Čech cohomology for {lean}`V` of
{name}`smoothSheafCommGroup` is the image of the class under the map induced by {lean}`φ`. -/
theorem NonabelianCechH1.smoothCechHomologyEquiv_refine {κ : Type u}
    {V : κ → Opens (TopCat.of B)}
    (φ : Limits.FormalCoproduct.mk _ V ⟶ Limits.FormalCoproduct.mk _ U)
    (x : NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B))) :
    smoothCechHomologyEquiv V (refine φ.f (fun k ↦ leOfHom (φ.φ k)) x) =
      HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap
        ((smoothSheafCommGroup IB IG B G).obj ⋙ commGroupAddCommGroupEquivalence.functor) φ) 1
        (smoothCechHomologyEquiv U x) := by
  rw [smoothCechHomologyEquiv_apply, toCechHomology_refine,
    homologyCechComplexAddEquiv_homologyMap_cechComplexMap, smoothCechHomologyEquiv_apply]

/-- *The smooth transition class is additive.* The class of the product of two classes, the
tensor product of the corresponding bundles, is the sum of their classes. -/
theorem NonabelianCechH1.smoothCechHomologyEquiv_mul
    (x y : NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B))) :
    smoothCechHomologyEquiv U (x * y) =
      smoothCechHomologyEquiv U x + smoothCechHomologyEquiv U y := by
  rw [smoothCechHomologyEquiv_apply, toCechHomology_mul, map_add, smoothCechHomologyEquiv_apply,
    smoothCechHomologyEquiv_apply]

/-- The smooth transition class of the inverse of a class, the dual of the corresponding bundle,
is the negative of its class. -/
theorem NonabelianCechH1.smoothCechHomologyEquiv_inv
    (x : NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B))) :
    smoothCechHomologyEquiv U x⁻¹ = -smoothCechHomologyEquiv U x := by
  rw [smoothCechHomologyEquiv_apply, toCechHomology_inv, map_neg, smoothCechHomologyEquiv_apply]

variable {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*}
  [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type u} [TopologicalSpace B']
  [ChartedSpace HB' B']

/-- *The smooth transition class commutes with pullback.* For a smooth map $`f : B' \to B`, the
class of the pulled back cocycle $`c \circ f` in the Čech cohomology for the inverse-image family
$`f^{-1}(U i)` of {name}`smoothSheafCommGroup` is the image of the class of $`c` under the pullback
map of Čech complexes whose coefficient map composes smooth functions with {lean}`f`
({name}`ContMDiff.smoothSheafCommGroupHom`). -/
theorem NonabelianCechH1.smoothCechHomologyEquiv_comap {f : B' → B} (hf : ContMDiff IB' IB ∞ f)
    (x : NonabelianCechH1 IB IG ∞ G (fun i ↦ (U i : Set B))) :
    smoothCechHomologyEquiv (fun i ↦ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (U i))
        (comap hf x) =
      HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback (A := AddCommGrpCat.{u})
        (Q := (smoothSheafCommGroup IB' IG B' G).obj ⋙ commGroupAddCommGroupEquivalence.functor)
        (TopCat.ofHom ⟨f, hf.continuous⟩) U (Functor.whiskerRight
          (hf.smoothSheafCommGroupHom IB' IB IG G).hom commGroupAddCommGroupEquivalence.functor)) 1
        (smoothCechHomologyEquiv U x) := by
  induction x using ind with | mk c hc => ?_
  -- a Čech cycle of `smoothSheafCommGroup` representing the class of `c`
  obtain ⟨y, hy⟩ := exists_π_iCycles_eq _ U hc.cechCocycle
  have hz (a : Fin 2 → ι) := (contMDiffAdditivePresheaf.π_iCycles_cyclesIso_hom U 1 y a).trans
    (congrArg _ (hy a))
  rw [smoothCechHomologyEquiv_mk hc _ hz,
    HomologicalComplex.addCommGrpCat_homologyMap_homologyπ_apply, comap_mk]
  refine smoothCechHomologyEquiv_mk
    (U := fun i ↦ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (U i)) (hc.comap hf) _
    fun a ↦ ?_
  rw [HomologicalComplex.addCommGrpCat_iCycles_cyclesMap_apply]
  refine (ConcreteCategory.congr_hom (TopCat.Hom.cechComplexPullback_f_π (A := AddCommGrpCat.{u})
    (Q := (smoothSheafCommGroup IB' IG B' G).obj ⋙ commGroupAddCommGroupEquivalence.functor) _ U
    (Functor.whiskerRight (hf.smoothSheafCommGroupHom IB' IB IG G).hom
      commGroupAddCommGroupEquivalence.functor) 1 a) _).trans ?_
  refine ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (hz a))).trans ?_
  -- both sections are `x ↦ c (a 0) (a 1) (f x)`: the pullback composes with `f`, and the
  -- remaining restrictions are inclusions of opens
  exact Additive.toMul.injective (ContMDiffMap.ext fun x ↦
    (hf.smoothSheafCommGroupHom_hom_app_apply (U := ∏ᶜ fun j ↦ U (a j)) _ _).trans
      rfl)

end Smooth

end TauCeti
