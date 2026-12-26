/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting $`p`-adic tests along base-ring endomorphisms

Given a ring homomorphism $`g` (a ring endomorphism of $`R`) (for instance a Galois automorphism
$`g \in G_p` acting on $`O_C`), twisting a $`p`-adic test $`c`, an object of
{name}`TauCeti.PadicTest` for $`p` and $`R` precomposes its structure map with $`g`, leaving the
underlying rings of its product ring $`A = \operatorname{ProdRing}(c)`, tilt $`A^\flat`, and generic
ring $`A[1/p]` unchanged while twisting their algebra structures by $`g`.

## Main definitions and results

* {forward}`TauCeti.PadicTest.twist`
  ({forward (full := TauCeti.PadicTest.twist_prodRing)}`twist_prodRing`,
  {forward (full := TauCeti.PadicTest.twist_structureMap)}`twist_structureMap`,
  {forward (full := TauCeti.PadicTest.algebraMap_twist)}`algebraMap_twist`,
  {forward (full := TauCeti.PadicTest.twist_id)}`twist_id`,
  {forward (full := TauCeti.PadicTest.twist_twist)}`twist_twist`),
  {forward}`TauCeti.PadicTest.twistHom`, and {forward}`TauCeti.PadicTest.twistIsoOfEq`: the twisted
  $`p`-adic test {forward}`TauCeti.PadicTest.twist` of $`c` by $`g`, the induced morphism
  $`\operatorname{twist}(c, g) \to \operatorname{twist}(d, g)`, and the identity isomorphism between
  twists with equal structure maps.
* {forward}`TauCeti.PadicTest.twistFunctor`
  ({forward (full := TauCeti.PadicTest.twistFunctor_obj)}`twistFunctor_obj`,
  {forward (full := TauCeti.PadicTest.twistFunctor_map)}`twistFunctor_map`,
  {forward (full := TauCeti.PadicTest.twistFunctor_id)}`twistFunctor_id`,
  {forward (full := TauCeti.PadicTest.twistFunctor_comp)}`twistFunctor_comp`): the endofunctor
  $`\operatorname{PadicTest}(p, R) \to \operatorname{PadicTest}(p, R)` of twisting by $`g`.
* {forward}`TauCeti.PadicTest.twistEquiv`: for a ring automorphism $`g \colon R \simeq_{+*} R`, the
  induced autoequivalence $`\operatorname{PadicTest}(p, R) \simeq \operatorname{PadicTest}(p, R)`.
* {forward}`TauCeti.PadicTest.genericRingMap_twistHom`: twisting a morphism of $`p`-adic tests
  leaves its underlying generic-ring homomorphism unchanged.
* {forward}`TauCeti.PadicTest.twistRingFunctorIso`, {forward}`TauCeti.PadicTest.twistTiltRingIso`,
  and {forward}`TauCeti.PadicTest.twistGenericRingIso`: the composites of
  $`\operatorname{twistFunctor}(g)` with the underlying ring, tilt ring, and generic ring functors
  are naturally isomorphic to the untwisted functors.
* {forward}`TauCeti.PadicTest.twistAlgFunctorIso` and {forward}`TauCeti.PadicTest.twistPointsIso`:
  when $`g` (a ring endomorphism of $`R`) fixes a base map $`\varphi` (a ring homomorphism from $`S`
  to $`R`) ($`g \circ \varphi = \varphi`), the composites of $`\operatorname{twistFunctor}(g)` with
  the restricted $`S`-algebra functor
  $`\operatorname{algFunctor} \ggg \operatorname{restrictScalars}(\varphi)` and with the functor of
  points $`c \mapsto Y(\operatorname{ProdRing}(c))` (that is,
  $`\operatorname{algFunctor} \ggg \operatorname{restrictScalars}(\varphi) \ggg Y`) are naturally
  isomorphic to the untwisted functors.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [src/Lib/PadicComparison/Descent/TestCategory.lean][TestCategory] (the source's twist of
a p-adic test) and [src/Lib/PadicComparison/HodgeTate/PeriodMap.lean][PeriodMap] (the source's
twisted-algebra comparison, the source's twisted-points comparison).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TestCategory]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/TestCategory.lean
[PeriodMap]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/PeriodMap.lean
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti.PadicTest

/-- Twist a {lean}`p`-adic test {lean}`c` over {lean}`R` by a ring endomorphism {lean}`g : R →+* R`,
precomposing its structure map with {lean}`g` and keeping the same cells and product ring. -/
@[expose]
def twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R) (c : PadicTest p R) :
    PadicTest p R where
  Index := c.Index
  Cell := c.Cell
  nonempty := c.nonempty
  commRing := c.commRing
  isCell := c.isCell
  structureMap := c.structureMap.comp g

/-- Twisting leaves the underlying product ring unchanged. -/
@[simp]
theorem twist_prodRing {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (c.twist g).ProdRing = c.ProdRing :=
  (rfl)

/-- The structure map of {lean}`c.twist g` is {lean}`c.structureMap.comp g`. -/
@[simp]
theorem twist_structureMap {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (c.twist g).structureMap = c.structureMap.comp g :=
  (rfl)

/-- The {lean}`R`-algebra map of {lean}`c.twist g` is {lean}`(algebraMap R c.ProdRing).comp g`. -/
theorem algebraMap_twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    algebraMap R (c.twist g).ProdRing = (algebraMap R c.ProdRing).comp g := by
  rw [algebraMap_prodRing, twist_structureMap, algebraMap_prodRing]

/-- Twisting a {lean}`p`-adic test by the identity ring homomorphism leaves it unchanged. -/
@[simp]
theorem twist_id {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R) :
    c.twist (RingHom.id R) = c :=
  (rfl)

/-- Iterated twisting composes the twisting endomorphisms. -/
@[simp]
theorem twist_twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g h : R →+* R)
    (c : PadicTest p R) : (c.twist g).twist h = c.twist (g.comp h) :=
  (rfl)

/-- Twisting a morphism of {lean}`p`-adic tests {lean}`f : c.ProdRing →ₐ[R] d.ProdRing` by
{lean}`g : R →+* R` keeps the same underlying ring homomorphism. -/
def twistHom {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing) :
    (c.twist g).ProdRing →ₐ[R] (d.twist g).ProdRing where
  toRingHom := f.toRingHom
  commutes' r := f.commutes (g r)

@[simp]
theorem twistHom_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing) (x : c.ProdRing) :
    twistHom g f x = f x :=
  (rfl)

/-- The endofunctor of twisting {lean}`p`-adic tests by {lean}`g : R →+* R`. -/
@[expose]
def twistFunctor {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R) :
    PadicTest p R ⥤ PadicTest p R where
  obj c := c.twist g
  map f := twistHom g f
  map_id _ := by exact AlgHom.ext fun _ ↦ rfl
  map_comp _ _ := by exact AlgHom.ext fun _ ↦ rfl

@[simp]
theorem twistFunctor_obj {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (twistFunctor (p := p) g).obj c = c.twist g :=
  (rfl)

@[simp]
theorem twistFunctor_map {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c ⟶ d) :
    (twistFunctor (p := p) g).map f = twistHom g f :=
  (rfl)

/-- Twisting by the identity ring homomorphism is the identity functor. -/
theorem twistFunctor_id (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    twistFunctor (p := p) (RingHom.id R) = 𝟭 (PadicTest p R) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ AlgHom.ext fun _ ↦ rfl

/-- Twisting by a composite {lean}`g.comp h` is
{lean}`twistFunctor (p := p) g ⋙ twistFunctor (p := p) h`. -/
theorem twistFunctor_comp {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g h : R →+* R) :
    twistFunctor (p := p) (g.comp h) = twistFunctor (p := p) g ⋙ twistFunctor (p := p) h :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ AlgHom.ext fun _ ↦ rfl

/-- Two twists of the same {lean}`p`-adic test {lean}`c` with equal structure maps are isomorphic
via the identity ring homomorphism on {lean}`c.ProdRing`. -/
def twistIsoOfEq {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)
    {g h : R →+* R} (e : c.structureMap.comp g = c.structureMap.comp h) :
    c.twist g ≅ c.twist h where
  hom := { toRingHom := RingHom.id c.ProdRing
           commutes' r := RingHom.congr_fun e r }
  inv := { toRingHom := RingHom.id c.ProdRing
           commutes' r := (RingHom.congr_fun e r).symm }
  hom_inv_id := AlgHom.ext fun _ ↦ rfl
  inv_hom_id := AlgHom.ext fun _ ↦ rfl

@[simp]
theorem twistIsoOfEq_hom_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) {g h : R →+* R} (e : c.structureMap.comp g = c.structureMap.comp h)
    (x : c.ProdRing) :
    DFunLike.coe (F := (c.twist g).ProdRing →ₐ[R] (c.twist h).ProdRing)
      (c.twistIsoOfEq e).hom x = x :=
  (rfl)

@[simp]
theorem twistIsoOfEq_inv_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) {g h : R →+* R} (e : c.structureMap.comp g = c.structureMap.comp h)
    (x : c.ProdRing) :
    DFunLike.coe (F := (c.twist h).ProdRing →ₐ[R] (c.twist g).ProdRing)
      (c.twistIsoOfEq e).inv x = x :=
  (rfl)

-- Marked `@[expose]` so Lean's module system exposes `functor`/`inverse` in the types of the
-- public unit/counit component lemmas below.
/-- A ring automorphism {lean}`g : R ≃+* R` induces an autoequivalence of {lean}`PadicTest p R`. -/
@[expose]
def twistEquiv {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R ≃+* R) :
    PadicTest p R ≌ PadicTest p R where
  functor := twistFunctor g.toRingHom
  inverse := twistFunctor g.symm.toRingHom
  unitIso := NatIso.ofComponents
    (fun c ↦ c.twistIsoOfEq (g := RingHom.id R) (h := g.toRingHom.comp g.symm.toRingHom)
      (RingHom.ext fun r ↦ congrArg c.structureMap (g.apply_symm_apply r).symm))
    (fun _ ↦ by exact AlgHom.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun c ↦ c.twistIsoOfEq (g := g.symm.toRingHom.comp g.toRingHom) (h := RingHom.id R)
      (RingHom.ext fun r ↦ congrArg c.structureMap (g.symm_apply_apply r)))
    (fun _ ↦ by exact AlgHom.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := by exact AlgHom.ext fun _ ↦ rfl

@[simp]
theorem twistEquiv_functor {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R ≃+* R) :
    (twistEquiv (p := p) g).functor = twistFunctor g.toRingHom :=
  (rfl)

@[simp]
theorem twistEquiv_inverse {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R ≃+* R) :
    (twistEquiv (p := p) g).inverse = twistFunctor g.symm.toRingHom :=
  (rfl)

@[simp]
theorem twistEquiv_unitIso_hom_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := c.ProdRing →ₐ[R] ((c.twist (g : R →+* R)).twist (g.symm : R →+* R)).ProdRing)
      ((twistEquiv (p := p) g).unitIso.hom.app c) x = x :=
  (rfl)

@[simp]
theorem twistEquiv_unitIso_inv_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := ((c.twist (g : R →+* R)).twist (g.symm : R →+* R)).ProdRing →ₐ[R] c.ProdRing)
      ((twistEquiv (p := p) g).unitIso.inv.app c) x = x :=
  (rfl)

@[simp]
theorem twistEquiv_counitIso_hom_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := ((c.twist (g.symm : R →+* R)).twist (g : R →+* R)).ProdRing →ₐ[R] c.ProdRing)
      ((twistEquiv (p := p) g).counitIso.hom.app c) x = x :=
  (rfl)

@[simp]
theorem twistEquiv_counitIso_inv_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := c.ProdRing →ₐ[R] ((c.twist (g.symm : R →+* R)).twist (g : R →+* R)).ProdRing)
      ((twistEquiv (p := p) g).counitIso.inv.app c) x = x :=
  (rfl)

/-- The composite {lean}`twistFunctor (p := p) g ⋙ ringFunctor` is naturally isomorphic to
{name}`ringFunctor`. -/
def twistRingFunctorIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R) :
    twistFunctor (p := p) g ⋙ ringFunctor ≅ ringFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

@[simp]
theorem twistRingFunctorIso_hom_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (twistRingFunctorIso (p := p) g).hom.app c = 𝟙 (ringFunctor.obj c) :=
  (rfl)

@[simp]
theorem twistRingFunctorIso_inv_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (twistRingFunctorIso (p := p) g).inv.app c = 𝟙 (ringFunctor.obj c) :=
  (rfl)

/-- The composite {lean}`twistFunctor (p := p) g ⋙ tilt ⋙ forget₂ _ CommRingCat` is naturally
isomorphic to {lean}`(tilt ⋙ forget₂ _ CommRingCat : PadicTest p R ⥤ CommRingCat.{u})`. -/
noncomputable def twistTiltRingIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (g : R →+* R) :
    twistFunctor (p := p) g ⋙ tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u} ≅
      tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c _} f ↦ by
    apply CommRingCat.hom_ext
    exact (coe_tiltAlgHom (c := c.twist g) (twistHom g f)).trans
      (coe_tiltAlgHom (c := c) f).symm

@[simp]
theorem twistTiltRingIso_hom_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (g : R →+* R) (c : PadicTest p R) :
    (twistTiltRingIso (p := p) g).hom.app c =
      𝟙 ((tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u}).obj c) :=
  (rfl)

@[simp]
theorem twistTiltRingIso_inv_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (g : R →+* R) (c : PadicTest p R) :
    (twistTiltRingIso (p := p) g).inv.app c =
      𝟙 ((tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u}).obj c) :=
  (rfl)

/-- Twisting a morphism of {lean}`p`-adic tests leaves the underlying generic-ring homomorphism
unchanged. -/
@[simp]
theorem genericRingMap_twistHom {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c ⟶ d) :
    (genericRingMap (c := c.twist g) (twistHom g f) :
        (c.twist g).GenericRing →+* (d.twist g).GenericRing) =
      (genericRingMap (c := c) f : c.GenericRing →+* d.GenericRing) :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing)) (S := c.GenericRing) <|
    RingHom.ext fun x ↦
      (genericRingMap_algebraMap (c := c.twist g) (twistHom g f) x).trans
        (genericRingMap_algebraMap (c := c) f x).symm

/-- The composite {lean}`twistFunctor (p := p) g ⋙ genericFunctor ⋙ forget₂ _ CommRingCat` is
naturally isomorphic to
{lean}`(genericFunctor ⋙ forget₂ _ CommRingCat : PadicTest p R ⥤ CommRingCat.{u})`. -/
noncomputable def twistGenericRingIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R →+* R) :
    twistFunctor (p := p) g ⋙ genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ≅
      genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} f ↦
    CommRingCat.hom_ext (genericRingMap_twistHom g f)

@[simp]
theorem twistGenericRingIso_hom_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    (twistGenericRingIso (p := p) g).hom.app c =
      𝟙 ((genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).obj c) :=
  (rfl)

@[simp]
theorem twistGenericRingIso_inv_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    (twistGenericRingIso (p := p) g).inv.app c =
      𝟙 ((genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).obj c) :=
  (rfl)

/-- If {lean}`g : R →+* R` fixes {lean}`φ : S →+* R` ({lean}`g.comp φ = φ`), the composite
{lean}`twistFunctor (p := p) g ⋙ algFunctor ⋙ CommAlgCat.restrictScalars φ` is naturally isomorphic
to $`\operatorname{algFunctor} \ggg \operatorname{restrictScalars}(\varphi)`. -/
noncomputable def twistAlgFunctorIso {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ) :
    twistFunctor (p := p) g ⋙ algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ ≅
      algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ :=
  NatIso.ofComponents
    (fun c ↦
      let e := AlgEquiv.ofCommutes
        (R := S)
        (A₁ := CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g)))
        (A₂ := CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))
        (RingEquiv.refl c.ProdRing)
        (fun s ↦ congrArg c.structureMap (RingHom.congr_fun hg s))
      { hom := CommAlgCat.ofHom
          (X := CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g)))
          (Y := CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))
          e.toAlgHom
        inv := CommAlgCat.ofHom
          (X := CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))
          (Y := CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g)))
          e.symm.toAlgHom
        hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
        inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl) })
    (fun _ ↦ CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))

@[simp]
theorem twistAlgFunctorIso_hom_app_apply {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe
      (F := (CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g))) →ₐ[S]
        (CommAlgCat.restrictScalarsObj φ (algFunctor.obj c)))
      ((twistAlgFunctorIso (p := p) φ g hg).hom.app c).hom x = x :=
  (rfl)

@[simp]
theorem twistAlgFunctorIso_inv_app_apply {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe
      (F := (CommAlgCat.restrictScalarsObj φ (algFunctor.obj c)) →ₐ[S]
        (CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g))))
      ((twistAlgFunctorIso (p := p) φ g hg).inv.app c).hom x = x :=
  (rfl)

/-- For any functor {lean}`Y : CommAlgCat S ⥤ Type w` (such as the functor of {lean}`S`-points of an
{lean}`S`-scheme) and {lean}`g : R →+* R` fixing {lean}`φ : S →+* R`, the composite
{lean}`twistFunctor (p := p) g ⋙ algFunctor ⋙ CommAlgCat.restrictScalars φ ⋙ Y` is naturally
isomorphic to $`\operatorname{algFunctor} \ggg \operatorname{restrictScalars}(\varphi) \ggg Y`. -/
noncomputable def twistPointsIso {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (Y : CommAlgCat.{u} S ⥤ Type w) :
    twistFunctor (p := p) g ⋙ (algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ ⋙ Y) ≅
      algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ ⋙ Y :=
  Functor.isoWhiskerRight (twistAlgFunctorIso φ g hg) Y

@[simp]
theorem twistPointsIso_hom_app {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (Y : CommAlgCat.{u} S ⥤ Type w) (c : PadicTest p R) :
    (twistPointsIso (p := p) φ g hg Y).hom.app c =
      Y.map ((twistAlgFunctorIso (p := p) φ g hg).hom.app c) :=
  (rfl)

@[simp]
theorem twistPointsIso_inv_app {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (Y : CommAlgCat.{u} S ⥤ Type w) (c : PadicTest p R) :
    (twistPointsIso (p := p) φ g hg Y).inv.app c =
      Y.map ((twistAlgFunctorIso (p := p) φ g hg).inv.app c) :=
  (rfl)

end TauCeti.PadicTest
