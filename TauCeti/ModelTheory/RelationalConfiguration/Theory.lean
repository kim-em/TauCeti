/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Theory
public import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap
import Mathlib.ModelTheory.Encoding
import scripts.DocRoles

set_option doc.verso true

/-!
# Model classes of first-order theories

For a relational language $`L`, a carrier $`V` and a first-order theory $`T`, a
{name}`FirstOrder.Language.Theory` of $`L`, the *model class*
{forward}`TauCeti.RelationalConfiguration.modelsOfTheory` of $`T` is the set of configurations on
$`V` whose decoded structures model $`T`. It is the intersection over $`\varphi \in T` of the
single-sentence model classes {name}`TauCeti.RelationalConfiguration.modelsOf` of the images
of $`\varphi` under {name}`FirstOrder.Language.BoundedFormula.toOmega`, so it turns unions of
theories into intersections of model classes, is antitone in the theory, and is invariant under
isomorphism of decoded structures.

When the image of $`T` in $`L_{\omega_1\omega}` is countable—in particular for every first-order
theory when $`L` has countably many relation symbols of each arity, by Mathlib's countability of
finitary formulas—{name (full := TauCeti.RelationalConfiguration.modelsOfTheory)}`modelsOfTheory` of
$`T` coincides with the model class {name}`TauCeti.RelationalConfiguration.modelsOf` of one
$`L_{\omega_1\omega}` sentence, the coded conjunction
{forward_lean (ns := FirstOrder.Language.LEquiv)}`Theoryω.conjunction (BoundedFormula.toOmega '' T)`.
On a countable carrier, the model class of any countable theory (hence of any theory in a countable
relational vocabulary) is a Borel subset of configuration space, and therefore a standard Borel
space when the vocabulary is countable.

Along a language map $`g` from $`L` to $`L'` (a {name}`FirstOrder.Language.LHom`), a configuration
models the image {name}`FirstOrder.Language.LHom.onTheory` of $`T` under $`g` exactly when its
reduct
{name (scope := "TauCeti.ModelTheory.RelationalConfiguration.LanguageMap")}`FirstOrder.Language.LHom.reductConfiguration`
along $`g` models $`T`. Along a language equivalence $`e` from $`L` to $`L'` (a
{name}`FirstOrder.Language.LEquiv`), the configuration homeomorphism
{name (scope := "TauCeti.ModelTheory.RelationalConfiguration.LanguageMap")}`FirstOrder.Language.LEquiv.onConfiguration`
of $`e` carries {name (full := TauCeti.RelationalConfiguration.modelsOfTheory)}`modelsOfTheory` of
$`T` onto {name (full := TauCeti.RelationalConfiguration.modelsOfTheory)}`modelsOfTheory` of the
image {name}`FirstOrder.Language.LHom.onTheory` of $`T` under
{name}`FirstOrder.Language.LEquiv.toLHom` of $`e` and identifies their isomorphism quotients.

## Main definitions

* {forward}`TauCeti.RelationalConfiguration.modelsOfTheory`: the configurations on $`V` decoding to
  models of a first-order theory $`T`.

## Main results

* {forward}`TauCeti.RelationalConfiguration.modelsOfTheory_eq_biInter`,
  {forward (full := TauCeti.RelationalConfiguration.modelsOfTheory_empty)}`modelsOfTheory_empty`,
  {forward (full := TauCeti.RelationalConfiguration.modelsOfTheory_singleton)}`modelsOfTheory_singleton`,
  {forward (full := TauCeti.RelationalConfiguration.modelsOfTheory_insert)}`modelsOfTheory_insert`,
  {forward (full := TauCeti.RelationalConfiguration.modelsOfTheory_union)}`modelsOfTheory_union`,
  {forward (full := TauCeti.RelationalConfiguration.modelsOfTheory_iUnion)}`modelsOfTheory_iUnion`,
  and {forward (full := TauCeti.RelationalConfiguration.modelsOfTheory_anti)}`modelsOfTheory_anti`:
  set-theoretic laws for model classes of theories.
* {forward}`TauCeti.RelationalConfiguration.modelsOfTheory_eq_modelsOf_conjunction`: every
  first-order theory whose $`L_{\omega_1\omega}` image is countable (in particular every theory in a
  countable relational vocabulary, by {name}`Set.to_countable`) has the same model class as a single
  $`L_{\omega_1\omega}` sentence.
* {forward}`TauCeti.RelationalConfiguration.measurableSet_modelsOfTheory_of_countable`,
  {forward}`TauCeti.RelationalConfiguration.measurableSet_modelsOfTheory`, and
  {forward}`TauCeti.RelationalConfiguration.standardBorelSpace_modelsOfTheory`: Borel measurability
  and standard Borel structure on countable carriers.
* {forward}`FirstOrder.Language.Equiv.mem_modelsOfTheory_iff`,
  {forward}`TauCeti.RelationalConfiguration.isomorphismInvariant_modelsOfTheory`, and
  {forward}`Equiv.encodeVia_mem_modelsOfTheory_iff`: invariance under isomorphism and carrier
  bijections.
* {forward}`FirstOrder.Language.LHom.mem_modelsOfTheory_reductConfiguration_iff`,
  {forward}`FirstOrder.Language.LEquiv.preimage_onConfiguration_modelsOfTheory`,
  {forward}`FirstOrder.Language.LEquiv.image_onConfiguration_modelsOfTheory`, and
  {forward}`FirstOrder.Language.LEquiv.quotientIsoSetoidModelsOfTheoryEquiv`: transport along
  language maps and language equivalences.
-/

public section

universe u v u' v' w w'

open FirstOrder FirstOrder.Language

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

/-- The *model class* of a first-order theory: the configurations on {lean}`V` whose decoded
structures satisfy every sentence of {lean}`T`. -/
def modelsOfTheory (T : L.Theory) : Set (RelationalConfiguration L V) :=
  {c | @Theory.Model L V c.toStructure T}

/-- A configuration lies in {lean}`modelsOfTheory T` exactly when its decoded structure models
{lean}`T`. -/
@[simp]
theorem mem_modelsOfTheory {T : L.Theory} {c : RelationalConfiguration L V} :
    c ∈ modelsOfTheory T ↔ @Theory.Model L V c.toStructure T :=
  Iff.rfl

/-- Membership in {lean}`modelsOfTheory T` unpacked as realization of every sentence of {lean}`T`.
-/
theorem mem_modelsOfTheory_iff_forall {T : L.Theory} {c : RelationalConfiguration L V} :
    c ∈ modelsOfTheory T ↔ ∀ φ ∈ T, @Sentence.Realize L V c.toStructure φ :=
  @Theory.model_iff L V c.toStructure T

/-- The model class of a first-order theory is the intersection of the model classes of its
sentences embedded into $`L_{\omega_1\omega}`. -/
theorem modelsOfTheory_eq_biInter (T : L.Theory) :
    modelsOfTheory (V := V) T = ⋂ φ ∈ T, modelsOf φ.toOmega := by
  ext c
  simp [Theory.model_iff, Sentence.Realize, Formula.Realize]

/-- Every configuration decodes to a model of the empty theory. -/
@[simp]
theorem modelsOfTheory_empty : modelsOfTheory (V := V) (∅ : L.Theory) = Set.univ := by
  ext c
  simp [modelsOfTheory_eq_biInter]

/-- The model class of a singleton theory {lean}`({φ} : L.Theory)` is the model class of
{lean}`φ.toOmega`. -/
@[simp]
theorem modelsOfTheory_singleton (φ : L.Sentence) :
    modelsOfTheory (V := V) {φ} = modelsOf φ.toOmega := by
  ext c
  simp [modelsOfTheory_eq_biInter]

/-- Adding a sentence {lean}`φ` to a theory intersects its model class with
{lean}`modelsOf φ.toOmega`. -/
@[simp]
theorem modelsOfTheory_insert (φ : L.Sentence) (T : L.Theory) :
    modelsOfTheory (V := V) (insert φ T) = modelsOf φ.toOmega ∩ modelsOfTheory T := by
  ext c
  simp [modelsOfTheory_eq_biInter]

/-- The model class of a union of two theories is the intersection of their model classes. -/
@[simp]
theorem modelsOfTheory_union (T₁ T₂ : L.Theory) :
    modelsOfTheory (V := V) (T₁ ∪ T₂) = modelsOfTheory T₁ ∩ modelsOfTheory T₂ := by
  ext c
  simp [modelsOfTheory_eq_biInter, or_imp, forall_and]

/-- The model class of an indexed union of theories is the intersection of their model classes. -/
theorem modelsOfTheory_iUnion {κ : Sort*} (Ts : κ → L.Theory) :
    modelsOfTheory (V := V) (⋃ i, Ts i) = ⋂ i, modelsOfTheory (Ts i) := by
  ext c
  simpa [modelsOfTheory_eq_biInter] using forall_comm

/-- Larger theories have smaller model classes. -/
theorem modelsOfTheory_anti : Antitone (modelsOfTheory (L := L) (V := V)) :=
  fun _ _ h c hc => @Theory.Model.mono L V c.toStructure _ _ hc h

/-! ### Reduction of countable theories to one $`L_{\omega_1\omega}` sentence -/

/-- *A countable first-order theory has the model class of one $`L_{\omega_1\omega}` sentence*: the
coded conjunction of the images of its sentences under {name}`BoundedFormula.toOmega`. -/
theorem modelsOfTheory_eq_modelsOf_conjunction {T : L.Theory}
    (hT : (BoundedFormula.toOmega '' T).Countable) :
    modelsOfTheory (V := V) T =
      modelsOf (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT) := by
  ext c
  rw [mem_modelsOfTheory, mem_modelsOf,
    @Theoryω.realize_conjunction_iff L _ V c.toStructure hT,
    @Theoryω.model_image_toOmega_iff L V c.toStructure T]

/-! ### Borel measurability -/

/-- On a countable carrier, the model class of any countable first-order theory is measurable, with
no countability assumption on the language. -/
theorem measurableSet_modelsOfTheory_of_countable [Countable V] {T : L.Theory} (hT : T.Countable) :
    MeasurableSet (modelsOfTheory (V := V) T) := by
  rw [modelsOfTheory_eq_biInter]
  exact MeasurableSet.biInter hT fun φ _ => measurableSet_modelsOf φ.toOmega

/-- On a countable carrier, in a relational language with countably many relation symbols of each
arity, the model class of every first-order theory is Borel measurable. -/
theorem measurableSet_modelsOfTheory [∀ n, Countable (L.Relations n)] [Countable V]
    (T : L.Theory) : MeasurableSet (modelsOfTheory (V := V) T) :=
  measurableSet_modelsOfTheory_of_countable (Set.to_countable T)

/-- In a relational language with countably many relation symbols of each arity, the model class of
a first-order theory on a countable carrier is a standard Borel space. -/
instance standardBorelSpace_modelsOfTheory [∀ n, Countable (L.Relations n)] [Countable V]
    (T : L.Theory) : StandardBorelSpace (modelsOfTheory (V := V) T) :=
  (measurableSet_modelsOfTheory T).standardBorel

end TauCeti.RelationalConfiguration

/-! ### Invariance under isomorphism and carrier transport -/

namespace FirstOrder.Language.Equiv

open TauCeti RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} {W : Type w'}

/-- Model classes of first-order theories are invariant under isomorphism of decoded structures,
across possibly different carriers. -/
theorem mem_modelsOfTheory_iff {c : RelationalConfiguration L V} {d : RelationalConfiguration L W}
    (e : @Language.Equiv L V W c.toStructure d.toStructure) (T : L.Theory) :
    c ∈ modelsOfTheory T ↔ d ∈ modelsOfTheory T := by
  simp only [modelsOfTheory_eq_biInter, Set.mem_iInter, e.mem_modelsOf_iff]

end FirstOrder.Language.Equiv

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

/-- Model classes of first-order theories are isomorphism invariant. -/
theorem isomorphismInvariant_modelsOfTheory (T : L.Theory) :
    IsomorphismInvariant (modelsOfTheory (V := V) T) :=
  isomorphismInvariant_iff.2 fun _ _ h hc => by
    obtain ⟨e⟩ := isoSetoid_apply.1 h
    exact (e.mem_modelsOfTheory_iff T).1 hc

end TauCeti.RelationalConfiguration

namespace Equiv

open TauCeti RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} {V : Type w'} [L.Structure M]

/-- Encoding a structure along a bijection of carriers lands in {lean}`modelsOfTheory T` if and only
if the structure models {lean}`T`. -/
theorem encodeVia_mem_modelsOfTheory_iff (e : M ≃ V) (T : L.Theory) :
    e.encodeVia (L := L) ∈ modelsOfTheory T ↔ M ⊨ T := by
  simp only [modelsOfTheory_eq_biInter, Set.mem_iInter, mem_modelsOf, e.realize_encodeVia,
    Sentence.realize_toInf, Theory.model_iff]

end Equiv

/-! ### Transport along language maps and language equivalences -/

namespace FirstOrder.Language

open TauCeti TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} {L' : Language.{u', v'}} [L.IsRelational] [L'.IsRelational]
  {V : Type w}

namespace LHom

/-- A configuration models the translated theory {lean}`g.onTheory T` if and only if its reduct
configuration along {lean}`g` models {lean}`T`. -/
theorem mem_modelsOfTheory_reductConfiguration_iff (g : L →ᴸ L') (c : RelationalConfiguration L' V)
    (T : L.Theory) :
    c ∈ modelsOfTheory (g.onTheory T) ↔ g.reductConfiguration c ∈ modelsOfTheory T := by
  rw [mem_modelsOfTheory, mem_modelsOfTheory, g.toStructure_reductConfiguration]
  let := c.toStructure
  let := g.reduct V
  exact g.onTheory_model T

end LHom

namespace LEquiv

variable (e : L ≃ᴸ L')

/-- Transporting a configuration along {lean}`e` lands in
{lean}`modelsOfTheory (e.toLHom.onTheory T)` if and only if the configuration lies in
{lean}`modelsOfTheory T`. -/
theorem mem_modelsOfTheory_onConfiguration_iff (c : RelationalConfiguration L V) (T : L.Theory) :
    e.onConfiguration c ∈ modelsOfTheory (e.toLHom.onTheory T) ↔ c ∈ modelsOfTheory T := by
  rw [e.toLHom.mem_modelsOfTheory_reductConfiguration_iff,
    toLHom_reductConfiguration_onConfiguration]

/-- Pulling back {lean}`modelsOfTheory (e.toLHom.onTheory T)` along {lean}`e.onConfiguration`
recovers {lean}`modelsOfTheory T`. -/
@[simp]
theorem preimage_onConfiguration_modelsOfTheory (T : L.Theory) :
    e.onConfiguration ⁻¹' modelsOfTheory (V := V) (e.toLHom.onTheory T) = modelsOfTheory T :=
  Set.ext fun c => e.mem_modelsOfTheory_onConfiguration_iff c T

/-- {lean}`e.onConfiguration` carries {lean}`modelsOfTheory T` onto
{lean}`modelsOfTheory (e.toLHom.onTheory T)`. -/
@[simp]
theorem image_onConfiguration_modelsOfTheory (T : L.Theory) :
    e.onConfiguration '' modelsOfTheory (V := V) T = modelsOfTheory (e.toLHom.onTheory T) := by
  rw [← e.preimage_onConfiguration_modelsOfTheory T,
    Set.image_preimage_eq _ e.onConfiguration.surjective]

/-- Transport along {lean}`e` identifies the isomorphism classes of the models of a first-order
theory {lean}`T` on {lean}`V` with those of its translation {lean}`e.toLHom.onTheory T` on
{lean}`V`. -/
noncomputable def quotientIsoSetoidModelsOfTheoryEquiv (V : Type w) (T : L.Theory) :
    Quotient ((isoSetoid L V).comap (Subtype.val : modelsOfTheory T → _)) ≃
      Quotient ((isoSetoid L' V).comap
        (Subtype.val : modelsOfTheory (e.toLHom.onTheory T) → _)) :=
  Quotient.congr
    (e.onConfiguration.toEquiv.subtypeEquiv fun c => by
      rw [← Set.mem_preimage, Homeomorph.coe_toEquiv, preimage_onConfiguration_modelsOfTheory])
    fun _ _ => e.isoSetoid_onConfiguration_iff.symm

/-- {name}`quotientIsoSetoidModelsOfTheoryEquiv` sends the class of a model {lean}`c` of {lean}`T`
to the class of its transport along {lean}`e`. -/
@[simp]
theorem quotientIsoSetoidModelsOfTheoryEquiv_mk {T : L.Theory} (c : modelsOfTheory (V := V) T) :
    e.quotientIsoSetoidModelsOfTheoryEquiv V T ⟦c⟧ =
      ⟦⟨e.onConfiguration c, (e.mem_modelsOfTheory_onConfiguration_iff c.val T).2 c.property⟩⟧ :=
  (rfl)

end LEquiv

end FirstOrder.Language
