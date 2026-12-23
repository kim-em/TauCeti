/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Transport
public import TauCeti.Algebra.GroupAction.PermutationRepresentation
public import TauCeti.Combinatorics.PermutationTriple.Basic
public import TauCeti.GroupTheory.Perm.PermCongr
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The monodromy triple of a cover of the thrice-punctured sphere

A covering map $`p : E \to U` of the thrice-punctured sphere $`U = \mathbb{C} \setminus \{0, 1\}`
whose fibre over the basepoint $`b = 1/2` is numbered,
$`\nu : p^{-1}(\{b\}) \simeq \operatorname{Fin}(n)`, has a permutation triple: the monodromy
permutations of the numbered fibre along the three peripheral elements
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periph0`,
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periph1`,
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periphInf` of $`\pi_1(U, b)`,

  $`\sigma_i` is the image under {name}`Equiv.permCongr` of $`\nu` of the monodromy of
  $`\mathrm{periph}_i`.

Monodromy is a homomorphism from $`\pi_1(U, b)` to the permutation group {name}`Equiv.Perm` of
$`p^{-1}(\{b\})` with no opposite group ($`^{\mathrm{mop}}`) ({name}`IsCoveringMap.monodromyPerm`),
so the relation
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periphInf * periph1 * periph0 = 1` becomes the
relation $`\sigma_{\mathrm{inf}} \cdot \sigma_1 \cdot \sigma_0 = 1` of a permutation triple on the
nose.

The construction factors through representations. Any homomorphism $`\rho` from $`\pi_1(U, b)` to
the permutation group {name}`Equiv.Perm` of {name}`Fin` $`n` has the triple
$`(\rho(\mathrm{periph0}), \rho(\mathrm{periph1}), \rho(\mathrm{periphInf}))`, and since
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periph0` and
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periph1` generate $`\pi_1(U, b)`, that triple
determines $`\rho`, its monodromy group is the image of $`\rho`, and conjugating $`\rho` relabels
it. Since $`\pi_1(U, b)` is free on {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periph0`
and {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`periph1`, every permutation triple arises
from some $`\rho`.

For a cover, the triple records the cover faithfully in the following senses.

* It is connected exactly when the total space is path connected: path lifting identifies the
  monodromy orbits on the fibre with the path components of $`E`, and a nonempty fibre is the
  same as a nonempty total space.
* It is unchanged by a map of covers over $`U` that respects the numberings, and any map of
  covers over $`U` intertwines the triples on the two numbered fibres.
* Renumbering the fibre by a permutation $`\tau` relabels the triple by $`\tau`. Hence the
  isomorphism class of the triple does not depend on the numbering, and is an invariant of the
  cover up to homeomorphism over $`U`.

## Main declarations

* {forward}`TauCeti.ThricePuncturedSphere.permutationTriple`: the triple of a representation of
  $`\pi_1(U, b)` on {forward_lean}`Fin n`, with
  {forward (full := TauCeti.ThricePuncturedSphere.monodromyGroup_permutationTriple)}`monodromyGroup_permutationTriple`,
  {forward (full := TauCeti.ThricePuncturedSphere.isConnected_permutationTriple_iff)}`isConnected_permutationTriple_iff`,
  {forward (full := TauCeti.ThricePuncturedSphere.permutationTriple_conj_comp)}`permutationTriple_conj_comp`,
  {forward (full := TauCeti.ThricePuncturedSphere.permutationTriple_injective)}`permutationTriple_injective`
  and
  {forward (full := TauCeti.ThricePuncturedSphere.permutationTriple_surjective)}`permutationTriple_surjective`.
* {forward}`IsCoveringMap.monodromyTriple`: the monodromy triple of a cover of $`U` with numbered
  fibre, with its components
  {forward (full := IsCoveringMap.monodromyTriple_σ0)}`monodromyTriple_σ0`,
  {forward (full := IsCoveringMap.monodromyTriple_σ1)}`monodromyTriple_σ1`,
  {forward (full := IsCoveringMap.monodromyTriple_σinf)}`monodromyTriple_σinf`.
* {forward}`IsCoveringMap.isConnected_monodromyTriple_iff`: the triple is connected exactly when the
  total space is path connected.
* {forward}`IsCoveringMap.monodromyTriple_eq_of_comp_eq`: a map of covers respecting the numberings
  preserves the triple.
* {forward}`IsCoveringMap.semiconj_component_monodromyTriple`: any map of covers intertwines the
  components of the two triples.
* {forward}`IsCoveringMap.monodromyTriple_trans`: renumbering the fibre relabels the triple.
* {forward}`IsCoveringMap.isoClass_monodromyTriple_eq` and
  {forward}`IsCoveringMap.isoClass_monodromyTriple_eq_of_homeomorph`: the isomorphism class of the
  triple depends only on the cover up to homeomorphism over $`U`.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press, 2012,
  §2.7 (the monodromy of a cover, well defined up to the numbering of the fibre). That text
  multiplies paths in the opposite order and so inverts the monodromy permutations; with Mathlib's
  order no inversion is needed, and the resulting triples are the componentwise inverses of the
  ones there.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §1.3 (the action of the
  fundamental group on a fibre).
-/

public section

open Equiv Function

universe u

namespace TauCeti

namespace ThricePuncturedSphere

variable {n : ℕ}

/-! ### The triple of a representation of the fundamental group -/

/-- The permutation triple of a representation {lean}`ρ` of
$`\pi_1(\mathbb{C} \setminus \{0, 1\}, 1/2)` on {lean}`Fin n`: its values at the peripheral elements
{name}`periph0` and {name}`periph1`, the third component being {lean}`ρ periphInf`
({forward}`permutationTriple_σinf`). -/
noncomputable def permutationTriple
    (ρ : FundamentalGroup ThricePuncturedSphere basePt →* Perm (Fin n)) : PermutationTriple n :=
  PermutationTriple.ofTwo (ρ periph0) (ρ periph1)

variable (ρ : FundamentalGroup ThricePuncturedSphere basePt →* Perm (Fin n))

@[simp]
theorem permutationTriple_σ0 : (permutationTriple ρ).σ0 = ρ periph0 :=
  (rfl)

@[simp]
theorem permutationTriple_σ1 : (permutationTriple ρ).σ1 = ρ periph1 :=
  (rfl)

/-- The third component of the triple of {lean}`ρ` is the value of {lean}`ρ` at the peripheral
element at $`\infty`. -/
@[simp]
theorem permutationTriple_σinf : (permutationTriple ρ).σinf = ρ periphInf := by
  rw [periphInf_def, map_inv, map_mul]
  exact PermutationTriple.ofTwo_σinf _ _

/-- The monodromy group of the triple of {lean}`ρ` is the image of {lean}`ρ`, because
{name}`periph0` and {name}`periph1` generate the fundamental group. -/
@[simp]
theorem monodromyGroup_permutationTriple : (permutationTriple ρ).monodromyGroup = ρ.range := by
  rw [permutationTriple, PermutationTriple.monodromyGroup_ofTwo_map,
    closure_periph0_periph1, MonoidHom.range_eq_map]

/-- The triple of {lean}`ρ` is connected exactly when $`n \ne 0` and the image of {lean}`ρ` acts
transitively on {lean}`Fin n`. -/
theorem isConnected_permutationTriple_iff :
    (permutationTriple ρ).IsConnected ↔
      n ≠ 0 ∧ MulAction.IsPretransitive ρ.range (Fin n) := by
  rw [PermutationTriple.isConnected_iff, monodromyGroup_permutationTriple]

/-- Conjugating a representation by {lean}`τ` relabels its triple by {lean}`τ`. -/
theorem permutationTriple_conj_comp (τ : Perm (Fin n)) :
    permutationTriple ((MulAut.conj τ).toMonoidHom.comp ρ) = τ • permutationTriple ρ :=
  PermutationTriple.ext_of_two rfl rfl

/-- A representation of $`\pi_1(\mathbb{C} \setminus \{0, 1\}, 1/2)` is determined by its triple. -/
theorem permutationTriple_injective :
    Injective (permutationTriple : (FundamentalGroup ThricePuncturedSphere basePt →*
      Perm (Fin n)) → PermutationTriple n) := fun _ _ h =>
  fundamentalGroup_hom_ext (congrArg PermutationTriple.σ0 h) (congrArg PermutationTriple.σ1 h)

/-- Every permutation triple is the triple of a representation of
$`\pi_1(\mathbb{C} \setminus \{0, 1\}, 1/2)`, because the fundamental group is free on
{name}`periph0` and {name}`periph1`. -/
theorem permutationTriple_surjective :
    Surjective (permutationTriple : (FundamentalGroup ThricePuncturedSphere basePt →*
      Perm (Fin n)) → PermutationTriple n) := fun t =>
  ⟨peripheralBasis.lift ![t.σ0, t.σ1], PermutationTriple.ext_of_two (by simp) (by simp)⟩

end ThricePuncturedSphere

/-! ### The monodromy triple of a cover -/

open ThricePuncturedSphere

variable {n : ℕ} {E : Type u} {F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  {p : E → ThricePuncturedSphere} {q : F → ThricePuncturedSphere}

/-- The monodromy triple of a covering map $`p : E \to \mathbb{C} \setminus \{0, 1\}` whose fibre
over the basepoint $`1/2` is numbered by {lean}`ν`: the monodromy permutations of the numbered fibre
along the peripheral elements {name}`periph0`, {name}`periph1` and {name}`periphInf`. -/
noncomputable def _root_.IsCoveringMap.monodromyTriple (hp : IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin n) : PermutationTriple n :=
  letI := hp.fundamentalGroupMulAction basePt
  permutationTriple (Equiv.permutationRepresentation ν)

variable (hp : IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin n)

/-- The monodromy triple is the triple of the monodromy representation
{name}`IsCoveringMap.monodromyPerm`, transported to {lean}`Fin n` by the numbering {lean}`ν`. -/
theorem _root_.IsCoveringMap.monodromyTriple_def :
    hp.monodromyTriple ν =
      permutationTriple (ν.permCongrHom.toMonoidHom.comp (hp.monodromyPerm basePt)) := by
  unfold IsCoveringMap.monodromyTriple
  rw [← hp.toPermHom_eq_monodromyPerm]
  refine congrArg permutationTriple (MonoidHom.ext fun γ => Equiv.ext fun i => ?_)
  simp [permCongr_apply]

/-- The first component of the monodromy triple is the monodromy along the peripheral element at
$`0`, read through the numbering. -/
@[simp]
theorem _root_.IsCoveringMap.monodromyTriple_σ0 :
    (hp.monodromyTriple ν).σ0 = ν.permCongr (hp.monodromyPerm basePt periph0) := by
  simp [IsCoveringMap.monodromyTriple_def]

/-- The second component of the monodromy triple is the monodromy along the peripheral element at
$`1`, read through the numbering. -/
@[simp]
theorem _root_.IsCoveringMap.monodromyTriple_σ1 :
    (hp.monodromyTriple ν).σ1 = ν.permCongr (hp.monodromyPerm basePt periph1) := by
  simp [IsCoveringMap.monodromyTriple_def]

/-- The third component of the monodromy triple is the monodromy along the peripheral element at
$`\infty`. -/
@[simp]
theorem _root_.IsCoveringMap.monodromyTriple_σinf :
    (hp.monodromyTriple ν).σinf = ν.permCongr (hp.monodromyPerm basePt periphInf) := by
  simp [IsCoveringMap.monodromyTriple_def]

/-- The monodromy group of the monodromy triple is the image of the monodromy representation,
transported to {lean}`Fin n` by the numbering. -/
@[simp]
theorem _root_.IsCoveringMap.monodromyGroup_monodromyTriple :
    (hp.monodromyTriple ν).monodromyGroup =
      (hp.monodromyPerm basePt).range.map ν.permCongrHom.toMonoidHom := by
  rw [IsCoveringMap.monodromyTriple_def, monodromyGroup_permutationTriple, MonoidHom.range_comp]

/-- The monodromy triple is connected exactly when the total space of the cover is path
connected. -/
theorem _root_.IsCoveringMap.isConnected_monodromyTriple_iff :
    (hp.monodromyTriple ν).IsConnected ↔ PathConnectedSpace E := by
  rw [PermutationTriple.isConnected_iff_of_monodromyGroup_eq_map ν _
    (hp.monodromyGroup_monodromyTriple ν), ← hp.toPermHom_eq_monodromyPerm,
    MulAction.isPretransitive_range_toPermHom_iff, hp.pathConnectedSpace_iff basePt]

/-- The monodromy triple of a cover with path-connected total space is connected. -/
theorem _root_.IsCoveringMap.isConnected_monodromyTriple [PathConnectedSpace E] :
    (hp.monodromyTriple ν).IsConnected :=
  (hp.isConnected_monodromyTriple_iff ν).2 ‹_›

/-- A map of covers over $`\mathbb{C} \setminus \{0, 1\}` carrying the point numbered $`i` of the
first fibre to the point numbered $`i` of the second has the same monodromy triple on both sides. -/
theorem _root_.IsCoveringMap.monodromyTriple_eq_of_comp_eq (hq : IsCoveringMap q)
    (ν' : q ⁻¹' {basePt} ≃ Fin n) (f : C(E, F)) (hf : q ∘ f = p)
    (hν : ∀ e, ν' (fiberMap f hf basePt e) = ν e) :
    hq.monodromyTriple ν' = hp.monodromyTriple ν := by
  rw [hq.monodromyTriple_def, hp.monodromyTriple_def]
  exact congrArg permutationTriple
    (hp.permutationRepresentation_eq_of_fiberMap hq basePt ν ν' f hf hν)

/-- *A map of covers intertwines the monodromy triples.* If {lean}`f` is a map over
$`\mathbb{C} \setminus \{0, 1\}` from a cover {lean}`p` to a cover {lean}`q` whose fibres over
$`1/2` are numbered by {lean}`ν` and {lean}`ν'`, the map it induces between the numbered fibres
carries each component of the monodromy triple of {lean}`p` to the corresponding component of the
monodromy triple of {lean}`q`. -/
theorem _root_.IsCoveringMap.semiconj_component_monodromyTriple {m : ℕ} (hq : IsCoveringMap q)
    (ν' : q ⁻¹' {basePt} ≃ Fin m) (f : C(E, F)) (hf : q ∘ f = p) (j : Fin 3) :
    Semiconj (ν' ∘ fiberMap f hf basePt ∘ ν.symm) ((hp.monodromyTriple ν).component j)
      ((hq.monodromyTriple ν').component j) := by
  -- Each component is the monodromy along a peripheral element, which `f` intertwines.
  have key (g : FundamentalGroup ThricePuncturedSphere basePt) :
      Semiconj (ν' ∘ fiberMap f hf basePt ∘ ν.symm) (ν.permCongr (hp.monodromyPerm basePt g))
        (ν'.permCongr (hq.monodromyPerm basePt g)) := fun i ↦ by
    simp only [comp_apply, permCongr_apply, symm_apply_apply, IsCoveringMap.coe_monodromyPerm,
      hp.fiberMap_monodromy hq f hf]
  fin_cases j
  · simpa using key periph0
  · simpa using key periph1
  · simpa using key periphInf

/-- Renumbering the fibre by a permutation {lean}`τ` of {lean}`Fin n` relabels the monodromy triple
by {lean}`τ`. -/
theorem _root_.IsCoveringMap.monodromyTriple_trans (τ : Perm (Fin n)) :
    hp.monodromyTriple (ν.trans τ) = τ • hp.monodromyTriple ν := by
  unfold IsCoveringMap.monodromyTriple
  rw [← permutationTriple_conj_comp]
  let := hp.fundamentalGroupMulAction basePt
  apply congrArg (fun ρ : FundamentalGroup ThricePuncturedSphere basePt →* Perm (Fin n) =>
    permutationTriple ρ)
  apply MonoidHom.ext
  intro γ
  have heq : ν.symm.trans (ν.trans τ) = τ := by ext i; simp
  simpa only [heq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
    Equiv.permutationRepresentation_eq_conj ν (ν.trans τ) γ

/-- The isomorphism class of the monodromy triple does not depend on the numbering of the
fibre. -/
theorem _root_.IsCoveringMap.isoClass_monodromyTriple_eq (ν' : p ⁻¹' {basePt} ≃ Fin n) :
    PermutationTriple.IsoClass.mk (hp.monodromyTriple ν') =
      PermutationTriple.IsoClass.mk (hp.monodromyTriple ν) := by
  have : ν' = ν.trans (ν.symm.trans ν') := by ext; simp
  rw [this, hp.monodromyTriple_trans, PermutationTriple.IsoClass.mk_eq_mk_iff]
  exact PermutationTriple.equivalent_smul _ _

/-- Covers of $`\mathbb{C} \setminus \{0, 1\}` that are homeomorphic over
$`\mathbb{C} \setminus \{0, 1\}` have isomorphic monodromy triples, whatever the numberings of their
fibres. -/
theorem _root_.IsCoveringMap.isoClass_monodromyTriple_eq_of_homeomorph (hq : IsCoveringMap q)
    (ν' : q ⁻¹' {basePt} ≃ Fin n) (f : E ≃ₜ F) (hf : q ∘ f = p) :
    PermutationTriple.IsoClass.mk (hq.monodromyTriple ν') =
      PermutationTriple.IsoClass.mk (hp.monodromyTriple ν) := by
  -- Transport the numbering of the fibre of `p` along `f`, and compare with it.
  let φ : p ⁻¹' {basePt} ≃ q ⁻¹' {basePt} :=
    (Deck.fiberMap f (fun e => congrFun hf e) basePt).toEquiv
  have hφ : ∀ e, φ e = fiberMap f.toContinuousMap hf basePt e := fun e =>
    Subtype.ext ((Deck.fiberMap_apply_coe f (fun e => congrFun hf e) e).trans
      (fiberMap_apply_coe _ hf basePt e).symm)
  rw [hq.isoClass_monodromyTriple_eq (φ.symm.trans ν) ν',
    hp.monodromyTriple_eq_of_comp_eq ν hq (φ.symm.trans ν) f.toContinuousMap hf fun e => by
      rw [trans_apply, ← hφ, symm_apply_apply]]

end TauCeti
