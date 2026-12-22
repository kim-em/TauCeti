/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.IntegralDomain
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
import TauCeti.Algebra.Algebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Character group rings

Let $`O` be a commutative ring and $`G` a commutative group. Collecting character evaluations
{name}`MonoidHom.charEval` ({module}`TauCeti.Algebra.MonoidAlgebra.CharEval.Basic`) at a set $`\Psi`
of characters (monoid homomorphisms from $`G` to $`O^\times`) gives the joint evaluation
$`O[G] \to \prod_{\psi \in \Psi} O`, whose image is the *character group ring* $`R_{\Psi}`: an
$`O`-subalgebra of the product, and a quotient of $`O[G]` by the intersection of the kernels of the
evaluations at the members of $`\Psi`.

Character group rings are the coefficient orders of the integral Brumer–Stark arguments of Dasgupta
and Kakde: they interpolate between $`O` ($`\Psi = \{1\}`) and, for $`G` finite and $`O` a domain
with enough roots of unity, $`O[G]` itself ($`\Psi` all characters). Under the same hypotheses, the
quotient $`O[G] / N_I O[G]` by the norm element $`N_I` of a subgroup $`I` is the character group
ring of the set of characters that are nontrivial on $`I` (Dasgupta–Kakde, Lemma 2.2; proved in
{module -checked}`TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Norm`). Character group rings are in
general proper suborders of the product $`\prod_{\psi \in \Psi} O`.

The main theorem is that the joint evaluation at all characters is injective when $`G` is finite
and $`O` is a domain with enough roots of unity ({forward}`Set.jointEval_injective`), so that the
character group ring of the set of all characters is $`O[G]` itself.

## Main definitions

* {forward}`Set.jointEval`: the joint evaluation $`O[G] \to (\Psi \to O)`, an $`O`-algebra
  homomorphism, at a set of characters.
* {forward}`Set.charGroupRing`: the character group ring $`R_{\Psi}`, the range of
  {forward_lean}`Set.jointEval Ψ`.
* {forward}`Set.charGroupRing.proj`: the canonical surjection $`\alpha_{\Psi} : O[G] \to R_{\Psi}`
  (an $`O`-algebra homomorphism) onto the character group ring.
* {forward}`Set.charGroupRing.restrictAlgHom`: the canonical surjective transition homomorphism
  $`R_{\Psi} \to R_{\Psi'}` of $`O`-algebras for $`\Psi' \subseteq \Psi`.
* {forward}`Set.charGroupRing.evalAlgHom`: coordinate evaluation $`R_{\Psi} \to O` of $`O`-algebras
  at $`\psi \in \Psi`.
* {forward}`Set.charGroupRing.singletonAlgEquiv`: the canonical isomorphism
  $`R_{\{\psi\}} \simeq_{O\text{-alg}} O`.

## Main results

* {forward}`TauCeti.eq_of_forall_charEval_eq` and {forward}`Set.jointEval_injective`: for $`G`
  finite and $`O` a domain with enough roots of unity, an element of $`O[G]` is determined by its
  values at all characters.
* {forward}`Set.charGroupRing.proj_eq_proj_iff` and {forward}`Set.charGroupRing.ker_proj`: the
  kernel of $`\alpha_{\Psi}`.

## Implementation notes

Injectivity of the joint evaluation is not proved by inverting the character table, which would
first require showing that the order of $`G` is nonzero in $`O`. Instead, the functions
$`\psi \mapsto \psi(g)` are pairwise distinct characters of the character group, hence linearly
independent by Artin's theorem {name}`linearIndependent_monoidHom`, and the joint evaluation sends
the standard basis of $`O[G]` to them.

Declarations whose first explicit argument is a set of characters live in the {name}`Set` namespace,
so that {forward}`Set.jointEval` of Ψ and {forward}`Set.charGroupRing` of Ψ elaborate by dot
notation.

## References

* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. 197 (2023), §2.2.
* E. Artin, _Galois Theory_, Theorem 12, for the linear independence of characters.
-/

public section

section CommSemiring

variable {O G : Type*} [CommSemiring O] [CommGroup G]

namespace Set

/-- The joint evaluation $`ev_{\Psi} : O[G] \to \prod_{\psi \in \Psi} O`,
$`x \mapsto (\psi(x))_{\psi \in \Psi}`, at a set {lean}`Ψ` of characters of {lean}`G`. -/
noncomputable def jointEval (Ψ : Set (G →* Oˣ)) : MonoidAlgebra O G →ₐ[O] (Ψ → O) :=
  AlgHom.pi fun ψ ↦ ψ.val.charEval

/-- The {lean}`ψ`-coordinate of the joint evaluation is the evaluation at {lean}`ψ`. -/
@[simp]
theorem jointEval_apply (Ψ : Set (G →* Oˣ)) (x : MonoidAlgebra O G) (ψ : Ψ) :
    jointEval Ψ x ψ = ψ.val.charEval x :=
  (rfl)

/-- The _character group ring_ $`R_{\Psi}` of a set {lean}`Ψ` of characters of {lean}`G`: the image
of the joint evaluation $`O[G] \to \prod_{\psi \in \Psi} O`, an {lean}`O`-subalgebra of the product.
When {lean}`O` is a commutative ring, it is equivalently the quotient of $`O[G]` by the intersection
of the kernels of the evaluations at the members of {lean}`Ψ`
({forward}`Set.charGroupRing.ker_proj`). It is in general a proper suborder of the product. -/
noncomputable def charGroupRing (Ψ : Set (G →* Oˣ)) : Subalgebra O (Ψ → O) :=
  (jointEval Ψ).range

/-- The character group ring is the range of the joint evaluation. -/
theorem charGroupRing_def (Ψ : Set (G →* Oˣ)) : charGroupRing Ψ = (jointEval Ψ).range :=
  (rfl)

namespace charGroupRing

variable {Ψ : Set (G →* Oˣ)}

/-- A function on {lean}`Ψ` lies in the character group ring exactly when it is the family of values
of some element of $`O[G]` at the members of {lean}`Ψ`. -/
theorem mem_iff {y : Ψ → O} :
    y ∈ charGroupRing Ψ ↔ ∃ x : MonoidAlgebra O G, ∀ ψ : Ψ, ψ.val.charEval x = y ψ := by
  simp [charGroupRing, funext_iff]

/-- Two elements of the character group ring are equal when all their $`\psi`-coordinates are. -/
@[ext]
theorem ext {y z : charGroupRing Ψ} (h : ∀ ψ : Ψ, (y : Ψ → O) ψ = (z : Ψ → O) ψ) : y = z :=
  Subtype.ext (funext h)

variable (Ψ) in
/-- The canonical surjection $`\alpha_{\Psi} : O[G] \to R_{\Psi}` (an $`O`-algebra homomorphism)
onto the character group ring. -/
noncomputable def proj : MonoidAlgebra O G →ₐ[O] charGroupRing Ψ :=
  (jointEval Ψ).rangeRestrict

/-- The {lean}`ψ`-coordinate of $`\alpha_{\Psi}(x)` is $`\psi(x)`. -/
@[simp]
theorem coe_proj_apply (x : MonoidAlgebra O G) (ψ : Ψ) :
    (proj Ψ x : Ψ → O) ψ = ψ.val.charEval x :=
  (rfl)

variable (Ψ) in
/-- The projection $`\alpha_{\Psi}` onto the character group ring is surjective. -/
theorem proj_surjective : Function.Surjective (proj Ψ) :=
  AlgHom.rangeRestrict_surjective _

variable (Ψ) in
/-- A character group ring of a finite group is a finite coefficient module. -/
instance [Finite G] : Module.Finite O (charGroupRing Ψ) :=
  Module.Finite.of_surjective (proj Ψ).toLinearMap (proj_surjective Ψ)

/-- Two elements of $`O[G]` have the same image in $`R_{\Psi}` exactly when they have the same value
at every member of {lean}`Ψ`. -/
theorem proj_eq_proj_iff {x y : MonoidAlgebra O G} :
    proj Ψ x = proj Ψ y ↔ ∀ ψ ∈ Ψ, ψ.charEval x = ψ.charEval y := by
  simp [charGroupRing.ext_iff]

/-- The kernel criterion: $`\alpha_{\Psi}(x) = 0` exactly when $`\psi(x) = 0` for every
$`\psi \in \Psi`. -/
theorem proj_eq_zero_iff {x : MonoidAlgebra O G} :
    proj Ψ x = 0 ↔ ∀ ψ ∈ Ψ, ψ.charEval x = 0 := by
  simpa using proj_eq_proj_iff (Ψ := Ψ) (x := x) (y := 0)

variable (Ψ) in
/-- The kernel of $`\alpha_{\Psi} : O[G] \to R_{\Psi}` is the intersection of the kernels of the
evaluations at the members of {lean}`Ψ`. When {lean}`O` is a commutative ring, this gives
$`R_{\Psi} \cong O[G] / \bigcap_{\psi \in \Psi} \ker \psi`. -/
theorem ker_proj : RingHom.ker (proj Ψ : MonoidAlgebra O G →+* Ψ.charGroupRing) =
    ⨅ ψ ∈ Ψ, RingHom.ker (ψ.charEval : MonoidAlgebra O G →+* O) := by
  ext x
  simp [RingHom.mem_ker, proj_eq_zero_iff]

private theorem map_restrictAmbient_charGroupRing {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ) :
    Ψ.charGroupRing.map (TauCeti.AlgHom.funLeft O (fun _ ↦ O) (Set.inclusion h)) =
      Ψ'.charGroupRing := by
  have hcomp :
      (TauCeti.AlgHom.funLeft O (fun _ ↦ O) (Set.inclusion h)).comp Ψ.jointEval =
        Ψ'.jointEval := by
    ext x ψ
    simp
  rw [charGroupRing_def, charGroupRing_def, ← AlgHom.range_comp, hcomp]

/-- For $`\Psi' \subseteq \Psi`, restricting functions from {lean}`Ψ` to {lean}`Ψ'` defines the
canonical surjective {lean}`O`-algebra transition homomorphism $`R_{\Psi} \to R_{\Psi'}` of
$`O`-algebras through which $`\alpha_{\Psi'}` factors. -/
noncomputable def restrictAlgHom {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ) :
    Ψ.charGroupRing →ₐ[O] Ψ'.charGroupRing :=
  (Subalgebra.equivOfEq _ _ (map_restrictAmbient_charGroupRing h)).toAlgHom.comp
    ((TauCeti.AlgHom.funLeft O (fun _ ↦ O) (Set.inclusion h)).subalgebraMap Ψ.charGroupRing)

/-- Coordinatewise formula for {name}`restrictAlgHom`. -/
@[simp]
theorem coe_restrictAlgHom_apply {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ)
    (y : Ψ.charGroupRing) (ψ : Ψ') :
    (restrictAlgHom h y : Ψ' → O) ψ = (y : Ψ → O) ⟨ψ.val, h ψ.property⟩ := by
  simp [restrictAlgHom]

/-- Restricting a character group ring to itself is the identity algebra homomorphism. -/
@[simp]
theorem restrictAlgHom_self (h : Ψ ⊆ Ψ) :
    restrictAlgHom h = AlgHom.id O Ψ.charGroupRing := by
  ext y ψ
  simp

/-- Iterated restriction along $`\Psi'' \subseteq \Psi' \subseteq \Psi` agrees with restriction
along $`\Psi'' \subseteq \Psi`. -/
@[simp]
theorem restrictAlgHom_restrictAlgHom {Ψ'' Ψ' Ψ : Set (G →* Oˣ)}
    (h₁ : Ψ'' ⊆ Ψ') (h₂ : Ψ' ⊆ Ψ) (y : Ψ.charGroupRing) :
    restrictAlgHom h₁ (restrictAlgHom h₂ y) = restrictAlgHom (h₁.trans h₂) y := by
  ext ψ
  simp

/-- Composition of transition homomorphisms {name}`restrictAlgHom`. -/
@[simp]
theorem restrictAlgHom_comp {Ψ'' Ψ' Ψ : Set (G →* Oˣ)}
    (h₁ : Ψ'' ⊆ Ψ') (h₂ : Ψ' ⊆ Ψ) :
    (restrictAlgHom h₁).comp (restrictAlgHom h₂) = restrictAlgHom (h₁.trans h₂) :=
  AlgHom.ext (restrictAlgHom_restrictAlgHom h₁ h₂)

/-- {name}`restrictAlgHom` commutes with the canonical projections $`\alpha_{\Psi}` and
$`\alpha_{\Psi'}`. -/
@[simp]
theorem restrictAlgHom_proj {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ) (x : MonoidAlgebra O G) :
    restrictAlgHom h (proj Ψ x) = proj Ψ' x := by
  ext ψ
  simp

/-- Composing {name}`restrictAlgHom` with {lean}`proj Ψ` recovers {lean}`proj Ψ'`. -/
@[simp]
theorem restrictAlgHom_comp_proj {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ) :
    (restrictAlgHom h).comp (proj Ψ) = proj Ψ' :=
  AlgHom.ext (restrictAlgHom_proj h)

/-- {name}`restrictAlgHom` is surjective whenever $`\Psi' \subseteq \Psi`. -/
theorem restrictAlgHom_surjective {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ) :
    Function.Surjective (restrictAlgHom h) :=
  (Subalgebra.equivOfEq _ _ (map_restrictAmbient_charGroupRing h)).surjective.comp
    ((TauCeti.AlgHom.funLeft O (fun _ ↦ O) (Set.inclusion h)).subalgebraMap_surjective
      Ψ.charGroupRing)

/-- Evaluation of $`R_{\Psi}` at a member $`\psi \in \Psi`: the surjective {lean}`O`-algebra
homomorphism $`R_{\Psi} \to O` of $`O`-algebras projecting onto the {lean}`ψ`-coordinate. -/
noncomputable def evalAlgHom {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) : Ψ.charGroupRing →ₐ[O] O :=
  (Pi.evalAlgHom O (fun _ : Ψ ↦ O) ⟨ψ, hψ⟩).comp Ψ.charGroupRing.val

/-- {name}`evalAlgHom` reads off the {lean}`ψ`-coordinate in $`\Psi \to O`. -/
@[simp]
theorem evalAlgHom_apply {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) (y : Ψ.charGroupRing) :
    evalAlgHom hψ y = (y : Ψ → O) ⟨ψ, hψ⟩ := by
  simp [evalAlgHom]

/-- Composing {name}`evalAlgHom` with {lean}`proj Ψ` gives {lean}`ψ.charEval`. -/
@[simp]
theorem evalAlgHom_comp_proj {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) :
    (evalAlgHom hψ).comp (proj Ψ) = ψ.charEval :=
  AlgHom.ext fun x ↦ by simp

/-- Composing {name}`evalAlgHom` on $`R_{\Psi'}` with {name}`restrictAlgHom` recovers
{name}`evalAlgHom` on $`R_{\Psi}`. -/
@[simp]
theorem evalAlgHom_comp_restrictAlgHom {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ)
    {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ') :
    (evalAlgHom hψ).comp (restrictAlgHom h) = evalAlgHom (h hψ) :=
  AlgHom.ext fun y ↦ by simp

/-- Coordinate evaluation $`R_{\Psi} \to O` of $`O`-algebras at any $`\psi \in \Psi` is surjective,
split by the structure map $`O \to R_{\Psi}`. -/
theorem evalAlgHom_surjective {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) :
    Function.Surjective (evalAlgHom hψ) :=
  fun a ↦ ⟨algebraMap O Ψ.charGroupRing a, (evalAlgHom hψ).commutes a⟩

/-- A nontrivial character group ring $`R_{\Psi}` is necessarily indexed by a nonempty set
{lean}`Ψ`, since $`\emptyset \to O` is a subsingleton. -/
theorem nonempty_of_nontrivial [Nontrivial Ψ.charGroupRing] : Ψ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  exact zero_ne_one
    (ext (y := (0 : (∅ : Set (G →* Oˣ)).charGroupRing)) fun ψ ↦ False.elim ψ.property)

/-- When {lean}`Ψ` is nonempty, the structure map $`O \to R_{\Psi}` is a local homomorphism because
it has a left inverse {name}`evalAlgHom` applied to a proof hψ of $`\psi \in \Psi`. -/
instance [Nonempty Ψ] : IsLocalHom (algebraMap O Ψ.charGroupRing) := by
  obtain ⟨ψ, hψ⟩ := ‹Nonempty Ψ›
  exact isLocalHom_of_leftInverse (evalAlgHom hψ) (fun a ↦ (evalAlgHom hψ).commutes a)

/-- When $`R_{\Psi}` is nontrivial, {lean}`Ψ` is nonempty and hence the structure map
$`O \to R_{\Psi}` is a local homomorphism. -/
instance [Nontrivial Ψ.charGroupRing] : IsLocalHom (algebraMap O Ψ.charGroupRing) := by
  have := (nonempty_of_nontrivial (Ψ := Ψ)).to_subtype
  infer_instance

/-- The character group ring of a singleton {lean}`({ψ} : Set (G →* Oˣ))` is canonically isomorphic
to {lean}`O`. -/
noncomputable def singletonAlgEquiv (ψ : G →* Oˣ) : ({ψ} : Set (G →* Oˣ)).charGroupRing ≃ₐ[O] O :=
  AlgEquiv.ofAlgHom
    (evalAlgHom (Set.mem_singleton ψ))
    (Algebra.ofId O _)
    (AlgHom.ext fun a ↦ (evalAlgHom (Set.mem_singleton ψ)).commutes a)
    (AlgHom.ext fun y ↦ ext fun ⟨χ, hχ⟩ ↦ by
      cases Set.mem_singleton_iff.mp hχ
      simp)

/-- {name}`singletonAlgEquiv` evaluates at {lean}`ψ`. -/
@[simp]
theorem singletonAlgEquiv_apply (ψ : G →* Oˣ) (y : ({ψ} : Set (G →* Oˣ)).charGroupRing) :
    singletonAlgEquiv ψ y = (y : ({ψ} : Set (G →* Oˣ)) → O) ⟨ψ, Set.mem_singleton ψ⟩ := by
  simp [singletonAlgEquiv]

/-- The inverse of {name}`singletonAlgEquiv` is the structure map $`O \to R_{\{\psi\}}`. -/
@[simp]
theorem singletonAlgEquiv_symm_apply (ψ : G →* Oˣ) (a : O) :
    (singletonAlgEquiv ψ).symm a = algebraMap O ({ψ} : Set (G →* Oˣ)).charGroupRing a := by
  simp [singletonAlgEquiv]

end charGroupRing

end Set

end CommSemiring

section Domain

variable {O G : Type*} [CommRing O] [IsDomain O] [CommGroup G]

variable [Finite G] [HasEnoughRootsOfUnity O (Monoid.exponent G)]

/-- For a finite commutative group {lean}`G` and a domain {lean}`O` with enough roots of unity, an
element of $`O[G]` is determined by its values at all characters {lean}`G →* Oˣ`. -/
theorem TauCeti.eq_of_forall_charEval_eq {x y : MonoidAlgebra O G}
    (h : ∀ ψ : G →* Oˣ, ψ.charEval x = ψ.charEval y) : x = y := by
  -- The functions `ψ ↦ ψ(g)` are pairwise distinct characters of the character group.
  let e : G → (G →* Oˣ) →* O := fun g ↦ (Units.coeHom O).comp (MonoidHom.eval g)
  have he : Function.Injective e := fun g g' hgg' ↦
    (CommGroup.forall_apply_eq_apply_iff G).mp fun ψ ↦ Units.ext (DFunLike.congr_fun hgg' ψ)
  -- The family of evaluations sends the standard basis of `O[G]` to these characters.
  let L : MonoidAlgebra O G →ₗ[O] (G →* Oˣ) → O := LinearMap.pi fun ψ ↦ ψ.charEval.toLinearMap
  have hL : Function.Injective L := by
    refine LinearMap.injective_of_linearIndependent (MonoidAlgebra.basis G O).span_eq ?_
    convert (linearIndependent_monoidHom (G →* Oˣ) O).comp e he using 1
    ext g ψ
    simp [L, e]
  exact hL (funext h)

/-- *The joint evaluation at all characters is injective*: for a finite commutative group {lean}`G`
and a domain {lean}`O` with enough roots of unity, $`ev_{\Psi} : O[G] \to \prod_{\psi \in \Psi} O`
with {forward_lean (ns := Set.charGroupRing)}`Ψ = univ` is injective. -/
theorem Set.jointEval_injective :
    Function.Injective (jointEval (Set.univ : Set (G →* Oˣ))) := fun _ _ h ↦
  TauCeti.eq_of_forall_charEval_eq fun ψ ↦ by
    simpa using congr_fun h ⟨ψ, Set.mem_univ ψ⟩

/-- For a finite commutative group {lean}`G` and a domain {lean}`O` with enough roots of unity, the
character group ring of the set of all characters is $`O[G]` itself: $`\alpha_{\Psi}` with
{forward_lean (ns := Set.charGroupRing)}`Ψ = univ` is bijective. -/
theorem Set.charGroupRing.proj_univ_bijective :
    Function.Bijective (proj (Set.univ : Set (G →* Oˣ))) :=
  ⟨fun _ _ h ↦ Set.jointEval_injective (congr_arg Subtype.val h), proj_surjective _⟩

end Domain
