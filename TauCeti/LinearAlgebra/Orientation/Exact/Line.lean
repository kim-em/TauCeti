/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Line
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient transports of orientation lines along short exact sequences

Let $`0 \to U \to V \to W \to 0` be a short exact sequence of finite-dimensional vector spaces over
a linearly ordered field, with maps $`f : U \to V` and $`g : V \to W`. Orientations of $`U` and $`W`
orient $`V` subspace first ({name}`Orientation.shortExact`), and orientations of $`V` and $`W`
orient $`U` ({name}`Orientation.shortExactLeft`). When the orientations are not chosen, as for the
negative bundle $`\nu^-_C` of a critical submanifold of a Morse–Bott function, which need not be
orientable, these conventions are maps of _orientation lines_, the rank-one coefficient modules
$`o(V)` of the functions on the orientations of $`V` changing sign with the orientation
({name}`TauCeti.orientationLine`). This file constructs these maps and transports the laws of
subspace-first orientations to them.

*The transports.* For a commutative ring $`R`, the bilinear map
({forward}`TauCeti.orientationLineShortExact`)

$`o(U) \times o(W) \to o(V)`

sends $`(k, l)` to the function whose value at the subspace-first orientation of $`o` and $`p` is
$`k(o) \cdot l(p)` ({forward}`TauCeti.orientationLineShortExact_apply_shortExact`). It is well
defined because reversing $`o` or $`p` reverses both sides. For instance, the unstable manifold of a
critical submanifold $`C` is oriented fibre first, $`[T W^u(C)] = [\nu^-_C][TC]`, and this map is
the coefficient form of that convention, $`o(\nu^-_C) \otimes o(TC) \to o(T W^u(C))`. In the other
direction, the bilinear map ({forward}`TauCeti.orientationLineShortExactLeft`)

$`o(V) \times o(W) \to o(U)`

sends $`(G, l)` to the function whose value at $`o` is
$`G(\operatorname{shortExact}(o, p)) \cdot l(p)` for any orientation $`p` of $`W`
({forward}`TauCeti.orientationLineShortExactLeft_apply`). The quotient enters through $`o(W)` rather
than its dual, through the identification $`o(W)^\vee \cong o(W)` given by the pairing
$`(l, l') \mapsto l(p) \cdot l'(p)`, which does not depend on $`p`; the two transports are inverse
to each other up to this pairing
({forward}`TauCeti.orientationLineShortExactLeft_orientationLineShortExact`,
{forward}`TauCeti.orientationLineShortExact_orientationLineShortExactLeft`). It is the coefficient
form of the orientation of a trajectory space cut out of an unstable manifold, such as the
orientation of $`T\mathcal{M}(C, E)` by
$`[T W^u(C)] = [T\mathcal{M}(C, E)][\mathbb{R}_{\mathrm{flow}}][\nu^-_E]` in
{module -checked}`TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic`.

*The laws.* Transporting orientation lines along linear isomorphisms
({name}`LinearEquiv.orientationLineCongr`) and reindexings
({name}`TauCeti.orientationLineCongrOfMap` for {name}`Orientation.reindex`), the laws of
{module}`TauCeti.LinearAlgebra.Orientation.ShortExact` become identities of coefficient transports:

* the transport is natural for isomorphisms of short exact sequences
  ({forward}`TauCeti.orientationLineCongr_orientationLineShortExact`);
* for the split sequence $`0 \to U \to U \times W \to W \to 0` it is the coefficient form of the
  product orientation ({forward}`TauCeti.orientationLineShortExact_inl_snd_apply_prod`);
* it composes along towers $`U' \subseteq U \subseteq V`, the quotients $`B = U / U'` and
  $`A = V / U` entering as the product $`[B][A]`
  ({forward}`TauCeti.orientationLineShortExact_orientationLineShortExact`).

The compatibility of these transports with the coefficient transport of transverse fibre products
is proved in {module -checked}`TauCeti.LinearAlgebra.Orientation.FiberProduct.Line`.

## Main definitions

* {forward}`TauCeti.orientationLineShortExact`: the coefficient transport
  $`o(U) \times o(W) \to o(V)` of a short exact sequence.
* {forward}`TauCeti.orientationLineShortExactLeft`: the coefficient transport
  $`o(V) \times o(W) \to o(U)`.

## Main results

* {forward}`TauCeti.orientationLineShortExact_apply_shortExact`,
  {forward}`TauCeti.orientationLineShortExactLeft_apply`: the values of the transports.
* {forward}`TauCeti.orientationLineShortExact_eq_orientationLineEquiv_symm_one`: generators go to a
  generator.
* {forward}`TauCeti.orientationLineShortExactLeft_orientationLineShortExact`,
  {forward}`TauCeti.orientationLineShortExact_orientationLineShortExactLeft`: the two transports are
  inverse up to the pairing of $`o(W)` with itself.
* {forward}`TauCeti.orientationLineCongr_orientationLineShortExact`: naturality.
* {forward}`TauCeti.orientationLineShortExact_orientationLineShortExact`: composition along towers.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (the orientation local systems of the negative
  bundles of a Morse–Bott function, and the orientations of its trajectory spaces).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

open Module LinearMap

namespace TauCeti

section ShortExact

variable {R : Type*} [CommRing R] {K U V W : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K U] [FiniteDimensional K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} {a c : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The middle term of a short exact sequence has the sum of the dimensions of the outer terms. -/
private theorem card_fin_add_eq_finrank (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (ha : finrank K U = a) (hc : finrank K W = c) :
    Fintype.card (Fin (a + c)) = finrank K V := by
  have := Module.Finite.of_exact hfg hg
  rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, ha, hc]

variable (R) in
/-- *The coefficient transport of a short exact sequence.* For a short exact sequence
$`0 \to U \to V \to W \to 0`, the bilinear map $`o(U) \times o(W) \to o(V)` of orientation lines
sending $`(k, l)` to the function whose value at the subspace-first orientation of $`o` and $`p`
({name}`Orientation.shortExact`) is $`k(o) \cdot l(p)`
({forward}`TauCeti.orientationLineShortExact_apply_shortExact`). -/
noncomputable def orientationLineShortExact (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (ha : finrank K U = a)
    (hc : finrank K W = c) :
    orientationLine R K U (Fin a) →ₗ[R] orientationLine R K W (Fin c) →ₗ[R]
      orientationLine R K V (Fin (a + c)) :=
  let o := (finBasisOfFinrankEq K U ha).orientation
  let p := (finBasisOfFinrankEq K W hc).orientation
  -- The transport of `(k, l)` is `k o * l p` times the generator with value `1` at the
  -- subspace-first orientation of `o` and `p`.
  let G := ((Orientation.shortExact hf hfg hg o p ha hc).orientationLineEquiv R
    (card_fin_add_eq_finrank hf hfg hg ha hc)).symm 1
  LinearMap.mk₂ R
    (fun k l ↦ ((k : Orientation K U (Fin a) → R) o * (l : Orientation K W (Fin c) → R) p) • G)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

variable (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
  (ha : finrank K U = a) (hc : finrank K W = c)

/-- *The coefficient transport at a subspace-first orientation*: the transport of $`(k, l)`
takes the value $`k(o) \cdot l(p)` at the subspace-first orientation of {lean}`o` and {lean}`p`. -/
@[simp]
theorem orientationLineShortExact_apply_shortExact (k : orientationLine R K U (Fin a))
    (l : orientationLine R K W (Fin c)) (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    (orientationLineShortExact R hf hfg hg ha hc k l : Orientation K V (Fin (a + c)) → R)
        (Orientation.shortExact hf hfg hg o p ha hc) =
      (k : Orientation K U (Fin a) → R) o * (l : Orientation K W (Fin c) → R) p := by
  -- Each orientation is the reference orientation of the definition or its opposite, and
  -- reversing one of them reverses both sides.
  rcases (finBasisOfFinrankEq K U ha).orientation_eq_or_eq_neg o with rfl | rfl <;>
  rcases (finBasisOfFinrankEq K W hc).orientation_eq_or_eq_neg p with rfl | rfl <;>
  simp [orientationLineShortExact]

/-- *The coefficient transport sends generators to a generator*: the elements with value $`1` at
{lean}`o` and {lean}`p` go to the element with value $`1` at the subspace-first orientation of
{lean}`o` and {lean}`p`. -/
theorem orientationLineShortExact_eq_orientationLineEquiv_symm_one (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    orientationLineShortExact R hf hfg hg ha hc
        ((o.orientationLineEquiv R ((Fintype.card_fin _).trans ha.symm)).symm 1)
        ((p.orientationLineEquiv R ((Fintype.card_fin _).trans hc.symm)).symm 1) =
      ((Orientation.shortExact hf hfg hg o p ha hc).orientationLineEquiv R (by
        have := Module.Finite.of_exact hfg hg
        rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, ha, hc])).symm 1 :=
  orientationLine_ext (card_fin_add_eq_finrank hf hfg hg ha hc)
    (Orientation.shortExact hf hfg hg o p ha hc) (by simp)

variable (R) in
/-- *The coefficient transport to the subspace of a short exact sequence.* For a short exact
sequence $`0 \to U \to V \to W \to 0`, the bilinear map $`o(V) \times o(W) \to o(U)` of orientation
lines sending $`(G, l)` to the function whose value at $`o` is
$`G(\operatorname{shortExact}(o, p)) \cdot l(p)`, for any orientation $`p` of {lean}`W`
({forward}`TauCeti.orientationLineShortExactLeft_apply`); equivalently, its value at the orientation
of {lean}`U` induced by orientations $`\mathit{ov}` of {lean}`V` and $`p` of {lean}`W`
({name}`Orientation.shortExactLeft`) is $`G(\mathit{ov}) \cdot l(p)`
({forward}`TauCeti.orientationLineShortExactLeft_apply_shortExactLeft`). -/
noncomputable def orientationLineShortExactLeft :
    orientationLine R K V (Fin (a + c)) →ₗ[R] orientationLine R K W (Fin c) →ₗ[R]
      orientationLine R K U (Fin a) :=
  let o := (finBasisOfFinrankEq K U ha).orientation
  let p := (finBasisOfFinrankEq K W hc).orientation
  -- The transport of `(G, l)` is `G (shortExact o p) * l p` times the generator with value `1`
  -- at `o`.
  let k := (o.orientationLineEquiv R ((Fintype.card_fin _).trans ha.symm)).symm 1
  LinearMap.mk₂ R
    (fun G l ↦ ((G : Orientation K V (Fin (a + c)) → R) (Orientation.shortExact hf hfg hg o p ha hc)
      * (l : Orientation K W (Fin c) → R) p) • k)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

/-- *The coefficient transport to the subspace*: the transport of $`(G, l)` takes the value
$`G(\operatorname{shortExact}(o, p)) \cdot l(p)` at {lean}`o`, for every orientation {lean}`p` of
the quotient. -/
theorem orientationLineShortExactLeft_apply (G : orientationLine R K V (Fin (a + c)))
    (l : orientationLine R K W (Fin c)) (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    (orientationLineShortExactLeft R hf hfg hg ha hc G l : Orientation K U (Fin a) → R) o =
      (G : Orientation K V (Fin (a + c)) → R) (Orientation.shortExact hf hfg hg o p ha hc) *
        (l : Orientation K W (Fin c) → R) p := by
  rcases (finBasisOfFinrankEq K U ha).orientation_eq_or_eq_neg o with rfl | rfl <;>
  rcases (finBasisOfFinrankEq K W hc).orientation_eq_or_eq_neg p with rfl | rfl <;>
  simp [orientationLineShortExactLeft]

/-- *The coefficient transport at an induced subspace orientation*: the transport of $`(G, l)` takes
the value $`G(\mathit{ov}) \cdot l(p)` at the orientation of {lean}`U` induced by {lean}`ov` and
{lean}`p`. -/
@[simp]
theorem orientationLineShortExactLeft_apply_shortExactLeft
    (G : orientationLine R K V (Fin (a + c))) (l : orientationLine R K W (Fin c))
    (ov : Orientation K V (Fin (a + c))) (p : Orientation K W (Fin c)) :
    (orientationLineShortExactLeft R hf hfg hg ha hc G l : Orientation K U (Fin a) → R)
        (Orientation.shortExactLeft hf hfg hg ha hc ov p) =
      (G : Orientation K V (Fin (a + c)) → R) ov * (l : Orientation K W (Fin c) → R) p := by
  rw [orientationLineShortExactLeft_apply hf hfg hg ha hc G l _ p,
    Orientation.shortExact_shortExactLeft]

/-- *Transporting to the subspace undoes transporting to the middle term*, up to the pairing
$`(l, l') \mapsto l(p) \cdot l'(p)` of the orientation line of the quotient with itself, which does
not depend on the orientation {lean}`p`. -/
theorem orientationLineShortExactLeft_orientationLineShortExact
    (k : orientationLine R K U (Fin a)) (l l' : orientationLine R K W (Fin c))
    (p : Orientation K W (Fin c)) :
    orientationLineShortExactLeft R hf hfg hg ha hc
        (orientationLineShortExact R hf hfg hg ha hc k l) l' =
      ((l : Orientation K W (Fin c) → R) p * (l' : Orientation K W (Fin c) → R) p) • k := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  refine orientationLine_ext ((Fintype.card_fin a).trans ha.symm) o ?_
  rw [orientationLineShortExactLeft_apply hf hfg hg ha hc _ _ o p,
    orientationLineShortExact_apply_shortExact]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- *Transporting to the middle term undoes transporting to the subspace*, up to the pairing
$`(l, l') \mapsto l(p) \cdot l'(p)` of the orientation line of the quotient with itself, which does
not depend on the orientation {lean}`p`. -/
theorem orientationLineShortExact_orientationLineShortExactLeft
    (G : orientationLine R K V (Fin (a + c))) (l l' : orientationLine R K W (Fin c))
    (p : Orientation K W (Fin c)) :
    orientationLineShortExact R hf hfg hg ha hc
        (orientationLineShortExactLeft R hf hfg hg ha hc G l) l' =
      ((l : Orientation K W (Fin c) → R) p * (l' : Orientation K W (Fin c) → R) p) • G := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  refine orientationLine_ext (card_fin_add_eq_finrank hf hfg hg ha hc)
    (Orientation.shortExact hf hfg hg o p ha hc) ?_
  rw [orientationLineShortExact_apply_shortExact,
    orientationLineShortExactLeft_apply hf hfg hg ha hc _ _ o p]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- *Naturality of the coefficient transport.* If linear equivalences $`U \simeq U'`, $`V \simeq V'`
and $`W \simeq W'` commute with the maps of two short exact sequences, then transporting along
$`V \simeq V'` the coefficient transport of $`(k, l)` gives the coefficient transport of the
transports of {lean}`k` and {lean}`l` ({name}`Orientation.map_shortExact`). -/
theorem orientationLineCongr_orientationLineShortExact {U' V' W' : Type*} [AddCommGroup U']
    [Module K U'] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    [FiniteDimensional K U'] [FiniteDimensional K W'] {f' : U' →ₗ[K] V'} {g' : V' →ₗ[K] W'}
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (eU : U ≃ₗ[K] U') (eV : V ≃ₗ[K] V') (eW : W ≃ₗ[K] W')
    (h₁ : f' ∘ₗ eU = eV ∘ₗ f) (h₂ : g' ∘ₗ eV = eW ∘ₗ g) (k : orientationLine R K U (Fin a))
    (l : orientationLine R K W (Fin c)) :
    eV.orientationLineCongr R (orientationLineShortExact R hf hfg hg ha hc k l) =
      orientationLineShortExact R hf' hfg' hg' (eU.finrank_eq.symm.trans ha)
        (eW.finrank_eq.symm.trans hc) (eU.orientationLineCongr R k)
        (eW.orientationLineCongr R l) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  obtain ⟨p⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  refine orientationLine_ext (card_fin_add_eq_finrank hf' hfg' hg' (eU.finrank_eq.symm.trans ha)
    (eW.finrank_eq.symm.trans hc)) (Orientation.map _ eV (Orientation.shortExact hf hfg hg o p ha
      hc)) ?_
  rw [LinearEquiv.orientationLineCongr_apply_map, Orientation.map_shortExact hf hfg hg ha hc hf'
    hfg' hg' eU eV eW h₁ h₂, orientationLineShortExact_apply_shortExact,
    orientationLineShortExact_apply_shortExact, LinearEquiv.orientationLineCongr_apply_map,
    LinearEquiv.orientationLineCongr_apply_map]

/-- *The coefficient transport of a split sequence*: for $`0 \to U \to U \times W \to W \to 0`, the
transport of $`(k, l)` takes the value $`k(o) \cdot l(p)` at the product orientation of {lean}`o`
and {lean}`p` ({name}`Orientation.shortExact_inl_snd`). It is the coefficient form of the product
orientation. -/
@[simp]
theorem orientationLineShortExact_inl_snd_apply_prod (k : orientationLine R K U (Fin a))
    (l : orientationLine R K W (Fin c)) (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := U) (M₂ := W))
        Function.Exact.inl_snd LinearMap.snd_surjective ha hc k l :
          Orientation K (U × W) (Fin (a + c)) → R) (Orientation.prod o p ha hc) =
      (k : Orientation K U (Fin a) → R) o * (l : Orientation K W (Fin c) → R) p := by
  rw [← Orientation.shortExact_inl_snd, orientationLineShortExact_apply_shortExact]

end ShortExact

/-! ### Towers -/

section Tower

variable {R : Type*} [CommRing R] {K U' U V B A : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup U'] [Module K U'] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup A] [Module K A]
  [FiniteDimensional K U'] [FiniteDimensional K U] [FiniteDimensional K V]
  [FiniteDimensional K B] [FiniteDimensional K A]
  {f' : U' →ₗ[K] U} {g' : U →ₗ[K] B} {f : U →ₗ[K] V} {g : V →ₗ[K] A} {h : V →ₗ[K] B}
  {a b c : ℕ}

/-- *The coefficient transports compose along towers.* Let $`0 \to U' \to U \to B \to 0` and
$`0 \to U \to V \to A \to 0` be short exact, and let $`h : V \to B` extend $`g' : U \to B` along
{lean}`f`, so that $`0 \to U' \to V \to B \times A \to 0` is short exact with quotient map
$`v \mapsto (h v, g v)`. Transporting $`(k, l)` to {lean}`U` and then $`(\cdot, m)` to {lean}`V`
gives, up to the reindexing of $`a + b + c` as $`a + (b + c)`, the transport of {lean}`k` and of the
product transport of $`(l, m)` along the collapsed sequence
({name}`Orientation.shortExact_shortExact`). -/
theorem orientationLineShortExact_orientationLineShortExact (hf' : Function.Injective f')
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g') (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (hhf : h ∘ₗ f = g')
    (ha : finrank K U' = a) (hb : finrank K B = b) (hc : finrank K A = c)
    (hab : finrank K U = a + b) (k : orientationLine R K U' (Fin a))
    (l : orientationLine R K B (Fin b)) (m : orientationLine R K A (Fin c)) :
    orientationLineShortExact R hf hfg hg hab hc
        (orientationLineShortExact R hf' hfg' hg' ha hb k l) m =
      orientationLineCongrOfMap R (Orientation.reindex K V (finCongr (add_assoc a b c).symm))
        (Orientation.reindex_neg _) (by rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, hab, hc,
          add_assoc])
        (by rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, hab, hc])
        (orientationLineShortExact R (f := f ∘ₗ f') (g := h.prod g)
          (LinearMap.injective_comp hf hf') (hfg'.comp_prod hfg hhf)
          (LinearMap.surjective_prod_of_comp_eq_zero hfg.linearMap_comp_eq_zero (hhf ▸ hg') hg)
          ha (by rw [finrank_prod, hb, hc]) k
          (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := B) (M₂ := A))
            Function.Exact.inl_snd LinearMap.snd_surjective hb hc l m)) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  obtain ⟨p⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin b).trans hb.symm)
  obtain ⟨q⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  -- Evaluate both sides at the orientation of `V` induced along the tower.
  refine orientationLine_ext (by rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, hab, hc])
    (Orientation.shortExact hf hfg hg (Orientation.shortExact hf' hfg' hg' o p ha hb) q hab hc) ?_
  rw [orientationLineShortExact_apply_shortExact, orientationLineShortExact_apply_shortExact,
    Orientation.shortExact_shortExact hf' hfg' hg' hf hfg hg hhf,
    orientationLineCongrOfMap_apply_map, orientationLineShortExact_apply_shortExact,
    orientationLineShortExact_inl_snd_apply_prod, mul_assoc]

end Tower

end TauCeti
