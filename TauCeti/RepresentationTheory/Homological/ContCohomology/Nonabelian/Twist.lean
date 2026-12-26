/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TransferInstance
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting continuous nonabelian first cohomology by a cocycle

Let a group $`G` with a topology act on a topological group $`A` by group automorphisms, and let
$`c` be a continuous $`1`-cocycle of $`G` with values in $`A`. The *twist* $`{}_{c}A` of $`A` by
$`c` is the topological group $`A` on which $`g : G` acts by the inner twist

$`g \star x = c(g) \cdot g \cdot x \cdot c(g)^{-1}`.

This is again an action by group automorphisms, and continuous when the original action is. For $`A`
the automorphism group of an object $`X`, $`{}_{c}A` is the automorphism group of the form of $`X`
classified by $`c` (Serre, I.5.3).

Right multiplication by $`c` turns cocycles of the twist into cocycles of $`A`: the map
$`d \mapsto (g \mapsto d(g) \cdot c(g))` is a bijection $`Z^1(G, {}_{c}A) \simeq Z^1(G, A)`, with
inverse $`f \mapsto (g \mapsto f(g) \cdot c(g)^{-1})`. It intertwines the gauge actions of $`A` on
both sides, so it descends to a bijection

$`H^1(G, {}_{c}A) \simeq H^1(G, A)`

which sends the base point to the class of $`c`. It is a bijection of underlying sets only: the
target is pointed at $`[c]` rather than at its own base point. Through it, the fibre of a map of
$`H^1` over the class of a cocycle becomes, after twisting, a fibre over the base point; the
compatibility with the maps induced by compatible pairs needed for this is
{forward}`TauCeti.NonabelianH1.map_ofTwistEquiv`.

The elements of $`{}_{c}A` form the one-field structure {forward}`TauCeti.NonabelianH1.Twist`
applied to $`c`, so that the twisted action cannot be confused with the original one;
{forward (full := TauCeti.NonabelianH1.Twist.ofOriginal)}`Twist.ofOriginal` and
{forward (full := TauCeti.NonabelianH1.Twist.toOriginal)}`Twist.toOriginal` pass between $`A` and
$`{}_{c}A`, and
{forward (full := TauCeti.NonabelianH1.Twist.continuousMulEquiv)}`Twist.continuousMulEquiv` applied
to $`c` bundles them as an isomorphism of topological groups, which is not $`G`-equivariant.

## Main definitions

* {forward}`TauCeti.NonabelianH1.Twist` applied to $`c`: the twist $`{}_{c}A` of $`A` by the cocycle
  $`c`, a topological group with the twisted action
  $`g \star x = c(g) \cdot g \cdot x \cdot c(g)^{-1}`.
* {forward}`TauCeti.NonabelianH1.Twist.continuousMulEquiv` applied to $`c`: the underlying
  identification $`{}_{c}A \simeq_{\mathrm{t}*} A`.
* {forward}`TauCeti.NonabelianH1.Twist.map`: the map
  $`{}_{c}A \to {}_{\varphi \circ c \circ \psi}A'` (a continuous homomorphism) induced by a
  compatible pair $`(\psi, \varphi)`.
* {forward}`TauCeti.NonabelianH1.Twist.ker` applied to $`c`, $`p` and $`h`: the kernel of the map
  $`{}_{c}A \to {}_{p \circ c}A''` induced by a $`G`-equivariant continuous homomorphism
  $`p : A \to A''`, a $`G`-stable subgroup of $`{}_{c}A`.
* {forward}`TauCeti.NonabelianH1.Cocycle.ofTwistEquiv` applied to $`c`: the bijection
  $`Z^1(G, {}_{c}A) \simeq Z^1(G, A)`, $`d \mapsto (g \mapsto d(g) \cdot c(g))`.
* {forward}`TauCeti.NonabelianH1.ofTwistEquiv` applied to $`c`: the induced bijection
  $`H^1(G, {}_{c}A) \simeq H^1(G, A)`.

## Main results

* {forward}`TauCeti.NonabelianH1.Twist.toOriginal_smul`: the twisted action is
  $`c(g) \cdot g \cdot x \cdot c(g)^{-1}`.
* {forward}`TauCeti.NonabelianH1.Twist.mem_fixedPoints_iff`: the invariants of $`{}_{c}A` are the
  elements $`x` with $`c(g) \cdot g \cdot x = x \cdot c(g)` for all $`g`.
* {forward}`TauCeti.NonabelianH1.Cocycle.ofTwistEquiv_twist`: twisting intertwines the gauge
  actions.
* {forward}`TauCeti.NonabelianH1.ofTwistEquiv_one`: the base point of $`H^1(G, {}_{c}A)` goes to
  $`[c]`.
* {forward}`TauCeti.NonabelianH1.map_ofTwistEquiv`: twisting commutes with the maps induced by
  compatible pairs.

## References

* J.-P. Serre, _Galois Cohomology_, Springer, 1997, I.5.3, Proposition 35bis.
* M. Kim, _The motivic fundamental group of $`P^1 \setminus \{0, 1, \infty\}` and the theorem of
  Siegel_, Invent. Math. 161 (2005), §1, proof of Proposition 1.
-/

public section

namespace TauCeti

namespace NonabelianH1

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

/-- The *twist* $`{}_{c}A` of the {lean}`G`-group {lean}`A` by a cocycle {lean}`c`: a copy of the
topological group {lean}`A`, on which $`g : G` acts by
$`x \mapsto c(g) \cdot g \cdot x \cdot c(g)^{-1}`
({forward}`TauCeti.NonabelianH1.Twist.toOriginal_smul`). -/
@[ext]
structure Twist (c : Cocycle G A) where
  /-- The element of the twist $`{}_{c}A` with a given underlying element of {lean}`A`. -/
  ofOriginal ::
  /-- The underlying element of {lean}`A` of an element of the twist $`{}_{c}A`. -/
  toOriginal : A

namespace Twist

variable {c : Cocycle G A}

@[simp]
theorem toOriginal_ofOriginal (a : A) : (ofOriginal a : Twist c).toOriginal = a :=
  (rfl)

@[simp]
theorem ofOriginal_toOriginal (x : Twist c) : ofOriginal x.toOriginal = x :=
  (rfl)

instance : Group (Twist c) :=
  Equiv.group ⟨toOriginal, ofOriginal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem toOriginal_one : (1 : Twist c).toOriginal = 1 :=
  (rfl)

@[simp]
theorem toOriginal_mul (x y : Twist c) : (x * y).toOriginal = x.toOriginal * y.toOriginal :=
  (rfl)

@[simp]
theorem toOriginal_inv (x : Twist c) : x⁻¹.toOriginal = x.toOriginal⁻¹ :=
  (rfl)

@[simp]
theorem ofOriginal_one : (ofOriginal 1 : Twist c) = 1 :=
  (rfl)

@[simp]
theorem ofOriginal_mul (a b : A) : (ofOriginal (a * b) : Twist c) = ofOriginal a * ofOriginal b :=
  (rfl)

@[simp]
theorem ofOriginal_inv (a : A) : (ofOriginal a⁻¹ : Twist c) = (ofOriginal a)⁻¹ :=
  (rfl)

/-- The twist carries the topology of {lean}`A`. -/
instance : TopologicalSpace (Twist c) :=
  .induced toOriginal ‹_›

@[continuity, fun_prop]
theorem continuous_toOriginal : Continuous (toOriginal : Twist c → A) :=
  continuous_induced_dom

@[continuity, fun_prop]
theorem continuous_ofOriginal : Continuous (ofOriginal : A → Twist c) :=
  continuous_induced_rng.2 continuous_id

variable (c) in
/-- The underlying identification $`{}_{c}A \simeq_{\mathrm{t}*} A` of topological groups. It need
not be {lean}`G`-equivariant: it carries the twisted action to
$`x \mapsto c(g) \cdot g \cdot x \cdot c(g)^{-1}`. -/
def continuousMulEquiv : Twist c ≃ₜ* A where
  toFun := toOriginal
  invFun := ofOriginal
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_toOriginal
  continuous_invFun := continuous_ofOriginal

@[simp]
theorem coe_continuousMulEquiv : ⇑(continuousMulEquiv c) = toOriginal :=
  (rfl)

@[simp]
theorem coe_continuousMulEquiv_symm : ⇑(continuousMulEquiv c).symm = ofOriginal :=
  (rfl)

instance [IsTopologicalGroup A] : IsTopologicalGroup (Twist c) :=
  Topology.IsInducing.isTopologicalGroup (continuousMulEquiv c) ⟨rfl⟩

/-- The twisted action $`g \star x = c(g) \cdot g \cdot x \cdot c(g)^{-1}` of {lean}`G` on
$`{}_{c}A`. -/
instance : SMul G (Twist c) :=
  ⟨fun g x ↦ ofOriginal (c g * g • x.toOriginal * (c g)⁻¹)⟩

/-- The *twisted action*: $`g \star x = c(g) \cdot g \cdot x \cdot c(g)^{-1}`. -/
@[simp]
theorem toOriginal_smul (g : G) (x : Twist c) :
    (g • x).toOriginal = c g * g • x.toOriginal * (c g)⁻¹ :=
  (rfl)

/-- The twisted action is an action by group automorphisms. -/
instance : MulDistribMulAction G (Twist c) where
  smul := (· • ·)
  one_smul x := by ext; simp
  mul_smul g h x := by ext; simp [c.apply_mul, mul_smul, smul_mul', mul_assoc]
  smul_mul g x y := by ext; simp [smul_mul', mul_assoc]
  smul_one g := by ext; simp

/-- The twisted action is continuous when the original action is. -/
instance [IsTopologicalGroup A] [ContinuousSMul G A] : ContinuousSMul G (Twist c) where
  continuous_smul := continuous_induced_rng.2 <| by
    simp only [Function.comp_def, toOriginal_smul]
    fun_prop

/-- Where {lean}`c g` commutes with $`g \cdot x`, the twisted action of {lean}`g` on {lean}`x` is
the original one. In particular this holds for the trivial cocycle and for commutative {lean}`A`. -/
theorem toOriginal_smul_of_commute {g : G} {x : Twist c} (h : Commute (c g) (g • x.toOriginal)) :
    (g • x).toOriginal = g • x.toOriginal := by
  rw [toOriginal_smul, h.eq, mul_inv_cancel_right]

/-- {lean}`x` is fixed by {lean}`g` for the twisted action exactly when
$`c(g) \cdot g \cdot x = x \cdot c(g)`. -/
theorem smul_eq_self_iff {g : G} {x : Twist c} :
    g • x = x ↔ c g * g • x.toOriginal = x.toOriginal * c g := by
  rw [Twist.ext_iff, toOriginal_smul, mul_inv_eq_iff_eq_mul]

/-- The *invariants of the twist*: {lean}`x` is fixed by the twisted action exactly when
$`c(g) \cdot g \cdot x = x \cdot c(g)` for all $`g`. -/
theorem mem_fixedPoints_iff {x : Twist c} :
    x ∈ MulAction.fixedPoints G (Twist c) ↔ ∀ g, c g * g • x.toOriginal = x.toOriginal * c g := by
  simp only [MulAction.mem_fixedPoints, smul_eq_self_iff]

section Map

variable {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [MulDistribMulAction G' A']

variable (c) in
/-- The map $`{}_{c}A \to {}_{\varphi \circ c \circ \psi}A'` (a continuous homomorphism) of twists
induced by a compatible pair $`(\psi, \varphi)`: continuous homomorphisms {lean}`ψ : G' →ₜ* G` and
{lean}`φ : A →ₜ* A'` with {lean}`∀ (g : G') (a : A), φ (ψ g • a) = g • φ a`. It is compatible with
the twisted actions ({forward}`TauCeti.NonabelianH1.Twist.map_smul`). -/
def map (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) :
    Twist c →ₜ* Twist (c.map ψ φ h) where
  toFun x := ofOriginal (φ x.toOriginal)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  continuous_toFun := by fun_prop

@[simp]
theorem toOriginal_map (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (x : Twist c) :
    (map c ψ φ h x).toOriginal = φ x.toOriginal :=
  (rfl)

/-- The map of twists is compatible with the twisted actions. -/
theorem map_smul (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (g : G') (x : Twist c) :
    map c ψ φ h (ψ g • x) = g • map c ψ φ h x := by
  ext
  simp [h]

end Map

section Ker

variable {A'' : Type*} [Group A''] [TopologicalSpace A''] [MulDistribMulAction G A'']

variable (c) (p : A →ₜ* A'') (h : ∀ (g : G) (a : A), p (ContinuousMonoidHom.id G g • a) = g • p a)

/-- The *twisted kernel*: the kernel of the map $`{}_{c}A \to {}_{p \circ c}A''` of twists induced
by a {lean}`G`-equivariant {lean}`p : A →ₜ* A''`. It consists of the elements of $`{}_{c}A` whose
underlying element of {lean}`A` lies in the kernel of {lean}`p`
({forward}`TauCeti.NonabelianH1.Twist.mem_ker`), and it is stable under the twisted action. For a
short exact sequence $`1 \to A' \to A \to A'' \to 1` it is the twist $`{}_{c}A'` of $`A'` by
{lean}`c`, defined although {lean}`c` need not take values in $`A'`. -/
def ker : Subgroup (Twist c) :=
  (map c (ContinuousMonoidHom.id G) p h).toMonoidHom.ker

variable {c p h}

/-- An element of $`{}_{c}A` lies in the twisted kernel exactly when its underlying element of
{lean}`A` lies in the kernel of {lean}`p`. -/
@[simp]
theorem mem_ker {x : Twist c} : x ∈ ker c p h ↔ p x.toOriginal = 1 := by
  simp [ker, Twist.ext_iff]

/-- The twisted kernel is the kernel of the map of twists induced by {lean}`p`. -/
theorem map_eq_one_iff_mem_ker {x : Twist c} :
    map c (ContinuousMonoidHom.id G) p h x = 1 ↔ x ∈ ker c p h := by
  simp [Twist.ext_iff]

/-- The twisted kernel is stable under the twisted action. -/
theorem smul_mem_ker (g : G) {x : Twist c} (hx : x ∈ ker c p h) : g • x ∈ ker c p h := by
  rw [mem_ker] at hx ⊢
  have hg : p (g • x.toOriginal) = 1 := (h g _).trans (by rw [hx, smul_one])
  simp [hg]

/-- The twisted action of {lean}`G` on $`{}_{c}A` restricts to the twisted kernel. -/
instance : MulDistribMulAction G (ker c p h) where
  smul g x := ⟨g • (x : Twist c), smul_mem_ker g x.property⟩
  one_smul x := Subtype.ext (one_smul G (x : Twist c))
  mul_smul g g' x := Subtype.ext (mul_smul g g' (x : Twist c))
  smul_mul g x y := Subtype.ext (smul_mul' g (x : Twist c) y)
  smul_one g := Subtype.ext (smul_one g)

@[simp, norm_cast]
theorem coe_smul_ker (g : G) (x : ker c p h) :
    ((g • x : ker c p h) : Twist c) = g • (x : Twist c) :=
  (rfl)

end Ker

end Twist

namespace Cocycle

variable [IsTopologicalGroup A] (c : Cocycle G A)

/-- *Twisting by a cocycle* on cocycles: the bijection $`Z^1(G, {}_{c}A) \simeq Z^1(G, A)` sending
$`d` to $`g \mapsto d(g) \cdot c(g)`, with inverse $`f \mapsto (g \mapsto f(g) \cdot c(g)^{-1})`. -/
def ofTwistEquiv : Cocycle G (Twist c) ≃ Cocycle G A where
  toFun d :=
    { toFun g := (d g).toOriginal * c g
      continuous_toFun := by fun_prop
      map_mul' g h := by simp [d.apply_mul, c.apply_mul, smul_mul', mul_assoc] }
  invFun f :=
    { toFun g := Twist.ofOriginal (f g * (c g)⁻¹)
      continuous_toFun := by fun_prop
      map_mul' g h := by ext; simp [f.apply_mul, c.apply_mul, smul_mul', mul_assoc] }
  left_inv d := by ext; simp
  right_inv f := by ext; simp

@[simp]
theorem ofTwistEquiv_apply (d : Cocycle G (Twist c)) (g : G) :
    c.ofTwistEquiv d g = (d g).toOriginal * c g :=
  (rfl)

@[simp]
theorem toOriginal_ofTwistEquiv_symm_apply (f : Cocycle G A) (g : G) :
    (c.ofTwistEquiv.symm f g).toOriginal = f g * (c g)⁻¹ :=
  (rfl)

/-- Twisting sends the trivial cocycle of $`{}_{c}A` to {lean}`c`. -/
@[simp]
theorem ofTwistEquiv_one : c.ofTwistEquiv 1 = c := by
  ext
  simp

@[simp]
theorem ofTwistEquiv_symm_self : c.ofTwistEquiv.symm c = 1 :=
  c.ofTwistEquiv.symm_apply_eq.2 c.ofTwistEquiv_one.symm

/-- Twisting by {lean}`c` preserves and reflects the cohomology relation. -/
theorem ofTwistEquiv_equiv_ofTwistEquiv_iff {d d' : Cocycle G (Twist c)} :
    c.ofTwistEquiv d ≈ c.ofTwistEquiv d' ↔ d ≈ d' := by
  simp only [equiv_iff, ofTwistEquiv_apply]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Twist.ofOriginal a, fun g ↦ ?_⟩
    ext
    simp only [Twist.toOriginal_mul, Twist.toOriginal_inv, Twist.toOriginal_smul, ← mul_assoc]
    rw [eq_mul_inv_iff_mul_eq, ha g]
    simp only [mul_assoc]
  · rintro ⟨b, hb⟩
    exact ⟨b.toOriginal, fun g ↦ by simp [hb g, mul_assoc]⟩

/-- Twisting intertwines the gauge actions: twisting the gauge transform of {lean}`d` by {lean}`a`
is the gauge transform by {lean}`a` of the twisted cocycle. -/
theorem ofTwistEquiv_twist [ContinuousSMul G A] (d : Cocycle G (Twist c)) (a : Twist c) :
    c.ofTwistEquiv (d.twist a) = (c.ofTwistEquiv d).twist a.toOriginal := by
  ext
  simp [mul_assoc]

section Map

variable {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [IsTopologicalGroup A'] [MulDistribMulAction G' A']

/-- Twisting commutes with mapping along a compatible pair $`(\psi, \varphi)`. -/
theorem map_ofTwistEquiv (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (d : Cocycle G (Twist c)) :
    (c.ofTwistEquiv d).map ψ φ h =
      (c.map ψ φ h).ofTwistEquiv (d.map ψ (Twist.map c ψ φ h) (Twist.map_smul ψ φ h)) := by
  ext
  simp

end Map

end Cocycle

variable [IsTopologicalGroup A] (c : Cocycle G A)

/-- *Twisting by a cocycle*: the bijection $`H^1(G, {}_{c}A) \simeq H^1(G, A)` induced by
$`d \mapsto (g \mapsto d(g) \cdot c(g))` on cocycles. It sends the base point to the class of
{lean}`c` ({forward}`TauCeti.NonabelianH1.ofTwistEquiv_one`), so it preserves base points only when
{lean}`c` is a coboundary. -/
def ofTwistEquiv : NonabelianH1 G (Twist c) ≃ NonabelianH1 G A :=
  congr c.ofTwistEquiv fun _ _ ↦ c.ofTwistEquiv_equiv_ofTwistEquiv_iff.symm

@[simp]
theorem ofTwistEquiv_mk (d : Cocycle G (Twist c)) : ofTwistEquiv c (mk d) = mk (c.ofTwistEquiv d) :=
  congr_mk _ _ d

@[simp]
theorem ofTwistEquiv_symm_mk (f : Cocycle G A) :
    (ofTwistEquiv c).symm (mk f) = mk (c.ofTwistEquiv.symm f) :=
  congr_symm_mk _ _ f

/-- Twisting by {lean}`c` sends the base point of $`H^1(G, {}_{c}A)` to the class of {lean}`c`. -/
@[simp]
theorem ofTwistEquiv_one : ofTwistEquiv c 1 = mk c := by
  rw [one_def, ofTwistEquiv_mk, Cocycle.ofTwistEquiv_one]

/-- The class of {lean}`c` corresponds to the base point of $`H^1(G, {}_{c}A)`. -/
theorem ofTwistEquiv_symm_mk_self : (ofTwistEquiv c).symm (mk c) = 1 := by
  rw [ofTwistEquiv_symm_mk, Cocycle.ofTwistEquiv_symm_self, mk_one]

/-- Twisting commutes with the maps of $`H^1` induced by a compatible pair $`(\psi, \varphi)`: the
square formed by $`H^1(G, {}_{c}A) \to H^1(G', {}_{\varphi \circ c \circ \psi}A')` and
$`H^1(G, A) \to H^1(G', A')` commutes. In particular twisting commutes with restriction. -/
theorem map_ofTwistEquiv {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A']
    [TopologicalSpace A'] [IsTopologicalGroup A'] [MulDistribMulAction G' A'] (ψ : G' →ₜ* G)
    (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (x : NonabelianH1 G (Twist c)) :
    map ψ φ h (ofTwistEquiv c x) =
      ofTwistEquiv (c.map ψ φ h) (map ψ (Twist.map c ψ φ h) (Twist.map_smul ψ φ h) x) := by
  induction x using induction_on with | mk d =>
  simp only [ofTwistEquiv_mk, map_mk, Cocycle.map_ofTwistEquiv]

end NonabelianH1

end TauCeti
