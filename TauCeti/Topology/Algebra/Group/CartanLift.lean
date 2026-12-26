/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.Group.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting a global Cartan decomposition along a covering homomorphism

Let $`\pi : G \to H` be a continuous homomorphism of topological groups, and suppose that $`H` has a
global Cartan decomposition: a subgroup $`K` and a space $`P` with a homeomorphism
$`\Psi : K \times P \simeq_{t} H` of the form $`(k, X) \mapsto k \cdot e(X)`, where
$`e X = \Psi (1, X)`. If $`e` lifts to a continuous $`\varepsilon : P \to G`, then
$`(k, X) \mapsto k \cdot \varepsilon(X)` is a homeomorphism from $`\pi^{-1}(K) \times P` onto $`G`
({forward}`TauCeti.cartanLiftHomeomorph`). For a covering homomorphism such a lift exists as soon as
$`P` is simply connected and locally path connected ({forward}`IsCoveringMap.exists_cartanLift`), as
for a real vector space $`P`.

The Cartan involution lifts as well. Suppose $`H` carries a homomorphism $`\theta_H` with
$`\theta_H(k \cdot e(X)) = k \cdot e(X)^{-1}`, such as $`g \mapsto (g^{H})^{-1}` on a matrix group,
that $`P` is preconnected with a point $`x_0` at which $`\varepsilon x_0 = 1`, and that the kernel
of $`\pi` is discrete. Then $`k \cdot \varepsilon(X) \mapsto k \cdot \varepsilon(X)^{-1}` is a
continuous involutive automorphism $`\theta` of $`G` lifting $`\theta_H`, it fixes the whole
preimage $`\pi^{-1}(K)` pointwise ({forward}`TauCeti.cartanLiftInvolution`), and it is the only
continuous map lifting $`\theta_H` with this property ({forward}`TauCeti.eq_cartanLiftInvolution`).
Its fixed points are exactly $`\pi^{-1}(K)` when those of $`\theta_H` are $`K`.

All of these rest on one rigidity statement: a continuous map $`f : G \to G` with values in the
discrete kernel of $`\pi` which is trivial on $`\pi^{-1}(K)` is trivial
({forward}`TauCeti.eq_one_of_map_eq_one_of_forall_mem_comap`). Indeed, every $`g` is
$`k \cdot \varepsilon(X)`, and $`Y \mapsto f(k \cdot \varepsilon(Y))` is a continuous map from the
preconnected $`P` to a discrete space, hence constant, while the slice $`k \cdot \varepsilon(P)`
meets $`\pi^{-1}(K)`. Equivalently, two continuous maps $`G \to G` which agree after $`\pi` and
agree on $`\pi^{-1}(K)` are equal ({forward}`TauCeti.eq_of_map_eq_of_forall_mem_comap`).

A merely compatible lift of $`\theta_H` need not fix the kernel: on
$`\operatorname{SL}_2(\mathbb{R})`, the double cover of $`\operatorname{SO}_0(2, 1)`, the map
$`g \mapsto -(g^T)^{-1}` also lifts the Cartan involution of $`\operatorname{SO}_0(2, 1)` but is not
a homomorphism. Fixing all of $`\pi^{-1}(K)` is what singles out the lift.

## Main definitions and results

* {forward}`TauCeti.cartanLiftHomeomorph`: the lifted Cartan decomposition
  $`\pi^{-1}(K) \times P \simeq_{t} G`.
* {forward}`IsCoveringMap.exists_cartanLift`: a covering homomorphism lifts $`e` from a simply
  connected, locally path-connected $`P`.
* {forward}`IsCoveringMap.cartanLift`: the chosen lift, with
  {forward}`IsCoveringMap.continuous_cartanLift`, {forward}`IsCoveringMap.cartanLift_eq_one`,
  {forward}`IsCoveringMap.map_cartanLift` and the uniqueness {forward}`IsCoveringMap.eq_cartanLift`.
* {forward}`TauCeti.eq_one_of_map_eq_one_of_forall_mem_comap` and
  {forward}`TauCeti.eq_of_map_eq_of_forall_mem_comap`: the rigidity statement above.
* {forward}`TauCeti.cartanLiftInvolution`: the lifted Cartan involution, with the formulas
  {forward}`TauCeti.cartanLiftInvolution_mul_cartanLift` and
  {forward}`TauCeti.cartanLiftInvolution_cartanLift`, {forward}`TauCeti.cartanLiftInvolution_symm`,
  {forward}`TauCeti.map_cartanLiftInvolution`, {forward}`TauCeti.cartanLiftInvolution_of_mem_comap`,
  {forward}`TauCeti.cartanLiftInvolution_cartanLiftInvolution`,
  {forward}`TauCeti.continuous_cartanLiftInvolution` and
  {forward}`TauCeti.cartanLiftInvolution_eq_self_iff`.
* {forward}`TauCeti.eq_cartanLiftInvolution`: uniqueness of the lift fixing $`\pi^{-1}(K)`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

namespace TauCeti

variable {G H P : Type*} [Group G] [Group H] [TopologicalSpace H] [TopologicalSpace P]
  {π : G →* H} {K : Subgroup H} {Ψ : K × P ≃ₜ H} {ε : P → G}

/-! ### The algebra of the lifted coordinates -/

section Algebra

variable (hΨ : ∀ p : K × P, Ψ p = p.1 * Ψ (1, p.2)) (hε : ∀ X, π (ε X) = Ψ (1, X))
include hΨ hε

/-- The element $`g \cdot \varepsilon(X)^{-1}`, for $`X` the {lean}`P`-coordinate of {lean}`π g`,
lies over the {lean}`K`-coordinate of {lean}`π g`. -/
theorem map_mul_inv_cartanLift (g : G) :
    π (g * (ε (Ψ.symm (π g)).2)⁻¹) = (Ψ.symm (π g)).1 := by
  rw [map_mul, map_inv, hε, mul_inv_eq_iff_eq_mul, ← hΨ, Homeomorph.apply_symm_apply]

/-- The element $`g \cdot \varepsilon(X)^{-1}`, for $`X` the {lean}`P`-coordinate of {lean}`π g`,
lies over {lean}`K`. -/
theorem mul_inv_cartanLift_mem_comap (g : G) : g * (ε (Ψ.symm (π g)).2)⁻¹ ∈ K.comap π := by
  rw [Subgroup.mem_comap, map_mul_inv_cartanLift hΨ hε]
  exact (Ψ.symm (π g)).1.property

/-- The coordinates of {lean}`π (k * ε X)`, for {lean}`k` over {lean}`K`, are {lean}`(π k, X)`. -/
theorem symm_map_mul_cartanLift (k : K.comap π) (X : P) :
    Ψ.symm (π (k * ε X)) = (⟨π k, k.property⟩, X) := by
  rw [Homeomorph.symm_apply_eq, hΨ, map_mul, hε]

/-- Left multiplication by an element over {lean}`K` does not change the {lean}`P`-coordinate. -/
theorem symm_map_mul_of_mem_comap {k : G} (hk : k ∈ K.comap π) (g : G) :
    (Ψ.symm (π (k * g))).2 = (Ψ.symm (π g)).2 := by
  have h := symm_map_mul_cartanLift hΨ hε ⟨k * g * (ε (Ψ.symm (π g)).2)⁻¹, ?_⟩ (Ψ.symm (π g)).2
  · simpa only [inv_mul_cancel_right] using congrArg Prod.snd h
  · rw [mul_assoc]
    exact (K.comap π).mul_mem hk (mul_inv_cartanLift_mem_comap hΨ hε g)

/-- The coordinates of {lean}`π k`, for {lean}`k` over {lean}`K`, are {lean}`(π k, x₀)`, where
{lean}`ε x₀ = 1`. -/
theorem symm_map_of_mem_comap {x₀ : P} (hx₀ : ε x₀ = 1) (k : K.comap π) :
    Ψ.symm (π k) = (⟨π k, k.property⟩, x₀) := by
  have h := symm_map_mul_cartanLift hΨ hε k x₀
  rwa [hx₀, mul_one] at h

omit hΨ hε in
variable (Ψ π ε) in
/-- The underlying map of the lifted Cartan involution:
$`k \cdot \varepsilon(X) \mapsto k \cdot \varepsilon(X)^{-1}`, that is,
$`g \mapsto g \cdot \varepsilon(X)^{-1} \cdot \varepsilon(X)^{-1}` for $`X` the {lean}`P`-coordinate
of {lean}`π g`. -/
private def cartanLiftInvolutionFun (g : G) : G :=
  g * (ε (Ψ.symm (π g)).2)⁻¹ * (ε (Ψ.symm (π g)).2)⁻¹

/-- {name}`TauCeti.cartanLiftInvolutionFun` lifts $`\theta_H`, for a homomorphism $`\theta_H` of
{lean}`H` with $`\theta_H(k \cdot e(X)) = k \cdot e(X)^{-1}`. -/
private theorem map_cartanLiftInvolutionFun (θ : H →* H)
    (hθ : ∀ (k : K) (X : P), θ (k * Ψ (1, X)) = k * (Ψ (1, X))⁻¹) (g : G) :
    π (cartanLiftInvolutionFun π Ψ ε g) = θ (π g) := by
  have hg : π g = (Ψ.symm (π g)).1 * Ψ (1, (Ψ.symm (π g)).2) := by
    rw [← hΨ, Homeomorph.apply_symm_apply]
  rw [cartanLiftInvolutionFun, map_mul, map_mul_inv_cartanLift hΨ hε, map_inv, hε]
  conv_rhs => rw [hg]
  rw [hθ]

/-- {name}`TauCeti.cartanLiftInvolutionFun` fixes the elements over {lean}`K`. -/
private theorem cartanLiftInvolutionFun_of_mem_comap {x₀ : P} (hx₀ : ε x₀ = 1) {k : G}
    (hk : k ∈ K.comap π) : cartanLiftInvolutionFun π Ψ ε k = k := by
  rw [cartanLiftInvolutionFun, symm_map_of_mem_comap hΨ hε hx₀ ⟨k, hk⟩, hx₀, inv_one, mul_one,
    mul_one]

/-- {name}`TauCeti.cartanLiftInvolutionFun` commutes with left multiplication by elements over
{lean}`K`. -/
private theorem cartanLiftInvolutionFun_mul_of_mem_comap {k : G} (hk : k ∈ K.comap π) (g : G) :
    cartanLiftInvolutionFun π Ψ ε (k * g) = k * cartanLiftInvolutionFun π Ψ ε g := by
  simp only [cartanLiftInvolutionFun, symm_map_mul_of_mem_comap hΨ hε hk, mul_assoc]

omit hε in
/-- A homomorphism $`\theta_H` of {lean}`H` with $`\theta_H(k \cdot e(X)) = k \cdot e(X)^{-1}` is
involutive. -/
theorem map_map_of_map_mul_eq_mul_inv (θ : H →* H)
    (hθ : ∀ (k : K) (X : P), θ (k * Ψ (1, X)) = k * (Ψ (1, X))⁻¹) (h : H) : θ (θ h) = h := by
  have he (X : P) : θ (Ψ (1, X)) = (Ψ (1, X))⁻¹ := by simpa using hθ 1 X
  obtain ⟨⟨k, X⟩, rfl⟩ := Ψ.surjective h
  have hK : θ k = k := by simpa [he] using hθ k X
  rw [hΨ, hθ, map_mul, map_inv, hK, he, inv_inv]

end Algebra

variable [TopologicalSpace G]

/-! ### Existence of the lift for a covering homomorphism -/

/-- *Lifting $`e` along a covering homomorphism.* If {lean}`π : G →* H` is a covering map and
{lean}`P` is simply connected and locally path connected, then $`e X = \Psi (1, X)` lifts to a
continuous $`\varepsilon : P \to G` with $`\varepsilon x_0 = 1`, for any {lean}`x₀` with
$`e x_0 = 1`. -/
theorem _root_.IsCoveringMap.exists_cartanLift (hcov : IsCoveringMap π) [SimplyConnectedSpace P]
    [LocallyPathConnectedSpace P] {x₀ : P} (hx₀ : Ψ (1, x₀) = 1) :
    ∃ ε : P → G, Continuous ε ∧ ε x₀ = 1 ∧ ∀ X, π (ε X) = Ψ (1, X) := by
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨fun X ↦ Ψ (1, X), Ψ.continuous.comp (continuous_const.prodMk continuous_id)⟩ x₀ 1
    (by simp [hx₀])
  exact ⟨F, F.continuous, hF₀, congrFun hF⟩

section Lift

variable (hcov : IsCoveringMap π) [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
  {x₀ : P} (hx₀ : Ψ (1, x₀) = 1)

variable (Ψ) in
/-- The lift of $`e X = \Psi (1, X)` along a covering homomorphism {lean}`π : G →* H` to a
continuous map $`P \to G`, normalized by sending {lean}`x₀` to $`1`, for {lean}`x₀` with
$`e x_0 = 1`. -/
def _root_.IsCoveringMap.cartanLift : P → G :=
  (hcov.exists_cartanLift hx₀).choose

/-- The lift of $`e` along a covering homomorphism is continuous. -/
theorem _root_.IsCoveringMap.continuous_cartanLift : Continuous (hcov.cartanLift Ψ hx₀) :=
  (hcov.exists_cartanLift hx₀).choose_spec.1

/-- The lift of $`e` along a covering homomorphism sends {lean}`x₀` to $`1`. -/
theorem _root_.IsCoveringMap.cartanLift_eq_one : hcov.cartanLift Ψ hx₀ x₀ = 1 :=
  (hcov.exists_cartanLift hx₀).choose_spec.2.1

/-- The lift of $`e` along a covering homomorphism lies over $`e`. -/
theorem _root_.IsCoveringMap.map_cartanLift (X : P) : π (hcov.cartanLift Ψ hx₀ X) = Ψ (1, X) :=
  (hcov.exists_cartanLift hx₀).choose_spec.2.2 X

/-- *Uniqueness of the lift.* A continuous lift {lean}`ε` of $`e` along {lean}`π` with
{lean}`ε x₀ = 1` is {name}`IsCoveringMap.cartanLift`. -/
theorem _root_.IsCoveringMap.eq_cartanLift (hεc : Continuous ε) (hε₀ : ε x₀ = 1)
    (hε : ∀ X, π (ε X) = Ψ (1, X)) : ε = hcov.cartanLift Ψ hx₀ :=
  hcov.eq_of_comp_eq hεc (hcov.continuous_cartanLift hx₀)
    (funext fun X ↦ (hε X).trans (hcov.map_cartanLift hx₀ X).symm) x₀
    (hε₀.trans (hcov.cartanLift_eq_one hx₀).symm)

end Lift

variable [IsTopologicalGroup G]

/-! ### The lifted Cartan decomposition -/

section Homeomorph

variable (Ψ π ε) in
/-- *The Cartan decomposition lifted along a homomorphism.* If {lean}`H` has the global Cartan
decomposition {lean}`Ψ : K × P ≃ₜ H`, $`(k, X) \mapsto k \cdot e(X)`, and $`e` lifts along
{lean}`π : G →* H` to a continuous {lean}`ε`, then $`(k, X) \mapsto k \cdot \varepsilon(X)` is a
homeomorphism from $`\pi^{-1}(K) \times P` onto {lean}`G`. -/
def cartanLiftHomeomorph (hΨ : ∀ p : K × P, Ψ p = p.1 * Ψ (1, p.2))
    (hε : ∀ X, π (ε X) = Ψ (1, X)) (hπ : Continuous π) (hεc : Continuous ε) :
    K.comap π × P ≃ₜ G where
  toFun p := p.1 * ε p.2
  invFun g :=
    (⟨g * (ε (Ψ.symm (π g)).2)⁻¹, mul_inv_cartanLift_mem_comap hΨ hε g⟩, (Ψ.symm (π g)).2)
  left_inv p := by
    have h := symm_map_mul_cartanLift hΨ hε p.1 p.2
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp only [h, mul_inv_cancel_right]
  right_inv g := by simp only [inv_mul_cancel_right]
  continuous_toFun := (continuous_subtypeVal.comp continuous_fst).mul (hεc.comp continuous_snd)
  continuous_invFun := by
    have hX : Continuous fun g ↦ (Ψ.symm (π g)).2 :=
      continuous_snd.comp (Ψ.symm.continuous.comp hπ)
    exact ((continuous_id.mul (hεc.comp hX).inv).subtype_mk _).prodMk hX

variable (hΨ : ∀ p : K × P, Ψ p = p.1 * Ψ (1, p.2)) (hε : ∀ X, π (ε X) = Ψ (1, X))
  (hπ : Continuous π) (hεc : Continuous ε)

/-- The lifted Cartan decomposition sends $`(k, X)` to $`k \cdot \varepsilon(X)`. -/
@[simp]
theorem cartanLiftHomeomorph_apply (p : K.comap π × P) :
    cartanLiftHomeomorph π Ψ ε hΨ hε hπ hεc p = p.1 * ε p.2 :=
  (rfl)

/-- The {lean}`P`-coordinate of {lean}`g` in the lifted Cartan decomposition is that of {lean}`π g`.
-/
@[simp]
theorem cartanLiftHomeomorph_symm_apply_snd (g : G) :
    ((cartanLiftHomeomorph π Ψ ε hΨ hε hπ hεc).symm g).2 = (Ψ.symm (π g)).2 :=
  (rfl)

/-- The $`\pi^{-1}(K)`-coordinate of {lean}`g` in the lifted Cartan decomposition is
$`g \cdot \varepsilon(X)^{-1}`.
-/
@[simp]
theorem coe_cartanLiftHomeomorph_symm_apply_fst (g : G) :
    (((cartanLiftHomeomorph π Ψ ε hΨ hε hπ hεc).symm g).1 : G) =
      g * (ε (Ψ.symm (π g)).2)⁻¹ :=
  (rfl)

end Homeomorph

/-! ### Rigidity and the lifted Cartan involution -/

section Involution

variable [PreconnectedSpace P] [DiscreteTopology π.ker]
  (hΨ : ∀ p : K × P, Ψ p = p.1 * Ψ (1, p.2)) (hε : ∀ X, π (ε X) = Ψ (1, X))
  (hπ : Continuous π) (hεc : Continuous ε) {x₀ : P} (hx₀ : ε x₀ = 1)

include hΨ hε hεc in
/-- *Rigidity over a Cartan decomposition.* A continuous map $`f : G \to G` with values in the
discrete kernel of {lean}`π` which is trivial on $`\pi^{-1}(K)` is trivial. -/
theorem eq_one_of_map_eq_one_of_forall_mem_comap {f : G → G} (hf : Continuous f)
    (hfπ : ∀ g, π (f g) = 1) (hfK : ∀ k ∈ K.comap π, f k = 1) (g : G) : f g = 1 := by
  obtain ⟨k, X, rfl⟩ : ∃ (k : K.comap π) (X : P), (k : G) * ε X = g :=
    ⟨⟨_, mul_inv_cartanLift_mem_comap hΨ hε g⟩, _, inv_mul_cancel_right _ _⟩
  obtain ⟨⟨k₁, X₁⟩, h₁⟩ := Ψ.surjective 1
  have hX₁ : ε X₁ ∈ K.comap π := by
    rw [hΨ, mul_eq_one_iff_inv_eq] at h₁
    dsimp only at h₁
    rw [Subgroup.mem_comap, hε, ← h₁]
    exact K.inv_mem k₁.property
  let F : P → π.ker := fun Y ↦ ⟨f (k * ε Y), hfπ _⟩
  have hF : Continuous F := (hf.comp (continuous_const.mul hεc)).subtype_mk _
  have h := congrArg Subtype.val (hF.isConst_of_preconnectedSpace X X₁)
  simp only [F] at h
  rw [h, hfK _ (mul_mem k.property hX₁)]

include hΨ hε hεc in
/-- *Uniqueness over a Cartan decomposition.* Two continuous maps $`a b : G \to G` which agree
after {lean}`π` and agree on $`\pi^{-1}(K)` are equal. -/
theorem eq_of_map_eq_of_forall_mem_comap {a b : G → G} (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ g, π (a g) = π (b g)) (hK : ∀ k ∈ K.comap π, a k = b k) : a = b :=
  funext fun g ↦ mul_inv_eq_one.1 <| eq_one_of_map_eq_one_of_forall_mem_comap hΨ hε hεc
    (f := fun g ↦ a g * (b g)⁻¹) (ha.mul hb.inv)
    (fun g ↦ by rw [map_mul, map_inv, hab, mul_inv_cancel])
    (fun k hk ↦ by rw [hK k hk, mul_inv_cancel]) g

omit [PreconnectedSpace P] [DiscreteTopology π.ker] in
include hπ hεc in
/-- {name}`TauCeti.cartanLiftInvolutionFun` is continuous. -/
private theorem continuous_cartanLiftInvolutionFun :
    Continuous (cartanLiftInvolutionFun π Ψ ε) := by
  have hX : Continuous fun g ↦ ε (Ψ.symm (π g)).2 :=
    hεc.comp (continuous_snd.comp (Ψ.symm.continuous.comp hπ))
  exact (continuous_id.mul hX.inv).mul hX.inv

variable (θ : H →* H) (hθ : ∀ (k : K) (X : P), θ (k * Ψ (1, X)) = k * (Ψ (1, X))⁻¹)

include hΨ hε hπ hεc hx₀ hθ in
/-- {name}`TauCeti.cartanLiftInvolutionFun` is involutive. -/
private theorem cartanLiftInvolutionFun_cartanLiftInvolutionFun (g : G) :
    cartanLiftInvolutionFun π Ψ ε (cartanLiftInvolutionFun π Ψ ε g) = g := by
  have hc := continuous_cartanLiftInvolutionFun (Ψ := Ψ) hπ hεc
  refine congrFun (eq_of_map_eq_of_forall_mem_comap hΨ hε hεc (b := id) (hc.comp hc)
    continuous_id (fun g ↦ ?_) (fun k hk ↦ ?_)) g
  · rw [Function.comp_apply, map_cartanLiftInvolutionFun hΨ hε θ hθ,
      map_cartanLiftInvolutionFun hΨ hε θ hθ, map_map_of_map_mul_eq_mul_inv hΨ θ hθ, id]
  · rw [Function.comp_apply, cartanLiftInvolutionFun_of_mem_comap hΨ hε hx₀ hk,
      cartanLiftInvolutionFun_of_mem_comap hΨ hε hx₀ hk, id]

variable (Ψ π ε) in
/-- *The lifted Cartan involution.* Let $`\theta_H` be a homomorphism of {lean}`H` with
$`\theta_H(k \cdot e(X)) = k \cdot e(X)^{-1}`. Then
$`k \cdot \varepsilon(X) \mapsto k \cdot \varepsilon(X)^{-1}` is an automorphism of {lean}`G`, its
own inverse ({forward}`TauCeti.cartanLiftInvolution_symm`), lifting $`\theta_H`
({forward}`TauCeti.map_cartanLiftInvolution`) which fixes the whole preimage $`\pi^{-1}(K)`
pointwise ({forward}`TauCeti.cartanLiftInvolution_of_mem_comap`). It is continuous. -/
def cartanLiftInvolution : G ≃* G where
  toFun := cartanLiftInvolutionFun π Ψ ε
  invFun := cartanLiftInvolutionFun π Ψ ε
  left_inv := cartanLiftInvolutionFun_cartanLiftInvolutionFun hΨ hε hπ hεc hx₀ θ hθ
  right_inv := cartanLiftInvolutionFun_cartanLiftInvolutionFun hΨ hε hπ hεc hx₀ θ hθ
  map_mul' g h := by
    have hc := continuous_cartanLiftInvolutionFun (Ψ := Ψ) hπ hεc
    refine congrFun (eq_of_map_eq_of_forall_mem_comap hΨ hε hεc
      (a := fun g ↦ cartanLiftInvolutionFun π Ψ ε (g * h))
      (b := fun g ↦ cartanLiftInvolutionFun π Ψ ε g * cartanLiftInvolutionFun π Ψ ε h)
      (hc.comp (continuous_id.mul continuous_const)) (hc.mul continuous_const) (fun g ↦ ?_)
      (fun k hk ↦ ?_)) g
    · simp only [map_mul, map_cartanLiftInvolutionFun hΨ hε θ hθ]
    · simp only [cartanLiftInvolutionFun_mul_of_mem_comap hΨ hε hk,
        cartanLiftInvolutionFun_of_mem_comap hΨ hε hx₀ hk]

/-- The lifted Cartan involution sends {lean}`g` to
$`g \cdot \varepsilon(X)^{-1} \cdot \varepsilon(X)^{-1}`, for $`X` the {lean}`P`-coordinate of
{lean}`π g`. -/
theorem cartanLiftInvolution_apply (g : G) :
    cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ g =
      g * (ε (Ψ.symm (π g)).2)⁻¹ * (ε (Ψ.symm (π g)).2)⁻¹ :=
  (rfl)

/-- The lifted Cartan involution sends {lean}`k * ε X` to {lean}`k * (ε X)⁻¹`, for {lean}`k` over
{lean}`K`. -/
@[simp]
theorem cartanLiftInvolution_mul_cartanLift (k : K.comap π) (X : P) :
    cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ (k * ε X) = k * (ε X)⁻¹ := by
  rw [cartanLiftInvolution_apply, symm_map_mul_cartanLift hΨ hε, mul_inv_cancel_right]

/-- The lifted Cartan involution sends {lean}`ε X` to {lean}`(ε X)⁻¹`. -/
@[simp]
theorem cartanLiftInvolution_cartanLift (X : P) :
    cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ (ε X) = (ε X)⁻¹ := by
  simpa using cartanLiftInvolution_mul_cartanLift hΨ hε hπ hεc hx₀ θ hθ 1 X

/-- The lifted Cartan involution is its own inverse. -/
@[simp]
theorem cartanLiftInvolution_symm :
    (cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ).symm =
      cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ :=
  (rfl)

/-- The lifted Cartan involution lifts $`\theta_H`. -/
@[simp]
theorem map_cartanLiftInvolution (g : G) :
    π (cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ g) = θ (π g) :=
  map_cartanLiftInvolutionFun hΨ hε θ hθ g

/-- The lifted Cartan involution fixes the whole preimage $`\pi^{-1}(K)` pointwise, including the
kernel of {lean}`π`. -/
theorem cartanLiftInvolution_of_mem_comap {k : G} (hk : k ∈ K.comap π) :
    cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ k = k :=
  cartanLiftInvolutionFun_of_mem_comap hΨ hε hx₀ hk

/-- The lifted Cartan involution is continuous. -/
theorem continuous_cartanLiftInvolution :
    Continuous (cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ) :=
  continuous_cartanLiftInvolutionFun hπ hεc

/-- *Uniqueness of the lifted Cartan involution.* A continuous map $`G \to G` which lifts
$`\theta_H` and fixes $`\pi^{-1}(K)` pointwise is {name}`TauCeti.cartanLiftInvolution`; no
multiplicativity is needed. -/
theorem eq_cartanLiftInvolution {θ' : G → G} (hθ'c : Continuous θ')
    (hθ'π : ∀ g, π (θ' g) = θ (π g)) (hθ'K : ∀ k ∈ K.comap π, θ' k = k) :
    θ' = cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ :=
  eq_of_map_eq_of_forall_mem_comap hΨ hε hεc hθ'c
    (continuous_cartanLiftInvolution hΨ hε hπ hεc hx₀ θ hθ)
    (fun g ↦ by rw [hθ'π, map_cartanLiftInvolution])
    (fun k hk ↦ by rw [hθ'K k hk, cartanLiftInvolution_of_mem_comap hΨ hε hπ hεc hx₀ θ hθ hk])

/-- The lifted Cartan involution is involutive. -/
@[simp]
theorem cartanLiftInvolution_cartanLiftInvolution (g : G) :
    cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ
      (cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ g) = g :=
  cartanLiftInvolutionFun_cartanLiftInvolutionFun hΨ hε hπ hεc hx₀ θ hθ g

/-- If the fixed points of $`\theta_H` are exactly {lean}`K`, then those of the lifted Cartan
involution are exactly $`\pi^{-1}(K)`. -/
theorem cartanLiftInvolution_eq_self_iff (hfix : ∀ h, θ h = h → h ∈ K) (g : G) :
    cartanLiftInvolution π Ψ ε hΨ hε hπ hεc hx₀ θ hθ g = g ↔ g ∈ K.comap π := by
  refine ⟨fun h ↦ hfix _ ?_, cartanLiftInvolution_of_mem_comap hΨ hε hπ hεc hx₀ θ hθ⟩
  rw [← map_cartanLiftInvolution hΨ hε hπ hεc hx₀ θ hθ, h]

end Involution

end TauCeti
