/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Quotient
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Rank
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Surjective
import TauCeti.Topology.Algebra.Group.Profinite.ProP.FiniteGeneration
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous automorphisms of a free pro-$`p` group of finite rank

Let $`F` be a topological group with a topological isomorphism
$`e : F \simeq_{t*} \operatorname{freeProP}(p, X)` to the free pro-$`p` group on a finite type $`X`,
so that $`x(i) := e^{-1}(\operatorname{freeProP.of}(i))` is a basis of $`F`. A continuous
automorphism of $`F` is prescribed by its values on the basis, and any family of values that
topologically generates $`F` is attained: the endomorphism $`x i \mapsto y i` given by the
universal property is surjective, hence bijective by
the Hopf property of topologically finitely generated profinite groups.

The main source of such families is the following: if each $`y(i)` is a conjugate of the $`p`-adic
power of $`x(i)` by a unit $`u(i)`, then the $`y(i)` generate by Burnside's basis theorem, since
modulo the Frattini subgroup conjugation is trivial and $`x i^u i` generates the same closed
subgroup as $`x(i)`. So for every family of units $`u(i)` and every choice of conjugators $`c(i)`
there is a continuous automorphism with $`x(i) \mapsto c(i)^{-1} \cdot x(i)^{u(i)} \cdot c(i)`. This
is the automorphism criterion by which endomorphisms of a free pro-$`p` group given on a basis by
conjugated unit powers, such as the automorphisms of free pro-$`p` groups preserving the peripheral
conjugacy classes up to a common exponent, are shown to be automorphisms.

Burnside's basis theorem also shows that every abstract automorphism $`\sigma` of the Frattini
quotient {forward_lean (ns := TauCeti.freeProP)}`freeProP p X ⧸ proPFrattini p (freeProP p X)` comes
from a continuous automorphism: lifts of the images under $`\sigma` of the classes of the generators
{forward_lean (ns := TauCeti.freeProP)}`of i` generate the free group, so the automorphism sending
each {forward_lean (ns := TauCeti.freeProP)}`of i` to such a lift induces $`\sigma`. Hence the map
{forward_lean (ns := TauCeti.freeProP)}`ContinuousAut (freeProP p X) →* MulAut (freeProP p X ⧸ proPFrattini p _)`
is surjective. Its target is the automorphism group of the $`\mathbb{F}_p`-vector space with basis
the classes of the generators ({name}`TauCeti.freeProP.frattiniQuotientBasis`), that is
$`\operatorname{GL}_n(\mathbb{F}_p)` for {forward_lean}`X = Fin n`.

## Main definitions

* {forward}`TauCeti.freeProP.finSuccExtend`: the automorphism of the free pro-$`p` group on
  {forward_lean}`Fin (n + 1)` fixing the first generator and acting on the others through a given
  automorphism of the free pro-$`p` group on {forward_lean}`Fin n`.

## Main results

* {forward}`TauCeti.freeProP.finSuccExtend_map_succ`: the extension along {name}`Fin.succ`
  intertwines {forward_lean (ns := TauCeti.freeProP)}`freeProP.map Fin.succ` with the given
  automorphism; {forward}`TauCeti.freeProP.finSuccExtend_refl`,
  {forward}`TauCeti.freeProP.finSuccExtend_trans` and {forward}`TauCeti.freeProP.finSuccExtend_symm`
  say that it is compatible with the identity, composition and inversion.
* {forward}`TauCeti.freeProP.exists_continuousAut_of_topologicallyGenerates`: every topological
  generating family of $`F` indexed by $`X` is the image of the basis under a continuous
  automorphism.
* {forward}`TauCeti.freeProP.mapQuotient_proPFrattini_surjective`: every automorphism of the
  Frattini quotient of the free pro-$`p` group of finite rank is induced by a continuous
  automorphism.
* {forward}`TauCeti.IsProP.exists_continuousAut_apply_eq_conj_padicPow`: for every family of units
  $`u` and every family of conjugators $`c`, some continuous automorphism of $`F` sends $`x(i)` to
  $`c(i)^{-1} \cdot x(i)^{u(i)} \cdot c(i)`.
* {forward}`TauCeti.IsProP.exists_continuousAut_apply_eq_conj_padicPow_const`: the special case of a
  common unit $`u`, sending $`x(i)` to $`c(i)^{-1} \cdot x(i)^{u} \cdot c(i)`.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Proposition 2.5.2 (the Hopf property),
  Proposition 2.8.7 (Burnside's basis theorem) and §4.5 (automorphisms of free pro-$`p` groups).
-/

public section

namespace TauCeti

universe u v

variable {p : ℕ} {X : Type u}

namespace freeProP

section FinSucc

variable {n : ℕ}

/-- The continuous endomorphism of {lean}`freeProP p (Fin (n + 1))` fixing the first generator and
acting on the others through {lean}`e` intertwines {lean}`map Fin.succ` with {lean}`e`: both
composites agree on the generators. -/
private theorem lift_cons_comp_map_succ (e : freeProP p (Fin n) →ₜ* freeProP p (Fin n)) :
    (lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e (of j)))).comp
      (map (Fin.succ : Fin n → Fin (n + 1))) = (map Fin.succ).comp e :=
  hom_ext fun j ↦ by simp

/-- The two continuous endomorphisms of {lean}`freeProP p (Fin (n + 1))` fixing the first generator
and acting on the others through {lean}`e₁`, resp. {lean}`e₂`, compose to the one acting through
$`e_1 \circ e_2`. -/
private theorem lift_cons_comp_lift_cons (e₁ e₂ : freeProP p (Fin n) →ₜ* freeProP p (Fin n)) :
    (lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e₁ (of j)))).comp
        (lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e₂ (of j)))) =
      lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e₁ (e₂ (of j)))) := by
  refine hom_ext fun i ↦ Fin.cases (by simp) (fun j ↦ ?_) i
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, lift_of, Fin.cons_succ]
  have h := DFunLike.congr_fun (lift_cons_comp_map_succ e₁) (e₂ (of j))
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply] at h
  exact h

/-- The continuous endomorphism of {lean}`freeProP p (Fin (n + 1))` fixing the first generator and
acting on the others through the identity is the identity. -/
private theorem lift_cons_id :
    lift (isProP_freeProP p _) (Fin.cons (of 0) fun j : Fin n ↦ map Fin.succ (of j)) =
      ContinuousMonoidHom.id (freeProP p (Fin (n + 1))) :=
  hom_ext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i

/-- *Extension of an automorphism along {name}`Fin.succ`.* For a continuous automorphism {lean}`e`
of the free pro-{lean}`p` group on {lean}`Fin n`, the continuous automorphism of the free
pro-{lean}`p` group on {lean}`Fin (n + 1)` fixing the first generator $`x_0` and acting on the
remaining generators $`x_{j+1}`, $`j : \operatorname{Fin}(n)`, through {lean}`e`, read in
{lean}`freeProP p (Fin (n + 1))` along {lean}`freeProP.map Fin.succ`
({forward}`TauCeti.freeProP.finSuccExtend_map_succ`). Its inverse is the extension of
{lean}`e.symm`. -/
noncomputable def finSuccExtend (e : freeProP p (Fin n) ≃ₜ* freeProP p (Fin n)) :
    freeProP p (Fin (n + 1)) ≃ₜ* freeProP p (Fin (n + 1)) where
  toFun := lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e (of j)))
  invFun := lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e.symm (of j)))
  left_inv y := by
    have h := lift_cons_comp_lift_cons (p := p) e.symm.toContinuousMonoidHom
      e.toContinuousMonoidHom
    simp only [ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.symm_apply_apply,
      lift_cons_id] at h
    simpa using DFunLike.congr_fun h y
  right_inv y := by
    have h := lift_cons_comp_lift_cons (p := p) e.toContinuousMonoidHom
      e.symm.toContinuousMonoidHom
    simp only [ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.apply_symm_apply,
      lift_cons_id] at h
    simpa using DFunLike.congr_fun h y
  map_mul' := map_mul _
  continuous_toFun := (lift _ _).continuous
  continuous_invFun := (lift _ _).continuous

variable (e : freeProP p (Fin n) ≃ₜ* freeProP p (Fin n))

/-- The extension of {lean}`e` along {name}`Fin.succ` is the lift of the family fixing the first
generator and reading {lean}`e` on the others. -/
private theorem coe_finSuccExtend :
    ⇑(finSuccExtend e) =
      ⇑(lift (isProP_freeProP p _) (Fin.cons (of 0) fun j ↦ map Fin.succ (e (of j)))) :=
  rfl

/-- The extension of {lean}`e` along {name}`Fin.succ` fixes the first generator. -/
@[simp]
theorem finSuccExtend_of_zero : finSuccExtend e (of 0) = of 0 := by
  rw [coe_finSuccExtend, lift_of, Fin.cons_zero]

/-- The extension of {lean}`e` along {name}`Fin.succ` acts on the generator at {lean}`j.succ`
through {lean}`e`. -/
@[simp]
theorem finSuccExtend_of_succ (j : Fin n) :
    finSuccExtend e (of j.succ) = map Fin.succ (e (of j)) := by
  rw [coe_finSuccExtend, lift_of, Fin.cons_succ]

/-- The extension of {lean}`e` along {name}`Fin.succ` intertwines {lean}`freeProP.map Fin.succ` with
{lean}`e`. -/
@[simp]
theorem finSuccExtend_map_succ (y : freeProP p (Fin n)) :
    finSuccExtend e (map (Fin.succ : Fin n → Fin (n + 1)) y) = map Fin.succ (e y) := by
  rw [coe_finSuccExtend]
  exact DFunLike.congr_fun (lift_cons_comp_map_succ e.toContinuousMonoidHom)
    y

/-- The inverse of the extension of {lean}`e` along {name}`Fin.succ` is the extension of
{lean}`e.symm`. -/
@[simp]
theorem finSuccExtend_symm : (finSuccExtend e).symm = finSuccExtend e.symm :=
  ContinuousMulEquiv.ext fun _ ↦ rfl

/-- The extension of the identity along {name}`Fin.succ` is the identity. -/
@[simp]
theorem finSuccExtend_refl :
    finSuccExtend (ContinuousMulEquiv.refl (freeProP p (Fin n))) = ContinuousMulEquiv.refl _ :=
  ContinuousMulEquiv.ext fun y ↦ by
    rw [coe_finSuccExtend]
    exact DFunLike.congr_fun (lift_cons_id (p := p) (n := n)) y

/-- Extension along {name}`Fin.succ` is compatible with composition. -/
@[simp]
theorem finSuccExtend_trans (e₁ e₂ : freeProP p (Fin n) ≃ₜ* freeProP p (Fin n)) :
    finSuccExtend (e₁.trans e₂) = (finSuccExtend e₁).trans (finSuccExtend e₂) :=
  ContinuousMulEquiv.ext fun y ↦ by
    rw [ContinuousMulEquiv.trans_apply, coe_finSuccExtend, coe_finSuccExtend, coe_finSuccExtend]
    exact (DFunLike.congr_fun (lift_cons_comp_lift_cons
      e₂.toContinuousMonoidHom
      e₁.toContinuousMonoidHom) y).symm

/-- The extension of {lean}`e` along {name}`Fin.succ` fixes the first $`\mathbb{N}`-indexed
generator. -/
theorem finSuccExtend_freeProPGen_zero :
    finSuccExtend e (freeProPGen p (n + 1) 0) = freeProPGen p (n + 1) 0 := by
  rw [freeProPGen_of_lt p n.succ_pos, Fin.zero_eta, finSuccExtend_of_zero]

end FinSucc

variable [Finite X]

/-- *Generating families are images of the basis under automorphisms.* If {lean}`F` is a free
pro-{lean}`p` group on the finite type {lean}`X`, with basis
$`x(i) := e^{-1}(\operatorname{of}(i))`, then every family $`y : X \to F` that topologically
generates {lean}`F` is the image of the basis under a continuous automorphism of {lean}`F`. -/
theorem exists_continuousAut_of_topologicallyGenerates {F : Type v} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (e : F ≃ₜ* freeProP p X) {y : X → F}
    (hy : (Subgroup.closure (Set.range y)).topologicalClosure = ⊤) :
    ∃ φ : ContinuousAut F, ∀ i, φ (e.symm (of i)) = y i := by
  have hey : (Subgroup.closure (Set.range (e ∘ y))).topologicalClosure = ⊤ := by
    rw [Set.range_comp]
    exact topologicalClosure_closure_image_eq_top hy (f := (e : F →* freeProP p X))
      e.continuous e.surjective.denseRange
  refine ⟨e.trans ((continuousMulEquivOfTopologicallyGenerates (e ∘ y) hey).trans e.symm),
    fun i ↦ ?_⟩
  simp

/-- *Automorphisms of the Frattini quotient of a free pro-{lean}`p` group lift.* For a prime
{lean}`p` and a finite type {lean}`X`, every abstract automorphism $`\sigma` of the Frattini
quotient {lean}`freeProP p X ⧸ proPFrattini p (freeProP p X)` is induced by a continuous
automorphism of the free pro-{lean}`p` group, namely one sending each generator {forward_lean}`of i`
to a lift of $`\sigma` applied to its class. -/
theorem mapQuotient_proPFrattini_surjective [Fact p.Prime] :
    Function.Surjective
      (ContinuousAut.mapQuotient (isTopCharacteristic_proPFrattini (G := freeProP p X) p)) := by
  intro σ
  let Φ := proPFrattini p (freeProP p X)
  have : DiscreteTopology (freeProP p X ⧸ Φ) := QuotientGroup.discreteTopology
    ((isTopologicallyFinitelyGenerated_freeProP p X).isOpen_proPFrattini p)
  -- Lift the images under `σ` of the classes of the generators.
  choose y hy using fun i ↦ QuotientGroup.mk_surjective (σ (QuotientGroup.mk (s := Φ) (of i)))
  -- In the discrete Frattini quotient, the classes of the generators generate abstractly.
  have hx : Subgroup.closure (QuotientGroup.mk' Φ '' Set.range of) = ⊤ := by
    refine top_unique ?_
    rw [← (topologicallyGenerates_iff_frattiniQuotient (isProP_freeProP p X) _).mp
      (topologicalClosure_closure_range_of_eq_top p X)]
    exact Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_discrete _)
  -- So do their images under `σ`, the classes of the `y i`, and by Burnside's basis theorem the
  -- `y i` generate the free pro-`p` group topologically.
  have hy' : (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ := by
    have himage : QuotientGroup.mk' Φ '' Set.range y =
        σ.toMonoidHom '' (QuotientGroup.mk' Φ '' Set.range of) := by
      simp only [← Set.range_comp]
      congr 1
      funext i
      simp [hy]
    rw [topologicallyGenerates_iff_frattiniQuotient (isProP_freeProP p X), himage,
      ← MonoidHom.map_closure, hx, Subgroup.map_top_of_surjective _ σ.surjective]
    exact top_unique (Subgroup.le_topologicalClosure _)
  refine ⟨continuousMulEquivOfTopologicallyGenerates y hy',
    MulEquiv.toMonoidHom_injective <| MonoidHom.eq_of_eqOn_dense hx ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simp [hy]

end freeProP

namespace IsProP

variable [Fact p.Prime] [Finite X]

/-- *The automorphism criterion for conjugated unit powers.* If {lean}`F` is a free pro-{lean}`p`
group on the finite type {lean}`X`, with basis
$`x(i) := e^{-1}(\operatorname{freeProP.of}(i))`, then for every family of units
$`u : X \to \mathbb{Z}_p^x` and every family of conjugators $`c : X \to F` there is a continuous
automorphism of {lean}`F` sending each $`x(i)` to
$`c(i)^{-1} \cdot x(i)^{u(i)} \cdot c(i)`. -/
theorem exists_continuousAut_apply_eq_conj_padicPow {F : Type v} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] (hF : IsProP p F)
    (e : F ≃ₜ* freeProP p X) (u : X → ℤ_[p]ˣ) (c : X → F) :
    ∃ φ : ContinuousAut F, ∀ i,
      φ (e.symm (freeProP.of i)) = (c i)⁻¹ * hF.padicPow (e.symm (freeProP.of i)) (u i) * c i := by
  -- The basis generates `F`, being the image of the generators of `freeProP p X` under `e.symm`.
  have hx := topologicalClosure_closure_image_eq_top
    (freeProP.topologicalClosure_closure_range_of_eq_top p X)
    (f := (e.symm : freeProP p X →* F)) e.symm.continuous e.symm.surjective.denseRange
  rw [← Set.range_comp] at hx
  -- `hx` is stated for `⇑(e.symm : freeProP p X →* F) ∘ freeProP.of`, which is the basis by
  -- unfolding the coercion; `x` is given explicitly to keep the conclusion in basis form.
  exact freeProP.exists_continuousAut_of_topologicallyGenerates e <|
    hF.topologicalClosure_closure_range_eq_top_of_isConj_padicPow
      (x := fun i ↦ e.symm (freeProP.of i)) hx u fun i ↦
      isConj_iff.mpr ⟨(c i)⁻¹, by rw [inv_inv]⟩

/-- *The automorphism criterion for conjugated powers with a common unit.* The special case of
{name}`exists_continuousAut_apply_eq_conj_padicPow` in which every basis element $`x(i)` is raised
to the same unit {lean}`u` of $`\mathbb{Z}_p`: some continuous automorphism of {lean}`F` sends each
$`x(i)` to $`c(i)^{-1} \cdot x(i)^{u} \cdot c(i)`. -/
theorem exists_continuousAut_apply_eq_conj_padicPow_const {F : Type v} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
    (hF : IsProP p F) (e : F ≃ₜ* freeProP p X) (u : ℤ_[p]ˣ) (c : X → F) :
    ∃ φ : ContinuousAut F, ∀ i,
      φ (e.symm (freeProP.of i)) = (c i)⁻¹ * hF.padicPow (e.symm (freeProP.of i)) u * c i :=
  hF.exists_continuousAut_apply_eq_conj_padicPow e (fun _ ↦ u) c

end IsProP

end TauCeti
