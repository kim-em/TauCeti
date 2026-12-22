/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import TauCeti.Algebra.Homology.SquareZero
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Short exact sequences of differential groups: exactness on homology and the five lemma

A short exact sequence of differential groups $`0 \to M_1 --u-\to M --p-\to P \to 0` consists of
abelian groups with endomorphisms $`d_1`, $`d` and $`\operatorname{dP}`, where $`d` squares to zero,
$`u` is injective, $`p` is surjective, the kernel of $`p` is the image of $`u`, and $`u` and $`p`
intertwine the differentials ({forward}`AddMonoidHom.IsShortExactDifferential`). Given a second such
sequence $`0 \to N_1 --v-\to N --q-\to Q \to 0`, functions $`f_1 : M_1 \to N_1` and $`g : P \to Q`,
and an additive map $`f` from $`M` to $`N` with $`f \circ u = v \circ f_1` and
$`g \circ p = q \circ f` form a morphism of short exact sequences. Their additivity follows from the
compatibility equations, injectivity of $`v`, and surjectivity of $`p`. The five lemma for the long
exact homology sequences $`H(M_1) --u-\to H(M) --p-\to H(P) --\delta-\to H(M_1) --u-\to H(M)` and
its analogue for $`N` transfers surjectivity and injectivity on homology from $`f_1` and $`f` to
$`g`.

The statements below give the conclusion in its elementwise form, as for
{name}`LinearMap.homologyMap_surjective_iff` and {name}`LinearMap.homologyMap_injective_iff`: every
cycle of $`\operatorname{eQ}` differs from the image of a cycle of $`\operatorname{dP}` by a
boundary, and a cycle of $`\operatorname{dP}` whose image is a boundary is itself a boundary.

The long exact homology sequence is exact at $`H(M)`: for semilinear chain maps $`u` and $`p`, the
maps they induce on homology {name}`LinearMap.homology` are exact there
({forward}`LinearMap.exact_homologyMap_of_isShortExactDifferential`). A cycle $`z` of $`d` with
$`p(z)` a boundary $`\operatorname{dP}(p(m))` differs from $`d(m)` by $`u(a)`, and $`a` is a cycle
since $`u` is injective.

In an abelian category the five lemma is
{name (scope := "Mathlib.Algebra.Homology.HomologySequenceLemmas")}`HomologicalComplex.HomologySequence.quasiIso_τ₃`.
As in {module -checked}`Mathlib.Algebra.FiveLemma`, it is reproved here for unbundled maps, by a
direct chase on chains that never constructs the connecting homomorphisms. Only additivity is used,
so the maps may be semilinear over different coefficient rings and the groups need not be complexes
in one category of modules. This is the situation of the stabilization maps of grid homology, where
$`u` and $`v` are multiplication by a polynomial variable and $`p` and $`q` set that variable to
zero.

## Main definitions

* {forward}`AddMonoidHom.IsShortExactDifferential`: $`0 \to M_1 --u-\to M --p-\to P \to 0` is a
  short exact sequence of differential groups.

## Main results

* {forward}`AddMonoidHom.exists_mem_ker_sub_mem_range_of_exact`: if $`f_1` is surjective on homology
  and $`f` is bijective on homology, then $`g` is surjective on homology.
* {forward}`AddMonoidHom.mem_range_of_map_mem_range_of_exact`: if $`f_1` is bijective on homology
  and $`f` is injective on homology, then $`g` is injective on homology.
* {forward}`LinearMap.exact_homologyMap_of_isShortExactDifferential`: the maps induced on homology
  by a short exact sequence are exact at the homology of the middle term.
-/

public section

namespace AddMonoidHom

variable {M₁ M P N₁ N Q : Type*} [AddCommGroup M₁] [AddCommGroup M] [AddCommGroup P]
  [AddCommGroup N₁] [AddCommGroup N] [AddCommGroup Q]

/-- $`0 \to M_1 --u-\to M --p-\to P \to 0` is a short exact sequence of differential groups with
differentials {lean}`d₁`, {lean}`d` and {lean}`dP`: the middle differential {lean}`d` squares to
zero, {lean}`u` is injective, {lean}`p` is surjective with kernel the image of {lean}`u`, and
{lean}`u` and {lean}`p` commute with the differentials. -/
structure IsShortExactDifferential (u : M₁ →+ M) (p : M →+ P) (d₁ : M₁ →+ M₁) (d : M →+ M)
    (dP : P →+ P) : Prop where
  /-- The middle differential squares to zero. -/
  square_zero : ∀ m, d (d m) = 0
  /-- The left map is injective. -/
  injective : Function.Injective u
  /-- The kernel of the right map is the image of the left map. -/
  exact : Function.Exact u p
  /-- The right map is surjective. -/
  surjective : Function.Surjective p
  /-- The left map is a chain map. -/
  comm_left : ∀ m, d (u m) = u (d₁ m)
  /-- The right map is a chain map. -/
  comm_right : ∀ m, p (d m) = dP (p m)

variable {d₁ : M₁ →+ M₁} {d : M →+ M} {dP : P →+ P} {e₁ : N₁ →+ N₁} {e : N →+ N} {eQ : Q →+ Q}
  {u : M₁ →+ M} {p : M →+ P} {v : N₁ →+ N} {q : N →+ Q} {f₁ : M₁ → N₁} {f : M →+ N}

/-- *Five lemma, surjectivity on homology.* In a morphism $`(f_1, f, g)` of short exact sequences
$`0 \to M_1 --u-\to M --p-\to P \to 0` and $`0 \to N_1 --v-\to N --q-\to Q \to 0` of differential
groups, suppose that every cycle of {lean}`e₁` differs from the image under {lean}`f₁` of a cycle of
{lean}`d₁` by a boundary, that every cycle of {lean}`e` differs from the image under {lean}`f` of a
cycle of {lean}`d` by a boundary, and that a cycle of {lean}`d` whose image under {lean}`f` is a
boundary is a boundary. Then every cycle of {lean}`eQ` differs from the image under {lean}`g` of a
cycle of {lean}`dP` by a boundary. -/
theorem exists_mem_ker_sub_mem_range_of_exact (g : P → Q)
    (hM : u.IsShortExactDifferential p d₁ d dP) (hN : v.IsShortExactDifferential q e₁ e eQ)
    (hfd : ∀ m, f (d m) = e (f m)) (hfu : ∀ m, f (u m) = v (f₁ m))
    (hgp : ∀ m, g (p m) = q (f m))
    (hsurj₁ : ∀ n ∈ e₁.ker, ∃ m ∈ d₁.ker, n - f₁ m ∈ e₁.range)
    (hsurj : ∀ n ∈ e.ker, ∃ m ∈ d.ker, n - f m ∈ e.range)
    (hinj : ∀ m ∈ d.ker, f m ∈ e.range → m ∈ d.range) {y : Q} (hy : y ∈ eQ.ker) :
    ∃ x ∈ dP.ker, y - g x ∈ eQ.range := by
  obtain ⟨c, rfl⟩ := hN.surjective y
  -- The boundary of a lift `c` of `y` is `v w` for a cycle `w` of `e₁`.
  obtain ⟨w, hw⟩ := (hN.exact (e c)).mp (by rw [hN.comm_right, mem_ker.mp hy])
  have hwe : w ∈ e₁.ker := mem_ker.mpr <| hN.injective <| by
    rw [map_zero, ← hN.comm_left, hw, hN.square_zero]
  obtain ⟨w', hw'd, hww'⟩ := hsurj₁ w hwe
  obtain ⟨b, hb⟩ := mem_range.mp hww'
  -- The cycle `u w'` maps to the boundary of `c - v b`, so it is a boundary `d c'`.
  have hu : u w' ∈ d.ker := mem_ker.mpr <| by rw [hM.comm_left, mem_ker.mp hw'd, map_zero]
  obtain ⟨c', hc'⟩ := mem_range.mp <| hinj (u w') hu <| mem_range.mpr
    ⟨c - v b, by rw [map_sub, hN.comm_left, hb, map_sub, hw, hfu, sub_sub_cancel]⟩
  -- Then `f c' - c + v b` is a cycle of `e`, and `p (c' - y')` is the required cycle of `dP`.
  have hcycle : f c' - c + v b ∈ e.ker := mem_ker.mpr <| by
    rw [map_add, map_sub, ← hfd, hc', hfu, hN.comm_left, hb, ← hw, map_sub]
    abel
  obtain ⟨y', hy'd, hyy'⟩ := hsurj _ hcycle
  obtain ⟨k, hk⟩ := mem_range.mp hyy'
  refine ⟨p (c' - y'), mem_ker.mpr ?_, mem_range.mpr ⟨-q k, ?_⟩⟩
  · rw [← hM.comm_right, map_sub, hc', mem_ker.mp hy'd, sub_zero, hM.exact.apply_apply_eq_zero]
  · rw [hgp]
    simp only [map_neg, ← hN.comm_right, hk, map_sub, map_add, hN.exact.apply_apply_eq_zero]
    abel

/-- *Five lemma, injectivity on homology.* In a morphism $`(f_1, f, g)` of short exact sequences
$`0 \to M_1 --u-\to M --p-\to P \to 0` and $`0 \to N_1 --v-\to N --q-\to Q \to 0` of differential
groups, suppose that every cycle of {lean}`e₁` differs from the image under {lean}`f₁` of a cycle of
{lean}`d₁` by a boundary, and that a cycle of {lean}`d₁` or of {lean}`d` whose image under
{lean}`f₁` or {lean}`f` is a boundary is a boundary. Then a cycle of {lean}`dP` whose image under
{lean}`g` is a boundary is a boundary. -/
theorem mem_range_of_map_mem_range_of_exact (g : P → Q)
    (hM : u.IsShortExactDifferential p d₁ d dP) (hN : v.IsShortExactDifferential q e₁ e eQ)
    (hfd : ∀ m, f (d m) = e (f m))
    (hfu : ∀ m, f (u m) = v (f₁ m)) (hgp : ∀ m, g (p m) = q (f m))
    (hsurj₁ : ∀ n ∈ e₁.ker, ∃ m ∈ d₁.ker, n - f₁ m ∈ e₁.range)
    (hinj₁ : ∀ m ∈ d₁.ker, f₁ m ∈ e₁.range → m ∈ d₁.range)
    (hinj : ∀ m ∈ d.ker, f m ∈ e.range → m ∈ d.range) {x : P} (hx : x ∈ dP.ker)
    (hgx : g x ∈ eQ.range) : x ∈ dP.range := by
  have hf₁d : ∀ m, f₁ (d₁ m) = e₁ (f₁ m) := fun m => hN.injective <| by
    rw [← hfu, ← hM.comm_left, hfd, hfu, hN.comm_left]
  obtain ⟨c, rfl⟩ := hM.surjective x
  -- The boundary of a lift `c` of `x` is `u w` for a cycle `w` of `d₁`.
  obtain ⟨w, hw⟩ := (hM.exact (d c)).mp (by rw [hM.comm_right, mem_ker.mp hx])
  have hwd : w ∈ d₁.ker := mem_ker.mpr <| hM.injective <| by
    rw [map_zero, ← hM.comm_left, hw, hM.square_zero]
  obtain ⟨b, hb⟩ := mem_range.mp hgx
  obtain ⟨b, rfl⟩ := hN.surjective b
  -- Lifting `g x = eQ (q b)` shows `f c = e b + v a`, where `e₁ a = f₁ w`.
  obtain ⟨a, ha⟩ := (hN.exact (f c - e b)).mp (by rw [map_sub, hN.comm_right, hb, hgp, sub_self])
  have hea : e₁ a = f₁ w := hN.injective <| by
    rw [← hN.comm_left, ha, map_sub, ← hfd, ← hw, hfu, hN.square_zero, sub_zero]
  -- So `f₁ w` is a boundary, hence `w = d₁ a'` and `a - f₁ a'` is a cycle of `e₁`.
  obtain ⟨a', ha'⟩ := mem_range.mp <| hinj₁ w hwd <| mem_range.mpr ⟨a, hea⟩
  have hcycle : a - f₁ a' ∈ e₁.ker := mem_ker.mpr <| by
    rw [map_sub, hea, ← hf₁d, ha', sub_self]
  -- Correcting `c - u a'` by `u h` for a cycle `h` makes its image a boundary.
  obtain ⟨h, hhd, hah⟩ := hsurj₁ _ hcycle
  obtain ⟨k, hk⟩ := mem_range.mp hah
  obtain ⟨m, hm⟩ := mem_range.mp <| hinj (c - u a' - u h)
    (mem_ker.mpr <| by rw [map_sub, map_sub, hM.comm_left, hM.comm_left, ha', hw,
      mem_ker.mp hhd, map_zero, sub_self, sub_zero])
    (mem_range.mpr ⟨b + v k, by
      simp only [map_add, map_sub, hN.comm_left, hk, hfu, ha]
      abel⟩)
  refine mem_range.mpr ⟨p m, ?_⟩
  rw [← hM.comm_right, hm, map_sub, map_sub, hM.exact.apply_apply_eq_zero,
    hM.exact.apply_apply_eq_zero, sub_zero, sub_zero]

end AddMonoidHom

namespace LinearMap

variable {S T U M₁ M P : Type*} [Ring S] [Ring T] [Ring U] [AddCommGroup M₁] [AddCommGroup M]
  [AddCommGroup P] [Module S M₁] [Module T M] [Module U P] {σ : S →+* T} {τ : T →+* U}
  {d₁ : M₁ →ₗ[S] M₁} {d : M →ₗ[T] M} {dP : P →ₗ[U] P}

/-- *Exactness of the long exact homology sequence at the middle term.* For a short exact sequence
$`0 \to M_1 --u-\to M --p-\to P \to 0` of differential modules, with semilinear chain maps {lean}`u`
and {lean}`p`, the maps induced on homology are exact at $`H(M)`: a class of {lean}`M` dies in
$`H(P)` exactly when it comes from a class of {lean}`M₁`. -/
theorem exact_homologyMap_of_isShortExactDifferential (u : M₁ →ₛₗ[σ] M) (p : M →ₛₗ[τ] P)
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd : d ∘ₗ d = 0) (hdP : dP ∘ₗ dP = 0) (hu : u ∘ₛₗ d₁ = d ∘ₛₗ u)
    (hp : p ∘ₛₗ d = dP ∘ₛₗ p)
    (h : u.toAddMonoidHom.IsShortExactDifferential p.toAddMonoidHom d₁.toAddMonoidHom
      d.toAddMonoidHom dP.toAddMonoidHom) :
    Function.Exact (homologyMap u hd₁ hd hu) (homologyMap p hd hdP hp) := by
  have hcu (a : M₁) : d (u a) = u (d₁ a) := congr($hu a).symm
  have hcp (m : M) : p (d m) = dP (p m) := congr($hp m)
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero, mem_boundariesInKer]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨m, rfl⟩ := h.surjective w
    simp only [toAddMonoidHom_coe] at hw
    -- `z - d m` lies in the kernel of `p`, so it is `u a` for some `a`.
    obtain ⟨a, ha⟩ := (h.exact ((z : M) - d m)).mp <| by
      simp [hcp, hw]
    simp only [toAddMonoidHom_coe] at ha
    -- `a` is a cycle, since `u (d₁ a) = d (z - d m) = 0` and `u` is injective.
    have had : a ∈ ker d₁ := mem_ker.mpr <| h.injective <| by
      have hdd : d (d m) = 0 := congr($hd m)
      simp [← hcu, ha, mem_ker.mp z.property, hdd]
    refine ⟨Submodule.Quotient.mk ⟨a, had⟩, ?_⟩
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer]
    exact ⟨-m, by simp [ha]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer] at hc
    obtain ⟨m, hm⟩ := hc
    have hpu : p (u a) = 0 := h.exact.apply_apply_eq_zero a
    refine ⟨-p m, ?_⟩
    simp [← hcp, hm, hpu]

end LinearMap
