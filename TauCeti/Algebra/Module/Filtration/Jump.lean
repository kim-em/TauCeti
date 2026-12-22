/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Directed
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# The jump of a vector in a decreasing filtration

Let $`F : \mathbb{Z} \to \operatorname{Submodule}(R, M)` be a decreasing filtration,
$`F (i + 1) \le F i`. A vector $`v` *has jump $`d`* for $`F` ({forward}`TauCeti.HasFiltrationJump`
$`F`, $`v`, $`d`) when $`v \in F d` and $`v \notin F (d + 1)`: $`d` is the last step of the
filtration containing $`v`. The zero vector lies in every step, so it has no jump. If $`F` is
exhaustive ($`\sup_i F(i) = \top`) and separated ($`\inf_i F(i) = \bot`), every nonzero vector has
exactly one jump, the integer {forward}`TauCeti.filtrationJump` $`F`, $`v`.

For the Hodge filtration of a filtered isocrystal, the jump of a nonzero vector is its Hodge
degree. Summing the jumps of the iterates of a vector under a Frobenius map, as a Birkhoff sum,
gives the full-period degree sums of Gleason, Lim and Xu (equations (5.2) and (5.4) of their
§5.1), through which Chen's invariant-line criterion describes crystalline monodromy groups.

The jump behaves like an additive valuation: it is invariant under multiplication by units, and for
an exhaustive and separated decreasing filtration,
$`\min(\operatorname{filtrationJump}(F, v), \operatorname{filtrationJump}(F, w)) \le \operatorname{filtrationJump}(F, v + w)`
when $`v + w \ne 0`, with equality when $`v` and $`w` are nonzero with different jumps.

## Main definitions

* {forward}`TauCeti.HasFiltrationJump` $`F`, $`v`, $`d`: $`v \in F d` and $`v \notin F (d + 1)`.
* {forward}`TauCeti.filtrationJump` $`F`, $`v`: the jump of $`v`, defined as
  $`\sup \{d \mid v \in F(d)\}`. For a decreasing filtration it is the jump of $`v` whenever $`v`
  has one ({forward}`TauCeti.HasFiltrationJump.filtrationJump_eq`); when $`v` has no jump (for
  instance $`v = 0`) it is a junk value.

## Main results

* {forward}`TauCeti.HasFiltrationJump.unique`: for a decreasing filtration, a vector has at most one
  jump.
* {forward}`TauCeti.HasFiltrationJump.mem_iff`: if $`v` has jump $`d`, then
  $`v \in F e \leftrightarrow e \le d`.
* {forward}`TauCeti.exists_hasFiltrationJump`: for an exhaustive and separated decreasing
  filtration, every nonzero vector has a jump; {forward}`TauCeti.hasFiltrationJump_filtrationJump`
  says that it is {forward}`TauCeti.filtrationJump` $`F`, $`v`.
* {forward}`TauCeti.filtrationJump_smul'`, {forward}`TauCeti.filtrationJump_smul`: units and nonzero
  scalars preserve the jump.
* {forward}`TauCeti.min_le_filtrationJump_add` and
  {forward}`TauCeti.filtrationJump_add_eq_min_of_ne`: the ultrametric inequality, with equality for
  distinct jumps.
* {forward}`TauCeti.filtrationJump_comap`: the jump for the pulled-back filtration
  $`d \mapsto f^{-1}(G(d))` ({name}`Submodule.comap` of $`G(d)` along $`f`) is the jump of the image
  ({forward}`TauCeti.filtrationJump_comap_eq_comp` as functions);
  {forward}`TauCeti.HasFiltrationJump.le_of_le_comap`: a filtered map does not decrease jumps.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1, equation (5.2).
-/

public section

namespace TauCeti

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ℤ → Submodule R M} {v w : M} {a b d e : ℤ}

variable (F v d) in
/-- A vector {lean}`v` has jump {lean}`d` for a filtration {lean}`F` when {lean}`v ∈ F d` and
{lean}`v ∉ F (d + 1)`. For a decreasing filtration, {lean}`d` is then the last step of the
filtration containing {lean}`v`. -/
structure HasFiltrationJump : Prop where
  /-- A vector lies in the step of its jump. -/
  mem : v ∈ F d
  /-- A vector does not lie in the step after its jump. -/
  notMem_add_one : v ∉ F (d + 1)

variable (F v) in
/-- The jump of {lean}`v` for the filtration {lean}`F`, defined as {lean}`sSup {d | v ∈ F d}`. If
{lean}`F` is decreasing and {lean}`v` has a jump $`d`, then {lean}`filtrationJump F v` $`= d`
({forward}`TauCeti.HasFiltrationJump.filtrationJump_eq`); every nonzero {lean}`v` has a jump when
{lean}`F` is moreover exhaustive and separated
({forward}`TauCeti.hasFiltrationJump_filtrationJump`). When {lean}`v` has no jump, for instance for
$`v = 0`, the value is a junk value. -/
noncomputable def filtrationJump : ℤ :=
  sSup {d | v ∈ F d}

/-- Unfolds {name}`TauCeti.HasFiltrationJump`. -/
theorem hasFiltrationJump_iff : HasFiltrationJump F v d ↔ v ∈ F d ∧ v ∉ F (d + 1) :=
  ⟨fun h ↦ ⟨h.mem, h.notMem_add_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The zero vector lies in every step of a filtration, so it has no jump. -/
theorem not_hasFiltrationJump_zero : ¬HasFiltrationJump F 0 d :=
  fun h ↦ h.notMem_add_one (zero_mem _)

namespace HasFiltrationJump

/-- A vector with a jump is nonzero. -/
theorem ne_zero (h : HasFiltrationJump F v d) : v ≠ 0 := by
  rintro rfl
  exact not_hasFiltrationJump_zero h

/-- For a decreasing filtration, a vector with jump {lean}`d` lies in the step {lean}`F e` exactly
when $`e \le d`. -/
theorem mem_iff (hF : Antitone F) (h : HasFiltrationJump F v d) : v ∈ F e ↔ e ≤ d := by
  refine ⟨fun he ↦ ?_, fun he ↦ hF he h.mem⟩
  by_contra! hlt
  exact h.notMem_add_one (hF (Int.add_one_le_of_lt hlt) he)

/-- For a decreasing filtration, a vector has at most one jump. -/
theorem unique (hF : Antitone F) (h₁ : HasFiltrationJump F v a) (h₂ : HasFiltrationJump F v b) :
    a = b :=
  le_antisymm ((h₂.mem_iff hF).1 h₁.mem) ((h₁.mem_iff hF).1 h₂.mem)

/-- For a decreasing filtration, if {lean}`v` has jump {lean}`d` then
{lean}`filtrationJump F v = d`. -/
theorem filtrationJump_eq (hF : Antitone F) (h : HasFiltrationJump F v d) :
    filtrationJump F v = d := by
  have : {e | v ∈ F e} = Set.Iic d := Set.ext fun _ ↦ h.mem_iff hF
  rw [filtrationJump, this, csSup_Iic]

end HasFiltrationJump

/-- For a decreasing filtration, a vector lying in {lean}`F a` but not in {lean}`F b` has a jump
$`d` with $`a \le d < b`. -/
theorem exists_hasFiltrationJump_of_mem_of_notMem (hF : Antitone F) (ha : v ∈ F a)
    (hb : v ∉ F b) : ∃ d, a ≤ d ∧ d < b ∧ HasFiltrationJump F v d := by
  have hlt : ∀ e ∈ {e | v ∈ F e}, e < b := fun e he ↦ lt_of_not_ge fun hbe ↦ hb (hF hbe he)
  have hbdd : BddAbove {e | v ∈ F e} := ⟨b, fun e he ↦ (hlt e he).le⟩
  have hmem : sSup {e | v ∈ F e} ∈ {e | v ∈ F e} := Int.csSup_mem ⟨a, ha⟩ hbdd
  exact ⟨_, le_csSup hbdd ha, hlt _ hmem, hmem,
    fun h ↦ (le_csSup hbdd h).not_gt (Int.lt_succ _)⟩

/-- For an exhaustive and separated decreasing filtration, every nonzero vector has a jump. -/
theorem exists_hasFiltrationJump (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)
    (hv : v ≠ 0) : ∃ d, HasFiltrationJump F v d := by
  obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1
    (hex ▸ Submodule.mem_top : v ∈ ⨆ i, F i)
  obtain ⟨b, hb⟩ : ∃ b, v ∉ F b := by
    by_contra! h
    exact hv (by simpa [hsep] using (Submodule.mem_iInf F).2 h)
  obtain ⟨d, -, -, hd⟩ := exists_hasFiltrationJump_of_mem_of_notMem hF ha hb
  exact ⟨d, hd⟩

/-- For an exhaustive and separated decreasing filtration, a nonzero vector has jump
{lean}`filtrationJump F v`. -/
theorem hasFiltrationJump_filtrationJump (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsep : ⨅ i, F i = ⊥) (hv : v ≠ 0) : HasFiltrationJump F v (filtrationJump F v) := by
  obtain ⟨d, hd⟩ := exists_hasFiltrationJump hF hex hsep hv
  rwa [hd.filtrationJump_eq hF]

/-- For an exhaustive and separated decreasing filtration, the jump of a nonzero vector is {lean}`d`
exactly when the vector has jump {lean}`d`. -/
theorem filtrationJump_eq_iff (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)
    (hv : v ≠ 0) : filtrationJump F v = d ↔ HasFiltrationJump F v d :=
  ⟨fun h ↦ h ▸ hasFiltrationJump_filtrationJump hF hex hsep hv, fun h ↦ h.filtrationJump_eq hF⟩

/-- For an exhaustive and separated decreasing filtration, a nonzero vector lies in {lean}`F d`
exactly when {lean}`d` is at most its jump. -/
theorem mem_iff_le_filtrationJump (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)
    (hv : v ≠ 0) : v ∈ F d ↔ d ≤ filtrationJump F v :=
  (hasFiltrationJump_filtrationJump hF hex hsep hv).mem_iff hF

/-! ### Scaling -/

section Smul

variable {G : Type*} [Group G] [MulAction G M] [SMul G R] [IsScalarTower G R M]

/-- Acting by an element of a group, for instance a unit of {lean}`R`, preserves having jump
{lean}`d`. -/
@[simp]
theorem hasFiltrationJump_smul_iff' (g : G) :
    HasFiltrationJump F (g • v) d ↔ HasFiltrationJump F v d := by
  simp [hasFiltrationJump_iff]

/-- Acting by an element of a group, for instance a unit of {lean}`R`, preserves the jump. -/
@[simp]
theorem filtrationJump_smul' (g : G) : filtrationJump F (g • v) = filtrationJump F v := by
  simp [filtrationJump]

end Smul

section DivisionSemiring

variable {S : Type*} [DivisionSemiring S] [SMul S R] [Module S M] [IsScalarTower S R M] {s : S}

/-- Multiplying by a nonzero scalar preserves having jump {lean}`d`. -/
theorem hasFiltrationJump_smul_iff (hs : s ≠ 0) :
    HasFiltrationJump F (s • v) d ↔ HasFiltrationJump F v d := by
  simp [hasFiltrationJump_iff, Submodule.smul_mem_iff _ hs]

/-- Multiplying by a nonzero scalar preserves the jump. -/
theorem filtrationJump_smul (hs : s ≠ 0) : filtrationJump F (s • v) = filtrationJump F v := by
  simp [filtrationJump, Submodule.smul_mem_iff _ hs]

end DivisionSemiring

/-! ### The ultrametric inequality -/

/-- For a decreasing filtration, if {lean}`v ∈ F a` and {lean}`w ∈ F b`, then the jump of $`v + w`
is at least {lean}`min a b`. -/
theorem HasFiltrationJump.min_le_of_add (hF : Antitone F) (hv : v ∈ F a) (hw : w ∈ F b)
    (hvw : HasFiltrationJump F (v + w) d) : min a b ≤ d :=
  (hvw.mem_iff hF).1 (add_mem (hF (min_le_left a b) hv) (hF (min_le_right a b) hw))

/-- For an exhaustive and separated decreasing filtration, the jump of a nonzero sum is at least
the smaller of the jumps of the summands. -/
theorem min_le_filtrationJump_add (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)
    (hvw : v + w ≠ 0) :
    min (filtrationJump F v) (filtrationJump F w) ≤ filtrationJump F (v + w) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  exact (hasFiltrationJump_filtrationJump hF hex hsep hvw).min_le_of_add hF
    (hasFiltrationJump_filtrationJump hF hex hsep hv).mem
    (hasFiltrationJump_filtrationJump hF hex hsep hw).mem

/-! ### Pulling back along a map -/

section Comap

variable {R₂ N : Type*} [Semiring R₂] [AddCommMonoid N] [Module R₂ N] {τ : R →+* R₂}
  {G : ℤ → Submodule R₂ N}

/-- A vector has jump {lean}`d` for the pullback of a filtration along {lean}`f` exactly when its
image has jump {lean}`d`. -/
@[simp]
theorem hasFiltrationJump_comap_iff (f : M →ₛₗ[τ] N) :
    HasFiltrationJump (fun i ↦ (G i).comap f) v d ↔ HasFiltrationJump G (f v) d := by
  simp [hasFiltrationJump_iff]

/-- The jump of a vector for the pullback of a filtration along {lean}`f` is the jump of its image.
-/
@[simp]
theorem filtrationJump_comap (f : M →ₛₗ[τ] N) :
    filtrationJump (fun i ↦ (G i).comap f) v = filtrationJump G (f v) := by
  simp [filtrationJump]

/-- The jump function of the pullback of a filtration along {lean}`f` is the jump function of the
filtration composed with {lean}`f`. -/
theorem filtrationJump_comap_eq_comp (f : M →ₛₗ[τ] N) :
    filtrationJump (fun i ↦ (G i).comap f) = filtrationJump G ∘ f :=
  funext fun _ ↦ filtrationJump_comap f

/-- A map carrying each step $`F(i)` into $`G(i)` does not decrease jumps, for {lean}`G` decreasing:
if {lean}`v ∈ F a` and {lean}`f v` has jump {lean}`b`, then $`a \le b`. -/
theorem HasFiltrationJump.le_of_le_comap (hG : Antitone G) {f : M →ₛₗ[τ] N}
    (hf : ∀ i, F i ≤ (G i).comap f) (hv : v ∈ F a) (hfv : HasFiltrationJump G (f v) b) : a ≤ b :=
  (hfv.mem_iff hG).1 (hf a hv)

end Comap

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {v w : M} {a b : ℤ}

/-- Negation preserves having jump {lean}`a`. -/
@[simp]
theorem hasFiltrationJump_neg_iff : HasFiltrationJump F (-v) a ↔ HasFiltrationJump F v a := by
  simp [hasFiltrationJump_iff]

/-- Negation preserves the jump. -/
@[simp]
theorem filtrationJump_neg : filtrationJump F (-v) = filtrationJump F v := by
  simp [filtrationJump]

/-- For a decreasing filtration, if {lean}`v` has jump {lean}`a` and {lean}`w ∈ F b` with $`a < b`,
then $`v + w` has jump {lean}`a`. -/
theorem HasFiltrationJump.add_of_lt (hF : Antitone F) (hv : HasFiltrationJump F v a)
    (hw : w ∈ F b) (hab : a < b) : HasFiltrationJump F (v + w) a :=
  have hw' : w ∈ F (a + 1) := hF (Int.add_one_le_of_lt hab) hw
  ⟨add_mem hv.mem (hF hab.le hw), fun h ↦ hv.notMem_add_one (((F _).add_mem_iff_left hw').1 h)⟩

/-- For an exhaustive and separated decreasing filtration, if $`v \ne 0` and
{lean}`filtrationJump F v < filtrationJump F w`, then $`v + w` has the jump of {lean}`v`. -/
theorem filtrationJump_add_of_lt (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)
    (hv : v ≠ 0) (hlt : filtrationJump F v < filtrationJump F w) :
    filtrationJump F (v + w) = filtrationJump F v := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  exact ((hasFiltrationJump_filtrationJump hF hex hsep hv).add_of_lt hF
    (hasFiltrationJump_filtrationJump hF hex hsep hw).mem hlt).filtrationJump_eq hF

/-- For an exhaustive and separated decreasing filtration, if the nonzero vectors {lean}`v` and
{lean}`w` have different jumps, then the jump of $`v + w` is the smaller of the two. -/
theorem filtrationJump_add_eq_min_of_ne (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsep : ⨅ i, F i = ⊥) (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : filtrationJump F v ≠ filtrationJump F w) :
    filtrationJump F (v + w) = min (filtrationJump F v) (filtrationJump F w) := by
  rcases hne.lt_or_gt with hlt | hlt
  · rw [filtrationJump_add_of_lt hF hex hsep hv hlt, min_eq_left hlt.le]
  · rw [add_comm, filtrationJump_add_of_lt hF hex hsep hw hlt, min_eq_right hlt.le]

end Ring

/-! ### Examples -/

/-- For the filtration with `F i = K` for `i ≤ a` and `F i = 0` otherwise, the vector `1` has
jump `a`, also for negative `a`. -/
example {K : Type*} [Field K] (a : ℤ) :
    HasFiltrationJump (fun i : ℤ ↦ if i ≤ a then (⊤ : Submodule K K) else ⊥) 1 a := by
  constructor <;> simp

/-- In `K e₁ ⊕ K e₂` with `F i = K e₁ ⊕ K e₂` for `i ≤ -1`, `F i = K e₁` for `0 ≤ i ≤ 2` and
`F i = 0` for `i ≥ 3`, the vector `e₁` has jump `2` and `e₁ + e₂` has jump `-1 = min 2 (-1)`. -/
example {K : Type*} [Field K] :
    let e₁ : Fin 2 → K := Pi.single 0 1
    let e₂ : Fin 2 → K := Pi.single 1 1
    let F : ℤ → Submodule K (Fin 2 → K) := fun i ↦
      if i ≤ -1 then ⊤ else if i ≤ 2 then K ∙ e₁ else ⊥
    HasFiltrationJump F e₁ 2 ∧ HasFiltrationJump F (e₁ + e₂) (-1) := by
  intro e₁ e₂ F
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 0
  have h₁₂ : e₁ + e₂ ∉ K ∙ e₁ := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    simpa [e₁, e₂] using congrFun hc 1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [F, Submodule.mem_span_singleton_self]
  · simpa [F] using he₁
  · simp [F]
  · simpa [F] using h₁₂

end TauCeti
