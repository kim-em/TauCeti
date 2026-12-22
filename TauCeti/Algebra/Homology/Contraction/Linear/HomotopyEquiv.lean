/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.Algebra.Homology.SquareZero.HomotopyEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Contractions as homotopy equivalences, and the mapping cone of a homotopy equivalence

A chain homotopy equivalence between a module $`M` with an endomorphism $`\mathrm{dM}` and a module
$`N` with an endomorphism $`\mathrm{dN}` ({name}`TauCeti.LinearHomotopyEquiv` of $`\mathrm{dM}` and
$`\mathrm{dN}`) consists of linear maps $`f : M \to N` and $`g : N \to M` commuting with the
endomorphisms and homotopies $`h` on $`M` and $`k` on $`N` with

$`g f - 1 = \mathrm{dM}\, h + h\, \mathrm{dM}`,   $`f g - 1 = \mathrm{dN}\, k + k\, \mathrm{dN}`.

A contraction is a homotopy equivalence between the retract and the module it retracts
({forward}`TauCeti.LinearContraction.toLinearHomotopyEquiv`).

The mapping cone of a map $`f : M \to N` commuting with the endomorphisms is $`M \times N` with the
endomorphism $`(x, y) \mapsto (-\mathrm{dM}(x), f(x) + \mathrm{dN}(y))`
({name}`LinearMap.mappingCone`), which squares to zero when $`\mathrm{dM}` and $`\mathrm{dN}` do
({name}`LinearMap.mappingCone_comp_self`). The mapping cone of a homotopy equivalence is
contractible: it is a special contraction onto the zero module
({forward}`TauCeti.LinearHomotopyEquiv.coneContraction`). The contracting homotopy is the
normalization $`K D K` ({forward}`TauCeti.LinearHomotopyEquiv.coneContraction_homotopy`), with $`D`
the cone endomorphism, of the homotopy $`K` given by

$`(x, y) \mapsto (g(y) + h(x), -k(y) + \varphi(g(y)) + \varphi(h(x)))`,   $`\varphi = k f - f h`,

where the correction $`\varphi g` and $`\varphi h` to the naive block homotopy
$`(g(y) + h(x), -k(y))` accounts for the homotopies $`h` and $`k` not being compatible with each
other. An analogous correction appears for curved differential graded right modules, in
{name (scope := "TauCeti.Algebra.Homology.Curved.Module.Right.Cone.Basic")}`TauCeti.CurvedDGRightModuleCat.coneHomotopyContraction`,
with a different formula: there the correction $`t = f \alpha - \beta f` is applied to the first
coordinate only and enters both components, as $`-g t` and $`\beta t`, whereas here $`\varphi`
enters the second component only, through $`\varphi g` and $`\varphi h`. This is the vertexwise
input to the comparison of hypercubes of chain complexes whose vertex maps are homotopy equivalences
({module -checked}`TauCeti.Algebra.Homology.Hypercube.HomotopyEquiv`).

The construction respects gradings. If $`\mathrm{dM}` and $`\mathrm{dN}` have degree $`-c` and the
homotopy equivalence is graded with homotopies of degree $`c`
({name}`TauCeti.LinearHomotopyEquiv.IsGraded`), then the contracting homotopy of the cone has degree
$`c` for the grading of the cone by the product of the shift of the grading of $`M` by $`-c` and the
grading of $`N`
({forward}`TauCeti.LinearHomotopyEquiv.IsGraded.isHomogeneous_coneContraction_homotopy`).

## Main definitions

* {forward}`TauCeti.LinearContraction.toLinearHomotopyEquiv`: the homotopy equivalence underlying a
  contraction.
* {forward}`TauCeti.LinearHomotopyEquiv.coneContraction`: the contraction of the mapping cone of a
  homotopy equivalence onto zero.

## Main results

* {forward}`TauCeti.LinearHomotopyEquiv.coneContraction_homotopy`: the explicit homotopy of the cone
  contraction.
* {forward}`TauCeti.LinearHomotopyEquiv.IsGraded.isHomogeneous_coneContraction_homotopy`: the cone
  contraction of a graded homotopy equivalence is graded.

## References

* C. A. Weibel, _An introduction to homological algebra_, Cambridge Studies in Advanced
  Mathematics 38, 1994, §1.5 (mapping cones).
-/

public section

namespace TauCeti

variable {R M N : Type*} [AddCommGroup M] [AddCommGroup N]

section Semiring

variable [Semiring R] [Module R M] [Module R N]

/-- *A contraction is a homotopy equivalence*: a contraction of {lean}`(M, dM)` onto {lean}`(N, dN)`
gives the homotopy equivalence from {lean}`(N, dN)` to {lean}`(M, dM)` whose forward map is the
inclusion and whose inverse is the projection, with the zero homotopy on {lean}`N` and the negative
of the contracting homotopy on {lean}`M`. -/
def LinearContraction.toLinearHomotopyEquiv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : LinearHomotopyEquiv dN dM where
  hom := c.incl
  inv := c.proj
  homotopyHomInvId := 0
  homotopyInvHomId := -c.homotopy
  hom_comm := c.dM_comp_incl.symm
  inv_comm := c.proj_comp_dM
  homotopyHomInvId_comm := by simp
  homotopyInvHomId_comm := by
    simp only [c.incl_comp_proj, sub_sub_cancel_left, LinearMap.comp_neg, LinearMap.neg_comp]
    abel

@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_hom {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : c.toLinearHomotopyEquiv.hom = c.incl :=
  (rfl)

@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_inv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : c.toLinearHomotopyEquiv.inv = c.proj :=
  (rfl)

/-- The homotopy on the retract of the homotopy equivalence of a contraction vanishes. -/
@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_homotopyHomInvId {dM : Module.End R M}
    {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.toLinearHomotopyEquiv.homotopyHomInvId = 0 :=
  (rfl)

/-- The homotopy on the retracted module of the homotopy equivalence of a contraction is the
negative of the contracting homotopy. -/
@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_homotopyInvHomId {dM : Module.End R M}
    {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.toLinearHomotopyEquiv.homotopyInvHomId = -c.homotopy :=
  (rfl)

/-! ### The mapping cone of a homotopy equivalence -/

namespace LinearHomotopyEquiv

variable {dM : Module.End R M} {dN : Module.End R N} (e : LinearHomotopyEquiv dM dN)

/-- The correction term $`\varphi = k f - f h` of the cone homotopy. It anticommutes with the
endomorphisms ({forward}`TauCeti.LinearHomotopyEquiv.dN_conePhi_apply`). -/
private def conePhi : M →ₗ[R] N :=
  e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId

private theorem conePhi_apply (x : M) :
    e.conePhi x = e.homotopyInvHomId (e.hom x) - e.hom (e.homotopyHomInvId x) :=
  (rfl)

/-- $`\mathrm{dN}\, \varphi + \varphi\, \mathrm{dM} = 0`. -/
private theorem dN_conePhi_apply (x : M) : dN (e.conePhi x) = -e.conePhi (dM x) := by
  have h₁ := e.hom_inv_apply (e.hom x)
  have h₂ := congrArg e.hom (e.inv_hom_apply x)
  rw [← e.hom_comm_apply] at h₁
  rw [map_add, map_add, e.hom_comm_apply] at h₂
  rw [conePhi_apply, conePhi_apply, map_sub]
  linear_combination (norm := abel) h₂ - h₁

/-- The contracting homotopy of the mapping cone before normalization,
$`(x, y) \mapsto (g(y) + h(x), -k(y) + \varphi(g(y)) + \varphi(h(x)))`. -/
private def coneHomotopy : Module.End R (M × N) :=
  (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
    (-(e.homotopyInvHomId ∘ₗ LinearMap.snd R M N) + e.conePhi ∘ₗ e.inv ∘ₗ LinearMap.snd R M N +
      e.conePhi ∘ₗ e.homotopyHomInvId ∘ₗ LinearMap.fst R M N)

private theorem coneHomotopy_apply (x : M × N) :
    e.coneHomotopy x = (e.inv x.2 + e.homotopyHomInvId x.1, -e.homotopyInvHomId x.2 +
      e.conePhi (e.inv x.2) + e.conePhi (e.homotopyHomInvId x.1)) :=
  (rfl)

private theorem mappingCone_comp_coneHomotopy_add :
    LinearMap.mappingCone dM dN e.hom ∘ₗ e.coneHomotopy +
      e.coneHomotopy ∘ₗ LinearMap.mappingCone dM dN e.hom = LinearMap.id := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  have hy := e.hom_inv_apply y
  have hx := e.inv_hom_apply x
  have hφy := e.dN_conePhi_apply (e.inv y)
  rw [← e.inv_comm_apply] at hφy
  have hφx := e.dN_conePhi_apply (e.homotopyHomInvId x)
  have hφ := congrArg e.conePhi hx
  rw [map_add, map_add] at hφ
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, coneHomotopy_apply,
      LinearMap.mappingCone_apply, LinearMap.id_apply, map_add, map_neg, ← e.inv_comm_apply,
      Prod.fst_add]
    linear_combination (norm := abel) hx
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, coneHomotopy_apply,
      LinearMap.mappingCone_apply, LinearMap.id_apply, map_add, map_neg, ← e.inv_comm_apply,
      Prod.snd_add]
    rw [conePhi_apply e x] at hφ
    linear_combination (norm := abel) hy + hφy + hφx + hφ

/-- *The mapping cone of a homotopy equivalence is contractible*: a homotopy equivalence between
modules with square-zero endomorphisms gives a special contraction of its mapping cone $`M \times N`
with {lean}`LinearMap.mappingCone dM dN e.hom` onto the zero module. Its homotopy is the
normalization ({name}`TauCeti.LinearContraction.normalize`) of
$`(x, y) \mapsto (g(y) + h(x), -k(y) + \varphi(g(y)) + \varphi(h(x)))`, where $`g` is the homotopy
inverse, $`h` and $`k` are the homotopies and $`\varphi = k \circ \hom - \hom \circ h`. -/
noncomputable def coneContraction (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    LinearSpecialContraction (LinearMap.mappingCone dM dN e.hom) (0 : Module.End R PUnit) :=
  LinearContraction.normalize
    { incl := 0
      proj := 0
      homotopy := e.coneHomotopy
      dM_comp_incl := by simp
      proj_comp_dM := by simp
      proj_comp_incl := Subsingleton.elim _ _
      dM_comp_homotopy_add_homotopy_comp_dM := by
        rw [e.mappingCone_comp_coneHomotopy_add, LinearMap.zero_comp, sub_zero] }
    (LinearMap.mappingCone_comp_self e.hom hM hN e.hom_comm)

/-- The homotopy of the cone contraction {name}`TauCeti.LinearHomotopyEquiv.coneContraction` is
$`K \circ D \circ K`, where $`D` is the mapping cone endomorphism and
$`K(x, y) = (g(y) + h(x), -k(y) + \varphi(g(y)) + \varphi(h(x)))` with
$`\varphi = k \circ \hom - \hom \circ h`. -/
theorem coneContraction_homotopy (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    (e.coneContraction hM hN).homotopy =
      ((e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
          ((e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId) ∘ₗ
              (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N) -
            e.homotopyInvHomId ∘ₗ LinearMap.snd R M N)) ∘ₗ
        LinearMap.mappingCone dM dN e.hom ∘ₗ
        ((e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
          ((e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId) ∘ₗ
              (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N) -
            e.homotopyInvHomId ∘ₗ LinearMap.snd R M N)) := by
  have hK : e.coneHomotopy =
      (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
        ((e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId) ∘ₗ
            (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N) -
          e.homotopyInvHomId ∘ₗ LinearMap.snd R M N) := by
    refine LinearMap.ext fun x ↦ Prod.ext (by simp [coneHomotopy_apply]) ?_
    simp [coneHomotopy_apply, conePhi_apply]
    abel
  rw [coneContraction, LinearContraction.normalize_homotopy, ← hK]
  simp

end LinearHomotopyEquiv

end Semiring

/-! ### Gradings -/

section Ring

variable [Ring R] [Module R M] [Module R N]

namespace LinearHomotopyEquiv

variable {dM : Module.End R M} {dN : Module.End R N} {e : LinearHomotopyEquiv dM dN}
  {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {c : ι}

/-- The correction term $`\varphi = k f - f h` of a graded homotopy equivalence has the degree
{lean}`c` of its homotopies. -/
private theorem IsGraded.isHomogeneous_conePhi (he : e.IsGraded 𝒜 ℬ c) :
    LinearMap.IsHomogeneous e.conePhi 𝒜 ℬ c := by
  have h₁ := he.homotopyInvHomId.comp he.hom
  have h₂ := he.hom.comp he.homotopyHomInvId
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  exact h₁.sub h₂

/-- The cone homotopy $`(x, y) \mapsto (g(y) + h(x), -k(y) + \varphi(g(y)) + \varphi(h(x)))` of a
graded homotopy equivalence with homotopies of degree {lean}`c` has degree {lean}`c` for the grading
of the mapping cone. -/
private theorem IsGraded.isHomogeneous_coneHomotopy (he : e.IsGraded 𝒜 ℬ c) :
    LinearMap.IsHomogeneous e.coneHomotopy (Graded.prod (Graded.shift 𝒜 (-c)) ℬ)
      (Graded.prod (Graded.shift 𝒜 (-c)) ℬ) c := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [Graded.mem_prod, Graded.shift_apply] at hx
  rw [coneHomotopy_apply, Graded.mem_prod, Graded.shift_apply, add_neg_cancel_right]
  have hg := he.inv.map_mem hx.2
  have hh := he.homotopyHomInvId.map_mem hx.1
  rw [add_zero] at hg
  rw [neg_add_cancel_right] at hh
  have hφ := he.isHomogeneous_conePhi
  exact ⟨add_mem hg hh, add_mem (add_mem (neg_mem (he.homotopyInvHomId.map_mem hx.2))
    (hφ.map_mem hg)) (hφ.map_mem hh)⟩

/-- *The contraction of the mapping cone of a graded homotopy equivalence is graded.* Let the
endomorphisms {lean}`dM` and {lean}`dN` have degree $`-c`, and let the homotopy equivalence
{lean}`e` be graded with homotopies of degree {lean}`c`. Then the contracting homotopy of its
mapping cone ({name}`TauCeti.LinearHomotopyEquiv.coneContraction`) has degree {lean}`c` for the
grading of the cone by the product of the shift of {lean}`𝒜` by $`-c` and {lean}`ℬ`
({name}`LinearMap.IsHomogeneous.mappingCone`), in which an element of degree {lean}`p` of {lean}`M`
has degree $`p + c`. -/
theorem IsGraded.isHomogeneous_coneContraction_homotopy (he : e.IsGraded 𝒜 ℬ c)
    (hdM : LinearMap.IsHomogeneous dM 𝒜 𝒜 (-c)) (hdN : LinearMap.IsHomogeneous dN ℬ ℬ (-c))
    (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    LinearMap.IsHomogeneous (e.coneContraction hM hN).homotopy
      (Graded.prod (Graded.shift 𝒜 (-c)) ℬ) (Graded.prod (Graded.shift 𝒜 (-c)) ℬ) c := by
  rw [coneContraction]
  -- The normalization lemma is stated for endomorphisms of degree `q` and homotopies of degree
  -- `-q`; here `q = -c`.
  convert LinearContraction.isHomogeneous_normalize_homotopy _ _
    (ℬ := fun _ ↦ (⊤ : Submodule R PUnit)) (hdM.mappingCone hdN he.hom) ?hi ?hp ?hh using 1
  · rw [neg_neg]
  case hi | hp => exact LinearMap.isHomogeneous_zero _ _ _
  case hh =>
    rw [neg_neg]
    exact he.isHomogeneous_coneHomotopy

end LinearHomotopyEquiv

end Ring

end TauCeti
