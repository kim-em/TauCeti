/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ModularForms.CharacterDecomp
public import TauCeti.NumberTheory.ModularForms.Newforms.Basic
public import TauCeti.NumberTheory.ModularForms.Petersson.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The old and new subspaces at a fixed nebentypus

The old subspace $`S_k(\Gamma_1(N))^{old}` and its Petersson-orthogonal complement, the new subspace
$`S_k(\Gamma_1(N))^{new}` ({module}`TauCeti.NumberTheory.ModularForms.Newforms.Basic`), are both
stable under the diamond operators: the old one because the level-raising maps intertwine the
diamonds, the new one because the diamonds are Petersson-unitary
({module}`TauCeti.NumberTheory.ModularForms.Petersson.Unitary`). Both therefore decompose along the
nebentypus character spaces $`S_k(N, \chi) = \operatorname{cuspFormCharSpace}(k, \chi)`, and this
file records what that decomposition says about newness.

The main statement is the _refinement at a fixed nebentypus_: for a cusp form $`f \in S_k(N, \chi)`,
being new is orthogonality to the old forms *of the same nebentypus* alone,

$`f \in S_k(\Gamma_1(N))^{new} \leftrightarrow f \bot (S_k(\Gamma_1(N))^{old} \sqcap S_k(N, \chi))`,

because old forms of a different nebentypus are automatically orthogonal to $`f`. Equivalently, the
new subspace of $`S_k(N, \chi)` — the orthogonal complement, taken inside $`S_k(N, \chi)`, of the
old forms there — is $`S_k(\Gamma_1(N))^{new} \sqcap S_k(N, \chi)`: newness may be read at level
$`\Gamma_1(N)` and then intersected. The old/new decomposition then restricts to each nebentypus
space, $`S_k(N, \chi) = S_k(N, \chi)^{old} \oplus S_k(N, \chi)^{new}`.

The old part of $`S_k(N, \chi)` is then described by its generators: it is spanned by the
level-raises $`V_d S_k(M, \psi)` from the proper divisor levels $`M`, with $`d \cdot M \mid N`, over
the characters $`\psi` modulo $`M` whose pull-back to level $`N` is $`\chi`. Such a $`\psi` exists
exactly when the conductor of $`\chi` divides $`M`, and is then the descent $`\chi_M` of $`\chi`, so
this is the description
$`S_k(N, \chi)^{old} = \Sigma_{M \mid N, M \ne N, \operatorname{cond}(\chi) \mid M} \Sigma_{d \mid N/M} V_d S_k(M, \chi_M)`.
The generators of $`S_k(\Gamma_1(N))^{old}` with any other nebentypus land in the other character
spaces, which are independent of $`S_k(N, \chi)`. In particular, when $`\chi` is primitive no proper
divisor level carries it, and every form in $`S_k(N, \chi)` is new.

## Main results

* {forward}`TauCeti.diamondOpCusp_mem_cuspFormsNew`: the new subspace is diamond-stable.
* {forward}`TauCeti.diamondOpCusp_mem_cuspFormsOldMultiples`: so is the refined old subspace of
  {name}`TauCeti.cuspFormsOldMultiples`.
* {forward}`TauCeti.iSup_inf_cuspFormsOld_cuspFormCharSpace`,
  {forward}`TauCeti.iSup_inf_cuspFormsNew_cuspFormCharSpace`: the old and the new subspace are each
  the supremum of their nebentypus components.
* {forward}`TauCeti.mem_cuspFormsNew_iff_of_mem_cuspFormCharSpace`: a form of nebentypus $`\chi` is
  new exactly when it is orthogonal to the old forms of nebentypus $`\chi`.
* {forward}`TauCeti.cuspFormsNew_inf_cuspFormCharSpace`:
  $`S_k(N, \chi)^{new} = S_k(\Gamma_1(N))^{new} \sqcap S_k(N, \chi)`.
* {forward}`TauCeti.sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace` and
  {forward}`TauCeti.disjoint_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace`: the old/new
  decomposition of $`S_k(N, \chi)`.
* {forward}`TauCeti.levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace` and
  {forward}`TauCeti.cuspFormsOld_inf_cuspFormCharSpace_le`: the introduction and elimination rules
  for the old part of $`S_k(N, \chi)`, whose generators are the level-raises of forms whose
  nebentypus pulls back to $`\chi`.
* {forward}`TauCeti.cuspFormsOld_inf_cuspFormCharSpace_eq_iSup`: the old part of $`S_k(N, \chi)` is
  the supremum of the images $`V_d S_k(M, \psi)` over those generators.
* {forward}`TauCeti.cuspFormsOld_inf_cuspFormCharSpace_eq_bot_of_isPrimitive` and
  {forward}`TauCeti.cuspFormCharSpace_le_cuspFormsNew_of_isPrimitive`: for a primitive nebentypus
  there are no old forms, and $`S_k(N, \chi)` is new.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Section 5.6.
* Miyake, _Modular forms_, Section 4.6.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

open _root_.CuspForm

variable {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

/-! ### Diamond stability of the new subspace -/

/-- *The new subspace is diamond-stable.* The old subspace is carried onto itself by
$`\langle u\rangle`, and $`\langle u\rangle` is Petersson-unitary, so it preserves the orthogonal
complement as well. -/
theorem diamondOpCusp_mem_cuspFormsNew (u : (ZMod N)ˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormsNew N k) :
    diamondOpCusp k u f ∈ cuspFormsNew N k := by
  rw [cuspFormsNew_def] at hf ⊢
  exact CuspForm.diamondOpCusp_mem_peterssonOrthogonal
    (fun _ _ hg ↦ diamondOpCusp_mem_cuspFormsOld _ hg) u hf

/-- *The refined old subspace is diamond-stable.* $`\langle u\rangle` sends a level-raised newform
to the level-raise of $`\langle u'\rangle` applied to it, where $`u'` is the reduction of {lean}`u`;
the new subspace at the smaller level is itself diamond-stable, and the level condition $`m \mid M`
is untouched. So the generators are permuted among themselves. -/
theorem cuspFormsOldMultiples_map_diamondOpCusp_le (u : (ZMod N)ˣ) (m : ℕ) :
    (cuspFormsOldMultiples N k m).map (diamondOpCusp k u) ≤ cuspFormsOldMultiples N k m := by
  rw [Submodule.map_le_iff_le_comap]
  refine cuspFormsOldMultiples_le fun M d h hM hm g hg ↦ ?_
  have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  rw [Submodule.mem_comap, CuspForm.diamondOpCusp_levelRaise h]
  -- `levelRaiseₗ_apply` bridges the introduction rule's `levelRaiseₗ` to the bare `levelRaise`
  -- that `diamondOpCusp_levelRaise` produced above
  simpa only [CuspForm.levelRaiseₗ_apply] using
    levelRaise_mem_cuspFormsOldMultiples h hM hm k _ (diamondOpCusp_mem_cuspFormsNew _ hg)

/-- The refined old subspace is diamond-stable, in the membership form. -/
theorem diamondOpCusp_mem_cuspFormsOldMultiples (u : (ZMod N)ˣ) {m : ℕ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormsOldMultiples N k m) :
    diamondOpCusp k u f ∈ cuspFormsOldMultiples N k m :=
  cuspFormsOldMultiples_map_diamondOpCusp_le u m (Submodule.mem_map_of_mem hf)

/-! ### The nebentypus components of the old and new subspaces -/

/-- *The old subspace is the sum of its nebentypus components.* -/
theorem iSup_inf_cuspFormsOld_cuspFormCharSpace (N : ℕ) [NeZero N] (k : ℤ) :
    (⨆ χ : (ZMod N)ˣ →* ℂˣ, cuspFormsOld N k ⊓ cuspFormCharSpace k χ) = cuspFormsOld N k :=
  iSup_inf_cuspFormCharSpace_of_invariant k _ fun _ _ hf ↦ by
    rw [diamondOpCuspHom_apply]; exact diamondOpCusp_mem_cuspFormsOld _ hf

/-- *The new subspace is the sum of its nebentypus components.* -/
theorem iSup_inf_cuspFormsNew_cuspFormCharSpace (N : ℕ) [NeZero N] (k : ℤ) :
    (⨆ χ : (ZMod N)ˣ →* ℂˣ, cuspFormsNew N k ⊓ cuspFormCharSpace k χ) = cuspFormsNew N k :=
  iSup_inf_cuspFormCharSpace_of_invariant k _ fun _ _ hf ↦ by
    rw [diamondOpCuspHom_apply]; exact diamondOpCusp_mem_cuspFormsNew _ hf

/-! ### Newness at a fixed nebentypus -/

/-- *Newness is tested against the old forms of the same nebentypus.* A cusp form of nebentypus
{lean}`χ` is new exactly when it is Petersson-orthogonal to the old forms of nebentypus {lean}`χ`:
the old subspace is the sum of its nebentypus components, and the components with $`\psi \ne \chi`
are orthogonal to {lean}`f` for free, the nebentypus decomposition being an orthogonal one. -/
theorem mem_cuspFormsNew_iff_of_mem_cuspFormCharSpace
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    f ∈ cuspFormsNew N k ↔
      f ∈ CuspForm.peterssonOrthogonal (cuspFormsOld N k ⊓ cuspFormCharSpace k χ) := by
  have hold : CuspForm.peterssonOrthogonal (cuspFormsOld N k) =
      ⨅ ψ : (ZMod N)ˣ →* ℂˣ,
        CuspForm.peterssonOrthogonal (cuspFormsOld N k ⊓ cuspFormCharSpace k ψ) := by
    rw [← CuspForm.peterssonOrthogonal_iSup, iSup_inf_cuspFormsOld_cuspFormCharSpace]
  rw [cuspFormsNew_def, hold, Submodule.mem_iInf]
  refine ⟨fun h ↦ h χ, fun h ψ ↦ ?_⟩
  rcases eq_or_ne ψ χ with rfl | hψ
  · exact h
  · exact CuspForm.mem_peterssonOrthogonal_iff.mpr fun g hg ↦
      CuspForm.peterssonInnerCosets_eq_zero_of_mem_cuspFormCharSpace_of_ne hψ hg.2 hf

/-- *The new subspace of $`S_k(N, \chi)`.* The orthogonal complement of the old forms of nebentypus
{lean}`χ`, taken inside $`S_k(N, \chi)`, is what one gets by intersecting the new subspace of
$`S_k(\Gamma_1(N))` with $`S_k(N, \chi)`: newness may be read at level $`\Gamma_1(N)` and then
restricted to a nebentypus: $`S_k(N, \chi)^{new} = S_k(\Gamma_1(N))^{new} \sqcap S_k(N, \chi)`. -/
theorem cuspFormsNew_inf_cuspFormCharSpace (N : ℕ) [NeZero N] (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormsNew N k ⊓ cuspFormCharSpace k χ =
      CuspForm.peterssonOrthogonal (cuspFormsOld N k ⊓ cuspFormCharSpace k χ) ⊓
        cuspFormCharSpace k χ := by
  ext f
  simp only [Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨(mem_cuspFormsNew_iff_of_mem_cuspFormCharSpace h.2).mp h.1, h.2⟩,
    fun h ↦ ⟨(mem_cuspFormsNew_iff_of_mem_cuspFormCharSpace h.2).mpr h.1, h.2⟩⟩

/-- *The old/new decomposition restricts to each nebentypus space*: $`S_k(N, \chi)` is spanned by
its old and its new part. Inside $`S_k(N, \chi)` the two are complementary, by the modular law and
the completeness of the Petersson-orthogonal complement. -/
theorem sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace (N : ℕ) [NeZero N] (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormsOld N k ⊓ cuspFormCharSpace k χ ⊔ cuspFormsNew N k ⊓ cuspFormCharSpace k χ =
      cuspFormCharSpace k χ :=
  calc cuspFormsOld N k ⊓ cuspFormCharSpace k χ ⊔ cuspFormsNew N k ⊓ cuspFormCharSpace k χ
      = cuspFormsOld N k ⊓ cuspFormCharSpace k χ ⊔
          CuspForm.peterssonOrthogonal (cuspFormsOld N k ⊓ cuspFormCharSpace k χ) ⊓
            cuspFormCharSpace k χ := by
        rw [cuspFormsNew_inf_cuspFormCharSpace]
    _ = (cuspFormsOld N k ⊓ cuspFormCharSpace k χ ⊔
          CuspForm.peterssonOrthogonal (cuspFormsOld N k ⊓ cuspFormCharSpace k χ)) ⊓
            cuspFormCharSpace k χ := (sup_inf_assoc_of_le _ inf_le_right).symm
    _ = cuspFormCharSpace k χ := by
        rw [CuspForm.sup_peterssonOrthogonal_eq_top, top_inf_eq]

/-- *The old and new parts of $`S_k(N, \chi)` meet only in $`0`.* -/
theorem disjoint_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace (N : ℕ) [NeZero N] (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    Disjoint (cuspFormsOld N k ⊓ cuspFormCharSpace k χ)
      (cuspFormsNew N k ⊓ cuspFormCharSpace k χ) :=
  (disjoint_cuspFormsOld_cuspFormsNew N k).mono inf_le_left inf_le_left

/-! ### The old part of $`S_k(N, \chi)` by nebentypus -/

/-- *Introduction rule for the old part of $`S_k(N, \chi)`.* The level-raise $`V_d g` of a form
$`g \in S_k(M, \psi)` of proper divisor level {lean}`M`, with $`d \cdot M \mid N` and {lean}`χ` the
pull-back of {lean}`ψ` along {lean}`(ZMod N)ˣ → (ZMod M)ˣ`, is an old form of nebentypus {lean}`χ`.
-/
theorem levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace {M d : ℕ} [NeZero d]
    (h : d * M ∣ N) (hM : M ≠ N) {ψ : (ZMod M)ˣ →* ℂˣ}
    (hχ : χ = ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h)))
    {g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} (hg : g ∈ cuspFormCharSpace k ψ) :
    CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) g ∈
      cuspFormsOld N k ⊓ cuspFormCharSpace k χ := by
  subst hχ
  exact ⟨levelRaise_mem_cuspFormsOld h hM k g,
    CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd h ψ hg⟩

/-- *Elimination rule for the old part of $`S_k(N, \chi)`.* A subspace containing every level-raise
$`V_d g` of a form $`g \in S_k(M, \psi)` of proper divisor level $`M`, for every character $`\psi`
modulo $`M` whose pull-back to level {lean}`N` is {lean}`χ`, contains every old form of nebentypus
{lean}`χ`.

Only the generators of the old subspace with the right nebentypus are tested: the old subspace is
spanned by the $`V_d` images of the character spaces $`S_k(M, \psi)`, the image of $`S_k(M, \psi)`
lies in $`S_k(N, \psi \circ \operatorname{unitsMap})`, and the character spaces of
$`S_k(\Gamma_1(N))` are independent, so the generators of any other nebentypus contribute nothing to
$`S_k(N, \chi)`. -/
theorem cuspFormsOld_inf_cuspFormCharSpace_le
    {V : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hV : ∀ (M d : ℕ) [NeZero d] (h : d * M ∣ N), M ≠ N →
      ∀ ψ : (ZMod M)ˣ →* ℂˣ, χ = ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h)) →
        ∀ g ∈ cuspFormCharSpace k ψ,
          CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) g ∈ V) :
    cuspFormsOld N k ⊓ cuspFormCharSpace k χ ≤ V := by
  -- the old subspace lies in `(V ⊓ S_k(N, χ)) ⊔ ⨆_{χ' ≠ χ} S_k(N, χ')`
  set W := ⨆ (χ' : (ZMod N)ˣ →* ℂˣ) (_ : χ' ≠ χ), cuspFormCharSpace (N := N) k χ'
  have hold : cuspFormsOld N k ≤ V ⊓ cuspFormCharSpace k χ ⊔ W := by
    refine cuspFormsOld_le fun M d h hM f ↦ ?_
    have hMN : M ∣ N := (Dvd.intro_left d rfl).trans h
    have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
    -- split `f` along the character spaces at level `M`
    have hf : f ∈ ⨆ ψ : (ZMod M)ˣ →* ℂˣ, cuspFormCharSpace k ψ :=
      iSup_cuspFormCharSpace_eq_top (N := M) k ▸ Submodule.mem_top
    rw [← CuspForm.levelRaiseₗ_apply]
    refine Submodule.iSup_induction _
      (motive := fun g ↦ CuspForm.levelRaiseₗ d _ g ∈ V ⊓ cuspFormCharSpace k χ ⊔ W) hf
      (fun ψ g hg ↦ ?_) (by simp only [map_zero, zero_mem])
      fun x y hx hy ↦ by simpa only [map_add] using add_mem hx hy
    rw [CuspForm.levelRaiseₗ_apply]
    have hgχ := CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd h ψ hg
    by_cases hψ : ψ.comp (ZMod.unitsMap hMN) = χ
    · exact Submodule.mem_sup_left ⟨hV M d h hM ψ hψ.symm g hg, hψ ▸ hgχ⟩
    · exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (ψ.comp (ZMod.unitsMap hMN)) (Submodule.mem_iSup_of_mem hψ hgχ))
  -- `W` meets `S_k(N, χ)` trivially, by the independence of the character spaces
  calc cuspFormsOld N k ⊓ cuspFormCharSpace k χ
      ≤ (V ⊓ cuspFormCharSpace k χ ⊔ W) ⊓ cuspFormCharSpace k χ := inf_le_inf_right _ hold
    _ = V ⊓ cuspFormCharSpace k χ := by
        rw [sup_inf_assoc_of_le _ inf_le_right, inf_comm W,
          (iSupIndep_cuspFormCharSpace k χ).eq_bot, sup_bot_eq]
    _ ≤ V := inf_le_left

/-- *The old part of $`S_k(N, \chi)` by nebentypus.* The old forms of nebentypus {lean}`χ` are
exactly the span of the level-raises $`V_d S_k(M, \psi)` over the proper divisor levels $`M` with
$`d \cdot M \mid N` and the characters $`\psi` modulo $`M` pulling back to {lean}`χ`. Such a $`\psi`
is unique when it exists, since {forward_lean}`(ZMod N)ˣ → (ZMod M)ˣ` is onto, and it exists exactly
when the Dirichlet character of {lean}`χ` factors through $`M`, that is, when its conductor divides
$`M` ({name}`DirichletCharacter.exists_eq_comp_unitsMap_of_factorsThrough`,
{name}`DirichletCharacter.changeLevel_factorsThrough` and
{name}`DirichletCharacter.mem_conductorSet_iff_conductor_dvd`). So this is the description
$`S_k(N, \chi)^{old} = \Sigma_{M \mid N, M \ne N, \operatorname{cond}(\chi) \mid M} \Sigma_{d \mid N / M} V_d S_k(M, \chi_M)`
of the old forms of nebentypus {lean}`χ` by generators, as in Miyake, §4.6. -/
theorem cuspFormsOld_inf_cuspFormCharSpace_eq_iSup (N : ℕ) [NeZero N] (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormsOld N k ⊓ cuspFormCharSpace k χ =
      ⨆ (M : ℕ) (d : ℕ) (h : d * M ∣ N ∧ M ≠ N) (ψ : (ZMod M)ˣ →* ℂˣ)
        (_ : χ = ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h.1))),
        haveI : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h.1)
        (cuspFormCharSpace k ψ).map
          (CuspForm.levelRaiseₗ (k := k) d (Gamma1_map_le_conjAct_scaleGL_of_dvd h.1)) := by
  refine le_antisymm (cuspFormsOld_inf_cuspFormCharSpace_le fun M d _ h hM ψ hψ g hg ↦ ?_)
    (iSup_le fun M ↦ iSup_le fun d ↦ iSup_le fun h ↦ iSup_le fun ψ ↦ iSup_le fun hψ ↦ ?_)
  · rw [← CuspForm.levelRaiseₗ_apply]
    exact Submodule.mem_iSup_of_mem M <| Submodule.mem_iSup_of_mem d <|
      Submodule.mem_iSup_of_mem ⟨h, hM⟩ <| Submodule.mem_iSup_of_mem ψ <|
        Submodule.mem_iSup_of_mem hψ <| Submodule.mem_map_of_mem hg
  · have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h.1)
    rintro _ ⟨g, hg, rfl⟩
    rw [CuspForm.levelRaiseₗ_apply]
    exact levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace h.1 h.2 hψ hg

/-- *A primitive nebentypus has no old forms.* If the Dirichlet character of {lean}`χ` is primitive
of conductor {lean}`N`, it is pulled back from no proper divisor level, so $`S_k(N, \chi)` contains
no old form. -/
theorem cuspFormsOld_inf_cuspFormCharSpace_eq_bot_of_isPrimitive
    (hχ : DirichletCharacter.IsPrimitive (MulChar.ofUnitHom χ : DirichletCharacter ℂ N)) :
    cuspFormsOld N k ⊓ cuspFormCharSpace k χ = ⊥ := by
  refine le_bot_iff.mp <| cuspFormsOld_inf_cuspFormCharSpace_le fun M d _ h hM ψ hψ _ _ ↦ ?_
  have hMN : M ∣ N := (Dvd.intro_left d rfl).trans h
  -- the conductor `N` of `χ` divides the level `M` it is pulled back from
  have hcond : DirichletCharacter.conductor (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ∣ M :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet _ <| by
      simpa only [DirichletCharacter.mem_conductorSet_iff, DirichletCharacter.changeLevel_def,
        MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply, ← hψ] using
        DirichletCharacter.changeLevel_factorsThrough (MulChar.ofUnitHom ψ) hMN
  rw [hχ] at hcond
  exact absurd (Nat.dvd_antisymm hMN hcond) hM

/-- *Every form of primitive nebentypus is new.* If the Dirichlet character of {lean}`χ` is
primitive of conductor {lean}`N`, then $`S_k(N, \chi) \le S_k(\Gamma_1(N))^{new}`: the old part of
$`S_k(N, \chi)` vanishes ({name}`cuspFormsOld_inf_cuspFormCharSpace_eq_bot_of_isPrimitive`), and
$`S_k(N, \chi)` is the sum of its old and new parts. -/
theorem cuspFormCharSpace_le_cuspFormsNew_of_isPrimitive
    (hχ : DirichletCharacter.IsPrimitive (MulChar.ofUnitHom χ : DirichletCharacter ℂ N)) :
    cuspFormCharSpace k χ ≤ cuspFormsNew N k := by
  rw [← sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace N k χ,
    cuspFormsOld_inf_cuspFormCharSpace_eq_bot_of_isPrimitive hχ, bot_sup_eq]
  exact inf_le_left

end TauCeti
