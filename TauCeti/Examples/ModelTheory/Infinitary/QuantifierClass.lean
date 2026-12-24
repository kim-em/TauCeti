/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.QuantifierClass

set_option doc.verso true

/-!
# Regression examples: the universal and existential classes of infinitary formulas

These examples compute the signed quantifier class
{name (full := FirstOrder.Language.BoundedFormulaInf.universalSigned)}`BoundedFormulaInf.universalSigned`
on the basic formulas that separate it from the prenex $`\Pi_1`/$`\Sigma_1` count, through public
statements only:

* $`\forall x, R(x)` is universal and not existential.
* $`\exists x, R(x)`, which is $`\neg\forall x, \neg R(x)` by definition, is existential and not
  universal.
* The countable conjunction $`\bigwedge_k \exists x, R_k(x)` is existential and not universal:
  infinitary conjunctions and disjunctions do not count as quantifiers, so no prenex form is needed.
* Atomic formulas, $`\bot` and $`\top` are both universal and existential.

The last two examples are semantic: the existential sentence $`\bigwedge_k \exists x, R_k(x)` passes
from a structure to every structure it embeds into, and the universal sentence $`\forall x, R(x)`
passes from a structure to every structure embedding into it.
-/

universe u v w w'

open FirstOrder FirstOrder.Language BoundedFormulaInf

variable {L : Language.{u, v}}

-- 1. `∀ x, R(x)` is universal and not existential.
example (R : L.Relations 1) :
    (BoundedFormulaInf.all (.rel R ![&0]) : L.Sentenceω).IsUniversal ∧
      ¬(BoundedFormulaInf.all (.rel R ![&0]) : L.Sentenceω).IsExistential := by
  simp [IsUniversal, IsExistential]

-- 2. `∃ x, R(x)` is the formula `¬∀ x, ¬R(x)`, and it is existential and not universal.
example (R : L.Relations 1) :
    (BoundedFormulaInf.ex (.rel R ![&0]) : L.Sentenceω) = (rel R ![&0]).not.all.not ∧
      (BoundedFormulaInf.ex (.rel R ![&0]) : L.Sentenceω).IsExistential ∧
      ¬(BoundedFormulaInf.ex (.rel R ![&0]) : L.Sentenceω).IsUniversal :=
  ⟨rfl, by simp [IsUniversal, IsExistential]⟩

-- 3. The countable conjunction `⋀ₖ ∃ x, Rₖ(x)` is existential and not universal: the conjunction
-- is not counted as a quantifier, so it stays in the `∃₁` class.
example (R : ℕ → L.Relations 1) :
    (BoundedFormulaInf.iInf fun k => .ex (.rel (R k) ![&0]) : L.Sentenceω).IsExistential ∧
      ¬(BoundedFormulaInf.iInf fun k => .ex (.rel (R k) ![&0]) : L.Sentenceω).IsUniversal := by
  simp [IsUniversal, IsExistential]

-- 4. Atomic formulas are both universal and existential, at every carrier and free-variable type.
example {ι : Type*} {α : Type*} {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (hφ : φ.IsAtomic) :
    φ.IsUniversal ∧ φ.IsExistential :=
  ⟨hφ.universalSigned true, hφ.universalSigned false⟩

-- 5. `⊥` and `⊤` are both universal and existential.
example {ι : Type*} {α : Type*} {n : ℕ} :
    (⊥ : L.BoundedFormulaInf ι α n).IsUniversal ∧ (⊥ : L.BoundedFormulaInf ι α n).IsExistential ∧
      (⊤ : L.BoundedFormulaInf ι α n).IsUniversal ∧
      (⊤ : L.BoundedFormulaInf ι α n).IsExistential := by
  simp [IsUniversal, IsExistential]

-- 6. The existential sentence `⋀ₖ ∃ x, Rₖ(x)` ascends along every embedding.
example (R : ℕ → L.Relations 1) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) :
    SentenceInf.Realize (BoundedFormulaInf.iInf fun k => .ex (.rel (R k) ![&0]) : L.Sentenceω) M →
      SentenceInf.Realize
        (BoundedFormulaInf.iInf fun k => .ex (.rel (R k) ![&0]) : L.Sentenceω) N :=
  IsExistential.realize_sentence_embedding (by simp [IsExistential]) f

-- 7. The universal sentence `∀ x, R(x)` descends along every embedding.
example (R : L.Relations 1) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) :
    SentenceInf.Realize (BoundedFormulaInf.all (.rel R ![&0]) : L.Sentenceω) N →
      SentenceInf.Realize (BoundedFormulaInf.all (.rel R ![&0]) : L.Sentenceω) M :=
  IsUniversal.realize_sentence_of_embedding (by simp [IsUniversal]) f
