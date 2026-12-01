-- Level 1: A language is decidable iff it is recognisable and co-recognisable.

import Mathlib.Computability.RE

theorem decidable_iff_re_and_complement_re_direct
    {α : Type*} [Primcodable α] (p : α → Prop) :
    ComputablePred p ↔
      REPred p ∧ REPred (fun x => ¬ p x) := by
  classical

  constructor

  · -- If p is decidable, then p and ¬p are recursively enumerable.
    intro hp
    exact ⟨hp.to_re, hp.not.to_re⟩

  · -- Conversely, suppose p and ¬p are recursively enumerable.
    rintro ⟨hp, hnp⟩

    -- The recognizer for p is turned into a partial computation
    -- returning `true`; the recognizer for ¬p into one returning `false`.
    have htrue :
        Partrec
          (fun x =>
            (Part.assert (p x) (fun _ => Part.some ())).map
              (fun _ => true)) :=
      hp.map (Computable.const true).to₂

    have hfalse :
        Partrec
          (fun x =>
            (Part.assert (¬ p x) (fun _ => Part.some ())).map
              (fun _ => false)) :=
      hnp.map (Computable.const false).to₂

    -- Dovetail the two partial computations.
    obtain ⟨decidePart, hdecidePart, hdecidePart_spec⟩ :=
      Partrec.merge htrue hfalse (by
        intro x b₁ hb₁ b₂ hb₂

        -- If both sides terminate, we would have both p x and ¬p x.
        simp only [
          Part.mem_map_iff,
          Part.mem_assert_iff,
          Part.mem_some_iff,
          exists_prop,
          and_true,
          exists_const
        ] at hb₁ hb₂

        exact False.elim (hb₂.1 hb₁.1))

    -- We now show that the merged partial computation is actually
    -- the total characteristic function `decide (p x)`.
    refine ⟨inferInstance, ?_⟩

    -- A total function is computable if its `Part.some` lifting
    -- agrees with a partial-recursive computation.
    refine Partrec.of_eq hdecidePart ?_

    intro x
    apply Part.eq_some_iff.2

    rw [hdecidePart_spec]

    simp only [
      Part.mem_map_iff,
      Part.mem_assert_iff,
      Part.mem_some_iff,
      exists_prop,
      and_true,
      exists_const,
      true_eq_decide_iff,
      false_eq_decide_iff,
      and_self -- AND is idempotent!
    ]

    exact Decidable.em (p x)
