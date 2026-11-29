import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57782 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩], 15⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
