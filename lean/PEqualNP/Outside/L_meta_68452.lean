import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68452

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.or, [17, 7]⟩, ⟨GateOp.and, [3, 21]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.and, [4, 23]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.and, [5, 25]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.or, [24, 26]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 25 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66334641423 (6 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_68452

theorem PEqualNP.Outside.L_meta_68452 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66334641423 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68452.cm, PEqualNP.Outside.L_meta_68452.cm_cls, PEqualNP.Outside.L_meta_68452.cm_reads, PEqualNP.Outside.L_meta_68452.cm_size, PEqualNP.Outside.L_meta_68452.cm_rep⟩
