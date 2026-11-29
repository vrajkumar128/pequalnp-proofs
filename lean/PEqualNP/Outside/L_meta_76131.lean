import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76131

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [20, 13]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [22, 6]⟩, ⟨GateOp.and, [5, 24]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 23 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64336484495 (6 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_76131

theorem PEqualNP.Outside.L_meta_76131 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64336484495 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76131.cm, PEqualNP.Outside.L_meta_76131.cm_cls, PEqualNP.Outside.L_meta_76131.cm_reads, PEqualNP.Outside.L_meta_76131.cm_size, PEqualNP.Outside.L_meta_76131.cm_rep⟩
