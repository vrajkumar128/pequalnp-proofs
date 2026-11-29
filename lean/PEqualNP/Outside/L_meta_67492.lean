import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67492

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.and, [5, 23]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [27, 28]⟩], 29⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 19 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46674624474 (6 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_67492

theorem PEqualNP.Outside.L_meta_67492 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46674624474 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67492.cm, PEqualNP.Outside.L_meta_67492.cm_cls, PEqualNP.Outside.L_meta_67492.cm_reads, PEqualNP.Outside.L_meta_67492.cm_size, PEqualNP.Outside.L_meta_67492.cm_rep⟩
