import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67574

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.and, [18, 11]⟩, ⟨GateOp.and, [16, 6]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.and, [21, 9]⟩, ⟨GateOp.and, [17, 7]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [27, 28]⟩], 29⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 18 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42457890320 (6 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_67574

theorem PEqualNP.Outside.L_meta_67574 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42457890320 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67574.cm, PEqualNP.Outside.L_meta_67574.cm_cls, PEqualNP.Outside.L_meta_67574.cm_reads, PEqualNP.Outside.L_meta_67574.cm_size, PEqualNP.Outside.L_meta_67574.cm_rep⟩
