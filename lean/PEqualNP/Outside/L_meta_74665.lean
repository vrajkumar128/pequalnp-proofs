import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74665

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 13 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537383 (5 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_74665

theorem PEqualNP.Outside.L_meta_74665 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537383 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74665.cm, PEqualNP.Outside.L_meta_74665.cm_cls, PEqualNP.Outside.L_meta_74665.cm_reads, PEqualNP.Outside.L_meta_74665.cm_size, PEqualNP.Outside.L_meta_74665.cm_rep⟩
