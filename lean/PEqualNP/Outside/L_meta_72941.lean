import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72941

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.and, [4, 20]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [23, 24]⟩], 25⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 16 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21613103 (5 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_72941

theorem PEqualNP.Outside.L_meta_72941 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21613103 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72941.cm, PEqualNP.Outside.L_meta_72941.cm_cls, PEqualNP.Outside.L_meta_72941.cm_reads, PEqualNP.Outside.L_meta_72941.cm_size, PEqualNP.Outside.L_meta_72941.cm_rep⟩
