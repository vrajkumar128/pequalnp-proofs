import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67736

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [5, 22]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [26, 27]⟩], 28⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 19 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10503204739 (6 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_67736

theorem PEqualNP.Outside.L_meta_67736 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10503204739 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67736.cm, PEqualNP.Outside.L_meta_67736.cm_cls, PEqualNP.Outside.L_meta_67736.cm_reads, PEqualNP.Outside.L_meta_67736.cm_size, PEqualNP.Outside.L_meta_67736.cm_rep⟩
