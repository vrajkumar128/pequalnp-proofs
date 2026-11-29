import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64288

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [17, 8]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 12 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161890 (5 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_64288

theorem PEqualNP.Outside.L_meta_64288 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161890 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64288.cm, PEqualNP.Outside.L_meta_64288.cm_cls, PEqualNP.Outside.L_meta_64288.cm_reads, PEqualNP.Outside.L_meta_64288.cm_size, PEqualNP.Outside.L_meta_64288.cm_rep⟩
