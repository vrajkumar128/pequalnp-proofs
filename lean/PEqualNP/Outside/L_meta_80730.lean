import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80730

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.and, [1, 19]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.and, [2, 21]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [4, 24]⟩, ⟨GateOp.and, [5, 18]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 27 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21318811119 (6 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_80730

theorem PEqualNP.Outside.L_meta_80730 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21318811119 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80730.cm, PEqualNP.Outside.L_meta_80730.cm_cls, PEqualNP.Outside.L_meta_80730.cm_reads, PEqualNP.Outside.L_meta_80730.cm_size, PEqualNP.Outside.L_meta_80730.cm_rep⟩
