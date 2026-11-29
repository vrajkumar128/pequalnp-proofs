import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71862

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem cm_cls : PEqualNP.MetaComplexity.FanInTwo cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 15 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530669 (5 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_71862

theorem PEqualNP.Outside.L_meta_71862 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530669 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71862.cm, PEqualNP.Outside.L_meta_71862.cm_cls, PEqualNP.Outside.L_meta_71862.cm_reads, PEqualNP.Outside.L_meta_71862.cm_size, PEqualNP.Outside.L_meta_71862.cm_rep⟩
