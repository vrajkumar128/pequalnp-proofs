import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74147

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem cm_cls : PEqualNP.MetaComplexity.Monotone2 cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 cm := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem cm_size : cm.size ≤ 16 := by decide

theorem cm_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983886 (5 * i.val + j.val)) cm := by
  decide +kernel

end PEqualNP.Outside.L_meta_74147

theorem PEqualNP.Outside.L_meta_74147 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983886 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74147.cm, PEqualNP.Outside.L_meta_74147.cm_cls, PEqualNP.Outside.L_meta_74147.cm_reads, PEqualNP.Outside.L_meta_74147.cm_size, PEqualNP.Outside.L_meta_74147.cm_rep⟩
