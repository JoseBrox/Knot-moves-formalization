import KnotGeometry.BlueSpliceData

namespace KnotGeometry.BlueSpliceRealization
open PolygonRealization Figure2Realizations FlatPolygonCheck BlueSpliceData

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

private theorem tail_step {α : Type} (xs : List α) (f : α → Bool) (k n : ℕ)
    (h : ((xs.drop (k*n)).take k).all f=true)
    (ht : (xs.drop (k*(n+1))).all f=true) : (xs.drop (k*n)).all f=true := by
  have he : (xs.drop (k*n)).drop k=xs.drop (k*(n+1)) := by
    rw [List.drop_drop,Nat.mul_succ]
  calc
    _ = (((xs.drop (k*n)).take k) ++ ((xs.drop (k*n)).drop k)).all f := by rw [List.take_append_drop]
    _ = true := by rw [List.all_append,h,he,ht]; rfl

private theorem block0 : ((rows.drop (6*0)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block1 : ((rows.drop (6*1)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block2 : ((rows.drop (6*2)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block3 : ((rows.drop (6*3)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block4 : ((rows.drop (6*4)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block5 : ((rows.drop (6*5)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block6 : ((rows.drop (6*6)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block7 : ((rows.drop (6*7)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block8 : ((rows.drop (6*8)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block9 : ((rows.drop (6*9)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block10 : ((rows.drop (6*10)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block11 : ((rows.drop (6*11)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block12 : ((rows.drop (6*12)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block13 : ((rows.drop (6*13)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block14 : ((rows.drop (6*14)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block15 : ((rows.drop (6*15)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block16 : ((rows.drop (6*16)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block17 : ((rows.drop (6*17)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block18 : ((rows.drop (6*18)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block19 : ((rows.drop (6*19)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block20 : ((rows.drop (6*20)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block21 : ((rows.drop (6*21)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block22 : ((rows.drop (6*22)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block23 : ((rows.drop (6*23)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block24 : ((rows.drop (6*24)).take 6).all (validRow rows)=true := by decide +kernel
private theorem block25 : ((rows.drop (6*25)).take 6).all (validRow rows)=true := by decide +kernel

private theorem tail_empty : (rows.drop (6*26)).all (validRow rows)=true := by decide +kernel

theorem splice_check : check splice=true := by
  rw [check_flat,rows_eq]
  unfold flatCheck
  change (rows.drop (6*0)).all (validRow rows)=true
  apply tail_step _ _ 6 0 block0
  apply tail_step _ _ 6 1 block1
  apply tail_step _ _ 6 2 block2
  apply tail_step _ _ 6 3 block3
  apply tail_step _ _ 6 4 block4
  apply tail_step _ _ 6 5 block5
  apply tail_step _ _ 6 6 block6
  apply tail_step _ _ 6 7 block7
  apply tail_step _ _ 6 8 block8
  apply tail_step _ _ 6 9 block9
  apply tail_step _ _ 6 10 block10
  apply tail_step _ _ 6 11 block11
  apply tail_step _ _ 6 12 block12
  apply tail_step _ _ 6 13 block13
  apply tail_step _ _ 6 14 block14
  apply tail_step _ _ 6 15 block15
  apply tail_step _ _ 6 16 block16
  apply tail_step _ _ 6 17 block17
  apply tail_step _ _ 6 18 block18
  apply tail_step _ _ 6 19 block19
  apply tail_step _ _ 6 20 block20
  apply tail_step _ _ 6 21 block21
  apply tail_step _ _ 6 22 block22
  apply tail_step _ _ 6 23 block23
  apply tail_step _ _ 6 24 block24
  apply tail_step _ _ 6 25 block25
  exact tail_empty

noncomputable def splice_realized : RealizedProjection KnotMoves.Figure2.Panels.panelB :=
  ⟨splice,check_good _ splice_check,splice_word.trans panelB_realized.word_eq,
    splice_positive.trans panelB_realized.positive_eq⟩

#print axioms splice_check
#print axioms splice_realized
end KnotGeometry.BlueSpliceRealization
